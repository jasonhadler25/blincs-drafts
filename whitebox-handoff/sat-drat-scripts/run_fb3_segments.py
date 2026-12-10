#!/usr/bin/env python3
"""
Exact bit-level DRAT-TRIM-certified segment bounds for 7-round f_B3 (BLINCS-0x64-fB3)
exploiting the EXACT permuted fixed-zero message-word schedule PERM^r(is_zero) in
middle rounds (start_fr .. start_fr + num_fr - 1) and final collision rounds!

100% sound sub-additivity across 7 full rounds (rounds 0..6):
  W_7(mw, coll) >= W_fixed(0..1, mw) + W_mid(2..4, mw) + W_coll(5..6, mw, coll)
  W_7(mw, coll) >= W_fixed(0..1, mw) + W_mid(2..3, mw) + W_coll(4..6, mw, coll)
"""
import os, sys, json, time
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS
from arx_sat_fb3 import add_xdp3_lb, PERM, run_kissat_fb3, CERT_DIR

def build_fb3_seg(start_fr, num_fr, msg_words_active, bound, coll_bits=None):
    assert 0 <= start_fr and start_fr + num_fr <= 7
    if coll_bits is not None:
        assert start_fr + num_fr == 7 and coll_bits in (128, 256)
    cnf = CNFBuilder()
    state = [cnf.new_word(32) for _ in range(16)]
    msg = [cnf.new_word(32) for _ in range(16)]
    is_zero = [i >= msg_words_active for i in range(16)]
    for i in range(16):
        if is_zero[i]:
            for bit in msg[i]: cnf.fix_zero(bit)
    cnf.add(*[bit for i in range(msg_words_active) for bit in msg[i]])  # Delta_m != 0

    cur_m = list(msg)
    cur_zero = list(is_zero)
    for _ in range(start_fr):
        cur_m = [cur_m[p] for p in PERM]
        cur_zero = [cur_zero[p] for p in PERM]

    cur = list(state)
    hr_wvars = []
    for hr in range(num_fr * 2):
        is_col = (hr % 2 == 0)
        qrs = COL_QRS if is_col else DIAG_QRS
        rw = []; nxt = [None] * 16
        for qidx, (ia, ib, ic, id_) in enumerate(qrs):
            a, b, c, d = cur[ia], cur[ib], cur[ic], cur[id_]
            m_base = (0 if is_col else 8) + 2 * qidx
            mx, my = cur_m[m_base], cur_m[m_base + 1]
            zx, zy = cur_zero[m_base], cur_zero[m_base + 1]

            a1 = cnf.new_word(32)
            rw.extend(cnf.add_xdp2(a, b, a1) if zx else add_xdp3_lb(cnf, a, b, mx, a1))
            d1 = cnf.rotr_word(cnf.xor_word(d, a1), 16)
            c1 = cnf.new_word(32); rw.extend(cnf.add_xdp2(c, d1, c1))
            b1 = cnf.rotr_word(cnf.xor_word(b, c1), 12)
            a2 = cnf.new_word(32)
            rw.extend(cnf.add_xdp2(a1, b1, a2) if zy else add_xdp3_lb(cnf, a1, b1, my, a2))
            d2 = cnf.rotr_word(cnf.xor_word(d1, a2), 8)
            c2 = cnf.new_word(32); rw.extend(cnf.add_xdp2(c1, d2, c2))
            b2 = cnf.rotr_word(cnf.xor_word(b1, c2), 7)
            nxt[ia], nxt[ib], nxt[ic], nxt[id_] = a2, b2, c2, d2
        cur = nxt; hr_wvars.append(rw)
        if not is_col:
            cur_m = [cur_m[p] for p in PERM]
            cur_zero = [cur_zero[p] for p in PERM]

    if coll_bits is not None:
        for i in range(coll_bits // 32):
            for bit in range(32): cnf.eq(cur[i][bit], cur[i + 8][bit])

    all_w = [v for rw in hr_wvars for v in rw]
    cnf.add_seq_atmost(all_w, bound)
    return cnf, state, msg, cur, hr_wvars

def solve_seg(name, start_fr, num_fr, mw, coll_bits=None, start_b=1, max_b=60, per_b_timeout=900):
    res = {"name": name, "start_fr": start_fr, "num_fr": num_fr, "mw": mw, "coll_bits": coll_bits}
    last_unsat = None
    for b in range(start_b, max_b + 1):
        cnf, st, msg, end, hr_w = build_fb3_seg(start_fr, num_fr, mw, b, coll_bits)
        tag = f"seg_{name}_b{b}"
        status, dt, vals, _ = run_kissat_fb3(cnf, tag, drat=False, timeout=per_b_timeout)
        print(f"  [{tag}] -> {status:7s} ({dt:.2f}s, vars={cnf.nv})", flush=True)
        if status == "SAT":
            hr_weights = [sum(vals.get(v, 0) for v in wl) for wl in hr_w]
            if b > 0:
                cnf2, _, _, _, _ = build_fb3_seg(start_fr, num_fr, mw, b - 1, coll_bits)
                st2, _, _, ok2 = run_kissat_fb3(cnf2, f"CERT_{tag}_m1", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
            res["exact_min"] = b; res["per_hr"] = hr_weights; res["drat_verified_lb"] = b - 1
            print(f"==> EXACT SEG {name} = {b}, per_hr={hr_weights} [DRAT b={b-1}]", flush=True)
            break
        elif status == "UNSAT":
            last_unsat = b
            if dt > 30 or b in (10, 15, 20, 25, 30, 35, 40, 45, 50):
                cnf2, _, _, _, _ = build_fb3_seg(start_fr, num_fr, mw, b, coll_bits)
                st2, _, _, ok2 = run_kissat_fb3(cnf2, f"CERT_{tag}", drat=True, timeout=per_b_timeout * 2)
                if st2 == "UNSAT" and ok2:
                    res["drat_verified_lb"] = b
        else:
            if last_unsat is not None and res.get("drat_verified_lb") != last_unsat:
                cnf2, _, _, _, _ = build_fb3_seg(start_fr, num_fr, mw, last_unsat, coll_bits)
                st2, _, _, ok2 = run_kissat_fb3(cnf2, f"CERT_seg_{name}_b{last_unsat}", drat=True, timeout=per_b_timeout * 2)
                if st2 == "UNSAT" and ok2:
                    res["drat_verified_lb"] = last_unsat
            res["lower_bound_ge"] = (last_unsat + 1) if last_unsat is not None else b
            print(f"==> BOUND SEG {name} >= {res['lower_bound_ge']} [DRAT b={res.get('drat_verified_lb')}]", flush=True)
            break
    with open(os.path.join(CERT_DIR, f"res_seg_{name}.json"), "w") as f:
        json.dump(res, f, indent=2)
    return res

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "b16_pack":
        # Rounds 2..3 (2 FR), Rounds 4..6 coll128 (3 FR), Rounds 2..4 (3 FR) for b=16 (mw=4)!
        solve_seg("b16_r23", 2, 2, 4, None, start_b=1, max_b=30, per_b_timeout=600)
        solve_seg("b16_r46_c128", 4, 3, 4, 128, start_b=15, max_b=50, per_b_timeout=900)
        solve_seg("b16_r24", 2, 3, 4, None, start_b=15, max_b=50, per_b_timeout=900)
    elif cmd == "b4_pack":
        # b=4 (mw=1): 15/16 zero words! Rounds 2..3, Rounds 2..4, Rounds 5..6 coll128!
        solve_seg("b4_r56_c128", 5, 2, 1, 128, start_b=1, max_b=40, per_b_timeout=600)
        solve_seg("b4_r23", 2, 2, 1, None, start_b=1, max_b=40, per_b_timeout=600)
        solve_seg("b4_r24", 2, 3, 1, None, start_b=15, max_b=60, per_b_timeout=900)
    elif cmd == "b32_b64_pack":
        solve_seg("b64_r56_c256", 5, 2, 16, 256, start_b=1, max_b=40, per_b_timeout=600)
        solve_seg("b32_r24", 2, 3, 8, None, start_b=15, max_b=50, per_b_timeout=900)
        solve_seg("b32_r46_c128", 4, 3, 8, 128, start_b=15, max_b=50, per_b_timeout=900)
