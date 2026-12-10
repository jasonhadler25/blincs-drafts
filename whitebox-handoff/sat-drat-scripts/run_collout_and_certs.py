#!/usr/bin/env python3
"""
1. Standalone DRAT-TRIM certification helper for any proved UNSAT bound.
2. Exact bit-level COLLISION-OUTPUT differential bounds W_coll_out:
   - m=0 (f_B3(m=0) & ChaCha14): fixed-key T-collision (Delta K = 0 =>
       blake_coll_256:  Delta s[i] == Delta s[i+8] for i=0..7 at end of Round 13 (DIAG)
       chacha_coll_256: Delta s[4..11] == 0        at end of Round 13 (DIAG))
   - f_B3 message-injected (BLINCS-0x64-fB3, Delta h = 0, Delta m != 0):
       exact last R full rounds (rounds 7-R..6, using exact PERM^{7-R}(is_const_zero)!)
       with collision output constraint:
         coll128: Delta s[i] == Delta s[i+8] for i=0..3
         coll256: Delta s[i] == Delta s[i+8] for i=0..7
"""
import os, sys, json, time
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS, build_m0_diff, extract_word
from run_m0_campaign import run_kissat, CERT_DIR
from arx_sat_fb3 import add_xdp3_lb, PERM, run_kissat_fb3, CERT_DIR as FB3_CERT_DIR

def build_m0_coll_out(rounds, mode, coll_type, bound, free_lb=None):
    """Last `rounds` single rounds ending at Round 13 (DIAG) with exact collision output constraint!
    Input state Delta_in is 100% FREE (nonzero). Zero symmetry-break assumptions."""
    sr = (14 - rounds) % 2
    cnf = CNFBuilder()
    rot = cnf.rotl_word if mode == "chacha" else cnf.rotr_word
    state = [cnf.new_word(32) for _ in range(16)]
    cnf.add(*[b for w in state for b in w])  # nonzero

    rw = []
    cur = list(state)
    for r in range(rounds):
        qrs = COL_QRS if ((sr + r) % 2 == 0) else DIAG_QRS
        wlist = []; nxt = [None] * 16
        for ia, ib, ic, id_ in qrs:
            a, b, c, d = cur[ia], cur[ib], cur[ic], cur[id_]
            a1 = cnf.new_word(32); wlist.extend(cnf.add_xdp2(a, b, a1))
            d1 = rot(cnf.xor_word(d, a1), 16)
            c1 = cnf.new_word(32); wlist.extend(cnf.add_xdp2(c, d1, c1))
            b1 = rot(cnf.xor_word(b, c1), 12)
            a2 = cnf.new_word(32); wlist.extend(cnf.add_xdp2(a1, b1, a2))
            d2 = rot(cnf.xor_word(d1, a2), 8)
            c2 = cnf.new_word(32); wlist.extend(cnf.add_xdp2(c1, d2, c2))
            b2 = rot(cnf.xor_word(b1, c2), 7)
            nxt[ia], nxt[ib], nxt[ic], nxt[id_] = a2, b2, c2, d2
        cur = nxt; rw.append(wlist)

    if coll_type == "blake_coll_256":
        for i in range(8):
            for bit in range(32): cnf.eq(cur[i][bit], cur[i + 8][bit])
    elif coll_type == "blake_coll_128":
        for i in range(4):
            for bit in range(32): cnf.eq(cur[i][bit], cur[i + 8][bit])
    elif coll_type == "chacha_coll_256":
        for i in range(4, 12):
            for bit in range(32): cnf.fix_zero(cur[i][bit])
    elif coll_type == "chacha_coll_128":
        for i in range(4, 8):
            for bit in range(32): cnf.fix_zero(cur[i][bit])
    else:
        raise ValueError(coll_type)

    all_w = [v for wl in rw for v in wl]
    s_fwd = cnf.add_seq_atmost(all_w, bound)
    if free_lb and s_fwd is not None:
        idx = 0
        for k in range(1, rounds):
            idx += len(rw[k - 1])
            rem = rounds - k
            if rem in free_lb:
                cap = bound - free_lb[rem]
                if cap < 0: cnf.add()
                elif cap < bound: cnf.add(-s_fwd[idx - 1][cap])
    return cnf, state, cur, rw

def build_fb3_coll_out(last_full_rounds, msg_words_active, coll_bits, bound):
    """Last `last_full_rounds` full rounds of 7-round f_B3 (0-indexed rounds 7-R .. 6),
    with 100% FREE entering state Delta_v, exact PERM^{7-R} zero-word schedule, Delta_m != 0,
    and exact collision output constraint Delta s[i] == Delta s[i+8] for i < coll_bits//32!"""
    assert coll_bits in (128, 256)
    start_fr = 7 - last_full_rounds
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
    for hr in range(last_full_rounds * 2):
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

    nwords = coll_bits // 32
    for i in range(nwords):
        for bit in range(32): cnf.eq(cur[i][bit], cur[i + 8][bit])

    all_w = [v for rw in hr_wvars for v in rw]
    cnf.add_seq_atmost(all_w, bound)
    return cnf, state, msg, cur, hr_wvars

def solve_m0_coll(mode, coll_type, r, start_b=1, max_b=60, per_b_timeout=900):
    free_lb = {1: 0, 2: 2, 3: 12}
    res = {"mode": mode, "coll_type": coll_type, "r": r}
    last_unsat = None
    for b in range(start_b, max_b + 1):
        cnf, st, end, rw = build_m0_coll_out(r, mode, coll_type, b, free_lb=free_lb)
        tag = f"collout_{mode}_{coll_type}_r{r}_b{b}"
        status, dt, vals, _ = run_kissat(cnf, tag, drat=False, timeout=per_b_timeout)
        print(f"  [{tag}] -> {status:7s} ({dt:.2f}s, vars={cnf.nv})", flush=True)
        if status == "SAT":
            r_w = [sum(vals.get(v, 0) for v in wl) for wl in rw]
            if b > 0:
                cnf2, _, _, _ = build_m0_coll_out(r, mode, coll_type, b - 1, free_lb=free_lb)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_{tag}_m1", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
            res["exact_min"] = b; res["per_round"] = r_w; res["drat_verified_lb"] = b - 1
            print(f"==> EXACT COLL_OUT {mode} {coll_type} r={r} = {b}, per_r={r_w} [DRAT b={b-1}]", flush=True)
            break
        elif status == "UNSAT":
            last_unsat = b
            if dt > 30 or b in (20, 25, 30, 35, 40, 44, 48):
                cnf2, _, _, _ = build_m0_coll_out(r, mode, coll_type, b, free_lb=free_lb)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_{tag}", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
                res["drat_verified_lb"] = b
        else:
            if last_unsat is not None and res.get("drat_verified_lb") != last_unsat:
                cnf2, _, _, _ = build_m0_coll_out(r, mode, coll_type, last_unsat, free_lb=free_lb)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_collout_{mode}_{coll_type}_r{r}_b{last_unsat}", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
                res["drat_verified_lb"] = last_unsat
            res["lower_bound_ge"] = (last_unsat + 1) if last_unsat is not None else b
            print(f"==> BOUND COLL_OUT {mode} {coll_type} r={r} >= {res['lower_bound_ge']} [DRAT b={last_unsat}]", flush=True)
            break
    with open(os.path.join(CERT_DIR, f"res_collout_{mode}_{coll_type}_r{r}.json"), "w") as f:
        json.dump(res, f, indent=2)
    return res

def solve_fb3_coll(name, mw, coll_bits, last_fr, start_b=1, max_b=60, per_b_timeout=900):
    res = {"name": name, "msg_words": mw, "coll_bits": coll_bits, "last_fr": last_fr}
    last_unsat = None
    for b in range(start_b, max_b + 1):
        cnf, st, msg, end, hr_w = build_fb3_coll_out(last_fr, mw, coll_bits, b)
        tag = f"fb3_collout_{name}_R{last_fr}_b{b}"
        status, dt, vals, _ = run_kissat_fb3(cnf, tag, drat=False, timeout=per_b_timeout)
        print(f"  [{tag}] -> {status:7s} ({dt:.2f}s, vars={cnf.nv})", flush=True)
        if status == "SAT":
            hr_weights = [sum(vals.get(v, 0) for v in wl) for wl in hr_w]
            if b > 0:
                cnf2, _, _, _, _ = build_fb3_coll_out(last_fr, mw, coll_bits, b - 1)
                st2, _, _, ok2 = run_kissat_fb3(cnf2, f"CERT_{tag}_m1", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
            res["exact_min"] = b; res["per_hr"] = hr_weights; res["drat_verified_lb"] = b - 1
            print(f"==> EXACT FB3_COLL_OUT {name} last_R={last_fr} = {b}, per_hr={hr_weights} [DRAT b={b-1}]", flush=True)
            break
        elif status == "UNSAT":
            last_unsat = b
            if dt > 30 or b in (10, 15, 20, 25, 30, 35, 40):
                cnf2, _, _, _, _ = build_fb3_coll_out(last_fr, mw, coll_bits, b)
                st2, _, _, ok2 = run_kissat_fb3(cnf2, f"CERT_{tag}", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
                res["drat_verified_lb"] = b
        else:
            if last_unsat is not None and res.get("drat_verified_lb") != last_unsat:
                cnf2, _, _, _, _ = build_fb3_coll_out(last_fr, mw, coll_bits, last_unsat)
                st2, _, _, ok2 = run_kissat_fb3(cnf2, f"CERT_fb3_collout_{name}_R{last_fr}_b{last_unsat}", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
                res["drat_verified_lb"] = last_unsat
            res["lower_bound_ge"] = (last_unsat + 1) if last_unsat is not None else b
            print(f"==> BOUND FB3_COLL_OUT {name} last_R={last_fr} >= {res['lower_bound_ge']} [DRAT b={last_unsat}]", flush=True)
            break
    with open(os.path.join(FB3_CERT_DIR, f"res_collout_{name}_R{last_fr}.json"), "w") as f:
        json.dump(res, f, indent=2)
    return res

def cert_m0_diff(mode, init_class, r, b, timeout=1800):
    free_lb = {1: 0, 2: 2, 3: 12}
    cnf, _, _, _ = build_m0_diff(r, mode=mode, init_class=init_class, bound=b, start_round=0, matsui_lb=free_lb)
    tag = f"CERT_diff_{mode}_{init_class}_r{r}_b{b}"
    st, dt, _, ok = run_kissat(cnf, tag, drat=True, timeout=timeout)
    assert st == "UNSAT" and ok, f"Failed cert {tag}: st={st}, ok={ok}"
    print(f"==> STANDALONE DRAT VERIFIED {tag} (solve {dt:.2f}s)", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "cert_T":
        cert_m0_diff("blake",  "T", 2, 33)
        cert_m0_diff("chacha", "T", 2, 33)
    elif cmd == "m0_coll_blake":
        solve_m0_coll("blake", "blake_coll_256", 2, start_b=2, max_b=50, per_b_timeout=900)
        solve_m0_coll("blake", "blake_coll_256", 3, start_b=15, max_b=60, per_b_timeout=900)
    elif cmd == "m0_coll_chacha":
        solve_m0_coll("chacha", "chacha_coll_256", 2, start_b=2, max_b=50, per_b_timeout=900)
        solve_m0_coll("chacha", "chacha_coll_256", 3, start_b=15, max_b=60, per_b_timeout=900)
    elif cmd == "fb3_coll_128":
        solve_fb3_coll("b16_c128", 4, 128, 2, start_b=1, max_b=50, per_b_timeout=900)
        solve_fb3_coll("b32_c128", 8, 128, 2, start_b=1, max_b=50, per_b_timeout=900)
    elif cmd == "fb3_coll_256":
        solve_fb3_coll("b64_c256", 16, 256, 2, start_b=1, max_b=50, per_b_timeout=900)
        solve_fb3_coll("b4_c128",   1, 128, 2, start_b=1, max_b=60, per_b_timeout=900)
