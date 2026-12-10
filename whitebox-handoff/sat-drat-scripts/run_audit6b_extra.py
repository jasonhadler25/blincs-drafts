#!/usr/bin/env python3
"""
Audit 6b H1 & M4 closure certificates:
  1. chacha_lo256 (Y[0:32] = words 0..7, covering BLINCS-0x64-ChaCha14 KDF domains 0xD/0xE/0xF):
     r=2 SR linear output bound ending at Round 13 (DIAG), free 512-bit input mask Gamma_in!
  2. blake_b3key (true BLAKE3/B3m0 key/CV class v[0..7], fixing Audit 6b M4's v[4..11] relabel!):
     r=1, 2 SR differential bounds with exact DRAT-TRIM certificates!
"""
import os, sys, json
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS, build_m0_diff
from run_m0_campaign import run_kissat, CERT_DIR

def build_chacha_lo256_lin(bound, free_lb={1: 0, 2: 1}):
    cnf = CNFBuilder()
    state = [cnf.new_word(32) for _ in range(16)]
    cnf.add(*[b for w in state for b in w])
    def lin_step(ga, gb, gd, rrot):
        gt = gd; gd1 = cnf.rotl_word(gt, rrot)
        ga1 = cnf.new_word(32); gb1 = cnf.new_word(32)
        uv = cnf.add_alc2(ga, cnf.xor_word(gb, gb1), cnf.xor_word(ga1, gt))
        return ga1, gb1, gd1, uv
    rw = []; cur = list(state)
    for r in range(2):
        qrs = COL_QRS if (r % 2 == 0) else DIAG_QRS
        wl = []; nxt = [None] * 16
        for ia, ib, ic, id_ in qrs:
            a, b, c, d = cur[ia], cur[ib], cur[ic], cur[id_]
            a1, b, d1, u1 = lin_step(a, b, d, 16); wl.extend(u1)
            c1, d1, b1, u2 = lin_step(c, d1, b, 12); wl.extend(u2)
            a2, b1, d2, u3 = lin_step(a1, b1, d1, 8); wl.extend(u3)
            c2, d2, b2, u4 = lin_step(c1, d2, b1, 7); wl.extend(u4)
            nxt[ia], nxt[ib], nxt[ic], nxt[id_] = a2, b2, c2, d2
        cur = nxt; rw.append(wl)
    # Output mask support subset of words 0..7 (Y[0:32])
    for i in range(8, 16):
        for bit in range(32): cnf.fix_zero(cur[i][bit])
    all_w = [v for wl in rw for v in wl]
    cnf.add_seq_atmost(all_w, bound)
    return cnf, rw

def build_blake_v07_diff(rounds, bound, free_lb=None):
    """True BLAKE3/B3m0 key class: active_words = v[0..7], col0 symmetry breaking (colShift-invariant!)."""
    cnf = CNFBuilder()
    state = [cnf.new_word(32) for _ in range(16)]
    for i in range(8, 16):
        for bit in state[i]: cnf.fix_zero(bit)
    # col0 active in v[0] or v[4] (colShift-invariant on v[0..7]!)
    cnf.add(*(state[0] + state[4]))
    rw = []; cur = list(state)
    for r in range(rounds):
        qrs = COL_QRS if (r % 2 == 0) else DIAG_QRS
        wl = []; nxt = [None] * 16
        for ia, ib, ic, id_ in qrs:
            a, b, c, d = cur[ia], cur[ib], cur[ic], cur[id_]
            a1 = cnf.new_word(32); wl.extend(cnf.add_xdp2(a, b, a1))
            d1 = cnf.rotr_word(cnf.xor_word(d, a1), 16)
            c1 = cnf.new_word(32); wl.extend(cnf.add_xdp2(c, d1, c1))
            b1 = cnf.rotr_word(cnf.xor_word(b, c1), 12)
            a2 = cnf.new_word(32); wl.extend(cnf.add_xdp2(a1, b1, a2))
            d2 = cnf.rotr_word(cnf.xor_word(d1, a2), 8)
            c2 = cnf.new_word(32); wl.extend(cnf.add_xdp2(c1, d2, c2))
            b2 = cnf.rotr_word(cnf.xor_word(b1, c2), 7)
            nxt[ia], nxt[ib], nxt[ic], nxt[id_] = a2, b2, c2, d2
        cur = nxt; rw.append(wl)
    all_w = [v for wl in rw for v in wl]
    cnf.add_seq_atmost(all_w, bound)
    return cnf, rw

if __name__ == "__main__":
    task = sys.argv[1]
    if task == "chacha_lo256":
        last_u = None
        for b in range(1, 24):
            cnf, rw = build_chacha_lo256_lin(b)
            st, dt, vals, _ = run_kissat(cnf, f"linout_chacha_lo256_r2_b{b}", drat=False, timeout=600)
            print(f"  [chacha_lo256_r2_b{b}] -> {st} ({dt:.2f}s)", flush=True)
            if st == "SAT":
                if b > 0:
                    c2, _ = build_chacha_lo256_lin(b - 1)
                    st2, _, _, ok2 = run_kissat(c2, f"CERT_chacha_lo256_r2_b{b-1}", drat=True, timeout=1200)
                    assert st2 == "UNSAT" and ok2
                print(f"==> EXACT LIN_OUT chacha_lo256 r=2 = {b} [DRAT b={b-1}]", flush=True)
                break
            elif st == "UNSAT":
                last_u = b
            else:
                if last_u is not None:
                    c2, _ = build_chacha_lo256_lin(last_u)
                    st2, _, _, ok2 = run_kissat(c2, f"CERT_chacha_lo256_r2_b{last_u}", drat=True, timeout=1200)
                    assert st2 == "UNSAT" and ok2
                print(f"==> BOUND LIN_OUT chacha_lo256 r=2 >= {last_u+1} [DRAT b={last_u}]", flush=True)
                break
    elif task == "blake_v07":
        for r in (1, 2):
            last_u = None
            for b in range(0, 35):
                cnf, rw = build_blake_v07_diff(r, b)
                st, dt, vals, _ = run_kissat(cnf, f"diff_blake_v07_r{r}_b{b}", drat=False, timeout=600)
                print(f"  [blake_v07_r{r}_b{b}] -> {st} ({dt:.2f}s)", flush=True)
                if st == "SAT":
                    if b > 0:
                        c2, _ = build_blake_v07_diff(r, b - 1)
                        st2, _, _, ok2 = run_kissat(c2, f"CERT_diff_blake_v07_r{r}_b{b-1}", drat=True, timeout=1200)
                        assert st2 == "UNSAT" and ok2
                    r_w = [sum(vals.get(v, 0) for v in wl) for wl in rw]
                    print(f"==> EXACT DIFF blake v[0..7] r={r} = {b}, per_round={r_w} [DRAT b={b-1}]", flush=True)
                    break
                elif st == "UNSAT":
                    last_u = b
                else:
                    if last_u is not None:
                        c2, _ = build_blake_v07_diff(r, last_u)
                        st2, _, _, ok2 = run_kissat(c2, f"CERT_diff_blake_v07_r{r}_b{last_u}", drat=True, timeout=1200)
                        assert st2 == "UNSAT" and ok2
                    print(f"==> BOUND DIFF blake v[0..7] r={r} >= {last_u+1} [DRAT b={last_u}]", flush=True)
                    break
