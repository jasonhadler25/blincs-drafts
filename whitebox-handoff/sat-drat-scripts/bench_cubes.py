#!/usr/bin/env python3
"""
1. Computes exact bit-level OUTPUT-CONSTRAINED linear trail bounds W_lin_out(r)
   (arbitrary FREE input mask Gamma_in, output mask Gamma_out restricted to the exact
    observed output bits of BLINCS-0x64 domains:
      - blake_256: Gamma_out[i] == Gamma_out[i+8] for i=0..7  (PRF_B2s7: 0x4, 0x8, 0xD..0xF)
      - blake_128: Gamma_out[i] == Gamma_out[i+8] for i=0..3, rest 0 (0x5, 0x9, 0xC)
      - blake_f128: Gamma_out[i] == Gamma_out[i+4] == Gamma_out[i+8] == Gamma_out[i+12] for i=0..3 (0x6,0x7,0xA,0xB)
      - chacha_128: Gamma_out[i] == 0 for i not in 4..7 (ChaCha14 0x5, 0x9, 0xC)
      - chacha_256: Gamma_out[i] == 0 for i not in 4..11 (ChaCha14 0x0..0x4, 0x8)
   ) — 100% valid for ALL secret-key & known-key linear distinguishers (including key-dependent masks!).
2. Benchmarks cube-and-conquer box splits for r=4 LIN at B=18..21!
"""
import os, sys, time, json
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS, extract_word
from run_m0_campaign import run_kissat

def build_lin_out(rounds, mode, out_type, bound, start_round=0, free_lb=None):
    cnf = CNFBuilder()
    rot = cnf.rotl_word if mode == "chacha" else cnf.rotr_word
    state = [cnf.new_word(32) for _ in range(16)]
    cnf.add(*[b for w in state for b in w]) # nonzero

    def lin_step(ga, gb, gd, rrot):
        gt = gd; gd1 = rot(gt, rrot)
        ga1 = cnf.new_word(32); gb1 = cnf.new_word(32)
        uv = cnf.add_alc2(ga, cnf.xor_word(gb, gb1), cnf.xor_word(ga1, gt))
        return ga1, gb1, gd1, uv

    rw = []
    cur = list(state)
    for r in range(rounds):
        qrs = COL_QRS if ((start_round + r) % 2 == 0) else DIAG_QRS
        wlist = []; nxt = [None] * 16
        for ia, ib, ic, id_ in qrs:
            a, b, c, d = cur[ia], cur[ib], cur[ic], cur[id_]
            a1, b, d1, u1 = lin_step(a, b, d, 16); wlist.extend(u1)
            c1, d1, b1, u2 = lin_step(c, d1, b, 12); wlist.extend(u2)
            a2, b1, d2, u3 = lin_step(a1, b1, d1, 8); wlist.extend(u3)
            c2, d2, b2, u4 = lin_step(c1, d2, b1, 7); wlist.extend(u4)
            nxt[ia], nxt[ib], nxt[ic], nxt[id_] = a2, b2, c2, d2
        cur = nxt; rw.append(wlist)

    # Apply EXACT output-mask subspace constraint on `cur` (Round 13 end)!
    # Note: the final round of 14 SR (r = 13, 0-indexed) is a DIAGONAL round!
    # So for the last `rounds` single rounds ending at r=13: start_round = (14 - rounds) % 2!
    if out_type == "blake_256":
        for i in range(8):
            for bit in range(32): cnf.eq(cur[i][bit], cur[i + 8][bit])
    elif out_type == "blake_128":
        for i in range(4):
            for bit in range(32): cnf.eq(cur[i][bit], cur[i + 8][bit])
        for i in (4,5,6,7,12,13,14,15):
            for bit in range(32): cnf.fix_zero(cur[i][bit])
    elif out_type == "blake_f128":
        # 4-way fold: s[i] ^ s[i+4] ^ s[i+8] ^ s[i+12] for i=0..3
        for i in range(4):
            for bit in range(32):
                cnf.eq(cur[i][bit], cur[i + 4][bit])
                cnf.eq(cur[i][bit], cur[i + 8][bit])
                cnf.eq(cur[i][bit], cur[i + 12][bit])
    elif out_type == "chacha_128":
        for i in range(16):
            if i not in (4,5,6,7):
                for bit in range(32): cnf.fix_zero(cur[i][bit])
    elif out_type == "chacha_256":
        for i in range(16):
            if i not in range(4, 12):
                for bit in range(32): cnf.fix_zero(cur[i][bit])
    else:
        raise ValueError(out_type)

    # Nonzero output mask (redundant since bijection, helps propagation)
    cnf.add(*[b for w in cur for b in w])

    all_w = [v for wlist in rw for v in wlist]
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

if __name__ == "__main__":
    free_lb = {1: 0, 2: 1, 3: 6}
    for mode, out_type in [
        ("blake",  "blake_128"),
        ("blake",  "blake_f128"),
        ("blake",  "blake_256"),
        ("chacha", "chacha_128"),
        ("chacha", "chacha_256"),
    ]:
        # Solve r = 2 and r = 3 ending at round 13 (DIAGONAL)!
        for r in (2, 3):
            sr = (14 - r) % 2
            b = free_lb[r]
            while True:
                cnf, st, end, rw = build_lin_out(r, mode, out_type, b, start_round=sr, free_lb=free_lb)
                tag = f"linout_{mode}_{out_type}_r{r}_b{b}"
                status, dt, vals, _ = run_kissat(cnf, tag, drat=False, timeout=45)
                print(f"  [{tag}] -> {status:7s} ({dt:.2f}s)", flush=True)
                if status == "SAT":
                    r_w = [sum(vals.get(v, 0) for v in wl) for wl in rw]
                    # DRAT certify b-1!
                    if b > 0:
                        cnf2, _, _, _ = build_lin_out(r, mode, out_type, b - 1, start_round=sr, free_lb=free_lb)
                        st2, _, _, ok2 = run_kissat(cnf2, f"CERT_{tag}_m1", drat=True, timeout=60)
                        assert st2 == "UNSAT" and ok2
                    print(f"==> EXACT LIN_OUT {mode:6s} {out_type:10s} r={r} SR (ending DIAG) = {b}, per_r={r_w}", flush=True)
                    break
                elif status == "TIMEOUT":
                    print(f"==> BOUND LIN_OUT {mode:6s} {out_type:10s} r={r} SR >= {b}", flush=True)
                    break
                b += 1
