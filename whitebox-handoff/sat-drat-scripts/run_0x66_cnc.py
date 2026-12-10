#!/usr/bin/env python3
"""
Cube-and-Conquer exact DRAT-TRIM prover for BLINCS-0x66 m=0 `v07` (Delta v[0..7] != 0,
Call 2 Case C of 2-call m=0 tree nodes `parent = B3_16(R || u, "", t_1)`).

Splits `w0 + w1 + w2 <= B` into exhaustive disjoint cubes `w0 + w1 = k` for
`k = 22 .. B - 1` (since CERT_diff_blake_v07_r2_b21 proved `w0 + w1 >= 22` and
BLAKE_FREE_LB[1] = 1 proved `w2 >= 1`). Each cube encodes `w0 + w1 <= k` and
`w2 <= B - k` (Wait: to partition cleanly into disjoint cubes covering `w0+w1+w2 <= B`,
cube `k` enforces `w0 + w1 <= k` AND `w2 <= B - k` — wait: check covering!
For ANY trail with `w0 + w1 + w2 <= B` and `w0 + w1 >= 22`, let `k = w0 + w1`; then
`22 <= k <= B - 1`, `w0 + w1 <= k`, AND `w2 <= B - k`! So the union of cubes
`C_k = {w0 + w1 <= k, w2 <= B - k}` for `k = 22 .. B - 1` is a 100% SOUND,
EXHAUSTIVE COVER of `{w0 + w1 + w2 <= B}` — identical to `cnc_pair_cover_unsat`
proved in Lean 4 (`BitLevelArxBounds.lean`)!!).
"""
import os, sys, time, subprocess
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS, KISSAT, DRAT_TRIM

CERT_DIR = "/Users/jasonhadler/tmp/arx-sat/certs_0x66"
os.makedirs(CERT_DIR, exist_ok=True)

def build_v07_r3_cube(k_pref, cap_r2):
    cnf = CNFBuilder()
    rot = cnf.rotr_word
    active_words = list(range(8))
    state = [cnf.new_word(32) for _ in range(16)]
    for w in range(8, 16):
        for bit in state[w]:
            cnf.fix_zero(bit)
    cnf.add(*[bit for w in active_words for bit in state[w]])
    # Lossless 4-way column-cyclic symmetry break (col 0 active)
    cnf.add(*[bit for w in (0, 4) for bit in state[w]])

    round_wvars = []
    cur = list(state)
    for r in range(3):
        qrs = COL_QRS if (r % 2 == 0) else DIAG_QRS
        rw = []
        nxt = [None] * 16
        for ia, ib, ic, id_ in qrs:
            a, b, c, d = cur[ia], cur[ib], cur[ic], cur[id_]
            a1 = cnf.new_word(32); rw.extend(cnf.add_xdp2(a, b, a1))
            d1 = rot(cnf.xor_word(d, a1), 16)
            c1 = cnf.new_word(32); rw.extend(cnf.add_xdp2(c, d1, c1))
            b1 = rot(cnf.xor_word(b, c1), 12)
            a2 = cnf.new_word(32); rw.extend(cnf.add_xdp2(a1, b1, a2))
            d2 = rot(cnf.xor_word(d1, a2), 8)
            c2 = cnf.new_word(32); rw.extend(cnf.add_xdp2(c1, d2, c2))
            b2 = rot(cnf.xor_word(b1, c2), 7)
            nxt[ia], nxt[ib], nxt[ic], nxt[id_] = a2, b2, c2, d2
        cur = nxt
        round_wvars.append(rw)

    # Cube C_{k_pref}: sum(r0, r1) <= k_pref AND sum(r2) <= cap_r2
    # Also add sound Matsui suffix bound sum(r1, r2) <= B - 2 (since w0 >= 2 for v07!)
    pref_vars = round_wvars[0] + round_wvars[1]
    cnf.add_seq_atmost(pref_vars, k_pref)
    cnf.add_seq_atmost(round_wvars[2], cap_r2)
    cnf.add_seq_atmost(round_wvars[1] + round_wvars[2], (k_pref + cap_r2) - 2)
    return cnf

def solve_cube(B, k, timeout=600):
    tag = f"CNC_v07_r3_B{B}_k{k}"
    cnf_path = os.path.join(CERT_DIR, f"{tag}.cnf")
    drat_path = os.path.join(CERT_DIR, f"{tag}.drat")
    cnf = build_v07_r3_cube(k, B - k)
    cnf.write_dimacs(cnf_path)
    t0 = time.time()
    try:
        p = subprocess.run([KISSAT, "-q", cnf_path, drat_path], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", time.time() - t0
    dt = time.time() - t0
    if p.returncode == 10:
        if os.path.exists(drat_path): os.remove(drat_path)
        return "SAT", dt
    elif p.returncode == 20:
        t1 = time.time()
        p2 = subprocess.run([DRAT_TRIM, cnf_path, drat_path], capture_output=True, text=True)
        if "s VERIFIED" not in p2.stdout:
            raise RuntimeError(f"DRAT-TRIM FAILED on {tag}")
        print(f"    [DRAT-TRIM VERIFIED {tag} in {time.time()-t1:.2f}s] (kissat {dt:.2f}s)", flush=True)
        return "UNSAT", dt
    raise RuntimeError(f"kissat rc={p.returncode}")

def main():
    B_start = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    B_end   = int(sys.argv[2]) if len(sys.argv) > 2 else 48
    for B in range(B_start, B_end + 1):
        # Order cubes hardest-first (middle k around 30..22 then edges) so we fail fast on SAT/timeout
        ks = sorted(range(22, B), key=lambda k: abs(k - (B - 10)))
        tB = time.time()
        all_unsat = True
        for k in ks:
            st, dt = solve_cube(B, k, timeout=900)
            print(f"  [B={B} k={k:2d} (r2<={B-k:2d})] -> {st} ({dt:.2f}s)", flush=True)
            if st != "UNSAT":
                all_unsat = False
                break
        if all_unsat:
            print(f"==> DRAT-TRIM CNC VERIFIED v07 r=3 B={B} UNSAT in {time.time()-tB:.1f}s (=> W_v07(3 SR) >= {B+1})!", flush=True)
        else:
            print(f"==> Stopped at B={B} (not all UNSAT).", flush=True)
            break

if __name__ == "__main__":
    main()
