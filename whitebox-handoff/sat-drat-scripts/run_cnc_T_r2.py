#!/usr/bin/env python3
"""
Exact Cube-and-Conquer (disjoint round-0 weight partition + per-cube DRAT-TRIM proofs!)
for W_diff_T(r=2 SR) on BLAKE(m=0) and ChaCha!
For any target bound B, partitions ALL trails with w0 + w1 <= B into disjoint exhaustive cases:
  - w0 == k   (and w1 <= B - k)  for k = 3, 4, ..., K_split - 1
  - w0 >= K_split (and w0 + w1 <= B)
(Note: w0 <= 2 is already DRAT-certified UNSAT by CERT_diff_{mode}_T_r1_b2!)
Every single case is independently DRAT-TRIM verified => 100% machine-checked proof of UNSAT for B!
"""
import os, sys, json, time
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, build_m0_diff
from run_m0_campaign import run_kissat, CERT_DIR

def build_T_r2_cube(mode, B, w0_lo, w0_hi=None):
    """Build diff {mode} T r=2 with total w0+w1 <= B AND w0_lo <= w0 <= w0_hi (or w0 >= w0_lo if w0_hi is None)."""
    cnf, st, end, rw = build_m0_diff(2, mode=mode, init_class="T", bound=B, start_round=0, matsui_lb=None)
    w0, w1 = rw[0], rw[1]
    if w0_hi is not None:
        # w0 <= w0_hi AND w1 <= B - w0_lo
        cnf.add_seq_atmost(w0, w0_hi)
        cnf.add_seq_atmost(w1, B - w0_lo)
    else:
        # w0 >= w0_lo  <=>  w1 <= B - w0_lo  (since w0 + w1 <= B, w0 >= w0_lo => w1 <= B - w0_lo!)
        # Wait: to make the partition strictly sound without assuming w0>=w0_lo separately,
        # ALSO enforce sum(w0) >= w0_lo <=> sum(~w0) <= len(w0) - w0_lo — NO!
        # Wait: even simpler and STRONGER!
        # If we prove:
        #   Case A (k = 0..K-1): (w0 <= K-1) partitioned into exact slices w0 <= hi & w1 <= B - lo?
        #   Careful! For soundness, the union of cube constraints MUST be a tautology given w0 + w1 <= B!
        #   Check tautology: for ANY (w0, w1) with w0 + w1 <= B:
        #     Either w0 <= 2 (ruled out by r=1 cert!)
        #     Or w0 == k for some k in {3..K-1}  (implies w0 <= k AND w1 <= B - k!)
        #     Or w0 >= K                          (implies w1 <= B - K!)
        #   Notice that replacing `w0 == k` by the WEAKER condition `(w0 <= k) AND (w1 <= B - k)`
        #   and replacing `w0 >= K` by the WEAKER condition `(w1 <= B - K)` STILL COVERS 100% OF ALL
        #   SOLUTIONS — if every weakened cube is UNSAT, the original formula is 100% UNSAT!
        #   Let's verify that 1-line proof!
        #   Suppose (w0, w1) satisfies w0 + w1 <= B and w0 >= 3:
        #     - If w0 <= K - 1, let k = w0 in {3..K-1}. Then w0 <= k AND w1 <= B - w0 = B - k!
        #       So (w0, w1) satisfies Cube(k)!
        #     - If w0 >= K, then w1 <= B - w0 <= B - K!
        #       So (w0, w1) satisfies TailCube(K)!
        #   QED! Zero negation encodings, tiny clauses, 100% mathematically airtight!
        cnf.add_seq_atmost(w1, B - w0_lo)
    return cnf

def prove_T_r2(mode, B_start=34, B_max=43, K_split=14, cube_timeout=300):
    res = {"mode": mode, "cubes": {}}
    for B in range(B_start, B_max + 1):
        t0 = time.time()
        all_ok = True
        cube_list = [(k, k) for k in range(3, K_split)] + [(K_split, None)]
        print(f"=== CnC DIFF {mode} T r=2 B={B} ({len(cube_list)} exhaustive cubes, K_split={K_split}) ===", flush=True)
        for lo, hi in cube_list:
            tag = f"CNC_diff_{mode}_T_r2_B{B}_w0_{lo}" + (f"eq" if hi is not None else "ge")
            cnf = build_T_r2_cube(mode, B, lo, hi)
            st, dt, _, ok = run_kissat(cnf, tag, drat=True, timeout=cube_timeout)
            print(f"  [{tag}] -> {st:7s} ({dt:.2f}s, drat={ok})", flush=True)
            if st != "UNSAT" or not ok:
                all_ok = False
                if st == "SAT":
                    print(f"==> EXACT DIFF {mode} T r=2 = {B} (SAT in cube {tag}!)", flush=True)
                    res["exact_min"] = B
                else:
                    print(f"==> TIMEOUT at B={B} in cube {tag}", flush=True)
                    res["lower_bound_ge"] = B
                break
        if not all_ok:
            break
        print(f"==> DRAT-TRIM CNC VERIFIED DIFF {mode} T r=2 B={B} UNSAT in {time.time()-t0:.1f}s (=> W >= {B+1})!", flush=True)
        res["drat_verified_lb"] = B
        res["lower_bound_ge"] = B + 1
        with open(os.path.join(CERT_DIR, f"res_cnc_diff_{mode}_T_r2.json"), "w") as f:
            json.dump(res, f, indent=2)
    with open(os.path.join(CERT_DIR, f"res_cnc_diff_{mode}_T_r2.json"), "w") as f:
        json.dump(res, f, indent=2)

if __name__ == "__main__":
    mode = sys.argv[1]
    prove_T_r2(mode, B_start=34, B_max=43, K_split=15, cube_timeout=450)
