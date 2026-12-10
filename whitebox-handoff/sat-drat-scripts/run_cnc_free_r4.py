#!/usr/bin/env python3
"""
Exact Cube-and-Conquer (disjoint half-pair (w01, w23) covering partition + per-cube DRAT-TRIM!)
for W_diff_free(r=4 SR) on BLAKE(m=0) and ChaCha!

Soundness covering lemma (to be mechanized in Lean 4):
  Let w01 = w0 + w1, w23 = w2 + w3. Since every 2-SR trail has weight >= 2
  (DRAT-certified by CERT_diff_{mode}_free_r2_b1), any 4-SR trail with w01 + w23 <= B
  satisfies 2 <= w01 <= B - 2. Taking k = w01 in {2, ..., B - 2} satisfies:
      (w01 <= k) AND (w23 <= B - k) AND (w01 + w23 <= B).
  Wait: we can group adjacent k into slices [lo, hi] where (w01 <= hi) AND (w23 <= B - lo) —
  OR take exact single-integer slices k = 2..B-2 (25 slices for B=26..29!).
  If EVERY slice k in {2..B-2} is DRAT-TRIM-verified UNSAT, then W_diff_free(4 SR) >= B + 1!
  Wait: even tighter! We ALSO include exact Matsui cuts from r=3 (w0+w1+w2 <= B, w1+w2+w3 <= B ->
  w0 <= B-12 and w3 <= B-12, since r=3 exact = 12 DRAT-certified!).
"""
import os, sys, json, time
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import build_m0_diff
from run_m0_campaign import run_kissat, CERT_DIR

def build_free_r4_cube(mode, B, k):
    """Build diff {mode} free r=4 with total <= B, w0+w1 <= k, w2+w3 <= B-k,
    plus exact Matsui cuts: w0 <= B-12, w3 <= B-12 (since r=3 exact=12 DRAT-certified)."""
    matsui_lb = {1: 0, 2: 2, 3: 12}
    cnf, st, end, rw = build_m0_diff(4, mode=mode, init_class="free", bound=B, start_round=0, matsui_lb=matsui_lb)
    w01 = rw[0] + rw[1]
    w23 = rw[2] + rw[3]
    cnf.add_seq_atmost(w01, k)
    cnf.add_seq_atmost(w23, B - k)
    # Note: prefix Matsui cut w0 <= B - 12 (and w0+w1 <= B - 2) is enforced inside build_m0_diff via matsui_lb;
    # here we add the symmetric suffix Matsui cut: w3 <= B - 12 (since w0+w1+w2 >= 12).
    if B - 12 < B:
        cnf.add_seq_atmost(rw[3], B - 12)
    return cnf

def prove_free_r4(mode, B_start=26, B_max=30, cube_timeout=450):
    res = {"mode": mode}
    for B in range(B_start, B_max + 1):
        t0 = time.time()
        all_ok = True
        # Order cubes from center outward (hardest first -> fail fast if timeout!)
        ks = sorted(range(2, B - 1), key=lambda x: abs(x - B / 2))
        print(f"=== CnC DIFF {mode} free r=4 B={B} ({len(ks)} exhaustive cubes, hardest-first) ===", flush=True)
        for k in ks:
            tag = f"CNC_diff_{mode}_free_r4_B{B}_k{k}"
            cnf = build_free_r4_cube(mode, B, k)
            st, dt, _, ok = run_kissat(cnf, tag, drat=True, timeout=cube_timeout)
            print(f"  [{tag}] -> {st:7s} ({dt:.2f}s, drat={ok})", flush=True)
            if st != "UNSAT" or not ok:
                all_ok = False
                if st == "SAT":
                    print(f"==> EXACT DIFF {mode} free r=4 = {B} (SAT in {tag}!)", flush=True)
                    res["exact_min"] = B
                else:
                    print(f"==> TIMEOUT at B={B} in {tag}", flush=True)
                    res["lower_bound_ge"] = B
                break
        if not all_ok:
            break
        print(f"==> DRAT-TRIM CNC VERIFIED DIFF {mode} free r=4 B={B} UNSAT in {time.time()-t0:.1f}s (=> W >= {B+1})!", flush=True)
        res["drat_verified_lb"] = B
        res["lower_bound_ge"] = B + 1
        with open(os.path.join(CERT_DIR, f"res_cnc_diff_{mode}_free_r4.json"), "w") as f:
            json.dump(res, f, indent=2)
    with open(os.path.join(CERT_DIR, f"res_cnc_diff_{mode}_free_r4.json"), "w") as f:
        json.dump(res, f, indent=2)

if __name__ == "__main__":
    mode = sys.argv[1]
    b_start = int(sys.argv[2]) if len(sys.argv) > 2 else 26
    prove_free_r4(mode, B_start=b_start, B_max=30, cube_timeout=750)
