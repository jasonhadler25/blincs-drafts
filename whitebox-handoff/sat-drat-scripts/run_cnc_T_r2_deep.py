#!/usr/bin/env python3
"""Continue CnC for DIFF {mode} T r=2 with finer K_split=22 (reusing any already-verified cubes!)."""
import os, sys, json, time
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from run_cnc_T_r2 import build_T_r2_cube
from run_m0_campaign import run_kissat, CERT_DIR

def prove_deep(mode, B_start=36, B_max=43, K_split=22, cube_timeout=600):
    res_path = os.path.join(CERT_DIR, f"res_cnc_diff_{mode}_T_r2_deep.json")
    res = {"mode": mode}
    for B in range(B_start, B_max + 1):
        t0 = time.time()
        all_ok = True
        cube_list = [(k, k) for k in range(3, K_split)] + [(K_split, None)]
        print(f"=== CnC-DEEP DIFF {mode} T r=2 B={B} (K_split={K_split}) ===", flush=True)
        for lo, hi in cube_list:
            tag = f"CNC_diff_{mode}_T_r2_B{B}_w0_{lo}" + ("eq" if hi is not None else "ge")
            drat_path = os.path.join(CERT_DIR, f"{tag}.drat")
            cnf_path = os.path.join(CERT_DIR, f"{tag}.cnf")
            # Audit 6b L3 guard: ONLY reuse an existing eq cube after re-verifying with drat-trim!
            if hi is not None and os.path.exists(drat_path) and os.path.getsize(drat_path) > 0 and os.path.exists(cnf_path):
                import subprocess
                chk = subprocess.run(["/Users/jasonhadler/tmp/arx-sat/drat-trim/drat-trim", cnf_path, drat_path],
                                     capture_output=True, text=True)
                if chk.returncode == 0 and "VERIFIED" in chk.stdout:
                    print(f"  [{tag}] -> REUSED & RE-VERIFIED EXISTING DRAT CERT", flush=True)
                    continue
            cnf = build_T_r2_cube(mode, B, lo, hi)
            st, dt, _, ok = run_kissat(cnf, tag, drat=True, timeout=cube_timeout)
            print(f"  [{tag}] -> {st:7s} ({dt:.2f}s, drat={ok})", flush=True)
            if st != "UNSAT" or not ok:
                all_ok = False
                if st == "SAT":
                    print(f"==> EXACT DIFF {mode} T r=2 = {B} (SAT in {tag}!)", flush=True)
                    res["exact_min"] = B
                else:
                    print(f"==> TIMEOUT at B={B} in {tag}", flush=True)
                    res["lower_bound_ge"] = B
                break
        if not all_ok:
            break
        print(f"==> DRAT-TRIM CNC VERIFIED DIFF {mode} T r=2 B={B} UNSAT in {time.time()-t0:.1f}s (=> W >= {B+1})!", flush=True)
        res["drat_verified_lb"] = B
        res["lower_bound_ge"] = B + 1
        with open(res_path, "w") as f:
            json.dump(res, f, indent=2)
    with open(res_path, "w") as f:
        json.dump(res, f, indent=2)

if __name__ == "__main__":
    prove_deep(sys.argv[1], int(sys.argv[2]), 43, 22, 600)
