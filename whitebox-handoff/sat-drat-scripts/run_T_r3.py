#!/usr/bin/env python3
"""
Exact bit-level SAT + DRAT-TRIM solver for W_diff_T(r = 3 SR) on BLAKE(m=0) and ChaCha!
Uses exact DRAT-TRIM-verified prefix & suffix Matsui cuts:
  - Prefix r=1: w0 >= 3       (CERT_diff_{mode}_T_r1_b2)       => w1 + w2 <= B - 3
  - Prefix r=2: w0 + w1 >= 37 (CNC_diff_{mode}_T_r2_B36_*)     => w2 <= B - 37
  - Suffix r=2: w1 + w2 >= 2  (CERT_diff_{mode}_free_r2_b1)    => w0 <= B - 2
Note: because w0 + w1 >= 37, w2 <= B - 37 is enforced directly via add_seq_atmost(rw[2], B - 37)!
"""
import os, sys, json, time
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import build_m0_diff
from run_m0_campaign import run_kissat, CERT_DIR

def build_T_r3(mode, B):
    matsui_lb = {1: 0, 2: 2}
    cnf, st, end, rw = build_m0_diff(3, mode=mode, init_class="T", bound=B, start_round=0, matsui_lb=matsui_lb)
    # Prefix cut w0 >= 3 => w1 + w2 <= B - 3
    if B - 3 < B:
        cnf.add_seq_atmost(rw[1] + rw[2], B - 3)
    # Prefix cut w0 + w1 >= 37 => w2 <= B - 37!
    if B - 37 < 0:
        cnf.add()
    elif B - 37 < B:
        cnf.add_seq_atmost(rw[2], B - 37)
    return cnf, rw

def solve_T_r3(mode, B_start=38, B_max=70, per_b_timeout=600):
    res = {"mode": mode}
    last_unsat = None
    for B in range(B_start, B_max + 1):
        cnf, rw = build_T_r3(mode, B)
        tag = f"diff_{mode}_T_r3_b{B}"
        st, dt, vals, _ = run_kissat(cnf, tag, drat=False, timeout=per_b_timeout)
        print(f"  [{tag}] -> {st:7s} ({dt:.2f}s, vars={cnf.nv})", flush=True)
        if st == "SAT":
            r_w = [sum(vals.get(v, 0) for v in wl) for wl in rw]
            if last_unsat is not None and res.get("drat_verified_lb") != last_unsat:
                cnf2, _ = build_T_r3(mode, last_unsat)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_diff_{mode}_T_r3_b{last_unsat}", drat=True, timeout=per_b_timeout * 2)
                if st2 == "UNSAT" and ok2: res["drat_verified_lb"] = last_unsat
            res["exact_min"] = B; res["per_round"] = r_w
            print(f"==> EXACT DIFF {mode} T r=3 = {B}, per_r={r_w} [DRAT b={res.get('drat_verified_lb')}]", flush=True)
            break
        elif st == "UNSAT":
            last_unsat = B
            if dt > 40 or B in (45, 50, 55, 60, 62, 65):
                cnf2, _ = build_T_r3(mode, B)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_diff_{mode}_T_r3_b{B}", drat=True, timeout=per_b_timeout * 2)
                if st2 == "UNSAT" and ok2: res["drat_verified_lb"] = B
        else:
            if last_unsat is not None and res.get("drat_verified_lb") != last_unsat:
                cnf2, _ = build_T_r3(mode, last_unsat)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_diff_{mode}_T_r3_b{last_unsat}", drat=True, timeout=per_b_timeout * 2)
                if st2 == "UNSAT" and ok2: res["drat_verified_lb"] = last_unsat
            res["lower_bound_ge"] = (last_unsat + 1) if last_unsat is not None else B
            print(f"==> BOUND DIFF {mode} T r=3 >= {res['lower_bound_ge']} [DRAT b={res.get('drat_verified_lb')}]", flush=True)
            break
        with open(os.path.join(CERT_DIR, f"res_diff_{mode}_T_r3.json"), "w") as f:
            json.dump(res, f, indent=2)
    with open(os.path.join(CERT_DIR, f"res_diff_{mode}_T_r3.json"), "w") as f:
        json.dump(res, f, indent=2)

if __name__ == "__main__":
    solve_T_r3(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 38)
