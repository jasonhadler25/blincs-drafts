#!/usr/bin/env python3
"""
Exact bit-level SAT + DRAT-TRIM solver for W_diff_K(r = 3 SR) on BLAKE(m=0) and ChaCha!
Uses exact DRAT-TRIM-verified prefix & suffix Matsui cuts:
  - Prefix r=1: w0 >= 2       (CERT_diff_{mode}_K_r1_b1)  => w1 + w2 <= B - 2
  - Prefix r=2: w0 + w1 >= 26 (CERT_diff_{mode}_K_r2_b25) => w2 <= B - 26
  - Suffix r=2: w1 + w2 >= 2  (CERT_diff_{mode}_free_r2_b1)
"""
import os, sys, json, time
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import build_m0_diff
from run_m0_campaign import run_kissat, CERT_DIR

def build_K_r3(mode, B):
    cnf, st, end, rw = build_m0_diff(3, mode=mode, init_class="K", bound=B, start_round=0, matsui_lb={1: 0, 2: 2})
    if B - 2 < B: cnf.add_seq_atmost(rw[1] + rw[2], B - 2)
    if B - 26 < 0: cnf.add()
    elif B - 26 < B: cnf.add_seq_atmost(rw[2], B - 26)
    return cnf, rw

def solve_K_r3(mode, B_start=33, B_max=60, per_b_timeout=600):
    res = {"mode": mode}
    last_unsat = None
    for B in range(B_start, B_max + 1):
        cnf, rw = build_K_r3(mode, B)
        tag = f"diff_{mode}_K_r3p_b{B}"
        st, dt, vals, _ = run_kissat(cnf, tag, drat=False, timeout=per_b_timeout)
        print(f"  [{tag}] -> {st:7s} ({dt:.2f}s, vars={cnf.nv})", flush=True)
        if st == "SAT":
            r_w = [sum(vals.get(v, 0) for v in wl) for wl in rw]
            if last_unsat is not None and res.get("drat_verified_lb") != last_unsat:
                cnf2, _ = build_K_r3(mode, last_unsat)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_diff_{mode}_K_r3p_b{last_unsat}", drat=True, timeout=per_b_timeout * 2)
                if st2 == "UNSAT" and ok2: res["drat_verified_lb"] = last_unsat
            res["exact_min"] = B; res["per_round"] = r_w
            print(f"==> EXACT DIFF {mode} K r=3 = {B}, per_r={r_w} [DRAT b={res.get('drat_verified_lb')}]", flush=True)
            break
        elif st == "UNSAT":
            last_unsat = B
            if dt > 40 or B in (36, 40, 44, 48, 52):
                cnf2, _ = build_K_r3(mode, B)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_diff_{mode}_K_r3p_b{B}", drat=True, timeout=per_b_timeout * 2)
                if st2 == "UNSAT" and ok2: res["drat_verified_lb"] = B
        else:
            if last_unsat is not None and res.get("drat_verified_lb") != last_unsat:
                cnf2, _ = build_K_r3(mode, last_unsat)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_diff_{mode}_K_r3p_b{last_unsat}", drat=True, timeout=per_b_timeout * 2)
                if st2 == "UNSAT" and ok2: res["drat_verified_lb"] = last_unsat
            res["lower_bound_ge"] = (last_unsat + 1) if last_unsat is not None else B
            print(f"==> BOUND DIFF {mode} K r=3 >= {res['lower_bound_ge']} [DRAT b={res.get('drat_verified_lb')}]", flush=True)
            break
        with open(os.path.join(CERT_DIR, f"res_diff_{mode}_K_r3p.json"), "w") as f:
            json.dump(res, f, indent=2)
    with open(os.path.join(CERT_DIR, f"res_diff_{mode}_K_r3p.json"), "w") as f:
        json.dump(res, f, indent=2)

if __name__ == "__main__":
    solve_K_r3("blake", 33)
    solve_K_r3("chacha", 33)
