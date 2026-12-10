#!/usr/bin/env python3
"""
DRAT-TRIM-certified output-constrained linear trail lower bounds W_lin_out(r=2 SR)
ending at round 13 (DIAGONAL), with 100% FREE input mask Gamma_in!
Covers EVERY secret-key, known-key, related-key, and free-start linear distinguisher.
"""
import os, sys, json, time
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from bench_cubes import build_lin_out
from run_m0_campaign import run_kissat, CERT_DIR

def run_profile(mode, out_type, r=2, start_b=1, max_b=26, per_b_timeout=900):
    sr = (14 - r) % 2  # r=2 => sr=0 (COL then DIAG); r=3 => sr=1 (DIAG, COL, DIAG)
    free_lb = {1: 0, 2: 1, 3: 6}
    res = {"mode": mode, "out_type": out_type, "r": r, "start_round": sr}
    last_unsat = None
    for b in range(start_b, max_b + 1):
        cnf, st, end, rw = build_lin_out(r, mode, out_type, b, start_round=sr, free_lb=free_lb)
        tag = f"linout_{mode}_{out_type}_r{r}_b{b}"
        status, dt, vals, _ = run_kissat(cnf, tag, drat=False, timeout=per_b_timeout)
        print(f"  [{tag}] -> {status:7s} ({dt:.2f}s, vars={cnf.nv})", flush=True)
        if status == "SAT":
            r_w = [sum(vals.get(v, 0) for v in wl) for wl in rw]
            if b > 0:
                cnf2, _, _, _ = build_lin_out(r, mode, out_type, b - 1, start_round=sr, free_lb=free_lb)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_{mode}_{out_type}_r{r}_b{b-1}", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
            res["exact_min"] = b
            res["per_round"] = r_w
            res["drat_verified_lb"] = b - 1
            print(f"==> EXACT LIN_OUT {mode} {out_type} r={r} = {b}, per_round={r_w} [DRAT VERIFIED b={b-1}]", flush=True)
            break
        elif status == "UNSAT":
            last_unsat = b
            if b in (15, 17, 19, 20, 22, 25):
                cnf2, _, _, _ = build_lin_out(r, mode, out_type, b, start_round=sr, free_lb=free_lb)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_{mode}_{out_type}_r{r}_b{b}", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
                res["drat_verified_lb"] = b
        else:
            # Certify last_unsat if not already certified!
            if last_unsat is not None and res.get("drat_verified_lb") != last_unsat:
                cnf2, _, _, _ = build_lin_out(r, mode, out_type, last_unsat, start_round=sr, free_lb=free_lb)
                st2, _, _, ok2 = run_kissat(cnf2, f"CERT_{mode}_{out_type}_r{r}_b{last_unsat}", drat=True, timeout=per_b_timeout * 2)
                assert st2 == "UNSAT" and ok2
                res["drat_verified_lb"] = last_unsat
            res["lower_bound_ge"] = (last_unsat + 1) if last_unsat is not None else b
            print(f"==> BOUND LIN_OUT {mode} {out_type} r={r} >= {res['lower_bound_ge']} [DRAT b={last_unsat}]", flush=True)
            break
    with open(os.path.join(CERT_DIR, f"res_linout_{mode}_{out_type}_r{r}.json"), "w") as f:
        json.dump(res, f, indent=2)
    return res

if __name__ == "__main__":
    group = sys.argv[1]
    if group == "blake":
        run_profile("blake", "blake_128",  r=2, start_b=15, max_b=24, per_b_timeout=900)
        run_profile("blake", "blake_f128", r=2, start_b=15, max_b=30, per_b_timeout=900)
        run_profile("blake", "blake_256",  r=2, start_b=1,  max_b=24, per_b_timeout=900)
    elif group == "chacha":
        run_profile("chacha", "chacha_128", r=2, start_b=1, max_b=24, per_b_timeout=900)
        run_profile("chacha", "chacha_256", r=2, start_b=1, max_b=24, per_b_timeout=900)
