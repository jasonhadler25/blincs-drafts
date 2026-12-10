#!/usr/bin/env python3
"""
Exact bit-level SAT/DRAT probes for Transparent-Box BLINCS-0x66 (100% m=0 unmodified BLAKE3):
  - v03:  Delta v[0..3] != 0, Delta v[4..15] = 0  (B3_16(x || P_16, "", t))
  - v47:  Delta v[4..7] != 0, Delta v[0..3,8..15] = 0 (B3_16(P_16 || x, "", t))
  - v07:  Delta v[0..7] != 0, Delta v[8..15] = 0  (B3_16(R || u, "", t_1) / B3_32(cv_sub, "", t))
  - coll128: Delta(s[0..3] ^ s[8..11]) = 0 after r SR ending at SR 13 (start_round = 14 - r)
"""
import os, sys, time, subprocess
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS, KISSAT, DRAT_TRIM, extract_word

CERT_DIR = "/Users/jasonhadler/tmp/arx-sat/certs_0x66"
os.makedirs(CERT_DIR, exist_ok=True)

# Proven Matsui free-start lower bounds for blake m=0 (DRAT verified!):
BLAKE_FREE_LB = {1: 1, 2: 2, 3: 12, 4: 30}

def build_custom_diff(rounds, active_words, bound, start_round=0, out_coll128=False, matsui_lb=None):
    cnf = CNFBuilder()
    rot = cnf.rotr_word
    state = [cnf.new_word(32) for _ in range(16)]
    for w in range(16):
        if w not in active_words:
            for bit in state[w]:
                cnf.fix_zero(bit)
    cnf.add(*[bit for w in active_words for bit in state[w]])
    # Lossless 4-way column-cyclic symmetry break (col 0 active) — valid because active_words & out_coll128 are col-shift invariant!
    cnf.add(*[bit for w in active_words if (w & 3) == 0 for bit in state[w]])

    round_wvars = []
    cur = list(state)
    for r in range(rounds):
        qrs = COL_QRS if ((start_round + r) % 2 == 0) else DIAG_QRS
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

    if out_coll128:
        # 128-bit folded output collision: cur[i] == cur[i+8] for i in 0..3
        for i in range(4):
            for bit in range(32):
                cnf.eq(cur[i][bit], cur[i + 8][bit])

    all_w = [v for rw in round_wvars for v in rw]
    s = cnf.add_seq_atmost(all_w, bound)
    if matsui_lb is not None and s is not None:
        idx = 0
        for r_idx in range(rounds - 1):
            idx += len(round_wvars[r_idx])
            rem = rounds - (r_idx + 1)
            if rem in matsui_lb:
                cap = bound - matsui_lb[rem]
                if cap < 0:
                    cnf.add()
                elif cap < bound:
                    cnf.add(-s[idx - 1][cap])
    return cnf, state, cur, round_wvars

def solve_and_cert(cnf, tag, drat=True, timeout=600):
    cnf_path = os.path.join(CERT_DIR, f"{tag}.cnf")
    drat_path = os.path.join(CERT_DIR, f"{tag}.drat")
    cnf.write_dimacs(cnf_path)
    cmd = [KISSAT, "-q", cnf_path] + ([drat_path] if drat else [])
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", time.time() - t0, None, False
    dt = time.time() - t0
    if p.returncode == 10:
        if os.path.exists(drat_path): os.remove(drat_path)
        vals = {}
        for line in p.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v != 0: vals[abs(v)] = 1 if v > 0 else 0
        return "SAT", dt, vals, False
    elif p.returncode == 20:
        ok = False
        if drat:
            t1 = time.time()
            p2 = subprocess.run([DRAT_TRIM, cnf_path, drat_path], capture_output=True, text=True)
            ok = ("s VERIFIED" in p2.stdout)
            if not ok:
                raise RuntimeError(f"DRAT-TRIM FAILED on {tag}")
            print(f"    [DRAT-TRIM VERIFIED {tag} in {time.time()-t1:.2f}s]", flush=True)
        return "UNSAT", dt, None, ok
    else:
        raise RuntimeError(f"kissat rc={p.returncode}")

def run_task(task):
    if task == "v03_r12":
        for r, sb in [(1, 0), (2, 10)]:
            lb = BLAKE_FREE_LB if r >= 2 else None
            b = sb
            while True:
                cnf, st, end, rw = build_custom_diff(r, [0,1,2,3], b, start_round=0, matsui_lb=lb)
                status, dt, vals, ok = solve_and_cert(cnf, f"CERT_v03_r{r}_b{b}", drat=True, timeout=300)
                print(f"[v03 r={r}] b={b:2d} -> {status:7s} ({dt:.2f}s) drat={ok}", flush=True)
                if status == "SAT":
                    print("  per_round:", [sum(vals.get(v,0) for v in w) for w in rw], flush=True)
                    break
                if status == "TIMEOUT": break
                b += 1
    elif task == "v47_r12":
        for r, sb in [(1, 0), (2, 10)]:
            lb = BLAKE_FREE_LB if r >= 2 else None
            b = sb
            while True:
                cnf, st, end, rw = build_custom_diff(r, [4,5,6,7], b, start_round=0, matsui_lb=lb)
                status, dt, vals, ok = solve_and_cert(cnf, f"CERT_v47_r{r}_b{b}", drat=True, timeout=300)
                print(f"[v47 r={r}] b={b:2d} -> {status:7s} ({dt:.2f}s) drat={ok}", flush=True)
                if status == "SAT":
                    print("  per_round:", [sum(vals.get(v,0) for v in w) for w in rw], flush=True)
                    break
                if status == "TIMEOUT": break
                b += 1
    elif task == "coll128_r123":
        for r, sb in [(1, 0), (2, 4), (3, 14)]:
            # Note: matsui_lb applies to remaining suffix ONLY if unconstrained; for out_coll128,
            # suffix is MORE constrained than free, so BLAKE_FREE_LB is a 100% sound lower bound on any remaining suffix!
            b = sb
            while True:
                cnf, st, end, rw = build_custom_diff(r, list(range(16)), b, start_round=14-r, out_coll128=True, matsui_lb=BLAKE_FREE_LB)
                status, dt, vals, ok = solve_and_cert(cnf, f"CERT_coll128_r{r}_b{b}", drat=True, timeout=600)
                print(f"[coll128 r={r}] b={b:2d} -> {status:7s} ({dt:.2f}s) drat={ok}", flush=True)
                if status == "SAT":
                    print("  per_round:", [sum(vals.get(v,0) for v in w) for w in rw], flush=True)
                    break
                if status == "TIMEOUT": break
                b += 1
    elif task in ("v03_r3", "v47_r3", "v07_r3"):
        aw = {"v03_r3": [0,1,2,3], "v47_r3": [4,5,6,7], "v07_r3": list(range(8))}[task]
        sb = {"v03_r3": 36, "v47_r3": 36, "v07_r3": 30}[task]
        b = sb
        while True:
            cnf, st, end, rw = build_custom_diff(3, aw, b, start_round=0, matsui_lb=BLAKE_FREE_LB)
            status, dt, vals, ok = solve_and_cert(cnf, f"CERT_{task}_b{b}", drat=True, timeout=900)
            print(f"[{task}] b={b:2d} -> {status:7s} ({dt:.2f}s) drat={ok}", flush=True)
            if status == "SAT":
                print("  per_round:", [sum(vals.get(v,0) for v in w) for w in rw], flush=True)
                break
            if status == "TIMEOUT": break
            b += 1

if __name__ == "__main__":
    run_task(sys.argv[1])
