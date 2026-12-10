#!/usr/bin/env python3
"""
Matsui-prefix + suffix accelerated exact SAT/DRAT prover for Transparent-Box BLINCS-0x66:
  1. v03_r2: exact 2-SR min weight of Delta v[0..3] != 0 (already DRAT-verified >= 27, w0 >= 6!)
  2. v03_r3: 3-SR lower bound of Delta v[0..3] != 0 using DRAT-verified prefix bounds (w0 >= 6, w0+w1 >= lb2)
     AND suffix bounds (w1+w2 >= 2, w2 >= 1) — 100% sound Matsui pruning!
  3. v07_r3: 3-SR lower bound of Delta v[0..7] != 0 using DRAT-verified prefix bounds (w0 >= 2, w0+w1 >= 22
     from CERT_diff_blake_v07_r{1_b1,2_b21}) AND suffix bounds (w1+w2 >= 2, w2 >= 1)!
"""
import os, sys, time, subprocess
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS, KISSAT, DRAT_TRIM

CERT_DIR = "/Users/jasonhadler/tmp/arx-sat/certs_0x66"
os.makedirs(CERT_DIR, exist_ok=True)
BLAKE_FREE_LB = {1: 1, 2: 2, 3: 12, 4: 30}

def build_prefixed_diff(rounds, active_words, bound, prefix_lb=None, suffix_lb=None):
    """Build exact differential CNF with sound Matsui prefix AND suffix bounds.
    prefix_lb: dict mapping k -> min weight of rounds 0..k-1 (from DRAT-verified certs!).
    suffix_lb: dict mapping rem -> min weight of last `rem` rounds (from DRAT-verified certs!)."""
    cnf = CNFBuilder()
    rot = cnf.rotr_word
    state = [cnf.new_word(32) for _ in range(16)]
    for w in range(16):
        if w not in active_words:
            for bit in state[w]:
                cnf.fix_zero(bit)
    cnf.add(*[bit for w in active_words for bit in state[w]])
    # Lossless 4-way column-cyclic symmetry break (col 0 active)
    cnf.add(*[bit for w in active_words if (w & 3) == 0 for bit in state[w]])

    round_wvars = []
    cur = list(state)
    for r in range(rounds):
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

    all_w = [v for rw in round_wvars for v in rw]
    s = cnf.add_seq_atmost(all_w, bound)
    if s is not None:
        idx = 0
        for r_idx in range(rounds - 1):
            idx += len(round_wvars[r_idx])
            k_pref = r_idx + 1
            rem = rounds - k_pref
            # Suffix bound: sum(0..k_pref-1) <= bound - suffix_lb[rem]
            if suffix_lb and rem in suffix_lb:
                cap = bound - suffix_lb[rem]
                if cap < 0: cnf.add()
                elif cap < bound: cnf.add(-s[idx - 1][cap])
            # Sound Matsui prefix lower bound:
            # Since sum(0..k_pref-1) >= L and sum(0..rounds-1) <= bound,
            # we MUST have sum(k_pref..rounds-1) <= bound - L!
            if prefix_lb and k_pref in prefix_lb:
                L = prefix_lb[k_pref]
                rem_vars = [v for rw in round_wvars[k_pref:] for v in rw]
                cnf.add_seq_atmost(rem_vars, bound - L)
    return cnf, state, cur, round_wvars

def solve_cert(cnf, tag, drat=True, timeout=600):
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
            if not ok: raise RuntimeError(f"DRAT-TRIM FAILED on {tag}")
            print(f"    [DRAT-TRIM VERIFIED {tag} in {time.time()-t1:.2f}s]", flush=True)
        return "UNSAT", dt, None, ok
    raise RuntimeError(f"kissat rc={p.returncode}")

def main():
    mode = sys.argv[1]
    if mode == "v03_pipeline":
        # Step 1: finish exact v03 r=2 (already certified >= 27 via CERT_v03_r2_b26!)
        lb2 = 27
        for b in range(27, 45):
            cnf, st, end, rw = build_prefixed_diff(2, [0,1,2,3], b, prefix_lb={1: 6}, suffix_lb=BLAKE_FREE_LB)
            status, dt, vals, ok = solve_cert(cnf, f"CERT_v03_r2_b{b}", drat=True, timeout=300)
            print(f"[v03 r=2] b={b:2d} -> {status:7s} ({dt:.2f}s) drat={ok}", flush=True)
            if status == "SAT":
                print("  EXACT v03 r=2 =", b, "per_round=", [sum(vals.get(v,0) for v in w) for w in rw], flush=True)
                lb2 = b
                break
            if status == "TIMEOUT":
                break
            lb2 = b + 1
        print(f"==> Proceeding to v03 r=3 with certified prefix_lb={{1: 6, 2: {lb2}}}!", flush=True)
        # Step 2: climb v03 r=3 with exact prefix Matsui bounds!
        for b in range(max(44, lb2 + 12), 75):
            cnf, st, end, rw = build_prefixed_diff(3, [0,1,2,3], b, prefix_lb={1: 6, 2: lb2}, suffix_lb=BLAKE_FREE_LB)
            status, dt, vals, ok = solve_cert(cnf, f"CERT_v03_r3_p_b{b}", drat=True, timeout=600)
            print(f"[v03 r=3 prefixed] b={b:2d} -> {status:7s} ({dt:.2f}s) drat={ok}", flush=True)
            if status == "SAT":
                print("  EXACT v03 r=3 =", b, "per_round=", [sum(vals.get(v,0) for v in w) for w in rw], flush=True)
                break
            if status == "TIMEOUT":
                break
    elif mode == "v07_r3":
        # Uses ALREADY DRAT-verified CERT_diff_blake_v07_r{1_b1,2_b21} -> prefix_lb={1: 2, 2: 22}!
        for b in range(34, 65):
            cnf, st, end, rw = build_prefixed_diff(3, list(range(8)), b, prefix_lb={1: 2, 2: 22}, suffix_lb=BLAKE_FREE_LB)
            status, dt, vals, ok = solve_cert(cnf, f"CERT_v07_r3_p_b{b}", drat=True, timeout=600)
            print(f"[v07 r=3 prefixed] b={b:2d} -> {status:7s} ({dt:.2f}s) drat={ok}", flush=True)
            if status == "SAT":
                print("  EXACT v07 r=3 =", b, "per_round=", [sum(vals.get(v,0) for v in w) for w in rw], flush=True)
                break
            if status == "TIMEOUT":
                break

if __name__ == "__main__":
    main()
