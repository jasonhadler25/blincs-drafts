#!/usr/bin/env python3
"""
Exact DRAT-TRIM prover for BLINCS-0x67[BLAKE3] white-box breakthroughs:
  1. `v47` (K = P_L || (x ^ P_R): Delta v[0..3] = 0, Delta v[4..7] != 0, Delta v[8..15] = 0):
     Proves exact r=1 = 4, r=2 = 26 (DRAT b=25), and r=3 >= 44..48 via Matsui + CnC!
  2. `v07` (C_2 Call 2: Delta v[0..7] != 0, Delta v[8..15] = 0) r=3 via lossless 5-way
     active-column partition ({0}, {0,1}, {0,2}, {0,1,2}, {0,1,2,3}) + (w0, w1, w2) cubes!
"""
import os, sys, time, subprocess
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, COL_QRS, DIAG_QRS, KISSAT, DRAT_TRIM

CERT_DIR = "/Users/jasonhadler/tmp/arx-sat/certs_0x67"
os.makedirs(CERT_DIR, exist_ok=True)

def build_m0_blake(active_words, sym_words, n_sr, B=None, active_cols=None, exact_cols=False,
                   w0_cap=None, w01_cap=None, w2_cap=None, matsui_lb=None):
    cnf = CNFBuilder()
    rot = cnf.rotr_word
    state = [cnf.new_word(32) for _ in range(16)]
    for w in range(16):
        if w not in active_words:
            for bit in state[w]:
                cnf.fix_zero(bit)
    if active_cols is not None:
        # Force columns in active_cols to be non-zero in active_words, and columns outside to be ZERO!
        for c in range(4):
            col_bits = [bit for w in (c, c + 4) if w in active_words for bit in state[w]]
            if c in active_cols:
                cnf.add(*col_bits)
            elif exact_cols:
                for bit in col_bits:
                    cnf.fix_zero(bit)
    else:
        cnf.add(*[bit for w in active_words for bit in state[w]])
        if sym_words:
            cnf.add(*[bit for w in sym_words for bit in state[w]])

    rw_all = []
    cur = list(state)
    for r in range(n_sr):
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
        rw_all.append(rw)

    if B is not None:
        cnf.add_seq_atmost([v for rw in rw_all for v in rw], B)
    if w0_cap is not None:
        cnf.add_seq_atmost(rw_all[0], w0_cap)
    if w01_cap is not None:
        cnf.add_seq_atmost(rw_all[0] + rw_all[1], w01_cap)
    if w2_cap is not None and n_sr >= 3:
        cnf.add_seq_atmost(rw_all[2], w2_cap)
    if matsui_lb and B is not None:
        # 100% SOUND Matsui cuts for 3 SR (r0, r1, r2):
        #   - Prefix r0 >= r0_lb         ==> suffix (r1 + r2) <= B - r0_lb
        #   - Prefix (r0 + r1) >= r01_lb ==> suffix r2        <= B - r01_lb
        #   - Suffix (r1 + r2) >= 2 (free 2-SR LB = 2!) ==> prefix r0 <= B - 2
        if n_sr == 2 and 1 in matsui_lb:
            # For 2 SR: prefix r0 >= r0_lb ==> r1 <= B - r0_lb (NO cut on r0 since free 1-SR LB = 0!)
            if B - matsui_lb[1] >= 0:
                cnf.add_seq_atmost(rw_all[1], B - matsui_lb[1])
        elif n_sr == 3:
            if 1 in matsui_lb and B - matsui_lb[1] >= 0:
                cnf.add_seq_atmost(rw_all[1] + rw_all[2], B - matsui_lb[1])
            if 2 in matsui_lb and B - matsui_lb[2] >= 0:
                cnf.add_seq_atmost(rw_all[2], B - matsui_lb[2])
            if B - 2 >= 0:
                cnf.add_seq_atmost(rw_all[0], B - 2)
    return cnf

def run_cert(cnf, tag, drat=True, timeout=600):
    cnf_path = os.path.join(CERT_DIR, f"{tag}.cnf")
    drat_path = os.path.join(CERT_DIR, f"{tag}.drat")
    cnf.write_dimacs(cnf_path)
    cmd = [KISSAT, "-q", cnf_path, drat_path] if drat else [KISSAT, "-q", cnf_path]
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        for fp in (cnf_path, drat_path):
            if os.path.exists(fp): os.unlink(fp)
        return "TIMEOUT", time.time() - t0, False
    dt = time.time() - t0
    if p.returncode == 10:
        for fp in (cnf_path, drat_path):
            if os.path.exists(fp): os.unlink(fp)
        return "SAT", dt, False
    if p.returncode == 20:
        if not drat:
            os.unlink(cnf_path)
            return "UNSAT", dt, False
        t1 = time.time()
        p2 = subprocess.run([DRAT_TRIM, cnf_path, drat_path], capture_output=True, text=True)
        ok = "s VERIFIED" in p2.stdout
        if ok:
            print(f"    [DRAT-TRIM VERIFIED {tag} in {time.time()-t1:.1f}s] (kissat {dt:.1f}s)", flush=True)
        else:
            print(f"    [DRAT-TRIM FAIL {tag}]: {p2.stdout[-200:]}", flush=True)
        return "UNSAT", dt, ok
    raise RuntimeError(f"kissat rc={p.returncode}")

def run_v47():
    # 1. Exact r=1 (b=3 UNSAT) & r=2 (b=25 UNSAT, b=26 SAT)
    print("=== v47 r=1 DRAT ===", flush=True)
    cnf = build_m0_blake([4,5,6,7], [4], 1, B=3)
    st, dt, ok = run_cert(cnf, "CERT_diff_blake_v47_r1_b3", drat=True, timeout=60)
    print(f"  v47 r=1 b=3 -> {st} ({dt:.2f}s, drat={ok})", flush=True)

    print("=== v47 r=2 DRAT (b=25) ===", flush=True)
    cnf = build_m0_blake([4,5,6,7], [4], 2, B=25, matsui_lb={1: 4})
    st, dt, ok = run_cert(cnf, "CERT_diff_blake_v47_r2_b25", drat=True, timeout=900)
    print(f"  v47 r=2 b=25 -> {st} ({dt:.2f}s, drat={ok})", flush=True)

    # 2. v47 r=3 via lossless 5-way active-column split!
    print("=== v47 r=3 5-col split ===", flush=True)
    col_cases = [
        ("c1", [0], 4),
        ("c2adj", [0, 1], 8),
        ("c2opp", [0, 2], 8),
        ("c3", [0, 1, 2], 12),
        ("c4", [0, 1, 2, 3], 16),
    ]
    for B in range(38, 49):
        print(f"--- Testing v47 r=3 B={B} (target >= {B+1}) ---", flush=True)
        all_unsat = True
        for cname, cols, r0_lb in col_cases:
            tag = f"CERT_diff_blake_v47_r3_B{B}_{cname}"
            cnf = build_m0_blake([4,5,6,7], None, 3, B=B, active_cols=cols, exact_cols=True,
                                 matsui_lb={1: r0_lb, 2: 26})
            st, dt, ok = run_cert(cnf, tag, drat=True, timeout=600)
            print(f"  [v47 r=3 B={B} {cname}] -> {st} ({dt:.1f}s, drat={ok})", flush=True)
            if not (st == "UNSAT" and ok):
                all_unsat = False
                if st == "SAT":
                    print(f"==> EXACT v47 r=3 <= {B} (SAT on {cname})!", flush=True)
                    return
                break
        if all_unsat:
            print(f"==> DRAT-VERIFIED BOUND v47 r=3 >= {B+1} (all 5 column cases UNSAT)!!", flush=True)
        else:
            break

def run_v07_5col():
    # Exact 5-way active-column partition for v07 r=3 (each active col has w0 >= 2)
    # First probe per-case SAT upper bound quickly, then prove B=43 (target >= 44 -> C_2 >= 128b!)
    col_cases = [
        ("c1", [0], 2),
        ("c2adj", [0, 1], 4),
        ("c2opp", [0, 2], 4),
        ("c3", [0, 1, 2], 6),
        ("c4", [0, 1, 2, 3], 8),
    ]
    print("=== v07 r=3 5-col split (probe B=38..45) ===", flush=True)
    # First check c1 (most likely tightest minimum weight!) from B=36..48
    for cname, cols, r0_lb in col_cases:
        for B in (36, 38, 40, 42, 43, 44, 46):
            tag = f"CERT_diff_blake_v07_r3_B{B}_{cname}"
            cnf = build_m0_blake(list(range(8)), None, 3, B=B, active_cols=cols, exact_cols=True,
                                 matsui_lb={1: r0_lb, 2: 22})
            st, dt, ok = run_cert(cnf, tag, drat=True, timeout=450)
            print(f"  [v07 r=3 B={B} {cname}] -> {st} ({dt:.1f}s, drat={ok})", flush=True)
            if st == "SAT":
                print(f"  --> {cname} SAT at B={B}", flush=True)
                break
            if st == "TIMEOUT":
                break

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "v47"
    if mode == "v47":
        run_v47()
    elif mode == "v07":
        run_v07_5col()
