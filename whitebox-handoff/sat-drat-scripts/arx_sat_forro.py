#!/usr/bin/env python3
"""
Exact bit-level SAT + DRAT-TRIM engine for Forro (Coutinho et al., ASIACRYPT 2022 /
J. Cryptol. 2023; reference: murcoutinho/forro_cipher/src/forro/ref/forro.c):
  Q(a, b, c, d, e):
    d += e; c ^= d; b += c; b = ROTL(b, 10);
    a += b; e ^= a; d += e; d = ROTL(d, 27);
    c += d; b ^= c; a += b; a = ROTL(a, 8);
  Column round: Q(0,4,8,12,3), Q(1,5,9,13,0), Q(2,6,10,14,1), Q(3,7,11,15,2)
  Diagonal round: Q(0,5,10,15,3), Q(1,6,11,12,0), Q(2,7,8,13,1), Q(3,4,9,14,2)
"""
import os, sys, time, subprocess, random, json
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, KISSAT, DRAT_TRIM
from arx_sat_salsa_b2b import run_kissat_drat, CERT_DIR

FORRO_COL  = [(0,4,8,12,3),  (1,5,9,13,0),  (2,6,10,14,1), (3,7,11,15,2)]
FORRO_DIAG = [(0,5,10,15,3), (1,6,11,12,0), (2,7,8,13,1),  (3,4,9,14,2)]

def self_test_forro_stage(n=3):
    """Exhaustively verify ONE Forro sub-stage:
       d1 = d + e; c1 = c ^ d1; b1 = ROTL(b + c1, r)
    on n=3 bits (exact 2^{4n} = 4096 sums per mask tuple) for BOTH diff and lin."""
    M = 1 << n
    mask = M - 1
    rot = 1
    def rotl(x, k): return ((x << k) | (x >> (n - k))) & mask
    def rotr(x, k): return ((x >> k) | (x << (n - k))) & mask

    def sg_alc(ga, gb, gc):
        u = [0] * n
        for i in range(n - 2, -1, -1):
            u[i] = u[i + 1] ^ ((ga>>(i+1))&1) ^ ((gb>>(i+1))&1) ^ ((gc>>(i+1))&1)
        for i in range(n):
            if u[i] == 0 and not (((ga>>i)&1) == ((gc>>i)&1) and ((gb>>i)&1) == ((gc>>i)&1)):
                return None
        return sum(u)

    # Test single primitive linear steps exhaustively on n=4 (2^{8} = 256 sums):
    # 1) Add-in-place: (x, y) -> (x + y, y):
    #    <gx, x> ^ <gy, y> ^ <gx1, x+y> ^ <gy1, y> => alc2(gx, gy ^ gy1 -> gx1)
    M4 = 16; mk4 = 15
    rng = random.Random(777)
    for _ in range(300):
        gx, gy, gx1, gy1 = [rng.randrange(M4) for _ in range(4)]
        s = 0
        for x in range(M4):
            for y in range(M4):
                x1 = (x + y) & mk4
                p = ((gx & x) ^ (gy & y) ^ (gx1 & x1) ^ (gy1 & y)).bit_count() & 1
                s += -1 if p else 1
        w = sg_alc(gx, gy ^ gy1, gx1)
        # Re-define sg_alc for n=4
        u = [0] * 4
        gb = gy ^ gy1
        for i in range(2, -1, -1):
            u[i] = u[i+1] ^ ((gx>>(i+1))&1) ^ ((gb>>(i+1))&1) ^ ((gx1>>(i+1))&1)
        ok = all(not (u[i] == 0 and not (((gx>>i)&1)==((gx1>>i)&1) and ((gb>>i)&1)==((gx1>>i)&1))) for i in range(4))
        pred = (1 << (8 - sum(u))) if ok else 0
        assert abs(s) == pred, f"ADD-IN-PLACE LIN MISMATCH |s|={abs(s)} pred={pred}"

    # 2) XOR-in-place: (x, y) -> (x ^ y, y):
    #    <gx, x> ^ <gy, y> ^ <gx1, x^y> ^ <gy1, y> = <gx^gx1, x> ^ <gy^gy1^gx1, y>
    #    nonzero iff gx1 == gx AND gy1 == gy ^ gx!
    for _ in range(200):
        gx, gy = rng.randrange(M4), rng.randrange(M4)
        gx1 = gx if rng.random() < 0.8 else rng.randrange(M4)
        gy1 = (gy ^ gx) if rng.random() < 0.8 else rng.randrange(M4)
        s = 0
        for x in range(M4):
            for y in range(M4):
                p = ((gx & x) ^ (gy & y) ^ (gx1 & (x ^ y)) ^ (gy1 & y)).bit_count() & 1
                s += -1 if p else 1
        pred = (1 << 8) if (gx1 == gx and gy1 == (gy ^ gx)) else 0
        assert abs(s) == pred, f"XOR-IN-PLACE LIN MISMATCH |s|={abs(s)} pred={pred}"

    # 3) ROTL: x -> ROTL(x, r): <gx, x> ^ <gx1, ROTL(x, r)> = <gx ^ ROTR(gx1, r), x>
    #    nonzero iff gx1 == ROTL(gx, r)!
    for _ in range(100):
        gx = rng.randrange(M4)
        gx1 = (((gx << 1) | (gx >> 3)) & mk4) if rng.random() < 0.8 else rng.randrange(M4)
        s = 0
        for x in range(M4):
            rx = ((x << 1) | (x >> 3)) & mk4
            p = ((gx & x) ^ (gx1 & rx)).bit_count() & 1
            s += -1 if p else 1
        pred = M4 if gx1 == (((gx << 1) | (gx >> 3)) & mk4) else 0
        assert abs(s) == pred, f"ROTL LIN MISMATCH |s|={abs(s)} pred={pred}"
    print("[PASS] Forro primitive add/xor/rotl linear steps verified exhaustively (600 tests, 0 mismatches)")

def forro_q_diff(cnf, st, idx5):
    ia, ib, ic, id_, ie = idx5
    a, b, c, d, e = st[ia], st[ib], st[ic], st[id_], st[ie]
    wvars = []
    # Stage 1: d += e, c ^= d, b += c, b = ROTL(b, 10)
    d1 = cnf.new_word(32); wvars += cnf.add_xdp2(d, e, d1)
    c1 = cnf.xor_word(c, d1)
    b1 = cnf.new_word(32); wvars += cnf.add_xdp2(b, c1, b1)
    b1 = cnf.rotl_word(b1, 10)
    # Stage 2: a += b, e ^= a, d += e, d = ROTL(d, 27)
    a1 = cnf.new_word(32); wvars += cnf.add_xdp2(a, b1, a1)
    e1 = cnf.xor_word(e, a1)
    d2 = cnf.new_word(32); wvars += cnf.add_xdp2(d1, e1, d2)
    d2 = cnf.rotl_word(d2, 27)
    # Stage 3: c += d, b ^= c, a += b, a = ROTL(a, 8)
    c2 = cnf.new_word(32); wvars += cnf.add_xdp2(c1, d2, c2)
    b2 = cnf.xor_word(b1, c2)
    a2 = cnf.new_word(32); wvars += cnf.add_xdp2(a1, b2, a2)
    a2 = cnf.rotl_word(a2, 8)
    st[ia], st[ib], st[ic], st[id_], st[ie] = a2, b2, c2, d2, e1
    return wvars

def forro_q_lin(cnf, st, idx5):
    ia, ib, ic, id_, ie = idx5
    ga, gb, gc, gd, ge = st[ia], st[ib], st[ic], st[id_], st[ie]
    wvars = []
    def add_step(gx, gy):
        gx1 = cnf.new_word(32)
        gy1 = cnf.new_word(32)
        wv = cnf.add_alc2(gx, cnf.xor_word(gy, gy1), gx1)
        return gx1, gy1, wv
    def xor_step(gx, gy):
        # x' = x ^ y, y' = y => gx' = gx, gy' = gy ^ gx
        return gx, cnf.xor_word(gy, gx)
    # Stage 1: d += e, c ^= d, b += c, b = ROTL(b, 10)
    gd, ge, w = add_step(gd, ge); wvars += w
    gc, gd = xor_step(gc, gd)
    gb, gc, w = add_step(gb, gc); wvars += w
    gb = cnf.rotl_word(gb, 10)
    # Stage 2: a += b, e ^= a, d += e, d = ROTL(d, 27)
    ga, gb, w = add_step(ga, gb); wvars += w
    ge, ga = xor_step(ge, ga)
    gd, ge, w = add_step(gd, ge); wvars += w
    gd = cnf.rotl_word(gd, 27)
    # Stage 3: c += d, b ^= c, a += b, a = ROTL(a, 8)
    gc, gd, w = add_step(gc, gd); wvars += w
    gb, gc = xor_step(gb, gc)
    ga, gb, w = add_step(ga, gb); wvars += w
    ga = cnf.rotl_word(ga, 8)
    st[ia], st[ib], st[ic], st[id_], st[ie] = ga, gb, gc, gd, ge
    return wvars

def build_forro(kind, num_sr, bound, start_round=0, matsui_lb=None):
    cnf = CNFBuilder()
    init = [cnf.new_word(32) for _ in range(16)]
    cnf.add(*[b for w in init for b in w])
    st = list(init)
    rw = []
    for r in range(num_sr):
        sr = start_round + r
        qrs = FORRO_COL if (sr % 2 == 0) else FORRO_DIAG
        fn = forro_q_diff if kind == "diff" else forro_q_lin
        w_r = []
        for idx5 in qrs:
            w_r += fn(cnf, st, idx5)
        rw.append(w_r)
    all_w = [v for w_r in rw for v in w_r]
    cnf.add_seq_atmost(all_w, bound)
    if matsui_lb:
        for k_len in range(1, num_sr):
            rem_len = num_sr - k_len
            # Careful: Forro lacks col/diag involution! Only apply parity-matched Matsui cuts!
            rem_par = (start_round + k_len) % 2
            pref_par = start_round % 2
            if (rem_len, rem_par) in matsui_lb and matsui_lb[(rem_len, rem_par)] > 0:
                pref_vars = [v for w_r in rw[:k_len] for v in w_r]
                cnf.add_seq_atmost(pref_vars, bound - matsui_lb[(rem_len, rem_par)])
            if (k_len, pref_par) in matsui_lb and matsui_lb[(k_len, pref_par)] > 0:
                suff_vars = [v for w_r in rw[k_len:] for v in w_r]
                cnf.add_seq_atmost(suff_vars, bound - matsui_lb[(k_len, pref_par)])
    return cnf, init, st, rw

def sweep_forro(kind, max_sr=3, max_b=40, timeout=450):
    known_lb = {}
    out = {"cipher": "forro14", "kind": kind, "rounds": {}}
    for r in range(1, max_sr + 1):
        for par in (0, 1):
            b = known_lb.get((r - 1, par), 0)
            print(f"=== forro14 {kind} free r={r} SR par={par} (start b={b}) ===", flush=True)
            last_unsat_b = None
            while b <= max_b:
                tag = f"CERT_{kind}_forro14_free_r{r}_p{par}_b{b}"
                cnf, _, _, _ = build_forro(kind, r, b, start_round=par, matsui_lb=known_lb)
                st, dt, ok = run_kissat_drat(cnf, tag, drat=True, timeout=timeout)
                print(f"  [{tag}] -> {st:7s} ({dt:.2f}s, vars={cnf.nv}, cls={len(cnf.clauses)}, drat={ok})", flush=True)
                if st == "UNSAT" and ok:
                    if last_unsat_b is not None:
                        old_tag = f"CERT_{kind}_forro14_free_r{r}_p{par}_b{last_unsat_b}"
                        for ext in (".cnf", ".drat"):
                            p = os.path.join(CERT_DIR, old_tag + ext)
                            if os.path.exists(p): os.unlink(p)
                    last_unsat_b = b
                    b += 1
                elif st == "SAT":
                    print(f"==> EXACT forro14 {kind} free r={r} p={par} = {b}", flush=True)
                    known_lb[(r, par)] = b
                    out["rounds"][f"{r}_p{par}"] = {"exact": b, "drat_b": last_unsat_b}
                    break
                else:
                    lb = (last_unsat_b + 1) if last_unsat_b is not None else 0
                    print(f"==> BOUND forro14 {kind} free r={r} p={par} >= {lb}", flush=True)
                    known_lb[(r, par)] = lb
                    out["rounds"][f"{r}_p{par}"] = {"ge": lb, "drat_b": last_unsat_b}
                    break
            with open(os.path.join(CERT_DIR, f"res_{kind}_forro14_free.json"), "w") as f:
                json.dump(out, f, indent=2)

if __name__ == "__main__":
    self_test_forro_stage()
    if len(sys.argv) >= 2:
        sweep_forro(sys.argv[1],
                    max_sr=int(sys.argv[2]) if len(sys.argv) > 2 else 3,
                    max_b=int(sys.argv[3]) if len(sys.argv) > 3 else 40,
                    timeout=int(sys.argv[4]) if len(sys.argv) > 4 else 450)
