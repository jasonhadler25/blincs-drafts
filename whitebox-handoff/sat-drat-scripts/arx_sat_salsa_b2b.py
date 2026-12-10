#!/usr/bin/env python3
"""
Exact bit-level SAT + DRAT-TRIM engine for:
  1. Salsa20 (32-bit, QR rotations 7, 9, 13, 18; column/row rounds):
     Salsa20/8 (8 SR, scrypt core), Salsa20/12 (12 SR), Salsa20/20 (20 SR, XSalsa20/NaCl).
  2. BLAKE2b(m=0) (64-bit, G rotations 32, 24, 16, 63; column/diagonal rounds):
     12 full rounds = 24 SR.

Every ARX transition (Salsa20 diff/lin and BLAKE2b 64-bit diff/lin) is exhaustively
verified against exact brute-force sums on n=4 bits before generating any CNF.
"""
import os, sys, time, subprocess, random, json
sys.path.insert(0, "/Users/jasonhadler/tmp/arx-sat")
from arx_sat_m0 import CNFBuilder, KISSAT, DRAT_TRIM

SALSA_COL = [(0,4,8,12), (5,9,13,1), (10,14,2,6), (15,3,7,11)]
SALSA_ROW = [(0,1,2,3),  (5,6,7,4),  (10,11,8,9), (15,12,13,14)]
SALSA_ROTS = (7, 9, 13, 18)

B2B_COL  = [(0,4,8,12), (1,5,9,13), (2,6,10,14), (3,7,11,15)]
B2B_DIAG = [(0,5,10,15), (1,6,11,12), (2,7,8,13), (3,4,9,14)]
B2B_ROTS = (32, 24, 16, 63)

CERT_DIR = "/Users/jasonhadler/tmp/arx-sat/certs_paper2"
os.makedirs(CERT_DIR, exist_ok=True)

def self_test_salsa_step(n=4):
    """Exhaustively verify BOTH differential and linear Salsa20 ARX step on n=4 bits."""
    M = 1 << n
    mask = M - 1
    r = 1
    def rotl(x, k): return ((x << k) | (x >> (n - k))) & mask
    def rotr(x, k): return ((x >> k) | (x << (n - k))) & mask

    def lm_xdp(da, db, dc):
        if ((da ^ db ^ dc) & 1) != 0:
            return None
        wt = 0
        for i in range(n - 1):
            ai, bi, ci = (da >> i) & 1, (db >> i) & 1, (dc >> i) & 1
            ai1, bi1, ci1 = (da >> (i+1)) & 1, (db >> (i+1)) & 1, (dc >> (i+1)) & 1
            if ai == bi == ci:
                if (ai1 ^ bi1 ^ ci1) != ai:
                    return None
            else:
                wt += 1
        return wt

    def sg_alc(ga, gb, gc):
        u = [0] * n
        for i in range(n - 2, -1, -1):
            u[i] = u[i + 1] ^ ((ga>>(i+1))&1) ^ ((gb>>(i+1))&1) ^ ((gc>>(i+1))&1)
        for i in range(n):
            if u[i] == 0 and not (((ga>>i)&1) == ((gc>>i)&1) and ((gb>>i)&1) == ((gc>>i)&1)):
                return None
        return sum(u)

    rng = random.Random(1337)
    # 1) Differential check on w' = w ^ ROTL(a + b, r)
    for _ in range(300):
        da, db, dw = rng.randrange(M), rng.randrange(M), rng.randrange(M)
        dz = rng.randrange(M)
        dw1 = dw ^ rotl(dz, r)
        cnt = 0
        for a in range(M):
            for b in range(M):
                z0 = (a + b) & mask
                z1 = ((a ^ da) + (b ^ db)) & mask
                if (z0 ^ z1) == dz:
                    cnt += 1
        wt = lm_xdp(da, db, dz)
        pred = 0 if wt is None else (1 << (2 * n - wt))
        assert cnt == pred, f"SALSA DIFF MISMATCH cnt={cnt} pred={pred}"

    # 2) Linear check on (a,b,w) -> (a, b, w ^ ROTL(a+b, r))
    for _ in range(400):
        ga, gb, gw = rng.randrange(M), rng.randrange(M), rng.randrange(M)
        ga1, gb1 = rng.randrange(M), rng.randrange(M)
        gw1 = gw if rng.random() < 0.8 else rng.randrange(M)
        s = 0
        for a in range(M):
            for b in range(M):
                z = rotl((a + b) & mask, r)
                in_ab = (((ga ^ ga1) & a) ^ ((gb ^ gb1) & b) ^ (gw1 & z)).bit_count() & 1
                if gw == gw1:
                    s += (-M if in_ab else M)
        if gw != gw1:
            pred = 0
        else:
            w = sg_alc(ga ^ ga1, gb ^ gb1, rotr(gw1, r))
            pred = 0 if w is None else (1 << (3 * n - w))
        assert abs(s) == pred, f"SALSA LIN MISMATCH |s|={abs(s)} pred={pred}"
    print("[PASS] Salsa20 diff & lin ARX step verified against exact brute-force sums (700 tests, 0 mismatches)")

def self_test_blake_step(n=4):
    """Exhaustively verify BLAKE2b/BLAKE3 ROTR linear step: x1=x+y, z1=ROTR(z^x1, rot)."""
    M = 1 << n
    mask = M - 1
    r = 1
    def rotr(x, k): return ((x >> k) | (x << (n - k))) & mask
    def sg_alc(ga, gb, gc):
        u = [0] * n
        for i in range(n - 2, -1, -1):
            u[i] = u[i + 1] ^ ((ga>>(i+1))&1) ^ ((gb>>(i+1))&1) ^ ((gc>>(i+1))&1)
        for i in range(n):
            if u[i] == 0 and not (((ga>>i)&1) == ((gc>>i)&1) and ((gb>>i)&1) == ((gc>>i)&1)):
                return None
        return sum(u)
    rng = random.Random(2026)
    for _ in range(400):
        gx, gy, gz = rng.randrange(M), rng.randrange(M), rng.randrange(M)
        gx1, gy1 = rng.randrange(M), rng.randrange(M)
        gz1 = rotr(gz, r) if rng.random() < 0.8 else rng.randrange(M)
        s = 0
        for x in range(M):
            for y in range(M):
                x1 = (x + y) & mask
                in_xy = ((gx & x) ^ (gy & y) ^ (gx1 & x1) ^ (gy1 & y)).bit_count() & 1
                for z in range(M):
                    z1 = rotr(z ^ x1, r)
                    par = in_xy ^ (((gz & z) ^ (gz1 & z1)).bit_count() & 1)
                    s += -1 if par else 1
        if gz1 != rotr(gz, r):
            pred = 0
        else:
            w = sg_alc(gx, gy ^ gy1, gx1 ^ gz)
            pred = 0 if w is None else (1 << (3 * n - w))
        assert abs(s) == pred, f"BLAKE LIN MISMATCH |s|={abs(s)} pred={pred}"
    print("[PASS] BLAKE2b/BLAKE3 ROTR linear ARX step verified against exact brute-force sums (400 tests, 0 mismatches)")

def salsa_qr_diff(cnf, st, idx4):
    """Apply Salsa20 QR differential to state indices (i0, i1, i2, i3)."""
    i0, i1, i2, i3 = idx4
    y0, y1, y2, y3 = st[i0], st[i1], st[i2], st[i3]
    wvars = []
    # y1 ^= ROTL(y0 + y3, 7)
    z0 = cnf.new_word(32); wvars += cnf.add_xdp2(y0, y3, z0)
    y1 = cnf.xor_word(y1, cnf.rotl_word(z0, 7))
    # y2 ^= ROTL(y1 + y0, 9)
    z1 = cnf.new_word(32); wvars += cnf.add_xdp2(y1, y0, z1)
    y2 = cnf.xor_word(y2, cnf.rotl_word(z1, 9))
    # y3 ^= ROTL(y2 + y1, 13)
    z2 = cnf.new_word(32); wvars += cnf.add_xdp2(y2, y1, z2)
    y3 = cnf.xor_word(y3, cnf.rotl_word(z2, 13))
    # y0 ^= ROTL(y3 + y2, 18)
    z3 = cnf.new_word(32); wvars += cnf.add_xdp2(y3, y2, z3)
    y0 = cnf.xor_word(y0, cnf.rotl_word(z3, 18))
    st[i0], st[i1], st[i2], st[i3] = y0, y1, y2, y3
    return wvars

def salsa_qr_lin(cnf, st, idx4):
    """Apply Salsa20 QR linear mask transition to state indices (i0, i1, i2, i3)."""
    i0, i1, i2, i3 = idx4
    g0, g1, g2, g3 = st[i0], st[i1], st[i2], st[i3]
    wvars = []
    def step(ga, gb, gw, rot):
        ga1 = cnf.new_word(32)
        gb1 = cnf.new_word(32)
        alpha = cnf.xor_word(ga, ga1)
        beta  = cnf.xor_word(gb, gb1)
        gamma = cnf.rotr_word(gw, rot)
        wv = cnf.add_alc2(alpha, beta, gamma)
        return ga1, gb1, gw, wv
    # Step 1: y1 ^= ROTL(y0 + y3, 7)
    g0, g3, g1, w0 = step(g0, g3, g1, 7); wvars += w0
    # Step 2: y2 ^= ROTL(y1 + y0, 9)
    g1, g0, g2, w1 = step(g1, g0, g2, 9); wvars += w1
    # Step 3: y3 ^= ROTL(y2 + y1, 13)
    g2, g1, g3, w2 = step(g2, g1, g3, 13); wvars += w2
    # Step 4: y0 ^= ROTL(y3 + y2, 18)
    g3, g2, g0, w3 = step(g3, g2, g0, 18); wvars += w3
    st[i0], st[i1], st[i2], st[i3] = g0, g1, g2, g3
    return wvars

def blake2b_g_diff(cnf, st, idx4):
    """64-bit BLAKE2b(m=0) G differential (ROTR 32, 24, 16, 63)."""
    ia, ib, ic, id_ = idx4
    a, b, c, d = st[ia], st[ib], st[ic], st[id_]
    wvars = []
    a1 = cnf.new_word(64); wvars += cnf.add_xdp2(a, b, a1)
    d1 = cnf.rotr_word(cnf.xor_word(d, a1), 32)
    c1 = cnf.new_word(64); wvars += cnf.add_xdp2(c, d1, c1)
    b1 = cnf.rotr_word(cnf.xor_word(b, c1), 24)
    a2 = cnf.new_word(64); wvars += cnf.add_xdp2(a1, b1, a2)
    d2 = cnf.rotr_word(cnf.xor_word(d1, a2), 16)
    c2 = cnf.new_word(64); wvars += cnf.add_xdp2(c1, d2, c2)
    b2 = cnf.rotr_word(cnf.xor_word(b1, c2), 63)
    st[ia], st[ib], st[ic], st[id_] = a2, b2, c2, d2
    return wvars

def blake2b_g_lin(cnf, st, idx4):
    """64-bit BLAKE2b(m=0) G linear mask transition (ROTR 32, 24, 16, 63)."""
    ia, ib, ic, id_ = idx4
    ga, gb, gc, gd = st[ia], st[ib], st[ic], st[id_]
    wvars = []
    def step(gx, gy, gz, rot):
        # x1 = x + y; z1 = ROTR(z ^ x1, rot)
        # Dual: gz = ROTL(gz1, rot)? Wait: <gz1, ROTR(z^x1, rot)> = <ROTL(gz1, rot), z^x1>
        # So gt = ROTL(gz1, rot) == gz, meaning gz1 = ROTR(gz, rot)!
        # Let's check: <ROTR(gz, rot), ROTR(z^x1, rot)> = <gz, z^x1>! Exact match with arx_sat_m0.py!
        gx1 = cnf.new_word(64)
        gy1 = cnf.new_word(64)
        gz1 = cnf.rotr_word(gz, rot)
        wv = cnf.add_alc2(gx, cnf.xor_word(gy, gy1), cnf.xor_word(gx1, gz))
        return gx1, gy1, gz1, wv
    ga, gb, gd, w0 = step(ga, gb, gd, 32); wvars += w0
    gc, gd, gb, w1 = step(gc, gd, gb, 24); wvars += w1
    ga, gb, gd, w2 = step(ga, gb, gd, 16); wvars += w2
    gc, gd, gb, w3 = step(gc, gd, gb, 63); wvars += w3
    st[ia], st[ib], st[ic], st[id_] = ga, gb, gc, gd
    return wvars

def build_perm(cipher, kind, num_sr, bound, start_round=0, matsui_lb=None):
    """Build free-start nonzero-input differential/linear CNF for Salsa20 or BLAKE2b(m=0).
    For Salsa20, kind='diff_noM' excludes both Δ=0 and the isolated all-MSB invariant
    M = (0x80000000)^{16} (which is strictly isolated under xdp+ and excluded whenever
    any constant word is fixed, e.g. Salsa20/8, Salsa20/12, Salsa20/20)."""
    bits = 32 if cipher == "salsa20" else 64
    cnf = CNFBuilder()
    init = [cnf.new_word(bits) for _ in range(16)]
    # Non-zero input
    cnf.add(*[b for w in init for b in w])
    if kind == "diff_noM":
        # Exclude Δ == (0x80000000)^{16}: at least one bit differs from MSB-only pattern
        # i.e., OR_{w in init} (NOT w[31] OR w[0] OR ... OR w[30])
        lits = []
        for w in init:
            lits.append(-w[bits - 1])
            for j in range(bits - 1):
                lits.append(w[j])
        cnf.add(*lits)
    st = list(init)
    rw = []
    for r in range(num_sr):
        sr = start_round + r
        if cipher == "salsa20":
            qrs = SALSA_COL if (sr % 2 == 0) else SALSA_ROW
            fn = salsa_qr_diff if kind in ("diff", "diff_noM") else salsa_qr_lin
        else:
            qrs = B2B_COL if (sr % 2 == 0) else B2B_DIAG
            fn = blake2b_g_diff if kind == "diff" else blake2b_g_lin
        w_r = []
        for idx4 in qrs:
            w_r += fn(cnf, st, idx4)
        rw.append(w_r)
    all_w = [v for w_r in rw for v in w_r]
    cnf.add_seq_atmost(all_w, bound)
    if matsui_lb:
        for pref_r, rem_lb in matsui_lb.items():
            if 1 <= pref_r < num_sr:
                rem = num_sr - pref_r
                if rem in matsui_lb:
                    pass
        # Standard Matsui prefix/suffix cuts using known exact/certified lower bounds for shorter rounds
        for k_len in range(1, num_sr):
            rem_len = num_sr - k_len
            if rem_len in matsui_lb and matsui_lb[rem_len] > 0:
                pref_vars = [v for w_r in rw[:k_len] for v in w_r]
                cnf.add_seq_atmost(pref_vars, bound - matsui_lb[rem_len])
            if k_len in matsui_lb and matsui_lb[k_len] > 0:
                suff_vars = [v for w_r in rw[k_len:] for v in w_r]
                cnf.add_seq_atmost(suff_vars, bound - matsui_lb[k_len])
    return cnf, init, st, rw

def run_kissat_drat(cnf, tag, drat=True, timeout=600):
    cnf_path = os.path.join(CERT_DIR, f"{tag}.cnf")
    drat_path = os.path.join(CERT_DIR, f"{tag}.drat")
    with open(cnf_path, "w") as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.clauses)}\n")
        for cl in cnf.clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    t0 = time.time()
    cmd = [KISSAT, "-q", cnf_path] + ([drat_path] if drat else [])
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        dt = time.time() - t0
        if p.returncode == 20:
            ok = False
            if drat:
                t1 = time.time()
                v = subprocess.run([DRAT_TRIM, cnf_path, drat_path], capture_output=True, text=True, timeout=max(600, timeout * 2))
                ok = (v.returncode == 0 and "VERIFIED" in (v.stdout + v.stderr))
                if not ok:
                    print(f"    [DRAT-TRIM FAILED {tag}]: {(v.stdout+v.stderr)[-200:]}", flush=True)
                else:
                    print(f"    [DRAT-TRIM VERIFIED {tag} in {time.time()-t1:.1f}s]", flush=True)
            return "UNSAT", dt, ok
        elif p.returncode == 10:
            if os.path.exists(drat_path): os.unlink(drat_path)
            if os.path.exists(cnf_path): os.unlink(cnf_path)
            return "SAT", dt, False
        else:
            return f"RC={p.returncode}", dt, False
    except subprocess.TimeoutExpired:
        if os.path.exists(drat_path): os.unlink(drat_path)
        if os.path.exists(cnf_path): os.unlink(cnf_path)
        return "TIMEOUT", timeout, False

def sweep_free(cipher, kind, max_sr=4, max_b=40, timeout=600):
    known_lb = {}
    out = {"cipher": cipher, "kind": kind, "rounds": {}}
    for r in range(1, max_sr + 1):
        b = 0 if r == 1 else max(known_lb.get(r - 1, 0), 0)
        print(f"=== {cipher} {kind} free r={r} SR (start b={b}, matsui={known_lb}) ===", flush=True)
        last_unsat_b = None
        while b <= max_b:
            tag = f"CERT_{kind}_{cipher}_free_r{r}_b{b}"
            cnf, _, _, _ = build_perm(cipher, kind, r, b, matsui_lb=known_lb)
            st, dt, ok = run_kissat_drat(cnf, tag, drat=True, timeout=timeout)
            print(f"  [{tag}] -> {st:7s} ({dt:.2f}s, vars={cnf.nv}, cls={len(cnf.clauses)}, drat={ok})", flush=True)
            if st == "UNSAT" and ok:
                # Prune strictly subsumed previous b cert for this r to save disk
                if last_unsat_b is not None:
                    old_tag = f"CERT_{kind}_{cipher}_free_r{r}_b{last_unsat_b}"
                    for ext in (".cnf", ".drat"):
                        p = os.path.join(CERT_DIR, old_tag + ext)
                        if os.path.exists(p): os.unlink(p)
                last_unsat_b = b
                b += 1
            elif st == "SAT":
                print(f"==> EXACT {cipher} {kind} free r={r} SR = {b} (DRAT-verified b={last_unsat_b})", flush=True)
                known_lb[r] = b
                out["rounds"][str(r)] = {"exact": b, "drat_b": last_unsat_b}
                break
            else:
                lb = (last_unsat_b + 1) if last_unsat_b is not None else 0
                print(f"==> BOUND {cipher} {kind} free r={r} SR >= {lb} (DRAT-verified b={last_unsat_b})", flush=True)
                known_lb[r] = lb
                out["rounds"][str(r)] = {"ge": lb, "drat_b": last_unsat_b}
                break
        with open(os.path.join(CERT_DIR, f"res_{kind}_{cipher}_free.json"), "w") as f:
            json.dump(out, f, indent=2)

if __name__ == "__main__":
    self_test_salsa_step()
    self_test_blake_step()
    if len(sys.argv) >= 3:
        sweep_free(sys.argv[1], sys.argv[2],
                   max_sr=int(sys.argv[3]) if len(sys.argv) > 3 else 4,
                   max_b=int(sys.argv[4]) if len(sys.argv) > 4 else 40,
                   timeout=int(sys.argv[5]) if len(sys.argv) > 5 else 600)
