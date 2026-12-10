#!/usr/bin/env python3
"""
Exact bit-level SAT engine for differential (Lipmaa-Moriai xdp+) and linear
(Wallen/Schulte-Geers alc+) cryptanalysis of 32-bit ARX quarter-round permutations:
  - mode='chacha': RFC 8439 ChaCha (ROTL 16, 12, 8, 7)
  - mode='blake':  f_B3(m=0) / BLAKE2s(m=0) (ROTR 16, 12, 8, 7)
"""
import os, sys, time, subprocess, math, random

KISSAT = "/Users/jasonhadler/tmp/arx-sat/kissat/build/kissat"
DRAT_TRIM = "/Users/jasonhadler/tmp/arx-sat/drat-trim/drat-trim"

def self_test_linear_qr_step(n=4):
    """Exhaustively verify the linear mask transition of ONE ARX step against 2^{3n} sums."""
    M = 1 << n
    mask = M - 1
    r = 1
    def rotl(x, k): return ((x << k) | (x >> (n - k))) & mask
    def rotr(x, k): return ((x >> k) | (x << (n - k))) & mask

    def sg_alc(a, b, c):
        u = [0] * n
        for i in range(n - 2, -1, -1):
            u[i] = u[i + 1] ^ ((a>>(i+1))&1) ^ ((b>>(i+1))&1) ^ ((c>>(i+1))&1)
        for i in range(n):
            if u[i] == 0 and not (((a>>i)&1) == ((c>>i)&1) and ((b>>i)&1) == ((c>>i)&1)):
                return None
        return sum(u)

    rng = random.Random(42)
    tested = 0
    for _ in range(400):
        ga = rng.randrange(M)
        gb = rng.randrange(M)
        gb1 = rng.randrange(M)
        gd1 = rng.randrange(M)
        ga1 = rng.randrange(M)
        gt = rotr(gd1, r)
        gd = gt if rng.random() < 0.8 else rng.randrange(M)
        s = 0
        for a in range(M):
            for b in range(M):
                a1 = (a + b) & mask
                in_ab = ((ga & a) ^ (gb & b)).bit_count() & 1
                out_ab = ((ga1 & a1) ^ (gb1 & b)).bit_count() & 1
                for d in range(M):
                    d1 = rotl(d ^ a1, r)
                    par = in_ab ^ out_ab ^ (((gd & d) ^ (gd1 & d1)).bit_count() & 1)
                    s += -1 if par else 1
        if gd != gt:
            pred = 0
        else:
            w = sg_alc(ga, gb ^ gb1, ga1 ^ gt)
            pred = 0 if w is None else (1 << (3 * n - w))
        assert abs(s) == pred, f"MISMATCH |s|={abs(s)} pred={pred}"
        tested += 1
    print(f"[PASS] Linear ARX step verified against exact 2^12 sums ({tested} tests, 0 mismatches)")

class CNFBuilder:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def new_var(self):
        self.nv += 1
        return self.nv

    def new_word(self, bits=32):
        return [self.new_var() for _ in range(bits)]

    def add(self, *lits):
        self.clauses.append(list(lits))

    def fix_zero(self, v):
        self.add(-v)

    def eq(self, a, b):
        self.add(-a, b)
        self.add(a, -b)

    def xor2(self, a, b, c):
        self.add(-a, -b, -c)
        self.add( a,  b, -c)
        self.add( a, -b,  c)
        self.add(-a,  b,  c)

    def xor_word(self, A, B):
        C = self.new_word(len(A))
        for a, b, c in zip(A, B, C):
            self.xor2(a, b, c)
        return C

    def rotl_word(self, A, k):
        n = len(A)
        return [A[(j - k) % n] for j in range(n)]

    def rotr_word(self, A, k):
        n = len(A)
        return [A[(j + k) % n] for j in range(n)]

    def add_xdp2(self, A, B, C):
        """Lipmaa-Moriai exact xdp2+(A, B -> C) on 32-bit words."""
        n = len(A)
        a0, b0, c0 = A[0], B[0], C[0]
        self.add( a0,  b0, -c0)
        self.add( a0, -b0,  c0)
        self.add(-a0,  b0,  c0)
        self.add(-a0, -b0, -c0)
        wvars = []
        for i in range(n - 1):
            ai, bi, ci = A[i], B[i], C[i]
            ai1, bi1, ci1 = A[i + 1], B[i + 1], C[i + 1]
            self.add(ai, bi, ci,  ai1,  bi1, -ci1)
            self.add(ai, bi, ci,  ai1, -bi1,  ci1)
            self.add(ai, bi, ci, -ai1,  bi1,  ci1)
            self.add(ai, bi, ci, -ai1, -bi1, -ci1)
            self.add(-ai, -bi, -ci,  ai1,  bi1,  ci1)
            self.add(-ai, -bi, -ci,  ai1, -bi1, -ci1)
            self.add(-ai, -bi, -ci, -ai1,  bi1, -ci1)
            self.add(-ai, -bi, -ci, -ai1, -bi1,  ci1)
            wi = self.new_var()
            wvars.append(wi)
            self.add( ai,  bi,  ci, -wi)
            self.add(-ai, -bi, -ci, -wi)
            self.add(-ai,  bi, wi)
            self.add( ai, -bi, wi)
            self.add(-ai,  ci, wi)
            self.add( ai, -ci, wi)
        return wvars

    def add_alc2(self, A, B, C):
        """Wallen/Schulte-Geers exact alc2+(A, B -> C) on 32-bit words."""
        n = len(A)
        u = [self.new_var() for _ in range(n - 1)]
        self.eq(A[n - 1], C[n - 1])
        self.eq(B[n - 1], C[n - 1])
        self.eq(u[n - 2], A[n - 1])
        for i in range(n - 3, -1, -1):
            t1 = self.new_var()
            t2 = self.new_var()
            self.xor2(u[i + 1], A[i + 1], t1)
            self.xor2(B[i + 1], C[i + 1], t2)
            self.xor2(t1, t2, u[i])
        for i in range(n - 1):
            ui, ai, bi, ci = u[i], A[i], B[i], C[i]
            self.add(ui, -ai,  ci)
            self.add(ui,  ai, -ci)
            self.add(ui, -bi,  ci)
            self.add(ui,  bi, -ci)
        return u

    def add_seq_atmost(self, lits, k):
        """Sinz sequential counter: sum(lits) <= k."""
        n = len(lits)
        if k < 0:
            self.add()
            return None
        if k == 0:
            for x in lits:
                self.add(-x)
            return None
        if n <= k:
            return None
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        self.add(-lits[0], s[0][0])
        for j in range(1, k):
            self.add(-s[0][j])
        for i in range(1, n - 1):
            self.add(-lits[i], s[i][0])
            self.add(-s[i - 1][0], s[i][0])
            for j in range(1, k):
                self.add(-lits[i], -s[i - 1][j - 1], s[i][j])
                self.add(-s[i - 1][j], s[i][j])
            self.add(-lits[i], -s[i - 1][k - 1])
        self.add(-lits[n - 1], -s[n - 2][k - 1])
        return s

    def write_dimacs(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.nv} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")

COL_QRS = [(0,4,8,12), (1,5,9,13), (2,6,10,14), (3,7,11,15)]
DIAG_QRS = [(0,5,10,15), (1,6,11,12), (2,7,8,13), (3,4,9,14)]

def build_m0_diff(rounds, mode="chacha", init_class="free", bound=10, start_round=0, matsui_lb=None):
    cnf = CNFBuilder()
    rot = cnf.rotl_word if mode == "chacha" else cnf.rotr_word
    state = [cnf.new_word(32) for _ in range(16)]
    if init_class == "free": active_words = list(range(16))
    elif init_class == "K": active_words = list(range(4, 12))
    elif init_class == "T": active_words = list(range(12, 16))
    elif init_class == "KT": active_words = list(range(4, 16))
    else: raise ValueError(init_class)

    for w in range(16):
        if w not in active_words:
            for bit in state[w]: cnf.fix_zero(bit)

    cnf.add(*[bit for w in active_words for bit in state[w]])
    # 4-way column-shift symmetry break: at least one nonzero bit in column 0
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

    all_w = [v for rw in round_wvars for v in rw]
    s = cnf.add_seq_atmost(all_w, bound)
    if matsui_lb is not None and s is not None:
        idx = 0
        for r_idx in range(rounds - 1):
            idx += len(round_wvars[r_idx])
            rem = rounds - (r_idx + 1)
            if rem in matsui_lb:
                cap = bound - matsui_lb[rem]
                if cap < 0: cnf.add()
                elif cap < bound: cnf.add(-s[idx - 1][cap])
    return cnf, state, cur, round_wvars

def build_m0_lin(rounds, mode="chacha", init_class="free", bound=10, start_round=0, matsui_lb=None):
    cnf = CNFBuilder()
    rot = cnf.rotl_word if mode == "chacha" else cnf.rotr_word
    state = [cnf.new_word(32) for _ in range(16)]
    if init_class == "free": active_words = list(range(16))
    elif init_class == "K": active_words = list(range(4, 12))
    elif init_class == "T": active_words = list(range(12, 16))
    elif init_class == "KT": active_words = list(range(4, 16))
    else: raise ValueError(init_class)

    for w in range(16):
        if w not in active_words:
            for bit in state[w]: cnf.fix_zero(bit)

    cnf.add(*[bit for w in active_words for bit in state[w]])
    cnf.add(*[bit for w in active_words if (w & 3) == 0 for bit in state[w]])

    def lin_step(ga, gb, gd, rrot):
        gt = gd
        gd1 = rot(gt, rrot)
        ga1 = cnf.new_word(32)
        gb1 = cnf.new_word(32)
        gb_add = cnf.xor_word(gb, gb1)
        ga1_raw = cnf.xor_word(ga1, gt)
        uvars = cnf.add_alc2(ga, gb_add, ga1_raw)
        return ga1, gb1, gd1, uvars

    round_wvars = []
    cur = list(state)
    for r in range(rounds):
        qrs = COL_QRS if ((start_round + r) % 2 == 0) else DIAG_QRS
        rw = []
        nxt = [None] * 16
        for ia, ib, ic, id_ in qrs:
            a, b, c, d = cur[ia], cur[ib], cur[ic], cur[id_]
            a1, b, d1, u1 = lin_step(a, b, d, 16); rw.extend(u1)
            c1, d1, b1, u2 = lin_step(c, d1, b, 12); rw.extend(u2)
            a2, b1, d2, u3 = lin_step(a1, b1, d1, 8); rw.extend(u3)
            c2, d2, b2, u4 = lin_step(c1, d2, b1, 7); rw.extend(u4)
            nxt[ia], nxt[ib], nxt[ic], nxt[id_] = a2, b2, c2, d2
        cur = nxt
        round_wvars.append(rw)

    all_w = [v for rw in round_wvars for v in rw]
    s = cnf.add_seq_atmost(all_w, bound)
    if matsui_lb is not None and s is not None:
        idx = 0
        for r_idx in range(rounds - 1):
            idx += len(round_wvars[r_idx])
            rem = rounds - (r_idx + 1)
            if rem in matsui_lb:
                cap = bound - matsui_lb[rem]
                if cap < 0: cnf.add()
                elif cap < bound: cnf.add(-s[idx - 1][cap])
    return cnf, state, cur, round_wvars

def solve_cnf(cnf, tag, verify_drat=False, timeout=None):
    cnf_path = f"/Users/jasonhadler/tmp/arx-sat/work_{tag}.cnf"
    drat_path = f"/Users/jasonhadler/tmp/arx-sat/work_{tag}.drat"
    cnf.write_dimacs(cnf_path)
    cmd = [KISSAT, "-q", cnf_path] + ([drat_path] if verify_drat else [])
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    dt = time.time() - t0
    if p.returncode == 10:
        vals = {}
        for line in p.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v != 0: vals[abs(v)] = 1 if v > 0 else 0
        return "SAT", dt, vals, None
    elif p.returncode == 20:
        drat_ok = None
        if verify_drat:
            p2 = subprocess.run([DRAT_TRIM, cnf_path, drat_path], capture_output=True, text=True)
            drat_ok = ("s VERIFIED" in p2.stdout)
            if not drat_ok:
                raise RuntimeError(f"DRAT-TRIM FAILED on {tag}: {p2.stdout} {p2.stderr}")
        return "UNSAT", dt, None, drat_ok
    else:
        raise RuntimeError(f"kissat rc={p.returncode}: {p.stderr}")

def extract_word(vals, wvars):
    x = 0
    for i, v in enumerate(wvars):
        if vals.get(v, 0): x |= (1 << i)
    return x

def find_exact_min(kind, rounds, mode, init_class="free", start_bound=0, start_round=0, matsui_lb=None, verify_drat=True):
    b = start_bound
    while True:
        if kind == "diff":
            cnf, st, end, rw = build_m0_diff(rounds, mode, init_class, b, start_round, matsui_lb)
        else:
            cnf, st, end, rw = build_m0_lin(rounds, mode, init_class, b, start_round, matsui_lb)
        tag = f"{kind}_{mode}_{init_class}_r{rounds}_s{start_round}_b{b}"
        status, dt, vals, drat_ok = solve_cnf(cnf, tag, verify_drat=verify_drat)
        print(f"  [{kind:4s} {mode:6s} {init_class:4s} r={rounds} sr={start_round}] b={b:3d} -> {status:5s} ({dt:.2f}s)" + (f" [DRAT VERIFIED]" if drat_ok else ""), flush=True)
        if status == "SAT":
            in_words = [extract_word(vals, w) for w in st]
            out_words = [extract_word(vals, w) for w in end]
            r_weights = [sum(vals.get(v, 0) for v in wlist) for wlist in rw]
            return b, in_words, out_words, r_weights
        b += 1

if __name__ == "__main__":
    self_test_linear_qr_step(4)
    if len(sys.argv) > 1 and sys.argv[1] == "smoke":
        for kind in ["diff", "lin"]:
            for mode in ["chacha", "blake"]:
                lb = {}
                for r in [1, 2, 3]:
                    start_b = lb.get(r - 1, 0)
                    w, in_w, out_w, r_w = find_exact_min(kind, r, mode, "free", start_bound=start_b, matsui_lb=lb, verify_drat=True)
                    lb[r] = w
                    print(f"==> EXACT {kind.upper()} {mode.upper()} r={r} SR: min_w = {w}, per_round={r_w}, active_in={[(i,hex(x)) for i,x in enumerate(in_w) if x]}")
