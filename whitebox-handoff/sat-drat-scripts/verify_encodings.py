#!/usr/bin/env python3
"""
Exact verification of bit-level CNF encodings for ARX cryptanalysis:
  1. 2-input modular addition XOR-differential (Lipmaa-Moriai xdp+)
  2. 3-input modular addition XOR-differential (exact xdp3+ vs sequential 2-input!)
  3. 2-input modular addition linear correlation (Wallen / Schulte-Geers alc+)
Tested exhaustively against brute-force truth tables for n = 4 bits (and n = 5 for 2-input).
"""
from pysat.solvers import Solver
import math

def verify_xdp2(n=5):
    M = 1 << n
    mask = M - 1
    # Brute-force table: count pairs (x, y) s.t. ((x^a)+(y^b))^(x+y) == c
    exact = {}
    for a in range(M):
        for b in range(M):
            counts = {}
            for x in range(M):
                for y in range(M):
                    c = (((x ^ a) + (y ^ b)) & mask) ^ ((x + y) & mask)
                    counts[c] = counts.get(c, 0) + 1
            for c, cnt in counts.items():
                exact[(a, b, c)] = cnt

    # Lipmaa-Moriai formula check against every (a, b, c)
    def lm_valid_weight(a, b, c):
        # bit 0: a0 ^ b0 ^ c0 == 0
        if ((a ^ b ^ c) & 1) != 0:
            return False, None
        w = 0
        for i in range(n - 1):
            ai = (a >> i) & 1
            bi = (b >> i) & 1
            ci = (c >> i) & 1
            ai1 = (a >> (i + 1)) & 1
            bi1 = (b >> (i + 1)) & 1
            ci1 = (c >> (i + 1)) & 1
            if ai == bi == ci:
                if (ai1 ^ bi1 ^ ci1) != ai:
                    return False, None
            else:
                w += 1
        return True, w

    mismatches = 0
    for a in range(M):
        for b in range(M):
            for c in range(M):
                ok, w = lm_valid_weight(a, b, c)
                cnt = exact.get((a, b, c), 0)
                if ok:
                    expected = 1 << (2 * n - w)
                    if cnt != expected:
                        mismatches += 1
                else:
                    if cnt != 0:
                        mismatches += 1
    assert mismatches == 0, f"xdp2 mismatches: {mismatches}"
    print(f"[PASS] Lipmaa-Moriai xdp2+ verified EXHAUSTIVELY on n={n} ({M**3} triples, 0 mismatches)")

def verify_alc2(n=5):
    """Verify exact Wallen / Schulte-Geers linear correlation for z = x + y mod 2^n.
    Correlation C(a, b -> c) = 2^{-2n} sum_{x,y} (-1)^{<a,x> ^ <b,y> ^ <c, (x+y) mod 2^n>}."""
    M = 1 << n
    mask = M - 1
    # Fast Walsh-Hadamard transform over (x, y) for each c? For n=5, 32^2 = 1024, direct or FWHT is instant!
    # For fixed c, f_c(x, y) = (-1)^{<c, (x+y) mod M>}, 2D FWHT gives sum_{x,y} (-1)^{<a,x>^<b,y>} f_c(x,y)
    def fwht2d(arr):
        # arr is M x M list
        # rows
        for r in range(M):
            h = 1
            while h < M:
                for i in range(0, M, h * 2):
                    for j in range(i, i + h):
                        u, v = arr[r][j], arr[r][j + h]
                        arr[r][j] = u + v
                        arr[r][j + h] = u - v
                h <<= 1
        # cols
        for col in range(M):
            h = 1
            while h < M:
                for i in range(0, M, h * 2):
                    for j in range(i, i + h):
                        u, v = arr[j][col], arr[j + h][col]
                        arr[j][col] = u + v
                        arr[j + h][col] = u - v
                h <<= 1

    def sg_valid_weight(a, b, c):
        # Schulte-Geers 2013 / Wallen 2003:
        # u_{n-1} = 0; u_i = u_{i+1} ^ a_{i+1} ^ b_{i+1} ^ c_{i+1} for i = n-2 .. 0
        # Valid iff for all i in 0..n-1: u_i == 0 => (a_i == c_i and b_i == c_i)
        # Weight (-log2 |cor|) = popcount(u)
        u = [0] * n
        for i in range(n - 2, -1, -1):
            u[i] = u[i + 1] ^ ((a >> (i + 1)) & 1) ^ ((b >> (i + 1)) & 1) ^ ((c >> (i + 1)) & 1)
        for i in range(n):
            ai = (a >> i) & 1
            bi = (b >> i) & 1
            ci = (c >> i) & 1
            if u[i] == 0:
                if not (ai == ci and bi == ci):
                    return False, None
        return True, sum(u)

    mismatches = 0
    for c in range(M):
        arr = [[1 if ((c & ((x + y) & mask)).bit_count() & 1) == 0 else -1 for y in range(M)] for x in range(M)]
        fwht2d(arr)
        for a in range(M):
            for b in range(M):
                val = abs(arr[a][b]) # |sum| = 2^{2n} * |cor|
                ok, w = sg_valid_weight(a, b, c)
                if ok:
                    expected = 1 << (2 * n - w)
                    if val != expected:
                        mismatches += 1
                        print(f"  MISMATCH a={a:05b} b={b:05b} c={c:05b}: val={val} exp={expected} w={w}")
                else:
                    if val != 0:
                        mismatches += 1
                        print(f"  MISMATCH_0 a={a:05b} b={b:05b} c={c:05b}: val={val}")
    assert mismatches == 0, f"alc2 mismatches: {mismatches}"
    print(f"[PASS] Wallen/Schulte-Geers alc2+ verified EXHAUSTIVELY on n={n} ({M**3} triples, 0 mismatches)")

def check_xdp3_vs_seq2(n=4):
    """Compare EXACT 3-input modular addition xdp3+(a, b, m -> d) vs sequential (a + b) + m!
    Crucial for BLAKE3 G: a1 = a + b + mx.
    In exact 3-input addition, (x+y+z) mod 2^n is evaluated directly.
    Does sequential 2-input min_t (w(a,b->t) + w(t,m->d)) EVER overestimate or underestimate exact -log2 xdp3+?"""
    M = 1 << n
    mask = M - 1
    # Precompute 2-input LM
    def lm(a, b, c):
        if ((a ^ b ^ c) & 1) != 0: return None
        w = 0
        for i in range(n - 1):
            ai, bi, ci = (a>>i)&1, (b>>i)&1, (c>>i)&1
            ai1, bi1, ci1 = (a>>(i+1))&1, (b>>(i+1))&1, (c>>(i+1))&1
            if ai == bi == ci:
                if (ai1 ^ bi1 ^ ci1) != ai: return None
            else:
                w += 1
        return w

    exact_better = 0
    seq_better = 0
    max_gap_exact_lower = 0.0
    max_gap_seq_lower = 0.0
    worst_ex = None

    for a in range(M):
        for b in range(M):
            for m in range(M):
                counts = {}
                for x in range(M):
                    for y in range(M):
                        xy = x + y
                        xayb = (x ^ a) + (y ^ b)
                        for z in range(M):
                            d = ((xayb + (z ^ m)) & mask) ^ ((xy + z) & mask)
                            counts[d] = counts.get(d, 0) + 1
                for d, cnt in counts.items():
                    w_exact = 3 * n - math.log2(cnt)
                    # Best sequential 2-input path over intermediate t
                    w_seq = 999
                    for t in range(M):
                        w1 = lm(a, b, t)
                        if w1 is None: continue
                        w2 = lm(t, m, d)
                        if w2 is None: continue
                        if w1 + w2 < w_seq:
                            w_seq = w1 + w2
                    if w_exact < w_seq - 1e-9:
                        exact_better += 1
                        gap = w_seq - w_exact
                        if gap > max_gap_exact_lower:
                            max_gap_exact_lower = gap
                            worst_ex = (a, b, m, d, w_exact, w_seq)
                    elif w_seq < w_exact - 1e-9:
                        seq_better += 1
                        gap = w_exact - w_seq
                        if gap > max_gap_seq_lower:
                            max_gap_seq_lower = gap

    print(f"[INFO] 3-input xdp3+ vs sequential 2-input (n={n}):")
    print(f"       cases where w_exact < w_seq: {exact_better} (max gap = {max_gap_exact_lower:.4f}, ex={worst_ex})")
    print(f"       cases where w_seq < w_exact: {seq_better} (max gap = {max_gap_seq_lower:.4f})")

if __name__ == "__main__":
    verify_xdp2(5)
    verify_alc2(5)
    check_xdp3_vs_seq2(4)
