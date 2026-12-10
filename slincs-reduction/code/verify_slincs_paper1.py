#!/usr/bin/env python3
"""Master exact arithmetic verifier for Paper 1: SLINCS[Pi, N] (locked 3-level [7,7,8,12], 1 profile/level)."""
import math
from decimal import Decimal, getcontext
from fractions import Fraction
getcontext().prec = 80

def wots_exact(w: int, n_bits: int):
    b = int(math.log2(w))
    L1 = math.ceil(n_bits / b)
    L2 = 0
    while w ** L2 <= L1 * (w - 1): L2 += 1
    L = L1 + L2
    top_bits = n_bits - b * (L1 - 1)
    top_max = (1 << top_bits) - 1
    dp = {0: 1}
    for _ in range(L1 - 1):
        ndp = {}
        for s, cnt in dp.items():
            for d in range(w): ndp[s + d] = ndp.get(s + d, 0) + cnt
        dp = ndp
    ndp = {}
    for s, cnt in dp.items():
        for d in range(top_max + 1): ndp[s + d] = ndp.get(s + d, 0) + cnt
    dp = ndp
    tot = sum(dp.values())
    mean_v = Fraction(0); max_v = 0
    for s, cnt in dp.items():
        csum = L1 * (w - 1) - s
        c_sum = 0; tmp = csum
        for _ in range(L2): c_sum += tmp % w; tmp //= w
        v = csum + L2 * (w - 1) - c_sum
        mean_v += Fraction(v * cnt, tot)
        if v > max_v: max_v = v
    return L1, L2, L, float(mean_v), max_v, L1 * (w - 1)

def fors_exact(H: int, k: int, a: int, qs: int) -> float:
    p = Decimal(1) / (Decimal(2) ** H); q = Decimal(1) - p
    om = Decimal(1) - Decimal(1) / (Decimal(2) ** a)
    term = q ** qs; tot = Decimal(0); r = 0
    while True:
        if r > 0: term = term * Decimal(qs - r + 1) / Decimal(r) * p / q
        c = term * ((Decimal(1) - om ** r) ** k)
        tot += c
        if r > 5 and c < tot * Decimal("1e-35"): break
        r += 1
    return -math.log2(float(tot))

def fors_mu_na(H: int, k: int, a: int, qs: int, U: int = 10**15):
    p = Decimal(1) / (Decimal(2) ** H); q = Decimal(1) - p
    om = Decimal(1) - Decimal(1) / (Decimal(2) ** a)
    probs = []; term = q ** qs; r = 0
    while True:
        if r > 0: term = term * Decimal(qs - r + 1) / Decimal(r) * p / q
        probs.append(term)
        if r > 5 and term < Decimal("1e-60"): break
        r += 1
    fvals = [(Decimal(1) - om ** r) ** k for r in range(len(probs))]
    lnU = Decimal(U).ln(); twoH = Decimal(2) ** H
    best = (Decimal(1), 0, Decimal(0))
    for r0 in range(1, len(probs)):
        tail = Decimal(U) * sum(probs[r] * fvals[r] for r in range(r0 + 1, len(probs)))
        M = fvals[r0]
        if M == 0: continue
        tprob = sum(probs[r] for r in range(r0 + 1, len(probs)))
        for c in [0.5, 1.0, 2.0, 4.0, 6.0, 10.0, 15.0, 25.0, 40.0, 60.0]:
            s = Decimal(str(c)) / M
            ex = sum(probs[r] * ((s * fvals[r]).exp() - Decimal(1)) for r in range(r0 + 1)) + tprob * ((s * M).exp() - Decimal(1))
            ub = (lnU + twoH * (Decimal(1) + ex).ln()) / (s * twoH) + tail
            if ub < best[0]: best = (ub, r0, Decimal(str(c)))
    return -math.log2(float(best[0])), best[1], float(best[2])

LAYERS = [7, 7, 8, 12]  # Universal H=34, d=4 across ALL 3 security levels!
PROFILES = [
    ("SLINCS-128", "0x67", 16, 4, LAYERS, 15, 10, True),
    ("SLINCS-144", "0x68", 18, 4, LAYERS, 16, 11, False),
    ("SLINCS-160", "0x69", 20, 4, LAYERS, 16, 12, False),
    # Same-geometry Winternitz base comparison baselines (N=128)
    ("128-w8",     "cmp",  16, 8, LAYERS, 15, 10, True),
    ("128-w2",     "cmp",  16, 2, LAYERS, 15, 10, True),
]

print(f"{'Profile':11s} | {'n':2s} | {'w':1s} | {'L':3s} | {'Sig B':5s} | {'Ver mean/max':13s} | {'Sign':7s} | {'KeyGen':8s} | {'Cache(int/full)':15s} | {'C_tree':7s} | {'U*C_tree':8s} | {'FORS 1/1e15(r0)/10x/100x'}")
print("-" * 150)
U = 10**15; logU = math.log2(U)
for name, pid, nb, w, layers, k, a, pair in PROFILES:
    H = sum(layers); d = len(layers); h_top = layers[-1]
    L1, L2, L, mv, xv, max_csum = wots_exact(w, nb * 8)
    assert max_csum < w ** L2 and H + k * a <= 256
    sig = 32 + nb * (d + k + k * a + H + d * L)
    ver_fixed = 3 + (k + k * a + k - 1) + d * (L - 1) + H
    ver_mean = ver_fixed + d * mv
    ver_max = ver_fixed + d * xv
    wprf = (L + 1) // 2 if pair else L
    wleaf = wprf + L * (w - 1) + (L - 1)
    kg = (1 << h_top) * wleaf + ((1 << h_top) - 1) + 1
    fprf = (k * (1 << a) + 1) // 2 if pair else k * (1 << a)
    fbuild = fprf + k * (1 << a) + k * ((1 << a) - 1) + (k - 1)
    low = sum((1 << h) * wleaf + ((1 << h) - 1) for h in layers[:-1])
    sign = 4 + fbuild + low + wleaf
    cache_int = ((1 << h_top) - 2) * nb + 32
    cache_full = ((1 << (h_top + 1)) - 2) * nb + 32
    c_fors = (1 << H) * fbuild
    c_ht = 0; rem = H
    for h in layers:
        rem -= h
        c_ht += (1 << rem) * ((1 << h) * wleaf + ((1 << h) - 1))
    c_tree = c_fors + c_ht
    cl = math.log2(c_tree)
    f1 = fors_exact(H, k, a, 10**9)
    f10 = fors_exact(H, k, a, 10**10)
    f100 = fors_exact(H, k, a, 10**11)
    fmu, r0, _ = fors_mu_na(H, k, a, 10**9)
    print(f"{name:11s} | {nb:2d} | {w:1d} | {L:3d} | {sig:5d} | {ver_mean:6.1f}/{ver_max:5d} | {sign:7d} | {kg:8d} | {cache_int:7d}/{cache_full:7d} | 2^{cl:5.2f} | 2^{logU+cl:6.2f} | {f1:6.2f}/{fmu:6.2f}({r0:2d})/{f10:6.2f}/{f100:6.2f}")

# Check SLH-DSA comparison baselines
print("\n=== SLH-DSA BASELINES (FIPS 205, q_s = 2^64 vs 100x = 100*2^64) ===")
for sname, nb, H, d, k, a, sig_b in [
    ("SLH-DSA-128s", 16, 63,  7, 14, 12,  7856),
    ("SLH-DSA-128f", 16, 66, 22, 33,  6, 17088),
    ("SLH-DSA-192s", 24, 63,  7, 17, 14, 16224),
]:
    L1, L2, L, mv, xv, _ = wots_exact(16, nb * 8)
    wleaf = L + L * 15 + 1
    fbuild = k * (1 << a) + k * (1 << a) + k * ((1 << a) - 1) + 1
    hl = H // d
    c_ht = sum((1 << (H - (l + 1) * hl)) * ((1 << hl) * wleaf + ((1 << hl) - 1)) for l in range(d))
    c_tree = (1 << H) * fbuild + c_ht
    cl = math.log2(c_tree)
    ver_m = 1 + (k + k * a + 1) + d * (mv + 1) + H
    ver_x = 1 + (k + k * a + 1) + d * (xv + 1) + H
    f64 = fors_exact(H, k, a, 1 << 64)
    f64_100 = fors_exact(H, k, a, 100 * (1 << 64))
    kg_s = (1 << hl) * wleaf + ((1 << hl) - 1)
    sign_s = 2 + fbuild + (d - 1) * ((1 << hl) * wleaf + ((1 << hl) - 1)) + wleaf
    print(f"{sname:13s} | Sig {sig_b:5d} B | Ver {ver_m:6.1f}/{ver_x:5d} | Sign {sign_s:7d} | KG {kg_s:7d} | C_tree 2^{cl:5.2f} | U*C 2^{logU+cl:6.2f} | FORS@2^64={f64:6.2f} @100x={f64_100:6.2f}")