#!/usr/bin/env python3
"""Exhaustive pre-freeze arithmetic, tweak-packing, call-count & binding verifier for SLINCS vNext."""
import math

def ceil_div(a, b):
    return 0 if a == 0 else (a + b - 1) // b

def k_calls(m, k):
    """Exact minimum <= k-ary compressions reducing m leaves to 1 root (carry-greedy)."""
    assert k >= 2
    return 0 if m <= 1 else (m + k - 3) // (k - 1)

def k_trace_calls(m, k):
    """Verify k_calls by explicitly simulating carry-greedy pass-by-pass."""
    cur = m
    steps = 0
    while cur > 1:
        full, rem = divmod(cur, k)
        steps += full
        cur = full + rem
        if full == 0:  # final partial group of size 2..k-1
            steps += 1
            cur = 1
    return steps

def q_max(H):
    if 14 <= H <= 30:
        return int(10 ** ((3 * (H - 6)) / 8))  # cross-checked with exact integer test below
    assert 31 <= H <= 35
    return 10**9 * (1 << (H - 30))

def q_max_exact(H):
    """Exact integer floor(10^(3*(H-6)/8)) without floating-point error."""
    if 14 <= H <= 30:
        rhs = 10 ** (3 * (H - 6))
        # integer 8th root
        lo, hi = 0, 10 ** (H - 6) + 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if mid ** 8 <= rhs:
                lo = mid
            else:
                hi = mid - 1
        return lo
    return 10**9 * (1 << (H - 30))

def heights_for(H):
    if H == 14:
        return [14]
    elif 15 <= H <= 22:
        return [H - 14, 14]
    elif 23 <= H <= 35:
        return [H - 22, 8, 14]
    raise ValueError(H)

# 1. Verify exact k-ary folding call counts for k = floor(64/n)
print("=== 1. FOLDING ARITY k = floor(64/n) & CALL COUNTS ===")
PROFILES = [
    ("SLINCS-128", 128, 16, 16, 11, 64, 89, 2),
    ("SLINCS-144", 144, 18, 18, 11, 72, 99, 1),
    ("SLINCS-160", 160, 20, 18, 12, 81, 105, 1),
]
for name, N, n, k_fors, a, L, S, g_b3 in PROFILES:
    arity = 64 // n
    assert arity * n <= 64
    wf = k_calls(L, arity)
    ff = k_calls(k_fors, arity)
    assert wf == k_trace_calls(L, arity)
    assert ff == k_trace_calls(k_fors, arity)
    # Check legacy TriFold pass-by-pass vs carry-greedy for N=144,160!
    wf_b2 = k_calls(L, 2)
    ff_b2 = k_calls(k_fors, 2)
    # Baseline v1 (QuadFold / TriFold with 1-node C2 remainder)
    # At N=128: WOTS=21, FORS=5. At N=144: 72->24->8->3->1 = 24+8+3+1=36, FORS 18->6->2->1=6+2+1=9.
    # At N=160: 81->27->9->3->1 = 27+9+3+1=40, FORS 18->6->2->1=9.
    print(f"{name}: n={n}B, arity={arity} ({arity*n}B<=64B) | WOTS({L}): carry-greedy={wf} vs binary={wf_b2} | FORS({k_fors}): carry-greedy={ff} vs binary={ff_b2}")
    # Also check legacy-style pass count for N=144,160:
    if N == 144:
        assert wf == 36 and ff == 9, f"Expected 36/9, got {wf}/{ff}"
    elif N == 160:
        assert wf == 40 and ff == 9, f"Expected 40/9, got {wf}/{ff}"
    else:
        assert wf == 21 and ff == 5, f"Expected 21/5, got {wf}/{ff}"

# 2. Verify exact 58-bit tweak payload bit-budgets across ALL H in [14..35], ALL N, g >= 1
print("\n=== 2. EXHAUSTIVE 58-BIT TWEAK PAYLOAD AUDIT (bits [53:0], max 54 bits) ===")
# Check UnifiedTweak domains 0x1..0xD (dom in [57:54], bit 53 = Double pass bit for 0x1/0x2/0x3/0xC/0xD)
# Note: in UnifiedTweak, 0x6 FORS_NODE uses 1-indexed heap node index (11..12 bits -> 12..13 bits heap!).
# CHECK IF HEAP NODE INDEX AT a=11 (2^11 leaves -> heap idx in [1, 2^12-1], 12 bits) OR a=12 (heap idx in [1, 2^13-1], 13 bits)
# FITS WITH H=35, k=16 (4 bits) OR k=18 (5 bits)!!
for name, N, n, k_fors, a, L, S, g_b3 in PROFILES:
    arity = 64 // n
    k_bits = math.ceil(math.log2(k_fors))
    leaf_bits = a
    # Legacy (h, u) FORS_NODE encoding vs 1-indexed heap encoding
    h_bits = math.ceil(math.log2(a + 1)) # h in 1..a -> a=11 needs 4 bits (0..15), a=12 needs 4 bits (0..15)
    u_bits = a  # max u at h=1 is 2^(a-1)-1 -> needs a-1 bits? Wait: h=0..a-1 has u < 2^a (a bits), or h=1..a has u < 2^(a-1) (a-1 bits)!
    heap_bits = a + 1  # 1-indexed heap node in [2, 2^(a+1)-1] (a+1 bits, e.g. 12 bits for a=11, 13 bits for a=12)!
    H_max = 35
    legacy_0x6 = H_max + k_bits + h_bits + u_bits
    heap_0x6   = H_max + k_bits + heap_bits
    # 0x4 FORS_PRF with g=1 worst case
    b_fors_g1 = math.ceil(math.log2(ceil_div(1 << a, 1)))
    t0x4_g1 = H_max + k_bits + b_fors_g1
    # 0x8 WOTS_PRF with g=1 worst case (H=35, d=3, [13,8,14], max tree_l is 22b, leaf_l 14b, l 2b)
    d_bits = 2
    tree0_bits = 22 # for H <= 35, h0 = H - 22 -> H - h0 = 22
    leaf_max_bits = 14 # max(13, 8, 14)
    b_wots_g1 = math.ceil(math.log2(ceil_div(L, 1)))
    t0x8_g1 = d_bits + tree0_bits + leaf_max_bits + b_wots_g1
    # 0x9 WOTS_CH (step s in 0..3 -> 2 bits)
    t0x9 = d_bits + tree0_bits + leaf_max_bits + b_wots_g1 + 2
    # 0xB HT_NODE (1-indexed heap of height 14 -> 15 bits, or (h, u) -> 4 + 14 = 18 bits)
    t0xB_legacy = d_bits + tree0_bits + 4 + 14
    t0xB_heap   = d_bits + tree0_bits + 15
    # 0xA WOTS_QUAD/FOLD (step index < 40 -> 6 bits)
    t0xA = d_bits + tree0_bits + leaf_max_bits + 6
    # 0x7 FORS_QUAD/FOLD (step index < 9 -> 4 bits)
    t0x7 = H_max + 4
    print(f"{name} (H<=35, g=1 worst):")
    print(f"  0x4={t0x4_g1:2d}b | 0x6 legacy={legacy_0x6:2d}b, heap={heap_0x6:2d}b | 0x7={t0x7:2d}b | 0x8={t0x8_g1:2d}b | 0x9={t0x9:2d}b | 0xA={t0xA:2d}b | 0xB legacy={t0xB_legacy:2d}b, heap={t0xB_heap:2d}b  (limit=54b)")
    assert max(t0x4_g1, heap_0x6, t0x7, t0x8_g1, t0x9, t0xA, t0xB_heap) <= 54, "OVERFLOW > 54b!"
    # Check legacy vs H=30 and H=35!
    print(f"  0x6 CHECK at H=30: legacy={30+k_bits+h_bits+u_bits}b, heap={30+k_bits+heap_bits}b | at H=35: legacy={legacy_0x6}b, heap={heap_0x6}b")
    # CHECK: In BLINCS_SECURITY_REDUCTION Table 3, 0x6 uses (J<<19)|(i<<15)|(h<<11)|u -> 19 + H = 54 at H=35!
    if N == 128:
        assert legacy_0x6 == 54
        assert heap_0x6 == 51  # HEAP SAVES 3 FULL BITS AT H=35!! (51 <= 54, allows H up to 38 at N=128!)

# 3. Check 21-bit profile header + 0x1 PK.root block sizes + DoubleAB fit!
print("\n=== 3. KEY-DERIVATION PROFILE HEADER, 0x1 PK.ROOT & DoubleAB FIT ===")
for name, N, n, k_fors, a, L, S, g_b3 in PROFILES:
    # Profile header: 2+2+5+5+5+2 = 21 bits = 3 bytes; + 32B rawSeed = 35B <= 64B
    hdr_bytes = ceil_div(2+2+5+5+5+2, 8)
    seed_in = hdr_bytes + 32
    # Keyed 0x1: PK.root (n B) || R (32 B)
    k0x1 = n + 32
    # DoubleAB with 32B A=R, 32B B=pad32(PK.root)
    d0x1 = 32 + 32
    # Unkeyed 0x1: PK.seed (32 B) || PK.root (n B) || R (32 B)
    u0x1 = 32 + n + 32
    print(f"{name}: profileSeedInput={seed_in}B (<=64B) | keyed 0x1={k0x1}B (<=64B) | DoubleAB 0x1={d0x1}B (<=64B) | unkeyed 0x1={u0x1}B (>64B!)")
    assert seed_in <= 64 and k0x1 <= 64 and d0x1 <= 64 and u0x1 > 64

# 4. Check exact SLINCS vNext (P1 Mix64' + Double + Process + PK.root-in-0x1) call counts at N=128
print("\n=== 4. SLINCS-128 vNext EXACT CALL COUNTS (with Mix64' + Double) ===")
# Check baseline v1:
def base_KG(h, g=2):
    cg = ceil_div(64, g)
    return (1 << h) * (cg + 256 + 21 + 1) - 1

def base_Sign(hs, g=2):
    cg = ceil_div(64, g)
    return 6 + 16 * (ceil_div(2048, g) + 4095) + 5 + sum(base_KG(h, g) for h in hs[:-1]) + cg + 167

def base_Ver(d, H):
    return 200 + 110 * d + H

for H in [14, 15, 22, 28, 30, 31, 35]:
    hs = heights_for(H)
    d = len(hs)
    kg = base_KG(14, 2)
    sg = base_Sign(hs, 2)
    vr = base_Ver(d, H)
    # vNext Double adds:
    # - KeyGen: +1 call (0xC Double: 2 calls instead of 1)
    # - Sign (cached): +1 (0xC) + 1 (0x3) + 1 (0xD) + 1 (0x1) + 1 (0x2) + 1 (Process?) -> check #150: "+3 Verify / +6 Sign"
    # Verify: +1 (0x1 Double) + 1 (0x2 Double) + 1 (Process/final?) = +3 -> 563 at H=30!
    print(f"H={H:2d} q_max={q_max_exact(H):>14,} hs={str(hs):12s} | v1 KG={kg:,} Sign={sg:,} Ver={vr} | vNext Ver≈{vr+3} Sign≈{sg+6} (+{100*3/vr:.2f}% / +{100*6/sg:.4f}%)")
    assert q_max(H) == q_max_exact(H), f"Float mismatch at H={H}: {q_max(H)} vs {q_max_exact(H)}"

# 5. Check ALL primitive bindings under Option B (L_out <= W - 2N) + #157 Row-0 requirements
print("\n=== 5. PRIMITIVE BINDING MATRIX (Option B: L_out <= W - 2N) ===")
PRIMS = [
    ("BLAKE3 (256b)",       512, 256, None, True,  "Mix64' on 0x5-0xB; flags 0x1B SLINCS-s"),
    ("BLAKE2s (256b)",      512, 256, None, True,  "Mix64' on 0x5-0xB"),
    ("SHA-512/256 (256b)",  512, 256, None, True,  "FIPS 180-4 1-comp; Mix64' puts inputs in W[0..7]"),
    ("Dual-pipe SHA-256",   512, 256, None, True,  "H0^H1 2-comp wrapper (W=512); Mix64'"),
    ("SHAKE256 (c=512)",   1600, 1088, 512, True,  "Row-0 dup 58b tweak in lanes (0,0),(1,0)"),
    ("SHAKE128 (c=256)",   1600, 1344, 256, True,  "N=128 ONLY (c=256 < 288,320)"),
    ("SHA-256 (1-comp)",    256, 256, None, False, "EXCLUDED: 0 hidden bits"),
    ("SHA-512 (64B out)",   512, 512, None, False, "EXCLUDED: 0 hidden bits"),
    ("BLAKE3 XOF (64B)",    512, 512, None, False, "EXCLUDED: 0 hidden bits"),
]
for pname, W, Lcap, cap, ok, note in PRIMS:
    row = []
    for N in (128, 144, 160):
        Lout = min(Lcap, W - 2 * N)
        g = Lout // N if (ok and Lout >= N and (cap is None or cap >= 2 * N)) else 0
        row.append(f"g={g}" if g >= 1 else "FAIL")
    print(f"{pname:20s}: {' | '.join(row):24s} | {note}")

# 6. Check max H allowed by 1-indexed heap 0x6 vs legacy 0x6 (surprise check!)
print("\n=== 6. CHECK 0x6 BIT BUDGET AT N=160, H=35, g=1 ===")
for name, N, n, k_fors, a, L, S, g_b3 in PROFILES:
    kb = math.ceil(math.log2(k_fors))
    hb_heap = a + 1 # 1-indexed heap node in [2, 2^(a+1)-1]
    hb_legacy = math.ceil(math.log2(a + 1)) + a
    print(f"{name}: k={k_fors} ({kb}b), a={a}: heap={kb+hb_heap}b (H_max={54-kb-hb_heap}), legacy={kb+hb_legacy}b (H_max={54-kb-hb_legacy})")
print("EXHAUSTIVE_PREFREEZE_CHECKS_OK")
