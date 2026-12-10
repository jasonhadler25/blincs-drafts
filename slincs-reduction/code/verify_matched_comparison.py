#!/usr/bin/env python3
"""Exact analytical verifier for SLINCS_MATCHED_COMPARISON.tex.

Computes and cross-checks wire sizes, compression/permutation counts,
F2-R1CS hash-core gate estimates, WOTS+C grinding costs, FORS single-user
and multi-user security curves, overuse degradation curves, and multi-user
seed separation bounds across:
  - Bonsai (ZPQ-B2SB-160, valargroup/bonsai @ 33a3165, Regular & Custody)
  - Bonsai-SLINCS := SLINCS-160[BLAKE2sf, BLAKE2s]
  - leanSPHINCS (leanEthereum/leanVM @ c2212e53, Keccak-256)
  - leanSPHINCS-SLINCS := SLINCS-128[Keccak256f, Keccak256]
  - SLH-DSA (FIPS 205: SHA2/SHAKE-128s/f, SHA2/SHAKE-192s;
             NIST SP 800-230 ipd: SHA2/SHAKE-128-24, SHA2/SHAKE-192-24)
  - SLH-DSA-SLINCS := SLINCS-128[SHA256f, HMAC-SHA256] & SLINCS-128[SHAKE256f, SHAKE256]
  - BLINCS := SLINCS-128[BLAKE3f, BLAKE3] (flagship reference profile)

Run with `python3 -B verify_matched_comparison.py` (never `-O`).
"""

import decimal
import math
from fractions import Fraction


def b2s_comps(n_bytes: int) -> int:
    return max(1, (n_bytes + 63) // 64)


def b2b_comps(n_bytes: int) -> int:
    return max(1, (n_bytes + 127) // 128)


def sha256_comps(n_bytes: int) -> int:
    return (n_bytes + 9 + 63) // 64


def sha512_comps(n_bytes: int) -> int:
    return (n_bytes + 17 + 127) // 128


def keccak256_perms(n_bytes: int) -> int:
    return n_bytes // 136 + 1


def shake256_perms(n_bytes: int) -> int:
    return n_bytes // 136 + 1


def wots_dp_stats(n_bits: int, w: int):
    lg = int(round(math.log2(w)))
    assert (1 << lg) == w
    L1 = (n_bits + lg - 1) // lg
    top_bits = n_bits - (L1 - 1) * lg
    top_max = (1 << top_bits) - 1
    max_s = L1 * (w - 1)
    L2 = int(math.floor(math.log(max_s, w))) + 1
    dp = {0: 1}
    for c in range(L1):
        dmax = top_max if c == L1 - 1 else (w - 1)
        ndp = {}
        for s, cnt in dp.items():
            for d in range(dmax + 1):
                ns = s + ((w - 1) - d)
                ndp[ns] = ndp.get(ns, 0) + cnt
        dp = ndp
    tot = sum(dp.values())
    assert tot == (1 << n_bits)
    vf_num, vf_max = 0, -1
    for s, cnt in dp.items():
        rem, csum = s, []
        for _ in range(L2):
            csum.append(rem % w)
            rem //= w
        vf = s + sum((w - 1) - d for d in csum)
        vf_num += cnt * vf
        if vf > vf_max:
            vf_max = vf
    return L1, L2, L1 + L2, Fraction(vf_num, tot), vf_max


def slice_count(L: int, w: int, S: int) -> int:
    dp = [0] * (S + 1)
    dp[0] = 1
    for _ in range(L):
        ndp = [0] * (S + 1)
        win = 0
        for s in range(S + 1):
            win += dp[s]
            if s >= w:
                win -= dp[s - w]
            ndp[s] = win
        dp = ndp
    return dp[S]


def fors_poisson_avg_bits(h_live: int, h_total: int, q_s: int, k: int, a: int) -> float:
    with decimal.localcontext() as ctx:
        ctx.prec = 110
        lam = decimal.Decimal(q_s) / decimal.Decimal(1 << h_live)
        q = decimal.Decimal(1) - decimal.Decimal(1) / decimal.Decimal(1 << a)
        total = decimal.Decimal(0)
        q_pow = decimal.Decimal(1)
        for j in range(k + 1):
            binom = decimal.Decimal(math.comb(k, j))
            term = binom * (-lam * (decimal.Decimal(1) - q_pow)).exp()
            total = total - term if (j % 2 == 1) else total + term
            q_pow *= q
        p_live = decimal.Decimal(1) / decimal.Decimal(1 << (h_total - h_live))
        prob = p_live * total
        assert prob > 0
        return float(-prob.ln() / decimal.Decimal(2).ln())


def fors_exact_binom_bits(h_live: int, h_total: int, q_s: int, k: int, a: int) -> float:
    """Exact single-user expected-slot FORS forgery bits under finite-q_s Binomial draws.
    Handles pruned live subtrees (h_live < h_total, hit probability 2^{-(h_total-h_live)})
    and saturated budgets (e.g., q_s = 2^64 on H <= 34) without hard-coding."""
    with decimal.localcontext() as ctx:
        ctx.prec = 110
        D = decimal.Decimal
        p = D(1) / D(1 << h_live)
        one_minus_p = D(1) - p
        q = D(1) - D(1) / D(1 << a)
        total = D(0)
        q_pow = D(1)
        for j in range(k + 1):
            binom = D(math.comb(k, j))
            if j == 0:
                term = D(1)
            else:
                base = one_minus_p + p * q_pow
                expo = D(q_s) * base.ln()
                term = D(0) if expo < D(-1200) else binom * expo.exp()
            total = total - term if (j % 2 == 1) else total + term
            q_pow *= q
        p_live = D(1) / D(1 << (h_total - h_live))
        prob = p_live * total
        assert prob > 0
        return float(-prob.ln() / D(2).ln())


def slincs_counts(N: int):
    n, L, k, a, paired = {
        128: (16, 68, 15, 10, True),
        144: (18, 76, 16, 11, False),
        160: (20, 84, 16, 12, False),
    }[N]
    _, _, L_chk, vf_mean, vf_max = wots_dp_stats(N, 4)
    assert L_chk == L
    sig_bytes = 32 + n * (4 + k * (a + 1) + 4 * L + 34)
    sk_wots_calls = (L + 1) // 2 if paired else L
    sk_fors_calls = (1 << a) // 2 if paired else (1 << a)
    wots_pk_calls = sk_wots_calls + 3 * L + (L - 1)
    kg_short = 4096 * (wots_pk_calls + 1)
    fors_short = k * (sk_fors_calls + (1 << a) + ((1 << a) - 1)) + (k - 1)
    low_short = (128 + 128 + 256) * wots_pk_calls + (127 + 127 + 255)
    # Cache tiers for layer 3 (4,096 leaves):
    # - 128 KiB full-tree (all 4096 leaves + 4095 internal nodes): 0 L3 rebuilds (only 1 WOTS signing = wots_pk_calls)
    # - 64 KiB internal (levels 1..12, 4095 nodes): rebuild sibling leaf (1 extra wots_pk_calls)
    # - 16 KiB embedded (levels 3..12, 1023 nodes): rebuild 8-leaf subtree (7 extra wots_pk_calls + 7 Merkle parents)
    sign_int_short = 2 + fors_short + low_short + wots_pk_calls
    sign_int_total = sign_int_short + 2  # 128 KiB full L3 cache (matching BLINCS_SPEC Table 5)
    sign_cache64_total = sign_int_total + wots_pk_calls
    sign_cache16_total = sign_int_total + 7 * wots_pk_calls + 7
    sign_unc_total = sign_int_total - wots_pk_calls + (4096 * wots_pk_calls + 4095)
    ver_fixed_short = 2 + k * (1 + a) + (k - 1) + 4 * (L - 1) + 34  # 0x3 K_msg + 0x2 H_msg_fin + FORS + WOTS BinFold + HT
    ver_mean_total = 1 + ver_fixed_short + 4 * vf_mean
    ver_max_total = 1 + ver_fixed_short + 4 * vf_max
    return {
        "N": N, "n": n, "L": L, "k": k, "a": a, "sig": sig_bytes,
        "wots_pk": wots_pk_calls, "kg_short": kg_short,
        "sign_int_short": sign_int_short, "sign_int_total": sign_int_total,
        "sign_cache64_total": sign_cache64_total, "sign_cache16_total": sign_cache16_total,
        "sign_unc_total": sign_unc_total,
        "ver_fixed_short": ver_fixed_short,
        "ver_mean": ver_mean_total, "ver_max": ver_max_total,
        "vf_mean": vf_mean, "vf_max": vf_max,
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with python3 -B (not -O).")

    s128, s144, s160 = slincs_counts(128), slincs_counts(144), slincs_counts(160)
    assert (s128["sig"], s144["sig"], s160["sig"]) == (7632, 9644, 11672)
    assert (s128["kg_short"], s144["kg_short"], s160["kg_short"]) == (1253376, 1556480, 1720320)
    assert (s128["sign_int_total"], s144["sign_int_total"], s160["sign_int_total"]) == (195377, 293243, 412067)
    assert (round(float(s128["ver_mean"]), 1), s128["ver_max"]) == (893.9, 1288)
    assert (round(float(s144["ver_mean"]), 1), s144["ver_max"]) == (999.1, 1432)
    assert (round(float(s160["ver_mean"]), 1), s160["ver_max"]) == (1094.6, 1576)

    # --- F2-R1CS HASH-CORE CONSTANTS (hash-core only; prime-field circuits differ) ---
    # BLAKE3 (10,298) & SHA-256 (22,187): optimized zk.golf F2-R1CS compression benchmarks.
    # BLAKE2s (14,711) & BLAKE2b (35,877): heuristic round & carry-width extrapolations from BLAKE3.
    # SHA-512 (56,362): heuristic round & carry-width extrapolation from SHA-256 ((80*63)/(64*31)).
    # Keccak-f[1600] (38,400): analytic 24 rounds * 1600 chi AND gates.
    R1CS = {
        "BLAKE3": 10298,
        "BLAKE2s": round(10298 * 10 / 7),
        "BLAKE2b": round(10298 * (12 * 63) / (7 * 31)),
        "SHA256": 22187,
        "SHA512": round(22187 * (80 * 63) / (64 * 31)),
        "Keccak": 24 * 1600,
    }
    assert R1CS == {
        "BLAKE3": 10298, "BLAKE2s": 14711, "BLAKE2b": 35877,
        "SHA256": 22187, "SHA512": 56362, "Keccak": 38400,
    }

    # --- PAIR 1A: Bonsai ZPQ-B2SB-160 (valargroup/bonsai @ 33a3165, 64 B msg, empty ctx) ---
    bon_sig, bon_vk = 7812, 40
    bon_trials = (1 << 160) / slice_count(53, 8, 232)
    assert abs(bon_trials - 4141) < 2.0, bon_trials
    # Key-excluded max internal block count: T over 53 nodes = 1,210 - 128 = 1,082 B -> 9 BLAKE2b blocks.
    assert b2b_comps(1210) - 1 == 9 and b2b_comps(510) - 1 == 3
    bon_ver_b2s_body = 18 + 18 * 10 + 3 * b2s_comps(66) + 3 * 139 + 32
    bon_ver_b2s = 1 + bon_ver_b2s_body  # +1 precomputed S block for BLAKE2s
    bon_ver_b2b_body = b2b_comps(62 + 64) + b2b_comps(104) + (b2b_comps(510) - 1) + 3 * (b2b_comps(1210) - 1)
    bon_ver_b2b = 1 + bon_ver_b2b_body  # +1 precomputed S block for BLAKE2b T
    bon_ver_b2s_raw = 2 * (18 + 18 * 10 + 3 * 139 + 32) + 3 * b2s_comps(66)
    bon_ver_b2b_raw = b2b_comps(62 + 64) + b2b_comps(104) + b2b_comps(510) + 3 * b2b_comps(1210)
    assert (bon_ver_b2s_body, bon_ver_b2s, bon_ver_b2b_body, bon_ver_b2b) == (653, 654, 32, 33)
    assert (bon_ver_b2s_raw, bon_ver_b2b_raw) == (1300, 36)
    bon_kg_reg_b2s = 512 * 424 + 511 + 7 + 1
    bon_kg_reg_b2b = 512 * 9 + 7 * 2 + 6 + 1
    bon_kg_cus_b2s = 65536 * 424 + 65535 + 1
    bon_kg_cus_b2b = 65536 * 9 + 6 + 1
    # Cached top tree: FORS + lower 2 layers + 3 WOTS+C signings (no duplicate layer-2 leaf rebuild).
    bon_sign_reg_b2s = 1 + 18 * (1024 + 1024 + 1023) + 2 * (128 * 424 + 128) + 3 * (53 + 232) + 3 * (1 + round(bon_trials))
    bon_sign_reg_b2b = 2 + 512 * 3 + 3 + 2 * (128 * 9 + 2)
    bon_sign_cus_b2s = 1 + 18 * (1024 + 1024 + 1023) + 2 * (256 * 424 + 255) + 3 * (53 + 232) + 3 * (1 + round(bon_trials))
    bon_sign_cus_b2b = 2 + 1 * 3 + 3 + 2 * (256 * 9)
    bon_sign_reg_unc_b2s = bon_sign_reg_b2s + bon_kg_reg_b2s - 1
    bon_sign_reg_unc_b2b = bon_sign_reg_b2b + bon_kg_reg_b2b - 1
    bon_sign_cus_unc_b2s = bon_sign_cus_b2s + bon_kg_cus_b2s - 1
    bon_sign_cus_unc_b2b = bon_sign_cus_b2b + bon_kg_cus_b2b - 1
    bon_r1cs_ver = bon_ver_b2s * R1CS["BLAKE2s"] + bon_ver_b2b * R1CS["BLAKE2b"]
    bon_r1cs_ver_raw = bon_ver_b2s_raw * R1CS["BLAKE2s"] + bon_ver_b2b_raw * R1CS["BLAKE2b"]

    # --- PAIR 1B: Bonsai-SLINCS := SLINCS-160[BLAKE2sf, BLAKE2s] (64 B msg) ---
    # Precompute P and sk_seed key blocks (2 setups in KG/Sign; 1 for P in Verify); do not precompute SK_prf.
    # Keyed BLAKE2s message calls: P_msg(K_msg, 64 B) = 2 comps; PRF_msg(SK_prf, 96 B) = 3 comps.
    bs_ver_mean = 1 + s160["ver_fixed_short"] + 4 * s160["vf_mean"] + 2
    bs_ver_max = 1 + s160["ver_fixed_short"] + 4 * s160["vf_max"] + 2
    bs_kg = 2 + s160["kg_short"]
    bs_sign_int = 2 + s160["sign_int_short"] + 3 + 2
    bs_sign_unc = 2 + (s160["sign_unc_total"] - 2) + 3 + 2
    bs_r1cs_mean = float(bs_ver_mean) * R1CS["BLAKE2s"]
    bs_r1cs_max = bs_ver_max * R1CS["BLAKE2s"]

    # --- PAIR 2A: leanSPHINCS (leanEthereum/leanVM @ c2212e53, Keccak-256, 32 B msg) ---
    ls_sig, ls_vk = 7740, 32
    ls_slice = slice_count(64, 4, 128)
    assert ls_slice == 23195210617839120199658819909693679
    ls_trials = (1 << 128) / ls_slice
    assert abs(ls_trials - 14670.4) < 0.1
    ls_t_v, ls_t_k = keccak256_perms(48 + 64 * 16), keccak256_perms(48 + 24 * 16)
    assert (ls_t_v, ls_t_k) == (8, 4)
    ls_ver = 2 + 24 * (1 + 10) + ls_t_k + 3 * (1 + (64 * 3 - 128) + ls_t_v) + 26
    assert ls_ver == 515
    ls_wots_leaf = 64 + 64 * 3 + ls_t_v
    ls_kg = 1024 * ls_wots_leaf + 1023 + 2
    assert (ls_wots_leaf, ls_kg) == (264, 271361)
    ls_fors = 24 * (1024 + 1024 + 1023) + ls_t_k
    ls_low = 2 * (256 * ls_wots_leaf + 255)
    ls_wots_sign_3 = 3 * (64 + 128 + ls_trials)
    # Exact match to crates/lean_sphincs/src/scheme.rs (DIGEST_CALLS=2) & main.tex L308-316:
    # 1 PRF_msg + 2 H_msg = 3 perms; cached top tree (32 KiB) omits keygen(sk).
    ls_sign_cac = 3 + ls_fors + ls_low + ls_wots_sign_3
    ls_sign_unc = ls_kg + ls_sign_cac
    assert (ls_fors, ls_low, round(ls_sign_cac), round(ls_sign_unc)) == (73708, 135678, 253976, 525337)
    ls_r1cs_ver = ls_ver * R1CS["Keccak"]

    # --- PAIR 2B: leanSPHINCS-SLINCS := SLINCS-128[Keccak256f, Keccak256] ---
    lss_ver_mean, lss_ver_max = s128["ver_mean"], s128["ver_max"]
    lss_kg, lss_sign_int, lss_sign_unc = s128["kg_short"], s128["sign_int_total"], s128["sign_unc_total"]
    lss_r1cs_mean, lss_r1cs_max = float(lss_ver_mean) * R1CS["Keccak"], lss_ver_max * R1CS["Keccak"]

    # --- PAIR 3A: SLH-DSA (FIPS 205: SHA2/SHAKE 128s/f & 192s; SP 800-230: 128-24 & 192-24) ---
    _, _, L16, m16f, fmax16 = wots_dp_stats(128, 16)
    assert (L16, fmax16) == (35, 510)
    tlen_s2, tk_s2 = sha256_comps(22 + 16 * 35), sha256_comps(22 + 16 * 14)
    assert (tlen_s2, tk_s2) == (10, 4)
    hmsg_s2 = sha256_comps(48 + 64) + sha256_comps(16 + 16 + 32 + 4)
    wots_s2 = 35 + 35 * 15 + tlen_s2
    kg_s2_s = 1 + 512 * wots_s2 + 511
    fors_s2_s = 14 * (2 * 4096 + 4095) + tk_s2
    prfmsg_s2 = 5  # HMAC-SHA256(SK.prf, opt_rand(16)||M(64) = 80 B): inner 1+2, outer 1+1
    sign_s2_s_cac = 1 + 6 * (512 * wots_s2 + 511) + fors_s2_s + hmsg_s2 + prfmsg_s2 + (35 + 35 * 15) - m16f
    sign_s2_s_unc = 1 + 7 * (512 * wots_s2 + 511) + fors_s2_s + hmsg_s2 + prfmsg_s2
    ver_s2_s_mean = 1 + hmsg_s2 + 14 + 14 * 12 + tk_s2 + 7 * (m16f + tlen_s2) + 63
    ver_s2_s_max = 1 + hmsg_s2 + 14 + 14 * 12 + tk_s2 + 7 * (fmax16 + tlen_s2) + 63

    tk_s2_f = sha256_comps(22 + 16 * 33)
    hmsg_s2_f = sha256_comps(48 + 64) + 2 * sha256_comps(16 + 16 + 32 + 4)
    kg_s2_f = 1 + 8 * wots_s2 + 7
    fors_s2_f = 33 * (2 * 64 + 63) + tk_s2_f
    sign_s2_f_cac = 1 + 21 * (8 * wots_s2 + 7) + fors_s2_f + hmsg_s2_f + prfmsg_s2 + (35 + 35 * 15) - m16f
    sign_s2_f_unc = 1 + 22 * (8 * wots_s2 + 7) + fors_s2_f + hmsg_s2_f + prfmsg_s2
    ver_s2_f_mean = 1 + hmsg_s2_f + 33 + 33 * 6 + tk_s2_f + 22 * (m16f + tlen_s2) + 66
    ver_s2_f_max = 1 + hmsg_s2_f + 33 + 33 * 6 + tk_s2_f + 22 * (fmax16 + tlen_s2) + 66

    tlen_k, tk_k = shake256_perms(48 + 16 * 35), shake256_perms(48 + 16 * 14)
    assert (tlen_k, tk_k) == (5, 3)
    wots_k = 35 + 35 * 15 + tlen_k
    kg_k_s = 512 * wots_k + 511
    fors_k_s = 14 * (2 * 4096 + 4095) + tk_k
    sign_k_s_cac = 6 * kg_k_s + fors_k_s + 2 + (35 + 35 * 15) - m16f
    sign_k_s_unc = 7 * kg_k_s + fors_k_s + 2
    ver_k_s_mean = 1 + 14 + 14 * 12 + tk_k + 7 * (m16f + tlen_k) + 63
    ver_k_s_max = 1 + 14 + 14 * 12 + tk_k + 7 * (fmax16 + tlen_k) + 63

    tk_k_f = shake256_perms(48 + 16 * 33)
    kg_k_f = 8 * wots_k + 7
    fors_k_f = 33 * (2 * 64 + 63) + tk_k_f
    sign_k_f_cac = 21 * kg_k_f + fors_k_f + 2 + (35 + 35 * 15) - m16f
    sign_k_f_unc = 22 * kg_k_f + fors_k_f + 2
    ver_k_f_mean = 1 + 33 + 33 * 6 + tk_k_f + 22 * (m16f + tlen_k) + 66
    ver_k_f_max = 1 + 33 + 33 * 6 + tk_k_f + 22 * (fmax16 + tlen_k) + 66

    # --- FIPS 205 Category 3 (192-bit baselines): SLH-DSA-SHA2-192s & SHAKE-192s ---
    _, _, L192, m192f, fmax192 = wots_dp_stats(192, 16)
    assert (L192, fmax192) == (51, 750)
    tlen_192_s512, tk_192_s512 = sha512_comps(22 + 24 * 51), sha512_comps(22 + 24 * 17)
    assert (tlen_192_s512, tk_192_s512) == (10, 4)
    hmsg_192_s512 = sha512_comps(72 + 64) + sha512_comps(24 + 24 + 64 + 4)
    wots_192_s256 = 51 + 51 * 15
    kg_192_s256 = 1 + 512 * wots_192_s256
    kg_192_s512 = 1 + 512 * tlen_192_s512 + 511
    fors_192_s256 = 17 * (2 * 16384)
    fors_192_s512 = 17 * 16383 + tk_192_s512
    sign_192_s2_cac_256 = 1 + 6 * 512 * wots_192_s256 + fors_192_s256 + wots_192_s256 - m192f
    sign_192_s2_cac_512 = 1 + 6 * (512 * tlen_192_s512 + 511) + fors_192_s512 + hmsg_192_s512 + 4
    sign_192_s2_unc_256 = 1 + 7 * 512 * wots_192_s256 + fors_192_s256
    sign_192_s2_unc_512 = 1 + 7 * (512 * tlen_192_s512 + 511) + fors_192_s512 + hmsg_192_s512 + 4
    ver_192_s2_256_mean = 1 + 17 + 7 * m192f
    ver_192_s2_256_max = 1 + 17 + 7 * fmax192
    ver_192_s2_512 = 1 + hmsg_192_s512 + 17 * 14 + tk_192_s512 + 7 * tlen_192_s512 + 63
    r1cs_192_s2_mean = float(ver_192_s2_256_mean) * R1CS["SHA256"] + ver_192_s2_512 * R1CS["SHA512"]
    r1cs_192_s2_max = ver_192_s2_256_max * R1CS["SHA256"] + ver_192_s2_512 * R1CS["SHA512"]

    # SHAKE-192 H_msg absorbs R(24)||PK.seed(24)||PK.root(24)||M'(66) = 138 B >= 136 B rate -> 2 perms (PRF_msg = 1 perm).
    hmsg_192_k = shake256_perms(24 * 3 + 2 + 64)
    assert hmsg_192_k == 2
    tlen_192_k, tk_192_k = shake256_perms(56 + 24 * 51), shake256_perms(56 + 24 * 17)
    assert (tlen_192_k, tk_192_k) == (10, 4)
    wots_192_k = 51 + 51 * 15 + tlen_192_k
    kg_192_k = 512 * wots_192_k + 511
    fors_192_k = 17 * (2 * 16384 + 16383) + tk_192_k
    sign_192_k_cac = 6 * kg_192_k + fors_192_k + 1 + hmsg_192_k + (51 + 51 * 15) - m192f
    sign_192_k_unc = 7 * kg_192_k + fors_192_k + 1 + hmsg_192_k
    ver_192_k_mean = hmsg_192_k + 17 + 17 * 14 + tk_192_k + 7 * (m192f + tlen_192_k) + 63
    ver_192_k_max = hmsg_192_k + 17 + 17 * 14 + tk_192_k + 7 * (fmax192 + tlen_192_k) + 63

    # --- NIST SP 800-230 IPD (April 2026): Limited-Signature (2^24 cap) Parameter Sets ---
    _, _, L128_w4, m128_w4, fmax128_w4 = wots_dp_stats(128, 4)
    assert (L128_w4, fmax128_w4) == (68, 201)
    assert 16 * (1 + 6 * 25 + 68 + 22) == 3856
    tlen_230_s2, tk_230_s2 = sha256_comps(22 + 16 * 68), sha256_comps(22 + 16 * 6)
    assert (tlen_230_s2, tk_230_s2) == (18, 2)
    wots_230_s2 = 68 + 68 * 3 + tlen_230_s2
    kg_230_s2 = 1 + (1 << 22) * wots_230_s2 + ((1 << 22) - 1)
    fors_230_s2 = 6 * (2 * (1 << 24) + ((1 << 24) - 1)) + tk_230_s2
    sign_230_s2_cac = 1 + fors_230_s2 + hmsg_s2 + prfmsg_s2 + (68 + 68 * 3) - m128_w4
    sign_230_s2_unc = kg_230_s2 + fors_230_s2 + hmsg_s2 + prfmsg_s2
    ver_230_s2_mean = 1 + hmsg_s2 + 6 + 6 * 24 + tk_230_s2 + m128_w4 + tlen_230_s2 + 22
    ver_230_s2_max = 1 + hmsg_s2 + 6 + 6 * 24 + tk_230_s2 + fmax128_w4 + tlen_230_s2 + 22

    tlen_230_k, tk_230_k = shake256_perms(48 + 16 * 68), shake256_perms(48 + 16 * 6)
    assert (tlen_230_k, tk_230_k) == (9, 2)
    wots_230_k = 68 + 68 * 3 + tlen_230_k
    kg_230_k = (1 << 22) * wots_230_k + ((1 << 22) - 1)
    fors_230_k = 6 * (2 * (1 << 24) + ((1 << 24) - 1)) + tk_230_k
    sign_230_k_cac = fors_230_k + 2 + (68 + 68 * 3) - m128_w4
    sign_230_k_unc = kg_230_k + fors_230_k + 2
    ver_230_k_mean = 1 + 6 + 6 * 24 + tk_230_k + m128_w4 + tlen_230_k + 22
    ver_230_k_max = 1 + 6 + 6 * 24 + tk_230_k + fmax128_w4 + tlen_230_k + 22

    _, _, L192_w8, m192_w8, fmax192_w8 = wots_dp_stats(192, 8)
    assert (L192_w8, fmax192_w8) == (67, 462)
    assert 24 * (1 + 9 * 26 + 67 + 21) == 7752
    # SP 800-230 SHA2-192-24 (FIPS 205 §11.2.2 split: SHA-256 for F/PRF; SHA-512 for H/T_l/H_msg/PRF_msg)
    tlen_230_192_s512, tk_230_192_s512 = sha512_comps(22 + 24 * 67), sha512_comps(22 + 24 * 9)
    assert (tlen_230_192_s512, tk_230_192_s512) == (13, 2)
    wots_230_192_s256 = 67 + 67 * 7
    kg_230_192_s256 = 1 + (1 << 21) * wots_230_192_s256
    kg_230_192_s512 = 1 + (1 << 21) * tlen_230_192_s512 + ((1 << 21) - 1)
    fors_230_192_s256 = 9 * (2 * (1 << 25))
    fors_230_192_s512 = 9 * ((1 << 25) - 1) + tk_230_192_s512
    sign_230_192_s2_cac_256 = 1 + fors_230_192_s256 + wots_230_192_s256 - m192_w8
    sign_230_192_s2_cac_512 = 1 + fors_230_192_s512 + hmsg_192_s512 + 4
    sign_230_192_s2_unc_256 = kg_230_192_s256 + fors_230_192_s256
    sign_230_192_s2_unc_512 = kg_230_192_s512 + fors_230_192_s512 + hmsg_192_s512 + 4
    ver_230_192_s2_256_mean = 1 + 9 + m192_w8
    ver_230_192_s2_256_max = 1 + 9 + fmax192_w8
    ver_230_192_s2_512 = 1 + hmsg_192_s512 + 9 * 25 + tk_230_192_s512 + tlen_230_192_s512 + 21
    r1cs_230_192_s2_mean = float(ver_230_192_s2_256_mean) * R1CS["SHA256"] + ver_230_192_s2_512 * R1CS["SHA512"]
    r1cs_230_192_s2_max = ver_230_192_s2_256_max * R1CS["SHA256"] + ver_230_192_s2_512 * R1CS["SHA512"]

    tlen_230_192_k, tk_230_192_k = shake256_perms(56 + 24 * 67), shake256_perms(56 + 24 * 9)
    assert (tlen_230_192_k, tk_230_192_k) == (13, 3)
    wots_230_192_k = 67 + 67 * 7 + tlen_230_192_k
    kg_230_192_k = (1 << 21) * wots_230_192_k + ((1 << 21) - 1)
    fors_230_192_k = 9 * (2 * (1 << 25) + ((1 << 25) - 1)) + tk_230_192_k
    sign_230_192_k_cac = fors_230_192_k + 1 + hmsg_192_k + (67 + 67 * 7) - m192_w8
    sign_230_192_k_unc = kg_230_192_k + fors_230_192_k + 1 + hmsg_192_k
    ver_230_192_k_mean = hmsg_192_k + 9 + 9 * 25 + tk_230_192_k + m192_w8 + tlen_230_192_k + 21
    ver_230_192_k_max = hmsg_192_k + 9 + 9 * 25 + tk_230_192_k + fmax192_w8 + tlen_230_192_k + 21

    # --- PAIR 3B: SLH-DSA-SLINCS (SHA2 & SHAKE, 128-bit, 64 B msg) ---
    # SHA2 key-setup accounting: 2 precomputed 64 B key blocks (P and sk_seed) in KG & Sign;
    # 1 precomputed key block (P) in Verify. s128["sign_int_short"] = 195,375 already includes
    # 0x3 (K_msg) and 0x2 (H_msg_fin); HMAC-SHA256(SK_prf, 96 B) = 5 comps; HMAC-SHA256(K_msg, 64 B) = 5 comps.
    slhs2_ver_mean = 1 + s128["ver_fixed_short"] + 4 * s128["vf_mean"] + 5
    slhs2_ver_max = 1 + s128["ver_fixed_short"] + 4 * s128["vf_max"] + 5
    slhs2_kg = 2 + s128["kg_short"]
    slhs2_sign_int = 2 + s128["sign_int_short"] + 5 + 5
    slhs2_sign_unc = 2 + (s128["sign_unc_total"] - 2) + 5 + 5
    assert (slhs2_kg, slhs2_sign_int, slhs2_sign_unc) == (1253378, 195387, 1448457)

    slhsk_ver_mean, slhsk_ver_max = s128["ver_mean"], s128["ver_max"]
    slhsk_kg, slhsk_sign_int, slhsk_sign_unc = s128["kg_short"], s128["sign_int_total"], s128["sign_unc_total"]

    # --- REFERENCE: BLINCS := SLINCS-128[BLAKE3f, BLAKE3] ---
    # 195,377 primitive calls (128 KiB L3 cache); 64 B msg -> PRF_msg absorbs 96 B (2 compressions) -> 195,378 comps.
    bl_ver_mean, bl_ver_max = s128["ver_mean"], s128["ver_max"]
    bl_sign_calls_128k, bl_sign_calls_64k, bl_sign_calls_16k = (
        s128["sign_int_total"], s128["sign_cache64_total"], s128["sign_cache16_total"]
    )
    bl_sign_comps_128k = bl_sign_calls_128k + 1
    assert (bl_sign_calls_128k, bl_sign_calls_64k, bl_sign_calls_16k, bl_sign_comps_128k) == (
        195377, 195682, 197519, 195378
    )
    bl_r1cs_mean, bl_r1cs_max = float(bl_ver_mean) * R1CS["BLAKE3"], bl_ver_max * R1CS["BLAKE3"]

    print("=" * 104)
    print("SUMMARY TABLE: EXACT COUNTS & F2-R1CS (64 B msg; leanSPHINCS = 32 B fixed msg)")
    print("=" * 104)
    rows = [
        ("Bonsai Reg (160)",         bon_vk, bon_sig, f"{bon_kg_reg_b2s:,}s+{bon_kg_reg_b2b:,}b",
         f"{bon_sign_reg_b2s:,}s+{bon_sign_reg_b2b:,}b", f"{bon_sign_reg_unc_b2s:,}s+{bon_sign_reg_unc_b2b:,}b",
         f"{bon_ver_b2s}s+{bon_ver_b2b}b", bon_r1cs_ver / 1e6, bon_r1cs_ver / 1e6),
        ("Bonsai Cust (160)",        bon_vk, bon_sig, f"{bon_kg_cus_b2s:,}s+{bon_kg_cus_b2b:,}b",
         f"{bon_sign_cus_b2s:,}s+{bon_sign_cus_b2b:,}b", f"{bon_sign_cus_unc_b2s:,}s+{bon_sign_cus_unc_b2b:,}b",
         f"{bon_ver_b2s}s+{bon_ver_b2b}b", bon_r1cs_ver / 1e6, bon_r1cs_ver / 1e6),
        ("Bonsai-SLINCS (160)",      64, s160["sig"], f"{bs_kg:,}",
         f"{bs_sign_int:,}", f"{bs_sign_unc:,}", f"{float(bs_ver_mean):.1f}/{bs_ver_max}",
         bs_r1cs_mean / 1e6, bs_r1cs_max / 1e6),
        ("SLH-DSA-SHA2-192s",        48, 16224, f"{kg_192_s256:,}a+{kg_192_s512:,}b",
         f"{round(float(sign_192_s2_cac_256)):,}a+{sign_192_s2_cac_512:,}b",
         f"{sign_192_s2_unc_256:,}a+{sign_192_s2_unc_512:,}b",
         f"{float(ver_192_s2_256_mean):.1f}/{ver_192_s2_256_max}a+{ver_192_s2_512}b",
         r1cs_192_s2_mean / 1e6, r1cs_192_s2_max / 1e6),
        ("SLH-DSA-SHAKE-192s",       48, 16224, f"{kg_192_k:,}",
         f"{round(float(sign_192_k_cac)):,}", f"{sign_192_k_unc:,}",
         f"{float(ver_192_k_mean):.1f}/{ver_192_k_max}",
         float(ver_192_k_mean) * R1CS["Keccak"] / 1e6, ver_192_k_max * R1CS["Keccak"] / 1e6),
        ("leanSPHINCS (128)",        ls_vk, ls_sig, f"{ls_kg:,}",
         f"{round(ls_sign_cac):,}", f"{round(ls_sign_unc):,}", f"{ls_ver} (fixed)",
         ls_r1cs_ver / 1e6, ls_r1cs_ver / 1e6),
        ("leanSPHINCS-SLINCS",       64, s128["sig"], f"{lss_kg:,}",
         f"{lss_sign_int:,}", f"{lss_sign_unc:,}", f"{float(lss_ver_mean):.1f}/{lss_ver_max}",
         lss_r1cs_mean / 1e6, lss_r1cs_max / 1e6),
        ("SLH-DSA-SHA2-128s",        32, 7856, f"{kg_s2_s:,}",
         f"{round(float(sign_s2_s_cac)):,}", f"{sign_s2_s_unc:,}", f"{float(ver_s2_s_mean):.1f}/{ver_s2_s_max}",
         float(ver_s2_s_mean) * R1CS["SHA256"] / 1e6, ver_s2_s_max * R1CS["SHA256"] / 1e6),
        ("SLH-DSA-SHA2-128f",        32, 17088, f"{kg_s2_f:,}",
         f"{round(float(sign_s2_f_cac)):,}", f"{sign_s2_f_unc:,}", f"{float(ver_s2_f_mean):.1f}/{ver_s2_f_max}",
         float(ver_s2_f_mean) * R1CS["SHA256"] / 1e6, ver_s2_f_max * R1CS["SHA256"] / 1e6),
        ("SP800-230 SHA2-128-24",    32, 3856, f"{kg_230_s2:,}",
         f"{round(float(sign_230_s2_cac)):,}", f"{sign_230_s2_unc:,}", f"{float(ver_230_s2_mean):.1f}/{ver_230_s2_max}",
         float(ver_230_s2_mean) * R1CS["SHA256"] / 1e6, ver_230_s2_max * R1CS["SHA256"] / 1e6),
        ("SLH-DSA-SLINCS-SHA2",      64, s128["sig"], f"{slhs2_kg:,}",
         f"{slhs2_sign_int:,}", f"{slhs2_sign_unc:,}", f"{float(slhs2_ver_mean):.1f}/{slhs2_ver_max}",
         float(slhs2_ver_mean) * R1CS["SHA256"] / 1e6, slhs2_ver_max * R1CS["SHA256"] / 1e6),
        ("SLH-DSA-SHAKE-128s",       32, 7856, f"{kg_k_s:,}",
         f"{round(float(sign_k_s_cac)):,}", f"{sign_k_s_unc:,}", f"{float(ver_k_s_mean):.1f}/{ver_k_s_max}",
         float(ver_k_s_mean) * R1CS["Keccak"] / 1e6, ver_k_s_max * R1CS["Keccak"] / 1e6),
        ("SLH-DSA-SHAKE-128f",       32, 17088, f"{kg_k_f:,}",
         f"{round(float(sign_k_f_cac)):,}", f"{sign_k_f_unc:,}", f"{float(ver_k_f_mean):.1f}/{ver_k_f_max}",
         float(ver_k_f_mean) * R1CS["Keccak"] / 1e6, ver_k_f_max * R1CS["Keccak"] / 1e6),
        ("SP800-230 SHAKE-128-24",   32, 3856, f"{kg_230_k:,}",
         f"{round(float(sign_230_k_cac)):,}", f"{sign_230_k_unc:,}", f"{float(ver_230_k_mean):.1f}/{ver_230_k_max}",
         float(ver_230_k_mean) * R1CS["Keccak"] / 1e6, ver_230_k_max * R1CS["Keccak"] / 1e6),
        ("SP800-230 SHA2-192-24",    48, 7752, f"{kg_230_192_s256:,}a+{kg_230_192_s512:,}b",
         f"{round(float(sign_230_192_s2_cac_256)):,}a+{sign_230_192_s2_cac_512:,}b",
         f"{sign_230_192_s2_unc_256:,}a+{sign_230_192_s2_unc_512:,}b",
         f"{float(ver_230_192_s2_256_mean):.1f}/{ver_230_192_s2_256_max}a+{ver_230_192_s2_512}b",
         r1cs_230_192_s2_mean / 1e6, r1cs_230_192_s2_max / 1e6),
        ("SP800-230 SHAKE-192-24",   48, 7752, f"{kg_230_192_k:,}",
         f"{round(float(sign_230_192_k_cac)):,}", f"{sign_230_192_k_unc:,}", f"{float(ver_230_192_k_mean):.1f}/{ver_230_192_k_max}",
         float(ver_230_192_k_mean) * R1CS["Keccak"] / 1e6, ver_230_192_k_max * R1CS["Keccak"] / 1e6),
        ("SLH-DSA-SLINCS-SHAKE",     64, s128["sig"], f"{slhsk_kg:,}",
         f"{slhsk_sign_int:,}", f"{slhsk_sign_unc:,}", f"{float(slhsk_ver_mean):.1f}/{slhsk_ver_max}",
         float(slhsk_ver_mean) * R1CS["Keccak"] / 1e6, slhsk_ver_max * R1CS["Keccak"] / 1e6),
        ("BLINCS (BLAKE3, 128)",     64, s128["sig"], f"{s128['kg_short']:,}",
         f"{bl_sign_calls_128k:,} ({bl_sign_comps_128k:,}c)", f"{s128['sign_unc_total']:,}",
         f"{float(bl_ver_mean):.1f}/{bl_ver_max}", bl_r1cs_mean / 1e6, bl_r1cs_max / 1e6),
    ]
    for name, vk, sig, kg, sg, su, vf, rm, rx in rows:
        print(f"{name:23s} | VK={vk:2d} Sig={sig:5d} | KG={kg:22s} | Cac={sg:21s} | Unc={su:18s} | Ver={vf:16s} | R1CS={rm:5.2f}/{rx:5.2f}M")

    print("\n" + "=" * 104)
    print("EXACT BINOMIAL FORS EXPECTED-SLOT SECURITY (bits) AT COMMON SIGNATURE COUNTS + 100x OWN CAP")
    print("=" * 104)
    qs_grid = [1 << 21, 1 << 24, 1 << 28, 10 ** 9, 1 << 30, 10 ** 10, 10 ** 11, 1 << 64]
    schemes_fors = [
        ("Bonsai Regular",       23, 32, 18, 10, 1 << 21),
        ("Bonsai Custody",       32, 32, 18, 10, 1 << 28),
        ("Bonsai-SLINCS (160)",  34, 34, 16, 12, 10 ** 9),
        ("SLH-DSA-192s",         63, 63, 17, 14, 1 << 64),
        ("leanSPHINCS (128)",    26, 26, 24, 10, 1 << 30),
        ("SLINCS-128 (all 4)",   34, 34, 15, 10, 10 ** 9),
        ("SP800-230 128-24",     22, 22,  6, 24, 1 << 24),
        ("SP800-230 192-24",     21, 21,  9, 25, 1 << 24),
        ("SLH-DSA-128s",         63, 63, 14, 12, 1 << 64),
        ("SLH-DSA-128f",         66, 66, 33,  6, 1 << 64),
    ]
    hdr = f"{'Scheme':22s} | " + " | ".join(f"{lbl:>7s}" for lbl in ["2^21", "2^24", "2^28", "10^9", "2^30", "10^10", "10^11", "2^64", "100xCap"])
    print(hdr)
    print("-" * len(hdr))
    overuse_100x = {}
    table2_expected = {
        "Bonsai Regular":      [162.76, 141.63,  94.26,  64.84,  63.21,  18.67,   9.00,   9.00,  99.44],
        "Bonsai Custody":      [184.68, 177.32, 163.52, 154.33, 153.76, 130.67,  91.90,   0.00, 116.17],
        "Bonsai-SLINCS (160)": [202.65, 196.68, 186.46, 179.93, 179.53, 163.81, 137.21,   0.00, 137.21],
        "SLH-DSA-192s":        [280.00, 277.00, 273.00, 271.10, 271.00, 267.78, 264.46, 193.91, 107.28],
        "leanSPHINCS (128)":   [215.06, 197.71, 159.54, 131.54, 129.81,  67.13,   9.15,   0.00,   8.10],
        "SLINCS-128 (all 4)":  [161.41, 155.74, 146.04, 139.84, 139.46, 124.53,  99.28,   0.00,  99.28],
        "SP800-230 128-24":    [139.41, 128.63, 107.68,  96.53,  95.92,  76.68,  56.76,   0.00,  92.08],
        "SP800-230 192-24":    [210.63, 193.69, 161.61, 144.82, 143.90, 115.02,  85.14,   0.00, 138.14],
        "SLH-DSA-128s":        [210.00, 207.00, 203.00, 201.10, 201.00, 197.78, 194.46, 133.75,  60.88],
        "SLH-DSA-128f":        [243.00, 240.00, 235.98, 234.04, 233.93, 230.25, 225.00, 131.36,  41.85],
    }
    for name, hl, ht, k, a, cap in schemes_fors:
        nums = [fors_exact_binom_bits(hl, ht, q, k, a) for q in qs_grid]
        b100 = fors_exact_binom_bits(hl, ht, 100 * cap, k, a)
        nums.append(b100)
        overuse_100x[name] = b100
        for got, exp in zip(nums, table2_expected[name]):
            assert abs(got - exp) < 0.015, (name, got, exp)
        print(f"{name:22s} | " + " | ".join(f"{x:7.2f}" for x in nums))
    assert abs(fors_exact_binom_bits(26, 26, 1182000000, 24, 10) - 127.44) < 0.015

    U = 10 ** 15
    print("\nMULTI-USER SEED COLLISION AT U = 10^15:")
    seed_exp = {}
    for bits in (128, 160, 192, 256):
        log2_w1 = 2 * math.log2(U) - 1 - bits
        log2_w2 = 3 * math.log2(U) - math.log2(6) - 2 * bits
        seed_exp[bits] = (log2_w1, log2_w2)
        print(f"  {bits:3d}-bit seed: omega=1 -> 2^({log2_w1:+.2f}); omega=2 -> 2^({log2_w2:+.2f})")
    assert abs(seed_exp[128][0] - (-29.34)) < 0.02
    assert abs(seed_exp[160][0] - (-61.34)) < 0.02
    assert abs(seed_exp[192][0] - (-93.34)) < 0.02
    assert abs(seed_exp[256][0] - (-157.34)) < 0.02
    assert abs(seed_exp[256][1] - (-365.10)) < 0.02

    print("\nFULL-TREE MULTI-USER REDUCTION WORK AT U = 10^15:")
    bon_leaf_total = 424 + 9
    full_trees = [
        ("SLINCS-128 (4L [7,7,8,12])",   ((1<<34)*(15*(512+1024+1023)+14) + ((1<<34)+(1<<27)+(1<<20)+(1<<12))*s128["wots_pk"] + (1<<34))),
        ("SLINCS-160 (4L [7,7,8,12])",   ((1<<34)*(16*(4096+4096+4095)+15) + ((1<<34)+(1<<27)+(1<<20)+(1<<12))*s160["wots_pk"] + (1<<34))),
        ("leanSPHINCS (3L [8,8,10])",    ((1<<26)*ls_fors + ((1<<26)+(1<<18)+(1<<10))*ls_wots_leaf + (1<<26))),
        ("Bonsai Cust (3L [8,8,16])",    ((1<<32)*55278 + ((1<<32)+(1<<24)+(1<<16))*bon_leaf_total + (1<<32))),
        ("SLH-DSA-128s (7L [9]*7)",      ((1<<63)*fors_s2_s + sum(1<<(9*i) for i in range(1, 8))*wots_s2)),
    ]
    uc_log2 = {}
    for name, cfull in full_trees:
        uc = math.log2(U * cfull)
        uc_log2[name] = uc
        print(f"  {name:30s}: C_full = 2^{math.log2(cfull):.2f},  U*C_full = 2^{uc:.2f}")
    assert abs(uc_log2["SLINCS-128 (4L [7,7,8,12])"] - 99.07) < 0.02
    assert abs(uc_log2["SLINCS-160 (4L [7,7,8,12])"] - 101.42) < 0.02
    assert abs(uc_log2["leanSPHINCS (3L [8,8,10])"] - 92.00) < 0.02
    assert abs(uc_log2["Bonsai Cust (3L [8,8,16])"] - 97.59) < 0.02
    assert abs(uc_log2["SLH-DSA-128s (7L [9]*7)"] - 130.23) < 0.02

    print("\n" + "=" * 104)
    print("CONSERVATIVE MULTI-USER U = 10^15 NA FORS BOUNDS ((r/2^a)^k, matching Doc 1 & Doc 2)")
    print("=" * 104)

    def fors_mu_na_conservative(H_live: int, H_total: int, k: int, a: int, qs: int, U_val: int = 10 ** 15):
        """Conservative Multinomial NA Chernoff upper bound matching verify_slincs_paper1.py:
        bounds per-slot forgery probability by deterministic non-decreasing g(r) = min(1, (r / 2^a)^k)."""
        with decimal.localcontext() as ctx:
            ctx.prec = 100
            D = decimal.Decimal
            twoH = D(2) ** H_live
            twoA = D(2) ** a
            p_hit = D(2) ** (H_live - H_total)
            lam = D(qs) / twoH
            om = D(1) - D(1) / twoA
            probs = []
            max_r = max(140, int(float(lam) + 12 * math.sqrt(max(1.0, float(lam))) + 30))
            if qs <= 10 ** 12:
                p = D(1) / twoH
                q = D(1) - p
                term = q ** qs
                for r in range(max_r):
                    if r > 0:
                        term = term * D(qs - r + 1) / D(r) * p / q
                    probs.append(term)
            else:
                term = (-lam).exp()
                for r in range(max_r):
                    if r > 0:
                        term = term * lam / D(r)
                    probs.append(term)
            f_exact = [(D(1) - om ** r) ** k for r in range(len(probs))]
            g_cons = [min(D(1), (D(r) / twoA) ** k) for r in range(len(probs))]
            u1_exact = p_hit * sum(probs[r] * f_exact[r] for r in range(len(probs)))
            lnU = D(U_val).ln()
            best = D(1)
            for r0 in range(1, min(110, len(probs) - 1)):
                tail = D(U_val) * p_hit * sum(probs[r] * g_cons[r] for r in range(r0 + 1, len(probs)))
                M = g_cons[r0]
                if M == 0:
                    continue
                tprob = sum(probs[r] for r in range(r0 + 1, len(probs)))
                for exp_c in range(-20, 120):
                    c = D("1.15") ** exp_c
                    s = c / M
                    if s * M > D(500):
                        break
                    ex = (
                        sum(probs[r] * ((s * g_cons[r]).exp() - D(1)) for r in range(r0 + 1))
                        + tprob * ((s * M).exp() - D(1))
                    )
                    if ex > D("1e50"):
                        break
                    ub = p_hit * (lnU + twoH * (D(1) + ex).ln()) / (s * twoH) + tail
                    if ub < best:
                        best = ub
            return -math.log2(float(u1_exact)), -math.log2(float(best))

    mu_cases = [
        ("Bonsai Regular  @ 2^21", 23, 32, 18, 10, 1 << 21),
        ("Bonsai Custody  @ 2^28", 32, 32, 18, 10, 1 << 28),
        ("Bonsai-SLINCS   @ 10^9", 34, 34, 16, 12, 10 ** 9),
        ("SP800-230 192-24@ 2^24", 21, 21,  9, 25, 1 << 24),
        ("SLH-DSA-192s    @ 2^64", 63, 63, 17, 14, 1 << 64),
        ("leanSPHINCS     @ 2^30", 26, 26, 24, 10, 1 << 30),
        ("SLINCS-128      @ 10^9", 34, 34, 15, 10, 10 ** 9),
        ("SP800-230 128-24@ 2^24", 22, 22,  6, 24, 1 << 24),
        ("SLH-DSA-128s    @ 2^64", 63, 63, 14, 12, 1 << 64),
        ("SLH-DSA-128f    @ 2^64", 66, 66, 33,  6, 1 << 64),
    ]
    mu_results = {}
    for label, hl, ht, k, a, qs in mu_cases:
        b1, bmu = fors_mu_na_conservative(hl, ht, k, a, qs)
        mu_results[label.strip()] = (b1, bmu)
        delta = bmu - b1
        dstr = " 0.00" if abs(delta) < 0.005 else f"{delta:+6.2f}"
        print(f"  {label:24s} | U=1: {b1:6.2f} b | U=10^15 NA: {bmu:6.2f} b | Delta: {dstr} b")

    assert abs(mu_results["SLINCS-128      @ 10^9"][1] - 129.24) < 0.03
    assert abs(mu_results["Bonsai-SLINCS   @ 10^9"][1] - 167.61) < 0.03
    assert abs(mu_results["Bonsai Regular  @ 2^21"][1] - 141.27) < 0.03
    assert abs(mu_results["Bonsai Custody  @ 2^28"][1] - 146.60) < 0.03
    assert abs(mu_results["leanSPHINCS     @ 2^30"][1] - 118.20) < 0.03
    assert abs(mu_results["SLH-DSA-128s    @ 2^64"][1] - 133.73) < 0.03
    assert abs(mu_results["SLH-DSA-128f    @ 2^64"][1] - 116.56) < 0.03
    assert abs(mu_results["SLH-DSA-192s    @ 2^64"][1] - 193.90) < 0.03
    assert abs(mu_results["SP800-230 128-24@ 2^24"][1] - 128.60) < 0.03
    assert abs(mu_results["SP800-230 192-24@ 2^24"][1] - 193.29) < 0.03

    # Full assertion coverage of all 18 Table-5 R1CS pairs & all prose ratios
    r1cs_expected = {
        "Bonsai Reg (160)": (10.80, 10.80), "Bonsai Cust (160)": (10.80, 10.80),
        "Bonsai-SLINCS (160)": (16.13, 23.21), "SLH-DSA-SHA2-192s": (82.46, 138.30),
        "SLH-DSA-SHAKE-192s": (120.09, 216.73), "leanSPHINCS (128)": (19.78, 19.78),
        "leanSPHINCS-SLINCS": (34.32, 49.46), "SLH-DSA-SHA2-128s": (48.68, 86.40),
        "SLH-DSA-SHA2-128f": (142.21, 260.76), "SP800-230 SHA2-128-24": (6.64, 8.83),
        "SLH-DSA-SLINCS-SHA2": (19.94, 28.69), "SLH-DSA-SHAKE-128s": (82.71, 147.99),
        "SLH-DSA-SHAKE-128f": (241.52, 446.71), "SP800-230 SHAKE-128-24": (11.00, 14.78),
        "SP800-230 SHA2-192-24": (20.43, 25.46), "SP800-230 SHAKE-192-24": (19.51, 28.22),
        "SLH-DSA-SLINCS-SHAKE": (34.32, 49.46), "BLINCS (BLAKE3, 128)": (9.21, 13.26),
    }
    for name, _vk, _sig, _kg, _sg, _su, _vf, rm, rx in rows:
        em, ex = r1cs_expected[name]
        assert abs(rm - em) < 0.015 and abs(rx - ex) < 0.015, (name, rm, rx, em, ex)

    # Assert exact SLH-DSA-SLINCS-SHA2 decomposition (+2 key blocks P, SK_seed in KG & Sign; +1 key block P in Verify)
    assert slhs2_kg == 2 + 1253376
    assert slhs2_sign_int == 2 + 195375 + 5 + 5 == 195387
    assert slhs2_sign_unc == 2 + 1448445 + 5 + 5 == 1448457
    assert round(float(slhs2_ver_mean), 1) == 898.9 and slhs2_ver_max == 1293
    assert (round(float(sign_s2_f_cac)), sign_s2_f_unc) == (102524, 106798)
    assert (round(float(sign_k_f_cac)), sign_k_f_unc) == (101670, 105904)
    assert (round(float(ver_192_k_mean), 1), ver_192_k_max) == (3127.2, 5644)
    assert (round(float(ver_230_192_k_mean), 1), ver_230_192_k_max) == (508.0, 735)
    assert (round(float(ver_230_192_s2_256_mean), 1), ver_230_192_s2_256_max, ver_230_192_s2_512) == (245.0, 472, 266)

    print("\nKEY HEAD-TO-HEAD RATIOS (ALL ASSERTED):")
    r_s2_ver_m = float(ver_s2_s_mean) / float(slhs2_ver_mean)
    r_s2_ver_x = ver_s2_s_max / slhs2_ver_max
    r_s2_sig_c = float(sign_s2_s_cac) / slhs2_sign_int
    r_s2_sig_u = sign_s2_s_unc / slhs2_sign_unc
    r_sk_ver_m = float(ver_k_s_mean) / float(slhsk_ver_mean)
    r_sk_ver_x = ver_k_s_max / slhsk_ver_max
    r_sk_sig_c = float(sign_k_s_cac) / slhsk_sign_int
    r_sk_sig_u = sign_k_s_unc / slhsk_sign_unc
    r_ls_ver_m = float(lss_ver_mean) / ls_ver
    r_ls_ver_x = lss_ver_max / ls_ver
    r_ls_sig_c = ls_sign_cac / lss_sign_int
    r_ls_sig_u = lss_sign_unc / ls_sign_unc
    r_bs_r1cs_m = bs_r1cs_mean / bon_r1cs_ver
    r_bs_r1cs_x = bs_r1cs_max / bon_r1cs_ver
    r_bl_ls_m = ls_r1cs_ver / bl_r1cs_mean
    r_bl_ls_x = ls_r1cs_ver / bl_r1cs_max
    r_bl_bon_m = bon_r1cs_ver / bl_r1cs_mean
    r_bl_bon_x = bl_r1cs_max / bon_r1cs_ver
    r_230_bl_x = bl_r1cs_max / (ver_230_s2_max * R1CS["SHA256"])

    print(f"  SLH-DSA-SLINCS-SHA2 vs SHA2-128s: Ver={r_s2_ver_m:.2f}x mean / {r_s2_ver_x:.2f}x max, Sign={r_s2_sig_c:.2f}x cac / {r_s2_sig_u:.2f}x unc, KG={slhs2_kg/kg_s2_s:.2f}x heavier")
    print(f"  SLH-DSA-SLINCS-SHAKE vs SHAKE-128s: Ver={r_sk_ver_m:.2f}x mean / {r_sk_ver_x:.2f}x max, Sign={r_sk_sig_c:.2f}x cac / {r_sk_sig_u:.2f}x unc, KG={slhsk_kg/kg_k_s:.2f}x heavier")
    print(f"  leanSPHINCS-SLINCS vs leanSPHINCS: Ver={r_ls_ver_m:.2f}x mean / {r_ls_ver_x:.2f}x max heavier, Sign={r_ls_sig_c:.2f}x fewer cac / {r_ls_sig_u:.2f}x MORE unc, KG={lss_kg/ls_kg:.2f}x heavier")
    print(f"  Bonsai-SLINCS vs Bonsai: Ver R1CS={r_bs_r1cs_m:.2f}x mean / {r_bs_r1cs_x:.2f}x max heavier, KG vs Cust={(bon_kg_cus_b2s+bon_kg_cus_b2b)/bs_kg:.2f}x fewer, Sig=+{s160['sig']-bon_sig} B")
    print(f"  BLINCS vs leanSPHINCS F2-R1CS: {r_bl_ls_m:.2f}x smaller (mean), {r_bl_ls_x:.2f}x smaller (max)")
    print(f"  BLINCS vs Bonsai F2-R1CS (128 vs 160): {r_bl_bon_m:.2f}x smaller (mean), {r_bl_bon_x:.2f}x LARGER (max: 13.26M vs 10.80M)")
    print(f"  BLINCS vs SP800-230 SHA2-128-24 F2-R1CS: {r_230_bl_x:.2f}x LARGER (max: 13.26M vs {ver_230_s2_max*R1CS['SHA256']/1e6:.2f}M)")
    assert abs(r_s2_ver_m - 2.44) < 0.01 and abs(r_s2_ver_x - 3.01) < 0.01
    assert abs(r_s2_sig_c - 9.86) < 0.01 and abs(r_s2_sig_u - 1.53) < 0.01
    assert abs(r_sk_ver_m - 2.41) < 0.01 and abs(r_sk_ver_x - 2.99) < 0.01
    assert abs(r_sk_sig_c - 9.78) < 0.01 and abs(r_sk_sig_u - 1.52) < 0.01
    assert abs(r_ls_ver_m - 1.74) < 0.01 and abs(r_ls_ver_x - 2.50) < 0.01
    assert abs(r_ls_sig_c - 1.30) < 0.01 and abs(r_ls_sig_u - 2.76) < 0.01
    assert abs(r_bs_r1cs_m - 1.49) < 0.01 and abs(r_bs_r1cs_x - 2.15) < 0.01
    assert abs(r_bl_ls_m - 2.15) < 0.01 and abs(r_bl_ls_x - 1.49) < 0.01
    assert abs(r_bl_bon_m - 1.17) < 0.01 and abs(r_bl_bon_x - 1.23) < 0.01
    assert abs(r_230_bl_x - 1.50) < 0.02
    assert round(float(sign_230_s2_cac) / slhs2_sign_int) == 1546
    # Additional prose ratios across §4.1 & §4.2
    assert abs(bs_sign_int / (bon_sign_cus_b2s + bon_sign_cus_b2b) - 1.42) < 0.01
    assert abs(bs_sign_int / (bon_sign_reg_b2s + bon_sign_reg_b2b) - 2.27) < 0.01
    assert abs((bon_kg_cus_b2s + bon_kg_cus_b2b) / bs_kg - 16.53) < 0.01
    assert abs((bon_sign_cus_unc_b2s + bon_sign_cus_unc_b2b) / bs_sign_unc - 13.48) < 0.05
    assert abs(lss_kg / ls_kg - 4.62) < 0.01
    assert abs(slhs2_kg / kg_s2_s - 4.29) < 0.01 and abs(slhsk_kg / kg_k_s - 4.33) < 0.01
    assert round(slhs2_kg / kg_s2_f) == 274
    assert abs(slhs2_sign_int / float(sign_s2_f_cac) - 1.91) < 0.01
    assert abs(slhsk_sign_int / float(sign_k_f_cac) - 1.92) < 0.01
    assert abs(float(ver_s2_f_mean) / float(slhs2_ver_mean) - 7.13) < 0.05
    assert abs((float(ver_s2_s_mean) * R1CS["SHA256"]) / bl_r1cs_mean - 5.29) < 0.01
    assert abs((ver_s2_s_max * R1CS["SHA256"]) / bl_r1cs_max - 6.51) < 0.01
    assert abs(ls_r1cs_ver / bon_r1cs_ver - 1.83) < 0.01
    assert abs(r1cs_192_s2_max / bon_r1cs_ver - 12.81) < 0.05
    assert abs((ver_s2_s_max * R1CS["SHA256"]) / bon_r1cs_ver - 8.00) < 0.01
    assert abs((bon_kg_cus_b2s + bon_kg_cus_b2b) / (kg_192_s256 + kg_192_s512) - 67.2) < 0.2
    assert abs((bon_kg_cus_b2s + bon_kg_cus_b2b) / kg_s2_s - 97.3) < 0.2
    assert abs(float(ver_k_s_mean) / ls_ver - 4.18) < 0.01
    assert abs(ver_k_s_max / ls_ver - 7.48) < 0.01
    assert abs(float(sign_k_s_cac) / ls_sign_cac - 7.52) < 0.01
    assert abs(sign_k_s_unc / ls_sign_unc - 4.19) < 0.01
    assert abs((float(slhs2_ver_mean) * R1CS["SHA256"]) / bl_r1cs_mean - 2.16) < 0.01
    assert abs(lss_r1cs_mean / bl_r1cs_mean - 3.73) < 0.01
    print("ALL MATCHED-COMPARISON ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
