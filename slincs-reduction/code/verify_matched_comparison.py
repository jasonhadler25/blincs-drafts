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
  - SLH-DSA (FIPS 205: SHA2-128s/f, SHAKE-128s/f)
  - SLH-DSA-SLINCS := SLINCS-128[SHA256f, HMAC-SHA256] & SLINCS-128[SHAKE256f, SHAKE256]
  - BLINCS := SLINCS-128[BLAKE3f, BLAKE3] (reference profile)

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


def fors_exact_binom_bits(h_total: int, q_s: int, k: int, a: int) -> float:
    with decimal.localcontext() as ctx:
        ctx.prec = 100
        p = decimal.Decimal(1) / decimal.Decimal(1 << h_total)
        one_minus_p = decimal.Decimal(1) - p
        q = decimal.Decimal(1) - decimal.Decimal(1) / decimal.Decimal(1 << a)
        total = decimal.Decimal(0)
        q_pow = decimal.Decimal(1)
        for j in range(k + 1):
            binom = decimal.Decimal(math.comb(k, j))
            base = one_minus_p + p * q_pow
            term = binom * (decimal.Decimal(q_s) * base.ln()).exp()
            total = total - term if (j % 2 == 1) else total + term
            q_pow *= q
        assert total > 0
        return float(-total.ln() / decimal.Decimal(2).ln())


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
    sign_int_short = 2 + fors_short + low_short + wots_pk_calls
    sign_int_total = sign_int_short + 2
    sign_unc_total = sign_int_total - wots_pk_calls + (4096 * wots_pk_calls + 4095)
    ver_fixed_short = 2 + k * (1 + a) + (k - 1) + 4 * (L - 1) + 34  # 0x3 K_msg + 0x2 H_msg_fin + FORS + WOTS BinFold + HT
    ver_mean_total = 1 + ver_fixed_short + 4 * vf_mean
    ver_max_total = 1 + ver_fixed_short + 4 * vf_max
    return {
        "N": N, "n": n, "L": L, "k": k, "a": a, "sig": sig_bytes,
        "wots_pk": wots_pk_calls, "kg_short": kg_short,
        "sign_int_short": sign_int_short, "sign_int_total": sign_int_total,
        "sign_unc_total": sign_unc_total,
        "ver_fixed_short": ver_fixed_short,
        "ver_mean": ver_mean_total, "ver_max": ver_max_total,
        "vf_mean": vf_mean, "vf_max": vf_max,
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with python3 -B (not -O)!")

    s128, s144, s160 = slincs_counts(128), slincs_counts(144), slincs_counts(160)
    assert (s128["sig"], s144["sig"], s160["sig"]) == (7632, 9644, 11672)
    assert (s128["kg_short"], s144["kg_short"], s160["kg_short"]) == (1253376, 1556480, 1720320)
    assert (s128["sign_int_total"], s144["sign_int_total"], s160["sign_int_total"]) == (195377, 293243, 412067)
    assert (round(float(s128["ver_mean"]), 1), s128["ver_max"]) == (893.9, 1288)
    assert (round(float(s144["ver_mean"]), 1), s144["ver_max"]) == (999.1, 1432)
    assert (round(float(s160["ver_mean"]), 1), s160["ver_max"]) == (1094.6, 1576)

    R1CS = {
        "BLAKE3": 10298,
        "BLAKE2s": round(10298 * 10 / 7),
        "BLAKE2b": round(10298 * (12 * 63) / (7 * 31)),
        "SHA256": 22187,
        "Keccak": 24 * 1600,
    }
    assert R1CS == {"BLAKE3": 10298, "BLAKE2s": 14711, "BLAKE2b": 35877, "SHA256": 22187, "Keccak": 38400}

    # --- PAIR 1A: Bonsai ZPQ-B2SB-160 (valargroup/bonsai @ 33a3165, 64 B msg, empty ctx) ---
    bon_sig, bon_vk = 7812, 40
    bon_trials = (1 << 160) / slice_count(53, 8, 232)
    assert abs(bon_trials - 4141) < 2.0, bon_trials
    bon_ver_b2s_body = 18 + 18 * 10 + 3 * b2s_comps(66) + 3 * 139 + 32
    bon_ver_b2s = 1 + bon_ver_b2s_body
    bon_ver_b2b_body = b2b_comps(62 + 64) + b2b_comps(104) + (b2b_comps(510) - 1) + 3 * (b2b_comps(1210) - 1)
    bon_ver_b2b = 1 + bon_ver_b2b_body
    bon_ver_b2s_raw = 2 * (18 + 18 * 10 + 3 * 139 + 32) + 3 * b2s_comps(66)
    bon_ver_b2b_raw = b2b_comps(62 + 64) + b2b_comps(104) + b2b_comps(510) + 3 * b2b_comps(1210)
    assert (bon_ver_b2s_body, bon_ver_b2s, bon_ver_b2b_body, bon_ver_b2b) == (653, 654, 32, 33)
    assert (bon_ver_b2s_raw, bon_ver_b2b_raw) == (1300, 36)
    bon_kg_reg_b2s = 512 * 424 + 511 + 7 + 1
    bon_kg_reg_b2b = 512 * 9 + 7 * 2 + 6 + 1
    bon_kg_cus_b2s = 65536 * 424 + 65535 + 1
    bon_kg_cus_b2b = 65536 * 9 + 6 + 1
    bon_sign_reg_b2s = 18 * (1024 + 1024 + 1023) + 2 * (128 * 424 + 128) + 424 + 3 * (53 + 232) + 3 * (1 + round(bon_trials))
    bon_sign_reg_b2b = 3 + 512 * 3 + 3 + 2 * (128 * 9 + 2) + 9
    bon_sign_cus_b2s = 18 * (1024 + 1024 + 1023) + 2 * (256 * 424 + 255) + 424 + 3 * (53 + 232) + 3 * (1 + round(bon_trials))
    bon_sign_cus_b2b = 3 + 1 * 3 + 3 + 2 * (256 * 9) + 9
    bon_r1cs_ver = bon_ver_b2s * R1CS["BLAKE2s"] + bon_ver_b2b * R1CS["BLAKE2b"]
    bon_r1cs_ver_raw = bon_ver_b2s_raw * R1CS["BLAKE2s"] + bon_ver_b2b_raw * R1CS["BLAKE2b"]

    # --- PAIR 1B: Bonsai-SLINCS := SLINCS-160[BLAKE2sf, BLAKE2s] (64 B msg) ---
    bs_ver_mean = 1 + s160["ver_fixed_short"] + 4 * s160["vf_mean"] + 2
    bs_ver_max = 1 + s160["ver_fixed_short"] + 4 * s160["vf_max"] + 2
    bs_kg = 2 + s160["kg_short"]
    bs_sign_int = 2 + s160["sign_int_short"] + 4
    bs_sign_unc = 2 + (s160["sign_unc_total"] - 2) + 4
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
    ls_sign_unc = 5 + (1024 * ls_wots_leaf + 1023) + ls_fors + ls_low + ls_wots_sign_3
    ls_sign_cac = 5 + ls_wots_leaf + ls_fors + ls_low + ls_wots_sign_3
    assert (ls_fors, ls_low) == (73708, 135678)
    ls_r1cs_ver = ls_ver * R1CS["Keccak"]

    # --- PAIR 2B: leanSPHINCS-SLINCS := SLINCS-128[Keccak256f, Keccak256] ---
    lss_ver_mean, lss_ver_max = s128["ver_mean"], s128["ver_max"]
    lss_kg, lss_sign_int, lss_sign_unc = s128["kg_short"], s128["sign_int_total"], s128["sign_unc_total"]
    lss_r1cs_mean, lss_r1cs_max = float(lss_ver_mean) * R1CS["Keccak"], lss_ver_max * R1CS["Keccak"]

    # --- PAIR 3A: SLH-DSA (FIPS 205: SHA2-128s/f & SHAKE-128s/f, 64 B msg) ---
    _, _, L16, m16f, fmax16 = wots_dp_stats(128, 16)
    assert (L16, fmax16) == (35, 510)
    tlen_s2, tk_s2 = sha256_comps(22 + 16 * 35), sha256_comps(22 + 16 * 14)
    hmsg_s2 = sha256_comps(48 + 64) + sha256_comps(16 + 16 + 32 + 4)
    wots_s2 = 35 + 35 * 15 + tlen_s2
    kg_s2_s = 1 + 512 * wots_s2 + 511
    fors_s2_s = 14 * (2 * 4096 + 4095) + tk_s2
    sign_s2_s_cac = 1 + 6 * (512 * wots_s2 + 511) + fors_s2_s + hmsg_s2 + 3 + (35 + 35 * 15) - m16f
    sign_s2_s_unc = 1 + 7 * (512 * wots_s2 + 511) + fors_s2_s + hmsg_s2 + 3
    ver_s2_s_mean = 1 + hmsg_s2 + 14 + 14 * 12 + tk_s2 + 7 * (m16f + tlen_s2) + 63
    ver_s2_s_max = 1 + hmsg_s2 + 14 + 14 * 12 + tk_s2 + 7 * (fmax16 + tlen_s2) + 63

    tk_s2_f = sha256_comps(22 + 16 * 33)
    hmsg_s2_f = sha256_comps(48 + 64) + 2 * sha256_comps(16 + 16 + 32 + 4)
    kg_s2_f = 1 + 8 * wots_s2 + 7
    fors_s2_f = 33 * (2 * 64 + 63) + tk_s2_f
    sign_s2_f_unc = 1 + 22 * (8 * wots_s2 + 7) + fors_s2_f + hmsg_s2_f + 3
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
    sign_k_f_unc = 22 * kg_k_f + fors_k_f + 2
    ver_k_f_mean = 1 + 33 + 33 * 6 + tk_k_f + 22 * (m16f + tlen_k) + 66
    ver_k_f_max = 1 + 33 + 33 * 6 + tk_k_f + 22 * (fmax16 + tlen_k) + 66

    # --- PAIR 3B: SLH-DSA-SLINCS (SHA2 & SHAKE, 128-bit, 64 B msg) ---
    slhs2_ver_mean = 1 + s128["ver_fixed_short"] + 4 * s128["vf_mean"] + 5
    slhs2_ver_max = 1 + s128["ver_fixed_short"] + 4 * s128["vf_max"] + 5
    slhs2_kg = 2 + s128["kg_short"]
    slhs2_sign_int = 2 + s128["sign_int_short"] + 10
    slhs2_sign_unc = 2 + (s128["sign_unc_total"] - 2) + 10

    slhsk_ver_mean, slhsk_ver_max = s128["ver_mean"], s128["ver_max"]
    slhsk_kg, slhsk_sign_int, slhsk_sign_unc = s128["kg_short"], s128["sign_int_total"], s128["sign_unc_total"]

    # --- REFERENCE: BLINCS := SLINCS-128[BLAKE3f, BLAKE3] ---
    bl_ver_mean, bl_ver_max = s128["ver_mean"], s128["ver_max"]
    bl_r1cs_mean, bl_r1cs_max = float(bl_ver_mean) * R1CS["BLAKE3"], bl_ver_max * R1CS["BLAKE3"]

    print("=" * 94)
    print("SUMMARY TABLE: EXACT COUNTS & F2-R1CS (64 B msg; leanSPHINCS = 32 B fixed msg)")
    print("=" * 94)
    rows = [
        ("Bonsai Reg (160)",      bon_vk, bon_sig, f"{bon_kg_reg_b2s:,}s+{bon_kg_reg_b2b:,}b",
         f"{bon_sign_reg_b2s:,}s+{bon_sign_reg_b2b:,}b", f"{bon_ver_b2s}s+{bon_ver_b2b}b",
         bon_r1cs_ver / 1e6, bon_r1cs_ver / 1e6),
        ("Bonsai Cust (160)",     bon_vk, bon_sig, f"{bon_kg_cus_b2s:,}s+{bon_kg_cus_b2b:,}b",
         f"{bon_sign_cus_b2s:,}s+{bon_sign_cus_b2b:,}b", f"{bon_ver_b2s}s+{bon_ver_b2b}b",
         bon_r1cs_ver / 1e6, bon_r1cs_ver / 1e6),
        ("Bonsai-SLINCS (160)",   64, s160["sig"], f"{bs_kg:,}s",
         f"{bs_sign_int:,}s", f"{float(bs_ver_mean):.1f}/{bs_ver_max}s",
         bs_r1cs_mean / 1e6, bs_r1cs_max / 1e6),
        ("leanSPHINCS (128)",     ls_vk, ls_sig, f"{ls_kg:,}k",
         f"{round(ls_sign_cac):,}k ({round(ls_sign_unc):,} unc)", f"{ls_ver}k (fixed)",
         ls_r1cs_ver / 1e6, ls_r1cs_ver / 1e6),
        ("leanSPHINCS-SLINCS",    64, s128["sig"], f"{lss_kg:,}k",
         f"{lss_sign_int:,}k", f"{float(lss_ver_mean):.1f}/{lss_ver_max}k",
         lss_r1cs_mean / 1e6, lss_r1cs_max / 1e6),
        ("SLH-DSA-SHA2-128s",     32, 7856, f"{kg_s2_s:,}",
         f"{round(float(sign_s2_s_cac)):,}", f"{float(ver_s2_s_mean):.1f}/{ver_s2_s_max}",
         float(ver_s2_s_mean) * R1CS["SHA256"] / 1e6, ver_s2_s_max * R1CS["SHA256"] / 1e6),
        ("SLH-DSA-SHA2-128f",     32, 17088, f"{kg_s2_f:,}",
         f"{sign_s2_f_unc:,} (unc)", f"{float(ver_s2_f_mean):.1f}/{ver_s2_f_max}",
         float(ver_s2_f_mean) * R1CS["SHA256"] / 1e6, ver_s2_f_max * R1CS["SHA256"] / 1e6),
        ("SLH-DSA-SLINCS-SHA2",   64, s128["sig"], f"{slhs2_kg:,}",
         f"{slhs2_sign_int:,}", f"{float(slhs2_ver_mean):.1f}/{slhs2_ver_max}",
         float(slhs2_ver_mean) * R1CS["SHA256"] / 1e6, slhs2_ver_max * R1CS["SHA256"] / 1e6),
        ("SLH-DSA-SHAKE-128s",    32, 7856, f"{kg_k_s:,}",
         f"{round(float(sign_k_s_cac)):,}", f"{float(ver_k_s_mean):.1f}/{ver_k_s_max}",
         float(ver_k_s_mean) * R1CS["Keccak"] / 1e6, ver_k_s_max * R1CS["Keccak"] / 1e6),
        ("SLH-DSA-SHAKE-128f",    32, 17088, f"{kg_k_f:,}",
         f"{sign_k_f_unc:,} (unc)", f"{float(ver_k_f_mean):.1f}/{ver_k_f_max}",
         float(ver_k_f_mean) * R1CS["Keccak"] / 1e6, ver_k_f_max * R1CS["Keccak"] / 1e6),
        ("SLH-DSA-SLINCS-SHAKE",  64, s128["sig"], f"{slhsk_kg:,}",
         f"{slhsk_sign_int:,}", f"{float(slhsk_ver_mean):.1f}/{slhsk_ver_max}",
         float(slhsk_ver_mean) * R1CS["Keccak"] / 1e6, slhsk_ver_max * R1CS["Keccak"] / 1e6),
        ("BLINCS (BLAKE3, 128)",  64, s128["sig"], f"{s128['kg_short']:,}",
         f"{s128['sign_int_total']:,}", f"{float(bl_ver_mean):.1f}/{bl_ver_max}",
         bl_r1cs_mean / 1e6, bl_r1cs_max / 1e6),
    ]
    for name, vk, sig, kg, sg, vf, rm, rx in rows:
        print(f"{name:22s} | VK={vk:2d} Sig={sig:5d} | KG={kg:22s} | Sign={sg:24s} | Ver={vf:14s} | R1CS={rm:5.1f}/{rx:5.1f}M")

    print("\n" + "=" * 94)
    print("FORS EXPECTED-SLOT SECURITY (bits) AT COMMON SIGNATURE COUNTS (q_s)")
    print("=" * 94)
    qs_grid = [1 << 21, 1 << 24, 1 << 28, 10 ** 9, 1 << 30, 10 ** 10, 10 ** 11, 1 << 64]
    schemes_fors = [
        ("Bonsai Regular",       23, 32, 18, 10),
        ("Bonsai Custody",       32, 32, 18, 10),
        ("Bonsai-SLINCS (160)",  34, 34, 16, 12),
        ("leanSPHINCS (128)",    26, 26, 24, 10),
        ("SLINCS-128 (all 3)",   34, 34, 15, 10),
        ("SLH-DSA-128s",         63, 63, 14, 12),
        ("SLH-DSA-128f",         66, 66, 33,  6),
    ]
    hdr = f"{'Scheme':22s} | " + " | ".join(f"{lbl:>8s}" for lbl in ["2^21", "2^24", "2^28", "10^9", "2^30", "10^10", "10^11", "2^64"])
    print(hdr)
    print("-" * len(hdr))
    for name, hl, ht, k, a in schemes_fors:
        vals = []
        for q in qs_grid:
            if q == (1 << 64) and hl <= 34:
                vals.append("   0.00*")
            else:
                b = fors_poisson_avg_bits(hl, ht, q, k, a)
                vals.append(f"{b:8.2f}")
        print(f"{name:22s} | " + " | ".join(vals))

    assert abs(fors_poisson_avg_bits(23, 32, 1 << 21, 18, 10) - 162.8) < 0.1
    assert abs(fors_poisson_avg_bits(23, 32, 1 << 24, 18, 10) - 141.6) < 0.1
    assert abs(fors_poisson_avg_bits(23, 32, 1 << 28, 18, 10) - 94.3) < 0.1
    assert abs(fors_poisson_avg_bits(32, 32, 1 << 28, 18, 10) - 163.5) < 0.1
    assert abs(fors_exact_binom_bits(34, 10 ** 9, 15, 10) - 139.84) < 0.02
    assert abs(fors_exact_binom_bits(34, 10 ** 9, 16, 12) - 179.93) < 0.02

    print("\nleanSPHINCS exact-Binom FORS:",
          f"10^9={fors_exact_binom_bits(26, 10**9, 24, 10):.2f} b,",
          f"2^30={fors_exact_binom_bits(26, 1<<30, 24, 10):.2f} b,",
          f"1.182e9={fors_exact_binom_bits(26, 1182000000, 24, 10):.2f} b,",
          f"10^10={fors_exact_binom_bits(26, 10**10, 24, 10):.2f} b,",
          f"10^11={fors_exact_binom_bits(26, 10**11, 24, 10):.2f} b")

    U = 10 ** 15
    print("\nMULTI-USER SEED COLLISION AT U = 10^15:")
    for bits in (128, 160, 256):
        log2_w1 = 2 * math.log2(U) - 1 - bits
        log2_w2 = 3 * math.log2(U) - math.log2(6) - 2 * bits
        print(f"  {bits:3d}-bit seed: omega=1 -> 2^({log2_w1:+.2f}); omega=2 -> 2^({log2_w2:+.2f})")

    print("\nFULL-TREE MULTI-USER REDUCTION WORK AT U = 10^15:")
    full_trees = [
        ("SLINCS-128 (4L [7,7,8,12])",   ((1<<34)*(15*(512+1024+1023)+14) + ((1<<34)+(1<<27)+(1<<20)+(1<<12))*305 + (1<<34))),
        ("SLINCS-160 (4L [7,7,8,12])",   ((1<<34)*(16*(4096+4096+4095)+15) + ((1<<34)+(1<<27)+(1<<20)+(1<<12))*419 + (1<<34))),
        ("leanSPHINCS (3L [8,8,10])",    ((1<<26)*73708 + ((1<<26)+(1<<18)+(1<<10))*264 + (1<<26))),
        ("Bonsai Cust (3L [8,8,16])",    ((1<<32)*55278 + ((1<<32)+(1<<24)+(1<<16))*433 + (1<<32))),
        ("SLH-DSA-128s (7L [9]*7)",      ((1<<63)*171993 + ((1<<63)+(1<<54)+(1<<45)+(1<<36)+(1<<27)+(1<<18)+(1<<9))*570)),
    ]
    for name, cfull in full_trees:
        print(f"  {name:30s}: C_full = 2^{math.log2(cfull):.2f},  U*C_full = 2^{math.log2(U * cfull):.2f}")

    print("\n" + "=" * 94)
    print("MULTI-USER U = 10^15 WORST-USER NA FORS BOUNDS AT EACH SCHEME'S BUDGET")
    print("=" * 94)

    def fors_mu_na(H_live: int, H_total: int, k: int, a: int, qs: int, U_val: int = 10 ** 15):
        with decimal.localcontext() as ctx:
            ctx.prec = 100
            D = decimal.Decimal
            twoH = D(2) ** H_live
            p_hit = D(2) ** (H_live - H_total)
            lam = D(qs) / twoH
            om = D(1) - D(1) / (D(2) ** a)
            probs = []
            if qs <= 10 ** 12:
                p = D(1) / twoH
                q = D(1) - p
                term = q ** qs
                for r in range(140):
                    if r > 0:
                        term = term * D(qs - r + 1) / D(r) * p / q
                    probs.append(term)
            else:
                term = (-lam).exp()
                for r in range(140):
                    if r > 0:
                        term = term * lam / D(r)
                    probs.append(term)
            f = [(D(1) - om ** r) ** k for r in range(len(probs))]
            u1 = p_hit * sum(probs[r] * f[r] for r in range(len(probs)))
            lnU = D(U_val).ln()
            best = D(1)
            for r0 in range(1, 100):
                tail = D(U_val) * p_hit * sum(probs[r] * f[r] for r in range(r0 + 1, len(probs)))
                M = f[r0]
                if M == 0:
                    continue
                tprob = sum(probs[r] for r in range(r0 + 1, len(probs)))
                for exp_c in range(-20, 120):
                    c = D("1.15") ** exp_c
                    s = c / M
                    if s * M > D(500):
                        break
                    ex = (
                        sum(probs[r] * ((s * f[r]).exp() - D(1)) for r in range(r0 + 1))
                        + tprob * ((s * M).exp() - D(1))
                    )
                    if ex > D("1e50"):
                        break
                    ub = p_hit * (lnU + twoH * (D(1) + ex).ln()) / (s * twoH) + tail
                    if ub < best:
                        best = ub
            return -math.log2(float(u1)), -math.log2(float(best))

    mu_cases = [
        ("Bonsai Regular  @ 2^21", 23, 32, 18, 10, 1 << 21, 141.45),
        ("Bonsai Custody  @ 2^28", 32, 32, 18, 10, 1 << 28, 146.74),
        ("Bonsai-SLINCS   @ 10^9", 34, 34, 16, 12, 10 ** 9, 167.64),
        ("leanSPHINCS     @ 2^30", 26, 26, 24, 10, 1 << 30, 119.37),
        ("SLINCS-128      @ 10^9", 34, 34, 15, 10, 10 ** 9, 129.36),
        ("SLH-DSA-128s    @ 2^64", 63, 63, 14, 12, 1 << 64, 133.75),
        ("SLH-DSA-128f    @ 2^64", 66, 66, 33,  6, 1 << 64, 124.23),
    ]
    for label, hl, ht, k, a, qs, exp_mu in mu_cases:
        b1, bmu = fors_mu_na(hl, ht, k, a, qs)
        assert abs(bmu - exp_mu) < 0.05, f"{label}: got {bmu:.2f}, expected {exp_mu:.2f}"
        print(f"  {label:24s} | U=1: {b1:6.2f} b | U=10^15 NA: {bmu:6.2f} b | Delta: {bmu - b1:+6.2f} b")

    print("\nKEY HEAD-TO-HEAD RATIOS:")
    print(f"  SLH-DSA-SLINCS-SHA2 vs SLH-DSA-SHA2-128s: Ver mean={float(ver_s2_s_mean)/float(slhs2_ver_mean):.2f}x, Ver max={ver_s2_s_max/slhs2_ver_max:.2f}x, Sign cached={float(sign_s2_s_cac)/slhs2_sign_int:.2f}x, KG={slhs2_kg/kg_s2_s:.2f}x slower")
    print(f"  SLH-DSA-SLINCS-SHAKE vs SLH-DSA-SHAKE-128s: Ver mean={float(ver_k_s_mean)/float(slhsk_ver_mean):.2f}x, Ver max={ver_k_s_max/slhsk_ver_max:.2f}x, Sign cached={float(sign_k_s_cac)/slhsk_sign_int:.2f}x, KG={slhsk_kg/kg_k_s:.2f}x slower")
    print(f"  leanSPHINCS-SLINCS vs leanSPHINCS: Ver mean={float(lss_ver_mean)/ls_ver:.2f}x slower, Sign cached={ls_sign_cac/lss_sign_int:.2f}x faster, KG={lss_kg/ls_kg:.2f}x slower, Sig={ls_sig - s128['sig']} B smaller")
    print(f"  Bonsai-SLINCS vs Bonsai Reg/Cust: Ver R1CS={bs_r1cs_mean/bon_r1cs_ver:.2f}x higher, Sign vs Reg={bs_sign_int/(bon_sign_reg_b2s+bon_sign_reg_b2b):.2f}x more, Sign vs Cust={bs_sign_int/(bon_sign_cus_b2s+bon_sign_cus_b2b):.2f}x more, KG vs Cust={(bon_kg_cus_b2s+bon_kg_cus_b2b)/bs_kg:.2f}x cheaper, Sig={s160['sig']-bon_sig} B larger")
    print(f"  BLINCS vs leanSPHINCS F2-R1CS Verify: {ls_r1cs_ver/bl_r1cs_mean:.2f}x smaller (mean), {ls_r1cs_ver/bl_r1cs_max:.2f}x (max)")
    print(f"  BLINCS vs Bonsai F2-R1CS Verify: {bon_r1cs_ver/bl_r1cs_mean:.2f}x smaller (mean), {bon_r1cs_ver/bl_r1cs_max:.2f}x (max)")
    print("ALL MATCHED-COMPARISON ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
