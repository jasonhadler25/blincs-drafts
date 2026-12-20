#!/usr/bin/env python3
"""
Standalone exact outward-rounded integer enclosure verifier for ALL 66 cases
of Proposition 2 (H in 14..35, m in {1, 10, 100}, U = 10^15, k = 16, a = 11).

Uses ONLY Python arbitrary-precision integer arithmetic (zero floats in bounds;
explicit checks immune to `python -O`) on a 2^-640 fixed-point grid with strict
directed rounding, certifying:
  1. Every printed 4-decimal entry in Table 14 (Appendix B) is a certified strict
     lower bound on -log2(p_NA) (i.e. (p_den / p_num)^10000 > 2^printed_b4).
  2. Strict certified global minima AND unique minimizing heights across all 22
     heights (via directed upper bounds at each minimizer strictly below every
     competing height's certified lower bound):
       - 1x  : H = 30 in (133.2115, 133.2116) <= 133.4321 (min competing lower bound at H = 29)
       - 10x : H = 30 in (112.3755, 112.3756) <= 112.7049 (min competing lower bound at H = 31)
       - 100x: H = 31 in ( 69.6481,  69.6482) <=  69.6483 (min competing lower bound at H = 32; H = 30 > 69.6487)
"""
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

PREC = 640
ONE = 1 << PREC
U = 10**15
k = 16
a = 11
s = 1 << a
sk = s ** k  # 2^176


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"CERTIFICATION FAILED: {msg}")


def ceil_div(num: int, den: int) -> int:
    return (num + den - 1) // den


def parse_fixed4(text: str) -> int:
    """Exact decimal parser for 'DDD.DDDD' -> integer scaled by 10000 (zero float)."""
    m = re.fullmatch(r"(\d+)\.(\d{4})", text.strip())
    require(m is not None, f"Invalid 4-decimal string: {text!r}")
    return int(m.group(1)) * 10000 + int(m.group(2))


def exp_neg_invB_bounds(B: int, qs: int):
    """Exact directed lower/upper bounds on (1 - 1/B)^qs scaled by 2^PREC."""
    base_lo = (ONE * (B - 1)) // B
    base_hi = ceil_div(ONE * (B - 1), B)
    lo, hi = ONE, ONE
    e = qs
    bl, bh = base_lo, base_hi
    while e > 0:
        if e & 1:
            lo = (lo * bl) >> PREC
            hi = ceil_div(hi * bh, ONE)
        e >>= 1
        if e > 0:
            bl = (bl * bl) >> PREC
            bh = ceil_div(bh * bh, ONE)
    return lo, hi


def pow_rat_hi(num: int, den: int, exp_int: int) -> int:
    """Exact directed upper bound on (num/den)^exp_int scaled by 2^PREC."""
    res = ONE
    base = ceil_div(ONE * num, den)
    e = exp_int
    while e > 0:
        if e & 1:
            res = ceil_div(res * base, ONE)
        e >>= 1
        if e > 0:
            base = ceil_div(base * base, ONE)
    return res


def pow_rat_lo(num: int, den: int, exp_int: int) -> int:
    """Exact directed lower bound on (num/den)^exp_int scaled by 2^PREC."""
    res = ONE
    base = (ONE * num) // den
    e = exp_int
    while e > 0:
        if e & 1:
            res = (res * base) >> PREC
        e >>= 1
        if e > 0:
            base = (base * base) >> PREC
    return res


def ln_1p_invR_lo(R: int):
    """Exact rational lower bound on ln(1 + 1/R) via alternating Taylor series."""
    return 12 * R**3 - 6 * R**2 + 4 * R - 3, 12 * R**4


def verify_lnU_bounds():
    """Certify 34538776394910684/10^15 < ln(10^15) < 34538776394910686/10^15."""
    # Upper: exp(x_hi / 15) > 10 via positive Taylor prefix
    y_hi = Fraction(34538776394910686, 15 * 10**15)
    s_hi = Fraction(1, 1)
    t_hi = Fraction(1, 1)
    for j in range(1, 60):
        t_hi = t_hi * y_hi / j
        s_hi += t_hi
    require(s_hi > 10, "Taylor lower bound on exp(x_hi/15) failed to exceed 10")
    lnU_hi = ceil_div(34538776394910686 * ONE, 10**15)

    # Lower: exp(x_lo / 15) < 10 via Taylor prefix + geometric tail bound
    y_lo = Fraction(34538776394910684, 15 * 10**15)
    s_lo = Fraction(1, 1)
    t_lo = Fraction(1, 1)
    for j in range(1, 60):
        t_lo = t_lo * y_lo / j
        s_lo += t_lo
    rem_lo = (t_lo * y_lo / 60) / (1 - y_lo / 61)
    require(s_lo + rem_lo < 10, "Taylor upper bound on exp(x_lo/15) failed to stay below 10")
    lnU_lo = (34538776394910684 * ONE) // 10**15
    return lnU_lo, lnU_hi


def check_pow_gt_2b(p_num: int, p_den: int, b4: int) -> bool:
    """Strictly certify (p_den / p_num)^10000 > 2^b4 using 256-bit downward mantissa."""
    M = 256

    def to_lo(num: int, den: int):
        bl = num.bit_length() - den.bit_length()
        e = bl - M - 1
        m = num // (den << e) if e >= 0 else (num << (-e)) // den
        while m >= (1 << (M + 1)):
            m >>= 1
            e += 1
        while m < (1 << M):
            m = (num << (-e + 1)) // den if (-e + 1) >= 0 else num // (den << (e - 1))
            e -= 1
        require((m << e) * den <= num if e >= 0 else m * den <= (num << (-e)), "to_lo invariant")
        return m, e

    def mul_lo(x, y):
        m1, e1 = x
        m2, e2 = y
        m = (m1 * m2) >> M
        e = e1 + e2 + M
        while m >= (1 << (M + 1)):
            m >>= 1
            e += 1
        return m, e

    base = to_lo(p_den, p_num)
    res = (1 << M, -M)
    exp = 10000
    while exp > 0:
        if exp & 1:
            res = mul_lo(res, base)
        exp >>= 1
        if exp > 0:
            base = mul_lo(base, base)
    # res = (m, e) satisfies (p_den / p_num)^10000 >= m * 2^e with m >= 2^M.
    # Require strictly greater than 2^b4: either M + e > b4, or M + e == b4 and m > 2^M.
    return (M + res[1] > b4) or (M + res[1] == b4 and res[0] > (1 << M))


def check_pow_lt_2b(p_num: int, p_den: int, b4: int) -> bool:
    """Strictly certify (p_den / p_num)^10000 < 2^b4 using 256-bit UPWARD mantissa."""
    M = 256

    def to_hi(num: int, den: int):
        bl = num.bit_length() - den.bit_length()
        e = bl - M - 1
        m = ceil_div(num, den << e) if e >= 0 else ceil_div(num << (-e), den)
        while m >= (1 << (M + 1)):
            m = ceil_div(m, 2)
            e += 1
        while m < (1 << M):
            m = ceil_div(num << (-e + 1), den) if (-e + 1) >= 0 else ceil_div(num, den << (e - 1))
            e -= 1
        require((m << e) * den >= num if e >= 0 else m * den >= (num << (-e)), "to_hi invariant")
        return m, e

    def mul_hi(x, y):
        m1, e1 = x
        m2, e2 = y
        m = ceil_div(m1 * m2, 1 << M)
        e = e1 + e2 + M
        while m >= (1 << (M + 1)):
            m = ceil_div(m, 2)
            e += 1
        return m, e

    base = to_hi(p_den, p_num)
    res = (1 << M, -M)
    exp = 10000
    while exp > 0:
        if exp & 1:
            res = mul_hi(res, base)
        exp >>= 1
        if exp > 0:
            base = mul_hi(base, base)
    # res = (m, e) satisfies (p_den / p_num)^10000 <= m * 2^e < 2^(M + 1 + e).
    # Require strictly less than 2^b4: M + 1 + e <= b4 (so m * 2^e < 2^(M+1+e) <= 2^b4).
    return (M + 1 + res[1]) <= b4


def certify_case_lower_bits(H: int, qs: int, r0: int, R: int, lnU_hi: int) -> int:
    """Certify strict lower bound b4/10000 < -log2(p_NA)."""
    B = 1 << H
    p_lo, p_hi = exp_neg_invB_bounds(B, qs)
    mass_lo = 0
    M_hi = 0
    tail_hi = 0
    cur_lo, cur_hi = p_lo, p_hi
    for r in range(600):
        mass_lo += cur_lo
        rc = min(r, r0, s)
        zpow_hi = pow_rat_hi(R + 1, R, rc ** k)
        M_hi += ceil_div(cur_hi * zpow_hi, ONE)
        if r > r0:
            if r >= s:
                tail_hi += cur_hi
            else:
                tail_hi += ceil_div(cur_hi * (r ** k), sk)
        if r < qs:
            cur_lo = (cur_lo * (qs - r)) // ((r + 1) * (B - 1))
            cur_hi = ceil_div(cur_hi * (qs - r), (r + 1) * (B - 1))
        else:
            cur_lo = cur_hi = 0
    rem_hi = max(0, ONE - mass_lo)
    max_zpow_hi = pow_rat_hi(R + 1, R, min(r0, s) ** k)
    M_hi += ceil_div(rem_hi * max_zpow_hi, ONE)
    tail_hi += rem_hi

    x_hi = max(0, M_hi - ONE)
    x2_lo = (x_hi * x_hi) >> PREC
    x3_hi = ceil_div(ceil_div(x_hi * x_hi, ONE) * x_hi, ONE)
    lnM_hi = x_hi - (x2_lo >> 1) + ceil_div(x3_hi, 3)

    lam_num, lam_den = ln_1p_invR_lo(R)
    num1 = (lnU_hi + B * lnM_hi) * lam_den
    den1 = ONE * B * sk * lam_num
    p_num = num1 + U * tail_hi * B * sk * lam_num
    p_den = den1

    b4 = int(-(math.log2(p_num) - math.log2(p_den)) * 10000)
    while not check_pow_gt_2b(p_num, p_den, b4):
        b4 -= 1
    while check_pow_gt_2b(p_num, p_den, b4 + 1):
        b4 += 1
    return b4


def certify_case_upper_bits(H: int, qs: int, r0: int, R: int, lnU_lo: int) -> int:
    """Certify strict UPPER bound -log2(p_NA) < b4_hi/10000 using downward p_NA bound + upward powering."""
    B = 1 << H
    p_lo, _ = exp_neg_invB_bounds(B, qs)
    cur_lo = p_lo
    M_lo = 0
    tail_lo = 0
    for r in range(600):
        rc = min(r, r0, s)
        zpow_lo = pow_rat_lo(R + 1, R, rc ** k)
        M_lo += (cur_lo * zpow_lo) >> PREC
        if r > r0:
            if r >= s:
                tail_lo += cur_lo
            else:
                tail_lo += (cur_lo * (r ** k)) // sk
        if r < qs:
            cur_lo = (cur_lo * (qs - r)) // ((r + 1) * (B - 1))
        else:
            cur_lo = 0
    # Lower bound on ln(1 + x) >= x - x^2/2 for x >= 0 (increasing on [0,1])
    x_lo = max(0, M_lo - ONE)
    require(x_lo <= ONE, "x_lo exceeded 1")
    x2_hi = ceil_div(x_lo * x_lo, ONE)
    lnM_lo = max(0, x_lo - ceil_div(x2_hi, 2))
    # Since ln(1 + 1/R) < 1/R, p_NA >= term1_lo + U * tail_lo / ONE:
    p_lo_num = (lnU_lo + B * lnM_lo) * R + U * tail_lo * B * sk
    p_lo_den = ONE * B * sk

    b4_hi = int(-(math.log2(p_lo_num) - math.log2(p_lo_den)) * 10000) + 1
    while not check_pow_lt_2b(p_lo_num, p_lo_den, b4_hi):
        b4_hi += 1
    while check_pow_lt_2b(p_lo_num, p_lo_den, b4_hi - 1):
        b4_hi -= 1
    return b4_hi


def main() -> None:
    lnU_lo, lnU_hi = verify_lnU_bounds()
    print("PASS: exact rational Taylor enclosure certifies 34.538776394910684 < ln(10^15) < 34.538776394910686")

    default_tex = Path(__file__).resolve().parent / "BLINCS_SECURITY_REDUCTION.tex"
    tex_path = sys.argv[1] if len(sys.argv) > 1 else str(default_tex)
    tex = open(tex_path).read()
    tbl = tex.split(r"\label{tab:prop41_full}")[1].split(r"\end{tabular}")[0]
    entries = re.findall(
        r'(\d+)\s*&\s*([0-9,]+)\s*&\s*(\\textbf\{)?(\d+),\\\s*([0-9.]+)\}?\s*&\s*(\\textbf\{)?(\d+),\\\s*([0-9.]+)\}?\s*&\s*(\\textbf\{)?(\d+),\\\s*([0-9.]+)\}?',
        tbl,
    )
    require(len(entries) == 22, f"Expected 22 rows, got {len(entries)}")
    require({int(row[0]) for row in entries} == set(range(14, 36)), "Expected exact unique heights 14..35")

    h30_R = {1: 183587 * 10**15, 10: 261822 * 10**21, 100: 109870 * 10**31}
    cert_lo = {1: {}, 10: {}, 100: {}}
    meta = {}
    bold_H = {1: [], 10: [], 100: []}
    exact_match = 0

    for H_s, qm_s, bf1, r1, b1, bf10, r10, b10, bf100, r100, b100 in entries:
        H = int(H_s)
        qm = int(qm_s.replace(",", ""))
        if H <= 30:
            require(qm**8 <= 10 ** (3 * (H - 6)) < (qm + 1) ** 8, f"q_max rule failed at H={H}")
        else:
            require(qm == 10**9 * (1 << (H - 30)), f"q_max rule failed at H={H}")
        meta[H] = {"qm": qm}
        for m, bf, rs, bs in [(1, bf1, r1, b1), (10, bf10, r10, b10), (100, bf100, r100, b100)]:
            if bf:
                bold_H[m].append(H)
            r0 = int(rs)
            R = h30_R[m] if H == 30 else (r0**16 + 31) // 32
            meta[H][m] = (r0, R)
            b4_lo = certify_case_lower_bits(H, m * qm, r0, R, lnU_hi)
            printed_b4 = parse_fixed4(bs)
            require(printed_b4 <= b4_lo, f"H={H} m={m}: printed={printed_b4} > cert_lo={b4_lo}")
            if printed_b4 == b4_lo:
                exact_match += 1
            cert_lo[m][H] = b4_lo

    print(f"PASS: all 66/66 cases strictly outward-rounded certified (exact 4-dec match: {exact_match}/66)!")

    # Certify unique global minimizer for ALL THREE multipliers via upward-rounded upper bound < every other height's lower bound!
    expected_argmin = {1: 30, 10: 30, 100: 31}
    expected_floor = {1: 1330000, 10: 1120000, 100: 690000}
    for m in [1, 10, 100]:
        H_min = expected_argmin[m]
        require(bold_H[m] == [H_min], f"m={m}: bold table rows {bold_H[m]} != [{H_min}]")
        r0, R = meta[H_min][m]
        lo_min = cert_lo[m][H_min]
        hi_min = certify_case_upper_bits(H_min, m * meta[H_min]["qm"], r0, R, lnU_lo)
        comp_lo, comp_H = min((val, H) for H, val in cert_lo[m].items() if H != H_min)
        require(lo_min > expected_floor[m], f"m={m}: global min {lo_min} <= {expected_floor[m]}")
        require(hi_min <= comp_lo, f"m={m}: H={H_min} upper {hi_min} not <= min competing lower {comp_lo} (H={comp_H})")
        print(
            f"  m={m:3d}x: UNIQUE GLOBAL MIN CERTIFIED at H={H_min}: "
            f"{lo_min/10000:.4f} < -log2(p_NA) < {hi_min/10000:.4f} <= {comp_lo/10000:.4f} (min competing lower bound at H={comp_H})"
        )
    print("PASS: all 66 strict lower bounds, 3 strict thresholds (>133, >112, >69), and all 3 UNIQUE minimizing heights (30, 30, 31) CERTIFIED!")


if __name__ == "__main__":
    main()
