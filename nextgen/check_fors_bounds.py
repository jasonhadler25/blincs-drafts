"""Integer enclosures for the SLINCS FORS table (outside both kernels).

No numerical optimization at check time. Each row supplies a cutoff c and
an integer R, setting z = 1+1/R and lambda = s^k ln(z). Powers and binomial
masses are rounded outwards on a 640-bit fixed-point grid. The bit checks
use integer powers, not floating-point logarithms. Run with python3 -B.
"""
from fractions import Fraction

B, USERS, UNIT, LAST = 2**30, 10**15, 2**640, 512
# (q_s, c, R for k=16, R for k=18)
PARAMS = (
    (10**9, 23, 183587 * 10**15, 971178 * 10**17),
    (10**10, 56, 261822 * 10**21, 821066 * 10**24),
    (10**11, 215, 109870 * 10**31, 244337 * 10**35),
)
# Expected hundredths of a bit, (single user, worst user).
ROWS = {
    (16, 11): ((14345, 13321), (11401, 11238), (7025, 6965)),
    (18, 11): ((15950, 14614), (12727, 12327), (7881, 7813)),
    (18, 12): ((17748, 16414), (14521, 14127), (9647, 9613)),
}


def div(x, y, up):
    return (x + (y - 1 if up else 0)) // y


def power(base, n, up):
    # base and result both scaled by UNIT; all operands nonnegative.
    result = UNIT
    while n:
        if n & 1:
            result = div(result * base, UNIT, up)
        base = div(base * base, UNIT, up)
        n >>= 1
    return result


def binomial(q, up):
    # P[r+1] / P[r] = (q-r) / ((r+1)(B-1)).
    masses = [power(UNIT - UNIT // B, q, up)]
    for r in range(LAST):
        masses.append(div(masses[-1] * (q - r), (r + 1) * (B - 1), up))
    return masses


def log_bound(y, R, up):
    """Bound log_z(y/UNIT) by comparing y with powers in the other direction."""
    z = UNIT + div(UNIT, R, not up)
    if not UNIT < z or y < UNIT:
        raise ValueError('insufficient precision or logarithm argument below one')
    lo, hi = 0, 1
    while power(z, hi, not up) < y:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if power(z, mid, not up) < y:
            lo = mid
        else:
            hi = mid
    if up:
        if power(z, hi, False) < y:
            raise ArithmeticError('upper logarithm witness failed')
        return hi
    if power(z, lo, True) > y:
        raise ArithmeticError('lower logarithm witness failed')
    return lo


def enclosure(k, a, c, R, pair, up):
    s = 1 << a
    masses, opposite = pair[up], pair[not up]
    # The omitted probability after LAST is bounded by using the opposite
    # rounding direction on the partial sum. Both payoffs are at most one.
    omitted = max(0, UNIT - sum(opposite)) if up else 0
    if LAST >= s or not 0 < c < LAST:
        raise ValueError('cutoff or leaf width outside the checked regime')
    single = omitted
    for r in range(1, LAST + 1):
        if masses[r]:
            e = s**r
            single += div(masses[r] * (e - (s - 1)**r)**k, e**k, up)
    scale = s**k
    z = UNIT + div(UNIT, R, up)
    # M = 1 + E[z^min(O,c)^k - 1]; the clipped tail is constant.
    moment = UNIT
    for r in range(1, c):
        moment += div(masses[r] * (power(z, r**k, up) - UNIT), UNIT, up)
    clipped = max(0, UNIT - sum(opposite[:c]))
    moment += div(clipped * (power(z, c**k, up) - UNIT), UNIT, up)
    spill = sum(masses[r] * r**k for r in range(c + 1, LAST + 1)) + omitted * scale
    # For the upper endpoints z^T >= U M^B. This choice also works for
    # the integer tangent bound since R*U*M^B/z^T <= R cancels its -R.
    T = log_bound(USERS * UNIT, R, up) + B * log_bound(moment, R, up)
    if T < R:
        raise ArithmeticError('tangent threshold too small')
    return Fraction(single, UNIT), Fraction(T, B * scale) + Fraction(USERS * spill, UNIT * scale)


def check_round(low, high, cents):
    # Strictly inside the rounding cell for -log2(p) in hundredths.
    if not (0 < low <= high < 1 and
            (low.numerator**200 << (2*cents+1)) > low.denominator**200 and
            (high.numerator**200 << (2*cents-1)) < high.denominator**200):
        raise ArithmeticError(f'rounding enclosure failed at {cents} hundredths')
    return f'{cents // 100}.{cents % 100:02d}'


def main():
    print('N   q_s          c   single   worst    R')
    for j, (q, c, r16, r18) in enumerate(PARAMS):
        pair = binomial(q, False), binomial(q, True)
        for (k, a), rows in ROWS.items():
            R = r16 if k == 16 else r18
            low = enclosure(k, a, c, R, pair, False)
            high = enclosure(k, a, c, R, pair, True)
            results = [check_round(l, h, v) for l, h, v in zip(low, high, rows[j])]
            level = 128 if k == 16 else (144 if a == 11 else 160)
            print(f'{level} {q:<12} {c:<3} {results[0]:>7} {results[1]:>8}  {R}')


if __name__ == '__main__':
    main()
