#!/usr/bin/env python3
"""Independent verifier for all BLINCS (rev 2026-12-23, k=16, a=8) FORS occupancy
and SlotFilter security figures in BLINCS_SPEC.tex (Table 7, R1, Table 13, App. B, App. D)."""

import math


def cover_exact(a: int, k: int, r: int) -> float:
    if r == 0:
        return 0.0
    return (-math.expm1(r * math.log1p(-(2.0 ** (-a))))) ** k


def fors_bits_exact_cover(U: int, q_s: int, h_live: int, h_total: int, k: int = 16, a: int = 8) -> float:
    """Classical single-user Binomial (U=1) or worst-user Multinomial NA (U>1) FORS occupancy bits."""
    N = 1 << h_live
    p = 1.0 / N
    lam0 = q_s * p
    r_max = min(q_s, max(120, int(lam0 + 40 * math.sqrt(max(lam0, 1.0)) + 250)))
    r0_hi_pad = max(80, int(25 * math.sqrt(max(lam0, 1.0)) + 80))
    lp = [q_s * math.log1p(-p)]
    for r in range(1, r_max + 1):
        lp.append(lp[-1] + math.log((q_s + 1 - r) / (r * (N - 1))) if r <= q_s else -math.inf)
    g = [cover_exact(a, k, r) for r in range(r_max + 1)]
    if U == 1:
        val = sum(math.exp(lp[r]) * g[r] for r in range(1, r_max + 1))
        return -math.log2(val) + (h_total - h_live)
    lnU = math.log(U)
    best = 1.0
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    for r0 in range(max(1, int(lam0) + 1), min(r_max - 5, int(lam0) + r0_hi_pad)):
        tail = U * sum(math.exp(lp[r]) * g[r] for r in range(r0 + 1, r_max + 1))
        if tail >= best:
            continue
        gr0 = max(g[r0], 1e-300)
        lo, hi = math.log(lnU / gr0) - 8.0, math.log(lnU / gr0) + 10.0

        def eval_ll(ll: float) -> float:
            lam = math.exp(ll)
            s = 0.0
            for r in range(1, r_max + 1):
                x = lam * g[min(r, r0)]
                if x > 700.0:
                    return 1e300
                s += math.exp(lp[r]) * math.expm1(x)
            return (lnU + N * math.log1p(s)) / (lam * N) + tail

        best_ll, best_v = lo, 1e300
        for i in range(60):
            ll = lo + (hi - lo) * i / 59.0
            v = eval_ll(ll)
            if v < best_v:
                best_v, best_ll = v, ll
        a_l, b_l = best_ll - 0.5, best_ll + 0.5
        c_l, d_l = b_l - phi * (b_l - a_l), a_l + phi * (b_l - a_l)
        fc, fd = eval_ll(c_l), eval_ll(d_l)
        for _ in range(30):
            if fc < fd:
                b_l, d_l, fd = d_l, c_l, fc
                c_l = b_l - phi * (b_l - a_l)
                fc = eval_ll(c_l)
            else:
                a_l, c_l, fc = c_l, d_l, fd
                d_l = a_l + phi * (b_l - a_l)
                fd = eval_ll(d_l)
        v_opt = min(fc, fd)
        if v_opt < best:
            best = v_opt
    return -math.log2(best) + (h_total - h_live)


def req(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def main() -> None:
    U12, U15 = 10**12, 10**15

    # SlotFilter deterministic per-slot bounds (r = 1, 2, 3)
    req(round(-math.log2(cover_exact(8, 16, 1)), 2) == 128.00, "r=1")
    req(round(-math.log2(cover_exact(8, 16, 2)), 2) == 112.05, "r=2")
    req(round(-math.log2(cover_exact(8, 16, 3)), 2) == 102.73, "r=3")

    # Table 7 & R1 (Core H=33, k=16, a=8)
    req(round(fors_bits_exact_cover(1, 10**9, 33, 33), 2) == 111.97, "Core 1e9 U=1")
    req(round(fors_bits_exact_cover(U12, 10**9, 33, 33), 2) == 102.25, "Core 1e9 U=1e12")
    req(round(fors_bits_exact_cover(U15, 10**9, 33, 33), 2) == 100.33, "Core 1e9 U=1e15")
    req(round(fors_bits_exact_cover(U12, 2**30, 33, 33), 2) == 102.15, "Core 2^30 U=1e12")

    req(round(fors_bits_exact_cover(1, 10**10, 33, 33), 2) == 93.50, "Core 1e10 U=1")
    req(round(fors_bits_exact_cover(U12, 10**10, 33, 33), 2) == 89.02, "Core 1e10 U=1e12")
    req(round(fors_bits_exact_cover(U15, 10**10, 33, 33), 2) == 86.93, "Core 1e10 U=1e15")

    req(round(fors_bits_exact_cover(1, 10**11, 33, 33), 2) == 63.20, "Core 1e11 U=1")
    req(round(fors_bits_exact_cover(U12, 10**11, 33, 33), 2) == 63.18, "Core 1e11 U=1e12")
    req(round(fors_bits_exact_cover(U15, 10**11, 33, 33), 2) == 63.15, "Core 1e11 U=1e15")
    req(round(fors_bits_exact_cover(U15, 10**11, 33, 33), 1) == 63.1, "App D 63.1 rounded directly")

    # Table 13 (Appendix A profiles at U=10^12, 1x / 10x)
    for name, H, qs, e1, e10 in [
        ("[8]", 8, 128, 77.0, 57.7),
        ("[14]", 14, 4096, 84.9, 68.5),
        ("[7,14]", 21, 262144, 93.7, 79.3),
        ("[9,10,14]", 33, 10**9, 102.3, 89.0),
        ("[19,14]", 33, 10**9, 102.3, 89.0),
        ("[8,8,10,14]", 40, 10**11, 109.0, 95.1),
    ]:
        req(round(fors_bits_exact_cover(U12, qs, H, H), 1) == e1, f"{name} 1x")
        req(round(fors_bits_exact_cover(U12, 10 * qs, H, H), 1) == e10, f"{name} 10x")

    # Appendix B stuck single 2^19 epoch (U=10^12: single-epoch / full-space)
    for q, ep_exp, full_exp in [
        (10**5, 89.9, 103.9),
        (2**18, 84.3, 98.3),
        (10**6, 74.5, 88.5),
        (10**7, 51.8, 65.8),
    ]:
        req(round(fors_bits_exact_cover(U12, q, 19, 19), 1) == ep_exp, f"stuck ep q={q}")
        req(round(fors_bits_exact_cover(U12, q, 19, 33), 1) == full_exp, f"stuck full q={q}")

    print("PASS check_fors_20261223.py: all Table 7, R1, Table 13, App. B, and App. D FORS bounds verified!")


if __name__ == "__main__":
    main()
