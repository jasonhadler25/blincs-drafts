#!/usr/bin/env python3
"""Exact 2^16-state DP verifying minimum active QRs/Gs across 1..14 half-rounds
of message-free R^7 (ChaCha14 / BLAKE2s-7(m=0) / f_B3(m=0))."""

COLS = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)]
DIAGS = [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]


def ok3(x, y, z):
    return (x + y + z) != 1


def build_feasible():
    feas = {0: [0]}
    for in_m in range(1, 16):
        a, b, c, d = (in_m >> 0) & 1, (in_m >> 1) & 1, (in_m >> 2) & 1, (in_m >> 3) & 1
        outs = []
        for out_m in range(1, 16):
            a2, b2, c2, d2 = (out_m >> 0) & 1, (out_m >> 1) & 1, (out_m >> 2) & 1, (out_m >> 3) & 1
            for mid in range(16):
                a1, b1, c1, d1 = (mid >> 0) & 1, (mid >> 1) & 1, (mid >> 2) & 1, (mid >> 3) & 1
                if (
                    ok3(a, b, a1) and ok3(d, a1, d1) and ok3(c, d1, c1) and ok3(b, c1, b1)
                    and ok3(a1, b1, a2) and ok3(d1, a2, d2) and ok3(c1, d2, c2) and ok3(b1, c2, b2)
                ):
                    outs.append(out_m)
                    break
        feas[in_m] = outs
    assert sum(len(v) for k, v in feas.items() if k != 0) == 135
    return feas


def solve_m0(feas, init_fn, n_half=14):
    INF = 999
    dp = [INF] * 65536
    for m in range(1, 65536):
        if init_fn(m):
            dp[m] = 0
    hist = []
    for hr in range(n_half):
        tuples = COLS if hr % 2 == 0 else DIAGS
        for (a, b, c, d) in tuples:
            ndp = [INF] * 65536
            bits = (1 << a, 1 << b, 1 << c, 1 << d)
            pat_val = [
                (bits[0] if p & 1 else 0)
                | (bits[1] if p & 2 else 0)
                | (bits[2] if p & 4 else 0)
                | (bits[3] if p & 8 else 0)
                for p in range(16)
            ]
            other = [1 << i for i in range(16) if i not in (a, b, c, d)]
            for idx in range(4096):
                base = 0
                x = idx
                bi = 0
                while x:
                    if x & 1:
                        base |= other[bi]
                    x >>= 1
                    bi += 1
                c0 = dp[base]
                if c0 < ndp[base]:
                    ndp[base] = c0
                for p in range(1, 16):
                    cp = dp[base | pat_val[p]]
                    if cp >= INF:
                        continue
                    nc = cp + 1
                    for o in feas[p]:
                        dst = base | pat_val[o]
                        if nc < ndp[dst]:
                            ndp[dst] = nc
            dp = ndp
        hist.append(min(dp[1:]))
    return hist, dp


if __name__ == "__main__":
    feas = build_feasible()
    h_any, _ = solve_m0(feas, lambda m: True)
    h_kb3, _ = solve_m0(feas, lambda m: (m & 0xFF00) == 0)
    h_kcc, _ = solve_m0(feas, lambda m: (m & 0xF00F) == 0)
    h_t2, _ = solve_m0(feas, lambda m: (m & ~((1 << 12) | (1 << 13))) == 0)
    h_t4, _ = solve_m0(feas, lambda m: (m & 0x0FFF) == 0)
    assert h_any[-1] == 24
    assert h_kb3[-1] == 25
    assert h_kcc[-1] == 25
    assert h_t2[-1] == 25
    assert h_t4[-1] == 25
    print("PASS: Exact m=0 active QR/G lower bounds over 1..14 half-rounds:")
    print("  Any 16-word (free-start):", h_any)
    print("  K-only f_B3(m=0) [0..7]: ", h_kb3)
    print("  K-only ChaCha14 [4..11]: ", h_kcc)
    print("  t-only [12..13]:         ", h_t2)
    print("  T-only [12..15]:         ", h_t4)
