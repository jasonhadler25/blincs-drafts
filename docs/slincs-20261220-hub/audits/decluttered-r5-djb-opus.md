# Round-5 Sign-off: `ad33b60` vs `69f86b4`

## Verified correct

**`cor:mu_dspr` algebra.**
- The pointwise trichotomy gives A_corr = A_other + A_same − A_many and A_base = A_other + A_many. The identities A_same + A_base = A_corr + 2A_many and Pr[val] = (A_corr − A_base) + 2A_many + A_other both check.
- The step A_many ≤ A_other is sound. The dummy-oracle run coincides with the real run exactly on val ∧ j* = j₀. Conditioned on Z, x_{j₀} is uniform on its fiber, and x′ is Z-measurable and lies in that fiber.
- B_tcrF's view is distributed identically to the real game, since P is independent of x and G constrains only P.

**`rem:dspr_remark` counterexample.** With f(1)=0, f(x)=x otherwise, and A(y)=y:
- Pr[W₁] = 1, Pr[x* = x] = 3/4, Pr[W₂] = 1/4.
- Score 3/4 minus baseline 1/2 gives Δ = +1/4.
- Both equalities are attained: 1 = 1/4 + 3/4, and 3/4 = 1/4 + 2/4.

**SLH-DSA cached-sign recount.** I recomputed the totals from scratch:

| Scheme | FORS + 3 | Lower layers | Base | + top cut points | Total |
|---|---|---|---|---|---|
| 128s | 172,021 | 6 × 287,743 | 1,898,479 | + 292.9 | 1,898,771.9 → **1,898,772** ✓ |
| 128f | 6,306 | 21 × 4,495 | 100,701 | + 292.9 | **100,994** ✓ |
| 192s | 835,570 | 6 × 418,815 | 3,348,460 | + ≈425.53 (my checksum-digit estimate) | **3,348,886** ✓ |

- The old figures were each +1.
- 7.88×, 3.79×, 4.30×, 15.3% and 1.59× all check.

**Quantum remark arithmetic.**
- 143.5/2 ≈ 72; 133.2/2 ≈ 67; 69.65/2 ≈ 35.
- 2^143.5/D_q is consistent with Zalka's O(P·D²/2^N) bound.
- The MAXDEPTH set {2^40, 2^64, 2^96} matches the NIST call.
- The target range 2^86–2^96 is consistent with U·N_W·L ≈ 2^85.8 and U·C_pub ≈ 2^96.

**Table 13 structure.**
- 17 columns: 8 + spacer + 8.
- Header ampersand counts place the `\multicolumn`s at 3–4/5–6/7–8 and 12–13/14–15/16–17, matching the `\cmidrule`s.
- The data rows align, and the regex parses exactly 22 rows.

**Certifier soundness.**
- Binomial recurrence (qs − r)/((r+1)(B−1)) is directed correctly.
- ln(1+x) bounds: x − x²/2 ≤ ln(1+x) ≤ x − x²/2 + x³/3 for x ≥ 0. The upper bound holds since f′ = x³/(1+x) ≥ 0.
- ln(1+1/R) lower bound: the 4-term alternating truncation is correct.
- The 1/λ ≥ R/s^k direction is correct.
- The ln 10¹⁵ enclosure's remainder bound y⁶⁰/60!/(1 − y/61) is valid.
- Mantissa powering is strict in both directions.
- The least-c check is genuinely two-sided over the reals.
- Strict-minimum certification (hi_min ≤ comp_lo) is valid.
- The q_max floor rule is exact at H = 14 and H = 30 (perfect 8th powers).
- Evaluating only at q_s = m·q_max is sufficient. Both M and the tail are expectations of functions nondecreasing in O, and Binomial(q_s, 1/B) is stochastically monotone in q_s.

**Remaining checks.** The following all check:
- Truncation and rounding: 112.3755 → 112.38; 69.6481 → 69.65.
- Spread: 0.0002–0.0006 bit across H = 30–35.
- tree₀ saturation: h₀ = H − 22, giving [13,8,14] at H = 35.
- β = 4 sizing: 1024 ≤ 1088 rate, and 512 ≥ 2N capacity.
- Merkle h_addr = h′ + 1.
- Online estimate: 3.67·10⁸, 2^97.60, 26.8 bits.
- Reduction count: 9 = 4 search + 5 distinguishing; 7 capped.

## Remaining defects

1. **Misattribution in `def:mu_dspr`.**
   - The sentence "Unlike~\cite{BH19}'s multi-target T-DSPR and opening-style games" is wrong. BH19 defines DSPR and its multi-target form; it has no opening-style game.
   - The openable-preimage game (T-openPRE) and ITSR come from HK22. The tweakable SM-DSPR comes from BHKNRS19/HK22.
   - Fix: "Unlike the DSPR games of~\cite{BH19,HK22} and the opening-style T-openPRE game of~\cite{HK22}, …".

2. **Name collision (editorial).**
   - The abstention/adaptive-selection variant reuses the name `SM-DSPR` and the superscript `\Adv^{\mathrm{SM-DSPR}}` of the standard game.
   - The disclaimer is present, but a distinct tag (e.g. `SM-DSPR^{\bot}` or `fl-SM-DSPR`) would prevent misreading the corollary as a bound in the standard assumption.
   - Recommended, not blocking.

3. **Cosmetic issues, non-blocking.**
   - The `prop:coverage` title still says "budget ceilings" while the body now says floor rule. This is semantically fine but jars against F1; consider "budget caps".
   - The certifier detects bold only from the bits field, so a bold r₀ with plain bits would pass unnoticed.
   - "Exact mean 425.5": the total 3,348,885.5 sits at a rounding boundary. My estimate (≈425.53) resolves it, but printing two more digits would make it self-checking.

Only item 1 is a factual error. It is a one-line citation fix with no mathematical impact.

Verdict: Minor Fix
