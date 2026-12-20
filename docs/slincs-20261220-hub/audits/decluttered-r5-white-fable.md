One fix is required before sign-off: the new `BL13` entry gives the wrong LNCS volume. I checked the diff and script by reading and hand-recomputation, not by running or compiling anything, and found no mathematical, cryptographic or structural error.

## Required fix

**`\bibitem{BL13}` volume number.** Bernstein–Lange, "Non-Uniform Cracks in the Concrete," is in ASIACRYPT 2013 Part II, which is LNCS **8270**, not 8269 (Part I). The pages 321–340 and ePrint 2012/318 are correct. Change `LNCS~8269` to `LNCS~8270`. The script hash is unaffected, since it covers only the `.py` file.

## What I verified

- **F1 and Table 13.**
  - The floor rule reproduces the printed `q_max` values at every height I spot-checked (H = 14–17, 22, 30, 31), and the script enforces both branches of the rule for all 22.
  - The table's column count, `\cmidrule` spans (3–4, 5–6, 7–8, 12–13, 14–15, 16–17) and spacer column are consistent, with no vertical rules.
  - Bold falls only on H = 30, 30, 31.
  - The prose's "0.0002–0.0006" spread matches the 100× column, and 133.21 / 112.38 / 69.65 are the correct nearest roundings.
- **Script against Appendix B prose.**
  - The 600 terms, 2⁻⁶⁴⁰ grid, ln(10¹⁵) enclosure, two-sided least-c test, 1-ulp truncation test and `R = ⌈r₀¹⁶/32⌉` all match the text.
  - Rounding directions are sound throughout.
  - The 12-hex prefix in the trust-boundary paragraph matches the full hash.
- **Corollary `cor:mu_dspr`.**
  - The three-case accounting gives `A_same + A_base = A_corr + 2A_many`.
  - The dummy-oracle event equals `val ∧ (j* = j₀)` and is Z-measurable.
  - Conditional fiber uniformity gives `A_many ≤ A_other`, and the final chain to `max{0,·} + 3A_other` is correct.
- **Remark `rem:dspr_remark`.** The four-element example gives Pr[W₁] = 1, Pr[x* = x] = 3/4, Pr[W₂] = 1/4, Δ = +1/4, with equality in both identities.
- **Definition 1.** The counts hold: nine reductions, four search plus five distinguishing, seven capped.
- **Quantum remark.** 2⁷², 2⁶⁷, 2³⁵, 2¹⁴³/D_q and 2⁶⁴ follow from 143.5, 133.2 and about 70 bits; the MAXDEPTH values and the Zalka and Wiener entries are correct.
- **Cache tiers.** +309 = 256 + 21 + 32, and +9,720 = 32·309 + 31 − 199.
- **Other numbers.** Keccak β = 4 holds, and 7.88× survives the −1 change to the SLH-DSA count.
- **Relocated footnotes.** Every fact from the Table 2 note, the Table `tab:metrics_compare` note and the chain-loss footnote reappears in Appendix C.

## Optional, non-blocking

1. **Stale numbers.** Search the full source and figures for `1,898,773`, `100,995` and `3,348,887`; the diff shows only the table cells changing.
2. **`\mref{M13}` → `\mref{M12}`.** I cannot confirm this retarget from the diff alone.
3. **Theorem 1 space sentence.** "Whereas lazy 𝓑₂ must retain…" promises a contrast, but its bound is no larger than 𝓑₁'s and drops the bare `Q_s` log term. Writing `Q_s` in place of `min(Q_s, U q_sk)` would be cleaner.
4. **Definition 1, "uniform algorithms."** For a fixed finite primitive the term has no formal content, which is BL13's own point. The sentence is saved by its second half, the nine explicit reductions; consider leading with that.
5. **Indicator notation.** The Appendix A proof mixes `\mathbb{I}[·]` and `\mathbf{1}[·]`; pick one.
6. **Table 13 type size.** The table is set at 5.9 pt against 6.5 pt notes elsewhere. A single 22-row, 8-column block would fit the measure at about 7.5 pt and read more easily.
7. **β sentence in §2.** It now runs past seventy words with a dash-enclosed aside; splitting it before "so a Keccak-…" would help.
8. **Script docstring, item 1.** "at c = r0 − 1" should read "sum to r0 − 1". Fixing it changes the SHA-256 in both places it is cited, so it may be better left alone.

Verdict: Minor Fix
