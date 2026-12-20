# Round-2 Verification: PR #2, #3, #4, #6, #7

I checked the arithmetic myself rather than trusting the changelog. Two things remain unverified: the Requirement P6(b) citation and the script SHA.

---

## PR #2: Proof and scope precisions. **Accept**

- **Expected draws.** 1/Pr[G] ≤ 1/(1−ε_seed) follows directly from Pr[¬G] ≤ ε_seed.
- **O(U) setup.** This is correct for duplicate detection by hashing or radix sort on 256-bit keys. Comparison sort would give O(U log U). Optionally add "expected" or "radix", but this does not block the PR.
- **Reduction counts.** B₃, B₅, B₆, B₇ are search games. B₁, B₂ and B₄,₁..₃ are distinguishing games. Seven reductions are capped, since PRG_S and PRF_msg use the unconditioned law. All three counts match Table `tab:games` and Step 1.
- **Merkle tweak height.** h_addr = h′+1 ∈ [1,h] matches the ranges for `0x6` (1≤h≤11) and `0xB` (1≤h≤h_ℓ). The node index idx≫(h′+1) is then u at that height. Consistent.
- **Space bound.** Recomputing visited subtrees from a fixed generator vector is deterministic, so both lazy worlds stay consistent.
- **Citation swap.** Replacing [M13] with [M12] is correct: M13 proves lazy≡full for G₀, which is the opposite point. "Formalized in" is slightly generous for hop lemmas, but it is no longer wrong.

---

## PR #3: Quantum cost framing. **Minor Fix**

The numbers are right:

- Zalka gives P·D²/2^N success, hence work Ω(2^N/D) for D ≤ 2^{N/2}.
- MAXDEPTH ∈ {2⁴⁰, 2⁶⁴, 2⁹⁶} is the actual 2016 NIST call.
- √(2^{143.45}) ≈ 2^{71.7} and √(2^{70.25}) ≈ 2^{35.1} are correct.
- The Wiener citation and its caveat about penalizing simulators too are fair.

Two omissions:

1. **Item 1 is stated single-target.** It never says why that is the right model. The reason is that distinct tweaks restrict each query to at most ω targets; that is the entire point of the address discipline. Without that sentence, a reader multiplies by p_wots ≈ 2^{85.8} and panics.
2. **Item 2 is half-done.** It is single-user Grover under an unstated U = 1. Across 10^{15} users the relevant classical figure is p_NA, not p_FORS. Also, 2⁷² exceeds both 2⁴⁰ and 2⁶⁴, so under those depth caps the parallel cost rises to about 2^{143}/D. The PR notes only that 2³⁵ fits under every cap; it should state both regimes.

A related point deserves one plain sentence. At 100× overuse, about 2³⁵ quantum H_msg evaluations heuristically forge, while elsewhere the paper says coverage "still exceeds 64 bits." That is honest only if stated next to the other claim.

---

## PR #4: Parameter and spec fixes. **Accept, conditional on one check**

I verified the following:

- **Cache tiers.**
  - The internal 256 KiB tier costs one leaf rebuild: c_β+256+21 = 309 calls.
  - The embedded tier stores heights 5–14, which is 1,023 nodes ≈ 16 KiB.
  - Rebuilding the height-5 subtree costs K₁(5) = 32·310−1 = 9,919 calls, minus the 199 already charged, giving +9,720 net. Correct.
- **H = 35 field limit.** With tree₀ < 2^{H−h₀} ≤ 2²², h₀ = 13 at H = 35. This is consistent with [H−22, 8, 14].
- **PK.root contrast.** FIPS 205 does compute H_msg(R, PK.seed, PK.root, M). Correct.
- **SLH-DSA cached Sign (−1 fix).** I recomputed all three from FORS + (d−1) full XMSS trees + top-layer cut points + 2 message calls:

  | Parameter set | Recomputed total | Reported |
  |---|---|---|
  | 128s | 172,019 + 6·287,743 + 292.9 + 2 = 1,898,771.9 | 1,898,772 |
  | 128f | 6,304 + 21·4,495 + 294.9 = 100,993.9 | 100,994 |
  | 192s | 835,568 + 6·418,815 + 427.5 = 3,348,885.5 | 3,348,886 (half-up) |

  The fix is right. The old numbers double-counted one call.

**The condition:** confirm that "Requirement P6(b)" exists in the cited spec revision (pinned at `1490aa1`, rev 2026-12-10). If P6(b) was added later, the citation points at a document that does not contain it. The Keccak check itself passes: capacity 512 ≥ 2N, and 1024 output bits ≤ the 1088-bit rate.

---

## PR #6: Appendix A, multi-user SM-DSPR corollary. **Minor Fix**

The algebra is correct:

- A_same + A_base = A_corr + 2A_many holds case by case.
- With A_many ≤ A_other, this gives Pr[val] ≤ max{0, Δ} + 3A_other.
- B_tcrF is a legal two-phase SM-TCR adversary on `0x5`.
- In the new example, f(0) = f(1) = 0 with A = id gives Pr[W₁] = 1, Pr[W₂] = 1/4 and Δ = +1/4. Both equalities hold after truncation.
- The permutation-vacuity remark is correct: always outputting 0 against a near-permutation scores about 1.

Two fixes needed:

1. **The measurability claim is asserted, not shown.** The proof says 1[val ∧ j* = j₀] and x′ are functions of Z. The run itself depends on x_{j₀} whenever B opens j₀. Define the dummy-oracle run, with open(j₀) answered by ⊥. On runs where B never opens j₀, it coincides with the real run. Then the event is a function of Z. This takes one sentence; write it.
2. **Unverified section number.** "[BH19, §5]": confirm that the section number is the multi-target DSPR material. Also say plainly that the ⊥/val-weighted, adaptive-j* variant has no third-party cryptanalysis behind it.

Wording: B_tcrF makes p_fors oracle queries, not leaf evaluations.

**Merge hazard:** PR #6 and PR #7 both rewrite the same "What is proved on paper" sentence and both insert after `rem:dspr_remark`. Rebase one onto the other.

---

## PR #7: Appendix B, 66-case certifier. **Minor Fix**

I read every line of the certifier. The core is sound:

- **ln U enclosure.** The lower bound uses a 60-term partial sum. The upper bound uses a geometric remainder with ratio y/61. Both are correct.
- **Log bounds.**
  - ln(1+x) ≤ x − x²/2 + x³/3 holds for all x ≥ 0, since the derivative is x³/(1+x).
  - ln(1+1/R) has a valid four-term lower bound, and 1/R is the upper bound.
- **Rounding directions.** Every floor and ceiling points the right way.
  - The tail after 600 terms, 1 − Σ lower, is charged at z^{r₀^k} and at 1.
  - The checks of p^{−10000} against 2^{b4} are exact on their mantissa ranges.
- **Truncation and minima.**
  - printed == b4_lo and b4_hi == printed+1 genuinely certifies 1-ulp truncation.
  - hi_min ≤ comp_lo certifies the minima strictly.
- **Input parsing.** The regex, the 22-row check, and the q_max floor test (qm⁸ ≤ 10^{3(H−6)} < (qm+1)⁸) are correct.

Defects:

1. **"Exact least-c" is certified in one direction only.** The script tests 1 − mass_lo ≤ 1/(UB), which uses an upper tail. Proving c−1 fails needs a lower tail, i.e. 1 − mass_hi > 1/(UB). This does not affect soundness, since any r₀ works. It does falsify the docstring's claim of "exact" and Appendix item (i). Add the mass_hi check (about four lines) or weaken the wording.
2. **The hash pins a file nobody can fetch.** The script is "accompanying" and not at commit `7532a57`. Commit it, link it via `\pinnedsha` like `check_fors_bounds.py`, and recompute the SHA after the final docstring edit. I cannot verify `cf0fa1cb…` from here; run `shasum -a 256`.
3. **Naming.** The filename says "prop2" while the docstring says Proposition 4.1. Pick one.

---

## Summary

| PR | Verdict |
|---|---|
| #2 | Accept |
| #3 | Minor Fix |
| #4 | Accept, conditional on P6(b) existing |
| #6 | Minor Fix |
| #7 | Minor Fix |

None of these is a reject. Every remaining issue is a sentence or a few lines of code.
