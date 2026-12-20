# Round 2 — Focused review

*Simulated DJB-style review, not Daniel J. Bernstein’s actual opinion. I inspected the supplied patches and Python source against the baseline. No execution environment was available, so script execution, SHA-256 verification, PDF compilation, and external-reference verification remain outstanding.*

| PR | Verdict | Principal remaining issue |
|---|---|---|
| #2 — Proof and scope | **Minor Fix** | Lazy simulation must preserve sampled secrets. |
| #3 — Quantum cost framing | **Minor Fix** | Oracle-query count and circuit depth are different quantities. |
| #4 — Parameters and specification | **Minor Fix** | Address constraint does not uniquely determine layer geometry. |
| #6 — Multi-user DSPR corollary | **Minor Fix** | Measurability statement is stronger than justified. |
| #7 — 66-case certifier | **Accept** | Subject to independent execution and digest verification. |

## PR #2 — Minor Fix

The rejection-sampling statement is correct. The four-search/five-distinguishing classification is correct. Seven reductions use capped seeds. The Merkle-height clarification is useful.

The remaining problem is **“recomputed rather than cached.”**

For \(\mathcal B_1\), the generator oracle supplies consistent random access. For \(\mathcal B_2\), the independently sampled ideal tree secrets must remain consistent across repeated visits. Discarding a subtree does not give permission to resample its secrets.

The claimed asymptotic space remains defensible for fixed profiles, but the implementation explanation needs to account for retained randomness or an explicitly specified random tape.

Also, M12 is a better citation than M13, but formalizing hybrid equivalence is not the same as proving full-tree setup necessary.

**Required:** Specify how repeated visits reproduce the same ideal secrets. Avoid implying a mechanized necessity result.

## PR #3 — Minor Fix

Considerably improved. Removing the questionable historical attributions and acknowledging physical costs on both sides were good decisions.

The remaining category error is comparing a number of oracle queries directly with NIST's circuit-depth limits.

A quantum oracle evaluation is not a depth-one circuit. Consequently, the phrase **“below every NIST MAXDEPTH value”** is not justified as a statement about circuit feasibility merely by comparing numerical query counts.

The parallel-search statement should also explicitly specify constant success probability and the distinction between query depth and elementary-gate depth.

**Required:** Delete the MAXDEPTH parenthetical attached to the FORS heuristic, or explicitly restrict the comparison to abstract oracle-query depth. Keep the classical-only qualification prominent.

## PR #4 — Minor Fix

The primitive-binding qualification is substantially cleaner than the previous generic hidden-state rule. The Keccak arithmetic is internally consistent. The \(PK.root\) contrast is useful.

The cache increments check out under the stated accounting:

- Internal: \(32+256+21=309\).
- Embedded: \(32(309)+31-199=9{,}720\).

The remaining specification error is:

> “forces \(h_0\ge13\) at \(H=35\), fixing \([13,8,14]\).”

No. The inequality forces a lower bound, not a unique geometry. The profile-selection rule, together with the fixed middle and top heights, selects that geometry.

**Required:** Replace “fixing” with “consistent with the prescribed profile,” or explicitly attribute the equality to the profile-selection rule.

The external P6(b) attribution and revised SLH-DSA counts should be checked against their primary sources before publication.

## PR #6 — Minor Fix

The optional-corollary framing is much better. The distinction between the main theorem's falsifiable assumptions and the optional, baseline-dependent comparison is now explicit. The positive-part example also correctly distinguishes the canonical converter from a general optimality claim.

One proof sentence still overclaims:

> “the indicator ... and the output \(x'\) are measurable functions of \(Z\) alone”

The unrestricted output need not be measurable with respect to \(Z\): on executions opening \(j_0\), it may depend on \(x_{j_0}\). The argument concerns only the selected valid-unopened event.

**Required:** State measurability for the event indicator and the output restricted to that event, using a fixed dummy value elsewhere. Define \(f_{j_0}\) locally rather than leaving it implicit.

Keep the explicit distinction from BH19's original game.

## PR #7 — Accept

This is the most persuasive revision.

The supplied certifier now contains substantive checks rather than merely displaying approximate numerical agreement:

- Both directions of the decimal enclosure are checked.
- Height uniqueness and budget formulas are checked.
- The least-cutoff calculation uses directed lower masses, matching the stated witness rule.
- Explicit `require()` checks survive `python -O`.
- Floating-point logarithms initialize searches rather than determine acceptance.
- The threshold and competing-minimum checks are explicit.

The distinction between witness-dependent minima and intrinsic security distinctions is especially welcome.

**Release gate:** Run the exact pinned script against the patched TeX, independently verify the full SHA-256 digest, and inspect the ten-column table for overflow. I have not performed those execution-dependent checks.

---

**Bottom line:** No outright rejection. Four small but substantive corrections remain. PR #7 is acceptable on source inspection. One integration issue: **PRs #6 and #7 both replace the same trust-boundary paragraph**; merge their additions deliberately rather than accepting either side wholesale.
