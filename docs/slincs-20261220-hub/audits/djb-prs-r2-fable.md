# Round-2 verdicts (simulated DJB)

I read all five patches against `baseline.tex` and re-derived the arithmetic by hand. Nothing was executed: the script was not run and the SHA-256 was not checked.

## PR #2 — Minor Fix

One new claim is wrong; the rest checks.

- **Lazy-space bound fails for `B_2`.** The new sentence gives `O(U·C_top + C_sign + Q_s + L_M + 1)` space "for lazy `B_1`, `B_2` when visited lower subtrees are recomputed rather than cached".
  - For `B_1` this holds: the generator oracle is random-access, so re-reading is free.
  - `B_2` simulates `G_1`, where the lower-tree secrets are uniform strings that `B_2` samples itself. Recomputing a revisited subtree consistently means remembering those strings.
  - Its space is therefore `O(U·C_top + min(Q_s·C_sign, U·q_sk) + …)` blocks. Derandomizing with a PRF would add an assumption the theorem doesn't have.
  - Fix: restrict the claim to `B_1`, or state the `B_2` term.
- **Definition 1 addendum is correct.** The 4 search + 5 distinguishing split sums to nine, and seven games are capped (TCR, 3×UD, PRE, oPRE, ITSR). The `1/(1−ε_seed)` expected draws are right; say that `O(U)` assumes hashing or radix sort on 256-bit words.
- **Lemma 1(2) is consistent.** `h_addr = h'+1 ∈ [1,h]` matches Table 2's `1 ≤ h ≤ h_ℓ`.
- **M13 → M12 is the right direction.** I cannot confirm from here that `hybridTree_hop1_real` says what the sentence claims.
- **Merge conflict.** The Remark 3 hunk is context for PR #3's hunk, so the two will not apply independently.

## PR #3 — Minor Fix

The misattributions are gone and the numbers check: `2^{-143.45}` gives `2^{71.7}`, `2^{-70.25}` gives `2^{35.1}`, and the `MAXDEPTH` values are right. What remains is imprecision.

- **`O(p^{-1/2})` is an upper-bound symbol on an attack cost.** Write "about `p^{-1/2}` iterations".
- **Single-target bound, multi-target games.** Item 1 quotes a single-target bound, while the theorem's games carry `2^{86}`–`2^{96}` targets. One clause should say the single-target figure is not a bound for those games; the existing HRS16 citation is the hook.
- **`2^{72}` exceeds `MAXDEPTH = 2^{64}`.** Under the depth bound you just stated, the in-budget attack costs about `2^{144}/2^{64} = 2^{80}`, not `2^{72}`. Either say so or drop the parenthetical that covers only the overuse case.
- **`U = 10^{15}` uses the wrong figure.** The relevant coverage there is `p_NA = 2^{-133.2}`, giving about `2^{67}`, not `p_FORS`.
- **Unpriced oracle.** Each Grover iteration must test coverage against about `1.6×10^{10}` opened leaves (`10^9` signatures × 16), which is a quantum-accessible table. "Heuristic" should name that omission.
- **The `D_max = 2^{64}` note is honest and correct.** It concedes that the depth limit is non-binding at `N = 128`.

## PR #4 — Minor Fix

The arithmetic is right; one citation and one wording need attention.

- **SLH-DSA `−1` is correct.** I recomputed all three:

  | Set | Total | Rounds to |
  |---|---|---|
  | 128s | 2 + 172,019 + 6×287,743 + 292.9 = 1,898,771.9 | 1,898,772 |
  | 128f | 2 + 6,304 + 21×4,495 + 292.9 = 100,993.9 | 100,994 |
  | 192s | 2 + 835,568 + 6×418,815 + 425.5 = 3,348,885.5 | 3,348,886 |

  The 192s case sits on a rounding boundary; give the unrounded mean.
- **Cache tiers are correct.** `+309 = 32+256+21`. `+9,720 = 32·309 + 31 − 199`. Heights 5–14 hold 1,023 nodes, which is 16 KiB.
- **`P6(b)` citation is unverifiable.** `blincs_spec` is pinned at `1490aa1` (rev 2026-12-10-r2), and the paper insists BLINCS is unchanged. Either P6(b) exists at that commit, or the pin and revision string must move in this PR. The Keccak example is fine: 1,024 ≤ 1,088 and capacity 512 ≥ 2N.
- **`tree_0` sentence is true but misleading.** The 22-bit tree field is exactly saturated for every `23 ≤ H ≤ 35`, since `h_0 = H − 22` by rule. It is also 22 bits in `0x8`, `0xA` and `0xB`, not only `WOTS_CH`. Say "the 22-bit tree field is why `h_0 = H−22`", not "at `H = 35`".
- **`PK.root` contrast is correct.**

## PR #6 — Minor Fix

The mathematics is right.

- **Proof checks.** The three relations give `Pr[val] = (A_corr − A_base) + 2A_many + A_other`. `A_many ≤ A_other` holds by fiber-uniformity given `Z`.
- **New example checks.** For `f(1)=0`, `A(y)=y`: `W_1 = 1`, `W_2 = 1/4`, `Δ = +1/4`. Equality holds, and any factor `c` needs `c ≥ 3`.
- **Vacuity note is correct and important.** The `1 − 1/e` figure is right.
- **Measurability sentence is circular as written.** State it properly: `B`'s run up to its first `open(j_0)` is a function of `Z`, so the event "never opens `j_0`, outputs valid `(j_0, x')`" is `Z`-measurable. `SP` is too, since the fiber size is fixed by `(P, y)`.
- **Check "BH19 §5".** My recollection is that DSPR+SPR⇒PRE is §4 and §5 is the QROM hardness section; verify.
- **"New variant" needs positioning.** BH19 already defines multi-target T-DSPR and an opening-style game. State the differences (abstention, val-weighted baseline) relative to those, not relative to single-target DSPR.
- **Chaining into the theorem.** The corollary bounds fixed-list oPRE, while Theorem 1's term is the adaptive Definition 1(6) advantage. Add one line that `B_6` is a fixed-list adversary.
- **Merge conflict.** It collides with PR #7 on the "proved on paper" sentence and on the insertion point after Remark 5.

## PR #7 — Accept

The script's logic is sound by reading; none of the items below blocks.

- **Enclosures are correctly directed.**
  - The `ln(1+1/R)` lower bound is the four-term alternating truncation.
  - `ln M` is enclosed by `x − x²/2 (+ x³/3)`, with monotonicity holding.
  - The remainder mass is charged at maximum weight to both `M_hi` and the tail.
  - The Binomial ratio `(q−r)/((r+1)(B−1))` is right.
  - The 256-bit powering comparisons are strict in the correct direction.
  - The `ln 10^{15}` enclosure is valid.
- **Table is consistent.** The `q_max` column, the three bold minima and the Proposition's `69.6481` vs. `69.6487` all agree.
- **Wording is appropriately modest.** "Witness bound" and "not an intrinsic security distinction" are the right framing.
- **Least-`c` check is one-sided.** It certifies sufficiency on the script's own lower enclosure, not minimality over the reals. This is harmless for soundness, since any `r_0` is valid; say "least `c` under the `2^{-640}` lower enclosure".
- **Script has no location.** The hash pins the bytes, but "accompanying" is not a location. Put the script in the repository and cite a commit, as you do for `check_fors_bounds.py`.
- **Filename.** `certify_prop2` certifies Proposition 4.1; rename it.
- **Rebase** over PR #6.
