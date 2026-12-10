# Referee Report: "Breaking Down BLINCS-128 Forgery Resistance to Exact Single-Call Weaknesses of the BLAKE3 Compression Function"

**Submission:** `SINGLE_CALL_FB3_BREAKTHROUGH.md` (Theorems A, B1/B2, C1/C2, D1, D2, D3, D4, E1, E2)
**Ground truth used:** `BLINCS_SECURITY_REDUCTION.tex` (§§1–3, App. A, App. E), `BLINCS_SPEC.tex` (§§1–3, plus §4.2 key derivation and §7.3 fault hardening where a theorem depends on them), BLAKE3 spec (flags, IV, derive_key mode).
**Executable checks:** `referee_scripts/` (all output reproduced in Appendix R).

---

## 0. Verdict at a glance

| Item | Verdict | One-line summary |
|---|---|---|
| **A** (tree-PRF for `PRF_salt`) | **PASS** + minor SUBTLETY + SHARPENING | The hybrid chain is sound: flags, boundaries, key collisions, adaptivity, and the tree-collision term all check out. One time term is mis-stated, and the query counts and collision term can be tightened. |
| **B1** (deterministic tree extraction) | **PASS** + SUBTLETY (claim not substantiated) | Correct and essentially standard Merkle-tree collision extraction. The claim "Mechanized in Lean 4" is **not backed by anything in the repo** (there is no `evalTree` or B3Keyed tree in `lean/`). |
| **B2** (m-etcr(H_MSG) → single call) | **PASS** + SUBTLETY (precision) | The case split is right for EUF and SUF. The notion "honest-tree-targeted single-call m-etcr" is never defined. Its target sampler goes through `0x2` on public `R_i`, and the number of targets is the total honest compression count, not `q_s`. |
| **C1** (uniform tail of `ρ_emp`) | **PASS** | I recomputed it independently and got 2^-134.73 / 2^-116.40 / 2^-63.76 (the submission's bounds are valid upper bounds). The `p(r)` ceiling is essentially tight: the exact occupancy law gains only ≈0.6 bit. |
| **C2** (dichotomy) | **SUBTLETY / OVERCLAIM** | C2 is a tautological split, and both W5a and W5b **depend on H_MSG and 0x2** through the μ_i sampler. That dependence is **essential**: a decoupled chosen-μ variant falls to a generic attack costing about 2^53. W5a is not a black-box PRF or indistinguishability game. Thresholding costs ≈24 bits against the averaged bound. |
| **D1** (S-TCR(+C) → sm-ctcr-16, width split) | **PASS** + SUBTLETY | Weird `J_targ` choices are harmless. The ideal bound (q+1)/2^128 holds, and freshness holds for both EUF and SUF. The worst case is p_ctcr ≈ 2^52.03, so the stated time bound must use that worst case. The width split costs up to a factor 3 in the ideal-model sum. |
| **D2** (eliminating sm-ud) | **PASS** | I could not break it. Conditional independence, the GAME.4b simulation, and the D_hon = ⊥ convention all check out for EUF and SUF. |
| **D3.1** (sm-ow^(r) ≤ (r−1)·ud + ow) | **PASS** | Standard hybrid. |
| **D3.2** (ideal bound 2(q+1)/2^128) | **PASS (bound) / BUG (proof sketch)** | The bound is correct and tight (no "3(q+1)" correction is needed), but the conditioning argument given is wrong. I supply a rigorous proof and a per-link sharpening (q + q_last + 2)/N, checked by Monte Carlo. |
| **D3.3** (8-bit zeroing separation) | **PASS in the ideal model only** | sm-ow^(r)(f′) ≤ 2(q+1)/2^120 holds for r = 1, 2, 3; image contraction costs only a constant factor. This does **not** follow for a merely "Theorem-E1-secure" f. |
| **D4** (visited-only, no SignKey or Open) | **PASS (logic) / BUG (parametrization) / SUBTLETY (tightness)** | K_1, K_2, K_3 and the coupling are correct. However, InSec^{a-sm-wots-ow}(F; ξ, q_key) carries no signed-key budget. The losses e(K_r+1) ≈ 2^37.5–2^38.9 and e(16q_s+1) ≈ 2^35.3 must be stated up front. There is a 0x5 vs 0x9 domain mismatch. |
| **E1** (unified theorem) | **SUBTLETY / OVERCLAIM + missing term** | It omits the **normative master-seed `B3DeriveKey` hop** and leaves `sc-etcr` and W5a undefined as InSec quantities. "Single-call-only" is false for W5a and W5b. |
| **E2** items 1, 2, 4, 5, 6 | **PASS** (with a general lemma that subsumes them) | Correct because each modification is an *efficiently simulable constant on unused inputs*. That proviso has to be stated. |
| **E2 item 3** (h = IV_B3 collapse) | **BUG (real and catastrophic)** | Under the normative KeyGen (`B3DeriveKey`), setting f(IV_B3, ·) := 0 makes the two context keys equal. Then **pk_seed = S[0:24)**, which leaks 192 of the 256 secret bits and allows key recovery in about 2^64. Verified against `b3sum` (Appendix R.1). |
| **E2 item 7** (top 8 bits of 0x9 zeroed) | **SUBTLETY** | True for an ideal f. Unproven for an f that is only "Theorem-E1-secure", because partial (120-bit) preimage resistance is not implied. |
| **E2 item 8** (planted 0^b ↔ 1^b collision) | **SUBTLETY (proof missing; E1 cannot certify it)** | The scheme is plausibly fine, but **every sm-tcr-b and sm-ctcr term of E1 becomes 1** for f̃. The argument must be a separate direct one with extra terms. This yields a valuable *separation* and a sharper "honest-target" notion. |

**Bottom line.** The one real, exploitable bug is **E2 item 3**. Fix it before anything goes to Zooko. Beyond that, the mathematical core (A, B1, D1, D2, D3.1) is sound, but several statements overclaim:
- "single-call-only" for E1;
- "publicly verifiable distinguisher" for W5a;
- "mechanized in Lean 4" for B1;
- "upgrade" for D4 (it costs about 2^39 in tightness);
- "provably intact for E1-secure f" for E2 items 7 and 8.

I propose six airtight sharpenings (§10).

---

## 1. Global and meta issues

1. **Unsubstantiated mechanization claim (B1).** `grep -rn "evalTree\|splitChunks\|B3Keyed" lean/` finds nothing in the 54-theorem suite. `Extensions.lean` only states an abstract "H_MSG collision (μ1 = μ2)" event. Either add the Lean development or delete "Mechanized in Lean 4". At CRYPTO/EUROCRYPT an unbacked mechanization claim is a desk-reject-level integrity problem.
2. **Novelty calibration.** Theorem B1 is the classical Merkle-tree collision-extraction argument (Damgård–Merkle, BDPV14, and the soundness analysis in the BLAKE3 paper itself) instantiated for BLAKE3's flags. It is correct and useful, but not a "breakthrough". Likewise, the "r-step chain one-wayness" game of D2 is the game the reduction naturally needs. Its value is the *separation* D3.3, not the definition. Do a literature check on hash-chain one-wayness notions in post-HK22 WOTS+ analyses before claiming "strictly stronger than SPHINCS+ Theorem 17 / HK22". Also cite the exact SPHINCS+ / HK22 theorem whose sm-ud term is vacated, with its coefficient.
3. **Event probabilities vs. InSec quantities.** E1 contains `Pr[ρ_emp(S_opened) > τ]`, which is adversary-dependent, inside an inequality between InSec quantities. Every term must be a maximum over adversaries of a named game (§5.4).
4. **Notation.** `c_max` in Theorem A is undefined (presumably C_max, but the correct quantity is Σ_i c(|M_i|)). `R_1` in E2 item 3 is undefined. `InSec^{sc-etcr}` in E1 is undefined.

---

## 2. Theorem A (constant-depth tree-PRF for `PRF_salt`)

### 2.1 Checks performed (all pass)

- **Flag table.** The 8 flags {16,17,18,19,20,26,27,28} = KEYED ∪ {START, END, PARENT, ROOT} combinations are exactly those used by keyed BLAKE3. Parent calls use the key as CV with t = 0, b = 64. Continuation calls use t = j (chunk counter). Under the "multi-chunk" rule, chunks with r_j = 1 can only be the final chunk.
- **Boundaries.**
  - |M| = 0: (K, 0^512, 0, 0, 27).
  - |M| = 64: b = 64, d = 27.
  - |M| = 65: (17, b = 64), then (26, b = 1); K_max = 1.
  - |M| = 1024: 16 blocks, final d = 26; K_max = 15.
  - |M| = 1025: chunk 0 ends with (18, b = 64); chunk 1 is (19, t = 1, b = 1); root is d = 28. Q_0 = 3 per query and the collision term uses 2C−2 = 2.

  Empty vs one-byte-zero messages are separated by b.
- **Hop H_{−1} → H_0.** The reduction never needs K_salt. Continuation calls are evaluated locally on CVs it holds. If a CV accidentally equals some K_salt(L′), the continuation flags {16,18,26} keep those inputs off the oracle's slice, and in the real mu-PRF world the local evaluation f(cv,·) is exactly H_{−1}. Key collisions are inherited with their true i.i.d. law.
- **Hop H_{k−1} → H_k.** cv_p is produced at the unique point (pad(B_{k−1}), j, 64, d_prev ∈ {16,17}) of a random function indexed by the (k−1)-prefix. Distinct prefixes p give distinct (index, input) pairs, so the cv_p are i.i.d. and used nowhere else. The final-block versions of the same bytes use d ∈ {18,26} or {19,27}, hence different points. Prefix-indexed tables (not CV-value-indexed) make CV collisions irrelevant from H_1 on. That is the key design choice, and it is correct.
- **H_{K_max} → H_ideal.**
  - Single-chunk outputs (d ∈ {26,27}) are fresh points injective in M.
  - Multi-chunk roots (d = 28) are fresh off E_coll.
  - Leaves do not depend on whether a chunk is final (same flags 18/19 either way), so Leaf(j, C_j) is well defined.
  - Different-length multi-chunk messages are handled: any cross-shape root coincidence requires V(leaf) = V(non-root node), which lies in E_coll.
  - The adversary's view in H_ideal^tree is independent of all non-root V values (roots are fresh uniform), so the collision bound holds against adaptive queries.
- **Numerics.** 10^9 · 2046 ≈ 2^40.90 gives 2^-175.2; 10^9 · 32766 gives 2^-167.2. Both confirmed.

### 2.2 Subtleties

- **(A-S1) Time.** ξ_{A,k} = ξ + O(Σ_i c(|M_i|) + lazy-table operations), not O(q_s c_max).
- **(A-S2) Query counts.** Q_k ≤ Σ_i #{chunks of M_i with ≥ k+1 blocks} ≤ Σ_i ⌈|M_i|/1024⌉. Moreover Σ_{k≥1} Q_k is at most the total number of continuation blocks. With mixed message lengths, q_s·C_max over-counts badly.
- **(A-S3) Collision term.** The proof actually gives Σ_L C(n_L, 2)/2^256. With fresh `opt_rand` per query (the recommended deployment, Spec §7.1), this is ≤ q_s·C(2C_max−2, 2)/2^256 ≈ 2^-205 at 1 MiB, not 2^-175. Keep the worst case, but state both.
- **(A-S4) The mu-PRF game is over-broad.** Layer 0 only ever queries flags {17,19,20,27,28}, and layers k ≥ 1 only {16,18,26}. Stating two *restricted-domain* notions (`mu-prf_root` and `mu-prf_cont`) gives a strictly weaker, more specific necessary weakness; see §10.1.

---

## 3. Theorem B (tree collision extraction)

### 3.1 B1: PASS

I re-derived all three cases.
- **Chunk lemma.** Equal final-block inputs force equal (h, block, j, b, d). START set means single-block chunks with h = K. Otherwise walk backwards; the {16,17} flags force simultaneous arrival at block 0, or an immediate d-mismatch at the shorter chain's block 0.
- **Leaf vs. parent.** The PARENT bit differs.
- **Parent vs. parent.** Equal inputs give equal (K, cv_L, cv_R, d). Root-ness r is always equal on both sides, being "true" at top and "false" in every recursive call. Recurse left first. If the left subtrees match, the right subtrees share a starting chunk index.
- **Final step.** Equal chunk lists give equal messages.

The boundary cases (|M| ∈ {0, 64, 65, 1024, 1025}, K_1 ≠ K_2 with M_1 = M_2, K_1 = K_2 with M_1 ≠ M_2, and prefix/extension pairs such as a 64-byte vs. 128-byte message whose roots are d = 27 vs. d = 26) are all handled, each producing an explicit x_1 ≠ x_2.

The extracted pair is a genuine collision on the **256-bit truncated output** f_B3 = s[0..7] ⊕ s[8..15]. This is exactly what BLAKE3 uses for CVs and for the 32-byte root digest.

### 3.2 B2: PASS, with precision issues

The case split is correct.
- If (K_1*, M*) ≠ (K_{1,i}, M_i), apply B1.
- Otherwise M* = M_i and R* ≠ R_i, which gives a fixed-key `0x2` collision. This case is impossible in EUF-CMA and appears only in SUF-CMA (s-msgTarget).

The following must be stated with 100% precision:

- **(B-S1) The target sampler is not "uniform h".** For layer-0 points, the honest chaining value is h = K_{1,i} = f_B3(K_v, pad(R_i), t_K1, 32, 27). Here R_i is uniform but **public**, and K_v = v comes from an honest seed with an **adversary-chosen root** (Def. 6). In the standard model K_{1,i} is *not* a uniform key. The game must therefore be defined with this exact sampler. As a result, "honest-tree-targeted m-etcr of f_B3" is really a property of the pair (`0x2`, f_B3 on the raw slice).
- **(B-S2) Target count.** The number of targets is the total number of honest compressions, Σ_i c(|M_i|), not q_s. For q_s = 10^9 messages of 16 MiB that is about 2^48 targets, so the generic cost is 2^256 / 2^48 = 2^208, not 2^256 / q_s.
- **(B-S3) Not literally eTCR.** For parent points the "message" cv_L‖cv_R is a function of the randomized key, so the eTCR analogy (commit m, then a random key is drawn) fails there. Define the game directly as: "x_hon is any compression input of the honest trace of B3Keyed(K_{1,i}, M_i)."
- **(B-S4) "Single-call free-start CR" is unkeyed.** For a fixed f it is non-falsifiable as a game. Phrase it in Rogaway's human-ignorance framework: the explicit O(|M*| + |M_i|) extractor is the reduction.
- **(B-S5) Formal definition to add** (proposal):

  > **Game `ht-metcr`(f).** The challenger samples PK.seed. The adversary picks root, fixing K_v. Then, adaptively for i ≤ q_s, the adversary submits M_i; the challenger samples R_i ← {0,1}^256 and returns R_i. The adversary outputs (i, π, x*). It wins iff π indexes a compression input x_hon of B3Keyed(f(K_v, pad(R_i), t_K1, 32, 27), M_i), x* ≠ x_hon, x* is a legal raw-slice input (t < 2^54, d in the 8 flags), and f(x*) = f(x_hon). The SUF variant additionally allows the `0x2` targets.

  The flag-class alignment of §10.2 makes this game strictly more specific still.

---
## 4. Theorem C1 (uniform tail of ρ_emp): PASS

### 4.1 Checks

- **Formula for ρ_emp.** |W| = Σ_J Π_r |C_r(J)| with g_f fixed to 0 (1 of 2^8 values) over a space of 2^{31+8+160} = 2^199, which gives the displayed formula. ✔
- **Monotonicity.** ρ_emp is nondecreasing in the multiset of draws. Coupling the first q_s of N′ ≥ q_s Poisson draws is valid. Chernoff gives Pr[N′ < q_s] ≤ e^{−Δ²/(2n′)} = 2^-3165.9 < 2^-3160. ✔
- **Conditioning on g_f = 0.** In the ideal model, g_f is byte X[4], disjoint from the bytes carrying (J, x), so the first counter with g_f = 0 yields uniform (J, x), independently across distinct μ. ✔
- **Ceiling p(r) vs. |C_r(J)|/1024.** Π_r |C_r(J)|/1024 ≤ (min(L_J, 1024)/1024)^16. The union term covers L_J ≥ r_0 (including L_J ≥ 1024). The MGF step uses independence of Poissonized loads and 1 + x ≤ e^x. ✔
- **Numerics** (high-precision Decimal; Appendix R.2):

  | τ | union term | MGF term | total (mine) | claimed |
  |---|---|---|---|---|
  | 2^-118 (r_0 = 34, θ = 3·2^84) | 2^-134.84 | 2^-138.50 | **2^-134.73** | 2^-134.68 ✔ |
  | 2^-120 (r_0 = 31, θ = 3·2^86) | 2^-116.40 | 2^-138.50 | **2^-116.40** | 2^-116.40 ✔ |
  | 2^-128 (r_0 = 22, θ = 2^95) | 2^-63.76 | 2^-92.03 | **2^-63.76** | 2^-63.76 ✔ |

  The claimed values are valid (slightly looser) upper bounds.

### 4.2 Is the p(r) ceiling lossy?

No, essentially not. I replaced p(r) by the **exact within-bin occupancy law** of Π_m D_m/1024, where D_m is the number of distinct leaves among r uniform draws in tree m: an exact Stirling-number law, 16 independent trees, conservatively bucketed (Appendix R.3).

The dominant event is a single bin with load ≥ 34. At load 34 the exact coverage requirement holds with probability 2^-0.59. At load ≥ 35 it holds with probability ≈ 1, since 35 balls in 1024 bins average 34.4 distinct values. The single-bin term therefore moves only from 2^-134.84 to 2^-135.42. **Do not bother sharpening C1 this way.** The loss is elsewhere (§5.3).

---

## 5. Theorem C2 (dichotomy for ITSR-fresh-μ): SUBTLETY / OVERCLAIM

### 5.1 What C2 actually is

Pr[win] ≤ Pr[ρ_emp > τ] + Pr[win ∧ ρ_emp ≤ τ] is a tautology. The content lies entirely in how `sparse-hit_τ` and the W5a term are *defined*, and in what is claimed about them. Both claims overreach.

### 5.2 Hidden, and *essential*, dependence on H_MSG and 0x2

The target set W(S_opened) is built from 0x3 outputs on μ_i = H_msg(v, R_i, M_i). Here R_i is uniform but revealed, M_i is adversarial, and K_v comes from a chosen root. So W5b is a "single call" **only on the forgery side**. Its target distribution is generated by the full composite 0x2 → H_MSG (multi-block) → 0x3, and the adversary knows every preimage chain.

One might hope to decouple it by letting the W5b adversary choose the distinct μ_i itself (K_v is public anyway). **That variant is generically broken in about 2^53 work:**

1. Pick μ* and grind its counter (2^8 evaluations), giving (J*, x*).
2. For each r = 0..15, search for a μ whose *honest* selector has J = J* and x_r = x*_r. The match probability per μ is 2^{-31-10}, so this costs about 2^41 μ's × 2^8 grinding = 2^49 each, 2^53 in total.
3. These 16 openings give ρ_emp ≤ 2^{-39} · (16/1024)^16 = 2^-135 ≤ τ, while covering μ*.

So the honest randomization R_i → 0x2 → H_MSG is **load-bearing**. The paper must state explicitly that `sparse-hit_τ` is defined over Definition 6's oracle (challenger draws R_i and returns (R_i, ctr_{f,i}, J_i, X_i)), with the forgery side relaxed to "output any fresh μ*". For |M_i| ≤ 64 B this is a property of an explicit **3-call composition**: f(K_v, R) → f(K_1, M) → f(K_v, μ, ctr). For longer messages it involves the whole tree. The necessity-matrix row W5a/b ("Fixed K_v, m[0..7] = μ*") must be amended accordingly.

### 5.3 W5a is not a black-box game, and thresholding is lossy

- **(C-S1) Not formalizable as indistinguishability.** Real vs. "ideal i.i.d. uniform transcript" is trivially distinguishable: the adversary holds (R_i, M_i) and K_v and simply recomputes (J_i, X_i). So W5a is a **statistic-specific anomaly assumption**: InSec^{clust}_τ := max_A Pr[ρ_emp(S_opened) > τ] in Definition 6's game. It is not a PRF game. The wording "explicit, publicly verifiable O(q_s)-time statistical distinguisher proving massive clustering" should be replaced with: "an O(q_s)-time computable statistic whose real-game exceedance probability we assume is ≤ its uniform-model value 2^-134.68 + ε". Exceedances at the 2^-128 scale are never empirically observable, so "publicly verifiable" is only meaningful against a catastrophic break.
- **(C-S2) The ideal bound for W5b is asserted, not proved.** The correct bound is Pr[win ∧ ρ ≤ τ] ≤ (q+1)τ. *Proof sketch:* in the ideal model the transcript is independent of the adversary's fresh 0x3 outputs (R_i re-randomizes and M_i cannot steer). So for each fresh query X′, Pr[X′ ∈ W_final ∧ ρ ≤ τ] = E[ρ·1{ρ ≤ τ}] ≤ τ, by symmetry over the uniform X′. Sum over at most q+1 fresh points. Include this.
- **(C-S3) About 24 bits lost against the averaged bound.** In the ideal model, C2 gives 2^-134.68 + (q+1)·2^-118, whereas the paper's own averaged ITSR analysis gives (q+1)·2^-141.77. At τ = 2^-128, the q-independent floor 2^-63.76 caps certified security at 63.76 bits regardless of q. "Sharpest possible standard-model decomposition" is therefore false. See §10.3 for a decomposition that recovers 141.77.

### 5.4 Required restatement (proposal)

> **InSec^{itsr-fresh-μ} ≤ InSec^{clust}_τ(H_sel; ξ, q_s) + InSec^{sparse-hit}_τ(H_sel; ξ, q_s)**, where both games run Definition 6's oracle verbatim (H_MSG and 0x2 included). The sparse-hit adversary wins by outputting a fresh μ* (or a fresh (μ*, ctr*) in SUF) with Parse(0x3(K_v; μ*, ctr*)) ∈ W and ρ_emp ≤ τ. In the ideal model: InSec^{clust}_τ ≤ 2^-134.68 at τ = 2^-118, and InSec^{sparse-hit}_τ ≤ (q+1)τ.

---

## 6. Theorem D1 (eliminating S-TCR(+C); width split): PASS + SUBTLETY

### 6.1 CRITICAL CHECK: weird J_targ

The Stage-1 adversary may choose J_targ adaptively from observed outputs, query many counters (with arbitrary payloads) under the same prefix, and so on. None of this helps.
- Freshness (t*, I*) ∉ Q excludes reusing any queried point. In particular, a within-prefix output collision y_a = y_j between stage-1 queries is useless, because (t_a, I_a) ∈ Q.
- Pairwise-distinct upper prefixes t_j[63:21] mean each fresh stage-2 point is eligible for **exactly one** target y_j.
- In the ideal model the fresh point's 128-bit truncation is uniform and independent of y_j.

Hence Succ ≤ (q+1)/2^128 with no multi-target or grinding penalty. Unlike preimage games there is no hidden-preimage term, since the first preimage is known. ✔

### 6.2 CRITICAL CHECK: freshness (EUF and SUF)

- **x_S ≠ x_can.** At prefix (0xC, ℓ*, i*), M_4d queried only payload x_can, so (t*, x_S) ∉ Q. ✔
- **x_S = x_can (SUF only).** ctr* < ctr_hon would require f(x_can at ctr*) = D_hon ∈ S_{64,4,72}, but M_4d observed that output and found it outside S, a contradiction. Hence ctr* > ctr_hon, which was never queried. ✔
- **D_hon = ⊥.** The key gets no target and wotsHashColl is vacuous. M_4d spent all 2^21 queries on that key. ✔

### 6.3 CRITICAL CHECK: p_ctcr and runtime when f never hits S_{64,4,72}

If f is broken so that no counter ever lands in S, M_4d spends 2^21 queries per key. Then p_ctcr = q_2 + 2^21 · N_wots ≈ 7.07·10^13 + 4.54·10^15 ≈ **2^52.03**, and ξ_4d = ξ + O(2^52). The bound stays valid, because InSec is monotone in (ξ, p) and the worst case is a deterministic cap. However, **the "expected ≈ 1.025 q_2" figure must not be used inside InSec(ξ, ·)**, which is a worst-case-time quantity, unless you add an explicit truncation/Markov step (which costs a factor). State ξ_4d with the worst-case cap.

The same worst-case grinding cost silently appears in **ξ_{5,r}** (D2): M_{5,r} must compute every canonical cut, which requires ctr_hon for all N_wots keys. Note also the contrast with the original Claim 4b: there, the grinding happened inside the S-TCR(+C) oracle and was free for the reduction.

### 6.4 CRITICAL CHECK: do the width-split games share O_P cleanly?

Yes, but each sm-tcr-b game is a *separate experiment* whose Stage 1 queries **all q_2 tweaks of all widths**. M_4 must build the whole tree, and only the win predicate is width-restricted. Two consequences:
1. The p parameter of each game is q_2, not the number of width-b tweaks.
2. Σ_b InSec_b can be up to 3× the unsplit sm-tcr(Th) in the ideal model (3(q+1)/2^128 vs. (q+1)/2^128, a 1.58-bit loss).

**Fix:** keep a single typed game for the bound, with a disjunctive win predicate, and use the width split only in the necessity matrix. Also require O_P to enforce |I| = α(T) for each domain, rather than any |I| ∈ {16, 32, 64}.

### 6.5 Note on adversarial stage-1 payloads

Because Stage 1 lets the adversary choose payloads, every sm-tcr-b and sm-ctcr term equals **1** for the planted-collision function of E2 item 8 (§9, item 8). The scheme needs much less than this; see §10.4.

---
## 7. Theorems D2 and D3 (eliminating sm-ud)

I tried hard to break D2 and could not. Details follow.

### 7.1 D2: PASS

- **Conditional independence of p_cut(ℓ,i,c) from the layer-ℓ challenge block.**
  - Layer-0 cuts depend on (P, local FORS coins) only.
  - Layer-ℓ cuts depend on x_can(ℓ,i), i.e. on layer-(ℓ−1) roots and endpoints. Those depend on y_{<ℓ} (for chains with p_cut = r) and on local coins, never on y_ℓ.
  - The challenger samples z_{ℓ,i,c,0} independently, so the decision "use y for chains with p_cut = r" is independent of the y_ℓ values. ✔
- **M_{5,r} vs. GAME.4b.** These are *identically distributed* (not "bit-for-bit"; the coins differ). For p_cut = r, z_r = F^{(r)}(fresh z_0) has exactly GAME.4b's law, and the full suffix z_r..z_3 is available. For p_cut ≠ r, chains are honest. Nothing evaluates a strict-prefix state:
  - signing releases z_{p_cut};
  - GAME.4 tests suffix positions p ≥ p_cut only;
  - GAME.4b tests (x_can, ctr_hon, D_hon);
  - GAME.3 touches FORS only.

  For SUF, forsLeafMerge uses locally sampled FORS secrets, and Lemma A.1's "all checkpoints equal, σ* ≠ σ_i" branch lands in GAME.4 exclusions, which are evaluable. ✔
- **D_hon = ⊥ ⇒ p_cut = 3 on every chain.** Any verified D* has digit sum 72 > 0, so some chain has v_c(D*) ≥ 1 > 0. This is an E_wots^{(3)} event, and M_{5,3} plants z_3 := y. With D_hon = ⊥, x_S = x_can is impossible (it would exhibit a valid counter), and signing on that key aborts identically in both games. ✔
- **Partition.** A forgery may trigger E_wots at chains of several depths. Partition by the *first* triggering chain in a canonical order. The extractor scans a superset, so Σ_r is valid. ✔
- **Minor issues.**
  - "q_{3,step} … 3× fewer targets per game" is cosmetic: the three games together have the same total.
  - "Zero opening oracle" applies to WOTS only. The FORS term is still sm-ow-open.
  - sm-ow^{(r)} is defined over 0x9 only, but the text then reduces sm-ow-open (0x5) to "sm-ow^{(1)}". Define sm-ow^{(1)} over T_F = 0x5 ⊔ 0x9 (see also D4.2).

### 7.2 D3.1 (implication): PASS

Hybrid i replaces z_i = F(T_{i−1}, z_{i−1}), where z_{i−1} is uniform, with a uniform z_i, using one sm-ud instance (b = 0 / b = 1). After r−1 hops the problem is plain sm-ow, and the win predicate F(T_{r−1}, x′) = y is efficiently checkable. ✔

Caveat on wording: "D2 is strictly stronger" means the *assumption* is strictly weaker (implication plus separation). Numerically, D3.1 turns D2's bound into 3·ud + 3·ow(q_{3,step}), which is not ≤ Theorem 1's 2·ud + ow(3·q_{3,step}) term-by-term. Say "D2 rests on strictly weaker assumptions", not "D2's bound is smaller".

### 7.3 D3.2 (ideal hardness): the bound is CORRECT and TIGHT; the given proof is WRONG; sharpening below

The sketch, "conditional on F_0..F_{r−2} and z_0, the final link input z_{r−1} is fixed independently of F_{r−1}", conditions on exactly what the adversary does *not* know. It does not bound anything. Here is a rigorous proof that also answers the "3(q+1)?" question. Use N = 2^128 for the output space; the same argument works per tweak, and distinct tweaks are independent, so multi-target adds nothing.

**Claim.** Let q_m be the number of queries to link m (m = 0..r−1). Then
  Succ^{sm-ow^{(r)}} ≤ (q_0 + … + q_{r−2} + 2·q_{r−1} + 2)/N ≤ 2(q+1)/N.

**Proof.**
1. **Lazy y.** Until link r−1 is queried at z_{r−1}, y = F_{r−1}(z_{r−1}) is uniform and independent of the whole view. So sample y uniformly up front, and treat z_0 as uniform and independent of the view.
2. **Hits on z_{r−1}.** For each queried x at link r−1, Pr[x = z_{r−1}] = mass(x)/N, where mass(x) = |(F_{r−2} ∘ … ∘ F_0)^{-1}(x)|.
3. **Mass accounting.** Unrevealed function values are uniform. Each known edge u → x at link m contributes its own known preimage count plus at most 1 in expectation for unknown preimages, and unknown in-edges into x contribute at most 1 in expectation (because Σ_u |F^{-1}(u)| = N). By induction over links, Σ_{x queried at link r−1} E[mass(x)] ≤ q_0 + … + q_{r−1}.
4. **Random hits.** A queried x ≠ z_{r−1} satisfies F_{r−1}(x) = y with probability exactly 1/N, contributing ≤ q_{r−1}/N.
5. **Final output.** The final output x′ counts as one extra link-(r−1) query, contributing ≤ 2/N.

Summing gives the claim. ∎

**Answers to the specific worries.**
- Colliding preimages or birthday chains cannot inflate the bound. Finding an F_0-collision costs F_0 queries, and each query adds at most one unit of mass.
- No "3(q+1)" is needed.
- The bound is **tight up to the additive constant**. Spending all queries on the last link already achieves ≈ 2q/N (one 1/N for hitting z_{r−1}, one 1/N for a random hit). Forward chains do *worse*, ≈ (r+1)/r · q/N. Monte Carlo (Appendix R.4; N = 2^12, r = 3, q = 64; bound 3.17%) gives:
  - last-link-only: 3.09% ± 0.08%;
  - full chains: 2.08% (sharpened bound 2.13%);
  - half chains: 2.30% (sharpened bound 2.39%).

### 7.4 D3.3 (8-bit zeroing separation): PASS in the ideal model

- sm-ud(f′; O(1), 1) = 1 − 2^-8 = 0.99609375. Theorem 1's 2·sm-ud term becomes 1.992 > 1. ✔
- **Image contraction across 3 steps of a 120-bit function.** Step 0 maps {0,1}^128 into a 2^120-subspace with Poisson(256) fibres, so z_1 is near-uniform on the subspace. Each subsequent link is a random 2^120 → 2^120 map, giving image fractions ≈ 0.632 and then ≈ 0.468. Contraction shifts mass by **constant factors only**. Rerunning §7.3 with output space 2^120 and Pr[z_1 = u] ≈ 2^8/2^128 = 2^-120 gives sm-ow^{(r)}(f′) ≤ 2(q+1)/2^120 for r = 1, 2, 3, and sm-tcr-16(f′) ≤ (q+1)/2^120 on the 0x9 slice. So "≈ 120-bit" is correct (≈ 119 bits for the one-wayness terms). ✔
- **But this holds only for an ideal f.** For a merely "Theorem-E1-secure" f, zeroing the top 8 bits turns full-output preimage resistance into **partial (120-of-128-bit) preimage resistance**, which is not implied. The separation is an oracle separation, and E2 item 7's "starting from any … Theorem-E1-secure f" must be dropped (see §9).

---

## 8. Proposition D4 (visited-only; eliminating SignKey and Open)

### 8.1 Checks: PASS

- **Cut caps.** For v ∈ S_{64,4,72}:
  - #{v_c = 3} ≤ ⌊72/3⌋ = 24;
  - #{v_c ≥ 2} ≤ ⌊72/2⌋ = 36;
  - #{v_c ≥ 1} ≤ 64.

  With ≤ 3q_s distinct signed keys (upper-layer keys are reused but sign one fixed target), K_1 = 72q_s, K_2 = 108q_s, K_3 = 192q_s. ✔
- **Bad chains and winning chains.** At depth r the bad chains are exactly those whose released state z_{p_cut} has p_cut < r. A winning chain has p_cut = p*+1 = r if signed, or p* = 2 if unsigned, so it is never bad. ✔
- **Adaptive SignKey on a marked chain with p_cut ≥ r.** The simulator advances z_r → z_{p_cut} forward, with exactly the real law. Nothing is learned about the marks, because the coupled real run is independent of them. ✔
- **Two different targets y on one key.** Definition E.1 forbids this (at most one distinct y per key, idempotent on repeats). If it were allowed, WOTS+C would be broken outright. ✔
- **NewKey idempotency.** Marks must be drawn **once, at first registration**, and stored. State this explicitly.
- **Coupling.** Pr[winning chain marked ∧ all ≤ K_r bad chains unmarked | transcript] = θ(1−θ)^{#bad} ≥ θ(1−θ)^{K_r} > 1/(e(K_r+1)). ✔ Same argument as Prop. 1(2).

### 8.2 BUG: parametrization

InSec^{a-sm-wots-ow}(F; ξ, q_key) does not bound the number of SignKey calls. A generic adversary may sign all q_key = 65,536 + 384q_s keys. The proved bound then has K_r = (24, 36, 64)·q_key, **not** (72, 108, 192)·q_s. Statement 1 mixes a scheme-level budget into a game-level InSec.

**Fix:** use InSec^{a-sm-wots-ow}(F; ξ, q_key, q_sign) with K_r = (24, 36, 64)·q_sign, and instantiate q_sign = 3q_s in E.1.

Also specify SignKey's behavior when no valid ctr_w < 2^21 exists (return ⊥, matching D_hon = ⊥).

### 8.3 SUBTLETY: this is a 2^39 tightness loss, not an "upgrade"

The losses are:
- e(K_1+1) ≈ 2^37.51;
- e(K_2+1) ≈ 2^38.10;
- e(K_3+1) ≈ 2^38.93, so the sum ≈ 2^39.9;
- the Open term: e(16q_s+1) ≈ 2^35.34.

With the ideal 2(q+1)/2^128 bound, the visited-only WOTS term at q = 2^64 becomes ≈ 2^39.9 · 2^65/2^128 ≈ 2^-23. **This must be in the statement and the executive summary.** The scheme-shaped but *tight* E.1 games and the single-function but *loose* D4 games are incomparable trade-offs. I checked the obvious alternative, key-then-chain two-level marking: it gives ≈ e²·25·3q_s ≈ 2^39, no better. Per-chain marking is the right choice.

### 8.4 Domain mismatch

D4.2 reduces FORS (0x5) leaves to a-sm-ow^{(1)}, but a-sm-ow^{(r)} is phrased for WOTS chains (0x9). Define a-sm-ow^{(1)} over T_F = 0x5 ⊔ 0x9.

---
## 9. Theorems E1 and E2

### 9.1 E1 (unified theorem): SUBTLETY / OVERCLAIM, plus a missing term

1. **Missing hop: normative master-seed derivation.** Spec §4.2 says the *sole* canonical secret key is a 32-byte seed, and implementations **MUST** derive S = B3DeriveKey(ID‖" secret seed", seed) and pk_seed = trunc_24(B3DeriveKey(ID‖" public seed", seed)). The security paper itself charges "one standard PRF distinguishing hop" for this. E1 claims to cover the normative scheme and to map every term to f_B3 registers, yet omits it. The exact single-call row (W0) to add is:
   - (i) the **fixed, non-cryptographic inequality** c_S ≠ c_P, where c_X = f_B3(IV_B3, pad(ctx_X), 0, 57, 43). Both contexts are 57-byte single blocks with flags START|END|ROOT|DERIVE_KEY_CONTEXT = 43. This can be checked once, offline.
   - (ii) a **message-keyed 2-output PRG**: seed ↦ (f_B3(c_S, pad(seed), 0, 32, 75), f_B3(c_P, pad(seed), 0, 32, 75)[0:24)) is pseudorandom, where 75 = START|END|ROOT|DERIVE_KEY_MATERIAL.

   Note that the secret sits in **m[0..7]**, not in the key register h. This is a *different* slice from every other row of the matrix. E2 item 3 breaks exactly (i).
2. **"Single-call-only" is false for W5a and W5b** (§5.2). Their sampler includes 0x2 and multi-block H_MSG.
3. **Undefined quantities.** `InSec^{sc-etcr}` must be defined (§3.2, B-S5). `Pr[ρ_emp > τ]` must be InSec^{clust}_τ (§5.4).
4. **Time budgets.** ξ_{4d} and ξ_{5,r} must carry the worst-case grinding cap of about 2^52 (§6.3).
5. **Necessity-matrix nits.**
   - W1a is really two channels on the same key S: a **counter-only** keystream PRF (0x4/0x8: m = 0, b = 0, 512-bit output, varying v[12..13]), and a **message-only** PRF (0xD: t fixed, 64-byte m, 256-bit output).
   - W3a–W3c should say "honest-target" (§10.4).
   - W5a/b must list the 0x2 + H_MSG sampler.
   - W0 is missing.

### 9.2 E2: item by item

The general principle, which the paper should state once as a lemma, is the following.

> **Simulable-modification lemma.** Let Σ be the union of all input slices evaluated by KeyGen/Sign/Verify, including B3DeriveKey. Suppose f̃ = f on Σ, and f̃ restricted to the complement of Σ is computable in time τ′ given oracle access to f. Then the EUF/SUF-CMA experiments with f and f̃ are identical, and every E1 term satisfies InSec(f̃; ξ) ≤ InSec(f; ξ + q·τ′).

The proviso about τ′ is **necessary** in the standard model. If f̃ embedded an inverter for f|_Σ off Σ, every adversary could call it. "Δ = 0 on outputs" alone does not imply "security intact".

1. **d < 16 collapse: PASS.** All keyed-hash calls carry flag bit 4. B3DeriveKey uses d = 43 (context) and d = 75 (material); those flags are ≥ 16, so the collapse leaves them untouched. The parenthetical "every core call has bit 4 of d set" is false for those calls, but harmless. One minor point: the *informative* glitch-hardening of Spec §7.3 compares unkeyed "32-byte BLAKE3 digests" of the two passes, and these become constant 0. Fault detection then degrades to pre-release self-verification. That affects fault hardening, not EUF-CMA. Mention it.
2. **Counter-space collapse: PASS.** Raw calls have t < 2^54, structured calls have d = 27 with dom ∈ 1..D, and derive_key uses t = 0. The fraction t ≥ 2^58 is 1 − 2^-6 = 98.44%. ✔ (§10.5 sharpens this to all but about 2^-21 of the *entire* input space.)
3. **h = IV_B3 collapse: BUG (catastrophic).** The check "P ≠ IV_B3" is correct: IV bytes 24..31 are `abd9831f19cde05b`, P's are `424c494e43530063`. But B3DeriveKey's **context step is keyed by IV_B3**. With f̃(IV_B3, ·) := 0, both context keys become 0^256. Then
   S = f(0^256, seed, 0, 32, 75)[0:32) and pk_seed = f(0^256, seed, 0, 32, 75)[0:24),
   hence **pk_seed = S[0:24)**. Every signature therefore publishes 192 of S's 256 bits. Brute-forcing the remaining 64 bits against any revealed FORS secret, via 0x4 FORS_PRF(S; …), recovers S in about 2^64 compressions and enables universal forgery. This is reproduced with a pure-Python BLAKE3 validated against `b3sum --derive-key` (Appendix R.1).

   **Fix:** restrict item 3 to d with DERIVE_KEY_CONTEXT clear, or state it only for KeyGen_internal(S, pk_seed) with independent seeds. More precisely, the *necessary* weakness is just W0(i): any f̃ with c_S = c_P is fatal.

   Other IV-keyed calls are negligible. K_v = IV needs a 256-bit preimage under the P-keyed 0x1. K_1* = IV needs a 0x2 preimage. A CV equal to IV needs a raw-slice preimage. Also replace "O(R_1/2^256)" with an explicit count.
4. **f^hi collapse outside 0x4/0x8: PASS.** Every other consumer, including derive_key and tree CVs, reads only the first 32 bytes. ✔
5. **Bytes 16..31 on 0x5–0x7, 0x9–0xC: PASS.** ✔
6. **57 unused bits of 0x3: PASS.** Bit 31 plus bytes 5..11 (56 bits) gives 57. ✔
7. **Top 8 bits of 0x9: PASS for ideal f only** (§7.4). Drop "or Theorem-E1-secure".
8. **Planted 0^b ↔ 1^b: SUBTLETY.** The proof is missing, and E1 cannot provide it:
   - (a) **E1 is vacuous for f̃.** In sm-tcr-16, the Stage-1 adversary queries O_P(t, 1^16), then outputs (j, t, 0^16), which is fresh with equal output. That wins with probability 1. The same holds for sm-tcr-32/64 and sm-ctcr-16, and for Theorem 1's sm-tcr. So "provably intact" needs a separate direct argument.
   - (b) **A correct direct argument** (ideal f) needs three ingredients:
     - honest payloads hit {0^b, 1^b} with probability ≤ 2^-127 per 16-byte node, and ≤ 2^-255 or 2^-511 for 32/64-byte nodes, so about q_2·2^-127 ≈ 2^-81 overall;
     - adversary-*supplied* 16-byte fields (σ_c, s′, single siblings) equal to 0^16 can be remapped to 1^16, giving an equivalent forgery under f;
     - a *computed* 0^b payload (a child, checkpoint, or endpoint equal to 0^16) requires a **fixed-target zero-preimage** F_T(x) = 0^16, which costs ≈ q/2^128 in the ideal model.

     Hence Succ_{f̃} ≤ Succ_f + 2^-81 + O(q/2^128). ✔ for ideal f.
   - (c) For a merely E1-secure f, (b) additionally needs **near-uniformity of honest intermediate payloads** (z_1, z_2, node outputs) and **zero-preimage resistance**. Neither is an E1 term. Restrict the claim to ideal f, or add both assumptions.

   The real value of item 8 is a **separation**. The scheme survives a function for which every adversarial-payload second-preimage game is broken, so W3a–W3d overstate what is necessary (§10.4).

---
## 10. Concrete, airtight sharpenings (making the necessary weaknesses more specific)

### 10.1 Theorem A: restricted-flag mu-PRF

Replace the single InSec^{mu-prf}(f_B3) with two strictly weaker notions:
- **mu-prf_root**: keys K_u i.i.d., queries restricted to d ∈ {17, 19, 20, 27, 28}. Parents have (t, b) = (0, 64); chunk calls have t < 2^54.
- **mu-prf_cont**: keys i.i.d., queries restricted to d ∈ {16, 18, 26}, t < 2^54.

The hybrid proof uses each layer only on these slices. That is exactly what was shown in §2.1, so no new argument is needed. Together with A-S2 and A-S3, the bound becomes:

  mu-prf_root(U ≤ q_s, Q_0) + Σ_k mu-prf_cont(U_k, Q_k) + Σ_L C(n_L, 2)/2^256,

with U_k, Q_k ≤ Σ_i #{chunks of M_i with ≥ k+1 blocks}.

### 10.2 Theorem B: flag-class-aligned extraction (strictly more specific than "any colliding pair")

Inspecting the B1 induction shows that the pair (x*, x_hon) is always found at **aligned tree positions**: positions whose upstream calls coincide. Root-ness is equal on both sides in every recursive call. Hence the extracted pair always lies in one of three classes:

| Class | d*, d_hon | Extra equalities forced |
|---|---|---|
| (i) roots | both in {26, 27, 28} | none |
| (ii) subtree outputs | both in {18, 19, 20} | if both are chunk calls (d ∈ {18, 19}): t* = t_hon (the starting chunk index is equal by left-first recursion) |
| (iii) intra-chunk chaining | both in {16, 17} | t* = t_hon (same chunk), b* = b_hon = 64 |

**Consequence.** No E1 term ever requires resistance to cross-class collisions, for example a root output (d = 27) colliding with an internal CV (d = 16), or two intra-chunk chaining calls at different chunk counters. The game `ht-metcr` (§3.2) can be restricted to these classes. That is a strictly weaker assumption, and the proof is unchanged.

### 10.3 Theorem C: recover 141.77 bits with a density-proportional assumption

Replace the threshold dichotomy with one assumption:

> **dp-hit(H_sel).** For every adversary in Definition 6's game (fresh μ*, or fresh (μ*, ctr*) for SUF):
> Pr[win] ≤ (q+1)·E[ρ_emp(S_opened)] + ε_dp,
> and the real-game clustering expectation satisfies E[ρ_emp] ≤ E_unif[ρ_emp] + ε_clust.

The ideal model gives ε_dp = 0 (proof as in C-S2, without the indicator) and E_unif[ρ_emp] ≤ 2^-141.77 (the paper's own §4.1 bound; my Poissonized cross-check gives 2^-141.69). So:

  InSec^{itsr-fresh-μ} ≤ (q+1)(2^-141.77 + ε_clust) + ε_dp.

This removes the q-independent floor (2^-63.76 at τ = 2^-128) and the ≈24-bit loss at τ = 2^-118. If a threshold is wanted for falsifiability, use **layered thresholds** τ_k = 2^{-118-k}. Under the conditional form Pr[win | transcript] ≤ (q+1)·ρ_emp, the layered sum telescopes to the same expectation bound.

### 10.4 D1 / E1 W3: honest-target second-preimage games (certifies E2 item 8 inside E1)

The scheme never needs second-preimage resistance on adversarially chosen targets. Define the following game.

> **h-sm-tcr.** The challenger samples P and uniform FORS secrets and WOTS starts, builds the full honest virtual structure, including the 0xC grinding with smallest counters, and hands *everything* to the adversary (P, all secrets, all payloads and outputs). The adversary wins with a fresh-payload second preimage at any honest node, or a fresh (x, ctr) hitting some D_hon within its 2^21-block.

M_4 and M_4d already sample all targets honestly, so Claims 4/4b go through verbatim, and h-sm-tcr ≤ sm-tcr (strictly weaker).

For the planted-collision function f̃ of E2 item 8: h-sm-tcr(f̃) ≤ h-sm-tcr(f) + Pr[some honest payload ∈ {0^b, 1^b}] ≤ h-sm-tcr(f) + q_2·2^-127 in the ideal model, whereas sm-tcr(f̃) = 1. This yields an **airtight separation**: adversarial-target sm-tcr is *not necessary* for BLINCS-128.

### 10.5 E2: exact used slice Σ and a one-line immunity theorem subsuming items 1, 2, 4, 5, 6

Enumerate Σ explicitly:
- the raw slice {t < 2^54, d ∈ {16..20, 26..28}, b ∈ [0, 64], m zero beyond b, any h};
- per-domain structured slices {h ∈ key class, m zero beyond |I|, b = |I|, t ∈ dom layout, d = 27};
- the derive_key slices {h = IV_B3, the two 57-byte contexts, d = 43} and {h ∈ {c_S, c_P}, b = 32, d = 75}.

Counting: |Σ| / |all inputs| ≈ 2^{(54−64)} · (8/256) · (1/65) ≈ **2^-21.0**. The raw slice dominates; all other slices are negligible because h is pinned to a key class.

By the simulable-modification lemma (§9.2), **any** f̃ that agrees with f on Σ and is simulable off Σ leaves EUF/SUF-CMA *and every E1 term* unchanged. That is a single theorem covering ≥ 1 − 2^-21 of f's input space, stronger than items 1, 2, 4, 5, 6 combined. It also cleanly explains why item 3 fails: it touches Σ, namely the derive_key context slice.

### 10.6 D2/D3: per-link bound; cross-domain and "inside R^7" facts (all provable)

- **Per-link ideal bound.** (q_0 + … + q_{r−2} + 2q_{r−1} + 2)/N, tight per strategy (§7.3). Only queries to the last link cost 2/N.
- **Cross-domain structure.**
  - Every collision or preimage term in E1 is *intra-tweak-block*: singleton tweaks for 0x5–0x7 and 0xA–0xB, the 4-aligned triple {t, t+1, t+2} for 0x9 (differing only in v[12] bits 1..0), and the 2^21-aligned block for 0xC (differing only in v[12] bits 20..0).
  - Only W0, W5, and the B2 sampler compose calls across dom nibbles.
  - In the ideal model, merging tweaks into equivalence classes of size ≤ k inflates every multi-target term by a factor of **at most k**. Merging all tweaks inflates it by p (≈ 2^46), so tweak independence *is* a necessary multi-target property, and it is quantified exactly.
- **Inside R^7, for the 16-byte domains (0x5, 0x9, 0xC).** m[4..15] = 0, so in round 1 the column G-functions on columns 2 and 3 take zero message words. Their outputs are **x-independent constants determined by (P, t)**. Every round injects exactly 4 nonzero message words, at positions given by the BLAKE3 message permutation σ^k. Hence each F_T is exactly a fixed function of x through 6.5 rounds plus the two x-dependent round-1 column G's, with the remaining state precomputable per tweak.

  These are exact structural identities, not security claims, but they belong in the necessity matrix as the precise cryptanalytic target. An analogous statement holds for 0x4/0x8: m = 0, so R^7 is a single fixed message-free permutation of the state. That is the ChaCha14-analogy row, and it is now exact.

---

## 11. Required changes (prioritized)

1. **E2 item 3:** fix the bug (§9.2.3). Restrict it to d with DERIVE_KEY_CONTEXT clear, or to KeyGen_internal. Add row W0 (c_S ≠ c_P, plus the message-keyed 2-output PRG) to E1 and to the matrix.
2. **Lean claim for B1:** remove it, or add the development.
3. **C2:** restate with explicit H_MSG/0x2 dependence. Define InSec^{clust}_τ and prove (q+1)τ for W5b. Drop "sharpest possible" and "publicly verifiable distinguisher". Consider §10.3.
4. **D4:** add q_sign to the game parameters. Put the 2^37.5–2^39.9 and 2^35.3 losses in the statement and the executive summary. Fix the 0x5 vs 0x9 domain mismatch.
5. **E1:** define `sc-etcr` (§3.2) and the clustering term. Use worst-case time caps (≈ 2^52 grinding) for ξ_{4d} and ξ_{5,r}. Remove "single-call-only" for W5.
6. **D3.2:** replace the proof sketch with §7.3's proof, and optionally the per-link sharpening.
7. **E2 items 7 and 8:** restrict to ideal f. For item 8, give the direct argument of §9.2.8(b) and present it as the separation of §10.4.
8. **E2 general:** state the simulable-modification lemma, with its τ′ proviso, and use §10.5.
9. **Minor:** the time term of Theorem A; the per-label collision term; the width-split factor 3 (§6.4); O_P enforcing |I| = α(T); "identically distributed" rather than "bit-for-bit"; cite the exact SPHINCS+ / HK22 theorem whose sm-ud term is vacated.

---

## Appendix R: reproducible checks (`/Users/jasonhadler/tmp/breakthrough-fB3/referee_scripts/`)

**R.1 `e2_item3_derive_key.py`** (pure-Python BLAKE3, validated against `b3sum --derive-key`):
```
context lengths: 57 57 (single 64-byte block each; flags = 43 for context step)
unpatched S matches b3sum: True
unpatched pk_seed == S[0:24]? False
PATCHED f(IV,.)=0:  pk_seed == S[0:24]? True
  S       = e563b26506725f04ec9e2215f8350221f526f9e6e5ab711e4980961d66624a15
  pk_seed = e563b26506725f04ec9e2215f8350221f526f9e6e5ab711e
IV bytes 24..32: abd9831f19cde05b  vs P[24..32) = 424c494e43530063
```

**R.2 `c1_check.py`** (Decimal, 80 digits):
```
tau=2^-118: union=2^-134.84 mgf=2^-138.50 total(excl. Pois<q_s)=2^-134.73
tau=2^-120: union=2^-116.40 mgf=2^-138.50 total(excl. Pois<q_s)=2^-116.40
tau=2^-128: union=2^-63.76 mgf=2^-92.03 total(excl. Pois<q_s)=2^-63.76
Pr[N'<q_s] <= 2^-3165.9
E_unif[rho_emp] (p(r) ceiling, Poissonized) ~ 2^-141.69
```

**R.3 `c1_sharpen.py`** (`uv run --with numpy`; exact Stirling occupancy law, conservative 1/256-bit bucketing). For τ = 2^-118, Pr[Π_J > 2^39·τ | load r] is:
- 0 for r ≤ 33;
- 2^-0.59 for r = 34;
- ≈ 1 for r ≥ 35.

The single-bin term moves from 2^-134.84 to 2^-135.42, so C1's ceiling is essentially tight.

**R.4 `smow_r_mc.py`** (N = 2^12, r = 3, q = 64, 2·10^5 trials; bound 2(q+1)/N = 3.17%):
```
last-only   : 3.0895% +- 0.0774%
full-chains : 2.0835% +- 0.0639%
half-chains : 2.3020% +- 0.0671%
```
