# Referee Report: SLINCS (`SLINCS_NEW_numbered.tex`)

**Summary.** I re-derived the game chain G₀→G₁→G₂(=G₂.₀)→G₂.₁→G₂.₂→G₂.₃(=G₃) and the nine reductions 𝓑₁, 𝓑₂, 𝓑₃, 𝓑₄,₁..₃, 𝓑₅, 𝓑₆, 𝓑₇. I checked the target counts, ε_seed, and the arithmetic in Tables 1, 5–8, 11–12. I also checked Appendix A and the NA/ITSR coupling in §4.

I found **no mathematical error in the probability chain of Theorem 1** for a fixed profile. Two design choices make the core argument sound:

- Charging BadCol in G₂, where the tree is cut-independent and 𝓑₃ can register everything blind.
- Keeping the BadCol test inside each SM-UD distinguisher.

The problems are in four places:

- the scheme definition (profile binding),
- the headline quantitative and tightness claims,
- the β>1 generator definitions,
- the framing of assumptions relative to prior work.

**Scope note.** The paper has no G₀..G₉ or 𝓑₁..𝓑₉. The hybrids are G₀..G₃ with sub-hybrids G₂.ₜ, and the nine reductions are listed above. The SLINCS-s result is Corollary 2 (`cor:short`, l.653). Corollary 1 is `cor:concrete`.

---

## CRITICAL / BLOCKING

### C1. Profiles are not bound to keys, so a profile change silently reuses WOTS-MT keys (l.143, l.296–306, Table 4)

The verifying key is `P‖root` (l.270). No `0x4`/`0x8`/`0xB` address field encodes H, d, or the layer split.

**For every d=3 profile (23 ≤ H ≤ 35), the top tree is identical.**
- It uses addresses (ℓ=2, tree=0, leaf), and its secrets come from `0x8` with (ℓ, tree, leaf, pair).
- Each layer-1 subtree root (1, l) is built over layer-1 WOTS public keys. Those public keys are message-independent.
- Hence the same seeds give **the same VK for H ∈ [23,35]**, and likewise for H ∈ [15,22].

**Lower layers do depend on H.** Compare [8,8,14] at H=30 with [9,8,14] at H=31:
- Layer-0 key (0,t,l) signs the FORS root of slot t·2⁸+l at H=30, but slot t·2⁹+l at H=31.
- Layer-1 key (1,t₁,l₁) signs the root of layer-0 subtree (0, t₁2⁸+l₁). That subtree has height 8 at H=30 and height 9 at H=31.

**Consequence.** An operator who "raises the design budget" (the paper presents q̂ as a deployment knob, l.92–94, l.307) while keeping the same keys—natural, because the VK does not change—signs **two different messages with every lower-layer one-time key**. Two WOTS-MT signatures reveal componentwise-minimum cut-points. That is the classic route to forgery, well outside Theorem 1.

The text actively invites this: "signature length … identifies the tree height" (l.143) suggests length-based dispatch. A multi-profile verifier also breaks the "one honest input per tweak" premise of BadCol and Lemma 1, because the same tweak carries different honest inputs under different profiles.

**Fix.** Bind (H, layer split, β) into every `sk_seed`-derived and structured tweak, or into the VK. Mandate single-profile verification, and delete or qualify l.143.

### C2. The multi-user headline is, quantitatively, U × single-user (l.68, l.92, l.125, l.354; Cor. 1(2); Rem. 9)

- l.125 contrasts Theorem 1 with "multiplying a single-key bound by U". Yet 𝓑₃, 𝓑₄,ₜ and 𝓑₅–𝓑₇ need full-tree setup U·C_all ≈ 2^96.16 (Rem. `online`, l.644). Two-phase SM-TCR forces this: every target must be registered before P is revealed.
- Under the paper's own slope hypothesis (Cor. 1), the bound at N=128, U=10¹⁵ is ≈ 2^-28.3. This equals U·2^-79.09, the U=1 figure, exactly: 49.83 bits = log₂U.
- The "adversary-dominated regime" (Cor. 1(1)) needs simulation overhead ≤ t_𝒜, i.e. **t_𝒜 ≳ 2^96**. So for every adversary of practical interest there is **no tightness gain over a hybrid over users**.
- "31.8 bits below 2¹²⁸" (l.354, Fig. 4a) is presented as a margin. It is in fact the dominant term of the advertised bound.

This is a claim error, not a proof error, but it affects the abstract, the intro and the conclusion. The cost model compounds it: unit-cost RAM with roughly 2^100 bytes of memory (l.642).

**Fix (either):**
- (a) State the U=10¹⁵ guarantee plainly (≈2⁻²⁸ under linear slopes) and remove the tightness rhetoric; or
- (b) Obtain genuine tightness. Options: game-specific accounting that does not charge Phase-1 honest registration (in the random-function model those queries confer no advantage); direct random-function bounds in 𝒜's queries only; or a visited-only argument for unvisited subtrees (e.g., route unvisited-J* forgeries through PRE/UD rather than TCR).

---

## MAJOR

### M1. β>1 is not formally defined; "preserves Theorem 1" holds only by redefinition (l.148, l.154, l.392–396, l.549)

- Π_PRF's codomain is {0,1}²⁵⁶ (l.148), yet β>1 requires β·256-bit outputs per call. That is a type mismatch.
- **Gen_P** in Def. 1(2a) is written as (Π_PRF(K,ε,τ))_{τ∈𝒯} with logical τ. For β>1, the logical block p is block r of the wide call at group tweak g=⌊p/β⌋. Gen_P as written does not describe this.
- The parenthetical "any standard multi-user PRF on Π_PRF … immediately implies PRG_S" (l.549) is **false for β>1** as stated: logical blocks within a group come from one call. It needs a PRF with β·256-bit output on group tweaks plus the 0xC point.
- The bound is unchanged only because PRG_S is silently re-instantiated with a different function.
- The rule "L_out ≤ W−128" (l.154) is a design heuristic with no role in the reduction; it should not sit next to a theorem-level claim.

**Fix.** Define Π_PRF^{(β)} and PRG_S^{(β)} explicitly, prove the implication from a wide-output multi-user PRF, and keep the capacity heuristic separate.

### M2. The games are stronger than the reductions need, and the paper calls this a feature (l.132, l.400–402)

- l.132 calls post-disclosure adaptive address choice in SM-oPRE "more permissive". For the adversary, that means a **stronger assumption**.
- The paper itself says 𝓑₆ needs only the fixed FORS leaf list.
- 𝓑₄,ₜ requests the full grid, one reply per chain regardless of cut (l.574). So SM-UD could be non-adaptive with a fixed address list.
- SM-PRE is the only game whose addresses genuinely depend on cuts (𝓑₇).

**Fix.** Weaken SM-UD and SM-oPRE to fixed/pre-committed address lists.

**Payoff.** With BDHMS24's pre-committed interface, their Thm. 2 gives OpenPRE ≤ DSPR + 3·TCR. SLINCS's FORS assumption would then be *provably no stronger than prior work's*. That is the paper's best argument, and it is currently unavailable because its own game is more permissive.

**Evaluation of SM-oPRE.**
- It implies SM-PRE on 0x5.
- It is interactive and "one-more"-flavoured.
- Under the BDHMS interface it is implied by DSPR+TCR. As defined here it is formally **incomparable**.
- Its only hardness evidence is Remark `opre`'s classical random-function bound. That bound looks correct: per-cell isolation via tweaks; the 2/D duplicate charge at shared seeds is properly pre-applied before adaptive opening.

**Recommended wording.** "a weaker-or-incomparable, newer, interactive but falsifiable assumption", not "avoids SM-DSPR's gap".

### M3. ITSR silently carries a TCR-type requirement on Π_msg (l.68, l.89, l.495, l.660)

"Neither SM-DSPR nor collision resistance on Π_msg appears" is literally true. However, an ITSR adversary that outputs R* = R_i with M* ≠ M_i and Π_msg(K_msg,i, M*) = Π_msg(K_msg,i, M_i) wins outright, because every leaf is opened.

So ITSR implies **eTCR of Π_msg** (randomized hashing: first message committed, key derived from fresh R and revealed afterward). Separately:
- ITSR is the one term with **no standard-model evidence**. §4 covers only the idealized composite.
- In SLINCS-s, ITSRˢ likewise imposes an eTCR-like requirement on Π_THF at tweak 0, outside every structured-domain game.

**Fix.** State both explicitly. Cor. 2's "None requires an assumption on Π_msg" should note that the requirement migrates to Π_THF at tweak 0.

### M4. Appendix A is mis-scoped (Prop. A.1, l.1023–1044; M19–M20)

- **Wrong label.** The proposition is the single-function, non-interactive BH19 bridge, PRE ≤ 3·SPR + gap. It is not "SM-DSPR" (multi-key) and not BDHMS24's OpenPRE→DSPR+3TCR reduction (multi-target, with openings). The title and the M19 label overstate it.
- **Algebra checks out.** Pr[D_A=SP] + Pr[W₂⁼] = Pr[SP] + Pr[W₃], because ¬SP ∧ f(x*)=f(x) ⇔ x*=x ∧ ¬SP. Then Pr[W₁] = Pr[W₂] + 2Pr[W₂⁼] + gap. The fiber argument holds per coin, so randomized A follows.
- **Counterexample values correct.** 2/4, 1/4, 3/4, gap −1/4.
- **"Sharp" is narrower than presented.** It holds only for the *signed gap of the canonical distinguisher*. Under BH19's definition (positive part, sup over D), this example has Adv^DSPR = 0 because SP≡1, and **factor 2 suffices**. Rem. 14 admits this; l.1023's "sharp" headline should not appear without that qualifier.
- **The one combinatorial step is unmechanized.** |W₂⁼| ≤ |W₂| enters M19 as a hypothesis.
- **Narrative fairness (l.130, l.1023).** Prior proofs use DSPR only to *justify* OpenPRE. SLINCS's contribution is stopping one step earlier. That is a legitimate assumption choice, not avoidance of a flaw.

### M5. Proposition 4.1's proof is a script (l.776–786)

The 22-height claim rests on outward-rounded enclosures from `check_fors_bounds.py`, which is neither mechanized nor tabulated. The H≠30 witness recipe (r₀ = c, R = ⌈c¹⁶/32⌉) is given, but no per-H values are.

My spot estimate at H=14 (λ≈0.061, c=10) gives a tail term ≈ 2^-140, so I see no flaw. Still, a theorem-level claim needs printed (H, r₀, R, both terms of eq. `mu_na`) for each of the 66 (H, m) cells.

The remaining checks pass:
- **Monotonicity.** The prefix coupling with both functions nondecreasing is correct.
- **Interpolation.** q_max hits (14,10³), (22,10⁶), (30,10⁹) exactly, is monotone, and the integer test q̂⁸ ≤ 10^{3(H−6)} is equivalent. Loads check: 0.931 → 0.238.

### M6. Mechanization claims exceed what is checked (l.70, l.135, l.877–894)

- The byte theorem covers H=30 and β=1 only.
- The *packed* specialization uses **one** tag-separated function for both short roles (l.892). The abstract's role separation is checked only in the abstract capped theorem.
- Lean (interaction trees, |M| < 2⁶⁴) and HOL (state machines over a finite message list) cover different adversary classes.
- Neither kernel checks reduction efficiency or straight-line structure, nor the ITSR coupling (eq. `itsr`).

l.135, "all the way to the nine-reduction MU-EUF-CMA probability bound", should say "probability inequality, relative to specified wrappers".

### M7. The efficiency comparison is not budget-matched (Table 1, Table 12, Fig. 4b, l.961)

The 1,200 B saving breaks down as 528 B (paths) + 848 B (WOTS) − 176 B (FORS + salt). The first two items come mostly from layer count, which is a **budget** effect (2³⁰ vs 2⁶⁴), not from w=5 or folding.

The natural baseline is SPHINCS⁺/SLH-DSA reparameterized for ≈2³⁰ signatures, as in the literature on reduced-signature-count SPHINCS⁺ parameter sets. Without that baseline, "3.79×" and "15.3% smaller" do not isolate the architecture's contribution. The FORS-NA row also compares across budgets.

### M8. The SLINCS-s extension is informal (l.366–373, Cor. 2)

Π_PRF is extended to tweak 0 and to inputs of 33–64 B, contradicting l.148's interface. PRF_msgˢ is then a cascade inside Π_PRF on a domain no other game touches.

Inheritance from Theorem 1 is clean: Step 1 replaces the whole salt pipeline; the digest is used only via ITSRˢ and determinism. The extended interface still needs a formal definition.

---

## MINOR

1. **BadCol should be indexed per hybrid (BadCol_t).** The event in G₂.ₜ is relative to that hybrid's rebuilt tree. The inequality at l.582 compares BadCol₂ with BadCol₃.
2. **(S3) is stronger than needed.** The PRF_msg ideal world is a random function of (u, opt_rand, M), so the proof also covers deterministic or adversarial opt_rand. Note this.
3. **l.760: "δ < 2^-157.34".** Remark `opre` gives δ ≤ C(U,2)2⁻²⁵⁶/Pr[G], which is marginally *above* 2^-157.34. Also δ = 0 for the ω=1 profiles (128, 144), so "for all three reference profiles" is odd.
4. **Remark `suf` vs. design document.** It proves MU-SUF-CMA while the companion design document lists sEUF as Non-Goal 13. Reconcile the two.
5. **Notation overload.** d (layers, cut d_c, d_eq); R (salt, witness integer); B (slots, B_seed, reductions); S (sum, S_u, S_ch); K; m (multiplier, m(P), fiber size); T (time, total weight).
6. **U ≤ 10¹⁵ is not a theorem constraint.** It is used only numerically; say so.
7. **Def. 1(6) inherits Def. 1(5)'s "domain 0x9" restriction.** Restate the challenge set explicitly.
8. **l.981 HK22 claim** ("stated bound uses w·UD"): give an exact theorem and equation citation.
9. **Remark `quantum`.** Correct for classical interaction. Add that quantum offline access to the P-keyed public functions invalidates Cor. 1's linear slopes (Grover-type T²/2ᴺ).
10. **l.413 "one unopened target number"** reads awkwardly.
11. **Proposition counter is per-section** (4.1, A.1) while the others are global. Harmonize.
12. **Table 6 caption** is overloaded. Move the cache and C_all semantics to a note.

---

## Verified (no issues)

- **Seed terms.** ε_seed(10¹⁵, 1) = 2^-157.34 and ε_seed(10¹⁵, 2) = 2^-365.10, plus the 128-bit comparisons.
- **Seed-conditioning step** (l.556–561), including the abort-vs-conditional care.
- **Target counts.** C_pub, q_sk, C_all = 2^46.33, N_W, N_HT telescoping; p_tcr/p_fors/p_wots = 2^95.8 / 2^94.8 / 2^85.8.
- **Cost formulas.** Signature, verify, KeyGen and sign formulas, including the N = 144/160 rows (8,348 / 663 / 314,112; 10,172 / 711 / 449,831).
- **Encoder parameters.** Bucket sums and the S values.
- **Address packing.** Bit widths up to H+19 ≤ 54.
- **SLH-DSA figures.** Block counts (10/10/18) and the 1,200 B decomposition.
- **Case analysis.** Lemma 2 antichain/suffix dichotomy; the Case 1/2a/2b partition; 𝓑₇'s PRE distribution in G₃ (x_{c,d_c−1} uniform for every positive cut).
- **The UD resampling identity.**
- **Negative-association argument** for sums of independent NA vectors.
- **ITSR stopping-time coupling** and its m̄ and δ terms.

---

## Overall assessment: **MAJOR REVISION**

The proof chain is careful, and two ideas are good: ordering BadCol before UD, and blind bottom-up registration. However:

- the generalized scheme has a profile-binding hazard (C1);
- the headline multi-user claim is quantitatively hollow for realistic adversaries (C2);
- β>1 is under-defined (M1);
- the assumption framing tilts against prior work while the games are stronger than needed (M2–M4).

## Top 5 Highest-Leverage Fixes

1. **Bind the profile** (H, split, β) into key derivation, tweaks, or the VK. Forbid multi-profile verification; remove l.143's "identifies the tree height".
2. **Restate the U=10¹⁵ guarantee quantitatively** (≈2⁻²⁸ at N=128 under linear slopes) and drop "without multiplying by U". Alternatively, earn tightness via refined cost accounting or visited-only simulation for 𝓑₃–𝓑₇.
3. **Formalize Π_PRF^{(β)} / PRG_S^{(β)}**, prove the PRF implication for wide outputs, and formally define the SLINCS-s tweak-0 interface.
4. **Weaken SM-oPRE and SM-UD to fixed address lists**, so that BDHMS24 Thm. 2 implies the FORS assumption. Relabel and re-scope Appendix A as the single-function BH19 bridge, with "sharp" qualified.
5. **Make hidden assumption content and evidence explicit:**
   - ITSR ⇒ eTCR of Π_msg (and of Π_THF at tweak 0 in SLINCS-s);
   - publish the per-H enclosure table for Prop. 4.1;
   - scope the mechanization claims precisely;
   - add a budget-matched SPHINCS⁺ comparison.
