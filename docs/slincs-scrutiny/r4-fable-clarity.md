# Referee report: SLINCS (`SLINCS_NEW_numbered.tex`, lines 1–1072)

**Verdict in brief: Major Revision.** The technical core looks coherent and the numbers hold up. The framing does not: the headline claims outrun what the body supports, and the paper still reads as BLINCS plus several layers of generalisation.

I recomputed, and found consistent with the text:
- signature sizes, verify counts and signing counts for all seven rows of the profile table at both β;
- key-generation counts, `C_all`, the three target counts, and the address-field widths;
- the seed bounds, every exponent in the accounting corollary, and the online-cost figures;
- the N=128 slice capacities and the appendix counterexample.

I did not check the Lean/HOL sources, the cited line anchors, or the FORS decimals.

---

## CRITICAL / BLOCKING

**C1. The paper never states a bottom-line security level, and its own corollary undercuts the multi-user headline.**
- l.613 gives a setup floor of `2^-29.26` at U=10^15 and `2^-79.09` at U=1 for N=128. The gap is exactly log2(10^15) = 49.83 bits.
- So under the paper's own accounting, the bound cannot fall below U times the single-user floor unless `t_A ≥ U·C_all ≈ 2^96`. That contradicts l.125 in substance: "without multiplying a single-key bound by U".
- The abstract, introduction and conclusion are silent on this floor. Instead l.92, l.354 and l.633 present "31.8 bits below 2^128" as a "margin". It is only a non-vacuity condition on the reduction's running time.
- The simulator also needs about `2^100` bytes of storage (l.642); this is absent from the theorem statement.
- The cap `U ≤ 10^15` (l.482) is never motivated; nothing in the bound requires it.
- "SLINCS-128" is never mapped to a claimed classical or quantum level. "Quantum" does not appear in the abstract or introduction; every number is classical.
- **Fix:** add a short "What Theorem 1 certifies" passage. Either adopt an explicit (targets, offline work) hardness convention as a stated conjecture, or own the floor. Put the result in the abstract.

**C2. The headline efficiency comparisons are artefacts of unequal budgets, and same-budget prior art is missing.**
- The 1,200 B, 3.79× and 7.88× figures (l.94, l.356, l.952) compare 10^9 signatures against 2^64.
- Per layer, WOTS-MT costs 1,024 B against 560 B for w=16. At d=3 the w=5 choice costs 1,392 B. l.961 words this cost as a saving: "let w=5's 64 four-step chains fit in 848 B fewer".
- No constant-sum Winternitz work is cited (for example SPHINCS-α, SPHINCS+C). No reduced-budget SPHINCS+ parameter sets are cited (for example Fluhrer–Dang). The acknowledgment (l.1049) credits the encoding as "originated" in-house. I cite these from memory; please verify the details.
- Only cached signing is reported (l.277, l.996). From the paper's own figures, uncached signing is about 5.32M calls against about 2.19M for SLH-128s. Key generation is 17.7× more expensive (l.997) and is never stated in prose.
- **Fix:** add a same-budget baseline, a w=16 ablation, uncached costs, and a related-work paragraph.

---

## MAJOR

### Claims versus evidence

**M1. EUF or SUF?** The theorem and abstract say EUF. The proof carries machinery needed only for SUF: Case 2b (l.597) and Lemma `lem:wots`(3) (l.441). Every formal theorem is named `mu_suf_cma` (l.497). Yet l.502 calls SUF "Non-Goal 13" while saying the proofs "in fact bound the stronger" event. Either claim SUF or say exactly what blocks it.

**M2. "Every supported profile" is too strong.**
- N=144/160 are "informative paper profiles" for "any injective fixed-sum encoder" (l.143). Their address layout sits in a 6 pt table note (l.218). Injectivity is merely "required of the siblings" (l.546).
- They still appear in the abstract, the theorem, and most tables.
- Outside the reference profile, the evidence is a proof sketch. Say so in the abstract, or fully specify the siblings, or demote them.

**M3. The mechanisation claims need tightening.**
- "32 results" (l.70, l.135) counts index rows, not theorems. Several rows are not about the reference profile: M11, the sibling certificates in M9, and M19–M20, which support an appendix the theorem "does not rely on" (l.1023).
- M19 takes its key inequality as a hypothesis, discharged on paper (l.1039).
- The two developments model different objects: trees versus state machines with halt-padding (l.881), "integer tangent" versus "real log-MGF" (l.702). So "checked in both kernels" and "the same mathematical specification" (l.892) rest on correspondence by eye.
- The packed theorem instantiates both short-input roles with one function (l.892), while role separation is the paper's thesis.
- Reduction efficiency is not mechanised (l.894).
- The top-level formal statement is never displayed. l.877 ("Lean clears denominators. Divide by T G B_seed") is unreadable without it.
- Several byte-level `mu_suf_cma` end theorems appear in the index (M17, M23, M27, M29) with no dependency map.

**M4. Paper-only bounds are presented at theorem strength.**
- Inequality `eq:itsr` is proved in running prose (l.746–758), not in a theorem environment.
- The random-function bound in `rem:opre` (l.413–420) is a telegraphic sketch, yet the conclusion cites it as evidence (l.1015).
- `prop:coverage` depends on witnesses defined after its proof (l.780–786). It is unclear whether the pinned script covers all 22 heights.

**M5. "Stateless" needs qualifying.** Budgets go as low as 10^3 (l.326), and operators "must enforce" the ceiling externally (l.92). Overuse is quantified only to 100×, and only for classical idealised FORS. The abstract should warn of this.

**M6. Profile agility falls outside the theorem.**
- The verifying key omits the profile (l.143), tweaks do not encode H, and signature length "identifies the tree height" (l.272).
- Profiles with equal d share upper-layer addresses. One seed pair under [8,8,14] and [9,8,14] gives the same key and signs two different roots with the same layer-1 one-time keys.
- The theorem fixes one profile "for all U users" (l.378). Mixed-profile populations and length-inferring verifiers are not covered. State this.

**M7. The single-block rhetoric is stronger than the argument.**
- Single-block MD5 collisions exist, so "denies" (l.66) should be "reduces freedom".
- "Block" is an interface notion. The key + 64 B + 58-bit tweak shape fits BLAKE3's compression function; one SHA-256 compression cannot realise it. Say which bindings qualify.
- "Leaving only" (l.87) overreaches.

**M8. "Assume as little … as possible" (l.76) conflicts with the games as stated.**
- The opening game is "more permissive" than the EasyCrypt one, although `B_6` "needs only the fixed list" (l.132).
- The salt PRF game lets the adversary choose `opt_rand` (l.398), although (S3) fixes it uniform.
- The UD and PRE games give adaptive oracles to reductions that ask for a fixed grid (l.574).
- Avoiding collision resistance is not a delta from SPHINCS+. Assuming the opening game directly amounts to stopping at BDHMS24 Thm. 1, which l.130 concedes; the abstract and conclusion present it as an advance.

### Learnability

**M9. Newcomer (A): high friction.**
- FORS, Winternitz chains, Merkle paths and the hypertree are never explained. There is no structural figure.
- The dataflow figure (l.221–262) shows only the message pipeline and mixes sign-only boxes with verification.
- The abstract and introduction use SM-TCR, ITSR, CNS, "antichain", `BadCol` and `[8,8,14]` before defining them.
- Definition 1's preamble (l.382) and the WOTS-MT bullet (l.268) are single dense blocks.
- "Newcomers can start with Section 2" (l.138) is not currently true.

**M10. Notation collisions.**
- `\addr` is literally `t` (l.42). `t` is also time (l.382) and the hybrid index (l.471, l.574). Two of these meet in one table (l.167, l.175).
- `G` is both the good-seed event and the game family: "From G_2 onwards … conditional on G" (l.543).
- `R` is the salt and the integer witness (l.765). `W_i` means different things at l.543 and l.1029. "(S1)" is a condition and "S1" is a module (l.806, l.840).
- `K`, `B`, `T`, `S`, `p`, `m`, `r` each carry three or four meanings.

**M11. Expert (B): deltas are scattered and terms are repurposed.**
- Differences from FIPS 205 are spread over l.80–96, §2.2, and three tables. One "Differences from SLH-DSA/HK22/BDHMS24" table would fix this.
- "Dual PRF" (l.148) has an established, different meaning.
- "SM-" is reused for ω-capped multi-key games; only the table note at l.981 admits this.
- `H_msg` is both the three-call composite (l.269) and the middle call alone (l.150, l.215, l.236).
- "1-stage" ITSR (l.403) is unexplained.
- WOTS-MT is "multinomial" at l.268 and "multi-tree" at l.1049.
- `PRG_S` is a PRF on a fixed list; the "S" is unexplained.
- Unanswered: why fixed-type rather than plain constant-sum; whether deterministic signing is supported.

**M12. BLINCS reader (C): the naming grid is ambiguous.**
- "SLINCS-128" is a budget family (l.318) and also one profile (l.285, l.719, l.994). "BLINCS" and "BLINCS-128" alternate (l.106, l.338).
- The BLINCS spec is cited for N=144/160 buckets (l.290). Do BLINCS-144/160 exist?
- β is a binding parameter at l.143 and a profile parameter at l.290, l.339, l.382, l.482. As far as I can tell β is invisible to verifiers; the paper never says this.
- "Byte for byte" (l.94, l.143, l.339) is asserted, not evidenced here.
- Three different commits are pinned (proofs, spec, white-box study); the last has no URL (l.1059).

### Structure

**M13. Seams and simplification targets.**
- **Leftover artefacts:** the "historical identifier `B_prfS`" note appears three times (l.475, l.869, l.877); "new statements" (l.821); "Unified" (l.159); `V2` names throughout.
- **Repetition:** the reference-profile parenthetical about 25 times; 6,656/560 at least eight times; "lacks an efficient black-box test" six times (l.68, l.130, l.413, l.1015, l.1023, l.1044); seed-collision numbers four times.
- **(S1)–(S4)** (l.385–390) restate the game inside its own definition, then recur at l.482 and l.878. Move to one remark.
- **SLINCS-s** is absent from the abstract and conclusion, is forward-referenced at l.296, and ends in an orphan paragraph (l.667).
- **ω=2** exists only for the informative N=160 profile (l.627) but taxes every game and the ITSR bound. Move to an appendix.
- **β** permeates definitions, tables and the theorem for a hypothetical binding. One remark and one column suffice.
- **Appendix A** re-derives BH19's factor-3 result for a route not taken. Its "Sharp" headline is walked back at l.1044. Cut to a paragraph.
- **Sectioning:** §2 "Mathematical Definition" mixes definition, costs, rationale and comparison. §5 and §6 each have a single subsection.
- **Step 3** (l.576–580): the resampling identity is opaque. As I read it, cuts are known bottom-up before each chain is built, so an adaptive-query argument suffices on paper. Give that and keep the grid coupling for the mechanisation notes.

---

## MINOR

- l.61: "pinned formal sources appear in the references" — no such bibliography entry.
- Badges are first used at l.135 but explained at l.189.
- Security bits are rounded to nearest or "half-up" (l.786, l.986); round down. "70.25" becoming "70.2" is not half-up.
- l.862 says "geometric" where l.702 says "integer tangent".
- Index rows M7, M12, M16–M18 are never cited in the body. The M1 test vector is Lean-only.
- Macros `\mbadge` and `\lbadge` are unused.
- Type sizes of 5.2–6.5 pt are widespread (l.521, l.621, l.828, l.1052), with manual `\vspace` and `\needspace` patches.
- Comparison figure, panel (a): bars on a truncated log axis exaggerate the gap; SLINCS-144 is missing; the 2^128 line is irrelevant to the SLINCS-160 bar.
- Reduction figure: the box "G_{2.1} → G_{2.2}" merges two hops.
- Parameter table for the corollary (l.617–638): the column "Term in (5)" holds non-terms; l.632 puts a formula where a value belongs; "Thm~", "Thm.~" and "Rem~" are mixed.
- Domain table: the payload column is reused for prose on the `0x0` rows.
- "embedded / internal / full" cache and "cache path check" are unexplained (l.277, l.310, l.356).
- The "chain loss" row (l.999) and footnote (l.959) tie to no term in the theorem.
- SLH-DSA entries for seed collision and setup (l.1000–1001) are hypothetical; mark them so in the table.
- l.87: I believe the FIPS 205 SHA-512 switch covers Categories 3 and 5 and leaves `F` on SHA-256; please check. "The forgery that broke" (l.66) describes a certificational attack, not a practical one.
- "Exact" appears roughly forty times; for example "exact black-box security assumptions" (l.68).
- Abstract: "as well as we know how to" (l.64) and "potentially less secure alternatives" (l.66) are unsupported. "At w=5 … only four steps" is a non sequitur.
- l.408: "efficiently decidable winning predicate" is wrong for the three distinguishing games.
- l.390, last sentence, is unclear.
- Propositions are numbered by section; everything else is global (l.53).
- The seed term has three names (l.68, l.1015, l.660). Budget vocabulary drifts: budget, ceiling, cap, limit, history.
- l.83 "so a child supplies…" and l.85 "both trees" are obscure.
- The symbol table omits `q_open`, `N_W`, `d_c`, `δ`, `m̄`, `c_β`, but includes `Ω`, `θ`, `K`, each used once.
- The design note is linked by a mutable URL (l.76) yet relied on for a non-goal.
- "SLINCS" is never expanded.

---

## Verdict: Major Revision

Recommended edits, in priority order:

1. State what Theorem 1 certifies concretely (C1), in the abstract and conclusion, including classical versus quantum.
2. Add a same-budget comparison, a w=16 ablation, uncached costs, and the missing prior art (C2).
3. Resolve EUF versus SUF (M1). Display the top-level formal statement with a short paper-to-formal dictionary (M3).
4. Scope the abstract: mechanised for one profile, sketch elsewhere, siblings informative. Replace "32 results" with what is proved.
5. Add a one-page primer with a structure figure, and a single deltas-from-FIPS-205 table.
6. Fix notation: rename the tweak, the good-seed event and the witness `R`. Fix one naming grid: SLINCS-N family, profile, binding, BLINCS-128.
7. Simplify: move ω=2 to an appendix, β to a remark, Appendix A to a paragraph. Give SLINCS-s one self-contained subsection, or cut it.
8. Promote `eq:itsr` and the opening-game bound to stated propositions with full proofs. State the profile-binding hazard (M6).
9. Remove the seams listed in M13 and raise the minimum type size.
