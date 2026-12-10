# Referee report on `SINGLE_CALL_FB3_BREAKTHROUGH.md`

## Bottom line

This draft contains several genuinely good ideas. In particular, **Theorem A, Theorem B, Part D1, Part D2, and Proposition D4 look structurally sound to me** after a hard adversarial read.

However, I found **one real mathematical bug** and **two important overstatement/wording problems**:

1. **Real bug:** **Proposition D3(2)** claims ideal-model hardness `<= 2(q+1)/2^128` for `sm-ow^{(r)}` for **all** `r in {1,2,3}`. That is **wrong for `r=3`**. A safe bound is `<= 3(q+1)/2^128` (more generally `<= r(q+1)/2^128`). This also affects the constant in the `0x9` “zero top 8 bits” separation and any downstream `~2^-120` ideal-hardness wording.
2. **Important subtlety:** **Theorem C2** is valid only as a **transcript-conditioned decomposition**, not as a fully decoupled black-box security game for `0x3 H_SUBSET` alone. `W(S_opened)` is built from a real transcript whose distribution depends on `H_MSG`.
3. **Important subtlety:** **Theorem E1/E2** currently over-market the result as “pure single-call” a bit too aggressively unless the above transcript dependence and the exact extracted collision types are stated with full precision.

So my recommendation is: **major revision, not rejection**. The central program still looks promising, but the paper is **not yet ready** in its current wording.

---

## Verdict summary

| Item | Verdict | Short reason |
|---|---|---|
| Theorem A | **PASS** | Hybrid structure and collision accounting look correct. |
| Theorem B | **PASS** | Deterministic tree collision extraction appears correct. |
| Theorem C | **SUBTLETY** | C1 looks fine as an upper bound; C2 is not a standalone `0x3` black-box assumption. |
| Part D1 | **PASS** | `sm-ctcr-16` formulation and freshness checks look sound. |
| Part D2 | **PASS** | I do not see a dependency leak in the direct `GAME.4b -> sm-ow^{(r)}` reduction. |
| Proposition D3 | **BUG** | Part (2) has the wrong constant for `r=3`. |
| Proposition D4 | **PASS** | Marking argument works, given Definition E.1’s one-target-per-key restriction. |
| Theorem E1 | **SUBTLETY** | Composition is plausible, but the “pure single-call” slogan needs tightening. |
| Theorem E2 | **SUBTLETY** | Items 1–6 are good; item 7 inherits D3’s bug; item 8 needs sharper wording. |

---

## 1. Theorem A (`PRF_salt` -> constant-depth single-call `mu-PRF`)

**Verdict: PASS**

I tried to break this on exactly the boundary cases you listed:
- flags `{16,17,18,19,20,26,27,28}`,
- `|M| = 0, 64, 65, 1024, 1025`,
- repeated `(opt_rand, M)` queries,
- shared chunk prefixes across different messages,
- accidental user-key collisions.

I do **not** see a real gap.

### What checks out

- **Boundary mapping is right.**
  - `|M|=0` gives the one-call `d=27` case.
  - `|M|<=64` stays in the single-block root case.
  - `65..1024` uses continuation flags ending at `d=26`.
  - `1025+` separates cleanly into chunk CVs plus parent tree.
- **`Q_0 = q_s(2C_max-1)` is exact.** For an `N`-chunk query there are `N` chunk-level outputs plus `N-1` parent merges keyed by the root key, so `2N-1` root-keyed calls.
- **The continuation-key hybrids are keyed by syntactic prefixes** `(L,j,B_{j,0..k-1})`, which is exactly the right granularity to handle shared prefixes across adaptive queries.
- **Accidental key collisions are handled correctly** by the `mu-prf` definition itself. This is important and easy to get wrong; here it is handled the right way.
- **The final tree-collision term** counts the right objects: for a `C`-chunk message there are `C` chunk-leaf subtrees and `C-2` non-root parents, hence `2C-2` non-root subtrees.

### Minor sharpening

The theorem can be made **even narrower** than it currently is:
- the `H_0` hop only needs PRF security on the **five root-key flags** `{17,19,20,27,28}`;
- the `H_k` hops only need PRF security on the **three continuation flags** `{16,18,26}`.

That is not a bug; it is a **tightening opportunity**.

---

## 2. Theorem B (deterministic single-call collision extraction from `H_MSG` tree collisions)

**Verdict: PASS**

I tried the annoying cases:
- `K_1 != K_2` with `M_1 = M_2`,
- `K_1 = K_2` with `M_1 != M_2`,
- `|M| = 0,64,65,1024,1025`,
- prefix/extension pairs,
- SUF-CMA with `M*=M_i, R*!=R_i`.

I do **not** see a counterexample.

### What checks out

- If the two root compression tuples differ, extraction is immediate.
- If the two roots are both parents and the tuples agree, equality propagates to the child outputs, so induction is legitimate.
- If one side is a leaf/chunk-final and the other is a parent, the `PARENT` flag bit separates them immediately.
- Same-message / different-key collisions are handled cleanly: the root tuple differs in `h=K`.

### Important precision point

Your corollary is **stronger than plain free collision resistance**, but you must say exactly how:
- what you extract is not just “some single-call collision”; it is an **honest-tree-targeted** single-call collision, i.e. one side is an honest compression query from `B3Keyed(K_{1,i},M_i)`.
- in the SUF special case `M*=M_i, R*!=R_i`, you may instead extract a fixed-key `0x2 K_1` second preimage.

This is a **good strengthening**, not a bug. But I would avoid loose phrasing like “therefore ordinary single-call free-start CR is exactly the right notion” unless you also keep the sharper honest-targeted statement.

### Sharpening

Condition the extracted tuple class on message length:
- `|M_i|<=64`: exact `d=27` one-call target,
- `65..1024`: exact continuation/root-final classes `{17,16,26}`,
- `>1024`: exact leaf/parent classes `{17,18,19,20,28}`.

That would make the necessity theorem materially stronger.

---

## 3. Theorem C (`ITSR-fresh-mu` dichotomy)

**Overall verdict: SUBTLETY**

### C1

**Verdict: PASS (as an upper bound)**

I do not see a mathematical break in the Poissonization/truncated-MGF logic.

The crucial monotonicity property needed for the coupling is true:
- adding more slots can only enlarge each opened set `C_r(J)`, hence can only increase `rho_emp`.

Also, replacing the exact per-bin contribution by the coarse load-only bound
`(r/1024)^16`
is valid because
`prod_r |C_r(J)|/1024 <= (L_J/1024)^16`.

### But: what C1 actually gives

This is **not** an exact tail formula for `rho_emp`; it is an **exact-rational evaluation of an explicit upper bound**. That is okay, but the prose should reflect it carefully.

### C2

**Verdict: SUBTLETY**

The decomposition itself is basically tautological:
partition on whether `rho_emp(S_opened) > tau`.

The important issue is **how you present W5b**.

`W(S_opened)` is built from a transcript generated through the real composite process
`R_i -> K_1 -> H_MSG -> 0x3 H_SUBSET`.
So the resulting `sparse-hit` problem is **not** a standalone black-box PRF game on `0x3 H_SUBSET` in the strong sense of “completely decoupled from `H_MSG`.”

What is true is the following:
- **conditional on the actual transcript** and on `rho_emp <= tau`, any remaining success is a single-call `0x3` hit into an explicit subset of density `<= tau`.

That is a good theorem. But it must be sold as a **transcript-conditioned decomposition**, not as a full black-box reduction from scheme security to an autonomous `0x3` primitive game.

Your “honesty note” already points in the right direction. Keep it, and move it into the formal statement if necessary.

### Sharpening

You can make C even tighter by defining the primitive only on the **199-bit projection actually parsed** from `0x3`:
- bytes `0..4`, `12..31`, with bit 31 of byte slice `0:4` masked off.

That is more specific than talking about all 256 output bits.

---

## 4. Part D1 (`S-TCR(+C)` -> `sm-ctcr-16` plus width-split `sm-tcr`)

**Verdict: PASS**

I pushed on exactly the places likely to fail:
- weird Stage-1 choice of `J_targ`,
- SUF freshness when `x_S = x_can` but `ctr_w^* != ctr_w^{hon}`,
- the no-hit case `D_hon = bot`,
- shared oracle `O_P` across widths.

I do **not** see a real bug.

### What checks out

- The Stage-1 “designated target” mechanism is okay because the upper-prefix condition `t_j[63:21]` pairwise distinct ensures that a fresh Stage-2 query can line up with **at most one** designated target.
- The SUF freshness argument is correct:
  if `x_S = x_can`, then any `ctr < ctr_w^{hon}` was already queried and cannot produce `D_hon in S_{64,4,72}`, so a successful alternative counter must be `> ctr_w^{hon}` and therefore fresh.
- The bad no-hit case is handled correctly through the convention `D_hon = bot`, `p_cut = 3`. Then `wotsHashColl` simply does not arise there.
- Splitting `sm-tcr` by exact byte width is clean.

### One wording improvement

The ideal-hardness sentence should be written slightly more carefully. What you really use is:
- for any fresh Stage-2 pair under a designated prefix, success probability is exactly `2^-128`;
- because distinct designated prefixes do not overlap, there is no birthday loss.

So I would state the generic hardness as either
- `|J_targ|/2^128` (or `( |J_targ| + 1 ) / 2^128` if you insist on counting the final guess),
- rather than an abstract `(q+1)/2^128` unless `q` is defined with care.

That is a **presentation issue**, not a proof bug.

---

## 5. Part D2 (eliminating `sm-ud` via `sm-ow^{(r)}`)

**Verdict: PASS**

This is the boldest claim in the draft, so I tried hard to break the simulation. I did **not** find a break.

### The key dependency issue

The only really dangerous point is whether `p_cut(ell,i,c)` can depend on the same-layer chain challenge block `{y_{ell,i,c}}`.

I believe your independence claim is correct:
- for layer `ell`, the canonical target `x_can(ell,i)` is fixed by FORS and lower layers only;
- `D_hon` and hence `p_cut` are derived from `0xC H_WOTS(P, x_can, ctr_w)`;
- none of this uses the same-layer `0x9` challenge outputs.

So conditional on `(P, layers < ell)`, the same-layer `0x9` block is indeed independent of the cut structure used to decide which chains are challenge-backed.

### Also checked

- The `D_hon = bot` branch is okay: by convention `p_cut = 3`, so it lands in the `r=3` game exactly where it should.
- The “strict prefix states are never needed” argument is correct for `GAME.4b`: signing and verification only use suffixes from the cut onward.
- The reduction really is **directly from `GAME.4b`**, i.e. it bypasses the `sm-ud` hybrids rather than smuggling them back in.

### Sharpening

You can make this even more specific by splitting `sm-ow^{(r)}` into exact step-indexed games on the three `0x9` positions, rather than bundling them by chain depth only.

---

## 6. Proposition D3 (dominance, ideal hardness, and `sm-ud` separation)

**Overall verdict: BUG**

### D3(1)

**Verdict: PASS**

The hybrid implication
`sm-ow^{(r)} <= (r-1) sm-ud + sm-ow`
looks fine.

### D3(2)

**Verdict: BUG**

The claim

> for ideal distinct-row `F`, any `q`-query adversary against `sm-ow^{(r)}` for `r in {1,2,3}` wins with probability at most `2(q+1)/2^128`

is **wrong for `r=3`**.

#### Why it is wrong

For `r=3`, the challenge is
`y = F_2(F_1(F_0(z_0)))`,
and winning means outputing `x'` with `F_2(x') = y`, i.e. recovering the hidden final-link input `z_2`.

A `q`-query adversary can try to hit **three** hidden special values:
- query `F_2` and try to hit `y`,
- query `F_1` and try to hit `z_2`,
- query `F_0` and try to hit `z_1`.

Each route contributes about `q/2^128`, so the safe union-bound constant is **3**, not **2**.

Thus the safe generic statement is:
- `sm-ow^{(1)} <= (q+1)/2^128`,
- `sm-ow^{(2)} <= 2(q+1)/2^128`,
- `sm-ow^{(3)} <= 3(q+1)/2^128`,

or uniformly,
- `sm-ow^{(r)} <= r(q+1)/2^128`.

I do **not** see a reason the constant `2` can hold for `r=3` under the current oracle-access interpretation.

### D3(3)

**Verdict: SUBTLETY / SHARPENING**

The qualitative separation from `sm-ud` still survives.
If you zero the top 8 bits on `0x9`, then `sm-ud` is indeed smashed while the one-way terms remain on the order of `q/2^120`.

But after fixing D3(2), the correct generic scale is:
- `sm-ow^{(1)} ~ (q+1)/2^120`,
- `sm-ow^{(2)} ~ 2(q+1)/2^120`,
- `sm-ow^{(3)} ~ 3(q+1)/2^120`.

So the theorem remains qualitatively true, but the `r=3` constant must be repaired.

---

## 7. Proposition D4 (visited-only Appendix E upgrade removing `SignKey` and `Open`)

**Verdict: PASS**

I do not see a real bug.

### What checks out

- The caps
  - `K_1 = 72 q_s`,
  - `K_2 = 108 q_s`,
  - `K_3 = 192 q_s`
  are correct from the constant-sum constraints.
- The Bernoulli marking argument is standard and correctly adapted.
- Unsigned keys are handled properly: they only contribute to the `r=3` case (`p*=2`).

### Essential caveat

This proposition relies critically on **Definition E.1 exactly as written**:
- `NewKey` is idempotent,
- `SignKey` allows **at most one distinct target `y` per registered key**.

If later drafts weaken that and permit two different `y` values for the same key, this proposition breaks.

So I would state this dependency explicitly in the proposition statement, not just in the proof.

---

## 8. Theorem E1 (unified single-call theorem)

**Verdict: SUBTLETY**

I believe the composition is basically fine **after** fixing D3(2), but the marketing needs tightening.

### Two issues

1. **`W5b` is not fully standalone.**
   The `sparse-hit` term is still transcript-conditioned through real `H_MSG` outputs and the resulting opened-set geometry.
2. **The `sc-etcr` term needs a formal definition.**
   Right now it compresses together two different extracted objects:
   - fixed-key `0x2 K_1` second preimages,
   - honest-tree-targeted single-call collisions inside `H_MSG`.

That is fine conceptually, but a theorem this ambitious needs those notions defined exactly.

### So what I would say

Do **not** say “everything is now reduced to autonomous single-call primitive notions of `f_B3`” without qualification.

Do say:
- every remaining term is either
  - a direct single-call property of an explicitly delimited slice of `f_B3`, or
  - a transcript-conditioned sparse-hit decomposition on the 199 parsed bits of `0x3`.

That statement is defensible.

---

## 9. Theorem E2 (immunity / harmless breaks)

**Overall verdict: SUBTLETY**

### Items 1, 2, 4, 5, 6

**Verdict: PASS**

These are clean.
They really are exact-`Δ=0` modifications because BLINCS never consults those slices.

### Item 3 (`h = IV_B3` collapse)

**Verdict: PASS with a caveat**

The argument is fine in spirit, but the negligible-probability caveat should count **all** other keys/chaining values that might accidentally equal `IV_B3`:
- `S`,
- `K_v`, `K_1`, `K_salt`,
- continuation CVs in `H_SALT/H_MSG`.

This is still tiny; just state it carefully.

### Item 7 (zero top 8 bits of `0x9`)

**Verdict: SUBTLETY / inherited bug**

Qualitatively correct.
But any explicit ideal-hardness claim here inherits the D3(2) bug.
For the 3-step case you need the constant `3`, not `2`.

### Item 8 (planting `0^b <-> 1^b` collisions)

**Verdict: SUBTLETY**

I think the intended conclusion is plausible, but the proof sentence needs to be much sharper.

The reason this is not obviously disastrous is **not merely** that honest inputs rarely equal `0^b` or `1^b`.
The real reason is that the upstream reductions in E1 extract **honest-targeted** collisions/preimages. So the planted known-message collision only helps if one side of the required extracted witness is an honest target tuple hitting `0^b` or `1^b`, which is negligible.

That is the correct argument. Please say that.

If you leave the proof as “honest tree inputs almost never hit `0^b` or `1^b`,” it sounds weaker than it should and invites attack.

---

## 10. Most important fixes before integration

1. **Fix D3(2).** Replace the uniform `2(q+1)/2^128` claim by an `r`-dependent bound; for `r=3`, use `3(q+1)/2^128` unless you prove something sharper.
2. **Rephrase C2/E1.** State explicitly that `W5b` is a **transcript-conditioned** single-call `0x3` sparse-hit problem, not a fully decoupled black-box PRF game.
3. **Formalize the extracted `H_MSG` notion.** Define the honest-tree-targeted single-call collision notion explicitly instead of burying it in prose.
4. **Tighten E2 item 8.** Say the harmlessness relies on the honest-targeted extraction theorems, not just on honest-input rarity.

---

## 11. Ways to make the necessary BLAKE3 weaknesses even more specific / tighter

These are the strongest sharpening opportunities I see:

1. **Split Theorem A by exact flag families.**
   - root-key flags `{17,19,20,27,28}`;
   - continuation flags `{16,18,26}`.
   This is narrower than a monolithic 8-flag `mu-PRF` game.

2. **State Theorem B in length-conditioned form.**
   If `|M|<=64`, the extracted witness is an exact `d=27` single-call collision; for longer messages it lives in precise subsets of `{17,18,19,20,26,28}`. That is stronger than generic “free-start CR.”

3. **Project Theorem C onto the actual 199 used output bits.**
   The sparse-hit target is not a property of the full 256-bit `0x3` output, only of the parsed projection `(J,g_f,x_0..x_15)`.

4. **Split D1 by exact domains, not just by width.**
   Instead of width buckets `{16,32,64}`, you can isolate:
   - `0x5`, `0x9`, `0xC` separately,
   - `0x6` and `0xB` separately,
   - `0x7` and `0xA` separately.
   This would make the necessity matrix much sharper.

5. **Make D2 step-specific.**
   Replace `sm-ow^{(r)}` by exact edge games for the three `0x9` steps if you want the narrowest possible “necessary weakness” statements.

6. **Exploit the output projections more aggressively.**
   - `0x5..0x7,0x9..0xC` use only the first 128 bits (`s[0..3] xor s[8..11]`).
   - `0x1,0x2,0x3,0xD,H_SALT,H_MSG` use only the first 256 bits (`s[0..7] xor s[8..15]`).
   - only `0x4/0x8` need the second half `s[8..15] xor h`.
   So the necessity claims can be phrased as breaks of **specific output projections of `R^7`**, not of the whole 512-bit XOF block.

7. **Sharpen `0x1 K_V` to the exact semi-free-start slice actually needed.**
   The key register is not arbitrary 256-bit free-start: the last 64 bits are fixed to `"BLINCS\0\x63"`. That is a more specific and stronger statement.

---

## Final recommendation

**Major revision.**

The draft has real substance, and several parts are genuinely impressive. But **D3(2) must be corrected**, and the **C2/E1/E2 wording must be tightened** before I would be comfortable with this being presented as a breakthrough reduction.

If you fix those points, I think the core contribution remains very interesting.