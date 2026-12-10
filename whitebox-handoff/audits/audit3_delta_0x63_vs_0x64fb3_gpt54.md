# Delta audit: BLINCS-128 `0x63` vs proposed `BLINCS-0x64-fB3`

## Bottom line

**Do not lock `0x64-fB3` as written.**

There are real improvements, but the draft also introduces **two hard spec bugs**, **one clear robustness regression**, **one key-derivation domain-separation regression**, and several **overclaims** in Sections 4 and 5.

The biggest blockers are:

1. **`H_MSG` / `H_SALT` tweak-packing bug:** the draft claims `< 2^64`-byte messages, but its `t = dom | (ell << 48) | j` packing gives only **48 bits for `j`** once `ell` is present. A leaf with `j = 63 << 48` collides with the advertised finalizer tweak. As written, the custom trees only support **`|M| < 2^54` bytes** unless redesigned.
2. **`H_SALT` long-message spec is internally contradictory:** the draft gives one construction, then a “Correction” that changes the framing again (extra root block, extra key level, and a “bit 63” discriminator). It is not one unambiguous algorithm.
3. **Replacing `0x2 K_1` with `K_M = R ⊕ K_v` is a robustness regression:** it gives an attacker direct algebraic control of the `H_MSG` key (`R = K_v ⊕ K_desired`). That is fine for some honest-key reductions after Tweak 1, but it weakens malicious-key / weak-key / related-key robustness that `0x63` did not expose so directly.
4. **Replacing `B3DeriveKey` with bare `PRF_B2s7(master_seed, dom)` loses suite-ID separation.** In `0x63`, `S` and `pk_seed` were derived under a long context string. In `0x64-fB3`, `S`, `pk_seed`, and `K_salt` are separated only by `0xE/0xF/0xD`.
5. **Sections 4 and 5 overclaim.** The supplied scripts do not verify everything claimed; one script is partly stale (`ChaCha14`, `0x63` leftovers), and some “cannot fire / Δ=0” statements are too strong.

---

## What I read / ran

Read:

- `/Users/jasonhadler/tmp/blincs-paper-pub/BLINCS_SPEC.tex`
- `/Users/jasonhadler/tmp/breakthrough-fB3/FINAL_AUDITED_BREAKTHROUGH.md`
- `/Users/jasonhadler/tmp/blincs-0x64-research/BLINCS_0x64_FB3.md`
- `/Users/jasonhadler/tmp/blincs-0x64-research/exact_active_g_all64.c`
- `/Users/jasonhadler/tmp/blincs-0x64-research/exact_freestart_vs_fixed.c`
- `/Users/jasonhadler/tmp/breakthrough-fB3/verify_phase2_arx.py`

Ran:

- `exact_active_g_all64.c` -> `min_any = 21`, `min_128b_col = 21`, `min_256b_col = 22`
- `exact_freestart_vs_fixed.c` -> `min_256b_coll = 22` in its coarse free-start experiment
- `verify_phase2_arx.py` -> all built-in checks pass

Independent spot checks:

- Restricting the active-message masks to **`b <= 32`** gives **`min_256 = 23`**; allowing **`b = 40`** gives **`min_256 = 22`**. So the draft’s `23` for `b <= 32` and `22` for `b in {40,64}` is consistent.
- The claimed `0x63` free-start Round-1 annihilation `Δh[0] = -Δm[0]` is real.
- The claimed `0x63` `H_WOTS` first-half cancellation with `Δm[0] = Δctr_w = 2^k` happens with probability about **`1/2`** for the relevant low bits; moving `ctr_w` out of `v[12]` removes that local mechanism.

---

## Delta-by-delta audit

## 1. Delete `0x2 K_1`, replace with `K_M = R ⊕ K_v`

### What improves

- For **honest-key** security, once Tweak 1 forces `R^* = R_i`, short-message `H_MSG` extraction is cleaner than `0x63`:
  - same key,
  - same tweak,
  - same `d = 27`,
  - no `0x2` pre-step.
- Verify cost for short messages drops by **1 compression** relative to `0x63`.

### What regresses

This is the most important structural regression in the redesign.

In `0x63`, the attacker could choose `R`, but **not** the effective `H_MSG` key directly; it first had to pass through `0x2 K_1(K_v; R)`.

In `0x64-fB3`, the attacker can make the `H_MSG` key be **any chosen 256-bit value**:

- choose `R = K_v ⊕ K_desired`, then
- `K_M = R ⊕ K_v = K_desired`.

That has several consequences:

- **Weak-key reachability:** any bad `H_MSG` key class is now directly reachable by choosing `R`.
- **Related-key exposure:** across signatures, the `H_MSG` keys form the affine family `K_v ⊕ R`.
- **Malicious-key transfer regression:** in malicious-key / transfer-style arguments, the adversary now has much more direct control over the `H_MSG` key family.
- **Section 4 row 7 is false as written for `H_MSG`:** `H_MSG` does **not** have globally fixed `h`; it is attacker-programmable via `R` on fresh forgeries.

### BUFF / multi-user / QROM impact

- I do **not** see a concrete honest-key multi-user break from this alone.
- I **do** see a regression in the **robustness story** relative to `0x63`, especially for malicious-key / weak-key transfer claims.
- The old `0x63` QROM and AI-QROM claims do **not** transfer automatically through this change.

### Verdict

**Score: REGRESSION**

If you keep this change, you need an explicit argument that direct attacker control of `K_M` does not break the claimed BUFF / malicious-key transfer story. The safer repair is to restore a nonlinear derivation layer, e.g. `K_M = PRF_{K_v}(R)` under `PRF_B2s7`, rather than raw XOR.

---

## 2. Move `0x1 K_V` from `f_B3(P, root, ...)` to `f_B3(H_const, pk_seed || root, ...)`

### What improves

This is a **real reduction win**.

In `0x63`, `K_V` exposed free-start freedom because `h = P` varied with the instance. In `0x64-fB3`:

- `h = H_const` is fixed,
- `t` is fixed,
- the full `(pk_seed, root)` pair is in the message,
- the reduction target is a same-state, same-tweak 256-bit second preimage.

That is cleaner than `0x63`.

### What does not obviously regress

- `pk_seed` is still bound, now explicitly in the message.
- I do **not** see an honest-key multi-user regression at `U = 10^15` from this change alone.
- I do **not** see an immediate `P`-binding failure, because the suite identity moves into `H_const` / domain separation instead of living entirely in `P`.

### Caveat

The input width grows from **16 B** (`root`) to **40 B** (`pk_seed || root`), and the coarse active-`G` floor therefore drops from the `b <= 32` class (`23`) to the `b = 40` class (`22`). So this is **not** an across-the-board ARX strengthening; it is a **better reduction target** with a slightly wider message.

### Verdict

**Score: GENUINE WIN**

But the note should stop implying that every structural metric got stronger: the free-start issue got better, the `b = 40` active-mask floor got slightly weaker.

---

## 3. Replace streaming `H_MSG` / `H_SALT` with custom 64-byte binary trees

## 3a. `H_MSG`

### Security shape

Conditionally, this is cleaner than `0x63`:

- one flag class (`d = 27`),
- explicit finalization,
- deterministic top-down extractor,
- no BLAKE3 continuation/root/chunk-flag taxonomy.

So the **reduction shape** is arguably cleaner **if** the tree is specified correctly.

### Hard bug: tweak packing

The draft uses leaves `t = (0x2 << 54) | j` and internal/final nodes `t = (0x2 << 54) | (ell << 48) | j` / `t_fin = (0x2 << 54) | (63 << 48)`.

That means bits `48..53` are overloaded by both:

- large leaf indices `j`, and
- the level / finalizer tag.

Example:

- leaf: `j = 63 << 48`
- finalizer: `ell = 63, j = 0`

These produce the **same tweak**.

So the claimed `< 2^64`-byte support is false. As written, you only have clean separation while `j < 2^48`, i.e. roughly **`|M| < 2^54` bytes**.

### Boundary behavior

Assuming the intended construction:

- `|M| <= 56`: 1 compression
- `|M| = 57..64`: 2 compressions (leaf + final)
- `|M| = 65`: 4 compressions (2 leaves + parent + final)

That is collision-clean, but it is also a **real long-message performance regression** versus `0x63` standard keyed BLAKE3.

At the requested edge cases:

- `56 -> 57` jumps `1 -> 2`
- `64 -> 65` jumps `2 -> 4`

For large messages, the custom tree is roughly **about 2x** the `0x63` message-hash overhead.

### Verdict

**Score: BUG**

Not because the idea is bad, but because the current tweak packing is wrong for the advertised message bound.

## 3b. `H_SALT`

### Security shape

Using level keys is a sensible proof tactic.

### Hard bug: the spec is not one algorithm

The draft first says:

- build a binary tree over `M`,
- derive `cv_salt`,
- then finalize with `opt_rand || cv_salt`,
- “encoding `|M|` via a domain bit or padding leaf/length in the tree root...”

Then it immediately replaces that with a “Correction”:

- add an explicit root block `cv_tree || 0^24 || le64(|M|)` at height `D`,
- then a separate final call on `opt_rand || cv_root`,
- and maybe distinguish short/long using **bit 63** of `t_sfin`.

That is a different construction.

So `H_SALT` long-message behavior is **ambiguous as written**.

### Same tweak-packing problem

`H_SALT` reuses the same `ell << 48 | j` style packing, so the same **`< 2^54` bytes, not `< 2^64` bytes** issue exists unless redesigned.

### Boundary behavior

At the requested edge cases:

- `|M| = 24`: 1 compression
- `|M| = 25`: ambiguous in the current text; depending on which variant you mean, it is **2 or 3** compressions, not 1

So even the cost at the first boundary is not stable from the current text.

### Verdict

**Score: BUG**

---

## 4. Replace `B3DeriveKey` + 64-byte `0x4/0x8` XOF by `PRF_B2s7`

### What is correct

- The `PRF_B2s7` identity is sound.
- `verify_phase2_arx.py` confirms the exact bit-level equivalence on random tests.
- Eliminating dependence on BLAKE3 `DERIVE_KEY` mode (`W0`) is a **real win**.
- Eliminating dependence on the **second 32-byte XOF half** is also a **real win**.

These are genuine improvements over `0x63`.

### Performance

The draft’s sign/keygen overhead story is directionally right:

- `0x4` / `0x8` now emit **32 B**, not 64 B,
- so FORS/WOTS secret generation roughly doubles its call count,
- which explains the ~`+6.9%` keygen and ~`+8%` cached-signing overhead.

But that is **not** the whole performance story, because the custom `H_MSG` / `H_SALT` trees also make long messages much more expensive than `0x63`.

### Regression: lost suite-ID separation

In `0x63`:

- `S <- B3DeriveKey(ID || " secret seed", seed)`
- `pk_seed <- trunc24(B3DeriveKey(ID || " public seed", seed))`

The long `ID` binds the parameters and suite.

In `0x64-fB3`:

- `S <- PRF_B2s7(master_seed, 0xE)`
- `pk_seed <- PRF_B2s7(master_seed, 0xF)[0:24)`
- `K_salt <- PRF_B2s7(master_seed, 0xD)`

Those outputs are separated only by **4 tweak bits**. If another variant reuses the same master seed and the same dom assignments, the derived `S/pk_seed/K_salt` collide across suites.

That is a **real domain-separation regression** versus `0x63`.

### Side effect of dropping `K_v` from `K_salt`

`0x63` used a fresh per-signature

- `K_salt = 0xD_KDF_SALT(S; v || opt_rand)`.

`0x64-fB3` uses a fixed per-key

- `K_salt = PRF_B2s7(master_seed, 0xD)`

and pushes `opt_rand` into the `H_SALT` message.

For honest-key EUF this is probably fine, but it **does** weaken the fault-isolation story relative to `0x63`: `H_SALT` is no longer one-time keyed per signature.

### Verdict

**Score: MIXED (win on W0/XOF, regression on KDF separation)**

Required fix: restore explicit suite/context separation in the KDF.

---

## 5. Move `ctr_w` from `v[12]` to `m[4]` on `0xC H_WOTS`

### This is a real win

This is the cleanest delta in the redesign.

- It removes the `0x63` tweak-vs-message cancellation mechanism in Round 1.
- It turns `H_WOTS` into a same-state, same-tweak, fixed-`b=20` target.
- It keeps the `Σ = 72` conditioning logic intact.

I do not see a SUF-CMA regression here.

### Caveat: wire format text is inconsistent

The draft says the wire keeps 6,520 bytes, but also says `ctr_w` is packed in **3 bytes per layer** “as in `0x63`.” That is false: `0x63` uses **three 4-byte little-endian counters** in the header.

So the spec text around the wire format is currently inconsistent.

### Verdict

**Score: GENUINE WIN**

But rewrite the serialization section so it says exactly one thing.

---

## 6. Tweak 1: feed `R || μ` into `0x3 H_SUBSET`

### This is also a real win

This is the right fix for the annoying `0x63` branch where a SUF adversary could try to preserve `μ` while changing `R`.

In `0x64-fB3`, if the `0x3` input matches an honest query, then `R` matches first. That makes the later `H_MSG` extraction cleaner.

### Caveat

As with the `K_V` change, the input gets wider:

- `0x63` `H_SUBSET`: `b = 32`
- `0x64-fB3` `H_SUBSET`: `b = 64`

So the coarse active-`G` 256-bit floor drops from the `b <= 32` class (`23`) to the `b = 64` class (`22`). That does **not** negate the reduction win, but it means the ARX story is mixed, not monotone.

### Verdict

**Score: GENUINE WIN**

---

## Section 4 immunity catalog: audit of the 10 claims

## Rows 1-6

Mostly fine in spirit, but Row 1 is overstated:

- saying **“ZERO exceptions”** is too strong because secret keys could equal `IV_B3` with probability `2^-256`.

Rows 3, 5, and 6 are genuine robustness wins/preservations.

## Row 7

**False as written.**

The claim says free-start / tweak-changing collisions “cannot fire” on `0x1..0xC, H_MSG`.

That is correct for the fixed-state public domains after the redesign, but **not for `H_MSG` globally**, because `H_MSG` uses

- `h = K_M = R ⊕ K_v`,

and on a fresh forgery the adversary chooses `R`.

What is true is narrower:

- after Tweak 1 forces `R^* = R_i`, the extracted honest target has fixed `K_M`.

That is not the same thing as “`H_MSG` cannot fire a free-start attack.”

## Rows 8-10

These are plausible **separation heuristics**, not established theorems from the supplied artifacts.

In particular:

- Row 10 (“top 8 bits of `0x4/0x8` zeroed -> still ~120-bit unforgeability”) is not re-proved here.
- The supplied scripts do not verify those rows.

### Verdict on Section 4

**Overall: OVERCLAIM / needs rewriting**

The immunity catalog has good ideas, but some rows are too absolute and some are not substantiated by the provided evidence.

---

## Section 5 ARX claims: audit

## Supported / largely correct

- `PRF_B2s7` exact identity: **yes**.
- `exact_active_g_all64.c` output `21 / 21 / 22`: **yes**.
- The `23` for `b <= 32` and `22` for `b in {40,64}` split: **yes**.
- The local `0x63` Round-1 annihilation and `H_WOTS` half-cancellation mechanisms are real.

## Overclaims / unsupported parts

1. **The scripts do not verify “every fact below.”**
   - `verify_phase2_arx.py` is partly stale:
     - it still contains a `0x63` literal in `test_symmetry_breaking`,
     - and its PASS 5 message is about **`BLINCS-0x64-ChaCha14`**, not `fB3`.
2. **`exact_freestart_vs_fixed.c` does not prove the claimed annihilation elimination.**
   - It uses a coarse activity abstraction and its printed output is `22`, not “annihilation is gone.”
   - The annihilation claim is true, but that file is not the evidence for it.
3. **The 25-active-`G` counter-differential claim is not verified by the provided files.**
4. **Active-`G` lower bounds are not cryptanalytic hardness proofs.**
   - They are useful structural lower bounds, not probability bounds.
5. **The wider `b = 40/64` inputs lose one unit of the 256-bit floor.**
   - So Section 5 should not present the redesign as if every ARX metric strengthened.

### Verdict on Section 5

**Overall: PARTLY RIGHT, BUT OVERCLAIMED**

---

## Strict scorecard

| Change | Score | Reason |
|---|---|---|
| Delete `0x2 K_1`, use `K_M = R ⊕ K_v` | **REGRESSION** | Cleaner honest-target extraction, but direct attacker control of the `H_MSG` key is a real robustness downgrade. |
| Move `0x1 K_V` to fixed `H_const`, message `pk_seed || root` | **GENUINE WIN** | Removes `0x63` free-start `K_V` issue; no obvious honest-key multi-user regression. |
| Replace `H_MSG` streaming by custom tree | **BUG** | Good idea, but tweak packing is wrong for the claimed `< 2^64` bound. |
| Replace `H_SALT` streaming by custom tree | **BUG** | Long-message spec is internally contradictory, and has the same tweak-packing issue. |
| Replace `B3DeriveKey` / `W0` by `PRF_B2s7` | **GENUINE WIN** | Removes real `0x63` W0 failure mode. |
| Replace 64-B `0x4/0x8` XOF by 32-B `PRF_B2s7` outputs | **NEUTRAL / PERF REGRESSION** | Security robustness improves (no second half), performance worsens. |
| Drop suite-ID context in KDF | **REGRESSION** | Only 4 tweak bits now separate `S`, `pk_seed`, `K_salt`. |
| Drop `K_v` / per-signature derivation from `K_salt` | **NEUTRAL for honest EUF; REGRESSION for robustness story** | Probably okay in the standard model, but weaker isolation story than `0x63`. |
| Move `ctr_w` from `v[12]` to `m[4]` | **GENUINE WIN** | Eliminates the `0x63` local cancellation mechanism. |
| Tweak 1: `R || μ` into `0x3` | **GENUINE WIN** | Kills the annoying `R^* != R_i` / same-`μ` branch. |
| Section 4 immunity catalog | **BUG / OVERCLAIM** | Several rows too absolute; `H_MSG` row is wrong as written. |
| Section 5 ARX catalog | **BUG / OVERCLAIM** | Some facts are right, but the artifact claims are too broad. |

---

## Exact fixes required before lock

1. **Fix the custom-tree tweak packing.**
   - Either restrict the spec to **`|M| < 2^54` bytes**, or redesign the tree tweaks so leaves can use the full index range without colliding with level/final tags.
2. **Rewrite `H_SALT` as one algorithm.**
   - Remove the contradictory “or” / “Correction” text.
   - State exactly one short-message path and one long-message path.
3. **Restore suite-context separation in the KDF.**
   - The `0x63` `ID` string did real work. Put equivalent suite/parameter binding back.
4. **Either revert `K_M = R ⊕ K_v`, or explicitly justify attacker-programmable `H_MSG` keys.**
   - If you want the cleaner reduction without this regression, use a nonlinear derived key again (e.g. a `PRF_B2s7` layer keyed by `K_v`).
5. **Rewrite the wire-format section.**
   - Decide whether `ctr_w` stays three 4-byte counters like `0x63`, or whether the wire actually changes.
   - The current arithmetic / prose is inconsistent.
6. **Rewrite Section 4 claims in non-absolute language.**
   - Especially Row 7.
7. **Rewrite Section 5 evidence claims.**
   - Say which facts are proved by which file, and remove the stale `ChaCha14` / `0x63` leftovers.
8. **Document the real long-message performance cost.**
   - The redesign is not just `+6.9% / +8%`; for long messages the custom trees are materially slower than `0x63` keyed BLAKE3.

---

## Final judgment

`0x64-fB3` contains **real ideas worth keeping**:

- fixed-state `K_V`,
- fixed-t `H_WOTS`,
- Tweak 1 (`R || μ`),
- removing `W0` and the XOF second half.

But **as a complete delta from live `0x63`**, it is **not audit-clean yet**.

The redesign currently mixes:

- **genuine wins**,
- **proof-status regressions**,
- **one substantive robustness regression** (`K_M = R ⊕ K_v`), and
- **two spec-level bugs** in the custom tree layer.

So my strict verdict is:

**`0x64-fB3` should not be locked until the tree spec, KDF separation, and `K_M` robustness issue are fixed, and Sections 4/5 are rewritten to remove overclaims.**
