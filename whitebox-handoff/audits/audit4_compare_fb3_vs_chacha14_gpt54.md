# Comparative delta audit: `BLINCS-0x64-fB3` vs `BLINCS-0x64-ChaCha14` / `BLINCS-0x64[F]`

## Executive verdict

**If the question is “which design forces the most jaw-dropping primitive break?”, the winner is `0x64-ChaCha14`, especially with the 0%-Verify `ChaCha20` secret-side hybrid.** A successful forgery there really does start to look like “recover 128 secret key bits from one fixed-nonce 16-byte ChaCha14 slice” or “find a fixed-nonce 256-bit key second preimage/collision on a 14-round ChaCha block output,” which is a nastier headline than “break a weird fixed-state 7-round BLAKE3/BLAKE2s-derived compression call.”

**But if the question is “which should be crowned the official `BLINCS-0x64` candidate?”, I would crown `BLINCS-0x64-fB3`, with a few sharp fixes.** It is cleaner at the protocol level, cheaper, scales far better on long messages, avoids the ChaCha design’s self-inflicted Davies–Meyer chaining regressions, and has the better multi-user/QROM story.

In one sentence: **ChaCha14 has the sexier “necessary primitive break” story, but `fB3` is the stronger signature design.**

---

## 1. Weakest / most shocking necessary assumption comparison

### A. `BLINCS-0x64-fB3`
A forgery must force one of these breaks:
- **Secret side:** break exact legal RFC 7693 **`BLAKE2s-7(m=0)` PRF** behavior on `0xD/0xE/0xF`, `0x4`, `0x8`, and the `H_SALT` level-key derivation chain.
- **`0x1 K_V`:** a **single-call, fixed-state, fixed-tweak 256-bit second preimage** on raw folded 7-round `f_B3` with `h = H_const`.
- **`0x2 H_MSG`:** for short messages, a **single-call fixed-key fixed-tweak TCR / second-preimage** event under key `R ⊕ K_v`; for long messages, deterministic extraction to a **deepest differing fixed-key fixed-tweak tree node**.
- **`0x6/0x7/0xA/0xB/0xC`:** honest-target fixed-state/fixed-tweak second preimages on 16-byte public outputs.
- **`0x5/0x9`:** direct noninteractive one-wayness on 16-byte outputs.
- **`0x3`:** hit an explicit sparse target set or make the empirical FORS density event happen.

The good news: this is a **very clean reduction surface**. The bad news: the primitive is still **reduced-round, raw, bespoke folded BLAKE3/BLAKE2s structure**, and a hostile BLAKE cryptanalyst can still say “7 rounds, custom output folding, maybe there is a weird differential / meet-in-the-middle / second-preimage trick.”

### B. `BLINCS-0x64-ChaCha14`
A forgery must force one of these breaks:
- **Secret side:** break **`ChaCha14` PRF / multi-key PRF** on `0xD/0xE/0xF`, `0x4`, `0x8`, `0x0`.
- **`0x5/0x9`:** **recover a 128-bit secret key half from one fixed-nonce 16-byte ChaCha14 slice** with the upper key half public.
- **`0x6/0x7/0xA/0xB/0xC`:** find a **fixed-nonce key second preimage** on 16-byte or XOR-combined 16-byte output slices.
- **`0x1` / `0x2`:** find a **256-bit Davies–Meyer collision / second preimage** on `Y[16:48]`, possibly on an **extended block** `j >= 1` with `K* != K`.
- **`0x3`:** same sparse-target-set story as above.

That is a more shocking cryptanalytic menu. It is much harder to wave away “fixed-nonce key recovery from 16 bytes of 14-round ChaCha output” than “a nasty reduced-round BLAKE compression quirk.”

### C. `BLINCS-0x64-ChaCha14` with the 0%-Verify `ChaCha20` hybrid
This improves the secret-side story further:
- All secret KDF / PRF / `H_SALT` terms can be pushed to **full RFC 8439 `ChaCha20`**.
- **Verify cost stays exactly unchanged.**
- The weakest link remains the **public ChaCha14 surface** (`0x1/0x2/0x5..0xC`), not the secret side.

So the hybrid is not a full redesign; it is a **cheap tightening of the least controversial half**.

### D. Unified `BLINCS-0x64[F]` with `f_B3(m=0)` / `BLAKE2s-7`
This is **not** the same thing as standalone `0x64-fB3`.
It inherits the **ChaCha-like protocol shape**:
- DM chaining on `0x1/0x2/0x3/0x0`,
- 2-ary public folds,
- fixed-nonce key-second-preimage style public assumptions,
- and **extended `K* != K` collisions on later DM blocks**.

So yes, plugging `f_B3(m=0)` / `BLAKE2s-7` into `BLINCS-0x64[F]` makes the local primitive assumptions look tougher than standalone public `f_B3` in some places (no message injection, feed-forward restored), **but it simultaneously throws away the cleanest protocol win of standalone `fB3`: no extended DM collisions on `0x1/0x2`.**

### Assumption-shock ranking
From “hardest for me to dismiss” to “easiest to imagine as a bespoke reduced-round crack”:
1. **`0x64-ChaCha14` + `ChaCha20` secret-side hybrid**
2. **plain `0x64-ChaCha14`**
3. **`BLINCS-0x64[F]` with `f_B3(m=0)` / `BLAKE2s-7`**
4. **standalone `0x64-fB3`**

But that is **not** the same as the ranking of best overall scheme design.

---

## 2. Hidden ARX / mode traps

## 2.1 Does ChaCha14-as-DM have a known chosen-key / related-key / rebound / rotational / fixed-point trap?
**I do not see a concrete known published attack that directly maps onto this exact 14-round fixed-nonce DM use.** In particular, I do **not** see a smoking-gun transfer of:
- classic ChaCha reduced-round distinguishers,
- related-key stream-cipher attacks,
- Rumba20/Salsa-hash style results,
- rotational quirks,
- or a trivial fixed-point pathology,

to the exact problem the scheme needs an attacker to solve.

So: **no known direct cryptanalytic own-goal found.**

However, that does **not** make the mode clean. The real ChaCha trap is not a known Rumba-style break; it is the **mode-level reintroduction of chaining-state freedom**.

## 2.2 Does ChaCha14 reintroduce extended `K* != K` collisions on `0x1` / `0x2`?
**Yes. Unambiguously yes.**
The spec itself admits it:
- block 0 of `0x1` / `0x2` is a fixed-key compression event,
- but any divergence that survives to block `j >= 1` lets the extractor land on a later DM step where **the chaining key differs**.

That is a **strict regression** relative to standalone `0x64-fB3`:
- `fB3` `0x1 K_V` is one fixed-state call under `H_const`.
- `fB3` `0x2 H_MSG` extracts to a deepest differing node with **the same key and same tweak**.
- `ChaCha14` goes back to “later DM block with a different chaining value.”

Is that fatal? No.
Is it cleaner than `fB3`? Absolutely not.

## 2.3 Multi-user, QROM, BUFF, long-message hashing

### Multi-user
- **`fB3`:** all 192 bits of `pk_seed` sit unmasked in the public CV material `P`; cross-user public-domain overlap is essentially negligible.
- **ChaCha14:** the worst 2-ary node (`0x6`) only exposes **76 raw `pk_seed` bits** in `T`, giving the documented bucket event `M_max <= 7` for `U = 10^15` users with tiny failure probability.

That bucket proof is respectable, but it is still a **real 2.81-bit multi-user loss term that `fB3` simply does not have.**

### QROM
Same story: `ChaCha14`'s bucket-sharing is bounded, but it is a **proof nuisance and attack surface amplifier** absent from `fB3`. The 0%-Verify `ChaCha20` hybrid helps the secret-side PRF terms; it does **nothing** to remove the public bucket issue or the DM-extended-collision issue.

### BUFF / structural robustness
On the shared FORS/WOTS/HT skeleton, I do not see a catastrophic BUFF-specific regression unique to `fB3`. The more obvious structural regression is on the ChaCha side: **one long evolving DM chain** for `0x0/0x1/0x2/0x3` is a more entangled story than `fB3`'s fixed-key tree nodes.

### `H_SALT` / `H_MSG` on long messages
This is where the design gap gets ugly.

For **`|M| = 1 MiB`**:
- **`fB3` verify:** `496 + 32768 = 33,264` compression calls.
- **ChaCha14 verify:** `638 + 69,907 = 70,545` calls.
- So ChaCha14 verify is **2.12× heavier** on a 1 MiB message.

Message-dependent sign+verify front-end work (`H_SALT + H_MSG`) at **1 MiB**:
- **`fB3`:** `32,785 + 32,768 = 65,553` calls.
- **ChaCha14:** `69,909 + 69,907 = 139,816` calls.
- Again, **~2.13× heavier** for ChaCha14.

So the ChaCha cascade is simple, but it is a **terrible rate choice** for long-message support.

---

## 3. Practical efficiency and encapsulation

## 3.1 Short messages (`|M| <= 64`)
Verified / derived from the specs:
- **`fB3` verify:** `497` calls for `|M| <= 56`, `498` for `|M| = 64`.
- **ChaCha14 verify:** `642` for `|M| = 32`, `644` for `|M| = 64`.

So even before long messages matter, ChaCha14 is already **+146 calls at 64 B**.
That extra cost is mostly **protocol shape**, not raw ARX cost:
- `0x7`: `15` vs `5` calls (**+10**) because 2-ary vs 4-ary.
- `0xA`: `189` vs `63` (**+126**) for the same reason.
- `0x1`, `0x2`, `0x3`: multi-call DM front-end adds the rest.

Short-message front-end only (`H_SALT` + `H_MSG`) at **64 B**:
- **`fB3`:** about `5 + 2 = 7` calls.
- **ChaCha14:** `8 + 6 = 14` calls.

## 3.2 KeyGen / Sign
- **`fB3` KeyGen:** `16,121,856` calls.
- **ChaCha14` KeyGen:** `17,825,794` calls.
- That is **~10.6% more calls** for ChaCha14.

The `fB3` spec also gives a signing figure:
- **`fB3` sign (mean, 2 MiB cache): ~138,300 calls.**

The ChaCha14 spec does **not** give an absolute sign-call count, only the claim that secret-side `ChaCha20` upgrading costs about **+3.4% sign time**. That omission is itself a spec weakness: for a fair head-to-head proposal, **ChaCha14 should publish the same style of absolute sign count that `fB3` does.**

## 3.3 SIMD / Thumb-2 / implementation feel
- **ChaCha14 kernel advantage:** extremely standard quarter-round kernel, no `PERM`, abundant existing scalar/NEON/SIMD know-how.
- **`fB3` kernel advantage:** also mature ARX code family, and the protocol uses **far fewer total calls** plus **4-ary folds**, which is a real systems advantage.

My practical read:
- If you asked “which primitive is nicer to hand-code on Thumb-2?”, ChaCha14 may win.
- If you asked “which full signature implementation is likely faster?”, **`fB3` has the much better call-count story**, especially for verify and long messages.

## 3.4 Should both be unified behind `BLINCS-0x64[F]`?
**As a research harness: yes. As the official flagship design: no.**

Why not?
Because the unified `F` abstraction quietly **forces the protocol into the ChaCha-like shape**:
- 2-ary folds,
- DM chaining,
- later-block extended collisions,
- lower-rate message absorption.

That is fine for experimentation. It is **not** a free lunch. The standalone `fB3` design is good precisely because it avoids several of those choices.

---

## 4. Bugs / sharp fixes

## 4.1 `fB3` bugs / fixes
1. **Overclaim in the verification evidence:** the provided code does verify the exact `BLAKE2s-7(m=0)` identity and the `21/22/23` active-`G` DP bounds for message-difference cases, but I do **not** see code here that directly verifies the text claim that message-free `PRF_B2s7` counter differences force **`>= 25` active `G` calls**. Either add the checker or soften the prose.
2. **Normative-spec clarity:** `H_SALT` long-message mode needs a cleaner final normative statement. Right now it is understandable, but too easy to misread across the “correction” parenthetical.
3. **Editorial glitch:** the signature-layout line still contains the visible `3 B ctr_f? Wait...` self-correction. Remove it in the candidate spec.

## 4.2 ChaCha14 bugs / fixes
1. **Biggest substantive regression:** `0x1` / `0x2` DM chaining **does reintroduce extended `K* != K` collisions** on later blocks. If you keep this design alive, do not understate that regression.
2. **Proof overreach:** invoking Black–Rogaway–Shrimpton-style ideal-DM intuition is reasonable heuristically, but the spec currently sounds more theorem-grade than the exact ChaCha projection/truncation setup justifies.
3. **Overclaim in the verification evidence:** the supplied `exact_active_g.c` / Python script do **not** visibly verify the headline ChaCha-specific claim “every nonzero trail activates at least `25` quarter-rounds, `24` free-start.” Add a dedicated ChaCha DP verifier or tone the claim down.
4. **Publish exact sign counts.** Right now the spec cherry-picks verify and keygen but not a full standalone signing total.
5. **If retained, make the `ChaCha20` secret-side hybrid the default.** There is little reason not to take that free win.
6. **If retained seriously, widen the multi-user story.** Either increase per-user public separation on the 2-ary nodes or accept that this remains inferior to `fB3`'s near-perfect public-key partitioning.

---

## 5. Decisive recommendation

## Crown this one
**Crown `BLINCS-0x64-fB3` as the official `BLINCS-0x64` candidate.**

### Exact fixes required before crowning
- Freeze `H_SALT` long-message framing in one clean normative algorithm.
- Add verification code for any still-unverified Section 5 claims (especially the `>= 25` message-free counter-difference claim).
- Clean the visible editorial typo in the signature-layout paragraph.
- Keep the current fixed-state `0x1` / fixed-key `0x2` philosophy; do **not** “unify it away” into DM chaining.

## What to do with ChaCha14
Keep **`BLINCS-0x64-ChaCha14` / `BLINCS-0x64[F]`** as a **research / alternate profile**, not the flagship:
- It has the more shocking primitive-break narrative.
- It is a good stress-test of the BLINCS framework.
- The **`ChaCha20` secret-side hybrid** is genuinely attractive.

But it should **not** be the official candidate because it pays too much for that narrative:
- reintroduced extended collisions on `0x1/0x2`,
- weaker multi-user separation,
- worse QROM cleanliness,
- far worse long-message scaling,
- and a more mode-dependent proof story.

## Final one-line judgment
**If you want the design that would most embarrass ChaCha cryptanalysts if broken, pick ChaCha14. If you want the design that is actually the best `BLINCS-0x64` submission, pick `fB3`.**
