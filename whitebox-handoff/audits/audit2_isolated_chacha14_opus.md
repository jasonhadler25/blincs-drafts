# Audit 2 (isolated): `BLINCS-0x64-ChaCha14` / `BLINCS-0x64[F]`, a hostile review

**Scope (isolation rule followed):** I read only `BLINCS_0x64_CHACHA14.md`, `exact_active_g.c`, and `/Users/jasonhadler/tmp/breakthrough-fB3/verify_phase2_arx.py`. I opened no other BLINCS or `f_B3` documents. Where the spec points to material outside these files (`0x63`, `GAME.4b`, "Oracle separations A, B, C", "Tweak 1", the `f_B3` definition), I mark the claim **UNVERIFIABLE** and do not assume it is correct.

**My independent code** is in `/Users/jasonhadler/tmp/blincs-0x64-research/audit2_work/`:

| File | Purpose |
|---|---|
| `chacha_trunc.c` | Independent word-level truncated-differential DP for ChaCha (no message). It covers all initial-difference classes and collision-shaped end conditions for every output format. |
| `qr_dp.c` | Empirical lower bounds on the maximum single-QR XOR-differential probability. |
| `checks.py` | RFC 8439 test vector; checks of the DM identity, avalanche, symmetry HDs, padding/framing injectivity, bit-field packing, bucket bounds, WOTS+C density, and FORS occupancy. |
| `claim7_counterexample.py` | Working universal WOTS+C forgery under a "99.6 % sm-ud break" of `0x9`. |
| `exact_active_g.c` (copied, re-run) | The spec's own artifact. |

To reproduce: `cc -O3 chacha_trunc.c -o ct && ./ct` (13 s), `cc -O3 qr_dp.c -o q && ./q` (31 s), `python3 checks.py`, `python3 claim7_counterexample.py`.

---

## 0. Executive summary

* **I found no practical break** of the protocol as specified, assuming 14-round ChaCha behaves like an ideal 512-bit permutation in the Davies–Meyer-style usage.
  * The domain bit-packing is collision-free.
  * The 15-byte framing is injective and prefix-free.
  * The `P_0`/`P_1`/`P_2` overlaps enable no attack.
  * The FORS occupancy figure `2^-141.77` reproduces exactly.
  * The `U = 10^15` bucket numbers reproduce exactly.
* **The document itself is not audit-grade.** Its security argument has real holes, and it overclaims in many places.
  1. **The Section 5 "verified by" claim is false.** `exact_active_g.c` contains no ChaCha14 analysis at all: it is the message-injected `f_B3`/BLAKE DP, with `PERM`, message masks, and `dp[0]=0`. `verify_phase2_arx.py` has no ChaCha14 implementation either; it only uses the constants. The 25/24 active-QR figures, the 135/225 count, and every avalanche figure are unverified in the provided artifacts. My independent DP reproduces 25 / 24 / 135 / BN = 3. It also shows that the relevant class for the `0x0–0x3` chains (simultaneous `K` and `T` differences) gives **24, not 25**.
  2. **"25 active QRs" is not a DP bound.** I measured a single ChaCha QR differential with probability **≈ 2^-1.00**: input Δ = MSB of `a` and MSB of `d`. So the active-QR method can certify at most DP ≤ 2^-25 for 14 rounds, which is nowhere near 2^-128. It also says nothing about differential-linear attacks, the method that actually reaches 7 rounds.
  3. **Section 4 claim #7 is false as stated.** I built a chain function `F'` whose output is distinguishable from uniform with advantage 255/256 ≈ 0.996, i.e. a "99.6 % sm-ud break" of `0x9`. Under `F'`, an attacker forges WOTS+C signatures on arbitrary digests **200/200** times without any secret. A "99.6 % PRF bias" on `0x8`/`0x4` can likewise leak or fix the WOTS/FORS secrets. The claim holds only for the undefined "separations A, B, C".
  4. **Section 4 claim #6 is vacuous.** `ChaChaRound^{-14}` is public and trivially computable, so an "inversion oracle" is not a failure mode; it is the normal state of affairs. Claims #1–#4 are true but tautological: they concern bytes or inputs the protocol never reads.
  5. **The "drop-in, zero protocol or proof changes" claim of `BLINCS-0x64[F]` is false.** In Salsa20, bytes 16..47 are words 4..11 = `(k3, c1, n0, n1, t0, t1, c2, k4)`. The feed-forward there covers constants and nonce/counter words, not `K`. The stated `f_B3` instantiation uses XOR feed-forward and a different `Y[16:48]` composition. Every structural argument that cites `s[4..11] ⊞ K` (Thm 3.1's description, §4 #6, §5.2, §5.3) fails to transfer.
  6. **The "standard-model" label is overstated.** Thm 2 ends in non-standard, unstudied assumptions: "extended DM second preimage" on ChaCha14 is a multi-target eTCR-type property, and Merkle–Damgård does not preserve TCR in the standard model. Thm 3.3 is a uniform-function (ROM/ITSR-style) statement. Thm 4 is explicitly an ideal-model query-counting argument. The DM citation (Black–Rogaway–Shrimpton) is for PGV block-cipher compression in the ideal-**cipher** model. It does not cover this construction: chaining value in the permutation input, message in `T`, feed-forward of the chaining value through a public 512-bit permutation. The BCK cascade paper is FOCS '96, not CRYPTO '96.
  7. **Several numeric slips:**
     * The `T`-flip avalanche after 2 rounds is **146–166 bits**, not "202–220"; that range applies to the `K` flip only.
     * The tree-mode bound "≤ 60 hops" is 63 for `M_max = 2^64` bytes.
     * KeyGen is 17,825,797 calls if the 3 `K_V` calls are counted, not 17,825,794.
     * The 67 B of "framing" in the 6,520 B signature are unspecified, which is a strong-unforgeability (SUF-CMA) malleability risk.
     * The multi-user FORS figure `2^-130.77` is unexplained; I get no `U` dependence per query.
     * The spec does not define byte order, `addr` sub-field layouts, the `P_{2,ℓ}` truncation side, or `|M|` units.

**Overall verdict: CONDITIONAL PASS for the protocol design, FAIL for the document's proof and verification claims as written.** The per-theorem table is in Section 8.

---

## 1. Primitive (Section 1)

| Check | Result |
|---|---|
| QR operation order and rotations (16, 12, 8, 7), column/diagonal index sets, constants `61707865 3320646E 79622D32 6B206574` | **Correct** (RFC 8439). My implementation reproduces the RFC 8439 §2.3.2 block test vector (`10f1e7e4d13b5915…`, 20 rounds). |
| `Y[16:48] = s[4..11] ⊞ K` | **Verified** by computation. |
| "224 additions / 224 XORs / 224 rotations" | Correct for the permutation (56 QR × 4). The feed-forward adds 16 more additions (8 if only `Y[4..11]` is computed), so the cost metric understates by 3.6–7 %. Verify becomes 644 × 240 = 154,560 if all are counted. |
| "Literal unmodified RFC 8439 ChaCha14" | **Wording overclaim.** RFC 8439 specifies only 20 rounds, and changing the round count is a modification. Mainstream libraries such as libsodium do not expose 14 rounds. `T` is used as 4 raw words, not as the RFC 32-bit counter + 96-bit nonce API. With some library conventions (Bernstein's original 64-bit counter + 64-bit nonce), a naive mapping of `(ctr, N)` could misplace the domain nibble. The spec must say "raw words `v[12..15] = T` in little-endian; `dom` = bits 28..31 of `v[15]`". |
| Unified `[F]`: ChaCha20 drop-in | Fine: same layout, more rounds. |
| Unified `[F]`: Salsa20 drop-in | **FALSE.** The Salsa20 layout is `x0=c0, x1..4=k0..3, x5=c1, x6,7=nonce, x8,9=ctr, x10=c2, x11..14=k4..7, x15=c3`. So `Y[16:48] = (s4+k3, s5+c1, s6+n0, s7+n1, s8+t0, s9+t1, s10+c2, s11+k4)`. Only 64 of the 256 `K` bits are fed forward into the read slice. The `0x5`/`0x9` value `Y[16:32]` would contain only `x[3]` from the secret, and the `T`-locked words appear in the output. Every structural claim stated in terms of `s[4..11] ⊞ K` breaks. |
| Unified `[F]`: `f_B3` drop-in | **Not a drop-in.** The spec itself defines XOR feed-forward and a different output composition (`Y_lo` 32 B from the folded state, `Y_hi = s[8..15] ⊕ K`). The protocol's `Y[16:32] ⊕ Y[32:48]` then mixes `Y_lo[4..7]` with `Y_hi[0..3]`, which is a different function with different coupling. |
| Unified `[F]`: `BLAKE2s-10(m=0)` | Undefined interface. |
| "ChaCha20 on secret domains: 0 Verify calls, 0 B, +3.4 % Sign" | 0 Verify calls and 0 B are correct: the verifier never touches `0x0, 0x4, 0x8, 0xD–0xF`. For Sign I estimate **+2.5 %** if the 2^16 top HT layer is recomputed each time (PRF share 5.9 % of ~17.97 M calls) and **+3.0 %** if it is cached. +3.4 % is in the right range but not reproducible from the stated data. |

---

## 2. Bit-packing and domain disjointness (Section 2.2), attack item 1

### 2.1 Field overlap and range (`checks.py` §9)

I modeled every `T` layout as `(lo, width)` fields and checked for pairwise overlap and for overflow past bit 127:

| Dom | Fields (bit ranges) | Disjoint | Unused bits | Minimal address encoding fits? |
|---|---|---|---|---|
| `0x4` | dom 124–127, `J` 12–42, `tr` 8–11, `lf>>2` 0–7 | ✓ | 81 | `J` < 2^31 ✓ |
| `0x8` | dom, `l` 35–36, `gi` 4–34, `c>>2` 0–3 | ✓ | 87 | `gi` < 2^31 ✓ |
| `0x5` | dom, addr45 79–123, `P_hi64` 0–63 | ✓ | 15 (64–78) | `J`31 + tree4 + leaf10 = 45 ✓ (tight) |
| `0x9` | dom, addr41 83–123, `P_hi64` 0–63 | ✓ | 19 | layer2 + gi31 + chain6 + step2 = 41 ✓ (tight) |
| `0xC` | dom, addr33 91–123, `P_hi91` 0–90 | ✓ | 0 | layer2 + gi31 = 33 ✓ (tight) |
| `0x6` | dom, addr48 76–123, `P_{2,76}` 0–75 | ✓ | 0 | `J`31 + tree4 + height4 + idx9 = 48 ✓ (tight) |
| `0xB` | dom, addr45 79–123, `P_{2,79}` | ✓ | 0 | layer2 + ≤ 32-bit node id ≤ 34 ✓ |
| `0xA` | dom, addr39 85–123, `P_{2,85}` | ✓ | 0 | layer2 + gi31 + node6 = 39 ✓ (tight) |
| `0x7` | dom, addr35 89–123, `P_{2,89}` | ✓ | 0 | `J`31 + node4 = 35 ✓ (tight) |
| `0x0–0x3` | dom, type/step/blk 120–123, data 0–119 | ✓ | 0 | type ∈ {0, 1}, blk_i ∈ {0, 1, 2}, step ∈ {0..4} ✓ |

All 16 `dom` values are distinct and sit in bits 124–127, so cross-domain input sets are disjoint. **PASS.**

**Gaps, with fixes:**

* **(G1) No canonical address sub-layout is given.** I had to infer `J ‖ tree ‖ height ‖ idx`, and so on. Six of the ten address fields are exactly tight for the minimal encoding. A careless encoding (one extra bit, a 1-based height, a 5-bit height field) overflows silently into `dom`, or for `0x6` into `P_{2,76}`. The 0 unused bits on `0x6/7/A/B/C` leave no slack.
  *Fix:* specify every sub-field with an explicit bit position, and require range assertions in the reference code.
* **(G2) Bit-to-byte mapping is unspecified.** The spec does not say which bits of the 128-bit integer `T` go to which byte or word, how a 15-byte `blk_120` maps into bits 0..119, or how `le64(|M|)` sits inside a 120-bit field.
  *Fix:* state "T is serialized little-endian into `v[12..15]`; `blk_120` occupies bytes 0..14."
* **(G3) Truncation side is unspecified.** `P_{2,ℓ}` = "`pk_seed[0:⌈ℓ/8⌉]` truncated to ℓ b" does not say whether the low or high bits are kept. Likewise `P_hi91` = "`pk_seed[12:24]` truncated to 91 b".
* **(G4) `|M|` units are unspecified.** The `le64(|M|)` field does not say bytes or bits; with bits, `|M| < 2^61` B.

### 2.2 15-byte padding and framing for `0x0` and `0x2` (`checks.py` §8)

| `|M|` | `H_SALT` calls (`opt_rand ‖ M` + length block) | `H_MSG` calls | Spec formula `⌈|M|/15⌉+1` |
|---|---|---|---|
| 0 | 4 | 1 | 1 ✓ |
| 14 | 5 | 2 | 2 ✓ |
| 15 | 5 | 2 | 2 ✓ |
| 16 | 5 | 3 | 3 ✓ |
| 30 | 6 | 3 | 3 ✓ |
| 32 | 6 | 4 | 4 ✓ |
| 64 | 8 | 6 | 6 ✓ |

**Can two distinct messages pad to the same blocks? Yes for the data blocks, no for the full encoding.**

* Zero-padding is not injective on its own. `M = A^14` and `M' = A^14 ‖ 00` produce **identical** data blocks and therefore identical chaining values `cv_1`, in both `H_SALT` and `H_MSG`.
* Injectivity comes **only** from the final `type=1, le64(|M|)` block (MD-strengthening). I enumerated every `{00,01}`-message up to 16 bytes plus random samples up to 20 bytes: 143,011 messages, zero encoding collisions. Every encoding has the shape `type0* type1`, so the code is **prefix-free**.
* `type=0` vs `type=1` cannot be confused: they are different `T` nibbles.
* Consequence for Thm 2.2: a pair `M, M‖00` collides on `cv_1` for free. The only remaining difference is `T` at the final call under the **same key**. The extraction then produces a same-key, different-`T` output collision, not a "second preimage at the last differing data block".

**Gap (G5):** for `0x2`, the spec says "absorb 15-byte chunks" with **no padding rule**. Only `0x0` says "last zero-padded". It must be stated for `0x2` as well.

**Gap (G6):** neither `0x0` nor `0x2` requires the length field's upper 56 bits to be zero, or requires `type ∈ {0, 1}` at verification. This matters only for interoperability: the verifier constructs these values, so nothing adversarial enters. **PASS.**

### 2.3 `0x1 K_V` and `0x3 H_SUBSET` byte counts

* `K_V`: `pk_seed ‖ root` = 24 + 16 = 40 B, split as blocks of 15 / 15 / 10 (+ 5 zero bytes). Fixed length, so the encoding is injective. ✓
* `H_SUBSET`: `R ‖ μ` = 64 B. Steps 0..3 absorb 15 + 15 + 15 + 15 = 60 B (`R[0:15]`, `R[15:30]`, `R[30:32] ‖ μ[0:13]`, `μ[13:28]`). Step 4 absorbs `μ[28:32] ‖ le32(ctr_f)` = 8 B + 7 zero bytes. ✓ 5 calls; 1 call per grinding trial after caching `cv_4` ✓.
* The `H_const` string is exactly 32 bytes ✓.

---

## 3. `pk_seed` slice overlaps on `0x6, 0x7, 0xA, 0xB` (attack item 2)

Layout:

* `P_0 = pk[0:16]` and `P_1 = pk[8:24]` overlap in bytes 8..15.
* `P_{2,ℓ} ⊂ pk[0:12] ⊂ P_0` for every ℓ ≤ 89.
* So **every raw `pk_seed` bit in `T` on the 2-ary domains is also one of the `P_0` mask bits.**

### 3.1 Single user: the masking is cosmetic

On public-key domains, `P_0` and `P_1` are public. `(L, R) ↦ (L ⊕ P_0, R ⊕ P_1)` is therefore a public bijection on the attacker's 256-bit input space.

* For any target the attacker wants to hit with key `K*`, they submit `L* = K*_lo ⊕ P_0` and `R* = K*_hi ⊕ P_1`.
* So the masking adds **zero** one-wayness or TCR security beyond what `ChaCha14(·, T)` already provides.
* Equally, it cannot hurt: any "structured" key that overlap creates, such as `v[4] = v[12]` when `L[0] = 0` and the low-bits truncation is used, is a key the attacker could have chosen anyway.

**No attack exists via the overlap.**

### 3.2 `L == R`

`K = (L ⊕ P_0) ‖ (L ⊕ P_1)`, so `K_lo ⊕ K_hi = P_0 ⊕ P_1 = (pk[0:8]⊕pk[8:16]) ‖ (pk[8:16]⊕pk[16:24])`.

* This is a per-user constant with no algebraic meaning for ChaCha.
* State rows 1 and 2 become equal only if `P_0 = P_1`, i.e. `pk_seed = A‖A‖A` for an 8-byte `A`. That has probability 2^-128 for honest keys.
* Even then, no ChaCha weakness is known for `row1 = row2`: the column QR is not symmetric in `b, c`.

**No attack.**

### 3.3 Multi-user consequence (important for Thm 4)

Because the masks are public bijections, **two users with the same 76-bit `P_{2,76}` and the same address compute the same keyed function up to a public XOR-shift of the input.**

* One ideal query `(K*, T*)` therefore tests the targets of **all** users in that `T`-bucket.
* The `P_0`/`P_1` masks give **no** user separation. The *only* user-separating material on `0x6` is the 76 raw bits in `T`.
* The spec handles this correctly in Thm 4. It should also say explicitly that `P_0`/`P_1` masking contributes 0 bits of multi-user separation, so it could be deleted (or kept only as defense-in-depth).

### 3.4 Chosen-relation and malicious users

An adversary registering its own keys could cheaply match a victim's `P_{2,76}`: about 2^26 work against 2^50 users by birthday. That gains nothing, because the adversary could simulate its own keys anyway. Forging for the victim still requires a TCR break at the victim's targets. **PASS.**

---

## 4. Davies–Meyer-style chaining on `0x0–0x3` (attack item 3)

### 4.1 This is not BRS Davies–Meyer: mis-citation and model gap

Black–Rogaway–Shrimpton (CRYPTO 2002) treat PGV compression functions `E_m(h) ⊕ h` in the **ideal-cipher** model. There the chaining value is the *plaintext* and the message is the *key*.

BLINCS instead computes `cv' = π(c ‖ cv ‖ T)[4..11] ⊞ cv`:

* the chaining value goes into the **permutation input**, in the key words;
* the message goes into `T`;
* the feed-forward is modular;
* `π` is a public 512-bit permutation whose inverse is free.

Viewed as a block cipher `E_cv(T)`, this is the PGV form `E_h(m) ⊕ h`. For a genuine block cipher that form has trivial free-start inversions (`m = E_h^{-1}(y ⊕ h)`). It survives here only because `π` is **wider** than the input: 136 bits of every input are fixed (128 constant bits plus the 8 `dom`/`type` bits).

My ideal-permutation sketch, which the spec should replace its citation with:

* **Backward queries.** `π^{-1}(z)` lands on a valid input with probability 2^-136.
* **Forward queries.** Outputs are uniform 256-bit values.
* **Bounds.** Collision ≈ q²/2^257 and single-call preimage ≈ q/2^256, plus q/2^136-type terms for backward queries, which are negligible at 128-bit security.
* **DM fixed points** (`s[4..11] = 0`) exist and cost ≈ 2^136 classical: invert a `z` with `z[4..11] = 0` and wait for valid constants plus the tag. They give a random, uncontrollable `(cv, B)`, so they are useless for expandable messages from a fixed IV.
* **Stam-type bound.** It does not bite: `(n − m)/2 = (512 − 120)/2 = 196` bits ≥ 128.

**Verdict: the security claim is plausible but unproven in the document, and it is mis-cited.**

### 4.2 `0x0 H_SALT`

* **Injectivity and prefix-freeness:** ✓ (§2.2). Distinct `(opt_rand, M)` give distinct encodings, and no encoding is a prefix of another (`type0*type1`).
* **`type=0` vs `type=1`:** ✓ disjoint.
* **Multi-user `K_salt`:** each user has an independent 256-bit `K_salt`, so the mu-PRF over `U` keys is fine (`t·U/2^256`). Quantum multi-target Grover on intermediate keys `cv_3` (known `M` blocks follow, so a guess is checkable against the public `R`) costs about `sqrt(2^256/(U q_s))` ≈ 2^88. Recovering an ephemeral `cv_j` or even `K_salt` does **not** enable forgery: `R` is public anyway, and only its unpredictability *before* signing matters. **Not critical.**
* **`L_max` growth:**
  * The hybrid term `L_max · Adv^{mu-PRF}` degrades linearly. For `|M| ≤ 2^64` B, `L_max ≈ 2^60`, which costs 60 bits of tightness.
  * The term `binom(q_s L_max, 2)/2^256` is wrong in the multi-user setting. With `U·q_s·L_max = 2^{50+30+60}` it exceeds 1.
  * Both terms should be expressed in **σ = total blocks actually processed**, as in BCK-style bounds. With σ ≤ 2^100 realistic, σ²/2^257 ≤ 2^-57; with σ ≤ 2^80, 2^-97. **Gap (G7).**
* **Citation:** the cascade paper (Bellare–Canetti–Krawczyk, "Pseudorandom functions revisited: the cascade construction and its concrete security") is **FOCS 1996**. CRYPTO 1996 BCK is the NMAC/HMAC paper. **(G8)**
* **Tree-mode alternative:** unspecified (level keying, domain separation, padding). The claim "`⌈log₂(M_max/15)⌉ + 2 ≤ 60`" gives **63** for `M_max = 2^64` and holds only for `M_max ≤ 2^61` B. **(G9)**

### 4.3 `0x1 K_V`

The input is fixed-length, the block index sits in `T`, and the IV `H_const` is fixed. The extraction in Thm 2.1 is deterministic and factor-1 ✓.

* At block 0 the key is fixed and only 2^120 inputs exist, so a 256-bit output collision *within* block 0 most likely does not exist (≈ 2^{239−256} expected pairs).
* Multi-user second preimage against any of `U` keys: `U·q/2^256`, so 2^206 classical and ≈ 2^103 quantum. **PASS.**

### 4.4 `0x2 H_MSG`: fixed IV, or extended second preimage?

After Tweak 1 forces `R* = R_i`, the IV `R_i ⊕ K_v` is **fixed and known**. But it was chosen at random *after* the adversary committed to `M_i`. The game is therefore enhanced-TCR-like for the iterated hash with a randomized IV.

* At block 0 the extraction gives a same-key collision (fixed IV).
* At block `j ≥ 1` the honest `cv_j` is pseudo-random. The forged `cv*_j` can be anything the adversary reaches, so this is an **"extended DM second preimage"**.
  * It is a *multi-target* notion: any of the `q_s · L` honest `(cv_j, B_j)` pairs can be hit.
  * It is *not* a standard, studied assumption on ChaCha14.
  * In the standard model, MD with a randomized IV does **not** preserve TCR (Bellare–Rogaway CRYPTO '97 counterexamples). So the "single-call standard-model" framing is an overclaim. **(G10)**
* **Simple fix:** reduce Thm 2.2 to plain **collision resistance** of the compression function. That is the standard MD theorem, factor 1, and it costs only "128-bit classical, ~2^85 BHT quantum", which is still ≥ NIST category 1. The eTCR/ideal-permutation argument can then be stated separately as a bonus.
* **Statement error in Thm 2.2:**
  * For `|M*| = |M_i|`, the collision may fire at the **final length block**: same `T`, different chaining keys. It does not necessarily fire "at the last differing data block".
  * For `|M*| ≠ |M_i|`, it may be a **same-key, different-`T`** collision (e.g. `M`, `M‖00`, §2.2).
  * Both cases are fine under ideal-permutation modeling, but the theorem text is imprecise. **(G11)**
* **The SUF-CMA branch is missing from the case split:** `(R*, M*) = (R_i, M_i)` with identical `0x3` input but different FORS/WOTS/HT material. It reduces to Thm 3.2, but should be listed. **(G12)**

### 4.5 `0x3 H_SUBSET`

* Byte counts ✓ (§2.3). Every input binds `K_v`, `R`, and `μ`.
* The grinding counter is 4 B in the signature (`le32(ctr_f)`) but used as an 8-bit grind. It is fully hashed, so it is not malleable.
* I reproduced **`2^-141.77`** exactly:

  > per-query single-user forgery probability = Σ_r Poisson(λ = 10^9/2^31, r) · (1 − (1 − 2^-10)^r)^16 = **2^-133.77**, times 2^-8 grinding = **2^-141.77**.
* The multi-user figure **`2^-130.77` is unexplained.** Each `0x3` query is user-specific through `cv_0 = K_v`, so the per-query probability does not depend on `U`. The quoted 11-bit loss is either a different model or an error. It errs on the conservative side. **(G13)**

---

## 5. Theorems 1–4 (attack item 4)

### Theorem 1 (secret-key PRF)

Hops 0a and 0b are fine. The `H_SALT` cascade hops are fine structurally.

**Issues:**

* (a) single-user only; no `U` dimension (`K_salt`, `S`, `master_seed`);
* (b) the length of `master_seed` is never stated (must be ≥ 256 bits);
* (c) the σ-vs-`q_s L_max` issue (G7);
* (d) the citation (G8).

`pk_seed = ChaCha14(master_seed, 0xF…)[0:24]` is a public 192-bit fingerprint of `master_seed`. Multi-target Grover over `U` users gives ≈ 2^103 quantum, which is acceptable if `master_seed` has 256 bits.

**CONDITIONAL PASS.**

### Theorem 2.1 (`K_V`)

The deterministic backward walk is correct, and block types are aligned.

**PASS** under the (non-standard but natural) assumption "ChaCha14-DM is second-preimage resistant at 256 bits".

### Theorem 2.2 (`H_MSG`)

The extraction is correct, but:

* the claimed "single-call standard-model" assumption is really a multi-target eTCR / extended second-preimage assumption (G10);
* the case analysis is imprecise (G11);
* the SUF branch is missing (G12).

**CONDITIONAL PASS.**

### Theorem 3.1 / 3.2 (`sm-ow`, fixed-`T` second preimage)

The generic levels are correct for `n = 128`: 2^128 classical and ≈ 2^64 Grover, the same as SPHINCS+-128.

* The WOTS+C argument holds: with a fixed checksum sum, componentwise domination forces digest equality, so a forgery needs an exact 128-bit digest second preimage on `0xC`. The density `2^-9.696` is reproduced exactly (Σ = 72 ⇔ Σ = 120).
* "T 100 % fixed" is correct *given* Thm 2.1 locks `pk_seed` and given canonical addresses (G1).
* `GAME.4b` and "ZERO sm-ud / sm-ow-open" are not defined in the document. **UNVERIFIABLE.**

**CONDITIONAL PASS.**

### Theorem 3.3 (`H_SUBSET`)

"Exact-rational empirical-density dichotomy" and `Pr_unif[ρ_emp > 2^-118] ≤ 2^-134.73` are not defined here. The statement is about a *uniform* function, so it is a ROM/ITSR-style statement, not a standard-model reduction to a property of ChaCha14.

**FAIL (as a standard-model claim; UNVERIFIABLE as stated).**

### Theorem 4 (multi-user buckets)

**Numbers reproduce exactly** (`checks.py` §10):

| ℓ | Pr[M_max≥2] | ≥3 | ≥4 | ≥5 | ≥6 | ≥7 | ≥8 |
|---|---|---|---|---|---|---|---|
| 76 | 2^+22.7 | 2^-5.1 | 2^-33.3 | 2^-61.8 | 2^-90.5 | **2^-119.5** | **2^-148.7** |
| 79 | 2^+19.7 | 2^-11.1 | 2^-42.3 | 2^-73.8 | 2^-105.5 | **2^-137.5** | 2^-169.7 |
| 85 | 2^+13.7 | 2^-23.1 | 2^-60.3 | … | 2^-135.5 | 2^-173.5 | |
| 89 | 2^+9.7 | 2^-31.1 | 2^-72.3 | … | 2^-155.5 | | |

For the disjoint domains: 187-bit pairs 2^-88.3 and 192-bit pairs 2^-93.3 ✓.

**Observations:**

* About 2^22.7 user pairs **will** share `P_{2,76}`. Buckets of 3 occur with probability about 1/34, and in practice `M_max ≤ 4` (failure 2^-33).
* The 7-user bound is a deliberately loose, conservative envelope. "Exact loss" should read "upper bound on loss".
* The reasoning (§3.3: masks give no separation, so per query ≤ `M_max` targets) is **correct**.
* It is an **ideal-model query-counting** argument, not standard-model.

**QROM and quantum:** the spec says nothing. With `M` targets per `T`, Grover-type second preimage costs about `sqrt(2^128/M)`. That is a **1.4-bit** loss for `M = 7`, giving ≈ 2^62.6, versus 2^64 single-target. QROM success bounds take the form `O(q²·M_max/2^128)`. This should be stated, because the scheme is marketed as post-quantum. **(G14)**

**CONDITIONAL PASS.**

### Known ChaCha14-as-hash weaknesses (chosen-key, related-key, slide, rebound, rotational, fixed points)

To my knowledge, no published attack threatens 14-round ChaCha in this usage. That is partly because **this usage has barely been studied**. All the 7–7.5-round results the spec cites are *secret-key keystream* attacks (differential-linear, PNB). The hash domains are a **known/chosen-key, permutation-level** setting. There, inside-out, boomerang, and rebound techniques typically cover far more rounds.

The closest studied analog is the BLAKE-256 / BLAKE2s core: the same G with rotations (16, 12, 8, 7), but with message injection. Published compression-function and keyed-permutation distinguishers there reach well beyond 7 single rounds, though at complexities far above 2^128. I am citing that literature from memory (e.g. Aumasson et al. FSE '10, Biryukov–Nikolić–Roy FSE '11, Guo et al. CT-RSA '14) and could not verify exact figures offline.

| Property | Finding |
|---|---|
| **Slide** | ChaCha has **no round constants**: the permutation is `D^7` for one fixed double-round `D`. Slide pairs need `D(x)` to also carry the constant row (2^-128) and the right `T`. The feed-forward destroys the output relation. Not exploitable, but a structural property the spec should acknowledge. |
| **Rotational / column-shift** | `π` commutes with column shifts and is rotation-covariant up to carries. The constants break both: min column-shift HD 40/128 and min rotation HD 52/128, both reproduced. |
| **Salsa20-core MSB invariance** | Flipping every word's MSB gives identical Salsa20-core outputs (Hernandez-Castro et al. 2008). This does **not** transfer to ChaCha, because ChaCha rotates *after* the XOR. I measured 0/200 collisions; Salsa20 gives 200/200. It cannot be applied to Salsa20 inside BLINCS anyway, since the constants are fixed. |
| **Fixed points** | About 2^136 work, uncontrolled (§4.1). Irrelevant. |
| **Rebound / inside-out** | No result known to me at 14 rounds. My truncated DP (§7) gives ≥ 12 active QRs per 7-round half, but with per-QR probability up to 2^-1 that gives no quantitative barrier. **Not ruled out by anything in the document.** |

---

## 6. Section 4: attacking the 7 "catastrophic failure immunity" claims (attack item 5)

| # | Claim | Verdict | Reason |
|---|---|---|---|
| 1 | Bytes 0..15 and 48..63 destroyed on public domains ⇒ Δ = 0 | **PASS (tautological)** | No public domain reads them. True for any primitive; it says nothing about ChaCha14 strength. |
| 2 | 75 % destroyed on `0x5, 0x9, 0xC` ⇒ Δ = 0 | **PASS (tautological)** | They read only `Y[16:32]`. |
| 3 | Corruption on never-used nonces (`type ∈ {2..15}`, unused ranges) ⇒ Δ = 0 | **PASS (tautological)** | The verifier never evaluates them. This requires canonical address encoding and range checks (G1), otherwise "unused" is ill-defined. On `0x5..0xC` the "ranges" are partly `pk_seed` bits. |
| 4 | 57 ignored `0x3` bits destroyed ⇒ Δ = 0 | **PASS (tautological)** | 256 − 199 = 57 ✓. |
| 5 | `T* ≠ T` collisions cannot fire on `0x5–0xC` | **CONDITIONAL PASS** | Every verification call at position `p` is compared with the honest value at the *same* `p`, i.e. the same `T`. But "T locked" also needs `pk_seed` locked, which rests on Thm 2.1 (256-bit DM second preimage on `0x1`), and needs a unique address-to-`T` encoding (G1). The immunity is therefore not unconditional. |
| 6 | Full inversion oracle for `ChaChaRound^{-14}` ⇒ still unbroken | **FAIL (vacuous)** | `π^{-1}` is public and trivially computable, so it always exists. In the ideal-permutation model it is part of the model. Calling this "catastrophic failure immunity" is meaningless. A meaningful version would be: "an oracle inverting the *function* `(K, T) ↦ Y[16:32]`" (which breaks everything), or "π is not ideal". |
| 7 | 99.6 % `sm-ud` break on `0x9`, 1-query `sm-tcr` break, 99.6 % PRF bias on `0x4`/`0x8` ⇒ still ~120–128-bit secure | **FAIL as stated** | See below. |

### Breaking claim #7: concrete counterexamples

**(a) `sm-ud` on `0x9`.** Let `F'(x) = F(x)` if `x[0] = 0`, else `F'(x) = CONST` with `CONST[0] ≠ 0`.

* `F'(U)` equals `CONST` with probability 255/256 ≈ **0.996**, so the sm-ud distinguishing advantage is about 0.996.
* Every honest chain collapses to `CONST`. A forger outputs, for any digest `d*`, random 16-byte values with a nonzero first byte at positions `d*_i < 3`, and `CONST` at positions `d*_i = 3`. All verifier chains end at `CONST`, which equals the honest WOTS public key.
* `claim7_counterexample.py` runs a real ChaCha14 `0x9` chain with `T` exactly as in Section 2.2 and WOTS+C digits with Σ = 72. The **universal forgery succeeded in 200/200 trials, using no secret material.**

**(b) PRF bias on `0x8`/`0x4`.** A "PRF" whose output equals a fixed public value, or the key `S`, on 99.6 % of inputs has PRF advantage ≥ 0.996.

* WOTS signatures reveal chain values at digit 0, which equal the `0x8` output itself.
* FORS signatures reveal `0x4` outputs (`sk_leaf`) directly.
* Either leaks or fixes the secrets, giving a total break.

**(c) `sm-tcr`.** A "1-query sm-tcr break" in the usual sense (a random target is given, and a second preimage is found with 1 query) immediately forges FORS/HT authentication paths. Only a *specific* planted pair such as `0^b ↔ 1^b`, which honest inputs hit with probability 2^-128, is harmless.

**Conclusion.** #7 can be true only for the particular, undefined "oracle separations A, B, C", which must preserve the other properties the proof uses. The claim must be rewritten as "there exist oracles O_A, O_B, O_C, defined as …, relative to which …", with the definitions included.

---

## 7. Section 5: the 14-round ARX claims (attack item 6)

### 7.1 Is the claimed artifact real?

`exact_active_g.c` builds `feas_mask[dmx*2+dmy]` from **message-word** differences. It walks the BLAKE `PERM` message schedule, fixes the initial *state* difference to zero (`dp[0]=0`), and enumerates `msg_mask` only.

Re-run output: `min_any = 21` for 7 "rounds" of `f_B3`. ChaCha has no message, so this code computes **nothing** about ChaCha14. Specifically:

* no ChaCha14 initial-state classes;
* no 65,535-difference sweep;
* no figure of 25 or 24.

`verify_phase2_arx.py` contains no ChaCha14 round function. It checks only the final-round wiring graph (§5.2), the constant HDs, and bucket arithmetic.

**The statement "Every structural theorem below is verified by …" is false for §5.1 and the avalanche numbers in §5.3. (G15)**

### 7.2 Independent DP (`chacha_trunc.c`)

The model is word-level XOR-difference activity. For each of the 8 operations `x = y ⊕/⊞ z`, the pattern "exactly one of {y, z, x} nonzero" is forbidden. A QR counts as active iff its input pattern is nonzero. This is a sound lower-bound model.

* **QR transitions:** 135/225 nonzero→nonzero transitions are feasible, and the word branch number is **3** ✓ (matches the spec).
* **Minimum active QRs after r single rounds** (the doc quotes only K-only and T-only):

| Initial Δ class | r = 1 | 2 | 3 | 4 | 5 | 6 | **7** | 8 | 9 | 10 | 11 | 12 | 13 | **14** |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| K-only (`w4..11`): `0x5, 0x6, 0x7, 0x9, 0xA, 0xB, 0xC` | 1 | 3 | 5 | 7 | 8 | 10 | **12** | 14 | 16 | 17 | 19 | 21 | 23 | **25** |
| T-only (`w12..15`): `0x4, 0x8` | 1 | 3 | 6 | 8 | 9 | 10 | **12** | 14 | 16 | 18 | 19 | 21 | 23 | **25** |
| **K + T (`w4..15`): `0x0–0x3` chains, Thm 2 block j ≥ 1** | 1 | 2 | 4 | 6 | 8 | 10 | **11** | 13 | 15 | 17 | 19 | 20 | 22 | **24** |
| Free-start (all 16 words) | 1 | 2 | 4 | 6 | 8 | 10 | 11 | 13 | 15 | 17 | 19 | 20 | 22 | **24** |

I also imposed collision-shaped end conditions with DM feed-forward activity: `ΔY_j` is free when both `ΔK_j` and `Δs_j` are nonzero.

| Output format | Domains | K-only | K+T / free |
|---|---|---|---|
| fold-128 | `0x6/7/A/B` | 25 | 24 |
| lo-128 | `0x5/9/C` | 25 | 24 |
| DM-256 | `0x0–0x3` | 25 | 24 |

* **The numbers 25 / 24 / 12 reproduce.** The DM-chaining domains `0x0–0x3`, where Thm 2's extended second preimage has both `ΔK ≠ 0` and `ΔT ≠ 0`, are bounded by **24**, not 25. **(G16, minor)**
* **"The 21-year ChaCha record" (12 at 7 rounds) is meaningless.** It is a property of a truncated model, not an attack record.
* **The comparison "25 vs `f_B3`'s 21" is between different difference models** (state vs message differences) and should be dropped.

### 7.3 Active QRs do not yield a DP bound

I estimated the maximum single-QR differential probability empirically (`qr_dp.c`, 2^16 samples per input difference):

* Best 1-bit input difference: `Δc = 2^31`, probability ≈ **2^-1.98**.
* Best 2-bit input difference: `Δa = Δd = 2^31` → `Δ = (80000000, 00004000, 00000080, 00000080)`, probability ≈ **2^-1.00**.

  The mechanism: `a += b` passes the MSB, then `d ^= a` *cancels*, leaving a single non-MSB carry. This has exact probability 1/2.

Therefore `max_Δ DP(QR) ≥ 2^-1`. The tightest bound the active-QR method can give is DP ≤ p_max^25 with p_max ≥ 1/2, which is **≥ 2^-25**.

The "exact 25-active-QR DP bound" therefore proves **no** meaningful differential bound for 14 rounds. That does not mean a 2^-25 trail exists; real 14-round trails are surely far worse. It means the document has not established a bound.

Beyond that, the method addresses neither:

* differential-linear attacks, the technique behind every 7-round ChaCha result the spec cites;
* nor boomerang / rebound attacks in the known-key setting.

**FAIL (overclaim).** *Fix:* either use a bit-level MILP/SAT search for the best 14-round differential and linear trails (and differential-linear for the PRF domains), or drop "DP bound" and present 25/24 as a heuristic.

### 7.4 Connected 4-cycle coupling (§5.2)

The wiring is **verified**: `y[0] = Y4 ⊕ Y8` ↔ (QR3, QR2), `y[1]` ↔ (QR0, QR3), `y[2]` ↔ (QR1, QR0), `y[3]` ↔ (QR2, QR1). The graph is a single 4-cycle, and 384 of 512 final bits are hidden.

This is a **qualitative** statement with no attached security bound.

* "You cannot decompose Round 14 backwards into two independent 2-QR subproblems" is true for the last round only. An attacker who guesses or fixes 128 bits of the hidden state can still peel rounds.
* In the hash domains `K` and `T` are public, so the feed-forward hides nothing. All of the hiding comes from truncation and the XOR fold.

**PASS (fact) / overclaim (significance).**

### 7.5 Modular DM feed-forward "ideal-permutation security"

* That the feed-forward prevents inversion through `π^{-1}` is **correct**: backward queries hit valid inputs with probability 2^-136 to 2^-384 depending on the domain (§4.1).
* But it is a proof sketch the document never writes. It is mis-attributed to BRS, and it holds only for ChaCha's layout, not Salsa20's.

**CONDITIONAL PASS.**

### 7.6 Avalanche (`checks.py` §4 plus the per-bit sweep)

Hamming distance of the permutation state after a 1-bit flip, 2,000 samples per row:

| Flip | r = 1 | r = 2 (mean, min..max) | per-bit means at r = 2 | all 16 words differ by r = 2 |
|---|---|---|---|---|
| `v[4]` (K) | 38.1 | 216.9 (158..280) | **204.9..226.2** | 100 % |
| `v[12]` (T) | 21.0 | 161.0 (101..242) | **146.0..165.6** | 100 % |

* "16/16 words by round 2" ✓ for both flips.
* "202–220 bits after one double-round" ✓ only for the **K** flip. For the **T** flip it is wrong: about 146–166 bits. Full saturation (≈ 256) arrives at round 3. **(G17)**
* "12 post-saturation rounds = 48 QRs" ✓ arithmetically (with the T flip, call it 11 rounds = 44 QRs).
* Carry depth 56 ✓.

### 7.7 Symmetry breaking

The constant HDs are reproduced: min column-shift HD 40/128 and min rotation HD 52/128. **PASS.** These HDs are a proxy only. The real reason these symmetries cannot be exploited is that row 0 is fixed and the attacker cannot set it.

### 7.8 "Direct shock to 21 years of ChaCha cryptanalysis"

**FAIL (rhetorical overclaim).** The listed attacks target the secret-key, chosen-nonce keystream setting. That setting is relevant only to `0x4, 0x8, 0xD–0xF, 0x0`. Even for those, 14 vs 7 rounds is a good margin: a 2× round margin is less than ChaCha20's 2.86×, but reasonable.

The public domains need *known/chosen-key* collision, second-preimage, and one-wayness resistance of the DM-style construction. The keystream literature does not measure those properties at all. Forging BLINCS requires breaking such a hash-mode property, not "distinguishing ChaCha14 in its keystream setting".

---

## 8. Verdict table

| Item | Verdict | Key reason |
|---|---|---|
| §1 ChaCha14 definition | **PASS** | Matches RFC 8439 structure (test vector reproduced); "unmodified RFC 8439" is a wording overclaim. |
| §1 Unified `BLINCS-0x64[F]` drop-in (Salsa20, `f_B3`, BLAKE2s-10) | **FAIL** | Salsa20 `Y[16:48]` feeds forward constants and nonce words, not `K`; `f_B3` uses a different, XOR-based output composition; BLAKE2s-10 is undefined. Only ChaCha20 is a true drop-in. |
| §1 ChaCha20 hybrid on secret domains | **PASS** | 0 Verify, 0 B; Sign overhead ≈ 2.5–3.0 % by my count (spec says 3.4 %). |
| §2.1 parameters and sizes | **CONDITIONAL PASS** | 6,453 B of components + **67 B unspecified framing** (SUF-CMA risk); FORS 2^-141.77 ✓; multi-user 2^-130.77 unexplained; KeyGen +3 calls. |
| §2.2 domain bit-packing | **PASS** (disjointness) / **CONDITIONAL** (spec precision) | No overlaps or overflow with minimal encodings; but no sub-field layout, byte order, truncation side, or units (G1–G4). |
| §2.3 DM framing `0x0–0x3` | **CONDITIONAL PASS** | Injective and prefix-free; byte counts ✓; `0x2` padding unspecified (G5); BRS mis-citation; ideal-permutation proof missing. |
| §2.4 cost counts | **PASS** | 644 / 642 calls ✓; 144,256 / 143,808 additions ✓ (excluding feed-forward additions). |
| Thm 1 | **CONDITIONAL PASS** | Correct structure; single-user only; σ-based bound needed; FOCS '96 citation; `master_seed` length unspecified; tree mode unspecified and "≤ 60" wrong. |
| Thm 2.1 (`K_V`) | **PASS** | Deterministic factor-1 extraction; non-standard but natural assumption. |
| Thm 2.2 (`H_MSG`) | **CONDITIONAL PASS** | Assumption is multi-target eTCR / extended second preimage, not a standard single-call one; case analysis imprecise; SUF branch missing. Fix: reduce to compression-function CR. |
| Thm 3.1 / 3.2 | **CONDITIONAL PASS** | Generic 128-bit levels correct; WOTS+C density ✓; `GAME.4b` undefined; "T fixed" depends on Thm 2.1 and G1. |
| Thm 3.3 | **FAIL** (as standard-model) / **UNVERIFIABLE** | A uniform-function (ROM/ITSR) statement; terms undefined. |
| Thm 4 | **CONDITIONAL PASS** | All numbers ✓; reasoning ✓ (masks give 0 separation, so `M_max` targets per query); ideal-model, not standard; no QROM statement (≈ 1.4-bit Grover loss); "exact" should be "upper bound". |
| §4 #1, #2, #3, #4 | **PASS (tautological)** | They concern bytes or inputs never read. |
| §4 #5 | **CONDITIONAL PASS** | Depends on Thm 2.1 and on canonical addresses. |
| §4 #6 | **FAIL (vacuous)** | `π^{-1}` is public; not a failure mode. |
| §4 #7 | **FAIL** | Concrete 99.6 % sm-ud counterexample gives universal WOTS+C forgery (200/200); key-leaking 99.6 % PRF kills all secrets. |
| §5 "verified by the provided code" | **FAIL** | `exact_active_g.c` is `f_B3`-only; no ChaCha14 code exists in the artifacts. |
| §5.1 active-QR counts (25 / 24 / 135 / BN 3) | **PASS (numbers)** | Reproduced independently; K+T class (`0x0–0x3`) is 24, not 25. |
| §5.1 "DP bound" | **FAIL** | Per-QR DP ≥ 2^-1 measured, so the bound is ≥ 2^-25 at best; no differential-linear or boomerang coverage. |
| §5.2 4-cycle coupling | **PASS (fact)** / overclaim (significance) | Wiring verified; no security bound attached. |
| §5.3 DM feed-forward vs inversion | **CONDITIONAL PASS** | Correct in ideal-permutation model for ChaCha layout only. |
| §5.3 avalanche | **PARTIAL FAIL** | K flip 205–226 ✓; T flip 146–166 ✗ (spec: 202–220). |
| §5.3 symmetry HDs | **PASS** | 40 / 52 reproduced. |
| §5.3 "shock to 21 years of cryptanalysis" | **FAIL (overclaim)** | Wrong attack model for the public domains. |
| **Overall protocol (ChaCha14 profile)** | **CONDITIONAL PASS** | No attack found; security rests on unstudied hash-mode properties of 14-round ChaCha. |
| **Overall document (proof and verification claims)** | **FAIL** | Requires the fixes below before it can be called audit-grade. |

---

## 9. Every bug, gap, overclaim, and fix

### Bugs and errors

* **B1.** The §5 claim "verified by `exact_active_g.c` / `verify_phase2_arx.py`" is false for ChaCha14.
  *Fix:* ship `chacha_trunc.c`-style code that implements ChaCha14 and produces the 25 / 24 / 135 / avalanche numbers.
* **B2.** §4 #7 is false as stated (counterexample §6).
  *Fix:* define separations A, B, C precisely, or delete the claim.
* **B3.** The `[F]` "zero protocol or proof changes" claim is false for Salsa20 and `f_B3`.
  *Fix:* restrict it to the ChaCha family with identical layout, or give per-primitive slice maps and proofs.
* **B4.** The T-flip avalanche is 146–166 bits, not 202–220.
* **B5.** Tree mode: "≤ 60 hops" is 63 for `M_max = 2^64`.
  *Fix:* cap `M_max` at 2^61 B or correct the number.
* **B6.** BCK cascade citation: FOCS 1996, not CRYPTO 1996. The BRS citation does not cover this construction.
* **B7.** KeyGen count omits the 3 `K_V` calls (17,825,797).
* **B8.** Thm 2.2 case analysis: a collision can fire at the final block even when `|M*| = |M_i|`, and may be same-key / different-`T` (e.g. `M`, `M‖00`).

### Gaps (specification)

* **G1.** Address sub-field layouts are missing. Six of ten fields are exactly tight, with no slack.
  *Fix:* give explicit bit positions plus mandatory range checks.
* **G2.** The mapping of `T`, `blk_120`, and `le64` onto bytes and words is missing.
* **G3.** The truncation side of `P_{2,ℓ}` and `P_hi91` is unspecified.
* **G4.** The unit of `|M|` (bytes or bits) is unspecified.
* **G5.** The `0x2` padding rule is missing.
* **G6.** Not stated as a requirement: verifiers must construct `T` canonically. This is the basis of §4 #3.
* **G7.** Thm 1 should be written in terms of σ (total blocks), with a multi-user (`U`) version.
* **G8.** `master_seed` length is unspecified; require ≥ 256 bits.
* **G9.** Tree-mode `H_SALT` is undefined.
* **G10.** State the `H_MSG` assumption honestly (multi-target eTCR / extended second preimage), or reduce to CR.
* **G11, G12.** The Thm 2.2 case split is imprecise, and the SUF-CMA branch is missing.
* **G13.** The multi-user FORS figure `2^-130.77` is unexplained; I find no `U` dependence per query.
* **G14.** No quantum/QROM statements accompany Thms 3 and 4. Expected: Grover ≈ 2^64 per target, and ≈ 2^62.6 with `M = 7`.
* **G15.** No reference implementation or test vectors for the BLINCS domains.
* **G16.** The DM-chain domains have a truncated bound of 24 (K+T class), not 25.
* **G17.** The avalanche table must separate K and T flips.
* **G18.** The 67 B "framing" must be specified and covered by verification (exact-value checks, canonical encoding). Otherwise SUF-CMA is broken trivially by mutating unchecked bytes. Also require the top byte of the 4-byte `ctr_w` word to be 0, and Σ-equality checks in WOTS+C.

### Overclaims to delete or reword

* **O1.** "Standard-model" for Thms 2.2, 3.3, and 4. These are ideal-model or non-standard-assumption results.
* **O2.** "Exact 25-active-QR DP bound". It is a truncated activity count, not a DP bound.
* **O3.** "Direct shock to 21 years of ChaCha cryptanalysis" and the "21-year ChaCha record" of 12 active QRs. Wrong attack model.
* **O4.** §4 #6 "immunity" to an inversion oracle the attacker always has.
* **O5.** §4 #1–#4 presented as robustness results. They are tautologies about unread data.
* **O6.** "Exact multi-user loss" should read "upper bound".
* **O7.** "Literal unmodified RFC 8439 ChaCha14". RFC 8439 defines only 20 rounds.
* **O8.** The `P_0`/`P_1` masking presented as security material. It provides 0 bits, single- or multi-user (§3).

### Recommended (not required) hardening

* **R1.** Use ChaCha20 on *all* domains, or at least on the public 2-ary and DM domains.
  * Verify cost is about +43 % per call (20/14), i.e. ~920 ChaCha14-equivalent calls instead of 644.
  * This buys a round margin comparable to ChaCha20's established keystream margin, which matters because the hash-mode setting is unstudied.
  * Alternatively, commission dedicated known-key analysis of the ChaCha14 DM mode: MILP/SAT differential, linear and boomerang searches, and rebound.
* **R2.** Add an explicit ideal-permutation proof for `cv' = π(c‖cv‖T)[4..11] ⊞ cv`, covering backward queries and the 136-bit validity filter.
* **R3.** Publish known-answer tests for every domain, including the edge cases `|M| ∈ {0, 14, 15, 16, 30, 32, 64}` and the `M` vs `M‖00` pairs.

---

*End of audit 2. All numerical findings above were produced by the scripts in `audit2_work/` and are reproducible.*
