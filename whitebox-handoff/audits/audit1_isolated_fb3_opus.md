# Independent Hostile Audit #1 — `BLINCS-0x64-fB3` (isolated)

*Auditor scope (strict isolation):* only `BLINCS_0x64_FB3.md`, `exact_active_g_all64.c`, `exact_active_g.c`, `breakthrough-fB3/verify_phase2_arx.py`. No other BLINCS or ChaCha14 file was opened. Statements of the form "vs 0x63" can't be checked under isolation and are marked **UNVERIFIABLE**.

*My own artefacts* (all in `audit1_scripts/`, all re-runnable):

| Script | Purpose |
|---|---|
| `ref.py` | Independent `f_B3` (checked against the official BLAKE3("") vector `af1349b9…3262`) and a generic BLAKE2s with its **own SIGMA schedule** and a configurable round count (checked against `hashlib.blake2s` at 10 rounds, keyed and unkeyed, 0–200 B) |
| `lemma1_consts.py` | Lemma 1 checked with a BLAKE2s-7 implementation that doesn't share code with the claim; checks on `P`, `H_const`, `b_fin` and the rotation/column-shift Hamming distances |
| `tweaks.py` | Overlap check on every tweak bit-field; `H_MSG`/`H_SALT` tree tweaks for \|M\| ∈ {0,24,25,56,57,64,65,128,129,192,193}; overflow aliasing up to \|M\| < 2^64; tree-shape equivalence |
| `attacks.py` | **Concrete counterexamples** (A)–(E) against §4 claims #1, #4, #7, #9 and the "K_M binds K_v" claim |
| `my_dp.c` | DP for word-activity trails written separately from the supplied C, plus a counter-difference (PRF) DP that the supplied code doesn't contain |
| `chk0.c` | Check that the G model never maps nonzero → zero when m = 0 (bijectivity is respected) |
| `sec5_checks.py` | §5.2 cancellations measured empirically, saturation for every b, PERM cycles |
| `param_numbers.py` | S_72 density, signature size, verify/keygen cost, FORS bound, multi-user margins |
| `*.log` | Outputs of the supplied C/Python programs as I re-ran them |

---

## 0. Executive summary

* **The core cryptographic skeleton is sound for EUF-CMA under honest keys:**
  * Lemma 1 holds bit-exactly as an identity on compression functions.
  * The tweak fields don't overlap for every in-range index in the fixed-size domains.
  * The H_MSG/tree extraction argument is right in structure.
  * The FORS bound 2^-141.77 reproduces exactly.
  * The supplied DP code is **bug-free**, and my separate implementation reproduces 21/21/22. I also reproduced the PRF "25" figure, which the supplied code does *not* verify.
* **But the document overclaims heavily.** I found:
  * **3 concrete breaks of §4 "Δ = 0" immunity claims:**
    * **#9:** a 1-query EUF-CMA forgery.
    * **#7:** a 1-query SUF-CMA forgery.
    * **#4:** contradicted by the spec's own `H_SALT` correction, which drops security to plain collision resistance.
  * **1 BUFF break of #1:** under the IV-collapse corruption, a malicious signer can make one signature valid for every message.
  * **A disproof of "K_M = R ⊕ K_v binds K_v cryptographically":** XOR key-substitution invariance, which breaks NR whenever μ is exposed.
  * **A generic MBS ceiling near 2^104** set by the 199-bit H_SUBSET output.
  * **Several undefined or contradictory spec items:**
    * `t_sfin` is undefined.
    * The tweak of the H_SALT root block is undefined.
    * The depth D for N = 1 is undefined.
    * 67 B of the 6,520 B signature are unexplained.
    * Whether `ctr_w` is deterministic is unspecified, and it is security-critical.
    * `ctr_w`/`ctr_f` encodings aren't canonical, which threatens SUF.
  * **Tweak aliasing in `H_MSG`/`H_SALT` for \|M\| > 2^54 B**, which contradicts "arbitrary \|M\| < 2^64".
  * **"Strict standard model (zero ROM)" is not met:** Theorem 3.3's concrete bound is an ideal-compression-model bound.
  * **The §5 "active-G" counts are a valid word-level lower bound but are not a security bound for ARX:** they carry no probability, and all record comparisons are non-sequiturs.

**Overall verdict: CONDITIONAL PASS for the EUF-CMA core after the fixes in §8. FAIL for §4 as written. FAIL for the "standard model"/"factor-1"/"Δ = 0" rhetoric.**

---

## 1. Primitive definition (§1) and Lemma 1

### 1.1 `f_B3^32` definition — PASS

* The matrix layout, IV, G (rotations 16/12/8/7), column/diagonal order, PERM = `[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]` applied after rounds 0..5, and the fold `s[i]⊕s[i+8]` all match BLAKE3.
* My implementation reproduces the official BLAKE3("") test vector with `d = CHUNK_START|CHUNK_END|ROOT = 11`.
* "Bytes 32..63 = s[8..15]⊕h" is correct.

**Useful observation the spec misses.** `d = 27 = KEYED_HASH(16)|ROOT(8)|CHUNK_END(2)|CHUNK_START(1)`. So every public call `f_B3^32(h, m, t, b, 27)` is *exactly* the first 32 bytes of output block `t` of `BLAKE3.keyed_hash(key = h, msg = m[0..b))`'s XOF. In other words:
* The H_SALT PRF assumption is "BLAKE3 keyed-XOF output blocks are a PRF". That is a well-motivated assumption and a positive point.
* The tweak is the BLAKE3 XOF *output-block counter*. BLAKE3 never intended this counter as a domain separator. It is fine in the PRF/ideal view, but the spec should say so explicitly.

### 1.2 Lemma 1 (`PRF_B2s7` ≡ BLAKE2s-7 F) — CONDITIONAL PASS: identity true, "legal RFC 7693" false

Bit-by-bit check against RFC 7693 §3.2:

| RFC 7693 | `PRF_B2s7` | Match |
|---|---|---|
| v[0..7] = h | h = K | ✓ |
| v[8..11] = IV[0..3] | IV[0..3] | ✓ |
| v[12] = IV[4] ⊕ t mod 2^32, v[13] = IV[5] ⊕ (t >> 32) | counter = t ⊕ (IV4 \| IV5<<32) | ✓ |
| v[14] = IV[6] ⊕ 0xFFFFFFFF if final | b_fin = 0xE07C2654 | ✓ (computed) |
| v[15] = IV[7] (RFC 7693 has **no f1**; it only inverts v[14]) | d_fin = 0x5BE0CD19 | ✓ ("f1 = 0" is BLAKE2-paper terminology, harmless) |
| G, rotations 16/12/8/7, IV | same | ✓ |
| message schedule SIGMA vs PERM | m = 0 makes the schedule irrelevant | ✓ |
| output h ⊕ v[0..7] ⊕ v[8..15] | f^32 ⊕ K | ✓ |

**Independent verification:** 20,000/20,000 random (K, t), including high-nibble tweaks, using a SIGMA-scheduled BLAKE2s F with 7 rounds. The same code matches hashlib at 10 rounds. As a sanity check, the identity correctly **fails** when m ≠ 0, because the PERM and SIGMA schedules diverge.

**Problems:**
1. **"Legal RFC 7693 BLAKE2s-7" is a contradiction.** RFC 7693 fixes r = 10 for BLAKE2s. A 7-round BLAKE2s is not RFC 7693. Also, keying through the chaining value with m = 0 is *not* BLAKE2s keyed mode: RFC keying puts the key in the first message block, and h = IV ⊕ parameter block. The assumption is therefore new: "7-round BLAKE2s F is a PRF keyed through h, with zero message and an adversarial 64-bit counter". It is *not* inherited from RFC 7693 or from BLAKE2s cryptanalysis at 10 rounds.
2. **The supplied "verification" of Lemma 1 proves nothing.** In `verify_phase2_arx.py::test_blake2s7_exact_identity`, `v_b2` and `v_b3` are the **same list** (`IV[4]^t0` vs `t0^IV[4]` and so on), and both go through the same schedule-free `R7_b3_m0`. The assertion is `x == x`. The "even-XOR identity" assertion is also tautological (h ⊕ h cancels). My independent check above is what actually establishes the lemma.

---

## 2. Domain tweaks (§2.2) — bit-packing attack

### 2.1 PRF vs `d = 27` separation — PASS

* PRF calls have (v[14], v[15]) = (0xE07C2654, 0x5BE0CD19).
* Public calls have v[14] = b ∈ {16, 20, 32, 40, 64} and v[15] = 27.
* No input of one class can equal an input of the other, whatever the keys or tweaks.

Within PRF calls:
* master_seed uses nibbles {D, E, F}.
* S uses {4, 8}.
* K_salt uses nibble 0 with index ℓ ≤ D_max = 59, and fin uses 63.
* Keys differ across groups, and nibbles differ within each key.

### 2.2 Fixed-size domains — PASS for every in-range index

`tweaks.py` computes the highest used bit for each domain from the parameter ranges (J < 2^31, gi < 2^31, l < 3, c < 64, s < 3/4, tr_HT < 2^24, h ≤ 16, u < 2^15, ctr_f < 2^32, ...):

| Domain | Highest used bit | Nibble at |
|---|---|---|
| 0x4 FORS_PRF | 43 | 60 |
| 0x8 WOTS_PRF | 37 | 60 |
| 0x3 H_SUBSET | 31 | 54 |
| 0x5 FORS_LEAF | 44 | 54 |
| 0x6 FORS_NODE | 44 | 54 |
| 0x7 H_COMMIT | 35 | 54 |
| 0x9 WOTS_CHAIN | 40 | 54 |
| 0xA WOTS_OTK | 38 | 54 |
| 0xB HT_NODE | 45 | 54 |
| 0xC H_WOTS | 32 | 54 |

No intra-field overlap, and every value fits.

Minor specification gaps:
* The `node` encoding in 0x6 is unspecified. Heap index 1..1023 fits in 10 bits; a (height, index) packing might not.
* The direction of `l` (top vs bottom layer) is unspecified. Both directions fit.
* `lvl` in 0x7 is allotted 3 bits but takes only values {0, 1}. Harmless.

### 2.3 `H_MSG` / `H_SALT` trees for arbitrary \|M\| < 2^64 — FAIL as claimed

* N = ⌈\|M\|/64⌉ can reach **2^58**, but j has only **48 bits** (bits 0..47).
* For N > 2^48 (\|M\| > 2^54 B) the leaf index ORs into the ℓ field and then into the domain nibble.

Verified aliases:

| Leaf index | Collides with |
|---|---|
| j = 2^48 | tweak of node (ℓ = 1, j = 0) |
| j = 63·2^48 | **t_fin** (the finalization tweak!) |
| j = 2^55 | leaf j = 0 (bit 55 *is* a bit of nibble 0x2) |
| j = 2^54 | nibble 0x3 (H_SUBSET's nibble) |
| j = 2^56 | nibble 0x6; likewise j ≥ 2^57 → 0xA/0xB |

Impact:
* Inside `H_MSG` the key K_M is the **same at every level**. So a leaf call can be *literally identical* to the finalization call, or to an internal node call. Domain separation of leaves, nodes and final is lost.
* The Theorem 2 extraction still compares like positions with like positions, so it still yields a same-(key, tweak) collision. The extraction argument survives.
* The claims "no domain collision for arbitrary \|M\| < 2^64" and §4 #5 (nibble-based corruption) are false for \|M\| ≥ 2^62 B (see §4).
* Fix: cap \|M\| ≤ 2^54 B, or widen j (for example ℓ in bits 58..63 of a second word, or put ℓ in `b`).

### 2.4 Requested edge lengths (H_MSG)

| \|M\| | Path | Calls | Remark |
|---|---|---|---|
| 0 | short | 1 | m = 0^512 at t_fin (**this is the all-zero block; see #9 discussion**) |
| 24, 25, 56 | short | 1 | length field disambiguates |
| 57, 64 | N = 1, D = 0 | 1 leaf + final | cv_root = h_{0,0} |
| 65, 128 | N = 2, D = 1 | 2 + 1 + final | |
| 129, 192 | N = 3, D = 2 | 3 + 2 + final | odd node promoted |
| 193 | N = 4, D = 2 | 4 + 3 + final | |

* All tweaks are unique for these lengths.
* Short and long finalization never collide: le64 is ≤ 56 vs ≥ 57.
* Zero padding plus le64(\|M\|) in the final block is injective.
* **The "promote odd node" shape equals the BLAKE3 left-complete shape** (checked for N = 1..2000), so "standard BLAKE3 shape" is correct.

### 2.5 `H_SALT` framing — FAIL (underspecified, self-contradictory)

1. **`t_sfin` is never defined.** The "correction" then says "bit 63 of t_sfin distinguishes short vs long". This violates the spec's own invariant (public d = 27 tweaks satisfy t < 2^58) and **breaks §4 claim #4** (see §4, counterexample C).
2. **The root-block tweak is unspecified.** For N = 1 (25 ≤ \|M\| ≤ 64) it is also unspecified whether D = 0 or 1. With D = 0 the root block `cv||0^24||le64` uses K_salt^(0), the *same key as leaf 0*, and plausibly the same tweak. Because the adversary chooses M, a leaf block can have exactly the root-block format. That's only a negligible-probability input collision, since the key is secret, but the PRF input-distinctness claim needs a defined tweak.
3. The original (pre-correction) text gives M and M‖0x00 the same cv_salt when N is equal. The correction fixes this, but the document contains both versions. **Pick one normative version.**
4. The default for `opt_rand` (deterministic mode) is unspecified.
5. Level-key derivation says ℓ = 0..D−1, but the correction uses K^(D), and Theorem 1 uses K^(0..D_max). These are inconsistent but harmless once unified.

### 2.6 §2.1 parameters, sizes and costs

| Claim | Check | Verdict |
|---|---|---|
| Signature 6,520 B | 24 + 32 + 4 + 2816 + 3081 + 496 = **6,453 B**; **67 B are unexplained "framing/header"**. The text also contains an editing artefact ("3 B `ctr_f`? Wait: …") | **FAIL**: define the 67 B, or remove them. Any byte not consumed canonically by Verify is a **SUF-CMA malleability** vector |
| `ctr_w` 21 bits in 3 B | 3 spare bits. If Verify masks to 21 bits, flipping a spare bit gives a new valid σ (SUF break). If it feeds all 24 bits, the code is fine | **GAP**: mandate "reject if ctr_w ≥ 2^21" |
| `ctr_f` "8-bit grinding (or 0-bit if omitted)" | 2^-141.77 requires 8 bits; 0 bits gives 2^-133.77 | **GAP**: fix the parameter. Also mandate deterministic minimal ctr_f and canonical 32-bit parsing |
| WOTS+C slice density 2^-9.70 | \|S_{64,4,72}\| = 2^118.304, density **2^-9.696** ✓; mean grinding 829 calls; P[2^21 counters fail] = e^-2529 | PASS |
| Verify = 497 / 498 | 3·(1 + 72 + 21) + 31 + (16 + 160 + 5) + 3 = **497** ✓; +1 leaf for 57 ≤ \|M\| ≤ 64 → 498 ✓ | PASS (assuming signature values sit at chain position 3 − d_c; otherwise 120 steps per layer) |
| KeyGen 16,121,856 | = 2^16·246 exactly. The precise count with 2^16 − 1 HT nodes + K_V + 3 KDF is 16,121,859 | PASS (off by 3) |
| Sign ≈ 138,300 | My rough estimate: FORS 40,949 + bottom tree 31,487 + middle 62,975 + 3·(829 + 32 + 120) + 0x3 grinding ≈ 138.6k | plausible |
| "+6.9% / +8.0% vs 0x63", "−2 calls" | | UNVERIFIABLE (isolation) |
| FORS 2^-141.77 single-user | Poisson λ = 10^9/2^31 = 0.4657, Σ_r Pois(r)·(1 − (1 − 2^-10)^r)^16 · 2^-8 = **2^-141.77** ✓ | PASS |
| FORS 2^-130.77 multi-user | A factor of 2^11 with no derivation. The per-query bound is per K_v; U does not enter unless signatures are aggregated across keys | **UNSUPPORTED** |

**Security-critical omission: whether `ctr_w` is deterministic.** With q_s = 10^9 and 2^31 forests, a bottom-layer WOTS+C key re-signs the *same* FORS root many times overall (λ ≈ 0.47 per forest). If ctr_w is not the deterministic minimal counter, two signatures yield two digests d¹ ≠ d². The forger can then sign any d* with d*_c ≤ max(d¹_c, d²_c) and Σ = 72. That set is huge, and it is reachable by grinding (root*, ctr*): a **practical WOTS+C forgery**. The spec **must** mandate "ctr_w = least counter with digest ∈ S_72". The same applies to ctr_f, for SUF.

---

## 3. Theorems 1–3

### 3.1 Theorem 1 (PRF / level-keyed H_SALT) — CONDITIONAL PASS

* **Hop 0a (3 queries), 0b (q_{4,8}), 0c (D_max + 2):** keys and nibbles are separated, so each is valid under the (new, non-RFC) BLAKE2s-7(m = 0) PRF assumption.
* **Tree hops:**
  * Level-ℓ keys are independent after 0c, and nodes within a level are tweak-indexed.
  * The bottom-up hybrid with the collision term C(q_s(2N_max + 1), 2)/2^256 is the standard argument and is correct *provided* inputs within a level are distinct.
  * That requires a defined root-block tweak, a defined t_sfin, a defined D for N = 1, and (for \|M\| > 2^54) the j-overflow fix from §2.3. **Same-level aliasing (leaf j vs leaf j + 2^55 under the same K^(0)) violates distinctness.**
* **The d = 27 PRF assumption** is BLAKE3 keyed-XOF PRF security (a point in its favour, §1.1).
* **Missing:**
  * multi-user (U = 10^15) hybrid factors;
  * a definition of opt_rand;
  * the inconsistent K^(D) indexing.
* D_max ≤ 59 < 63, so the fin and level PRF indices never collide ✓.

### 3.2 Theorem 2 (K_V and H_MSG) — CONDITIONAL PASS: math OK, several overclaims

**2.1 K_V.**
* A forgery with (pk_seed*, root*) ≠ (pk_seed, root) and the same K_v gives a same-(h, t, b, d) second preimage of f(H_const, ·) on a 320 → 256-bit map ✓.
* `H_const` is 32 B ✓. Its last 8 B are "EY-CONST" ✓.
* P[6..7] = (0x4E494C42, 0x64005343) ✓.
* **P can never equal H_const**, because the tails differ. Even if it could, nibble 0x1 vs 0x5..0xC separates them.
* **Multi-user:** H_const is global, so 0x1 is a single unkeyed function. Generic U-target second preimage costs 2^256/U ≈ **2^206.2** ✓, and a pk_seed birthday across users has probability ≈ 2^-93 ✓.
* Caveat: a 0x1 collision (generic 2^128), once found, gives a malicious party one K_v with two hypertrees. That is a BUFF/accountability issue, not EUF.

**2.2 H_MSG.**
* R* ∥ μ* = R_i ∥ μ_i ⇒ R* = R_i ⇒ M* ≠ M_i under the same K_M ✓.
* Short messages: the collision lands at t_fin with m* ≠ m_i, and the target is fixed before the key. That is a correct TCR reduction, after Theorem 1 makes R_i uniform.

**Overclaims:**
1. **"Strict, factor-1":** the reduction must guess which of the q_s honest queries is targeted (loss q_s ≈ 2^30), or assume multi-key TCR. In the multi-user setting add U (2^49.8). Generic margin: 2^256/(U·q_s) ≈ 2^176, still ample, but the statement is false as written.
2. **"Information-theoretically uniform":** only after the computational PRF hop on H_SALT. R_i is a deterministic PRF of (opt_rand, M_i).
3. **Long messages:** the honest-boundary note is correct. Internal targets depend on the revealed key, so the assumption becomes a non-standard "ft-tcr". Generically it still costs a second preimage (~2^256/N), not 2^128. OK, but name and state the assumption.
4. **"K_M = R ⊕ K_v binds K_v cryptographically" is FALSE.** μ depends only on R ⊕ K_v, so (R ⊕ Δ, K_v ⊕ Δ) yields **identical μ for every M** (`attacks.py` (D): True).
   * Binding of K_v actually comes from H_SUBSET (keyed by K_v) and the root/K_V check.
   * **BUFF consequences:**
     * **NR:** a re-signer who sees σ (so R) and learns μ — through a pre-hash/HSM/external-μ API, a log, or a side channel — sets K_v' (its own key) and R' = R ⊕ K_v ⊕ K_v', so that μ' = μ. It then signs R'‖μ under its own key. The result is a valid signature on the unknown M under pk'. In the plain BUFF NR game μ is hidden, so NR holds there.
     * **MBS (malicious signer):** the signer chooses K_M freely through R, so MBS needs **semi-free-start (chosen-h, Δh = 0) collision resistance** of H_MSG. That is the class the spec says "cannot fire".
     * **The 199-bit H_SUBSET bottleneck:** a malicious signer searching for (M1, ctr1), (M2, ctr2) that collide on the 191 free parsed bits and pass the 8-bit grind needs only ≈ 2^95.5·2^8 ≈ **2^104** calls. MBS is therefore capped near 2^104, not 2^128.
     * **S-CEO / S-DEO** hold generically: pk' must satisfy a fixed-point equation K_v' = f(H_const, pk_seed ‖ root(σ, M, K_v')), costing about 2^256. No assumption for this is stated.

### 3.3 Theorem 3 — CONDITIONAL PASS (3.1, 3.2, 3.4); FAIL on the "standard model" claim of 3.3

* **3.1 `0xC`:**
  * Constant-sum vectors form an antichain, so dominance forces d* = d, which forces 128-bit digest equality ✓.
  * ctr_w in m[4] with a fixed tweak removes tweak freedom ✓.
  * The target is uniform over S_72 (2^118.3 points). This is a *conditioned-target* second preimage: generic 2^128, but the assumption must be defined with that conditioning.
  * **Requires deterministic ctr_w** (§2.6), which the spec doesn't state.
* **3.2 Merkle/Fold4:** standard honest-target second-preimage extraction ✓. Tweaks make targets unique; P is per user.
  * Note that in *verification* every public call is keyed by the **adversary's** P* = pk_seed* ‖ const, because pk_seed travels in σ. The reduction first needs pk_seed* = pk_seed via 2.1.
  * The spec's sentence "every public domain has ALL 512 bits of v[0..15] locked" is therefore true only for honest computation.
* **3.3 Chains:**
  * The concrete bound "≤ 2(q + 1)/2^128 … per-link deferred-sampling override" is an **ideal-compression-model** proof. That contradicts the theorem preamble "strict standard model (zero ROM)".
  * A standard-model WOTS reduction from one-wayness alone (no sm-ud, no TCR) is not given. The known obstacle is planting the challenge in a chain without being detectable.
  * GAME.4b, the "2^46 virtual tree" and "strictly stronger than SPHINCS+ Thm 17" are undefined or unverifiable.
  * **FAIL as a standard-model claim; CONDITIONAL in the ideal model.**
* **3.4 H_SUBSET:** the dichotomy is plausible. "Pr[ρ_emp > 2^-118] ≤ 2^-134.73" can't be checked: the parse of the 199 bits (bits 0..30, byte 4, bytes 12..31) and τ aren't defined in this document. The FORS number is verified (§2.6).
  * **It also contradicts §4 #7:** ctr_f *is* the tweak, and the adversary chooses it (§4, B).

---

## 4. Section 4 — the ten "catastrophic f_B3 failure ⇒ Δ = 0" claims

### 4.0 Root cause: the "General Simulable-Modification Immunity Lemma" is stated with the wrong slice

* The lemma is neither stated nor proved.
* "Corruptions outside Σ leave the advantage unchanged" can only hold if Σ contains **every input the *verifier* can be driven to evaluate**, not just the inputs honest signing uses.
* In this scheme the adversary controls, at verification time:
  * h = R* ⊕ K_v (all 2^256 keys in H_MSG);
  * h = pk_seed* ‖ "BLINCS\0\x64" (2^192 keys in every public domain);
  * every ctr_f* (the 0x3 tweak);
  * every ctr_w* (0xC m[4]);
  * every message block (H_MSG leaves);
  * every chain/node value.
* Corrupting f on any of these never changes the honest transcript, but it can still enable forgeries.
* The "measure < 2^-21" figure is meaningless: restricting d ∈ {27, 0x5BE0CD19} alone already gives 2^-31. A small measure is not evidence of immunity.

### 4.1 Claim-by-claim

| # | Claim | Result | Evidence |
|---|---|---|---|
| 1 | IV_B3 collapsed ⇒ Δ = 0 | **CONDITIONAL**: EUF/SUF ✓, BUFF ✗ | P ≠ IV, H_const ≠ IV ✓. **But the adversary chooses R = IV ⊕ K_v, which makes K_M = IV.** Under the corruption, μ ≡ 0 for *every* message (`attacks.py` (E): constant over 8 random M of lengths 0..1000), so a malicious signer's single signature is valid for **all** messages (MBS broken). For EUF the forced 0x3 input is just another fresh input, so there is no gain. "Random keys ≠ IV w.p. 1 − 2^-256" ignores adversarial keys |
| 2 | flags ∉ {27, 0x5BE0CD19} collapsed | **PASS** | Signer and verifier use only these two d values |
| 3 | XOF 2nd half collapsed | **PASS** (trivial) | f^32 never reads s[8..15] ⊕ h. PRF_B2s7's ⊕K is the BLAKE2 feed-forward, not the XOF half |
| 4 | public calls with t ≥ 2^58 collapsed | **FAIL** (spec-internal) | The H_SALT correction puts **bit 63 into t_sfin**. With the corruption, R ≡ 0 for every \|M\| > 24 (`attacks.py` (C): 50 random (opt_rand, M) → 1 value, 0). Then K_M = K_v is known *before* the query, H_MSG falls from TCR to plain fixed-key CR, and the attack is: find M1 ≠ M2 with equal μ offline (generic 2^128, or faster with any CR weakness), query M1, output M2. Δ ≠ 0. Fix: keep t_sfin < 2^58 (for example (0x0<<54)\|(62<<48)\|flag) |
| 5 | bytes 16..31 destroyed on nibbles 0x5..0xC | **CONDITIONAL** | Fine for \|M\| < 2^62 B. Through j-overflow (§2.3), H_MSG leaves with j ≥ 2^56 carry nibbles 0x6/0x7/0xA/0xB, so the corruption truncates those 256-bit leaves to 128 bits (2^64 collisions). Formal only (messages ≥ 4 EiB), but it contradicts "arbitrary \|M\| < 2^64" |
| 6 | 57 ignored 0x3 output bits destroyed | **CONDITIONAL** | 256 − 199 = 57 ✓, consistent with bit 31 + bytes 5..11, i.e. used = 31 + 8 + 160 bits. The parse itself isn't defined in this document |
| 7 | free-start / tweak-changing collisions "cannot fire on ANY public domain" | **FAIL** | **The 0x3 tweak is (0x3<<54)\|ctr_f and ctr_f is adversary-chosen.** A simulable corruption f'(K, x, (0x3<<54)\|(c\|2^31)) := f(K, x, (0x3<<54)\|c) is a tweak-changing collision that honest signing never touches (minimal ctr_f < 2^31 w.p. ≈ 1). It gives a **1-query SUF-CMA forgery**: take an honest σ and replace ctr_f with ctr_f ⊕ 2^31 (`attacks.py` (B): True). A tweak-changing *second preimage* on 0x3 gives EUF forgeries for new M*. Separately, semi-free-start (adversary-chosen *common* h) collisions **do** fire on H_MSG for MBS, because K_M = R ⊕ K_v is adversary-controlled |
| 8 | top 8 bits of 0x9 zeroed ⇒ ~120-bit | **CONDITIONAL** | Plausible: tweaks prevent multi-target amplification and preimage search drops to 2^120. Not proven; Theorem 3.3's bound 2(q + 1)/2^128 no longer applies |
| 9 | planted 1-query collision 0^b ↔ 1^b on all public domains ⇒ ~128-bit | **FAIL (complete break)** | H_MSG leaves are a public d = 27 domain (the spec lists H_MSG among the "public" domains in #7), and **the adversary chooses message blocks**. Query M_i = 0^128, receive σ, output M* = 0xFF^64 ‖ 0^64: the leaf h*_{0,0} = f'(K_M, 1^512, t(0,0)) = h_{0,0}, so μ* = μ_i and σ verifies (`attacks.py` (A): True). **EUF-CMA advantage 1 with 1 signing query**; it already works at \|M\| = 64. The claim also contradicts itself: Theorem 2 reduces H_MSG security *to* TCR, and #9 assumes Adv^{sm-tcr} = 1. Only the short path (\|M\| ≤ 56) is immune, because 1^512 would need le64(\|M\|) = 2^64 − 1 |
| 10 | top 8 bits of 0x4/0x8 zeroed ⇒ ~120-bit | **CONDITIONAL** | Plausible: FORS/WOTS secrets keep ≥ 120 bits of min-entropy. Theorem 1 (PRF) doesn't cover it; a separate unpredictability-based proof is needed. "Top 8 bits" of a 32-B output affects only one of the two 16-B secrets |

Also stated in the table but wrong or unverifiable: "`0x63` broke in 2^64 …", "9 more flags dead" (UNVERIFIABLE under isolation).

---

## 5. Section 5 — ARX claims and line-by-line audit of the DP code

### 5.1 `exact_active_g_all64.c` / `exact_active_g.c` code audit

**Algebraic model of G (`init_tables`):**

| Line | Operation | Rule |
|---|---|---|
| `ok4(a,b,dmx,a1)` | a1 = a + b + mx | |
| `ok3(d,a1,d1)` | d1 = (d ⊕ a1) ⋙ 16 | |
| `ok3(c,d1,c1)` | c1 = c + d1 | |
| `ok3(b,c1,b1)` | b1 = (b ⊕ c1) ⋙ 12 | |
| second half | same rules with my, ⋙ 8, ⋙ 7 | |

* The rule "sum ≠ 1" says: if exactly one operand is active, the output must be active; any other count allows either value. That is the correct *necessary* condition for word activity under both + and ⊕, and rotations preserve activity.
* The model is therefore a **sound over-approximation**: every real input pair maps to a feasible path, so the minima are valid lower bounds.
* I checked that it never allows nonzero → zero when m = 0 (`chk0.c`: 0 cases), so it respects G's bijectivity.
* **No bug found.**

**Schedule:** `tmp[i] = mw[PERM[i]]` with the identity at r = 0. That is BLAKE3's `permute` ✓. Columns use slots 2g, 2g + 1; diagonals use 8 + 2g, 9 + 2g ✓. The four G's in a half-round touch disjoint words, so processing them in sequence is exact ✓.

**DP transition:**
* `base` enumerates the 12 untouched words, and `pat[in]` / `pat[o]` scatter the 4 touched ones. Cost +1 iff the input or the message difference is nonzero ✓.
* `dp[0] = 0` encodes a fixed v[0..15] (Δh = Δt = Δb = Δd = 0) ✓.
* `coll128`: activity(s[i]) = activity(s[i+8]) for i < 4. `coll256`: the same for i < 8. Both are correct conservative tests for zero difference in the folded output ✓.
* Gap: 0x3's 199-bit collision mask (words {0, 1, 3, 4, 5, 6, 7}) is not modelled. It is bounded below by min_any = 21 anyway.

**Pruning `lb_msg_g`:**
* It counts the G's whose (mx, my) contains an active word. Each such G has mcode ≠ 0 and is charged +1, so this is a valid lower bound on all three metrics.
* The skip condition `lb ≥ b256 ∧ lb ≥ b128 ∧ lb ≥ ba` reduces to lb ≥ b256, because coll256 ⊂ coll128 ⊂ any and so ba ≤ b128 ≤ b256. Skipping cannot remove a strict improvement ✓.
* The reported argmin masks are just *a* minimizer, because ties are skipped.

**Cosmetic issues:**
* A stale comment ("if popcount ≥ 6, wait …").
* VLA warnings for `pthread_t th[NT]`.
* 2 × 64 KiB DP arrays on each thread stack, which fits within the 512 KiB default.

**Reproduction (re-run plus my separate implementation):**

| Quantity | Spec | Supplied code | `my_dp.c` |
|---|---|---|---|
| min_any / min_128 / min_256, all 65,535 masks | 21 / 21 / 22 | 21 / 21 / 22 (mask 0x0004, 0x0100) | 21 / 21 / 22 (136 masks of weight ≤ 2) |
| b = 16, 20, 32 → min_256 | 23 | 23 | — |
| b = 40, 64 → min_256 | 22 | 22 | — |
| round-by-round b = 16 | 3, 7, 10, 13, 17, 18, 21 | ✓ | — |
| round-by-round b = 20, 32 | (not stated) | 3, 7, 10, **12, 16**, 18, 21 | — |
| message-free G feasible nonzero transitions | 135/225 | — | **135/225** ✓ |
| branch number | 3 | — | **3** ✓; no 1 → 1; c alone → weight ≥ 3; out = {c} or {d} needs ≥ 3 active inputs ✓ |
| injective in (mx, my) | yes | — | ✓ in the model; algebraically, the output inverts to d1 → a1 → mx and a2 → my |
| PRF counter Δ in v[12] or v[13], 14 HR | ≥ 25 | **not checked by any supplied code** | **25** ✓ (v[12] and v[13] together: 26) |
| same, 7 HR | "12" | — | **12** ✓ |

**The verdict on the *security interpretation* is FAIL (overclaim):**
1. Counting active G's is **not** a security bound for ARX. There is no maximum differential probability per active G (unlike an S-box).
   * An "active" G can be a probability-1 modular cancellation (Δa = −Δmx).
   * MSB differences pass additions with probability 1.
   * So 21 active G's do not imply any probability below 2^-64, let alone 2^-128.
2. Real collision and second-preimage attacks use message modification and neutral bits to get the first rounds for free, and boomerang/rebound techniques to avoid paying for whole trails. A "trail from round 0" lower bound does not model them.
3. The record comparisons are apples to oranges:
   * "R2 = 7 (published BLAKE3 collision record!)" is unreferenced and compares a word-activity count with an attack.
   * "3.0×" is just 21/7.
   * "More than double the ChaCha world record (12 at 7 half-rounds)": the best ChaCha attacks are differential-linear/PNB with ~2^-k biases, not low-active-G trails.
   * Published reduced-round BLAKE/BLAKE2 cryptanalysis, to my knowledge (boomerang/differential distinguishers on the keyed permutation or compression function reaching about 7 rounds in chosen-state settings), shows that 7 rounds has **thin** margin against full-state distinguishers. The relevant margin is the PRF/TCR setting with a fixed, unknown state. **Cite the actual literature instead of active-G counts.**
4. "Exact" is wrong: these are exact minima of an over-approximate *model*. True minima may be higher, and the bounds stay valid.

### 5.2 Cancellations eliminated

* **(a) Free-start annihilation:** Δh[0] = −Δm[0] gives an identical state after round 1 in **2000/2000** trials ✓. But Δm[0] re-enters every round, and the final states differ 2000/2000. "Effectively 7 → 6 rounds" is loose wording. Fixing h removes this mechanism for honest-key calls ✓. Adversary-*chosen common* h (H_MSG via R*, public calls via pk_seed*) is still possible; that is semi-free-start, which matters for MBS.
* **(b) Counter–message first-half cancellation:** empirically P ≈ 0.50 for k = 0, 5, 17, and **P = 1.000 for k = 31** (the MSB). The spec's "1/2" is incomplete. Moving ctr_w to m[4] does remove it, because v[12] is fixed and G is injective in m ✓.

### 5.3 Structural claims

| Claim | Result |
|---|---|
| PERM = two 8-cycles, 7 rounds distinct | ✓ (0,2,3,10,12,9,11,5)(1,6,4,7,13,14,15,8) |
| Each word absent ≤ 2 consecutive half-rounds; max two-word neutral coverage 4/14 | ✓ in the naive chunk model. **Does not bound** splice-and-cut, initial structures, partial matching or bicliques, which are what reduced-round BLAKE/BLAKE2 preimage attacks actually use. Overclaim as a "barrier" |
| Saturation HR 2 (b ≤ 32), HR 3 (b = 64) | ✓; **b = 40 also saturates at HR 3** (not stated) |
| Carry-chain depth 56; 224–336 additions, 224 XOR, 224 rotations | ✓ arithmetic; no security meaning |
| out[i] = s[i] ⊕ s[i+8] couples diagonal G pairs 0↔2 / 1↔3 | ✓ |
| 384/512 final-state bits hidden on 16-B outputs | ✓ as information count (rows 1 and 3 unseen, rows 0 and 2 only as XOR) |
| Zero-DoF 0x5/0x9 | ✓ (m[0..3] enter at HR 1, the rest are 0). Note 0x9 is a non-bijective 128 → 128 map; tweaks handle the multi-target issue |
| IV rotation / column-shift min HD 52/60 | ✓ |
| H_const "breaks all rotations/shifts" | ✓ (HD > 0) but weaker: H_const[0..3] 52/56, **H_const[4..7] 44/42**. All bytes are ASCII (MSB = 0), so byte rotations preserve that pattern. Harmless, because IV in row 2 already breaks the symmetry |

### 5.4 `verify_phase2_arx.py` review

* Test 1 is tautological (§1.2).
* Test 2 is correct.
* Test 3 is correct.
* Test 4 builds the 0x63 tail `"BLINCS\0\x63"` and never uses it. It doesn't check H_const or P for 0x64.
* Test 5 is about BLINCS-0x64-*ChaCha14* and is irrelevant to fB3.
* Nothing tests the PRF "25" figure, any domain table, the trees or the theorems.

---

## 6. Verdict table

| Item | Verdict | Key reason |
|---|---|---|
| §1 f_B3 definition | **PASS** | Matches BLAKE3 and the official test vector |
| Lemma 1 (identity) | **PASS** | 20,000/20,000 against BLAKE2s-7 code that doesn't share code with the claim |
| Lemma 1 ("legal RFC 7693") | **FAIL (wording/assumption)** | RFC 7693 mandates 10 rounds; h-keyed m = 0 is not RFC keyed mode; the supplied test is tautological |
| §2.1 sizes/costs | **CONDITIONAL** | 67 B unexplained; ctr_f bit count ambiguous; ctr_w encoding not canonical; ctr_w determinism missing; multi-user FORS figure unexplained |
| §2.2 fixed-size tweaks | **PASS** | No overlap for in-range indices |
| §2.2/2.3 H_MSG/H_SALT tweaks for \|M\| < 2^64 | **FAIL** | j field 48 bits vs N ≤ 2^58: aliasing with nodes, **t_fin**, other leaves and other nibbles |
| §2.3 H_MSG framing (\|M\| ≤ 2^54) | **PASS** | Injective; short and long disjoint; BLAKE3 tree shape ✓ |
| §2.3 H_SALT framing | **FAIL (underspecified)** | t_sfin, root-block tweak and D for N = 1 undefined; bit 63 contradicts t < 2^58; two inconsistent versions |
| Theorem 1 | **CONDITIONAL PASS** | Correct hybrid once framing is defined; new BLAKE2s-7 PRF assumption; no multi-user term |
| Theorem 2.1 (K_V, H_const) | **PASS** | P ≠ H_const; multi-user 2^206 generic |
| Theorem 2.2 (H_MSG) | **CONDITIONAL PASS** | Correct TCR shape. "Factor-1" false (q_s, U losses). Long messages need a non-standard ft-tcr. "Binds K_v" false |
| BUFF (not explicitly claimed) | **FAIL for strong BUFF** | NR fails whenever μ is exposed (XOR malleability); MBS ≲ 2^104 (199-bit H_SUBSET) and relies on semi-free-start CR; S-CEO/S-DEO OK generically |
| Theorem 3.1 (0xC) | **CONDITIONAL PASS** | Requires deterministic minimal ctr_w and a conditioned-target assumption |
| Theorem 3.2 (Merkle/Fold4) | **PASS** | Standard |
| Theorem 3.3 (chains) | **FAIL ("standard model")** / CONDITIONAL (ideal model) | The concrete bound is ideal-model; no standard-model OW-only proof |
| Theorem 3.4 (H_SUBSET) | **CONDITIONAL PASS** | FORS 2^-141.77 ✓; the 199-bit parse and the density bound are not defined here |
| §4 #1 | **CONDITIONAL** | EUF/SUF ✓; MBS broken (R = IV ⊕ K_v) |
| §4 #2, #3 | **PASS** | |
| §4 #4 | **FAIL** | Bit 63 of t_sfin ⇒ R ≡ 0 ⇒ TCR → CR |
| §4 #5 | **CONDITIONAL** | Fails formally for \|M\| ≥ 2^62 B |
| §4 #6 | **CONDITIONAL** | Parse undefined |
| §4 #7 | **FAIL** | 0x3 tweak = adversarial ctr_f ⇒ 1-query SUF forgery |
| §4 #8, #10 | **CONDITIONAL** | Plausible, unproven |
| §4 #9 | **FAIL (complete break)** | 1-query EUF forgery via H_MSG leaves |
| §4 "Immunity Lemma" / "Σ < 2^-21" | **FAIL** | Σ must be verifier-reachable, not honest-reachable; the measure is irrelevant |
| §5 DP code (all64 and exact_g) | **PASS (no bugs)** | Reproduced by separate code; model sound; pruning valid |
| §5.1 numeric claims (21/21/22–23, 135/225, BN = 3, injectivity, PRF 25, 7HR 12) | **PASS** | All reproduced; PRF 25 only by my code |
| §5.1 security interpretation / "records" | **FAIL (overclaim)** | Active-G counts carry no probability bound in ARX |
| §5.2 cancellation removal | **PASS with nits** | MSB case has P = 1; semi-free-start still applies |
| §5.3 MitM 4/14, saturation, depth 56, diagonal coupling, HD bounds | **PASS (facts) / overclaim (as barriers)** | b = 40 saturates at HR 3; H_const HD 44/42 for words 4..7 |

---

## 7. Complete list of bugs, gaps and overclaims

**Breaks (concrete, reproducible in `attacks.py`):**
1. **§4 #9:** planted 0^512 ↔ 1^512 collision ⇒ EUF-CMA forgery with 1 query (M_i = 0^128 → M* = FF^64 ‖ 0^64; also at \|M\| = 64).
2. **§4 #7:** tweak-changing collision on 0x3 (ctr_f ↔ ctr_f ⊕ 2^31) ⇒ SUF-CMA forgery with 1 query. Tweak-changing second preimages on 0x3 ⇒ EUF.
3. **§4 #4:** contradicted by the spec's own t_sfin bit 63. R ≡ 0 for long messages ⇒ fixed-key CR (2^128) instead of TCR.
4. **§4 #1 (BUFF):** R = IV ⊕ K_v ⇒ μ ≡ 0 ⇒ one signature for all messages.
5. **"K_M = R ⊕ K_v binds K_v":** false. (R ⊕ Δ, K_v ⊕ Δ) preserves μ for every M, so NR fails under μ exposure.

**Specification gaps (must fix):**

6. `t_sfin` undefined; H_SALT root-block tweak undefined; D for N = 1 undefined; opt_rand default undefined; two contradictory H_SALT versions.
7. j field (48 bits) overflows for \|M\| > 2^54 B: leaf/node/t_fin/nibble aliasing (§2.3).
8. Determinism of `ctr_w` unspecified. A randomized ctr_w gives a practical WOTS+C forgery, because FORS roots are re-signed (λ ≈ 0.47 per forest, so reuse is common across q_s = 10^9).
9. 3 spare bits in the 24-bit ctr_w field; no canonical-encoding rule (SUF).
10. 67 B "framing/header" unexplained (SUF risk if not authenticated); editing artefact in §2.1.
11. ctr_f grinding "8-bit or 0-bit" ambiguous (2^-141.77 vs 2^-133.77); 199-bit parse and τ not defined.
12. 0x6 `node` encoding and the direction of layer `l` not defined.

**Proof/claim overclaims:**

13. "Legal RFC 7693 BLAKE2s-7": RFC 7693 is 10 rounds. The assumption is new: an h-keyed, m = 0, 7-round PRF.
14. Lemma 1's supplied verification is tautological (`v_b2 == v_b3` by construction).
15. "Strict standard model (zero ROM)": Theorem 3.3's bound is an ideal-compression bound; no standard-model OW-only WOTS proof is given.
16. "Strict factor-1" TCR: loses q_s (and U) unless a multi-key TCR assumption is stated.
17. The multi-user U = 10^15 claim appears in no theorem; the FORS 2^-130.77 figure is underived.
18. "Every public domain has all 512 bits of v locked": only for honest calls. Verification keys every public call with the adversary's P*, and H_MSG with an adversary-chosen K_M.
19. "Zero free-start attacks": Δh = 0, but h is adversary-chosen in H_MSG (semi-free-start). This matters for MBS, which is ≲ 2^104 because of the 199-bit 0x3 output.
20. The General Simulable-Modification Immunity Lemma is unstated and false with an honest-only Σ. "Σ < 2^-21" is irrelevant.
21. §5: active-G counts presented as security; "published record", "3.0×", "more than double ChaCha record" are non-sequiturs; "exact" should be "model-exact lower bound".
22. §5.2: the MSB case of the counter cancellation has P = 1, not 1/2. "Strips 7 → 6 rounds" is loose.
23. §5.3: the MitM "4/14 barrier" ignores splice-and-cut, initial-structure and biclique techniques. b = 40 saturation (HR 3) is omitted. The H_const HD for words 4..7 is 44/42, not quoted.
24. `verify_phase2_arx.py`: test 4 is the stale 0x63 tail; test 5 is ChaCha14 and irrelevant; the PRF "≥ 25 active G" claim isn't verified by any supplied code (it is true: 25).
25. KeyGen count off by 3 (KDF/K_V and the 2^16 vs 2^16 − 1 node count).

---

## 8. Concrete fixes

1. **H_MSG leaves (kills #9-type attacks and makes the TCR target stricter):**
   * Option (a): cap \|M\| ≤ 2^54 B and widen/relocate j. For example, put ℓ into `b` (b = 64 + ℓ is still unambiguous), or use 58 bits for j with ℓ in a separate field.
   * Option (b): downgrade §4 #9 to "TCR is required for H_MSG". It cannot be immune, because the adversary chooses the TCR targets. Delete the claim.
2. **t_sfin:** define it as `(0x0<<54) | (63<<48) | s` with s ∈ {0 = short, 1 = long}, keeping t < 2^58. Define the root-block tweak as `(0x0<<54) | (D<<48) | 0` with D ≥ 1 even when N = 1, or define D(N = 1) = 1. Delete the pre-correction text.
3. **0x3:** state that ctr_f is adversarial tweak material. Remove 0x3 from #7, or move ctr_f into the message (m = R ‖ μ needs 64 B; switch to a 2-call H_SUBSET, or put ctr_f in `b`). Mandate canonical, minimal ctr_f.
4. **WOTS+C:** mandate ctr_w = the least counter with digest ∈ S_72, verify ctr_w < 2^21, and reject non-canonical encodings.
5. **Signature:** give the exact 6,520-B layout, or shrink it to 6,453 B. Every byte must be either consumed by Verify or required to be zero.
6. **BUFF:** if BUFF is desired, bind K_v *non-malleably*. For example, set μ = H_MSG(R ⊕ K_v; K_v ‖ M), or derive K_M = f(K_v, R, t_KM, 32, 27) at the cost of 1 compression. That removes XOR key-substitution invariance (NR under μ exposure). Also widen the H_SUBSET-derived digest or add μ-binding at the WOTS layer to lift MBS above 2^104, or state MBS ≈ 2^104 explicitly.
7. **Proof hygiene:**
   * Rename Lemma 1's assumption as "PRF security of 7-round BLAKE2s F keyed via h with m = 0".
   * State Theorem 3.3 in the ideal-compression model, or provide a standard-model proof using sm-tcr/sm-ud.
   * Add q_s and U factors.
   * State and prove the Immunity Lemma with Σ = the set of all verifier-reachable inputs.
8. **§5:** present active-G counts as a word-level lower bound only. Add a real probability bound (for example a bit-level SAT/MILP search for best differential and differential-linear characteristics at 3–7 rounds in the fixed-state setting) and cite the reduced-round BLAKE2/BLAKE3 literature. Remove the "record" comparisons.
9. **Tooling:** replace Lemma 1's tautological test with one against an independent SIGMA-scheduled BLAKE2s validated against hashlib (as in `audit1_scripts/lemma1_consts.py`), and add the PRF counter-difference DP (`audit1_scripts/my_dp.c`).

*End of audit #1.*
