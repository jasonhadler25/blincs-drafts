# SLINCS vNext Pre-Freeze Adversarial Audit

**Scope.** This is a paper audit of the draft as written. I ran no experiments. "Sound" means sound relative to the stated structure, and many items are sound only once the blockers are fixed.

**Arithmetic reproduced:**
- signature length (6,656 B)
- `q_max` continuity at H=30
- `g` matrix
- 0x4/0x6/0x8/0x9/0xA/0xB widths
- fold counts 21/5/36/9/40/9
- `KG = 5,079,039` (implies BLAKE3 `g=2`)

---

## 1. BLOCKERS (must fix before freeze)

**B1. Carry-greedy folding is not uniquely defined, and the call counts cannot detect it.**
- At N=144 WOTS (m=72, k=3), two readings give different trees with the same 36 calls:
  - "Carry" reading: 72→24→8→(2 calls + carry 2)→4→(1 call + carry 1)→2→1. That is 24+8+2+1+1 = **36**.
  - "Hash partial remainder now" reading: 72→24→8→(2 calls + one 2-child)→3→1. That is 24+8+3+1 = **36**.
- So the Python check cannot distinguish them, and different implementations would be non-interoperable. It is also unspecified whether the carry is placed at the front or the back.
- **Fix:** freeze normative pseudocode.
  - While m > 1: if m < k, one m-ary call; else emit ⌊m/k⌋ calls over consecutive left-to-right k-tuples, then append the `m mod k` leftovers **at the end, in order**.
  - `step` counts calls in pass-major, left-to-right order starting at 0.
  - Ship test vectors that exercise the 72-leaf path.

**B2. Tweak field bit positions are unspecified.**
- The spec only gives tuples such as `(ℓ, tree_ℓ, leaf_ℓ, b)` with total widths. With no offsets there is no canonical encoding.
- If widths depend on H, a variable-width packing creates cross-field aliasing.
- **Fix:** one global fixed-offset layout per domain, independent of profile. Pack LSB-first, with the last field in the low bits. Widths:
  - `J`: 35
  - `i`: 5
  - FORS `idx`/`b`: 12
  - 0x6 heap: 12 (internal nodes only; see B3)
  - `ℓ`: 2
  - `tree`: 22
  - `leaf`: 14
  - WOTS `b`/`c`: 7
  - `s`: 2
  - `step`: 6
  - 0xB heap: 14

  Every domain then fits in ≤ 53 bits, including N=160, H=35. Serialize the 64-bit tweak as a 64-bit little-endian value for every primitive.

**B3. The heap ranges are wrong or ambiguous.**
- 0x6 states `heap_node ∈ [1, 2^(a+1)−1]`, which includes the leaf indices `2^a..2^(a+1)−1`.
  - An implementer could hash leaves under 0x6 (as heap index `2^a+idx`) instead of 0x5. That gives two incompatible definitions.
- **Fix:**
  - 0x6: `heap_node ∈ [1, 2^a − 1]`. Node `v` hashes `(child 2v, child 2v+1)`. Leaf values come only from 0x5.
  - 0xB: `heap_node ∈ [1, 2^h_ℓ − 1]`. Leaves are the outputs of the final 0xA fold, used verbatim.
  - `heap_node = 0` is invalid.
  - Root is always node 1, including the `h_ℓ = 1` layer at H=15 and H=23, where node 1 is the only internal node.

**B4. Interface contradictions in Π_PRF.**
- Π_PRF is declared with `|X| ∈ {0, 32}`. Yet:
  - `DoubleAB` on 0x3/0xC feeds 64 B (`A||B`).
  - SLINCS-s feeds a variable `|M| ≤ 64` into Π_PRF.
- **Fix:** Π_PRF takes `|X| ∈ {0, 32, 64}` for fixed-length domains. SLINCS-s inputs are handled separately (see B5).

**B5. SLINCS-s has a length-injectivity failure on non-BLAKE3 bindings (a trivial forgery risk).**
- BLAKE3 binds `block_len` inside the compression, so M and M‖0x00 differ.
- BLAKE2s with the tweak in the byte counter, raw SHA-2 compression with data zero-padded into `W[0..7]`, and a zero-padded SHAKE layout do **not** bind length.
  - In those bindings M and M‖0x00 give the same D_msg. A signature on M is then also valid on M‖0x00.
- **Fix:** for every non-BLAKE3 primitive, SLINCS-s := Π_msg itself, i.e. the standard length-padded keyed hash. Otherwise encode `|M|` explicitly (one byte) in a fixed position.
- Also put the mode (full vs. -s) in the profile header (B8), so a full-mode D_msg can never be compared with an -s D_msg.

**B6. Per-primitive byte bindings are undefined, and one may be infeasible.**
- **Dual-pipe SHA-256:** a 64 B Mix64' block fills the whole SHA-256 block. So K (32 B) and the tweak (8 B) must enter through the chaining values.
  - A 256-bit CV cannot injectively encode `(K, t)` in one pipe.
  - The pipe separation must be specified. Identical pipes give `H0⊕H1 = 0`.
  - The "2 compressions" claim must be shown with exact CV/IV formulas.
- **BLAKE2s:** specify where the key goes (CV vs. key block), where the tweak goes (counter vs. parameter block), and the f0/f1 flags.
- **SHA-512/256:** specify the word order (Mix64' lanes are LE, SHA-512 words are BE), where K and the tweak sit in `W[8..15]`, and whether FIPS padding is used. FIPS padding fits: 64+32+8+17 = 121 ≤ 128.
- **SHAKE:** specify FIPS 202 pad vs. raw Keccak-p, the exact lane map for K, the 2× tweak, and X, and the output squeeze order.
- **Π_msg:** must be defined for every primitive.
  - Dual-pipe SHA-256 used as a prefix-keyed MAC (`K‖M`) is length-extendable. That breaks the PRF hop for H_SALT (#153).
- **Fix:** a normative binding table per primitive, with byte-exact KATs.

**B7. The Π_msg length bound is wrong for the SHA-256 and BLAKE2s bindings.**
- `|M| < 2^64 B` exceeds the SHA-256 limit of 2^61 B. Keyed BLAKE2s also loses 64 B of counter to the key block.
- **Fix:** global `|M| < 2^61 B`.

**B8. The profile header (§6) is broken and non-canonical, even in the candidate fix.**
- The 2-bit `gTag` cannot hold 6 values. `d=4` is unreachable (d ≤ 3 everywhere).
- `g` is a function of `(primId, N)`, and `h_ℓ` is a function of H. Encoding them redundantly creates invalid and alias encodings that every implementation must reject.
- There is also no version field, no mode bit, and no endianness rule.
- **Fix:** a canonical 32-bit LE header with all other bits zero, MUST-rejected otherwise:
  - `ver` (4 b)
  - `secCode` (2 b, values {0,1,2})
  - `H−14` (5 b, values 0..21)
  - `primId` (3 b, values 0..5)
  - `mode` (1 b: full / -s)

  Derive d, `h_ℓ` (bottom-first, ℓ=0 = bottom) and g normatively. Reject `(SHAKE128, N ≥ 144)`.

**B9. Key derivation has no domain and does not bind P on the secret side.**
- "`KeyDerive(hdr‖rawSeed)`" has no primitive, domain, or tweak.
- 0x4/0x8 use `|X| = 0`, so FORS and WOTS secrets do not depend on P. If `sk_seed` is reused with a different P, or across profiles, secrets coincide.
  - Across profiles with g=1, an N=144 secret is a **prefix** of the N=160 secret.
  - The adversary recomputes the victim's leaves under P₂ and forges.
- **Fix: define 0xD** as `sk_seed* = Π_PRF(rawSeed, A = P, B = hdr‖0^28, 0xD)` (single call).
  - All of 0x4, 0x8 and 0xC use `sk_seed*`.
  - When keys are seed-derived, P itself must be derived under 0xD with a different index, so P is profile-bound automatically.

**B10. The key used by each domain is never stated.**
- **Fix:** a normative table.

  | Domain(s) | Key |
  |---|---|
  | 0x1, 0x2, 0x5–0xB | P |
  | 0x4, 0x8, 0xC | `sk_seed*` |
  | 0x3 | `sk_prf` |
  | 0x0 | `K_salt` (H_SALT) / `K_msg` (H_MSG) |
  | 0xD | `rawSeed` |

  K_msg and K_salt are never used outside 0x0.

**B11. The 0x1 encoding is specified two ways, and the profile is not bound.**
- The spec gives both "keyed 48/50/52 B" and `DoubleAB 64 B`.
- **Fix:** freeze `B = PK.root ‖ hdr(4 B) ‖ 0^(28−n)`. This fits for all n (16+4, 18+4, 20+4 ≤ 32), with `A = R`.
- Also freeze: VK = `hdr ‖ P ‖ root` (36+n B), or a mandatory OID-to-hdr mapping.

**B12. The message-index extraction from X is unspecified.**
- X (256 b) must yield `J` (H bits) and k·a FORS indices.
- Budget: N=160, H=35 uses 35 + 216 = **251 of 256 bits** (OK, 5 spare).
- **Fix:** specify the bit order (LE bit-stream, J first, then `i = 0..k−1`), and require the unused high bits to be ignored rather than checked.

**B13. Constant-sum WOTS encoding is not in the spec.**
- An injective ranking from n-byte values into `{0..4}^L` with fixed sum is required, together with a proof that the number of codewords is ≥ 2^N for (L, S) = (64, 89), (72, 99), (81, 105).
- I did not verify these counts. Freeze the unranking algorithm and the count proof (in Lean).

---

## 2. HIGH-PRIORITY DESIGN QUESTIONS

1. **0xD.** It is needed, as the profile and P binder for secrets (B9). With it:
   - 0xC (`A=P, B=0`) becomes partly redundant. Keep 0xC only for FIPS-style imports where `(sk_seed, sk_prf, P)` are supplied separately.
   - Decide now.

2. **P_prof vs. sk_seed_prof.** Choose **sk_seed_prof**, plus profile-bound P at generation.
   - Deriving P_prof at verify time adds a call and a non-uniform THF key for no gain.
   - Duplicate P across honest keys is then only an ω-multi-target factor, not a break.

3. **DoubleAB on 0x3/0xC (PRF domains, secret key).** It is pure waste. A single PRF call is already a PRF, and `out = F₁(y‖A) ⊕ y` with B=0 adds nothing provable. Drop it, or keep it only for uniformity with an explicit "no proof credit" note.

4. **DoubleAB on 0x1/0x2 (public key).**
   - It gives no generic improvement: 256-bit output, so collisions stay at 2^128.
   - Collision resistance of `out` does **not** reduce to collision resistance of F. A collision with `y ≠ y'` needs `F₁(u) ⊕ F₁(u') = y ⊕ y'`, which is an XOR-collision property.
   - Decide whether it is a heuristic hardener (cost +2 verify calls) or should be dropped. Either way, ITSR must be stated for the **composite** `X = DAB(Π_msg(DAB(R, root‖hdr), M), R)`.

5. **Mix64' vs. 0x4/0x8.** These are moot: `|X| = 0`, so there is nothing to mix. More importantly, Mix64' is an unkeyed bijection, so it is **provably neutral**. It can neither help nor hurt any TCR/PRE/UD reduction. Freeze-relevant, but carry no proof credit, and drop the "R0_Col ceiling" discussion from normative text.

6. **PK.root in 0x1 vs. ITSR.**
   - The ordering concern is not real. KeyGen, including the root, always precedes signing, and the reduction knows sk.
   - The real issue is that standard-model ITSR has a challenger-sampled key, while `(P, root‖hdr)` is not uniform.
   - **Fix:** define **ITSR-ctx**: the challenger samples P; A commits a context `c = root‖hdr` once per user; then queries proceed. Alternatively, prove ITSR for the composite in the (Q)ROM.
   - Multi-user ITSR must be indexed by `(P, c)`. Add a `U²/2^257` term for honest P collisions.
   - For the ω=2 duplicate-P/different-root case: K_msg differs per root, so the ITSR instances are distinct. The SM-TCR multi-target factor rises by ω for THF instances that share P.

7. **"Rem. online" (U·C_top vs. U·C_all).** The term is undefined in the draft; define it.
   - Root-in-0x1 changes only H_msg (the ITSR term), not the THF target sets.
   - So keep U·C_top for the targets fixed offline at keygen and U·C_all for the rest, unchanged.
   - Do not count 0x1/0x2 as SM-TCR targets.

8. **Security claim for N = 144/160.** K_msg, D_msg, X and R are all 256 bits. That caps non-repudiation, message-bound (BUFF) and malicious-signer collision properties at 2^128 classical. Claim the higher levels only for EUF-CMA and multi-target, and state this explicitly.

9. **SHAKE Row-0 tweak duplication vs. BLAKE3.** Duplication is harmless because the encoding stays injective, but it is purely heuristic and primitive-specific. Freeze the exact lane map or drop it; do not leave it optional.

10. **32-bit header vs. tweak bits [63:58].**
    - The 6 free bits cannot hold (N, H): 2 + 5 = 7 bits.
    - Keep the profile out of the tweak and bind it through 0xD (secret side) and 0x1/VK (public side).
    - Bits [63:58] must be 0, MUST-checked.

---

## 3. SUBTLE EDGE CASES CHECKED

| Item | Verdict |
|---|---|
| **H = 14** (d=1) | `tree_0 = 0`, `J < 2^14`, `q_max = 1000`. Sound. |
| **H = 15 / 23** (`h_ℓ = 1` bottom) | Heap has only node 1. Sound with B3. |
| **H = 22 → 23** | d changes 2 → 3, so `ℓ` widths must be fixed (B2). |
| **H = 30** | Both `q_max` formulas give 10^9. Sound. |
| **H = 35** | 0x6 heap: 51/52/53 b fits. With internal-only heap (12 b), 52 b max. Legacy `(h,u)` overflows: N=144 H=35 is 55 b, N=160 H=34..35 is 55–56 b. Heap is mandatory, and **H ≤ 35 is a hard cap**. |
| `h_ℓ` widths | ≤ 14 everywhere. A 5-bit field is fine but redundant (B8). |
| Heap `heap_node = 0` vs. 1, root vs. leaf | Broken as written (leaf range included); fixed by B3. |
| **2-child vs. 3-child zero padding** | `(c0,c1)` and `(c0,c1,0^n)` produce the **same** 64 B block. Sound **only because** arity is a deterministic function of `(dom, step, profile)`. A cross-profile alias (n=18 vs. n=20 under the same P and tweak) exists if P is reused, which B9/B11 remove. Add a spec sentence: "arity is a function of tweak + profile". |
| **Mix64' across 0x5..0xB** | Applies uniformly to the 1-child (0x5/0x9), 2-child (0x6/0xB) and k-child (0x7/0xA) domains. It is bijective (Feistel form; the inverse is immediate), so cross-arity and cross-domain separation rests entirely on dom plus the pad rule. No new ambiguity. Must specify LE lane load and the `rotl128` semantics. |
| DoubleAB, B=0, on 0x3/0xC | Not stronger, just extra calls (§2.3). |
| Pass 0/1 cross-domain | Distinct: payload is 0 except bit 53 in DoubleAB domains; dom differs from 0x0. 0x0 counters may set bit 53, but dom=0 separates them. **No collision** with 0x1/2/3/C/D or SLINCS-s. |
| BLAKE3 flags `0x1B` + counter | Sound: `CHUNK_START\|END\|ROOT\|KEYED` at counter 0 equals standard keyed BLAKE3 for 0..64 B, since `block_len` is bound. Note: `Π_THF(K,X,t)` = keyed-BLAKE3-XOF(K,X) block t. This is fine because K_msg/K_salt are only used at dom 0 and P only at dom ≠ 0, but write it down. Π_msg chunk counters `< 2^54` match the dom-0 field exactly. |
| SLINCS-s on SHA-2 / BLAKE2s / SHAKE | **Broken** without length binding (B5). |
| `g` packing | 5 bits holds `g ∈ {1,2,6,7,8,10}`, but `g` should not be encoded (B8). |
| Hidden-state formula | As written, `L_out ≤ W − 2N` gives 1344 b for SHAKE256, which exceeds the 1088 b rate. Restate as `g = ⌊min(rate, W − 2N)/N⌋`, which reproduces 8/7/6 and 10. 0x3/0xC 256-bit outputs are never revealed, so they are outside the rule. Sound. |
| Root-in-0x1 exclusive ownership | Forging needs a fixed point `root* = root'`, about 2^N work. Omitting the root gives a 1-call replay. Root-in-0x1 is confirmed necessary. |
| Verifier delta | DoubleAB adds exactly +1 call each on 0x1/0x2, i.e. **+2**. The table shows +3; reconcile the accounting. |

---

## 4. MINIMAL vNext FREEZE DELTA

**Folding and tweaks**
- [ ] Normative carry-greedy pseudocode: carry at end, pass-major `step` numbering, plus a 72-leaf KAT (B1).
- [ ] Fixed global per-domain bit offsets; tweak serialized as u64 LE; bits [63:58] = 0, MUST-reject otherwise (B2).
- [ ] Heap ranges: 0x6 `[1, 2^a−1]`, 0xB `[1, 2^h_ℓ−1]`, 0 invalid, root = 1, leaves only from 0x5 / final 0xA (B3).

**Interfaces and bindings**
- [ ] Π_PRF accepts `|X| ∈ {0,32,64}` (B4).
- [ ] Non-BLAKE3 SLINCS-s := standard Π_msg, or explicit length; mode bit in the header (B5).
- [ ] Byte-exact binding table and KATs for all 6 primitives, including Π_msg. Resolve the dual-pipe SHA-256 key/tweak placement, or drop it (B6).
- [ ] `|M| < 2^61 B` (B7).

**Header, keys, and VK**
- [ ] Canonical 32-bit LE header `(ver, secCode, H−14, primId, mode)`, with everything else derived; reject `SHAKE128 @ N ≥ 144` (B8).
- [ ] 0xD := `sk_seed* = Π_PRF(rawSeed, P ‖ hdr‖0^28, 0xD)`; P derived under 0xD when seed-derived (B9).
- [ ] Domain-to-key table (B10).
- [ ] 0x1: `B = root ‖ hdr ‖ 0-pad`; VK = `hdr ‖ P ‖ root` (B11).

**Encodings**
- [ ] Freeze the X → (J, FORS indices) bit extraction (B12).
- [ ] Freeze the constant-sum unranking and the count ≥ 2^N proof (B13).

**Design decisions**
- [ ] Drop DoubleAB on 0x3/0xC. Keep it on 0x1/0x2 as heuristic only, or drop it entirely.
- [ ] Mark Mix64' and the SHAKE Row-0 duplication as non-normative for proofs; freeze their exact form.

**Proofs and claims**
- [ ] Restate ITSR as ITSR-ctx (P from the challenger, committed `root‖hdr`) for the composite H_msg. Add the `U²/2^257` P-collision and ω-sharing terms. Define "Rem. online" explicitly.
- [ ] State that the 256-bit internals cap BUFF and non-repudiation at 128 bits for every N.
