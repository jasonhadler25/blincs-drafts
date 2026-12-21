Here is the adversarial audit of the SLINCS vNext pre-freeze draft.

---

## 1. BLOCKERS (Must Fix Before Freezing)

### B1. Missing Byte-Level Bit-Packing & Primitive Bindings (Interoperability Blocker)
The draft leaves **five wire/implementation-critical encodings unspecified**, making independent interoperable implementations impossible:
1. **Tweak bit-field layout (`0x4–0xB`):** Exact bit offsets/widths of `(J, i, b)`, `(J, i, idx)`, `(J, i, heap_node)`, `(J, step)`, `(ℓ, tree_ℓ, leaf_ℓ, ...)` inside bits `[53:0]` are omitted.
   - **Trap:** If `tree_ℓ` and `leaf_ℓ` are packed as separate fixed-width fields (`max(tree_ℓ)` + `max(leaf_ℓ)`), then `d = 4` (permitted by `dCode 2b`) can **overflow 54 bits** (e.g., `H=35, hs=[1,10,10,14]` gives `34 + 14 + 2 + 7 + 2 = 59 b > 54 b` on `0x9`).
   - **Fix:** Pack `(tree_ℓ << h_ℓ) | leaf_ℓ` as a single `≤ H`-bit (≤ 35-bit) layer-leaf index, and freeze exact MSB/LSB bit positions for every domain.
2. **Carry-greedy folding (`0x7`, `0xA`) remainder order:** On `SLINCS-144` WOTS (`m = 72`, `k = 3`), Pass 3 hashes `2` full 3-tuples and carries `2` leaves; Pass 4 hashes `1` full 3-tuple and carries `1` leaf. The spec does **not** state whether carried nodes are appended *after* newly hashed outputs (`[y_0, y_1, x_6, x_7]`) or prepended *before* them (`[x_6, x_7, y_0, y_1]`).
   - **Fix:** Explicitly specify `next_layer = hashed_outputs || carried_tail` (or vice versa) with a test vector for `m = 72, k = 3`.
3. **`Mix64'` `rotl128` byte direction:** Interpreting 16 bytes as a little-endian `u128` means `rotl128(x, 8*s)` shifts byte `i` to `(i + s) mod 16` (`out[j] = in[(j - s) mod 16]`), which is the **opposite** of rotating a byte array left.
   - **Fix:** Specify `out[j] = in[(j - s) mod 16]` explicitly alongside a 64-byte KAT.
4. **Primitive-specific `(K, X, t)` layouts:** The draft does not define how `(K, X, t)` maps into `BLAKE2s`, `SHA-512/256`, `Dual-pipe SHA-256` (including how the two pipes `H0, H1` are domain-separated so `H0 ⊕ H1 ≠ 0`!), `SHAKE256`, and `SHAKE128` (e.g., Row-0 `(0,0)/(1,0)` tweak duplication + `K` + `X` + `0x1F` suffix, and whether `|X| = 0` on `0x4/0x8` omits `X` or pads 64 zero bytes).
   - **Fix:** Freeze a normative 1-table primitive-binding appendix before tagging.
5. **`0x8` erroneously included in `Mix64'` range:** Section 4 (and the matrix) says *"For `0x5–0xB`, zero-pad ... apply `Mix64'`"*, which includes `0x8` (`WOTS_PRF`, `Π_PRF`, `|X| = 0`). Even though `Mix64'(0) = 0`, changing `|X| = 0` to `|X| = 64` changes `block_len` on BLAKE3 and padding on SHA-2/SHAKE.
   - **Fix:** Change `0x5–0xB` to `0x5–0x7, 0x9–0xB` everywhere.

### B2. `SLINCS-s` (`|M| ≤ 64 B`) Length-Padding Forgery Trap on Non-BLAKE3 Primitives
On keyed BLAKE3, `counter = 0, flags = 0x1B` natively encodes `block_len = |M| ∈ [0..64]`, so `SLINCS-s` is **identical** to `Π_msg(K, M)` for `|M| ≤ 64 B`.
- **Trap:** On `BLAKE2s`, `SHA-512/256`, `Dual-pipe SHA-256`, and `SHAKE`, `Π_THF` / `Π_PRF` for `0x5–0xB` zero-pad inputs to 64 B. If `SLINCS-s` routes `M` through a fixed-length zero-padded `Π_PRF`/`Π_THF` without encoding `|M|`, then `M = ""`, `M = 0x00`, and `M = 0x00^64` produce the **exact same signature** (trivial 0-query forgery). Furthermore, if `SLINCS-s` produces a *different* output than `Π_msg` on `|M| ≤ 64 B` for non-BLAKE3 primitives, you create an unauthenticated mode split.
- **Fix:** Normatively define `Π_msg(K, M)` for **all** `|M| < 2^64` (never zero-padding `M`; never applying `Mix64'`), and specify `SLINCS-s` strictly as an **implementation fast-path** (identical output to `Π_msg(K, M)` for `|M| ≤ 64 B`), NOT a distinct signature equation.

### B3. Profile Header & Cross-Profile `P`-Reuse Break (`H = 15..22` / `H = 23..35`)
1. **Header flaw (already noted) + `primId` starvation:** The 21-bit header fails on `g ∈ {1,2,6,7,8,10}` and `d = 4`. Even the 32-bit candidate only gives `primId` 3 bits (8 slots, with 6 already consumed). You have 28 bytes of headroom in a 64-byte block — use a **48-bit or 64-bit header** (`secCode`, `d`, `h0..h3`, `g`, `primId (8b)`, `reserved = 0`) with canonical `h_ℓ = 0` for `ℓ ≥ d`.
2. **`KeyDerive` is undefined:** Neither the function nor its domain tag is specified.
3. **Cross-profile `P`-reuse collision:** If `P` is **not** profile-bound, then **every** `H ∈ [15..22]` (`hs = [H-14, 14]`, `d = 2`) shares **100% identical tweaks** on the entire top layer (`ℓ = 1, tree_1 = 0`, `0x9/0xA/0xB`), and **every** `H ∈ [23..35]` (`hs = [H-22, 8, 14]`, `d = 3`) shares identical tweaks on layers `ℓ = 1, 2`. Under a shared `P` (or maliciously reused `P` in BUFF/multi-profile), `Π_THF(P, ·, t)` targets collide across profiles and `0x1` does not distinguish profiles.
- **Fix:**
  - Define `0xD` (`PROFILE_KDF`) canonically (or assign `0xD` for `sk_seed_prof` and `0xE` for `P_prof`).
  - Derive `P_prof = F(P, pad64(hdr), 0xE)` (1 call in `KeyGen`/`Sign`/`Verify`; `+0.3%` on `Ver`, zero `PK` wire bloat) AND pack `hdr` into the 12–16 unused zero bytes of `B = PK.root || hdr || 0...0` in `0x1` (`DoubleAB`). Putting `hdr` in `0x1` also eliminates the `2^{128}` birthday collision on 256-bit `P_prof` at `N = 160` for cross-profile BUFF!

### B4. Hidden-State Formula `L_out ≤ W - 2N` Is Literally Violated at `N = 144, 160`
In Section 2, `BLAKE3`, `BLAKE2s`, `SHA-512/256`, and `Dual-pipe SHA-256` have `W = 512` and native output `L_out = 256`.
- At `N = 144`: `W - 2N = 224 < 256`.
- At `N = 160`: `W - 2N = 192 < 256`.
The actual security invariant holds because only `g · N` bits are revealed (`g = 1` -> `144` or `160` bits revealed, leaving `368 ≥ 288` and `352 ≥ 320` hidden bits).
- **Fix:** State the normative rule as **`g = floor(min(L_prim, W - 2N) / N) ≥ 1`** (requiring `g · N ≤ W - 2N` and, for sponges, `c ≥ 2N`), and explicitly mandate discarding the unused `L_prim - g · N` trailing bits.

### B5. `0xD` Left Open / Undefined & `0x6`/`0xB` `heap_node` Range Error
- **`0xD`:** Must either be normatively defined (e.g., `PROFILE_KDF`) or explicitly dropped and reserved (`0xD–0xF` reserved).
- **`0x6`/`0xB` `heap_node`:** The draft states `heap_node ∈ [1, 2^(a+1)-1]` (`a+1` bits). In a 1-indexed binary heap of height `a`, nodes `2^a .. 2^(a+1)-1` are **leaves** (hashed by `0x5`, never `0x6`), while internal nodes are **`1 .. 2^a - 1`** (`a` bits, with root = `1`, left child = `2*heap_node`, right child = `2*heap_node + 1`).
  - **Fix:** Restrict `heap_node ∈ [1, 2^a - 1]` (`a` bits for `0x6`, `h_ℓ` bits for `0xB`). This also saves 1 bit in the tweak budget (`50/51/52 b` max at `H = 35`).

### B6. `PK.root`-in-`0x1` Breaks the Existing 1-Stage `ITSR` Game Statement
In the EUF-CMA → ITSR reduction, the reduction `B` receives `P_1, ..., P_U` from the ITSR challenger and must compute `PK.root_u` (via `KeyGen`, cost `U · C_top`) *before* `0x1` can be evaluated. A 1-stage ITSR game where the challenger evaluates `0x1` without receiving `PK.root_u` from `B` will **not compose** in Lean.
- **Fix:** Restate `ITSR` as a **2-stage game**:
  1. Challenger samples `P_1, ..., P_U` and sends them to `B`.
  2. `B` commits fixed per-user context strings `root_1, ..., root_U ∈ {0,1}^N` to the challenger.
  3. Challenger answers signing queries using fresh uniform `R` in `0x1(P_u, R, pad32(root_u))`.
  - **Soundness check:** Allowing `B` to choose `root_u` after seeing `P_u` does **not** weaken ITSR in the ROM (honest queries use fresh 256-bit `R` sampled *after* `root_u` is committed, and the forgery already lets the adversary choose `R*` adaptively). Setup cost remains `U · C_top` (not `U · C_all`), and `#153` (honest salt) + `#155` (classify-before-UD) are completely unaffected.

---

## 2. HIGH-PRIORITY DESIGN QUESTIONS

1. **`0xD` vs. `0x3`/`0xC`:** Use `0xD` for `sk_seed_prof = DoubleAB(raw_sk_seed, pad32(hdr), 0, 0xD)` (secret-only, `Π_PRF`) and `0xE` for `P_prof = F(P, pad64(hdr), 0xE)` (public, `Π_THF`), keeping `0xF` reserved. Keep `B = 0` in `0x3` and `0xC` — since `sk_prf` already depends on `sk_seed_prof` and `P`, `B = 0` is clean and non-degenerate.
2. **256-bit `K_msg` / `X` BUFF-CEO Ceiling at `N = 160`:** Because `K_msg` and `X` are 256 bits, classical BUFF Exclusive Ownership (finding two keys `(PK_1, PK_2)` verifying the same `(M, σ)` via collision on `K_msg` or `X`) caps at `2^{128}` work, even at `SLINCS-144` and `SLINCS-160` (while EUF-CMA remains `144`/`160`-bit). Decide whether to document this 128-bit BUFF-CEO ceiling explicitly (recommended, matches standard practice) or widen `K_msg`/`X` at `N > 128`.
3. **Header Size (32-bit vs. 64-bit) & `d = 4`:** Either drop `d = 4` from the header (`d ∈ {1, 2, 3}` covers all `H ∈ [14..35]`) OR keep `d = 4` with the `(tree_ℓ << h_ℓ) | leaf_ℓ` packing from B1. Regardless, use a **64-bit (8-byte)** header (`8 + 32 = 40 B ≤ 64 B`) so `primId` gets 8 bits and future flags/versions have room.
4. **Canonical `VK` format:** Keep `PK = P || root` (`48/50/52 B`) out-of-band OID-typed (like FIPS 205), relying on `P_prof` + `hdr`-in-`0x1` for cryptographic profile binding with zero wire overhead.
5. **`SHAKE` Row-0 Tweak Duplication vs. `Mix64'`:** Decide whether `SHAKE256`/`SHAKE128` ALSO apply `Mix64'` on `0x5–0x7, 0x9–0xB` or skip `Mix64'` (relying on Keccak's `θ/ρ/π` diffusion + Row-0 tweak duplication). Applying `Mix64'` uniformly across *all* primitives simplifies the spec and proof at negligible cost (pure XOR + byte-rotates on 64 B).

---

## 3. SUBTLE EDGE CASES CHECKED & FOUND SOUND (or Broken!)

| Edge Case | Verdict | Analysis |
|---|---|---|
| **`H = 14, 15, 22, 23, 30, 35` & `h_ℓ` widths** | **SOUND** (with B1 packing) | `H=14: [14]`, `H=15: [1,14]` (`h_0=1` has 2 leaves, 1 internal node `heap_node=1`, auth path length 1 — clean), `H=22: [8,14]`, `H=23: [1,8,14]`, `H=30: [8,8,14]` (`6656 B` exact), `H=35: [13,8,14]`. Also verified `X` (256 b) parsing for `(J, md)`: `H + k·a` at `H=35` is `211 b` (`N=128`), `233 b` (`N=144`), and **`251 b ≤ 256 b`** (`N=160`, 5 bits spare!). |
| **1-indexed heap on `0x6` & `0xB`** | **SPEC BUG (B5)** | Parent nodes are `1..2^a - 1` (`a` bits), NOT `1..2^(a+1)-1` (`a+1` bits). Fixing this avoids leaf/node confusion and saves 1 bit (`50/51/52 b ≤ 54 b` at `H=35`). `heap_node = 0` is never used. |
| **`k = ⌊64/n⌋` carry-greedy remainder ambiguity** | **SOUND** (security) / **AMBIGUOUS** (spec, B1) | Within any fixed profile, `(dom, step)` uniquely determines arity `r` (`SLINCS-128` & `SLINCS-160` WOTS have no remainder; `SLINCS-144/160` FORS has `r=2` only at `step=8`; `SLINCS-144` WOTS has `r=2` only at `step=35`). Zero-padding `r=2` vs `r=3` cannot collide within a profile because `step` is in the tweak. However, carry append vs. prepend order on `m=72` MUST be specified. |
| **`Mix64'` on `0x5–0xB`** | **MINOR BUG (B1)** | Sound and bijective on `0x5–0x7, 0x9–0xB` (zero cross-domain or cross-arity ambiguity because `dom` and `step` are in the tweak). Must exclude `0x8` (`|X|=0`) and specify `rotl128` byte-index order. |
| **`DoubleAB` with `B = 0` on `0x3`/`0xC` & Pass 0/1 collisions** | **SOUND** | With `B = 0`, Pass 1 evaluates `F(K, y \|\| A, t \| 2^53) ⊕ y`, which is non-degenerate even when `A = 0` (deterministic `opt_rand = 0`). Domains `0x1, 0x2, 0x3, 0xC, 0xD` occupy bits `[57:54]`, completely disjoint from `0x0` and `0x4–0xB`; bit 53 cleanly separates Pass 0 and Pass 1. |
| **`PK.root`-in-`0x1` + `ITSR` + `Rem. online` (`ω = 2`)** | **PROOF GAP (B6)** | Needs 2-stage `ITSR` with committed `root_u`. Under `ω = 2` duplicate `P` with `root_u ≠ root_v`, `PK.root`-in-`0x1` actually **improves** separation (different `K_msg` keys). Online setup stays `U · C_top`. |
| **`SLINCS-s` (`t = 0`) + `Mix64'` + `DoubleAB` + BLAKE3 `0x1B` vs SHA-2/SHAKE** | **BROKEN IF SEPARATE (B2)** | Safe on BLAKE3 only because `flags = 0x1B` + `block_len = |M|` matches `Π_msg`. On non-BLAKE3 primitives, zero-padding variable-length `M` causes 0-query forgeries; `SLINCS-s` must be defined strictly as an identical-output fast-path of `Π_msg`. |
| **Profile header packing & `g` / `primId` / `d`** | **BROKEN (B3)** | 21-bit header cannot encode `g ∈ {1,2,6,7,8,10}` or `d=4`; 32-bit candidate starves `primId` (3 bits for 6 primitives). Upgrade to 64-bit header, derive `P_prof`, and embed `hdr` in `0x1`'s `B` padding. |

---

## 4. MINIMAL RECOMMENDED vNext FREEZE DELTA

Before tagging `SLINCS vNext Frozen`, apply these exact changes:

- [ ] **Fix hidden-state rule (Section 2):** Replace `L_out ≤ W - 2N` with `g = floor(min(L_prim, W - 2N) / N) ≥ 1` (and `c ≥ 2N` for sponges), explicitly discarding trailing `L_prim - g·N` bits.
- [ ] **Fix `SLINCS-s` (Section 2):** Define `SLINCS-s` strictly as an output-identical fast-path of `Π_msg(K, M)` for `|M| ≤ 64 B` (never zero-padding `M`, never applying `Mix64'`).
- [ ] **Freeze tweak bit layout & heap bounds (Section 3):**
  - Specify exact bit offsets for `0x4–0xB`; pack `(tree_ℓ << h_ℓ) | leaf_ℓ` as a single `≤ 35`-bit field.
  - Tighten `0x6`/`0xB` `heap_node` to internal nodes `[1, 2^a - 1]` / `[1, 2^{h_ℓ} - 1]`.
  - Assign `0xD` = `SK_PROFILE_KDF` (`Π_PRF`, `DoubleAB`) and `0xE` = `PK_PROFILE_KDF` (`Π_THF`); reserve `0xF`.
- [ ] **Fix `Mix64'` & `KFold` specs (Section 4):**
  - Change `0x5–0xB` to `0x5–0x7, 0x9–0xB` (excluding `0x8`).
  - Specify `rotl128(x, 8*s)` as `out[j] = in[(j - s) mod 16]` + include KAT.
  - Specify carry-greedy remainder placement (`next = hashed || carried`) + KAT for `m = 72, k = 3`.
- [ ] **Upgrade profile binding (Section 6):**
  - Use a canonical 64-bit header `(secCode 2b, dCode 2b, h0..h3 5b×4, g 5b, primId 8b, reserved 27b = 0)` with unused `h_ℓ = 0`.
  - Derive both `sk_seed_prof` (`0xD`) and `P_prof` (`0xE`), and pack `B = PK.root || hdr (8 B) || 0...0` in `0x1` (`20 + 8 = 28 B ≤ 32 B` for all `N`).
- [ ] **Add normative primitive-binding appendix:** Freeze exact byte layouts for `BLAKE3`, `BLAKE2s`, `SHA-512/256`, `Dual-pipe SHA-256` (including pipe separation), `SHAKE256`, and `SHAKE128`, plus exact `X → (J, md)` bit extraction.
- [ ] **Update Lean `ITSR` game (Section 7):** Restate `ITSR` as a 2-stage game (`P_1..P_U` → `B` commits `root_1..root_U` → signing queries), and document the `2^{128}` BUFF-CEO collision ceiling for `N = 144, 160`.
