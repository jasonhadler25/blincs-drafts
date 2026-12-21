# SLINCS vNext — Pre-Freeze Specification Draft (for Adversarial Audit)

*Private working draft synthesizing `#145, #146, #150, #152–#157` + Lean 4.36.0 `vnext-general` (17 modules). Goal: find EVERY ambiguity, edge case, cross-profile collision, tweak overflow, padding bug, or proof gap BEFORE freezing the definition.*

## 1. Profiles & Parameters
Supported parameter sets (`N ∈ {128, 144, 160}`, byte width `n = N/8 ∈ {16, 18, 20}`, Winternitz `w = 5`, constant-sum `WOTS-MT` without checksum):

| Profile | `N` (b) | `n` (B) | `k` (FORS) | `a` (FORS h) | `L` (WOTS) | `S` (ver sum) | Fold arity `⌊64/n⌋` | `q_W, q_F` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `SLINCS-128` | 128 | 16 | 16 | 11 | 64 | 89 | 4 (64 B) | 21, 5 |
| `SLINCS-144` | 144 | 18 | 18 | 11 | 72 | 99 | 3 (54 B) | 36, 9 |
| `SLINCS-160` | 160 | 20 | 18 | 12 | 81 | 105 | 3 (60 B) | 40, 9 |

Hypertree height `14 ≤ H ≤ 35` selected from design budget `q̂`:
- `q_max(H) = floor(10^(3(H-6)/8))` for `14 ≤ H ≤ 30` (integer test `q̂^8 ≤ 10^(3(H-6))`).
- `q_max(H) = 10^9 · 2^(H-30)` for `31 ≤ H ≤ 35`.
- Heights: `[14]` (`H=14`); `[H-14, 14]` (`15 ≤ H ≤ 22`); `[H-22, 8, 14]` (`23 ≤ H ≤ 35`).
- Top layer always has height `14`. (`d ∈ {1, 2, 3}` for all `N=128` budgets; `N=144, 160` at `[8,8,14]`.)
- Wire signature length: `32 + n * (k*(1 + a) + d*L + H)` bytes (`6,656 B` at `N=128, H=30`).
- Verifying key: `PK = P || root` (`32 + n` bytes: `48 / 50 / 52 B`).

## 2. Three-Primitive Interface & Hidden-State Rule (`Option B` + `#152`)
All three roles take a 256-bit key:
- `Π_PRF(K, X, t)` (secret-only: `KeyGen`/`Sign`; `|X| ∈ {0, 32}` B; domains `0x3, 0x4, 0x8, 0xC, 0xD`).
- `Π_THF(K, X, t)` (public-keyed; `|X| ≤ 64` B; domains `0x1, 0x2, 0x5–0x7, 0x9–0xB`).
- `Π_msg(K, M)` (variable-length `|M| < 2^64` B; raw message only: `H_SALT`, `H_MSG`).
- **Hidden-state / grouping rule (`0x4, 0x8`):** Primitive with internal state width `W` sets revealed width `L_out ≤ W - 2N` (sponge capacity `c ≥ 2N`) and emits `g = floor(L_out / N) ≥ 1` contiguous `n`-byte secrets per call. Within any FORS tree or Winternitz key, secret `ν` (`ν < 2^a` in FORS, `ν < L` in WOTS) takes `call = floor(ν / g)` in the tweak and `n`-byte slice `slot = ν mod g`. Unused trailing bytes (`L_out mod N`) and unused slices in the final group are discarded; groups never cross trees or keys.
  - `BLAKE3`, `BLAKE2s`, `SHA-512/256` (`W=512, 256b`): `g = 2, 1, 1`.
  - Dual-pipe `SHA-256` (`H0 ⊕ H1`, 2 compressions, `W=512, 256b`): `g = 2, 1, 1`.
  - `SHAKE256` (`W=1600, c=512, rate=1088b`): `g = 8, 7, 6`.
  - `SHAKE128` (`W=1600, c=256, rate=1344b`): `g = 10` at `N=128` only (fails `N=144,160`).
  - Excluded: 1-comp `SHA-256`, 64 B `SHA-512`, 64 B `BLAKE3` XOF (`0` hidden bits).
- **SLINCS-s (`|M| ≤ 64 B`):** Replaces `Π_msg` with `Π_PRF(K_salt, M, 0)` and `Π_THF,32(K_msg, M, 0)` at tweak `0` (`dom = 0x0`). On keyed BLAKE3, counter `0` with flags `0x1B` matches keyed BLAKE3 on all `0..64 B`.

## 3. Unified 58-Bit Tweak Layout (`dom` in bits `[57:54]`, bits `[63:58] = 0`)
Payload occupies bits `[53:0]` (54 bits max). Bit 53 is reserved for the `DoubleAB` pass flag (`0` = Pass 0, `1` = Pass 1) on domains `0x1, 0x2, 0x3, 0xC, 0xD`:
- `0x0`: raw `Π_msg` chunk counters (`< 2^54`) and `SLINCS-s` tweak `0`.
- `0x1` (`K_MSG`, `Π_THF`, `DoubleAB`): `A = R (32 B)`, `B = pad32(PK.root) (32 B)` → `K_msg (32 B)`. (Note: binds `PK.root` into `H_msg` for BUFF exclusive ownership! Keyed `0x1` is `48/50/52 B ≤ 64 B`; `DoubleAB` pads `PK.root` to 32 B = `64 B` exact.)
- `0x2` (`H_MSG_FIN`, `Π_THF`, `DoubleAB`): `A = D_msg (32 B)`, `B = R (32 B)` → `X (32 B)`.
- `0x3` (`KDF_SALT`, `Π_PRF`, `DoubleAB`): `A = opt_rand (32 B)`, `B = 0 (32 B)` → `K_salt (32 B)`. *(Wait: is `B = 0` or `B = sk_prf` or is `0xD` separate? Audit this!)*
- `0x4` (`FORS_PRF`, `Π_PRF`, `|X|=0`): `(J, i, b)` — `J < 2^H`, `i < k`, `b < ceil(2^a / g)`. Worst `g=1, H=35`: `50/51/52 b ≤ 54 b`.
- `0x5` (`FORS_LEAF`, `Π_THF`, `Mix64'`): `(J, i, idx)` — 1-child (`n` B zero-padded to 64 B).
- `0x6` (`FORS_NODE`, `Π_THF`, `Mix64'`): `(J, i, heap_node)` — 1-indexed binary heap (`heap_node ∈ [1, 2^(a+1)-1]`, `a+1` bits); 2-child (`2n` B zero-padded). Worst `H=35`: `51/52/53 b ≤ 54 b`! (Note: legacy `(h, u)` overflows 54 b at `N=144, H=35` and `N=160, H=34..35`.)
- `0x7` (`FORS_FOLD`, `Π_THF`, `Mix64'`): `(J, step)` — `step < q_F` (4 bits); `≤ k_arity` children (`k_arity = ⌊64/n⌋`). Max `39 b ≤ 54 b`.
- `0x8` (`WOTS_PRF`, `Π_PRF`, `|X|=0`): `(ℓ, tree_ℓ, leaf_ℓ, b)` — `b < ceil(L / g)`. Worst `g=1, H=35`: `44/45/45 b ≤ 54 b`.
- `0x9` (`WOTS_CH`, `Π_THF`, `Mix64'`): `(ℓ, tree_ℓ, leaf_ℓ, c, s)` — `c < L`, `s ∈ {0..3}`; 1-child. Worst `46/47/47 b ≤ 54 b`.
- `0xA` (`WOTS_FOLD`, `Π_THF`, `Mix64'`): `(ℓ, tree_ℓ, leaf_ℓ, step)` — `step < q_W` (6 bits); `≤ k_arity` children. Max `44 b ≤ 54 b`.
- `0xB` (`HT_NODE`, `Π_THF`, `Mix64'`): `(ℓ, tree_ℓ, heap_node)` — 1-indexed binary heap (`≤ 15 b` for `h_ℓ ≤ 14`); 2-child. Max `39 b ≤ 54 b`.
- `0xC` (`SK_PRF`, `Π_PRF`, `DoubleAB`): `A = P (32 B)`, `B = 0 (32 B)` → `sk_prf (32 B)`.
- `0xD` (proposed `#156` secret helper / `Process`): **Open question:** is `0xD` needed in addition to `0x3/0xC` `DoubleAB`, and what are its exact `(A, B)` inputs?

## 4. Byte-Aligned Reversed-Feistel `Mix64'` + `k = ⌊64/n⌋`-ary Carry-Greedy Folding (`#150` P1)
For `0x5–0xB`, zero-pad `c_0 || ... || c_{r-1}` (`1 ≤ r ≤ k_arity`) to 64 B (four 128-bit lanes `c0..c3`, little-endian), apply:
```text
a2 = c2 ^ c0              ^ rotl128(c1, 32) ^ rotl128(c1,  8)
a3 = c3 ^ rotl128(c0, 64) ^ c1
a0 = c0 ^ rotl128(a2, 32) ^ rotl128(a3,  8)
a1 = c1 ^ rotl128(a2,  8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)
```
Pass `(a0, a1, a2, a3)` as the 64-byte data block to `Π_THF`. (Note: on sponge bindings like `SHAKE256`, `#157` additionally duplicates the 58-bit tweak across Row-0 columns `(0,0)` and `(1,0)`.)
- **Verified in Lean 4.36.0 (`Mix64Prime.lean`):** bijective, `GF(2)`-linear, whole-byte shifts (`8, 32, 40, 64`), trivial kernel on every individual 1-child lane `a0..a3` (`N=128`), trivial kernel on both 2-child `R0_Col` and `R0_Diag` (`N=128`, subsuming `1-child` at `N=144,160`).
- **Carry-greedy folding (`KFold.lean`):** reduces `m` leaves via `⌊m/k⌋` full `k`-tuples per pass, carrying `m mod k` verbatim; final pass handles `2..k-1` remainder. Exact call counts: `(21, 5)` at `N=128`, `(36, 9)` at `N=144`, `(40, 9)` at `N=160`.
- **Known ceiling (bijection invariance):** at `k=4, N=128`, any 64 B bijection allows a 4-child adversary to zero `R0_Col` (`6.5r` vs `7.0r` BLAKE3); Devon's 64-core DL audit clears worst-case 4-child `ker(R0_Col)` to noise at `2.5r`.

## 5. Two-Pass Fixed-Key Hardener `DoubleAB` (`#156`)
```text
y   = F(K, A || B,       t | (0 << 53))
out = F(K, (B ⊕ y) || A, t | (1 << 53)) ⊕ y
```
*(32-byte words `A, B`; `64 B` single block per pass.)*

## 6. Profile Key-Derivation Binding (`#150` — KNOWN ISSUE TO AUDIT)
Current `ProfileAndRootBinding.lean` packs `(secCode 2b, dCode 2b, h0 5b, h1 5b, h2 5b, gTag 2b)` = 21 bits (3 bytes) into `K_prof = KeyDerive(hdr || rawSeed)` (`3 + 32 = 35 B ≤ 64 B`), leaving the 58-bit tweak counter untouched.
- **FLAW ALREADY SPOTTED:** `gTag` is only **2 bits (0..3)**, which **cannot** encode `g ∈ {1, 2, 6, 7, 8, 10}` (6 distinct values)! And `dCode` allows `d=4`, yet only `h0..h2` are packed!
- **Candidate fix:** 32-bit (4-byte) header `(secCode 2b, dCode 2b, h0 5b, h1 5b, h2 5b, h3 5b, g 5b, primId 3b)` → `4 + 32 = 36 B ≤ 64 B`.
- **Cross-profile question:** Is `K_prof` also applied to public seed `P`, or only to `sk_seed`? And does `0x1` need the profile header if `P` is ever reused across profiles?

## 7. Security Reduction Highlights (`#153, #155` + `PK.root`-in-`0x1`)
- Honest salt sampler (`#153`) replaces `PRF_msg`.
- Classify-before-UD (`#155`): charge `SM-TCR` on ordinary chains first; only Winternitz case pays `w - 2 = 3` `SM-UD` hops + `1` `SM-PRE`.
- `PK.root`-in-`0x1`: restores BUFF exclusive ownership (omitting `PK.root` allows trivial deterministic 1-call cross-key replay).
- **OPEN PROOF QUESTION:** Because `PK.root` is now inside `0x1` (`K_msg`), the `ITSR` challenger can no longer issue `0x1` before building `PK.root` (unless `PK.root` is passed into `ITSR` or `ITSR` is restated with `PK.root` in the game)! Audit how this interacts with `Rem. online` (`U·C_top` vs `U·C_all`) and `#153`/`#155`!
