# SLINCS-N[Π_short, Π_msg] & BLINCS Frozen Wire Specification

**Naming (locked by Zooko Wilcox):**
- **`SLINCS-N[Π_short, Π_msg]`** (*Stateless Lightweight INCS*) denotes the primitive-agnostic stateless hash-based signature framework parameterized over fixed-input short primitive $\Pi_{\mathrm{short}}$ ($\le 48\text{ B}$), variable-length message primitive $\Pi_{\mathrm{msg}}$, and target security level $N \in \{128, 144, 160\}$ — **strictly ONE canonical parameter set per security level** (universal hypertree geometry **`[7, 7, 8, 12]`**, $H = 34$, $d = 4$, no `F`/`S` split).
- **`BLINCS`** denotes **`SLINCS-128[BLAKE3f, BLAKE3]`** (`PID = 0x67`, `[7, 7, 8, 12]`, `15 × 2^{10}`, `w = 4`, `7,632 B` signature).

**Status:** **LOCKED** (incorporating all Zooko-approved cleanups: single parameter set per security level, universal `[7, 7, 8, 12]` geometry, interleaved `wots[l] || ht_auth[l]` streaming wire layout, and explicit 64 B independent keypair seed).  
**Reference implementation & KATs (same directory):**
- `gen_kat_0x67.c` — standalone C11 reference implementation + KAT generator (`-std=c11 -O3 -Wall -Wextra -Werror`, 0 warnings)
- `blincs_0x67_kat.json` — 3 full-parameter E2E KAT vectors for `BLINCS` (`SLINCS-128[BLAKE3f, BLAKE3]`, `msg_len ∈ {0, 64, 1024}` B, fixed test `opt_rand = 0x00^32` and `0xA5^32`)
- `verify_0x67_kat.py` — independent pure-Python verifier + external `b3sum --keyed` cross-check (`0..2049` B) + independent FORS/L0/L1/L2/L3 rebuild + 26 negative tamper checks

---

## 1. Core Architectural Lock-Ins (All 3 Security Levels)

1. **Abstract keyed primitive $\Pi_m(K, X)$:** 32-byte key $K \in \{0,1\}^{256}$, variable-length input $X$, $m$-byte output ($m \in \{n, 32\}$).
   - **BLAKE3 instantiation (`BLINCS := SLINCS-128[BLAKE3]`):** standard, unmodified BLAKE3 `keyed_hash(K, X)` truncated to its first $m$ bytes (no custom flags, no `t ≠ 0` counter tricks, no `key_words` domain tweaks).
2. **Independent 64-byte keypair seed:** `seed = sk_seed (32 B) || pk_seed P (32 B)`. There is no undocumented 32 B master-seed expansion PRF; `KeyGen` takes `(sk_seed, P) ∈ {0,1}^{256} × {0,1}^{256}` directly (or `[u8; 64]`).
3. **Public key ($\text{VK} = 64\text{ B}$):** $\text{VK} = P\;(32\text{ B}) \,\|\, \text{root}_{32}\;(32\text{ B})$. No `0x1` key-derived root compression; zero `CR` term.
4. **Winternitz base $w = 4$:** 2-bit LSB-first digits (`msg[i >> 2] >> (2 * (i & 3)) & 3`), 4-digit LSB-first base-4 checksum $\text{csum} = \sum_{i=0}^{L_1-1}(3 - d_i) \le 3L_1 < 256$:
   - `SLINCS-128` ($n=16$): $L_1=64, L_2=4, L=68$
   - `SLINCS-144` ($n=18$): $L_1=72, L_2=4, L=76$
   - `SLINCS-160` ($n=20$): $L_1=80, L_2=4, L=84$
5. **Canonical binary `C_2` folding everywhere** (no ternary `C_3`):
   - `C_1(P, x, addr) = Π_n(P, x || addr_8)` ($n + 8 \le 28\text{ B}$)
   - `C_2(P, L, R, addr) = Π_m(P, L || R || addr_8)` ($2n + 8 \le 48\text{ B}$; $m = 32$ only on domain `0xC`, $m = n$ everywhere else)
   - `BinFold` (`0x7` FORS roots, `0xA` WOTS+ chain ends): starting at level $\text{lv}=0$ with $m$ nodes, pair adjacent `(2*grp, 2*grp+1)` into `C_2(..., lv, grp)`; if $m$ is odd, lift the trailing odd element unmodified to position $\lfloor m/2 \rfloor$ of the next level; increment $\text{lv}$ until $m = 1$ (exact $m - 1$ calls).
6. **Derived `SK_prf` (`0x0`):** `SK_prf = Π_32(sk_seed, addr(0x0, 0))`; hedged randomness `R = Π_32(SK_prf, opt_rand || M)` (32 B). Master `sk_seed` is strictly restricted to fixed 8-byte `addr_8` inputs (`0x0, 0x4, 0x8`).
   - `PRF_S` (`0x4, 0x8`): at `N = 128` ($n = 16$), 1 call produces **2 adjacent 16 B secrets** (`pair = Π_32(sk_seed, addr(..., idx >> 1))`); at `N ∈ {144, 160}`, 1 call produces **1 $n$-byte secret** (`Π_n(sk_seed, addr(..., idx))`).
7. **3-call disjoint 2-step `H_msg` (no `K_vk`, no `root32`, no BUFF):**
   1. `K_msg  = Π_32(P, R || addr(0x3, 0))` (40 B)
   2. `h_1    = Π_32(K_msg, M)` (raw message `M` only touches per-signature `K_msg`)
   3. `digest = Π_32(P, h_1 || addr(0x2, 0))` (40 B)
   - Bit extraction from `digest` (LSB-first): `leaf = bits[0 .. 33]`; FORS indices `fidx[r] = bits[34 + r*a .. 34 + (r+1)*a - 1]` for $r \in [0, k-1]$.
8. **Dedicated `0xC` (`HT_ROOT`)** for the single 32-byte top-tree root merge (`C_2(P, left_n, right_n, addr(0xC, 0))` $\to$ 32 B). Domain `0xB` (`HT_NODE`) strictly produces $n$-byte internal nodes ($1 \le h \le h_\ell$ on $\ell \in \{0, 1, 2\}$, and $1 \le h \le h_3 - 1 = 11$ on $\ell = 3$).
9. **Zero grinding ($g = 0$, $p_{\text{fail}} = 0$):** strictly constant-time Signing; Verify is public-data-only. Signers SHOULD default-enable self-verification on sign (`blincs#30` fault-attack mitigation).

---

## 2. Frozen 3-Level Parameter Table (1 Canonical Profile per Security Level, Universal `[7, 7, 8, 12]`)

| Profile | PID | $n$ | $L$ | Layers $[h_0, h_1, h_2, h_3]$ ($H$) | FORS $k \times 2^a$ | Sig (B) | Ver (mean/max) | Sign ($\Pi$) | KeyGen ($\Pi$) | M33 KeyGen (`100M`/`48M`) | Top Cache (int) | FORS (`1`/`10^{15}`/`100×`) |
|---|---:|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|
| **`SLINCS-128` (`BLINCS`)** | `0x67` | 16 | 68 | **`[7, 7, 8, 12]`** (`34`) | **`15×2^{10}`** | **`7,632`** | **`893.9` / `1,288`** | **`195,377`** | **`1,253,376`** | **`9.5 s` / `19.8 s`** | **`64 KiB`** | `139.8 / 129.2 / 99.3` |
| **`SLINCS-144`** | `0x68` | 18 | 76 | **`[7, 7, 8, 12]`** (`34`) | **`16×2^{11}`** | **`9,644`** | **`999.1` / `1,432`** | **`293,243`** | **`1,556,480`** | **`11.8 s` / `24.6 s`** | **`71 KiB`** | `163.9 / 151.6 / 121.3` |
| **`SLINCS-160`** | `0x69` | 20 | 84 | **`[7, 7, 8, 12]`** (`34`) | **`16×2^{12}`** | **`11,672`** | **`1,094.6` / `1,576`** | **`412,067`** | **`1,720,320`** | **`13.0 s` / `27.1 s`** | **`79 KiB`** | `179.9 / 167.5 / 137.2` |

*(Cortex-M33 KeyGen uses the calibrated `757.1` cycles/compression Thumb-2 BLAKE3 kernel: `< 13 s` at 100 MHz and `< 28 s` even at 48 MHz Ledger Nano S Plus across all 3 levels! Desktop Apple M6 KeyGen is `~9 ms`, Sign `~1 ms`.)*

---

## 3. Frozen 64-Bit `addr_8` Layout (Serialized Little-Endian)

Every `addr_8` is a 64-bit unsigned integer stored as 8 bytes little-endian (`addr_lo = bits[31:0]` carries the fast-varying chain step / pair / node counter; `addr_hi = bits[63:32]` holds `PID` and `dom`):

- Bits `63..56` (8 b): `PID` (`0x67` = `SLINCS-128`, `0x68` = `SLINCS-144`, `0x69` = `SLINCS-160`)
- Bits `55..52` (4 b): `dom` (`0x0, 0x2, 0x3, 0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xA, 0xB, 0xC`; `0x1` unused/reserved)
- Bits `51..0` (52 b) by domain:
  - **`0x0` (`SK_PRF`), `0x2` (`H_MSG_FIN`), `0x3` (`H_MSG_KEY`), `0xC` (`HT_ROOT`):** `bits[51:0] = sub = 0`
  - **`0x4` (`FORS_SK`), `0x5` (`FORS_LEAF`), `0x6` (`FORS_NODE`), `0x7` (`FORS_ROOT`):**
    `leaf (bits[51:16], 36 b)` | `r_or_lv (bits[15:12], 4 b)` | `idx_or_hid_or_grp (bits[11:0], 12 b)`
    *(For `0x4`: `idx = pair_idx` when `N=128`, else leaf `idx`; for `0x6`: `hid = (1 << (a - h)) + u ∈ [1, 2^a - 1]`; for `0x7`: `r_or_lv = lv`, `idx = grp`.)*
  - **`0x8` (`WOTS_SK`), `0x9` (`WOTS_CHAIN`):**
    `layer (bits[51:50], 2 b)` | `gkp (bits[49:12], 38 b)` | `chain_or_pair (bits[11:4], 8 b)` | `step (bits[3:0], 4 b)`
    *(For `0x8`: `step = 0`, `chain_or_pair = pair_idx` when `N=128`, else `chain`; for `0x9`: `step ∈ {0, 1, 2}`.)*
  - **`0xA` (`WOTS_OTK`):**
    `layer (bits[51:50], 2 b)` | `gkp (bits[49:12], 38 b)` | `lv (bits[11:8], 4 b)` | `grp (bits[7:0], 8 b)`
  - **`0xB` (`HT_NODE`):**
    `layer (bits[51:50], 2 b)` | `tree (bits[49:16], 34 b)` | `hid (bits[15:0], 16 b)`
    *(where `hid = (1 << (h_layer - h)) + u`, `1 ≤ h ≤ h_layer` for `layer ∈ {0, 1, 2}` and `1 ≤ h ≤ 11` for `layer = 3`.)*

---

## 4. Frozen Streaming Wave-Major Signature Wire Format (`32 + n*(4 + k + k*a + 4*L + 34)` Bytes)

HT layers are interleaved as `wots[l] || ht_auth[l]` for `l = 0..3` (enabling single-pass embedded streaming verification with `~0.7 KiB` RAM and immediate layer-by-layer rejection, while keeping every section 16-byte aligned on `BLINCS`):

| Offset (`BLINCS`, B) | Section | Size (B) | Exact Order |
|---:|---|---:|---|
| `0` | `R` | `32` | 32-byte signature randomizer |
| `32` | `ckpts[0..3]` | `4 * n` (`64`) | `ckpts[0]` = FORS root; `ckpts[l+1]` = HT layer-`l` root for `l ∈ {0, 1, 2}` *(no `ckpts[4]`!)* |
| `96` | `fors_sk[0..k-1]` | `k * n` (`240`) | FORS leaf secrets in tree order `r = 0..k-1` |
| `336` | `fors_auth[0..a-1][0..k-1]` | `a * k * n` (`2,400`) | **Wave-major:** outer `h = 0..a-1` (bottom-to-top), inner `r = 0..k-1` |
| `2,736` | `wots[0][0..L-1]` | `L * n` (`1,088`) | HT layer 0 WOTS+ signature (`c = 0..L-1`) |
| `3,824` | `ht_auth[0][0..6]` | `7 * n` (`112`) | HT layer 0 Merkle auth path (`h = 0..6`, bottom-to-top) |
| `3,936` | `wots[1][0..L-1]` | `L * n` (`1,088`) | HT layer 1 WOTS+ signature (`c = 0..L-1`) |
| `5,024` | `ht_auth[1][0..6]` | `7 * n` (`112`) | HT layer 1 Merkle auth path (`h = 0..6`, bottom-to-top) |
| `5,136` | `wots[2][0..L-1]` | `L * n` (`1,088`) | HT layer 2 WOTS+ signature (`c = 0..L-1`) |
| `6,224` | `ht_auth[2][0..7]` | `8 * n` (`128`) | HT layer 2 Merkle auth path (`h = 0..7`, bottom-to-top) |
| `6,352` | `wots[3][0..L-1]` | `L * n` (`1,088`) | HT layer 3 WOTS+ signature (`c = 0..L-1`) |
| `7,440` | `ht_auth[3][0..11]` | `12 * n` (`192`) | HT layer 3 Merkle auth path (`h = 0..11`, bottom-to-top) |
| **`7,632`** | **Total (`BLINCS`)** | **`7,632`** | Exact! |

**Strict Verification Rule:** `Verify` MUST reject if ANY of the following fails:
1. `recomputed_fors_root != ckpts[0]`
2. For each `l ∈ {0, 1, 2}`, `recomputed_ht_root[l] != ckpts[l+1]` (using `ckpts[l]` as WOTS+ layer-`l` message)
3. For `l = 3`, `recomputed_root32 != vk[32..64]` (final top-tree merge uses domain `0xC` outputting 32 B)

---

## 5. `BLINCS` (`SLINCS-128[BLAKE3]`) Summary KAT Anchors (`blincs_0x67_kat.json`)

- **KAT file SHA-256:** `b2528aaeb25925914393e03e06a376da21533a7bea757d41e4b2508587492993`
- **KAT file BLAKE3:** `a18b3dce541f42317e707cb49c6160aa7bd013d7d4ba3a67956a250ec7cb5358`
- `sk_seed`: `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f`
- `pk_seed` (`P`): `202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f`
- `sk_prf`: `653c6e3f72fae2ac4c48215199f4b2a685ba3668023e851a66eb340f683df59a`
- `vk` (`P || root32`): `202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f455dc19272644eb184a73d6d3f6658674899c34dc732846908edfbe135562f30`
- Vector 0 (`msg = ""`, `opt_rand = 00*32`): `R = 2d98b97320dcc5dd63b504e8b6520b1c...`, `verify_pi_calls = 901`
- Vector 1 (`msg = 00..3f` (64 B), `opt_rand = 00*32`): `R = a244275fbf4e90e0d303be251a31acb9...`, `verify_pi_calls = 898`
- Vector 2 (`msg[i]=(37i+11)&0xff` (1024 B), `opt_rand = a5*32`): `R = 21a67413cb86602cd96879d910093cd2...`, `verify_pi_calls = 889`
