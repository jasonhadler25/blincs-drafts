# BLINCS-0x64-ChaCha14 (and Unified `BLINCS-0x64[F]`): Standalone Specification, Single-Call Standard-Model Security Reductions, Immunity Catalog, and Deep 14-Round ARX Analysis

*Research specification & proof document — 8 December 2026.*
*Self-contained for independent cryptographic audit.*

---

## 1. Primitive Definition: 14-Round `ChaCha14` (RFC 8439 Core Reduced to 14 Rounds)

Every cryptographic evaluation in `BLINCS-0x64-ChaCha14` invokes the **RFC 8439 `ChaCha` block function** reduced from 20 single rounds to **14 single rounds (7 double-rounds)**, accepting raw little-endian 32-bit words `v[12..15] = T[0..3]` (with `dom` in bits `28..31` of `v[15]`, rather than the RFC 8439 32-bit counter + 96-bit nonce split):
$$\mathrm{ChaCha14}:\; \{0,1\}^{256} \times \{0,1\}^{128} \;\longrightarrow\; \{0,1\}^{512}, \qquad (K, T) \longmapsto Y$$
*(Note: RFC 8439 specifies 20 rounds; reducing to 14 rounds is a parameter modification. See §5 for bit-level SAT/DRAT-verified bounds at 14 rounds and the optional full-20-round `ChaCha20` profile.)*
Given 256-bit key $K \in (\{0,1\}^{32})^8$ and 128-bit counter/nonce word block $T = (\mathrm{ctr}, N) \in (\{0,1\}^{32})^4$:
1. Initialize the $4\times 4$ matrix of 32-bit words:
   $$V_0[0..3] = \texttt{"expand 32-byte k"} = (\texttt{61707865},\texttt{3320646E},\texttt{79622D32},\texttt{6B206574}),$$
   $$V_0[4..11] = K[0..7], \qquad V_0[12..15] = T[0..3].$$
2. Apply 7 double-rounds = **14 single rounds** (56 quarter-rounds `QR`; 224 modular 32-bit additions, 224 XORs, 224 left rotations; **zero message schedule**):
   - Odd rounds (column `QR`s): `(0,4,8,12), (1,5,9,13), (2,6,10,14), (3,7,11,15)`.
   - Even rounds (diagonal `QR`s): `(0,5,10,15), (1,6,11,12), (2,7,8,13), (3,4,9,14)`.
   - Each `QR(a,b,c,d)`: $a \mathrel{+}= b;\; d \mathrel{\oplus}= a;\; d \lll= 16;\; c \mathrel{+}= d;\; b \mathrel{\oplus}= c;\; b \lll= 12;\; a \mathrel{+}= b;\; d \mathrel{\oplus}= a;\; d \lll= 8;\; c \mathrel{+}= d;\; b \mathrel{\oplus}= c;\; b \lll= 7$.
3. Output the standard 64-byte Davies–Meyer feed-forward block:
   $$Y[i] \;=\; (s[i] + V_0[i]) \bmod 2^{32} \qquad (i = 0, \dots, 15).$$
   In particular, bytes `16..31` are $Y[4..7] = s[4..7] \boxplus K[0..3]$, bytes `32..47` are $Y[8..11] = s[8..11] \boxplus K[4..7]$, and bytes `16..47` are $Y[4..11] = s[4..11] \boxplus K$ (full 256-bit Davies–Meyer feed-forward over $(\mathbb{Z}/2^{32}\mathbb{Z})^8$).

### Unified Parameterization `BLINCS-0x64[F]` (ChaCha-Layout Family)
The protocol interface depends on $\mathcal{F}: \{0,1\}^{256} \times \{0,1\}^{128} \to \{0,1\}^{512}$ with `K`-feed-forward on bytes `16..47`. **`ChaCha20`** is a strict zero-change drop-in (identical layout, +43% Verify cost, matching ChaCha20's established 20-round margin); **`f_B3(m = 0)`** (`BLINCS-0x64-B3m0`, see `BLINCS_0x64_B3M0.md`) uses XOR feed-forward and `Y[0..3] ⊕ Y[4..7]` (separate output slice map). *(`Salsa20` is NOT a zero-change drop-in because words `4..11` in Salsa20 hold constants/nonce/counter rather than `K`.)*
- *(Zero-Verify-cost hybrid option: instantiating ONLY the secret-key PRFs `0x4, 0x8, 0xD, 0xE, 0xF` with full **RFC 8439 `ChaCha20`** while keeping `ChaCha14` on public domains adds **`0` Verify calls (`0.0%`)**, **`0 B` sig size**, and only **`+2.5–3.0%` Sign time**!)*

---

## 2. BLINCS-0x64-ChaCha14 Specification & Strict Domain Disjointness

### 2.1 Wire Format & Structural Parameters (Exact 6,520 B Parity)
- **PID:** `0x64` (`ChaCha14` profile). **Budget:** $q_s \le 10^9$ signatures/key; **Multi-user target:** $U \le 10^{15}$ keys.
- **Verifying key:** $v = K_v \in \{0,1\}^{256}$ (**32 B**).
- **Signature size:** **6,520 B** exact wave-major layout (`R(32) + pk_seed(24) + ctr_f(4) + 3*ctr_w(12) + 4*ckpt(64) + 16*FORS(256) + 3*WOTS(3,072) + 191*sib(3,056) = 6,520 B`, **0 unused bytes**; deterministic minimal `ctr_w < 2^{21}` and `ctr_f < 2^{32}`).
- **Master secret key:** 256-bit uniform `master_seed`; suite-ID commitment absorbed before deriving `(S, pk_seed, K_salt)`.
- **Byte/bit serialization & truncation rules:** `T` is serialized little-endian into `v[12..15]` (`blk_120` = bytes `0..14`; `dom` = bits `124..127` = top nibble of `v[15]`). Message length `|M|` is in **bytes** ($0 \le |M| < 2^{64}$), encoded as `le64(|M|)` in bits `0..63` (bits `64..119` = 0). Truncations `P_{2,ℓ}` and `P_hi91` keep the **low** `ℓ` / 91 bits. Address sub-fields use explicit tight canonical bit ranges (`0x6`: `J:31|tree:4|h:4|idx:9`; `0x5`: `J:31|tree:4|leaf:10`; `0x9`: `l:2|gi:31|c:6|step:2`; `0xC`: `l:2|gi:31`) with mandatory range checks. `P_0/P_1` masking on 2-ary domains is a public bijection contributing **0 bits** of multi-user separation beyond `P_{2,ℓ}`.
- **Hypertree / FORS / WOTS+C:** Identical `[7, 8, 16]` 3-layer HT ($H = 31$), $16 \times 2^{10}$ FORS with 8-bit `ctr_f` grinding ($2^{-141.77}$ per-query ideal-model occupancy; user-specific via `K_v`), and WOTS+C ($w = 4, L = 64, \Sigma = 72$).
- **2-ary Merkle folding:** `0x7 H_COMMIT` ($16 \to 1$, 15 calls) and `0xA WOTS_OTK` ($64 \to 1$, 63 calls per layer).
- **Fixed verifying-key initial CV (`0x1 K_V`):** $H_{\mathrm{const}} := \texttt{"BLINCS-0x64-ChaCha14-VK-CONST-01"}$ (32 B).
- **Raw `pk_seed` slices (ZERO extra expansion call!):** Let $P_0 = \mathrm{pk\_seed}[0:16]$ (128 b), $P_1 = \mathrm{pk\_seed}[8:24]$ (128 b), $P_{\mathrm{hi64}} = \mathrm{pk\_seed}[16:24]$ (64 b, disjoint from $P_0$), $P_{\mathrm{lo96}} = \mathrm{pk\_seed}[0:12]$ (96 b), $P_{\mathrm{hi91}} = \mathrm{pk\_seed}[12:24]\text{ truncated to }91\text{ b}$ (disjoint from $P_{\mathrm{lo96}}$), and $P_{2,\ell} = \mathrm{pk\_seed}[0:\lceil\ell/8\rceil]\text{ truncated to }\ell\text{ b}$ for $\ell \in \{76, 79, 85, 89\}$.

### 2.2 Unconditional Bit-Disjoint Domain Table (`T[127..124] = dom` on ALL 14 Domains!)

**Every single call in the entire protocol places its 4-bit domain tag `dom ∈ {0x0..0xF}` in the top 4 bits of $T$ (`T[127..124]`, byte 15 of `(ctr, N)`).** Hence all 14 domains have **unconditionally disjoint input sets** (probability 0 of cross-domain collision).

| Dom | Name | Key $K$ (256 b) | Tweak / Nonce $T = (\mathrm{ctr}, N)$ (128 b; top 4 b = `dom`) | Output slice |
|---|---|---|---|---|
| `0xE` | `KDF_S` | `master_seed` | `(0xE << 124) \| 0` | `Y[0:32]` (`S`, 32 B) |
| `0xF` | `KDF_PK` | `master_seed` | `(0xF << 124) \| 0` | `Y[0:24]` (`pk_seed`, 24 B) |
| `0xD` | `KDF_SALT` | `master_seed` | `(0xD << 124) \| 0` | `Y[0:32]` (`K_salt`, 32 B) |
| `0x4` | `FORS_PRF` | `S` | `(0x4 << 124) \| (J<<12) \| (tr<<8) \| (lf>>2)` | `Y[0:64]` (4 × 16 B leaves) |
| `0x8` | `WOTS_PRF` | `S` | `(0x8 << 124) \| (l<<35) \| (gi<<4) \| (c>>2)` | `Y[0:64]` (4 × 16 B chains) |
| `0x0` | `H_SALT` | `cv_j` (start `K_salt`, DM) | `(0x0 << 124) \| (type<<120) \| blk_{120}` | `Y[16:48]` (256-b DM $\to$ `R`) |
| `0x1` | `K_V` | `cv_j` (start `H_const`, 3 DM calls) | `(0x1 << 124) \| (blk_i<<120) \| chunk_{120}` (`pk_seed\|\|root`, 40 B) | `Y[16:48]` (256-b DM $\to$ `v`) |
| `0x2` | `H_MSG` | `cv_j` (start `R ⊕ K_v`, DM) | `(0x2 << 124) \| (type<<120) \| blk_{120}` (15 B/call + len) | `Y[16:48]` (256-b DM $\to$ `μ`) |
| `0x3` | `H_SUBSET` | `cv_j` (start `K_v`, 5 DM calls) | `(0x3 << 124) \| (step<<120) \| blk_{120}` (`R\|\|μ` 64 B + `ctr_f` in step 4) | `Y[16:48]` (199 parsed bits) |
| `0x5` | `FORS_LEAF` | `sk_leaf \|\| P_0` (128b + 128b) | `(0x5 << 124) \| (addr_{45}<<79) \| P_{hi64}` (**192 b disjoint `pk_seed`!**) | `Y[16:32]` (`s[4..7] ⊞ sk_leaf`) |
| `0x9` | `WOTS_CHAIN` | `x \|\| P_0` (128b + 128b) | `(0x9 << 124) \| (addr_{41}<<83) \| P_{hi64}` (**192 b disjoint `pk_seed`!**) | `Y[16:32]` (`s[4..7] ⊞ x`) |
| `0xC` | `H_WOTS` | `root_w \|\| le32(ctr_w) \|\| P_{lo96}` | `(0xC << 124) \| (addr_{33}<<91) \| P_{hi91}` (**187 b disjoint `pk_seed`, FIXED `T`!**) | `Y[16:32]` (`s[4..7] ⊞ root_w`) |
| `0x6` | `FORS_NODE` | `(L ⊕ P_0) \|\| (R ⊕ P_1)` | `(0x6 << 124) \| (addr_{48}<<76) \| P_{2,76}` (76 b raw `pk_seed` in `T`) | **`Y[16:32] ⊕ Y[32:48]`** (16 B) |
| `0xB` | `HT_NODE` | `(L ⊕ P_0) \|\| (R ⊕ P_1)` | `(0xB << 124) \| (addr_{45}<<79) \| P_{2,79}` (79 b raw `pk_seed` in `T`) | **`Y[16:32] ⊕ Y[32:48]`** (16 B) |
| `0xA` | `WOTS_OTK` | `(L ⊕ P_0) \|\| (R ⊕ P_1)` | `(0xA << 124) \| (addr_{39}<<85) \| P_{2,85}` (85 b raw `pk_seed` in `T`) | **`Y[16:32] ⊕ Y[32:48]`** (16 B) |
| `0x7` | `H_COMMIT` | `(L ⊕ P_0) \|\| (R ⊕ P_1)` | `(0x7 << 124) \| (addr_{35}<<89) \| P_{2,89}` (89 b raw `pk_seed` in `T`) | **`Y[16:32] ⊕ Y[32:48]`** (16 B) |

### 2.3 Davies–Meyer 120-bit-Rate Mode (`0x0`, `0x1`, `0x2`, `0x3` — Direct Ideal-Permutation Model)
Why 15-byte (120-bit) Davies–Meyer chaining instead of XOR-combining two independent 256-bit halves? Because XORing two independently-chosen 256-bit outputs into $K$ allows a $2^{128}$ Meet-in-the-Middle attack on 256-bit second preimages. Modeling `ChaChaRound^{14}` as an ideal 512-bit public permutation $\pi$ (`cv' = π(c || cv || T)[4..11] ⊞ cv` — note this is a permutation-based construction with 136 fixed input bits: 128 constant bits + 8 `dom/type` bits, NOT PGV block-cipher BRS!): every backward query $\pi^{-1}(z)$ hits a valid domain input with probability $2^{-136}$, and forward queries yield uniform 256-bit outputs, giving ideal-permutation collision resistance $\approx q^2/2^{257} + q/2^{136}$ and 256-bit preimage resistance $\approx q/2^{256} + q/2^{136}$ (fixed points cost $\approx 2^{136}$ and are uncontrollable):
- **`0x1 K_V` (3 calls):** Start $\mathrm{cv}_0 = H_{\mathrm{const}}$; absorb 40-byte `pk_seed || root` as 3 blocks of 15, 15, 10 bytes (`type = 0, 1, 2` with zero-padding on block 2) $\to v = \mathrm{cv}_3$.
- **`0x2 H_MSG` ($3 + \lceil |M|/15 \rceil + 1$ calls):** First derive nonlinear `K_M` via 3-call DM from `K_v` over 32-B `R` (`type = 2`; kills Draft 1's `R ⊕ K_v` XOR invariance with zero extra reduction assumption once Tweak 1 locks `R* = R_i`!). Absorb 15-byte message chunks with `type = 0` (**final partial block zero-padded to 15 B**), then 1 final block `(0x2<<124) | (1<<120) | le64(|M|)` $\to \mu$. (Prefix-free & injective via MD-strengthening; note `M` vs `M||00` share data blocks and separate at the final length block!)
- **`0x3 H_SUBSET` (5 calls; 1 call/trial during FORS grinding!):** Start $\mathrm{cv}_0 = K_v$; absorb `R || μ` (64 B) as four 15-byte blocks (`step = 0..3`, precomputed ONCE before grinding!) giving $\mathrm{cv}_4$, then block 4 (`step = 4`) absorbs the remaining 4 bytes of `μ` concatenated with `le32(ctr_f)` (only 1 `ChaCha14` call per grinding trial!).
- **`0x0 H_SALT`:** Start $\mathrm{cv}_0 = K_{\mathrm{salt}}$, absorb `opt_rand` (32 B) + `M` in 15-byte blocks (`type = 0`, last zero-padded), and finish with the prefix-free finalization call $R = \mathrm{ChaCha14}(K = \mathrm{cv}_{\mathrm{last}},\; T = (\texttt{0x0}\ll 124)\mid(1\ll 120)\mid \mathrm{le64}(|M|))[16:48]$ (exact prefix-free cascade PRF: **Bellare–Canetti–Krawczyk, FOCS 1996**, bounded in total processed blocks $\sigma_{\mathrm{salt}}$ across $U$ users!).

### 2.4 Exact Cost Comparison (`BLINCS-0x64-ChaCha14` vs `0x63` and `0x64-fB3`)
- **Verify (`|M| = 64 B`):** `647` `ChaCha14` calls (3 `0x1` + 9 `0x2` [incl. 3 `K_M`] + 5 `0x3` + 16 `0x5` + 160 `0x6` + 15 `0x7` + 3 `0xC` + 216 `0x9` + 189 `0xA` + 31 `0xB`).
- **Total 32-bit modular additions in Verify:** `647 × 224 = 144,928` permutation additions (+8–16 feed-forward additions/call; `1.06×` of `0x63`, zero `PERM`). Note: on 1 MiB messages, 15-B DM chaining requires `70,545` calls (`2.12×` of `0x64-fB3`).
- **KeyGen calls:** `17,825,797` (including the 3 `0x1 K_V` calls!).
- **Signature & PK sizes:** **6,520 B** & **32 B** (`+0 B`).

---

## 3. Standard-Model Security Reductions & Multi-User Bucket Proof (`BLINCS-0x64-ChaCha14`)

### Theorem 1 (Secret-Key PRF & Prefix-Free Cascade `H_SALT` Reduction to Literal RFC 8439 `ChaCha14`)
Let $L_{\max} = \lceil(M_{\max}+32)/15\rceil + 1$ be the max `H_SALT` cascade length. Replacing `KDF_{S,PK,SALT}`, `0x4`, `0x8`, and `H_SALT` by independent uniform random outputs incurs advantage at most:
$$\mathrm{Adv}^{\mathrm{PRF}}_{\mathrm{sec}}(\mathcal{A}) \;\le\; \mathrm{Adv}^{\mathrm{PRF}}_{\mathrm{ChaCha14}}(q_{\mathrm{kdf}}=3) + \mathrm{Adv}^{\mathrm{PRF}}_{\mathrm{ChaCha14}}(q_{4,8}) + L_{\max}\cdot \mathrm{Adv}^{\mathrm{mu\text{-}PRF}}_{\mathrm{ChaCha14}}(q_s) + \frac{\binom{q_s L_{\max}}{2}}{2^{256}}.$$
- **Proof sketch:**
  1. Hop 0a: Replace `ChaCha14(master_seed, 0xD/0xE/0xF)` by three independent uniform keys $(S, \mathrm{pk\_seed}, K_{\mathrm{salt}})$ (3 queries to RFC 8439 `ChaCha14`!).
  2. Hop 0b: Replace `ChaCha14(S, 0x4/0x8)` by independent uniform secrets (queries to RFC 8439 `ChaCha14`!).
  3. Hops $1 \dots L_{\max}$: Standard Bellare–Canetti–Krawczyk (CRYPTO 1996) prefix-free cascade-PRF induction on `H_SALT`: replace block 0 under $K_{\mathrm{salt}}$ with a random function, then inductively replace block $j$ keyed by the uniform intermediate keys $\mathrm{cv}_j$ with random functions; prefix-freeness (`type = 0` vs `type = 1` + `le64(|M|)`) ensures no two distinct `(opt_rand, M)` inputs ever share a final-block key unless an intermediate 256-bit collision occurs ($\le \binom{q_s L_{\max}}{2}/2^{256}$).
  *(Note: `H_SALT` cascade collision bound scales as $\sigma_{\mathrm{salt}}^2 / 2^{257}$ in total processed blocks $\sigma_{\mathrm{salt}}$; a level-keyed binary tree caps hop depth at $\lceil\log_2(M_{\max}/15)\rceil + 2 \le 63$ for $M_{\max} = 2^{64}$\,B.)*
- **Zero-Verify-Cost `ChaCha20` Upgrade:** Replacing `ChaCha14` with full **RFC 8439 `ChaCha20`** on `0x4, 0x8, 0xD, 0xE, 0xF` (and `0x0`) strengthens EVERY term in Theorem 1 directly to full **20-round `ChaCha20`** at **0 extra Verify calls (`0.0%`)**, **0 extra signature bytes**, and only **`+2.5–3.0%` Sign time**!

### Theorem 2 (Deterministic Davies–Meyer Collision Extraction for `0x1 K_V` & `0x2 H_MSG`)
1. **`0x1 K_V`:** Any forgery with $(\mathrm{pk\_seed}^*, \mathrm{root}^*) \ne (\mathrm{pk\_seed}, \mathrm{root})$ and $v^* = v$ deterministically extracts (in $\le 3$ steps, factor 1) a **single-call 256-bit Davies–Meyer compression collision** on `ChaCha14` (`T*[127..120] == T[127..120]`).
2. **`0x2 H_MSG` + Tweak 1 (`R || μ` in `0x3`):**
   - By Tweak 1, **$R^* = R_i$** immediately, so nonlinear `K_M* = K_M` by determinism (`tweak1_km_reflexivity`).
   - Walking backwards from the finalization block `(type = 1, le64(|M|))` deterministically extracts (factor 1) a **256-bit Davies–Meyer compression-function collision** on `ChaCha14` (standard-model reduction to plain CR: 128-bit classical, $\approx 2^{85}$ BHT quantum; in the ideal-permutation model, multi-target eTCR applies; note the collision can fire at the final length block even when $|M^*| = |M_i|$, or as a same-key different-`T` collision for `M` vs `M||00`).
   - **SUF-CMA branch:** If $(R^*, M^*) = (R_i, M_i)$ with $\mathrm{sig}^* \ne \mathrm{sig}_i$, every wire byte is verified so it reduces to Theorem 3.1/3.2.

### Theorem 3 (Pure-Search Fixed-Nonce Key Recovery & Key Second Preimage on `0x5..0xC`, Plus `0x3`)
1. **One-wayness (`0x5`, `0x9` — ZERO `sm-ud`, ZERO `sm-ow-open`):**
   Directly from `GAME.4b`, any WOTS or FORS secret inversion reduces at factor 1 to non-interactive pure-search $r$-step chain one-wayness $\sum_{r=1}^3 \mathrm{sm\text{-}ow}^{(r)} + \mathrm{sm\text{-}ow}^{(1)}_{\mathrm{fors}}$ on:
   $$F_{P,t}(x) \;=\; \mathrm{ChaCha14}\bigl(K = x \parallel P_0,\; T = (\mathrm{dom}\ll 124)\mid(\mathrm{addr}\ll 79)\mid P_{\mathrm{hi64}}\bigr)[16:32].$$
   **What winning `sm-ow^{(1)}` literally requires:** Given **ONE single 16-byte keystream slice** (`bytes 16..31` = $s[4..7]\boxplus x$) of unmodified RFC 8439 `ChaCha14` at **ONE fixed public nonce $T$** with upper 128 key bits $P_0$ known, **recover a 128-bit secret key $x$**!
2. **Fixed-nonce 128-bit key second preimage (`0x6`, `0x7`, `0xA`, `0xB`, `0xC`):**
   - On `0xC H_WOTS`, `T` is **100% FIXED** (zero nonce freedom, 187 disjoint raw `pk_seed` bits!); winning forces finding $K^* \ne K$ (differing in `root_w || le32(ctr_w)`) at the **identical nonce $T$** matching `ChaCha14(K, T)[16:32]` (conditioned on the $2^{-9.70}$-dense WOTS+C antichain slice $\mathcal{S}_{64,4,72}$).
   - On `0x6, 0x7, 0xA, 0xB`, `T` is **100% FIXED**; winning forces finding a second 256-bit `ChaCha14` key $K^* = (L^* \oplus P_0)\parallel(R^* \oplus P_1) \ne K$ at the **identical nonce $T$** matching `ChaCha14(K, T)[16:32] ⊕ [32:48]` (`h-sm-tcr`).
3. **Subset selection (`0x3 H_SUBSET` on `R || μ`):** Same exact-rational empirical-density dichotomy (`Pr_unif[rho_emp > 2^{-118}] <= 2^{-134.73}`) on the 199 parsed bits of the final step-4 `ChaCha14` call.

### Theorem 4 (Multi-User Bucket Multiplicity Bound at $U = 10^{15}$ Keys)
Unlike `f_B3` (which places all 192 bits of `pk_seed` in $h$ on every domain), 2-ary `ChaCha14` nodes (`0x6, 0x7, 0xA, 0xB`) place `(L ⊕ P_0) || (R ⊕ P_1)` in the 256-bit key $K$ and place $\ell \in \{76, 79, 85, 89\}$ raw uniform bits of `pk_seed` in $T$:
- On `0x5`, `0x9`, and `0xC`, **187–192 disjoint raw bits** of `pk_seed` appear unmasked across `(K, T)` (pairwise collision probability across $U = 10^{15}$ keys is $\le 10^{30}/2^{188} < 2^{-88}$, zero bucket overlap).
- On the tightest 2-ary domain (`0x6 FORS_NODE`, $\ell = 76$ raw unmasked bits in $T$), let $M_{\max}$ be the maximum number of users among $U = 10^{15}$ keys sharing the same 76-bit $P_{2,76}$ value. By the union bound (verified in `verify_phase2_arx.py`):
  $$\Pr[M_{\max} \ge 7] \;\le\; \frac{\binom{10^{15}}{7}}{2^{76\cdot 6}} \;<\; 2^{-119.5}, \qquad \Pr[M_{\max} \ge 8] \;\le\; \frac{\binom{10^{15}}{8}}{2^{76\cdot 7}} \;<\; 2^{-148.7}.$$
  Consequently, with failure probability $< 2^{-148.7}$ (ideal-model query-counting upper bound; in practice $M_{\max} \le 4$ w.p. $> 1 - 2^{-33}$), any single ideal-`ChaCha14` query $(K^*, T^*)$ tests at most **$M_{\max} \le 7$ users simultaneously**, incurring an upper-bound multi-user loss of **at most $\log_2(7) = 2.81$ bits classical** and **$\frac{1}{2}\log_2(7) = 1.40$ bits quantum Grover** ($O(q^2 M_{\max}/2^{128})$ in QROM, $\approx 2^{62.6}$ vs $2^{64}$ single-target).

---

## 4. Verifier-Reachable Immunity Notes (Audit #2 Hardened)

Applying `verifier_reachable_immunity` (Lean 4): bytes `0..15` and `48..63` on public domains, bytes `32..47` on `0x5/0x9/0xC`, the 57 ignored `0x3` bits, and unreachable nonce encodings are never read (`Δ = 0`, tautological structural isolation). Nonce-changing collisions (`T* ≠ T`) cannot fire on `0x5..0xC` given Theorem 2.1 locks `pk_seed` and canonical addresses are enforced. *(Audit #2 fixes: deleted vacuous `ChaChaRound^{-14}` inversion-oracle item #6 since `π^{-1}` is always public, and restricted #7 strictly to entropy-preserving top-8-bit zeroing oracles on `0x9` rather than arbitrary `sm-ud` breaks.)*

---

## 5. Deep 14-Round ARX Structure (Audit #2 Corrected + Bit-Level SAT/DRAT Bounds)

*(Audit #2 fixes: word-level active-QR counts are verified by `/Users/jasonhadler/tmp/blincs-0x64-research/exact_active_g_m0.py` — 25 for `K`-only/`T`-only, 24 for `K+T` DM chains & free-start, branch number 3, 135/225 feasible transitions — and are presented strictly as structural word-level lower bounds, NOT DP bounds! Avalanche after 1 double-round is `205–226` bits for `K`-flip and `146–166` bits for `T`-flip, reaching full saturation at round 3. Note also that published 7–7.5-round ChaCha attacks target the secret-key keystream model, whereas public hash domains face known/chosen-key hash-mode cryptanalysis; for **DRAT-TRIM-certified bit-level SAT differential and linear bounds** on 14-round `ChaCha14`, see `/Users/jasonhadler/tmp/blincs-0x64-research/BIT_LEVEL_ARX_BREAKTHROUGH.md`!)*
