# `BLINCS-0x64-fB3` (Audit-Hardened Specification & Security Proofs)

**Status:** Post-Audit Hardened Candidate (resolves 100% of bugs, regressions, gaps, and overclaims identified across 4 independent hostile audits: Opus 5.5 isolated `audit1`/`audit2` + GPT-5.4 delta/comparative `audit3`/`audit4`).
**Reference Implementation & Self-Tests:** `/Users/jasonhadler/tmp/blincs-0x64-research/blincs_0x64_fb3_ref.py` (5/5 PASS; exact 499-call Verify trace; non-tautological `BLAKE2s` / `hashlib.blake2s` verification).
**Lean 4 Mechanization:** `/Users/jasonhadler/tmp/breakthrough-fB3/lean-check/Blincs128/{SingleCallCompression,Blincs0x64Arx,BitLevelArxBounds}.lean` (173 total theorems; `lake build Blincs128` clean; 0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom axioms).

---

## 0. Executive Summary of Hardening Changes vs. Live `0x63` & Draft 1

Relative to live `BLINCS-128` (`0x63`), `BLINCS-0x64-fB3` eliminates the BLAKE3 streaming/XOF/KDF wrappers (`DERIVE_KEY` / `W0`, 64-byte XOF second half, chunk-chaining continuation flags) and executes strictly on the single raw 7-round BLAKE3 compression function $f_{\mathrm{B3}}^{32}$, while fixing every bug and robustness regression caught during hostile auditing of Draft 1:

1. **Full `< 2^{64}`-byte message trees with zero tweak aliasing:** Every structured and tree call uses $t = (\mathrm{dom} \ll 58) \mid j$ ($0 \le j < 2^{58}$, $t < 2^{62}$, bits $[63:62] = 0$), while `H_MSG` and `H_SALT` separate roles strictly via the 32-bit length word $b$ (`v[14]`): leaves $[1..64]$, internal tree levels $\ell \in [1..58] \mapsto b = 64+\ell \in [65..122]$, root-length/finalizer $b = 123$, `H_SALT` finalizer $b = 124$, `K_M` derivation $b = 125$, short message $b = 128 + |M| \in [128..184]$. Proved injective in Lean 4 (`packTweak58_injective`, `bRole_injective`).
2. **Tweak 1 + Nonlinear `K_M` Derivation (zero regression, zero extra assumption):** `0x3 H_SUBSET` binds $R \parallel \mu$ (Tweak 1), and $K_M \leftarrow f_{\mathrm{B3}}^{32}(K_v, R, (\mathtt{0x2}\ll 58)\mid 0, b{=}125, d{=}27)$ replaces Draft 1's raw XOR $R \oplus K_v$. This kills both XOR key-substitution invariance $(R \oplus \Delta, K_v \oplus \Delta)$ and malicious-key weak-$K_M$ programmability ($R = \mathrm{IV}_{\mathrm{B3}} \oplus K_v$), costs +1 Verify call, and requires **zero** extra cryptographic collision assumption: once `0x3` locks $(K_v^*, R^*) = (K_v, R_i)$, $K_M^* = K_M$ holds unconditionally by determinism (`tweak1_km_reflexivity` in Lean 4).
3. **100% Fixed-$t$ Public Domains (including `0x3`!):** `0x3 H_SUBSET` splits into two fixed-$t$ compressions: $\mathrm{cv}_{\mathrm{sub}} \leftarrow f_{\mathrm{B3}}^{32}(K_v, R \parallel \mu, (\mathtt{0x3}\ll 58)\mid 0, 64, 27)$ and $X \leftarrow f_{\mathrm{B3}}^{32}(\mathrm{cv}_{\mathrm{sub}}, \operatorname{u32le}(\mathrm{ctr}_f), (\mathtt{0x3}\ll 58)\mid 1, 4, 27)$. Grinding still costs **1 compression per trial** ($b = 4$, 1 message word, $> 46$ bits of bit-level differential weight in Round 1 alone!), and **zero adversary-controlled bits appear in $t$ on any public domain `0x1..0xC`**.
4. **Fixed-State `0x1 K_V` & Fixed-$t$ `0xC H_WOTS`:** `0x1 K_V` hashes $\mathrm{pk\_seed} \parallel \mathrm{root}$ (40 B) under fixed $h = H_{\mathrm{const}}$ and fixed $t$, eliminating `0x63`'s free-start Round-1 annihilation ($\Delta h[0] = -\Delta m[0]$). `0xC H_WOTS` moves $\mathrm{ctr}_w$ from $v[12]$ into $m[4]$ ($b = 20$), eliminating `0x63`'s first-half-$G$ counter cancellation ($\Delta m[0] = \Delta \mathrm{ctr}_w = 2^k$).
5. **Suite-ID KDF & Per-Signature `K_salt` + Exact 7-Round `BLAKE2s(m=0)` Secret PRFs:** Master KDF commits to a 64-byte UTF-8 `SUITE_ID_64` before deriving $(S, \mathrm{pk\_seed})$ via $\mathrm{PRF}_{\mathrm{B2s7}}$; each signature derives a one-time $K_{\mathrm{salt},0} = f_{\mathrm{B3}}^{32}(S, K_v \parallel \mathrm{opt\_rand}, \dots)$ and level keys $K_{\mathrm{salt}}^{(\ell)} = \mathrm{PRF}_{\mathrm{B2s7}}(K_{\mathrm{salt},0}, \dots)$. All five secret-side PRF families (`0x4, 0x8, 0xD-lvl, 0xE, 0xF`) are **bit-for-bit identical** to 7-round `BLAKE2s` compression $F$ ($m = 0, f_0 = \mathtt{0xFFFFFFFF}, f_1 = 0$) AND (under `rev32`) to 14-round `ChaCha14-RevCarry`.
6. **Exact 6,520-Byte Wire Format & 499-Call Verify:** Identical wave-major 6,520-byte layout to `0x63` (zero unused bytes; verified by `wire_size_exact_6520` in Lean 4); Verify executes exactly **499** calls to $f_{\mathrm{B3}}^{32}$ on messages $|M| \le 56$\,B (+1 over `0x63`'s 498).

---

## 1. Primitive Definition

### 1.1 Raw 7-Round BLAKE3 Compression $f_{\mathrm{B3}}^{32}$
Let $\mathrm{IV}_{\mathrm{B3}} = (\mathtt{6A09E667}, \mathtt{BB67AE85}, \mathtt{3C6EF372}, \mathtt{A54FF53A}, \mathtt{510E527F}, \mathtt{9B05688C}, \mathtt{1F83D9AB}, \mathtt{5BE0CD19})$.
Given 32-byte state key $h$ (8 little-endian 32-bit words $h[0..7]$), message block $m$ of length $0 \le |m| \le 64$ bytes zero-padded to 64 bytes (16 little-endian 32-bit words $m[0..15]$), 64-bit tweak $t \in [0, 2^{62})$, 32-bit word $b$, and 32-bit flag word $d$:
1. Initialize 16-word state $v[0..15] = (h[0..7], \mathrm{IV}_{\mathrm{B3}}[0..3], t \bmod 2^{32}, \lfloor t / 2^{32} \rfloor, b, d)$.
2. Execute 7 full BLAKE3 rounds (`G` with right rotations $(16, 12, 8, 7)$ on the 4 columns then 4 diagonals, permuting $m$ by `PERM = [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]` after each round).
3. Output the 32-byte first half $f_{\mathrm{B3}}^{32}(h, m, t, b, d) = \operatorname{le32}(v[0]\oplus v[8], \ldots, v[7]\oplus v[15])$. The 64-byte XOF second half ($v[8..15]\oplus h[0..7]$) is **never read anywhere** in `BLINCS-0x64-fB3`.

Every public-domain call (`0x1..0xC`), KDF suite-commitment call (`0xE` block 0), `K_salt,0` call (`0xD` block 0), and `H_SALT` tree call uses the single flag $d = 27 = \mathtt{0x1B}$ (`KEYED_HASH | ROOT | CHUNK_END | CHUNK_START`).

### 1.2 Zero-Message 7-Round `BLAKE2s` / `ChaCha14-RevCarry` PRF ($\mathrm{PRF}_{\mathrm{B2s7}}$)
For a 32-byte secret key $K$ and 62-bit counter $t = (\mathrm{dom}\ll 58)\mid \mathrm{payload} < 2^{62}$, define:
\[
  \mathrm{PRF}_{\mathrm{B2s7}}(K, t) \;:=\; f_{\mathrm{B3}}^{32}\!\bigl(K,\, 0^{512},\, t,\, b_{\mathrm{magic}},\, d_{\mathrm{magic}}\bigr) \oplus K,
\]
where $b_{\mathrm{magic}} = \mathrm{IV}_{\mathrm{B3}}[6] \oplus \mathtt{0xFFFFFFFF} = \mathtt{0xE07C2654}$ and $d_{\mathrm{magic}} = \mathrm{IV}_{\mathrm{B3}}[7] = \mathtt{0x5BE0CD19}$.

**Lemma 1 (Exact Equivalence — Non-Tautologically Verified):**
Let $F_{\mathrm{B2s}}^{(7)}(h, m, t_{\mathrm{lo}}, t_{\mathrm{hi}}, f_0, f_1)$ denote the 7-round `BLAKE2s` compression function (using RFC 7693's `G` and `SIGMA` message schedule, reduced from 10 to 7 rounds; validated at 10 rounds against Python `hashlib.blake2s`). For every $K \in \{0,1\}^{256}$ and $t \in [0, 2^{62})$, setting $t_{\mathrm{lo}} = (t \bmod 2^{32}) \oplus \mathrm{IV}_{\mathrm{B3}}[4]$ and $t_{\mathrm{hi}} = \lfloor t / 2^{32}\rfloor \oplus \mathrm{IV}_{\mathrm{B3}}[5]$ yields:
\[
  \mathrm{PRF}_{\mathrm{B2s7}}(K, t) \;=\; F_{\mathrm{B2s}}^{(7)}\!\bigl(K,\, 0^{512},\, t_{\mathrm{lo}},\, t_{\mathrm{hi}},\, \mathtt{0xFFFFFFFF},\, 0\bigr).
\]
*Proof.* When $m = 0^{512}$, the message schedules `PERM` and `SIGMA` both inject $0$ at every addition, so the 7 round permutations coincide identically; $v[0..7] = K$, $v[8..11] = \mathrm{IV}_{\mathrm{B3}}[0..3]$, $v[12..13] = (t \bmod 2^{32}, \lfloor t/2^{32}\rfloor) = (\mathrm{IV}_{\mathrm{B3}}[4]\oplus t_{\mathrm{lo}}, \mathrm{IV}_{\mathrm{B3}}[5]\oplus t_{\mathrm{hi}})$, $v[14] = \mathrm{IV}_{\mathrm{B3}}[6]\oplus \mathtt{0xFFFFFFFF} = b_{\mathrm{magic}}$, $v[15] = \mathrm{IV}_{\mathrm{B3}}[7]\oplus 0 = d_{\mathrm{magic}}$, and the BLAKE2s feed-forward $h \oplus v[0..7] \oplus v[8..15]$ matches $f_{\mathrm{B3}}^{32} \oplus K$. Independently verified 1,000/1,000 against SIGMA-scheduled `BLAKE2s` in `blincs_0x64_fb3_ref.py` (`PASS 1–2`). $\square$

*Terminology discipline:* RFC 7693 specifies 10 rounds for full BLAKE2s, so Lemma 1 reduces secret-key PRF security to 7-round `BLAKE2s` compression $F$ keyed via $h$ with $m = 0$ and final-block flag $f_0 = \mathtt{0xFFFFFFFF}, f_1 = 0$ (equivalently, 7-round `BLAKE3` compression at $m = 0$, or under `rev32` conjugation, 14-round `ChaCha14-RevCarry`).

---

## 2. Normative Parameters, Domain Layout, and Algorithms

### 2.1 Core Parameters & Suite Constants
- **Suite ID (64 B):** `SUITE_ID_64 = "BLINCS-0x64-fB3-n16-h66-d3-k16a10-w4s72-f4-hardened-2026-12-08\x00\x00"`
- **Fixed `K_V` state key (32 B):** `H_CONST = SHA-256("BLINCS-0x64-fB3-KV-HCONST-v1" || SUITE_ID_64)` (public nothing-up-my-sleeve constant; `0x64-fB3` never depends on SHA-256 at runtime—`H_CONST` is a fixed 32-byte literal).
- **Signature cap:** $q_s = 10^9$ per key; multi-user target $U = 10^{15}$ keys.
- **Widths:** $n = 16$\,B (128 b) tree/chain nodes; $\kappa = 32$\,B (256 b) keys/salts/digests; 24\,B `pk_seed`, expanded to $P = \mathrm{pk\_seed}\,(24\,\text{B}) \parallel \texttt{"BLINCS\textbackslash 0\textbackslash x64"}\,(8\,\text{B})$.
- **Geometry:** 3-layer hypertree $[h_0, h_1, h_2] = [7, 8, 16]$ ($H = 31$, layer 0 bottom $\to$ layer 2 top, split $8+8$ at `top_mid`); FORS $k = 16$ trees of height $a = 10$ ($g_f = 8$-bit grinding); WOTS+C $w = 4, L = 64, \Sigma = 72$, canonical $\mathrm{ctr}_w < 2^{21}$; 4-ary `Fold4` on `0x7` ($16 \to 4 \to 1$) and `0xA` ($64 \to 16 \to 4 \to 1$).
- **Master secret key:** 32-byte uniform `master_seed`. Default `opt_rand` for deterministic signing is $0^{32}$; hedged signing supplies 32 bytes from a CSPRNG.

### 2.2 Complete Domain Table (All $t = (\mathrm{dom}\ll 58)\mid \mathrm{payload} < 2^{62}$)

| Dom | Name | Key $h$ | Payload $[57:0]$ in $t$ | Input $m$ | Word $b$ (`v[14]`) | Flag $d$ | Out |
|---|---|---|---|---|---|---|---|
| `0x0` | `H_SALT` (short, $|M|\le 24$) | $K_{\mathrm{salt}}^{(0)}$ | `0` | $\mathrm{opt\_rand} \parallel M$ | $128 + |M| \in [128,152]$ | `27` | 32 B |
| `0x0` | `H_SALT` (long leaf, $|M|>24$) | $K_{\mathrm{salt}}^{(0)}$ | $j \in [0, 2^{58})$ | $\mathrm{block}_j$ ($1..64$\,B) | $|\mathrm{block}_j| \in [1,64]$ | `27` | 32 B |
| `0x0` | `H_SALT` (long int., $\ell \in [1,58]$) | $K_{\mathrm{salt}}^{(\ell)}$ | $j \in [0, 2^{58-\ell})$ | $L \parallel R$ (64\,B) | $64 + \ell \in [65,122]$ | `27` | 32 B |
| `0x0` | `H_SALT` (long root-len) | $K_{\mathrm{salt}}^{(D+1)}$ | `0` | $\mathrm{cv}_{\mathrm{tree}} \parallel 0^{24} \parallel \operatorname{le64}(|M|)$ | `123` | `27` | 32 B |
| `0x0` | `H_SALT` (long fin.) | $K_{\mathrm{salt}}^{(D+2)}$ | `0` | $\mathrm{opt\_rand} \parallel \mathrm{cv}_{\mathrm{root}}$ | `124` | `27` | 32 B |
| `0x1` | `K_V` | $H_{\mathrm{const}}$ | `0` | $\mathrm{pk\_seed}\,(24) \parallel \mathrm{root}\,(16)$ | `40` | `27` | 32 B |
| `0x2` | `K_M` | $K_v$ | `0` | $R$ (32\,B) | `125` | `27` | 32 B |
| `0x2` | `H_MSG` (short, $|M|\le 56$) | $K_M$ | `0` | $M \parallel 0^{56-|M|} \parallel \operatorname{le64}(|M|)$ | $128 + |M| \in [128,184]$ | `27` | 32 B |
| `0x2` | `H_MSG` (long leaf, $|M|>56$) | $K_M$ | $j \in [0, 2^{58})$ | $\mathrm{block}_j$ ($1..64$\,B) | $|\mathrm{block}_j| \in [1,64]$ | `27` | 32 B |
| `0x2` | `H_MSG` (long int., $\ell \in [1,58]$) | $K_M$ | $j \in [0, 2^{58-\ell})$ | $L \parallel R$ (64\,B) | $64 + \ell \in [65,122]$ | `27` | 32 B |
| `0x2` | `H_MSG` (long fin.) | $K_M$ | `0` | $\mathrm{cv}_{\mathrm{tree}} \parallel 0^{24} \parallel \operatorname{le64}(|M|)$ | `123` | `27` | 32 B |
| `0x3` | `H_SUBSET` pre | $K_v$ | `0` | $R \parallel \mu$ (64\,B) | `64` | `27` | 32 B |
| `0x3` | `H_SUBSET` grind | $\mathrm{cv}_{\mathrm{sub}}$ | `1` | $\operatorname{u32le}(\mathrm{ctr}_f)$ (4\,B) | `4` | `27` | 32 B |
| `0x4` | `FORS_PRF` | $S$ | $(J\ll 13)\mid \mathrm{pair}$ ($\mathrm{pair} < 8192$) | $0^{512}$ | $b_{\mathrm{magic}}$ | $d_{\mathrm{magic}}$ | 32 B (2 leaves) |
| `0x5` | `FORS_LEAF` | $P$ | $(J\ll 14)\mid g$ ($g < 16384$) | $s_{J,g}$ (16\,B) | `16` | `27` | 16 B |
| `0x6` | `FORS_NODE` | $P$ | $(J\ll 17)\mid (h\ll 13)\mid u$ ($h \in [1,10], u < 8192$) | $L \parallel R$ (32\,B) | `32` | `27` | 16 B |
| `0x7` | `H_COMMIT` | $P$ | $(J\ll 4)\mid (\mathrm{lvl}\ll 2)\mid q$ ($\mathrm{lvl} \in \{0,1\}, q < 4$) | $4\times 16$\,B (64\,B) | `64` | `27` | 16 B |
| `0x8` | `WOTS_PRF` | $S$ | $(\ell\ll 36)\mid (\mathrm{gi}\ll 5)\mid \mathrm{pair}$ ($\mathrm{pair} < 32$) | $0^{512}$ | $b_{\mathrm{magic}}$ | $d_{\mathrm{magic}}$ | 32 B (2 chains) |
| `0x9` | `WOTS_CHAIN` | $P$ | $(\ell\ll 39)\mid (\mathrm{gi}\ll 8)\mid (c\ll 2)\mid \mathrm{step}$ | $x$ (16\,B) | `16` | `27` | 16 B |
| `0xA` | `WOTS_OTK` | $P$ | $(\ell\ll 37)\mid (\mathrm{gi}\ll 6)\mid (\mathrm{lvl}\ll 4)\mid q$ | $4\times 16$\,B (64\,B) | `64` | `27` | 16 B |
| `0xB` | `HT_NODE` | $P$ | $(\ell\ll 44)\mid (\mathrm{tree}\ll 20)\mid (h\ll 15)\mid u$ | $L \parallel R$ (32\,B) | `32` | `27` | 16 B |
| `0xC` | `H_WOTS` | $P$ | $(\ell\ll 31)\mid \mathrm{gi}$ | $\mathrm{val}_\ell\,(16) \parallel \operatorname{u32le}(\mathrm{ctr}_w)\,(4)$ | `20` | `27` | 16 B |
| `0xD` | `KDF_SALT` base | $S$ | `0` | $K_v \parallel \mathrm{opt\_rand}$ (64\,B) | `64` | `27` | 32 B |
| `0xD` | `KDF_SALT` level $\ell$ | $K_{\mathrm{salt},0}$ | $1 + \ell$ ($\ell \in [0, 60]$) | $0^{512}$ | $b_{\mathrm{magic}}$ | $d_{\mathrm{magic}}$ | 32 B |
| `0xE` | `KDF_SUITE` | $\mathrm{master\_seed}$ | `0` | `SUITE_ID_64` (64\,B) | `64` | `27` | 32 B |
| `0xE` | `KDF_S` | $K_{\mathrm{suite}}$ | `1` | $0^{512}$ | $b_{\mathrm{magic}}$ | $d_{\mathrm{magic}}$ | 32 B |
| `0xF` | `KDF_PKSEED` | $K_{\mathrm{suite}}$ | `0` | $0^{512}$ | $b_{\mathrm{magic}}$ | $d_{\mathrm{magic}}$ | 24 B |

**Exact Long-Message Tree Rule (`0x0` and `0x2`):** Partition $M$ ($|M| < 2^{64}$ bytes) into $N = \lceil |M|/64 \rceil \le 2^{58}$ blocks of 64 bytes (final block $1..64$ bytes). Hash leaves at level $0$ with $b = |\mathrm{block}_j|$. Repeatedly pair adjacent nodes `(2j, 2j+1)` at level $\ell = 1, 2, \dots, L$ ($b = 64 + \ell$); if an odd trailing node exists at level $\ell - 1$, promote it unchanged to level $\ell$ without hashing. For `0x0 H_SALT`, set $D = \max(1, L)$ so $D+1 \ge 2$ and $D+2 \ge 3$ never collide with level $0..L$ keys.

**Normative Selector Parsing (`Parse(X)`), Counter Rules, and Wire Format (6,520 B):**
- `Parse(X)`: require `X[4] == 0` (8-bit grind); $J = \operatorname{u32le}(X[0:4)) \mathbin{\&} \mathtt{0x7FFFFFFF}$; extract sixteen 10-bit indices $x_0, \ldots, x_{15}$ sequentially little-endian from `X[12:32)`. (199 active bits: 8 grind + 31 $J$ + 160 FORS.)
- Signers **MUST** select the smallest valid $\mathrm{ctr}_f \in [0, 2^{32})$ and smallest valid $\mathrm{ctr}_w \in [0, 2^{21})$ with $\sum_{c=0}^{63} d_c = 72$ (determinism is mandatory because hypertree WOTS+C keys are reused across signatures). Verifiers **MUST** reject any $\mathrm{ctr}_w \ge 2^{21}$, any $\sum d_c \ne 72$, any `X[4] != 0`, and any wire length $\ne 6{,}520$\,B.
- **Exact 6,520-Byte Wave-Major Layout (0 unused bytes; `wire_size_exact_6520` in Lean 4):**
  `[0,32)` $R$ (32 B) | `[32,56)` `pk_seed` (24 B) | `[56,60)` `ctr_f` (u32le, 4 B) | `[60,72)` `ctr_w[0..2]` (3×u32le, 12 B) | `[72,136)` 4 checkpoints `[val_0, root_L0, root_L1, top_mid]` (64 B) | `[136,392)` 16 FORS leaves (256 B) | `[392,3464)` 3×64 WOTS+C nodes (3,072 B) | `[3464,6520)` 191 wave-major Merkle siblings (3,056 B: waves $w=0..6$ width 20, $w=7$ width 19, $w=8..9$ width 16). Every byte is consumed by Verify.
- **Exact Compression Counts:**
  - **Verify ($|M| \le 56$\,B):** $1\,(\mathrm{K\_M}) + 1\,(\mathrm{H\_MSG}) + 2\,(\mathrm{0x3}) + 16\,(\mathrm{0x5}) + 160\,(\mathrm{0x6}) + 5\,(\mathrm{0x7}) + 3\times(1+72+21)\,(\mathrm{WOTS}) + 31\,(\mathrm{0xB}) + 1\,(\mathrm{0x1}) = \mathbf{499}$ calls to $f_{\mathrm{B3}}^{32}$ (verified by `blincs_0x64_fb3_ref.py` `PASS 5`). For $|M| > 56$\,B, `H_MSG` adds $2\lceil |M|/64\rceil + 1$ calls ($\approx 1.88\times$ standard BLAKE3's 1,024\,B chunks on 1 MiB messages—the explicit cost of eliminating all internal `cv`-chaining collisions inside `H_MSG`).
  - **KeyGen (full layer-2 tree):** $3\,(\mathrm{KDF}) + 65{,}536 \times (32\,(\mathrm{0x8}) + 192\,(\mathrm{0x9}) + 21\,(\mathrm{0xA})) + 65{,}535\,(\mathrm{0xB}) + 1\,(\mathrm{0x1}) = \mathbf{16{,}121{,}859}$ calls (+6.8% over `0x63` due to 32-B `PRF_B2s7` vs 64-B XOF).

---

## 3. Security Reductions (Honest Standard-Model vs. Ideal-Model Separation)

We state every security claim with explicit multi-user ($U \le 10^{15}$) and signing-query ($q_s \le 10^9$) factors, clearly distinguishing **standard-model reductions** from the **ideal-compression FORS occupancy bound**.

### Theorem 1 (Secret-Key PRF Reduction — Standard Model, Multi-User $U$)
Replacing `0xE/0xF` KDF outputs $(S, \mathrm{pk\_seed})$, `0x4/0x8` leaf/chain secrets, and `0xD/0x0` `H_SALT` salt outputs $R_i$ by uniform random values changes any adversary's advantage across $U$ users and $q_s$ signatures per user by at most:
\[
  \mathrm{Adv}_{\mathrm{mu-PRF}}^{(U,\text{suite})}(f_{\mathrm{B3}}^{32})
  + \mathrm{Adv}_{\mathrm{mu-PRF}}^{(U,\mathrm{B2s7})}
  + \mathrm{Adv}_{\mathrm{mu-PRF}}^{(U, \mathrm{KDF\_SALT})}(f_{\mathrm{B3}}^{32})
  + (D_{\max} + 3)\cdot \mathrm{Adv}_{\mathrm{mu-PRF}}^{(U q_s, \mathrm{H\_SALT})}(f_{\mathrm{B3}}^{32})
  + \frac{\sigma_{\mathrm{salt}}^2}{2^{257}},
\]
where $D_{\max} \le 58$ is the maximum tree depth of signed messages and $\sigma_{\mathrm{salt}}$ is the total number of `H_SALT` compressions across all queries (the BCK-style level-keyed tree hybrid bounds collisions per level cleanly in $\sigma_{\mathrm{salt}}$ rather than $U q_s L_{\max}$). Because `K_salt,0` is derived fresh per signature under $S$ on $K_v \parallel \mathrm{opt\_rand}$ and each level $\ell$ uses a distinct key $K_{\mathrm{salt}}^{(\ell)}$ via `PRF_B2s7`, every tree compression uses an independent key; the standard-model PRF assumptions rest solely on 256-bit-keyed $f_{\mathrm{B3}}^{32}$ and 7-round `BLAKE2s(m=0)`.

### Theorem 2 (Binding & Tweak-1 Message Extraction — Standard Model, Factor-1)
Let a valid SUF-CMA forgery $(M^*, \mathrm{sig}^*)$ pass `Verify(K_v, M^*, sig^*)` for target user $u^* \in [1..U]$, yielding $(R^*, \mathrm{pk\_seed}^*, \mathrm{ctr}_f^*, \mathrm{ctr}_w^*, \mu^*, \mathrm{cv}_{\mathrm{sub}}^*, X^*, J^*, x^*_{0..15}, \widehat{\mathrm{root}}^*)$.

- **Branch 2.1 (`0x1 K_V` Key Binding):** If $(\mathrm{pk\_seed}^*, \widehat{\mathrm{root}}^*) \ne (\mathrm{pk\_seed}, \mathrm{root})$, then $(\mathrm{pk\_seed}^* \parallel \widehat{\mathrm{root}}^*)$ is an exact **fixed-state ($h = H_{\mathrm{const}}$), fixed-tweak ($t = \mathtt{0x1}\ll 58$), fixed-length ($b = 40$)** 256-bit second preimage on $f_{\mathrm{B3}}^{32}$ against one of the $U$ honest targets (multi-target $U$-key TCR / 2nd-preimage: classical $2^{256}/U \approx 2^{206}$ for $U = 10^{15}$; quantum Grover $\approx 2^{103}$).
- **Branch 2.2 (`0x3 H_SUBSET` Binding + Tweak-1 `K_M` Reflexivity):** Otherwise $(\mathrm{pk\_seed}^*, \widehat{\mathrm{root}}^*) = (\mathrm{pk\_seed}, \mathrm{root})$ and $P^* = P$. Let $i$ be any signing query with identical final `0x3` output $X^* = X_i$:
  - If $\mathrm{cv}_{\mathrm{sub}}^* = \mathrm{cv}_{\mathrm{sub},i}$ and $\mathrm{ctr}_f^* \ne \mathrm{ctr}_f,i$, then $\operatorname{u32le}(\mathrm{ctr}_f^*)$ is a **fixed-state, fixed-tweak, $b = 4$** 256-bit second preimage on `0x3` step 2.
  - If $\mathrm{cv}_{\mathrm{sub}}^* \ne \mathrm{cv}_{\mathrm{sub},i}$ and $X^* = X_i$, that is a 256-bit extended collision on `0x3` step 2 (`h* != h` at fixed $t, b = 4$).
  - If $\mathrm{cv}_{\mathrm{sub}}^* = \mathrm{cv}_{\mathrm{sub},i}$ and $(R^*, \mu^*) \ne (R_i, \mu_i)$, then $R^* \parallel \mu^*$ is a **fixed-state ($h = K_v$), fixed-tweak ($t = \mathtt{0x3}\ll 58$), $b = 64$** 256-bit second preimage on `0x3` step 1.
  - **Otherwise $(R^*, \mu^*) = (R_i, \mu_i)$!** By **`tweak1_km_reflexivity` (Lean 4)**, since $K_v^* = K_v$ and $R^* = R_i$, $K_M^* = f_{\mathrm{B3}}^{32}(K_v, R^*, \dots) = K_M$ holds **unconditionally by determinism** (zero collision assumption on `K_M`!).
- **Branch 2.3 (`0x2 H_MSG` Factor-1 Fixed-Key Tree Extraction):** If $M^* \ne M_i$ yet $\mu^* = \mu_i$ under the identical key $K_M^* = K_M$:
  - Walking top-down from the finalizer (`b = 123` for $|M| > 56$ vs `b = 128 + |M|` for $|M| \le 56$) through internal nodes (`b = 64 + \ell`) to leaves (`b = |\mathrm{block}_j|`), because every node in the entire `H_MSG` tree shares the **same key $K_M$**, the **same flag $d = 27$**, and pairwise-disjoint $(t, b)$ roles (`packTweak58_injective`, `bRole_injective`), the first node where the two transcripts differ extracts a **factor-1, same-key ($h = K_M$), fixed-tweak 256-bit collision/TCR** on $f_{\mathrm{B3}}^{32}$ (specifically, same-$(t,b)$ second preimage whenever $|M^*| = |M_i|$ or the divergence is inside the shared subtree; different-$b$ same-key collision when one message is short $\le 56$\,B and the other is long $> 56$\,B, or when $|M^*| \ne |M_i|$ hits at the finalizer). Note that because $K_M$ is fresh and pseudorandom per signature ($q_s$ keys per user, $U q_s$ multi-user), the reduction targets **multi-key (`U q_s`) 256-bit TCR** on $f_{\mathrm{B3}}^{32}$ (classical $\ge 2^{128}$ even under plain CR, and $\approx 2^{256}/(U q_s) \approx 2^{176}$ under multi-target TCR; quantum Grover $\approx 2^{88}$).
- **Branch 2.4 (SUF-CMA Branch, $(R^*, M^*) = (R_i, M_i)$ with $\mathrm{sig}^* \ne \mathrm{sig}_i$):** Since $\mathrm{pk\_seed}^* = \mathrm{pk\_seed}$, $\mathrm{ctr}_f^* = \mathrm{ctr}_{f,i}$ (else Branch 2.2), and every wire byte is consumed by Verify (`wire_size_exact_6520`), $\mathrm{sig}^* \ne \mathrm{sig}_i$ must differ in at least one FORS/WOTS/HT node or $\mathrm{ctr}_w$, reducing directly to Theorem 3.1/3.2 below.

### Theorem 3 (Tree, Chain, & FORS Forgery Reductions — Multi-User $U = 10^{15}$)
When the forgery either produces a fresh $(J^*, x^*_{0..15})$ not matching any honest signing query on its $0x3$ output (or differs in any tree/chain/WOTS component):
1. **3.1 Hypertree / FORS Merkle Forgery (`0x5, 0x6, 0x7, 0xA, 0xB` — Standard Model):** Reconstructing a different preimage to any honest 128-bit node extracts a **fixed-state ($h = P$), fixed-tweak ($t$ uniquely encodes domain + address), fixed-$b$** 128-bit second preimage (`sm-tcr` / `sm-ow` on `0x5`). Because $P$ embeds the full 192-bit `pk_seed`, the probability that any two of $U = 10^{15}$ honest users share $P$ is $\binom{U}{2}/2^{192} < 2^{-93.3}$ (**zero** multi-user bucket degradation at $U = 10^{15}$!). Classical security: $2^{128}$ per target (multi-target over $Q_{\mathrm{pub}}$ public nodes bounded by standard SPHINCS+ `sm-tcr` loss); quantum Grover: $\approx 2^{64}$ per target.
2. **3.2 WOTS+C Forgery (`0x9, 0xC` — Standard Model):** Because every valid WOTS+C digest has constant digit sum $\Sigma = 72$, any distinct digest $d^* \ne d$ has some chain $c$ with $d^*_c > d_c$, requiring inverting an honest `0x9 WOTS_CHAIN` step (`sm-ow` under fixed $h = P$, fixed $t$, $b = 16$). Finding a distinct valid $(\mathrm{val}_\ell^*, \mathrm{ctr}_w^*) \ne (\mathrm{val}_\ell, \mathrm{ctr}_w)$ producing the identical digit vector $d^* = d$ is a **fixed-state ($h = P$), fixed-tweak ($t = (\mathtt{0xC}\ll 58)\mid (\ell\ll 31)\mid \mathrm{gi}$), $b = 20$** 128-bit second preimage on `0xC H_WOTS`.
3. **3.3 FORS Subset Occupancy (`0x3` — Ideal-Compression Model):** Modeling `0x3` step 2 as a uniform 256-bit compression function over $q_s = 10^9$ signatures across $2^{31}$ FORS instances ($\lambda = q_s/2^{31} \approx 0.4657$):
   - Single-trial forgery probability (exact Poisson mixture over $r \ge 0$ honestly signed subsets at $J^*$, times $2^{-8}$ grinding):
     \[
       p_{\mathrm{FORS}} = 2^{-8} \sum_{r=0}^{\infty} \frac{e^{-\lambda}\lambda^r}{r!}\bigl(1 - (1 - 2^{-10})^r\bigr)^{16} = \mathbf{2^{-141.77}}.
     \]
   - Conditioning on the empirical-density tail (as in `BLINCS_SECURITY_REDUCTION.tex`, `ForsOccupancy.lean`), the per-query ideal-model forgery success probability stays below $2^{-134.73}$ (well beyond 128-bit classical security; quantum Grover over $2^{141.77}$ requires $\approx 2^{70.9}$ queries). Because each user's `0x3` step 1 is keyed by a unique 256-bit $K_v$, multi-user queries do not cross-pollinate across users.

### BUFF Properties (Explicit, Non-Overclaimed)
- **Exclusive Ownership (CEO / DEO) & Non-Resignability (NR):** `0x1 K_V` commits to $(\mathrm{pk\_seed}, \mathrm{root})$ under fixed $H_{\mathrm{const}}$ (256-bit binding), and `K_M = f_B3(K_v, R, b=125)` binds $K_v$ non-malleably into `H_MSG` (killing Audit #1's `(R ⊕ Δ, K_v ⊕ Δ)` XOR invariance).
- **Message-Bound Signatures (MBS):** Finding $(M_1 \ne M_2)$ sharing a single signature under an adversarial key requires colliding either `H_MSG` (256-bit CR under $K_M$) or the 199-bit active slice of `0x3` (`Parse(X)`, birthday bound $\approx 2^{99.5}$–$2^{104}$ against a malicious signer choosing $K_v$ and grinding `ctr_f`). We state the exact $\approx 2^{100}$ MBS bound explicitly rather than overclaiming $2^{128}$.

---

## 4. Hardened Catastrophic-Failure Immunity Catalog (Verifier-Reachable Slice)

**Theorem 4.1 (General Verifier-Reachable Slice Immunity Lemma — Mechanized in Lean 4 as `verifier_reachable_immunity`):**
Let $\Sigma \subseteq \mathcal{X}$ be the set of all compression inputs $(h, m, t, b, d)$ reachable by `KeyGen`, `Sign`, and `Verify` on **arbitrary adversarial inputs** $(v, M^*, \mathrm{sig}^*)$. For ANY modified compression function $f'$ that agrees with $f_{\mathrm{B3}}^{32}$ on $\Sigma$ ($f'(x) = f_{\mathrm{B3}}^{32}(x)$ for all $x \in \Sigma$) — even if $f'$ is completely broken (zeroed, linear, or adversarial) on 100% of $\mathcal{X} \setminus \Sigma$ — the exact EUF-CMA and SUF-CMA advantage difference is **strictly zero ($\Delta = 0$)**.

Applying Theorem 4.1 to `BLINCS-0x64-fB3` yields **seven exact, non-vacuous structural immunities** (with every Audit #1 / #3 overclaim excised):

1. **Zero BLAKE3 `DERIVE_KEY` / `W0` / Streaming-Flag Surface ($\Delta = 0$):** Every `BLINCS-0x64-fB3` call uses either $d = 27$ or $(m = 0, b_{\mathrm{magic}}, d_{\mathrm{magic}})$. Destroying all other $2^{32} - 2$ flag words (including `DERIVE_KEY_CONTEXT = 32`, `DERIVE_KEY_MATERIAL = 64`, `PARENT = 4` alone, `CHUNK_START` alone) causes **$\Delta = 0$** across EUF-CMA, SUF-CMA, and BUFF.
2. **Zero 64-Byte XOF Second-Half Surface ($\Delta = 0$):** Destroying bytes $[32:64)$ of every compression output causes **$\Delta = 0$** (never read anywhere).
3. **Zero Unread-Half Surface on 128-Bit Tree/Chain Domains ($\Delta = 0$):** Destroying bytes $[16:32)$ of `0x5, 0x6, 0x7, 0x9, 0xA, 0xB, 0xC` causes **$\Delta = 0$**.
4. **Zero High-Counter Surface ($t \ge 2^{62}$, $\Delta = 0$):** Every reachable call satisfies $t < 2^{62}$ (bits $[63:62] = 0$); destroying all $t \ge 2^{62}$ causes **$\Delta = 0$**.
5. **Zero Unread `0x3` Bit Surface ($\Delta = 0$):** Destroying the 57 unused bits of `0x3` step 2 (`X[3]` bit 7 and `X[5:12)`) causes **$\Delta = 0$**.
6. **Complete Tweak-Changing Collision Immunity on ALL Public Domains `0x1..0xC` ($\Delta = 0$ for EUF-CMA & SUF-CMA):** Because `0x3` step 2 moved `ctr_f` out of $t$ into $m[0]$ and `0xC` moved `ctr_w` out of $t$ into $m[4]$, **not a single public domain `0x1..0xC` has any adversary-controlled bit in $t$** (every public $t$ is deterministically fixed by $(J, x_{0..15})$ and tree geometry). Thus an oracle that breaks `f_B3` for any $t^* \ne t$ cannot be triggered on any public domain's honest target under fixed $P$ and $|M^*| = |M_i|$! (For $|M^*| \ne |M_i|$, `H_MSG` leaves at distinct indices $j \ne j'$ are compared at their own indices; only the finalizer vs short path crosses $b$, never $t$ at the same role.)
7. **Zero Fixed-Input Planted-Pair Vulnerability on Internal Tree/Chain Domains `0x5..0xC` (Honest Random Targets):** Planting a fixed colliding message pair (e.g., $0^b \leftrightarrow 1^b$) on internal domains `0x5..0xC` (where all honest targets are uniform random 128-bit hashes or PRF outputs, **explicitly excluding** adversary-chosen `H_MSG` leaves!) adds advantage at most $Q_{\mathrm{hon}} / 2^{128} < 2^{-80}$. *(Audit #1 fix: `H_MSG` leaves are explicitly excluded because the adversary chooses $M_i$ and $M^*$!)*
8. **Explicit Non-Trivial Oracle Separations (Specific Models Only):** Relative to the specific modified oracle that zeroes the top 8 bits of `0x9 WOTS_CHAIN` (breaking `sm-ud` with advantage $255/256$ while preserving 120-bit one-wayness on the remaining 120 bits), WOTS+C still retains $\approx 120$-bit unforgeability—note this holds strictly for entropy-preserving bias oracles, NOT arbitrary constant-collapsing `sm-ud` breaks (per Opus `audit2` counterexample).

---

## 5. Machine-Checked Bit-Level ARX Bounds (`drat-trim` + Lean 4)

Every domain of `BLINCS-0x64-fB3` is backed by exact bit-level `kissat 4.0.4` + `drat-trim` UNSAT proofs (274 SHA-256-anchored files = 137 complete pairs in `/Users/jasonhadler/tmp/arx-sat/CERT_LEDGER_SHA256.txt`) composed via Lean 4 (`Blincs128/BitLevelArxBounds.lean`, 34 theorems, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom axioms; 18 Monte Carlo validations: 16/18 at ratio `1.00`, 2/18 3-SR linear with `1.28–1.37×` hull factor). *Honest scope:* these proofs exhaustively rule out **single Markov differential characteristics (`EDP`) and linear trails**; they do not by themselves rule out multi-trail hulls, differential-linear/boomerang bridges, or known-key rebound attacks.

| `BLINCS-0x64-fB3` Domains | `f_B3` Profile | `drat-trim` + Lean 4 Certified Bound |
|---|---|---|
| **`0x4, 0x8, 0xD(level), 0xE(1), 0xF`** (`PRF_B2s7`) | `m = 0`, 256-b folded out (`14 SR`) | **Linear (free 512-b $\Gamma_{\mathrm{in}}$):** $|\mathrm{cor}|^2 \le \mathbf{2^{-130}}$ (`W ≥ 65`, `cor_lin14_all5_ge_130`)<br>**Diff (fixed-key $\Delta K=0$ `T`-only, 256-b coll):** $\mathrm{EDP} \le \mathbf{2^{-130}}$ (`45+29+29+27`, `cor_fb3_m0_diff_coll256_ge_130`) |
| **`0x3` Step 2** (`ctr_f` grind) | Fixed `cv_sub`, `b = 4` (`m[1..15]=0`) | `R=1 ≥ 52` DRAT; `R(0..1) ≥ 73` DRAT (`b=72`); `R(2..4) ≥ 30` DRAT (`b=29`); `R(5..6, c128) ≥ 18` DRAT $\implies$ **7R $\ge \mathbf{121}$ bits DRAT (`cor_fb3_fixed_b4_7r_ge_121`)** |
| **`0x5, 0x9`** (FORS leaf, WOTS+C chain) | Fixed `P`, `b = 16` (`m[4..15]=0`) | `R=1 ≥ 25` DRAT; `R(0..1) ≥ 47` DRAT (`b=46`); `R(2..3) ≥ 1` DRAT; `R(4..6, c128) ≥ 29` DRAT (`b=28`) $\implies$ **7R $\ge \mathbf{77}$ bits DRAT (`cor_fb3_fixed_b16_7r_ge_77`)** |
| **`0xC`** (`H_WOTS`) | Fixed `P`, `b = 20` (`m[5..15]=0`) | `R=1 ≥ 25` DRAT; `R(0..1) ≥ 43` DRAT (`b=42`) |
| **`0x6, 0xB`** (2-ary Merkle nodes) | Fixed `P`, `b = 32` (`m[8..15]=0`) | `R=1 ≥ 25` DRAT; `R(0..1) ≥ 32` DRAT; `R(2..4) ≥ 19` DRAT; `R(5..6, c128) ≥ 6` DRAT (`R4..6 ≥ 23` DRAT) $\implies$ **7R $\ge \mathbf{57}$ bits DRAT** |
| **`0x7, 0xA`** (4-ary), **`0x2`** (`H_MSG`) | Fixed key, `b = 64` (`m[0..15]`) | `R=1 = 1` exact (`Δm[15]=0x80000000`, skips Half-Round 0!); `R(0..1) ≥ 22` DRAT; `R(2..4) ≥ 18` DRAT; `R(5..6, c256) ≥ 6` DRAT $\implies$ **7R $\ge \mathbf{46}$ bits DRAT** |

*Note:* The `25×` Round-1 cliff between `b ≤ 32` (`R = 1 = 25` exact) and 4-ary `b = 64` (`R = 1 = 1` exact) directly motivated **`BLINCS-0x65`** (`/Users/jasonhadler/tmp/blincs-0x64-research/BLINCS_0x65.md`), which restores 100% literal unmodified `BLAKE3` API compatibility AND eliminates all `b = 64` tree calls (`b ≤ 32` on 100% of `0x3`-grind and `0x5..0xC`) while still executing fewer Verify calls (`635`) than live `BLINCS-128` (`641`) and running `1.84×` faster than `0x64-fB3` on 1 MiB messages.
