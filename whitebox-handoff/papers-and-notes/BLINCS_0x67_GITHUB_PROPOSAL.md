# BLINCS-0x67[BLAKE3]: Draft RFC & Benchmark Proposal

**Draft status (`BLINCS-0x67-draft-2`, `q_s = 10^9` sigs/key):** Following Devon's `526c6f2` real-silicon `m = 0` assembly benchmark of `0x66`, this proposal upgrades `BLINCS[BLAKE3]` for stronger white-box ARX differential margins, cleaner outer-hash keying, much faster KeyGen, smaller caches, and lower WOTS+ `SM-UD` loss — while keeping **100% literal unmodified `BLAKE3`** (`b3sum --keyed --raw --seek`), `g = 0`, and `p_fail = 0`.

**Recommended default candidate:** **`0x67-B`** (`5,920 B` sig, `48 B` VK, `102.0 b` at `100×` cap overrun), alongside **`0x67-F`** (`5,312 B`, fastest Verify est.) and **`0x67-S`** (`5,360 B`, `w = 16`, smallest cache) for real-silicon benchmarking before freezing the canonical profile and auth-path wire order (`tree-major-draft` below).

**Runnable artifacts & machine-checked proofs (all in [`jasonhadler25/blincs-drafts/tree/main/blincs-0x67`](https://github.com/jasonhadler25/blincs-drafts/tree/main/blincs-0x67)):**
- **Reference implementation (Python, not constant-time / not for production):** [`blincs_0x67_ref.py`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/blincs_0x67_ref.py) — cross-verified byte-for-byte against literal `b3sum` (`8/8` `m = 0` domains + `8/8` outer lengths `0..3000 B`), `21/21` tamper rejections per profile, built-in `--gen-kat` and `--verify-kat`.
- **Full-parameter production KATs (zero toy truncation):** [`blincs_0x67_kat.json`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/blincs_0x67_kat.json) — exact `h_top = 15 / 16 / 14` production keys and full signatures (`5,920 / 5,312 / 5,360 B`, `tree-major-draft` wire order), verified in `< 0.1 s` via `python3 -B blincs_0x67_ref.py --verify-kat blincs_0x67_kat.json`.
- **Security & calibration script:** [`analyze_0x67_reductions.py`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/analyze_0x67_reductions.py) — exact Poisson-Chernoff multi-user FORS occupancy (`q_s = 10^9`), `BUFF MBS`, fold counts, and `526c6f2`-calibrated timing estimates.
- **SAT/DRAT encoder:** [`prove_0x67_whitebox.py`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/prove_0x67_whitebox.py) — generates all `v47` and `v07` `m = 0` CNFs verified by `drat-trim`.
- **Dual formal proofs (Lean 4 `v4.36.0` + HOL Light `3.2.0`):** [`Blincs0x67Whitebox.lean`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/Blincs0x67Whitebox.lean) + [`lean4_0x67_axiom_audit.log`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/lean4_0x67_axiom_audit.log) (`#print axioms`: standard axioms only, `37/37` jobs, 0 warnings) and [`blincs_0x67_whitebox.ml`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/blincs_0x67_whitebox.ml) + [`hol_0x67_axiom_audit.log`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/hol_0x67_axiom_audit.log) (`17/17` theorems, `hyp = []`, 3 standard axioms only), plus Paper 1's [`InteractiveGames.lean`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/InteractiveGames.lean).

---

## 1. Six Targeted Upgrades Over `0x66`

1. **`48 B` `VK = pk_seed (16 B) || root32 (32 B)` + `+16 B` `top_mid` checkpoint (net `-8 B` vs `0x66`):**
   - Removes `24 B` `pk_seed` from every signature and expands the top root from `16 B` to `32 B` (`root32` via a 32-byte XOF read at the top root — **0 extra compressions**).
   - **Honest security scope:** `root32` raises `VK` uniqueness to `256` bits (`U^2 / 2^{257} ≈ 2^{-157}` birthday at `U = 10^{15}`) and provides `128`-bit `BUFF DEO/CEO`, without raising single-user internal node collision resistance above `128` bits (`2^{64}` generic birthday on 128-bit nodes). Direct per-user key-prefix salt is `128`-bit `pk_seed` (`U^2 / 2^{129} ≈ 2^{-29.3}` pair birthday at `U = 10^{15}`, giving at most a `2×` multi-target factor on colliding pairs; triple collision `< 2^{-109}`). In `C_2` Call 2 and fold steps `s >= 1`, user separation is inherited via the chained 16-byte accumulator; `0x8`/`0x9` PRF use per-user secret `sk_seed` (no `pk_seed`).
   - Adding a `16 B` `top_mid` checkpoint at `h_bot = h_top // 2` splits top-tree Verify depth in half (`7 + 8` on `B`, `8 + 8` on `F`, `7 + 7` on `S`), keeping parallel Verify depth at `<= 8` Merkle steps.

2. **Outer fixed-key pre-keying (`0x1` / `0x2`):**
   - `K_msg = BLAKE3_keyed(SUITE_ID_32, R || VK)[:32]` (`80 B` = `2` compressions: `64 B + 16 B`, fixed public key `SUITE_ID_32`).
   - `digest = BLAKE3_keyed(K_msg, M)[:32]` (standard keyed `BLAKE3` over `M`).
   - **Scope:** Removes chosen-key hashing from the **outer message hash only** (fixing `0x66`'s `BLAKE3_keyed(R, ...)` outer key slot). Provides `128`-bit `BUFF DEO/CEO` via `root32` and per-profile `BUFF MBS = (H + k·a)/2`: **`83.0 b` (`B`), `87.5 b` (`F`), `87.0 b` (`S`)** (matching `0x66`'s `87.5 b` on `F`/`S`).

3. **`v47` key ordering on `C_1` and Step-0 calls (0 extra instructions):**
   - `C_1(pk_seed, t, x) = BLAKE3_keyed_m0(pk_seed || x, t)[:16]` (placing fixed `pk_seed` in `v[0..3]` and varying `x` in `v[4..7]` — **zero extra XOR or instructions**!).
   - In `r0`, `Δv[4..7]` immediately enters both `a1 = a + b` and `b1 = ROTR(b ^ c1, 12)`, boosting 1-SR from `2 -> 4`, 2-SR from `20 -> 26`, and 3-SR from `40 -> >= 46` (**`+6 b` end-to-end** over `0x66`'s `130 b`!).

4. **All keyed `m = 0` call shapes now `drat-trim` verified `>= 128 b` (single-characteristic Markov `EDCP`):**

   | Internal `m = 0` call shape | Prefix (`3 SR`) | Full `14 SR` (`7R`) arb. diff | `128`-bit coll (`24` final 3 SR*) | Notes |
   |---|---:|---:|---:|---|
   | **Global min — `v07` (`C_2` Call 2, fold `s >= 1`, `Δv[0..7] ≠ 0`)** | **`>= 38`** (`5`-col cover†) | **`<= 2^{-128}`** (`38+90`) | **`<= 2^{-122}`** (`38+60+24`) | Covers `45/54` (`w=8`) `0xA`, `12/17` `0x7`, half of `C_2` |
   | **`v47` (`C_1`, `0x3`, `0x4`, `C_2` Call 1, fold `s = 0`, `Δv[4..7] ≠ 0`)** | **`>= 46`** (`B45` 5-col) | **`<= 2^{-136}`** (`46+90`) | **`<= 2^{-130}`** (`46+60+24`) | `+6 b` end-to-end over `0x66` (`130 b`) |
   | **`0x8`/`0x9` PRF (`Δt ≠ 0`, `ΔK = 0`)** | **`>= 37`** | **`<= 2^{-127}`** (`37+90`) | `<= 2^{-132}` (256-bit coll) | Constant-key counter-input regime |
   | **Unconstrained 512-bit linear (all `m = 0`)** | `>= 23` | **`|cor|^2 <= 2^{-154}`** | — | `2·(23 + 3·18) = 154` |

   *\*Why `24` (vs `30`) on the final 3-SR 128-bit collision segment: truncating output to 128 bits leaves 384 output bits unconstrained at the feed-forward. Note that generic 128-bit node collision is `2^{64}` birthday regardless of differential bounds. †`v07` 5-col cover: `c1/c2adj/c2opp >= 44` (`B43`), `c3 >= 40` (`B39`, using `r2 c3 >= 32`), `c4 >= 38` (`B37`, using `r2 c4 >= 32`).*
   *Caveat:* All bounds above are single-characteristic Markov `EDCP`/`|cor|^2` bounds; `drat-trim` certifies UNSAT of the CNF emitted by [`prove_0x67_whitebox.py`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/prove_0x67_whitebox.py), not formal equivalence between the CNF and `BLAKE3`. Lean/HOL `drat_composition_arithmetic_0x67` checks only the additive compositions (`38+90=128`, etc.).

5. **SIMD-parallel 2-phase `m = 0` folding on `0xA` (`WOTS_OTK`) and `0x7` (`FORS_ROOT`):**
   - Replaces binary `C_2` trees on multi-input hashes with a 2-phase sequential `m = 0` fold (`acc <- BLAKE3_keyed_m0(acc || x_s, t)[:16]`, starting from `acc = pk_seed`):
     - `w = 8` (`L = 46`): `8` lanes `[6,6,6,6,6,6,5,5]` -> **`54` comps vs `90` (`-40.0%` on `0xA`)** (`4 × 8 = 32` lanes across `d = 4` WOTS+ layers on `B`: 100% SME2 32-wide / 2× full AVX-512 16-wide; `3 × 8 = 24` on `F`).
     - `w = 16` (`L = 35`): `7` lanes `[5×7]` -> **`42` comps vs `68` (`-38.2%` on `0xA`)** (`4 × 7 = 28` lanes on `S`).
     - `FORS_ROOT`: `4` lanes (`[4,3,3,3]` for `k = 13` -> **`17` vs `24` (`-29.2%`)**; `[4,4,3,3]` for `k = 14` -> **`18` vs `26` (`-30.8%`)**).
   - Across **all** multi-input/2-input calls on `B`'s Verify path, total calls drop from `716 -> 565` (**`-21.1%`**). Binary Merkle merges (`0x5`, `0x6`) stay `100% m = 0` 2-call `C_2`.
   - **Constructive honest `SM-TCR` reduction (proved in Lean 4 & HOL Light):** `simdFold2Phase_honest_tcr` constructs an explicit first-divergence extractor returning a collision against the *honest* state and input `(acc_hon, x_hon)` at a specific `(phase, lane, step)` with zero amplification loss.

6. **Profile-bound `derive_keys` + shallower `h_top` (`14–16`) + `w = 8` (`6× SM-UD`):**
   - `derive_keys(prof, master_seed32)` derives `(sk_seed, sk_prf, pk_seed)` keyed by `prof.suite_id`, preventing cross-profile WOTS+ chain reuse between `w = 8` and `w = 16`.
   - Dropping `h_top` from `18` (`0x66`) to `15 / 16 / 14` cuts KeyGen by **`5.94×–16.69×`**, slashes lazy per-layer simulator setup from `2^{34.3}` to `2^{30.2}–2^{32.7}`, and halves `h >= 1` top-tree caches (`512 KiB` exact incl. `root32` on `B`). Moving `B`/`F` to `w = 8` cuts WOTS+ `SM-UD` loss from `14× -> 6×`.

---

## 2. Security Model & Open Cryptanalysis

Internal `m = 0` calls (`0x3`–`0xA`) place attacker-influenced bytes in `BLAKE3`'s 256-bit chaining-value / key slot (`v[4..7]` on `C_1`/Step 0; `v[0..7]` on `C_2` Call 2 and fold `s >= 1`) with `m = 0`, `block_len = 0`, `flags = 27`, and domain-packed counter `t`. This operates **outside `BLAKE3`'s published PRF security claim** (which assumes a fixed/secret key and attacker-chosen message):
- With `m = 0`, all 7 rounds apply the same constant-free round function (`BLAKE3`'s `G` has no round constants and permuting zero yields zero); the only asymmetry is the fixed initial `IV`, `t`, `block_len`, and `flags`.
- Our security argument for internal calls combines the `drat-trim` single-characteristic differential (`>= 128 b` global min) and linear (`|cor|^2 <= 2^{-154}`) bounds with an ideal-permutation heuristic for 7 constant-free `BLAKE3` rounds.
- **Explicit open cryptanalysis targets we invite collaborators to attack:** slide attacks, rotational / rotational-XOR distinguishers, self-similarity properties across constant-free `m = 0` rounds, boomerang / rectangle distinguishers, differential-linear attacks, and multi-characteristic clustering.

**What the Lean 4 + HOL Light proofs actually establish (and do not):**
- **Proved (`37/37` Lean 4 jobs, `17/17` HOL Light theorems, standard axioms only):** exact B/F/S signature/VK/cache sizes & `H + k·a <= 256`; flag `d = 27` vs `0x0..0x2` separation; range, pairwise disjointness, `v[13] >= 3·2^{22}`, and full field injectivity for **all 8** counter packers `0x3..0xA`; constructive 2-phase honest `SM-TCR` extractor for `simd_fold_m0`; exact `top_mid` Merkle-split equivalence; and additive compositions of the external `drat-trim` bounds.
- **Not formalized in Lean/HOL:** end-to-end refinement of `blincs_0x67_ref.py`, bit-slicing of `h_msg_0x67`/`wots_digits`, CNF-to-`BLAKE3` encoding equivalence, or the full QROM/multi-user game proof (Paper 1 covers the black-box reduction).

---

## 3. Candidate Profiles (`q_s = 10^9` sigs/key, `g = 0`, `p_fail = 0`)

All `0x67` timings below are **estimates (`est.`)** scaled linearly from Devon's `526c6f2` real-silicon `0x66` measurements (`M6`: `6.709 ns/c` KG, `7.634 ns/c` Sign, `13.117 ns/c` Ver; `9700X`: `2.791 / 3.050 / 6.454 ns/c`; see [`analyze_0x67_reductions.py`](https://github.com/jasonhadler25/blincs-drafts/blob/main/blincs-0x67/analyze_0x67_reductions.py)).

| Profile (`layers`, `k×2^a`, `w`) | Sig B | `Δ` vs `0x66` | VK | `U=1` / `10^{15}` / `100×`† | MBS | `SM-UD` | Cache `h>=1` (full) | M6 KG / Sign / Ver | 9700X KG / Sign / Ver |
|---|---:|---:|---:|---|---:|---:|---|---|---|
| `0x63` (`[7,8,16]`, `16×2^{10}`, `w4c`, `g=8`) | `6,240` | `+1,432` | `32` | `141.8 / 130.1 / 76.9 b` | `95.5` | `2×` | `1024 KiB` | *(ref `q_s=10^9` baseline)* | — |
| `0x66` (`[7,7,18]`, `13×2^{11}`, `w16`) **meas.** | `4,808` | `0` | `32` | `128.9 / 121.9 / 80.4 b` | `87.5` | `14×` | `1024 KiB*` (`h>=3`) | `1,108 ms / 2.08 ms / 18.29 µs` | `460.9 ms / 831 µs / 9.00 µs` |
| **`0x67-B` (`[7,7,7,15]`, `13×2^{10}`, `w8`) est.** | **`5,920`** | **`+1,112`** | **`48`** | **`129.2 / 121.9 / 102.0 b`** | **`83.0`** | **`6×`** | **`512 KiB` (`1024`)** | **`93.2 ms / 1.65 ms / 16.28 µs` est.** | **`38.8 ms / 660 µs / 8.01 µs` est.** |
| **`0x67-F` (`[8,8,16]`, `13×2^{11}`, `w8`) est.** | **`5,312`** | **`+504`** | **`48`** | **`128.9 / 121.9 / 80.4 b`** | **`87.5`** | **`6×`** | **`1024 KiB` (`2048`)** | **`186.4 ms / 2.47 ms / 13.64 µs` est.** | **`77.5 ms / 988 µs / 6.71 µs` est.** |
| **`0x67-S` (`[6,7,7,14]`, `14×2^{10}`, `w16`) est.** | **`5,360`** | **`+552`** | **`48`** | **`131.7 / 122.6 / 93.2 b`** | **`87.0`** | **`14×`** | **`256 KiB` (`512`)** | **`66.4 ms / 1.92 ms / 21.24 µs` est.** | **`27.6 ms / 765 µs / 10.45 µs` est.** |

*†Exact Poisson-Chernoff multi-user FORS occupancy (`ForsOccupancy`, `q_s = 10^9`; `100×` = `10^{11}` sigs/key single-user). `0x67-B` (`121.86 b`) and `0x67-F` (`121.89 b`) coincide to 1 decimal at `U = 10^{15}` because `B`'s 16× larger `2^H` offsets `F`'s 2× larger `2^a`. `h >= 1` caches store all internal nodes incl. `root32` (`512 KiB` exact = `524,288 B` on `B`, adding `+422` comps = `+0.2%` to Sign).*
*Important latency caveat:* On `w = 8`, the 2-phase fold has a slightly longer sequential depth (`6 + 8 = 14` steps vs `2·ceil(log2 46) = 12` for binary `C_2`), and Phase 1 runs across only `d` (`4` or `3`) lanes; because Verify (`13.1 ns/c` vs Sign `7.6 ns/c`) is latency-sensitive, real-silicon Verify timings may differ from constant-`ns/c` scaling — benchmarking on M6/9700X is essential.
*Trade-off summary:* Every `0x67` profile trades `+504` to `+1,112 B` of signature size vs `0x66` (`4,808 B`) — still `320–928 B` smaller than `0x63` (`6,240 B`) at the same `q_s = 10^9` cap — in exchange for `5.94×–16.69×` faster KeyGen, `w = 8` (`6× SM-UD`), `+21.6 b` better `100×` overrun margin on `B` (`102.0 b` vs `80.4 b`), and `+6 b` stronger `v47` differential bounds.

---

## 4. Draft Wire & Bit Specification (`BLINCS-0x67-draft-2`)

**Suite IDs (`32 B` ASCII, trailing `\x00`):**
- `0x67-B`: `b"BLINCS-128-BLAKE3-0x67B-SUITEID\x00"`
- `0x67-F`: `b"BLINCS-128-BLAKE3-0x67F-SUITEID\x00"`
- `0x67-S`: `b"BLINCS-128-BLAKE3-0x67S-SUITEID\x00"`

**Key derivation & limits:** `sk_seed = B3(suite_id, 0x01 || seed32)[:32]`, `sk_prf = B3(suite_id, 0x02 || seed32)[:32]`, `pk_seed = B3(suite_id, 0x03 || seed32)[:16]`. `opt_rand = 32 B`, `|M| <= 2^{58} - 32` (`opt_rand || M` stays `< 2^{58}` B so outer chunk counters `< 2^{48} < 3·2^{54}`). Field-width limits enforced by `Profile`: `d <= 4`, `H <= 36`, `k <= 16`, `a <= 11`, `w in {8, 16}`, `<= 8` lanes of `<= 16` items.

**Exact bit/byte ordering:**
- **`H_msg`:** `K_msg = B3_keyed(suite_id, R || VK)[:32]`; `digest = B3_keyed(K_msg, M)[:32]`; interpret `digest` as a 256-bit **little-endian** unsigned integer `val`: `J = val & ((1 << H) - 1)`, then for `j = 0..k-1`, `x_j = (val >> (H + j*a)) & ((1 << a) - 1)` (`H + k*a <= 256`).
- **`WOTS+` digits (`msg16`):** interpret `msg16` as 128-bit **little-endian** integer `val`; `l1 = ceil(128 / log2 w)` message digits **LSB-first** (`d[i] = (val >> (i*logw)) & (w-1)` for `i = 0..l1-1`); `csum = sum((w-1) - d[i])`; `l2 = 3` checksum digits **MSB-first** (`(csum >> ((2-i)*logw)) & (w-1)` for `i = 0..2`).
- **`simd_fold_m0`:** split `items` by `lanes`; Phase 0 folds each lane `ln` from `acc = pk_seed` via `acc = B3_m0(acc || item, t(0, ln, st))[:16]` for `st = 0..len-1`; Phase 1 folds lane outputs from `acc = pk_seed` via `acc = B3_m0(acc || out[st], t(1, 0, st))[:16]` for `st = 0..len(lanes)-1`.
- **`top_mid`:** on top layer `ell = d - 1`, Verify walks `h_bot = h_top // 2` steps from `otk` and checks `== top_mid`, then walks the remaining `h_top - h_bot` steps from `top_mid` and checks `== root32` (32-byte output at `nid = 1`).
- **Draft signature layout (`tree-major-draft`, `5,920 / 5,312 / 5,360 B`):**
  `R (32) || ckpts[0..d-1] (16·d) || top_mid (16) || fors_sk[0..k-1] (16·k) || wots_nodes[0..d-1][0..L-1] (16·d·L) || fors_auth[0..k-1][0..a-1] (16·k·a) || ht_auth[0..d-1][0..h_ell-1] (16·H)`

**Unified `64`-bit counter `t` (`64·t < 2^{64}`, `v[13] >= 3·2^{22}` on `0x3..0xA`):**

| Dom | Call | Bit layout of `t` (`bits [57:54] = dom`, `[63:58] = 0`) |
|---|---|---|
| `0x0`–`0x2` | Outer `PRF_msg`, `K_msg`, `H_msg` | Standard `BLAKE3_keyed` (`t = chunk_idx < 2^{48}`, `block_len >= 1` or `t = 0`) |
| `0x3` | `WOTS_CHAIN` (`C_1`) | `(layer:2 << 46) \| (gi:36 << 10) \| (chain:6 << 4) \| step:4` |
| `0x4` | `FORS_LEAF` (`C_1`) | `(J:36 << 15) \| (tree_j:4 << 11) \| leaf:11` |
| `0x5` | `FORS_NODE` (`C_2`) | `(J:36 << 16) \| (tree_j:4 << 12) \| (heap_id:11 << 1) \| step:1` |
| `0x6` | `HT_NODE` (`C_2`) | `(layer:2 << 37) \| ((tree_id << h_ell \| heap_id):36 << 1) \| step:1` |
| `0x7` | `FORS_ROOT` (`C_k`) | `(J:36 << 8) \| (phase:1 << 7) \| (lane:3 << 4) \| step:4` |
| `0x8` | `WOTS_PRF` (`sk_seed`) | `(layer:2 << 42) \| (gi:36 << 6) \| chain:6` |
| `0x9` | `FORS_PRF` (`sk_seed`) | `(J:36 << 15) \| (tree_j:4 << 11) \| leaf:11` |
| `0xA` | `WOTS_OTK` (`C_L`) | `(layer:2 << 44) \| (gi:36 << 8) \| (phase:1 << 7) \| (lane:3 << 4) \| step:4` |

---

## 5. Decisions Requested Before Freezing `0x67`

1. **Canonical profile:** Benchmark `0x67-B` (`5,920 B`, `102.0 b` at `100×`), `0x67-F` (`5,312 B`, fastest Verify est.), and `0x67-S` (`5,360 B`, `w = 16`, `256 KiB` cache) with `526c6f2`-class assembly — especially verifying whether 2-phase fold latency on Verify matches or beats binary `C_2` on M6 / 9700X!
2. **Auth-path wire order:** Keep `tree-major-draft` or switch to wave-major (`fors_auth[h][j]`, `ht_auth[h][ell]`) for contiguous SIMD loads?
3. **Cryptanalysis review:** Any slide / rotational / boomerang / differential-linear weakness on 7 constant-free `m = 0` `BLAKE3` rounds under `v47`/`v07`?
