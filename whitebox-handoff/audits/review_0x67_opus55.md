# BLINCS-0x67 adversarial review: verdict FIX-FIRST

**Scope.** I read all five files in full. This was a static review: my only tool reads files, so I could not run `blincs_0x67_ref.py`, `b3sum`, Lean or HOL. I redid all the arithmetic below by hand. Line numbers are from my own count and may be off by ±1.

**Summary.** I found no forgery bug in the reference code: domain packing and the wire format are sound. The main problems are claims the code and proofs don't support, and formal files that still describe older parameters. Both are serious given who will read this.

---

## What checks out

- **Signature sizes.** 5,920 / 5,312 / 5,360 B, and the toy sizes 5,728 / 5,104 / 5,184.
- **Counter packing.** All 8 `pack_t_*` layouts have disjoint bit fields with body < 2^54. Domains 0x3–0xA sit in bits [57:54], so v[13] ≥ 3·2^22, and 64·t < 2^64, so `--seek` can't overflow.
- **Domain KAT counters.** I recomputed all 8 `t_hex` values; they match. `seek_bytes` matches for the three I spot-checked (0x3, 0x6, 0xA).
- **Outer hashes vs internal calls.** H_msg/K_msg compressions differ from internal calls by counter (t=0 or chunk index < 2^48), `block_len` ≥ 1, or flags.
- **KAT internal consistency.**
  - Sign chain steps plus Verify chain steps equal d·L·(w−1) in every vector (616+672 = 1288 = 4·322; 462+504 = 3·322; 975+1125 = 4·525).
  - Every breakdown sums to its `verify_comps_prod` once the +2·(h_top−3) adjustment is added.
- **Performance figures.** Every KeyGen/Sign/Verify estimate reproduces from the stated ns-per-compression figures. Example: B Verify is 1241.3 compressions × 13.117 ns = 16.28 µs.
- **Cache sizes, fold counts (54/42/17/18) and reductions (40.0/38.2/29.2/30.8%)** are all correct.
- **The BLAKE3 tree logic** in `b3_keyed_hash` is correct, including eager merging of the last chunk.
- **Domain disjointness.** Separation from the outer hashes (0x0–0x2) also holds; see the edge cases at the end.

---

## CRITICAL

**C1. "Eliminates the last chosen-key BLAKE3 entry point" is false (`PROPOSAL.md` L24, L29, L34).**
- Every internal m=0 call puts attacker-influenced data in BLAKE3's key/chaining-value slot.
  - C_1 and fold step 0 use `P_L || (x^P_R)`, so 128 bits are attacker-chosen.
  - C_2 Call 2 uses `u || (R^P_R)` and fold steps s≥1 use `acc || (x^P_R)`, so all 256 bits are attacker-influenced.
- BLAKE3's security claims assume a secret or fixed key and an attacker-chosen message. With m=0 the attacker sits in the chaining value. That is the related-key / free-start setting the BLAKE family literature treats as much weaker.
- With m=0, the compression is 7 identical rounds of one round function with no constants: BLAKE3's G has no round constants, and permuting the zero message gives zero. The only asymmetry is the fixed IV / t / block_len / flags input words. That invites slide, rotational and self-similarity attacks, and neither the SAT bounds nor the "Break" theorems look at those.
- Zooko co-designed BLAKE3 and will spot this immediately.
- **Fix:** say that 0x1/0x2 remove chosen-key use only from the *outer* hash. Add a security-model section stating that internal calls rely on the SAT trail bounds plus an ideal-permutation heuristic for 7 constant-free rounds, both outside BLAKE3's published claims. List slide/rotational analysis as open.

**C2. The "10 Catastrophic Break Immunity" theorems are tautologies, and several docstrings are false.**
- Files: `Blincs0x67Whitebox.lean` L7–12, L71–174; `blincs_0x67_whitebox.ml` L52–130; marketed in the proposal at L5 and L18.
- **Break 6** is literally `(hne : b1 ≠ b2) : b1 ≠ b2 := hne` (HOL: `~(b1=b2) ==> ~(b1=b2)`).
- **Break 8** proves `K i ^^^ K i = 0` for *any* K. It never mentions `SUITE_ID`.
- **Break 3** proves m=0 ⇒ Δm=0, which is silent on differences in the chaining value, where the attacker now is (C1).
- **Break 7**'s docstring says outputs are "disjoint from multi-block XOF (seek ≥ 64)". Every internal call *is* a BLAKE3 XOF read at seek = 64·t ≥ 64·3·2^54, so the docstring is factually false.
- **Breaks 1/2/4** prove only that flag constants differ. Compression-function differential and rebound attacks don't depend on the flag constant, so this is not immunity.
- **Break 9** proves XOR is injective, which doesn't imply salting (see M1).
- **Break 10** writes `0 * dspr` into the *definition* and then proves the bound doesn't depend on dspr. That is circular. It also uses ℕ for advantages and hard-codes `14 * ud`, contradicting the proposal's 6×.
- **Fix:** rename these to "flag/counter domain-separation lemmas" and remove the "immunity" and "cannot touch" wording. Drop Breaks 6 and 8 and fix Break 7's docstring. Restate Break 10 over ℝ, explicitly conditional on Paper 1's theorem, with a (w−2)·ud loss.

---

## MAJOR

**M1. The multi-user salt claim is wrong (`PROPOSAL.md` L22, L34; Lean L150–161; HOL L113–120).**
- `x ↦ x ^ P_R` is a public bijection on the input, so it only relabels inputs and gives no salting.
- Users with equal P_L have C_1 families that are known input-shifts of each other. The real per-user separation is 128-bit P_L.
- At U = 10^15 the P_L birthday probability is U²/2^129 ≈ **2^−29.3, not 2^−157**.
- C_2 Call 2 and fold steps s≥1 contain no P_L at all; salt reaches them only through the chaining value. Domains 0x8/0x9 contain no pk_seed.
- So "injects all 256 bits of pk_seed into every m=0 call" is false.
- The practical impact is mild (about a 2× multi-target loss for users who collide), but the stated numbers are wrong.
- **Fix:** state effective salt = P_L (128 b), give 2^−29.3, and argue that salt is inherited through chaining in the multi-user reduction.

**M2. The headline differential bounds don't cover most calls (L30–40; Lean L176–191, L216–223; HOL L133–143).**
- C_2 Call 2 and every fold step s≥1 allow differences in both key halves (v[0..7]). Only the **≥112 b** bound is proved there.
- That covers 45 of 54 one-time-key (0xA) fold calls for w=8, 34 of 42 for w=16, 12 of 17 FORS-root calls for k=13, 13 of 18 for k=14, and half of all C_2 calls.
- The 133/127 figures apply only to C_1 and step-0 calls.
- The end-to-end gain from v47 ordering is +3 b (130→133), not the "+6 b" headline (that is the 2-round figure).
- The 24-weight final collision segment is lower than an unconstrained 30. That needs an explanation, presumably that truncation frees the last operations.
- `drat-trim` certifies UNSAT of a CNF, not that the CNF encodes BLAKE3 faithfully.
- The Lean "trail certifications" are `rfl` additions.
- **Fix:** lead with "min over all m=0 call shapes ≥ 112 b (single-characteristic)". Publish the CNF encoder and validate it against known trails. Relabel the Lean items as arithmetic.

**M3. "Full BUFF MBS" overclaims (L29).**
- A malicious signer only needs M≠M' agreeing on the H + k·a digest bits actually used, under the same K_msg.
- That gives about 83 b for B (166/2), 87.5 b for F, and 87 b for S.
- **Fix:** state the MBS level per profile.

**M4. Estimated performance is presented as real silicon (L1, L5, L57, table L61–64, L68).**
- 0x67 has no measurements; the numbers apply 0x66 ns-per-compression figures to new call shapes.
- The fold has a *longer* critical path for w=8: 6 + 8 = 14 sequential calls, versus 2·⌈log₂46⌉ = 12 for the binary tree.
- Fold phase 1 runs at only d lanes (4 for B, 3 for F).
- Verify's ns/c (13.1 vs Sign's 7.6) suggests Verify is latency-bound, which is where a constant-ns/c model is weakest.
- The "faster than ML-DSA-44 (7.01 µs)" line compares an estimate with an unsourced measurement.
- **Fix:** label every cell "est.", add a model footnote, and remove the ML-DSA comparison until 0x67 is benchmarked.

**M5. The signature-size regression is hidden (L67–68).**
- All three profiles are larger than 0x66's 4,808 B: F +504 B, S +552 B, B +1,112 B (+23%).
- "B beats 0x66 on…" leaves size out, and "cuts signature size to 5,312 B" reads as a gain over 0x66.
- **Fix:** add a "Δ sig vs 0x66" column.

**M6. The FORS security model and signature cap are never stated (L59–64).**
- My Poisson recomputation matches the U=1 and 100× columns only if the cap is about **2^30 signatures per key**. Examples:
  - F at U=1: λ = 2^−2, about 128.5 b.
  - F at 100×: about 80 b.
  - B at 100×: about 101.5 b.
  - S at 100×: about 93 b.
- The U = 10^15 formula is unknown, and the identical 121.9 b for B and F (different H and a) is suspicious.
- The SLH-DSA-128s comparison (7,856 B at 2^64 signatures) is not like-for-like.
- **Fix:** state the cap, the formula and the multi-user model; ship the script; compare against reduced-signature-count SPHINCS+ parameter sets.

**M7. The formal files describe older parameters and contradict the proposal.**
- Lean L5–6 and L43–51, HOL L30–31: "0x67" is 5,560 / 6,264 B with a 24-B pk_seed and k=15.
- Lean L59–60, HOL L42: `34+15·10`.
- Lean L62–64: the SUITE_ID string differs from ref L152/161/170.
- Lean L66–67, HOL L45: "0x1 payload = 40 B, single block" contradicts the 96 B / 2-compression K_msg (proposal L26, L82).
- Lean L196–198: the "unpruned" cache labels contradict Lean L53–54 and the table.
- Lean L178–187: domain labels are left over from 0x66.
- Lean L35/104: `dom ∈ {1,…}`.
- Break 10: `14·ud`.
- Lean L56–57: "16×".
- **Fix:** generate the Lean/HOL constants from one parameter source (the ref) and delete everything from 0x66.

**M8. `m0Fold_collision_witness` / `M0_FOLD_COLLISION_WITNESS` prove nothing as stated (Lean L244–~280; HOL L149–~170; proposal L45).**
- The conclusion ∃k u1 x1 u2 x2: (u1≠u2 ∨ x1≠x2) ∧ F k u1 x1 = F k u2 x2 follows from pigeonhole for any |α| ≥ 2, so the hypotheses add nothing.
- It doesn't say the witness is the *honest* pair, which a TCR (target-collision-resistance) argument needs.
- It doesn't model the two phases, the P_L at step 0, truncation, or the per-step counters. "Exact 1:1, zero loss" is therefore unproven.
- **Fix:** define a computable `extract` function. Prove its output (u1, x1) is the honest state and input at the first point of divergence, and that it costs at most |xs| evaluations. Then compose phase 0 and phase 1.

**M9. The KATs can't be reproduced and are toy-only (KAT L37–185, L191–231; ref L489, L533, L552).**
- The vectors are labelled empty / 1025 B / 27 B, but the ref only ever signs a 52-B message.
- There is no KAT generator, and the JSON lacks seeds, `opt_rand`, message bytes and the domain-KAT key.
- Every end-to-end vector uses a toy top tree (h_top = 3). Because H differs, J and the FORS indices differ, so these are not production signatures.
- `verify_comps_prod` is the toy count plus 2·(h_top−3), and `verify_breakdown` is the toy breakdown (HT = 48 = 2·24).
- The end-to-end vectors are not `b3sum`-verified (proposal L5, L9).
- **Fix:** add a `gen_kat()` that emits every input, rename the fields, and add one full-parameter vector.

---

## MINOR

- **m1 (ref L11–13):** the docstring sizes 5,904 / 5,296 / 5,344 are the pre-`top_mid` values, 16 B short.
- **m2 (Lean L225–237):** `pack_t_ht_node_injective` is only uniqueness of Euclidean division.
  - It has no layer, step, domain or bitwise-OR, and no h ≤ 36 hypothesis.
  - HOL has no counterpart, despite "Dual" at L10.
  - No theorem covers the other 7 packers or disjointness across domains.
  - **Fix:** one `bv_decide`/`omega` theorem per packer, plus pairwise disjointness.
- **m3:** internal counters don't encode the profile. If pk_seed/sk_seed are reused across B and S, the 0x8/0x3 WOTS chains coincide at w=8 and w=16, and the two profiles reveal different chain positions, which allows forgery. **Fix:** require sk_seed = KDF(seed, SUITE_ID).
- **m4 (L49):** field widths impose limits that aren't stated:

  | Field | Width | Limit |
  |---|---|---|
  | layer | 2 bits | d ≤ 4 |
  | tree_j | 4 bits | k ≤ 16 |
  | leaf/heap | 11 bits | a ≤ 11 |
  | step | 4 bits | w ≤ 17, lane length ≤ 16 |
  | lane | 3 bits | ≤ 8 lanes |

  State them and assert them in `Profile`.
- **m5 (ref L416, L70; L81):** at the advertised |M| = 2^58, `opt_rand||M` exceeds `MAX_MSG_BYTES`, so Sign hits an assertion. `opt_rand` length is also unspecified. **Fix:** fix `opt_rand` at 32 B and set the limit accordingly.
- **m6 (L34):** "zero extra CPU instructions" is false; `x^P_R` costs an XOR per call.
- **m7 (L21–22):** 192→256 bits is not "doubling". Removing the 24-B pk_seed and adding the 16-B `top_mid` saves 8 B net, not 24 B.
- **m8 (L46; Lean L206):** "32 lanes = 100% AVX-512" is wrong (AVX-512 holds 16 u32 lanes). F gives 24 lanes, w=16 gives 28, and fold phase 1 runs only d lanes.
- **m9 (L45; Lean L248):** "~40% fewer SM-TCR targets" applies only to the fold domains. Across all two-input calls on B's Verify path it is 716 → 565, about −21%.
- **m10 (L67):** "unpruned cache (512 KiB)" is actually the h≥1 figure. Fully unpruned is 1 MiB, the same as 0x66's *pruned* figure.
- **m11 (ref L554–569):** tamper tests miss `fors_auth`, VK bytes 16–31 (P_R, the new feature), multi-bit flips, and truncated or extended signatures.
- **m12 (ref L507, L510):** the `b3sum` check never covers ≥3 chunks or lengths 65–1023 B, and it hard-codes a `/Users/jasonhadler` path.
- **m13 (ref L137, L141):** `wots_logw` maps any w≠8 to 4, and l2 = 3 is hard-coded. Assert w ∈ {8, 16}.
- **m14 (L51):** the 6× SM-UD and "6×–16.7× simulator setup" claims aren't supported by any posted file. The table says 5.9× for F.
- **m15 (L5, L30, L35):** the single-characteristic scope note at L40 is missing from the headlines and Lean docstrings. "128-bit collision 2^−127" should also note the generic 2^64 birthday bound for 128-bit nodes.
- **m16 (ref):** there is no KeyGen API or key serialization; the top tree is built only in the test harness.
- **m17 (L10–12):**
  - `InteractiveGames.lean` and both audit logs aren't in the set, so "already passing" can't be checked.
  - Two steps look fragile and should be re-run:
    - Lean `simp only [List.length_cons, Nat.succ.injEq] at hlen` (~L269): `Nat.succ.injEq` may not match `n+1 = m+1`.
    - HOL L86: `SPECL [2 EXP 22; …; 2 EXP 32] LE_RDIV_EQ`. If I recall HOL Light's statement correctly, this gives the wrong orientation.
  - If either fails, this becomes MAJOR.

## NIT

- **n1 (rounding):** B Sign is 1.656 ms, shown as "1.65"; S Sign on the 9700X is 767.9 µs, shown as "767"; the 100× gain is +21.6 b, not "+21.7"; F KeyGen is 5.94×, but the text says "6×".
- **n2:** "512 KiB" is 524,272 B; write "≈".
- **n3:** profile naming differs: "Recommended Balanced" (L62) vs "Balanced Flagship" (ref L11).
- **n4:** `hyp = []` (L10) is HOL vocabulary; for Lean, cite `#print axioms`.
- **n5:** Lean has duplicate "Section 4"/"§4" headings (L176/L193) and the 0x66 term "VerifyShort" (L28).
- **n6:** HOL lacks S's `34+14·10 ≤ 256`.
- **n7:** since the wire order isn't final (Open Question 2), mark the KAT signature hashes as draft-format.
- **n8 (L22):** the 256-bit `root32` doesn't raise single-user security above the 128-bit nodes; say it only helps VK uniqueness.
- **n9:** the Python ref is not constant-time; label it "not for production".

---

## Edge cases you asked about (all fine)

- **M = b''**: one compression with t = 0 and `block_len` 0, kept apart from internal calls by v[13] = 0.
- **gi = 2^36−1**: occupies bits 10–45 in 0x3 and 8–43 in 0xA, so it doesn't reach the layer bits.
- **heap_id up to 2^h−1**: `packed_tree` < 2^36, so `<<1` stays below bit 37, where layer starts.
- **`top_mid` vs `root32`**: they sit at different heap ids. The 16-byte prefix of `root32` has the same counter as a 16-byte output would, but only one top tree exists, so nothing collides.
- **The 0x4 and 0x9 layouts** are the same but sit in different domains and use different keys.

---

## Verdict: **FIX-FIRST**

Do C1, C2, M1, M7 and M8 before Zooko sees this: those are the issues a BLAKE3 designer would catch in the first ten minutes. Next do M2–M6 and M9: label estimates, show the size regression, state the signature cap, and make the KATs reproducible. The minors and nits can go in the same revision.
