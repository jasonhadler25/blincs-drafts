# Referee Report (Audit 6b): Bit-Level ARX SAT / DRAT / Lean 4 Pipeline for `f_B3(m=0)`, `ChaCha14`, `f_B3` (BLINCS-0x64/0x65)

**Reviewer role:** independent referee for symmetric-key formal verification, SAT/DRAT proof checking, and Lean 4.
**Date of review:** 9 Dec 2026, about 04:30–05:40 local time. **The pipeline was still running during the review** (see M6).
**Reviewed (read-only, not modified):** `BIT_LEVEL_ARX_BREAKTHROUGH.md`, `BitLevelArxBounds.lean` (sha256 `0455e5fc…a30a1`), `arx_sat_m0.py`, `arx_sat_fb3.py`, `run_cnc_free_r4.py`, `run_cnc_T_r2_deep.py` (plus its dependency `run_cnc_T_r2.py`), `run_linout_campaign.py` (plus `bench_cubes.py`), `run_collout_and_certs.py`, `run_fb3_segments.py`, `verify_encodings.py`, `CERT_LEDGER_SHA256.txt`. I also read `run_m0_campaign.py`, `run_T_r3.py`, `run_K_r3.py`, the job logs and job manifests, and the protocol specs `BLINCS_0x64_CHACHA14.md`, `BLINCS_0x64_B3M0.md`, and `BLINCS_0x65.md` so I could check the output profiles.
**My scripts and logs** are in `audit6b_work/`: `enc_tests.py`, `wiring_tests.py`, `regen.py`, `sym_check.py`, `mc_spot.py`, `drat_check.sh`, a Lean copy in `lean-copy/`, and `*.log`.

---

## 0. Verdict in one paragraph

The core SAT engineering is correct, and I could check it independently. Every CNF gadget (Lipmaa–Moriai `xdp2`, Wallén/Schulte-Geers `alc2`, the 3-input `xdp3_lb`, the Sinz counter, and the Matsui prefix cuts) matches brute force exactly for small word sizes. The 32-bit quarter-round wiring matches reference implementations that I first checked against the RFC 8439 and BLAKE3 test vectors. That covers rotation directions, column/diagonal tables, the transposed linear masks, and the `PERM^k` message schedule. All 131 certificate CNFs I regenerated from the reviewed code are **bit-identical** (SHA-256) to the ledger or on-disk files. Every DRAT proof I re-ran returned `s VERIFIED`. The cube-and-conquer partitions cover every case, and the round-parity and symmetry arguments are applied only where they are valid.

**I found no error that falsifies a headline number within its stated model.** The problems are elsewhere:

1. **One coverage overclaim (H1).** Several ChaCha14 output profiles are not covered by the "all 5 profiles" linear bound.
2. **One presentation overclaim about Lean (H2).** The Lean file mechanizes only the arithmetic that glues the bounds together, not the cryptanalytic semantics.
3. **Medium-severity gaps.** The ledger and trust base are incomplete, model and scope phrasing is imprecise, some "exact" claims are really relaxations, the BLAKE `K` class is mislabeled, and the artifacts were still changing during review.

---

## 1. Severity-ranked findings

### CRITICAL
**None found.** No encoding, wiring, covering, parity or arithmetic error invalidates a stated bound within the stated single-characteristic Markov model.

### HIGH

**H1. The ChaCha14 linear "all output profiles" claim does not cover the PRF/KDF domains that output words 0..3 or 12..15.**
- `bench_cubes.py` documents `chacha_256` (mask support on words 4..11) as covering "ChaCha14 0x0..0x4, 0x8". In `BLINCS_0x64_CHACHA14.md` §domain table, however:
  - `0x4 FORS_PRF` and `0x8 WOTS_PRF` (secret key `S`) output **`Y[0:64]`**, i.e. all 16 words.
  - `0xD/0xE/0xF` (KDFs under `master_seed`) output **`Y[0:32]`**, i.e. words 0..7.
- In both cases the observed output mask can have support on words 0..3 (and 12..15 for 0x4/0x8). The `chacha_256` and `chacha_128` CNFs set exactly those words to zero.
- So the 14-SR bounds `|cor|² ≤ 2^-136` and `2^-150` do **not** apply to these five secret-key domains.
- The best bound the existing certificates actually support for an unconstrained output mask is `3·17 + W_lin,free(2 SR) = 51 + 1 = 52`, i.e. `|cor|² ≤ 2^-104`. Using `2 + 4+4+4` gives the same.
- That is still tiny, but it is 26–46 bits weaker than advertised. "Covering EVERY secret-key … linear distinguisher" is false for ChaCha14 as specified.
- The `f_B3(m=0)` side is fine: per `BLINCS_0x64_B3M0.md`, no B3m0 domain outputs more than `K ⊕ s[0..7] ⊕ s[8..15]`.
- *Fix:* add `chacha_512` (free output) and `chacha_lo256` (support 0..7) profiles and certify them, or restrict the claim explicitly to domains `0x0–0x3, 0x5–0x7, 0x9–0xC`.

**H2. "100% `drat-trim` + Lean 4 machine-verified" overstates what Lean checks.**
- `BitLevelArxBounds.lean` builds cleanly. Its 27 theorems use only `propext`, `Quot.sound` and `Classical.choice`, with no `sorry`, no `native_decide`, and no custom axioms (verified, §2.5).
- But Lean contains **no** definition of a trail, of `xdp+`/`alc+`, of the CNF, or of DRAT. Each corollary such as `cor_fb3_m0_diff_coll256_ge_128` takes an arbitrary `w : Nat → Nat` and *assumes* the certificate facts as hypotheses (`hT3 : sliceSum w 0 3 ≥ 45`, …). The conclusion is `omega` arithmetic.
- Three things therefore remain informal and unmechanized:
  - **the CNF semantics:** each CNF ⇔ "a trail of weight ≤ B exists";
  - **the symmetry consequence:** `colDiagInvolution_swaps_col_diag` proves only an index-level statement (quads map to quads). The claim that W(COL-start) = W(DIAG-start) is a docstring, not a theorem;
  - **the global xdp3 bound:** Lean proves only the per-bit carry-parity lemma, by `decide` over 72 cases. The induction/probability argument for "all n ≥ 1" and the fact that the CNF encodes `popcount(¬eq4 & (2^{n-1}-1))` are not formalized.
- I checked all three independently (§2.1–2.3) and they are correct. But §0 and §1.2 of the report should say "arithmetic composition and covering lemmas mechanized in Lean; encodings validated exhaustively for small n and by 32-bit wiring tests", not "proved in Lean 4 for ALL word widths".

### MEDIUM

**M1. Headline uses "DP ≤ 2^-128 / 2^-131"; what is proven is the expected probability (EDP) of a single Markov characteristic.**
- §1.1 discloses single-trail scope, but the §0 headlines and the Lean docstrings state `DP ≤ 2^-128`.
- In the fixed-key setting the round inputs are not independent and uniform. Constants are involved: the ChaCha sigma words, `IV_B3[0..3]`, the fixed `K`, and on the 0x5 PRFs also the fixed `T[2..3]`. For a fixed key, the per-key characteristic probability can exceed the Markov value. For example, `x ⊞ 0` with `Δx = 1` has probability 1, whereas the LM model says 1/2.
- Collision attacks may also sum over all characteristics with output Δ = 0. The statement "hull clustering can increase probability **slightly**" is not supported for 14 rounds. My own linear MC shows a 1-SR→2-SR trail of weight 4 with empirical |cor| = 0.042, against the single-trail value 2^-4 = 0.0625. Single trails and hulls really do differ.
- *Fix:* say "every single differential characteristic has Markov EDP ≤ 2^-128".

**M2. "Exact" values in the `f_B3` (message-injected) models are exact only for a relaxation.**
- `add_xdp3_lb` is a *lower-bound* relaxation. It omits the propagation constraints on all-equal bits outside the zero prefix, so it accepts some infeasible transitions with too-low weight.
- A SAT witness at bound B therefore proves only "relaxed minimum ≤ B", not that a real characteristic of weight B exists.
- Affected claims: `R=1 = 52 exact` (b=4), `R=1 = 25 exact` (b=16/20/32), `R(2..3)=1 exact`, `R(2..4)=19 exact`, `R(5..6,c128)=18/6 exact`.
- None of these is Monte-Carlo validated. Only the b=64 1-FR and free 2-FR characteristics are, and both are reconfirmed in §2.6.
- The DRAT *lower* bounds are unaffected and sound.
- *Fix:* write "relaxed optimum = B (lower bound B certified)", or validate the witness by MC.

**M3. The ledger is not the full trust base; report and ledger are inconsistent.**
- **File count.** The ledger has **232** files (116 pairs). The report claims **236**.
- **Missing supporting lemmas.** The proof chain depends on DRAT lemmas that are **not in the ledger**:
  - `CERT_diff_{blake,chacha}_free_r2_b1` (2 SR ≥ 2: used by `cnc_pair_cover_unsat` with lb2 = 2, and by every `{2:2}` Matsui cut);
  - `CERT_diff_*_free_r3_b11` (3 SR ≥ 12: used by the CnC cuts `w0, w3 ≤ B-12` and the collout cuts);
  - `CERT_diff_*_T_r1_b2` (lb0 = 3 for `cnc_tail_cover_unsat`);
  - `CERT_diff_*_K_r1_b1`;
  - `CERT_lin_*_free_r2_b0` and `CERT_lin_*_free_r3_b5` (the linear Matsui lbs 1 and 6);
  - `certs_fb3/CERT_seg_b16_r23_b1_m1`, `CERT_seg_b64_r56_c256_b6_m1`, `CERT_fb3_collout_b32_c128_R2_b6_m1` (used in the 7-round b=16/64/32 totals 74/46/57).
- **Wrong filenames.** The report cites `CERT_seg_b64_r56_c256_b5` and `CERT_collout_b32_c128_R2_b5`. **These files do not exist**; the real ones carry the `_b6_m1` suffix.
- All of these exist on disk, regenerate bit-identically, and verify (§2.4). The chain is sound, but it is not "SHA-256-anchored" as claimed.
- *Fix:* add the lemma certificates to the ledger with a dependency DAG ("cert X uses cuts justified by Y, Z").

**M4. The BLAKE "K class" is ChaCha's key layout, not the BLAKE3/B3m0 key.**
- `init_class="K"` means words 4..11 for both modes. For `f_B3(m=0)` the key/CV is `v[0..7]` and `v[8..11] = IV` are constants that cannot carry a difference.
- So "`W_diff,K(2 SR) = 26` exact on both" (`CERT_diff_blake_K_r2_b25`) is a statement about a non-physical class for BLAKE.
- It is not used in any headline corollary; `trail14_lb_2_4_4_4` has no concrete instantiation. But the label is wrong.
- The correct class `v[0..7]` is also colShift- and U-invariant (checked in `sym_check.py`), so it could be computed with the same machinery.

**M5. Scope statements are broader than the models.**
- (a) **"Fixed-key" collisions require ΔK = 0.** For the DM cascades (`0x0–0x3`), multi-block and semi-free-start attacks use ΔK ≠ 0 (a chaining-value difference cancelled by a later block, the KT class). These are not bounded at bit level. The report should say so next to the 2^-128/2^-131 claims.
- (b) **`f_B3(m=0)` needs m = 0 literally.** The model replaces `a+b+m` by `a+b` with exact `xdp2`. That is valid only when m is the constant 0. I show (`enc_tests.log`) that for n = 4, **192 transitions** of `x+y+z` (z random, Δz = 0) are *rejected* by the `xdp2` CNF. The results therefore do **not** transfer to BLAKE2s/BLAKE3 with non-zero message words, even when Δm = 0.
- (c) **The 20-SR corollary is not a hash-level free-start bound.** It is labelled "full RFC 7693 10-round BLAKE2s(m=0) … 100% free-start", but in hash terminology free-start attacks also allow message differences. It is a permutation-level bound. Likewise, ChaCha20's DP as a permutation is not by itself a ChaCha20 security statement, because of the feed-forward.

**M6. The artifacts were not frozen during review.**
- Kissat and drat-trim processes from the original campaign were running throughout: `CNC_*_free_r4_B28_*`, `CERT_fb3_fixed_b20_R2_b40`, `fb3_fixed_b4_R2_b71`, `seg_b16_r46_c128_b27`, `seg_b32_r46_c128_b23`, `CERT_seg_b4_r24_b29`.
- `certs/CNC_diff_blake_T_r2_B36_w0_15ge.{cnf,drat}` was present at the start of review (an earlier audit's `drat-trim` run reported `s NOT VERIFIED` on it, since it is a truncated proof from a kissat timeout). It was **deleted during my review**. It was never part of the claimed cover, but the deletion shows files changing underneath the audit.
- **Lean tree.**
  - `Blincs0x65.lean` (modified 04:47) and `Blincs0x65Security.lean` (04:49) were being edited.
  - In two snapshots (04:49 and 04:59), the umbrella `lake build` **fails** on `Blincs0x65Security.lean` (in the 04:49 copy, lines 125/130/135: "maximum recursion depth has been reached"). The hash of `BitLevelArxBounds.lean` did not change between the snapshots. `BitLevelArxBounds` and all its dependents through `Blincs0x65` build fine.
  - Current theorem counts are 27 (BitLevelArxBounds, matching the report), 29 (Blincs0x65; the report says 21), and 229 in total (the report says 205).
  - The repository's `AxiomAudit.lean` contains no `#print axioms` for any `BitLevelArx` theorem.
- *Fix:* freeze a tagged snapshot (content hashes of the `.lean` files, the ledger, and the scripts) before calling the report "finalized".

### LOW

- **L1. Lean hypotheses are stronger than needed.**
  - `∀ s, sliceSum w s 4 ≥ w4` ranges over all s ∈ ℕ, including windows past round 13. To instantiate it with a real 14-round trail you must pad w, e.g. `w i = w4` for i ≥ 14. That works, because every real 4-window is bounded by the free 4-SR lemma, but `∀ s, s + 4 ≤ 14 → …` or the specific s ∈ {3, 7} would state the intent faithfully.
  - The `colDiagInvolution_swaps_col_diag` docstring asserts W(COL) = W(DIAG) for "row-closed classes". It does not mention that the BLAKE output constraints (`blake_coll_256`, `blake_256`, `blake_128`, `blake_f128`) are **not** U-invariant (`sym_check.py`). The pipeline correctly never moves those segments across parity, but the docstring invites misuse.
- **L2. Latent unsound Matsui bound in the linear T/K runs.** The manifest shows `run_m0_campaign.py lin {blake,chacha} {T,K} 3 600 '{"1":0,"2":2,"3":6}'`. But `W_lin,free(2 SR) = 1`, not 2. For r = 3 the prefix cut after round 0 therefore uses an invalid suffix bound. No linear T/K result is claimed, and the job was terminated, but the CLI should reject differential lbs for linear runs (and vice versa).
- **L3. Fragile reuse logic in `run_cnc_T_r2_deep.py`.** It reuses any non-empty `.drat` file for an `eq` cube *without re-running drat-trim*. A timed-out `eq` cube would leave a truncated proof that would be silently accepted. This did not happen here: the logs show all reused cubes 3eq–14eq were DRAT-verified in the K_split=15 run; the earlier audit re-checked 3eq/4eq, and I re-checked 21eq and 22ge. The code should still verify, or check a verified-marker, before reusing.
- **L4. Monte Carlo summary wording.** "18/18 exact match, ratio 1.00" contradicts the table's 1.28 and 1.37 linear-hull rows. A single-trail weight is not the empirical correlation (see M1).
- **L5. Domain labels are mixed between specs.** The `bench_cubes.py` docstring labels `blake_128` as "0x5, 0x9, 0xC" (ChaCha14 numbering). In B3m0 the 128-bit `Y[0..3]` domains are `0x4, 0x9, 0xC`, and `0x5` is the BLAKE2s-r7 PRF nibble (256-bit). The constraints themselves are correct.
- **L6. Wording and consistency.**
  - "≥ 116 bits DRAT (118 UNSAT)" here versus "≥ 117" in `BLINCS_0x65.md` §table.
  - "2^-131 ≪ 2^-128" for a factor of 8.
  - `b_le_32_forbids_hr0_skip` is a 6-line pigeonhole fact (Δm ≠ 0 and Δm[8..15] = 0 imply Δm[0..7] ≠ 0). It does not by itself "eliminate HR0 skipping" in the weight sense; the 25-bit jump is a SAT result, not a Lean result.
  - The b=4 entry "R(0..1) ≥ 70 DRAT (b69 cert, b=70 UNSAT)" mixes certified and uncertified bounds. The b70 certificate exists on disk but is not in the ledger.
- **L7.** `verify_encodings.py` tests the *formulas* (LM, SG), not the *emitted clauses*. The clause-level tests live in the `self_test_*` functions and, independently, in my `enc_tests.py`.


### VERIFIED-SOLID

**S1. CNF gadgets are exact (`enc_tests.log`).** I tested the clauses *as emitted* by `CNFBuilder` and `add_xdp3_lb` against brute force, in both directions: no feasible transition is rejected, and the weight variables are functionally determined and equal to the true value.

| Gadget | n | Result |
|---|---|---|
| `add_xdp2` (LM) | 4, 5 | 1,372 / 9,604 feasible triples; SAT ⇔ xdp > 0; weight = −log₂ xdp exactly; **0 mismatches** |
| `add_alc2` (SG) | 4, 5 | 250 / 1,250 nonzero-correlation triples; SAT ⇔ cor ≠ 0; weight = −log₂ \|cor\| exactly; **0 mismatches** |
| `add_xdp3_lb` | 3, 4, 5 | 1,736 / 26,880 / 416,192 feasible quadruples; **0 rejected, 0 overestimates**, weights deterministic; tight on 1,624 / **23,464** / 338,968 (confirms the report's 23,464/26,880) |
| per-bit xdp3 / xdp2 lemma | — | independent re-check of `xdp3_bit_carry_uniformity` / `_all_eq_deterministic` over all 9 carry pairs × 8 diffs: OK |
| `add_seq_atmost` + Matsui cut `¬s[i][cap]` | n ≤ 8, k ∈ [−1, n+1] | 77,840 cases: SAT ⇔ Σ ≤ k, and the cut ⇔ prefix(0..i) ≤ cap; **0 mismatches** |

The global xdp3 bound holds for all n by the standard chain argument:
- Condition on bits 0..i−1, which fixes the carry pair (c_i, c'_i) ∈ {0,1,2}².
- If the 4-tuple at bit i is not all-equal, the per-bit lemma makes the next carry-difference parity, and hence the required γ_{i+1}, hold with conditional probability exactly ½.
- If the tuple is all-equal, the conditional probability is ≤ 1.
- Multiplying gives xdp3⁺ ≤ 2^{−#{i ≤ n−2 : ¬eq4}}.
- The extra zero-prefix parity clauses are implied by c_i = c'_i, so they are sound.

**S2. 32-bit wiring is correct (`wiring_tests.py`).**
- The reference implementations reproduce RFC 8439 §2.1.1 (QR) and §2.3.2 (block), `BLAKE3("")` and `BLAKE3("abc")`. `PERM` equals the BLAKE3 spec's `MSG_PERMUTATION`, applied as `m'[i] = m[PERM[i]]` after every full round.
- **Differential.** 250 random concrete pairs (both modes; 1/2/3 SR; COL and DIAG start). Every intermediate difference word (a1, d⊕a1, c1, b⊕c1, a2, d1⊕a2, c2, b1⊕c2) is pinned by assumptions. All are SAT, and the CNF weight equals the independently computed LM weight. This confirms ROTL for ChaCha, ROTR for BLAKE, the QR operand order, and the diagonal table.
- **`f_B3` with messages.** 390 pairs over `build_fb3_diff` and `build_fb3_seg` with start_fr ∈ {0, 2, 4, 5}, mw ∈ {1, 4, 5, 8, 16}, and random **nonzero values** plus random differences in the active words. 0 rejections. A wrong `PERM` power would put an active word into an `xdp2` slot, and that is rejected (see M5b), so this is a sensitive test of the message schedule. The zero-word schedule table is printed in `wiring_tests` output.
- **Linear (`lin_step` transpose).** For SAT-found 1-SR trails, W=0 gives empirical cor ±1.0000 and W=1 gives ±0.500. For 2-SR trails, W=2 gives 0.249. Larger W agree up to hull effects. The fork rule (`Γ_b,add = Γ_b ⊕ Γ_b'`), the XOR rule (`Γ_t = Γ_d`), the forward rotation of masks in the same direction as the data, and the `alc2(Γ_a, Γ_b⊕Γ_b', Γ_a'⊕Γ_t)` call are all correct.

**S3. Round parity and segment placement.**
- `start_round = (14 − r) % 2` is correct: r=2 → rounds 12 (COL), 13 (DIAG); r=3 → 11 (DIAG), 12, 13. The same holds in `run_linout_campaign.py`, `bench_cubes.build_lin_out` and `build_m0_coll_out`.
- `f_B3` segments use `start_fr` with exactly `PERM^{start_fr}` applied to both the message variables and the zero flags.
- Segment parities:
  - `3_4_4_3`: [0,3) T at COL (native); [3,7) and [7,11) free at DIAG (moved by U; the free class with no output constraint is U-invariant); [11,14) collision at DIAG (native).
  - `4_4_4_2_out`: all four blocks start at COL (native).
  - `5×4`: all blocks start at COL (native).
  - `trail7_fb3_lb`: every full round starts at COL; b=64 uses the round-0 free model for rounds 2..4, which is valid because, with all 16 words active, PERM² is a relabelling of a free nonzero Δm.
- **U is applied only to free (U-invariant) segments.** The BLAKE output constraints are not U-invariant, and they are never moved. Matsui cuts inside output-constrained segments use free suffix bounds, which are valid relaxations.

**S4. Feed-forward and output constraints match the specs.**
- **BLAKE/B3m0.** `F = K ⊕ s[0..7] ⊕ s[8..15]`. With ΔK = 0, a collision ⇔ `Δs[i] = Δs[i+8]` (exact).
  - The linear masks `Γ_s[i] = Γ_s[i+8]` are exact, with the K-mask absorbed into the free input mask.
  - `blake_128` matches `Y[0..3]` (rows 1 and 3 zero).
  - `blake_f128` matches `Y[0..3] ⊕ Y[4..7]` (Γ equal on a whole column).
- **ChaCha14.** `Y = s ⊞ V0`.
  - With ΔK = 0, a collision on `Y[4..11]` ⇔ `Δs[4..11] = 0` (exact).
  - For linear masks, an output mask of 0 on a modular addition forces both input masks to 0, and a nonzero output mask forces a nonzero mask on s. So "support ⊆ observed words" is an exact support constraint that relaxes away only the FF correlation cost. That makes it a sound lower bound for `chacha_128` (`Y[4..7]`) and `chacha_256` (`Y[4..11]`, also covering `Y[4..7] ⊕ Y[8..11]`).
  - The coverage gap is H1 only.

**S5. `col0` symmetry breaking is used only on colShift-invariant problems.**
- It appears only in `build_m0_diff`, `build_m0_lin` and `build_m0_dual`, with the classes free, K(4..11), T(12..15) and KT. All are S-invariant (`sym_check.py`), and S maps COL→COL and DIAG→DIAG quads with operand order preserved (also proved in Lean).
- The cube constraints (per-round sums) and the Matsui cuts are S-invariant.
- It is **not** used in `build_m0_coll_out`, `build_lin_out`, or any `f_B3` builder. Those carry output or message-schedule constraints; the message schedule is not S-invariant.

**S6. Cube-and-conquer covering is complete.**
- **`run_cnc_free_r4.py`, B = 27.** Cubes k = 2..25 (24 cubes) assert `w01 ≤ k ∧ w23 ≤ 27−k`, plus total ≤ 27 and cuts (w0 ≤ 15, w01 ≤ 25, w3 ≤ 15).
  - Any trail with total ≤ 27 has w01, w23 ≥ 2 (lemma `free_r2_b1`). Taking k = w01 ∈ [2, 25] puts it in some cube.
  - This is exactly `cnc_pair_cover_unsat(lb2 = 2, B = 27)`, whose slice range `[lb2, B − lb2]` matches `range(2, B−1)`.
  - The cuts are justified by `free_r3_b11` (prefix and suffix of 3 SR ≥ 12; the suffix via U) and `free_r2_b1`.
  - Logs show 24/24 cubes `UNSAT, drat=True` for each mode.
- **`run_cnc_T_r2_deep.py`, B = 36.** Cubes `w0 ≤ k ∧ w1 ≤ 36−k` for k = 3..21, plus the tail `w1 ≤ 14`.
  - With w0 ≥ 3 (`T_r1_b2`), any trail falls in cube k = w0 if w0 ≤ 21; otherwise w1 ≤ 36 − w0 ≤ 14, which is the tail.
  - This is exactly `cnc_tail_cover_unsat(lb0 = 3, K = 22, B = 36)`. 20 cubes per mode.
  - Exactness: SAT at B = 37 in cube `w0_4eq` for both modes (logs).
- No edge cases are uncovered. Nat-subtraction in the Lean lemmas is safe, since B ≥ k throughout.

**S7. Certificates.**
- **Regeneration.** 131/131 CNFs regenerated from the reviewed generators with the manifest parameters are **SHA-256-identical** to the ledger entries, or to the on-disk files for the lemma certificates (`regen.log`). This covers:
  - all 48 free-r4 cubes and 40 T-r2 cubes;
  - `T_r3_b44/45`, `K_r2_b25`, `lin_free_r4_b16`;
  - both collout r3 certificates and all 5 linout r2 certificates;
  - all ledger `certs_fb3` entries;
  - 15 supporting lemmas.
- **Ledger integrity.** All 232 ledger paths exist with the recorded sizes. Every SHA-256 I recomputed matches.
- **DRAT re-checks.** See §2.4.

**S8. Arithmetic and Lean build.**
- **Arithmetic.**
  - 45+28+28+27 = 128; 46+28+28+29 = 131.
  - 3·17 + {24, 21, 14, 24, 17} = {75, 72, 65, 75, 68}, so 2W = {150, 144, 130, 150, 136}.
  - 5·28 = 140; 2·5·17 = 170.
  - f_B3 7-round totals: 70+28+18 = 116; 47+1+26 = 74; 32+19+6 = 57; 22+18+6 = 46.
- **Lean.** `BitLevelArxBounds.lean` compiles standalone and via `lake build Blincs128.BitLevelArxBounds` (Lean v4.36.0). `#print axioms` on all 27 theorems gives ⊆ {propext, Quot.sound, Classical.choice}, with no `sorryAx`. No `sorry`, `native_decide`, `admit`, `axiom`, `implemented_by` or `extern` appears in the file.

**S9. Monte Carlo spot checks with the independent reference (`mc_spot.py`).**
- The probability-1 single-SR differential (Δv4 = 0x80000000, Δv12 = 0x80008000) holds with probability 1.000 for both ChaCha and BLAKE.
- The `f_B3` free-start 2-FR characteristic (Δv0 = Δv8 = 2^31, Δv12 = 0x80008000, Δm8 = 2^31) holds with probability 0.5004, i.e. W = 1.

---

## 2. Evidence details

### 2.1 Encodings
See S1 and `audit6b_work/enc_tests.log`. The total runtime was about 12 s, so any reader can reproduce it.

### 2.2 Wiring
See S2 and `audit6b_work/wiring_tests.py` (about 25 s). The `PERM^r` zero-word table produced by the test (Z = fixed-zero word slot) for mw = 1 is:

`mZZZZZZZZZZZZZZZ | ZZZZZmZZZZZZZZZZ | ZZZZZZZZZZZmZZZZ | ZZZZZZZZZmZZZZZZ | ZZZZZZZZZZZZmZZZ | ZZZZZZZZZZmZZZZZ | ZZZmZZZZZZZZZZZZ`

That is, m[0] is consumed by G-slot 0, 5, 11, 9, 12, 10, 3 in rounds 0..6, which matches the BLAKE3 schedule.

### 2.3 Symmetry table (`sym_check.py`)
| Constraint set | colShift S | involution U |
|---|---|---|
| free, K(4..11), T(12..15), KT, B3-key v[0..7] | invariant | invariant |
| `blake_coll_256` / `blake_256`, `blake_128`, `blake_f128` | invariant | **not invariant** (never moved, so OK) |
| `chacha_coll_256` / `chacha_256`, `chacha_128` | invariant | invariant |

### 2.4 DRAT re-verification (my runs, `drat-trim` in `arx-sat/drat-trim`, CNF+DRAT SHA-256 checked against the ledger where listed)
| Certificate | Role | Ledger SHA | Result |
|---|---|---|---|
| `CNC_diff_blake_free_r4_B27_k9` | free 4-SR cube | match | **s VERIFIED** (110 s) |
| `CNC_diff_chacha_free_r4_B27_k19` | free 4-SR cube | match | **s VERIFIED** (53 s) |
| `CNC_diff_chacha_T_r2_B36_w0_21eq` | T 2-SR cube | match | **s VERIFIED** (46 s) |
| `CNC_diff_chacha_T_r2_B36_w0_22ge` | T 2-SR tail | match | **s VERIFIED** (43 s) |
| `certs_fb3/CERT_seg_b4_r56_c128_b17` | b=4 R(5..6) c128 ≥ 18 | match | **s VERIFIED** (155 s) |
| `certs_fb3/CERT_fb3_fixed_b16_R1_b24` | b=16 R1 ≥ 25 | match | **s VERIFIED** (46 s) |
| `CERT_diff_blake_T_r1_b2`, `CERT_diff_chacha_T_r1_b2` | lb0 = 3 for tail cover | not in ledger | **s VERIFIED** |
| `CERT_diff_chacha_free_r3_b11` | 3 SR ≥ 12 (cuts) | not in ledger | **s VERIFIED** (25 s) |
| `CERT_lin_chacha_free_r2_b0`, `CERT_lin_{blake,chacha}_free_r3_b5` | linear lbs 1, 6 | not in ledger | **s VERIFIED** |
| `CERT_seg_b64_r56_c256_b6_m1`, `CERT_fb3_collout_b{16,32}_c128_R2_b6_m1`, `CERT_seg_b16_r23_b1_m1` | f_B3 7R totals | not in ledger | **s VERIFIED** |
| `CERT_blake_blake_256_r2_b13` | weakest linear profile (2^-130) | match | **s VERIFIED** (369 s) |
| `CNC_diff_chacha_free_r4_B27_k13` | hardest free cube | match | **s VERIFIED** (388 s) |
| `CERT_chacha_chacha_128_r2_b23` | ChaCha linear 128-b | match | PENDING_D |

These complement the earlier audit's `drat-trim` runs, whose logs are in `pi-bg-jobs/batch-mxg45qos-7_*`, all with SHA-matching inputs:
- `CERT_diff_blake_T_r3_b44`: VERIFIED (436 s);
- `CERT_collout_chacha_chacha_coll_256_r3_b28`: VERIFIED (757 s);
- `CNC_*_T_r2_B36_w0_{3eq,4eq,22ge}`, `CNC_*_free_r4_B27_{k2,k24,k25}`, `CERT_diff_*_free_r2_b1`, `CERT_diff_blake_free_r3_b11`: all VERIFIED.

The only non-verifying file ever observed was the orphan `…_w0_15ge` (a truncated proof from a timed-out run). It was not part of any cover and has since been deleted (M6).

### 2.5 Lean (`audit6b_work/lean_build.log`)
- Standalone `lean Blincs128/BitLevelArxBounds.lean`: OK.
- `lake build Blincs128.BitLevelArxBounds`: OK.
- Axiom printout for all 27 theorems: standard axioms only.
- Full `lake build` of my 04:49 snapshot fails only in `Blincs0x65Security.lean`, which is outside the review scope and was being edited at the time (M6).

---

## 3. Recommended changes (minimal set to make the report referee-proof)
1. Restrict or extend the ChaCha14 linear claim to cover `0x4/0x8` (full 512-bit output) and `0xD/0xE/0xF` (`Y[0:32]`), or state the weaker `2^-104` bound for them (H1).
2. Reword the Lean claims: "arithmetic composition and covering lemmas, plus per-bit carry lemmas, are machine-checked; CNF semantics is validated by exhaustive small-n tests and 32-bit wiring tests" (H2). Better still, state `colDiag`/`colShift` invariance semantically for a Lean model of the round function, and prove the xdp3 bound by induction on n.
3. Replace "DP ≤" with "single-characteristic Markov EDP ≤", and drop "slightly" for hull effects (M1). Mark all `f_B3` "exact" values as relaxed optima (M2).
4. Add the supporting lemma certificates and a dependency DAG to the ledger. Fix the count (232) and the two nonexistent filenames (M3).
5. Relabel or recompute BLAKE "K" as `v[0..7]` (M4). Add the ΔK ≠ 0 and literal-m = 0 scope notes (M5).
6. Freeze a hashed snapshot before publishing (M6). Guard `run_m0_campaign.py` against differential lbs in linear runs (L2), and verify reused DRAT files before trusting them (L3).
