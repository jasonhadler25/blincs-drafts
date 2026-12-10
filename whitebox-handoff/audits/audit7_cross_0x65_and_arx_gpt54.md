# Cross-Audit Report: BLINCS-0x65 + Bit-Level ARX SAT/DRAT/Lean

**Auditor:** GPT-5.4, hostile cross-audit mode  
**Date:** 2026-12-09  
**Audited artifacts:**
- `BLINCS_0x65.md`
- `blincs_0x65_ref.py`
- `Blincs128/Blincs0x65.lean`
- `BIT_LEVEL_ARX_BREAKTHROUGH.md`
- `Blincs128/BitLevelArxBounds.lean`
- `arx_sat_m0.py`
- `arx_sat_fb3.py`
- `run_cnc_free_r4.py`
- `run_linout_campaign.py`
- `run_collout_and_certs.py`
- `run_fb3_segments.py`
- comparison target: `BLINCS_0x64_FB3_HARDENED.md`

## Executive Verdict

**No CRITICAL break found. No HIGH-severity break found.**  
My overall view is:

- **`BLINCS-0x65` is materially cleaner than `0x64-fB3`** in reliance set, API fidelity, long-message behavior, and public-domain structural hardening.
- The **core `BLAKE3` `set_position(64*t)` story checks out** numerically and empirically.
- The **Short-Message Core / arbitrary-length split is real**, not hand-wavy.
- The **ARX SAT/DRAT + Lean work is substantially better than a slogan-level claim**: I found the round-parity logic correct, the symmetry arguments properly aligned with the encodings, and the single-trail scope honestly disclosed.
- The main remaining issues are **proof-packaging / scope-labeling issues**, not exploitable cryptographic breaks.

---

## Independent Checks Run

All scratch work was kept under:
- `/Users/jasonhadler/tmp/blincs-0x64-research/audit7_work/`

I ran / checked:
- `python3 audit7_work/check_blincs0x65_independent.py`
- `python3 audit7_work/check_arx_static_meta.py`
- `python3 audit7_work/check_0x65_kat_verify.py`
- `lake build Blincs128`
- direct `b3sum --keyed --raw --seek` spot/fuzz comparisons
- direct `drat-trim` spot verification on sampled certificates
- ledger/hash spot checks against `CERT_LEDGER_SHA256.txt`
- independent sanity recomputation of the stated FORS and WOTS+C counter probabilities

Key outputs:
- `audit7_work/check_blincs0x65_independent.log`
- `audit7_work/lake_build.log`
- `audit7_work/check_0x65_kat_verify.log`
- `audit7_work/fors_poisson_sanity.log`
- `audit7_work/sample_ledger_hash_check.log`

---

## Findings by Severity

## CRITICAL

**None found.**

I did **not** find:
- a domain-separation collision across `0x0..0xF`
- an illegal or non-faithful use of `BLAKE3` XOF seek
- a wire-format malleability hole producing alternate valid signatures for the same transcript without reducing to the stated collision/inversion branches
- a parity bug in the ARX round scheduling
- a Lean theorem directly contradicting the prose claims it is meant to support

---

## HIGH

**None found.**

I tried specifically to break:
- `t = (dom << 54) | payload` / `64*t < 2^64`
- `0x0` vs `0x2` long-message chunk-counter overlap
- `ctr_f < 2^20`, `ctr_w < 2^17`
- `6,516`-byte wire parsing / unused-byte malleability
- `run_linout_campaign.py` / `run_collout_and_certs.py` COL-vs-DIAG parity
- symmetry breaking soundness (`col0`, `colDiagInvolution`)

I did not find a break.

---

## MEDIUM

### 1. ChaCha feed-forward scope is narrower than a casual reader may infer

**Impact:** prose-level overread risk, not a demonstrated false theorem.

The SAT scripts do **not** generally prove full 512-bit ChaCha block-function collision bounds with full feed-forward cancellation under arbitrary mask classes.

What they **do** prove is narrower and honest in code:
- `run_collout_and_certs.py` models `chacha_coll_256` as `Delta s[4..11] == 0` at the end of the last analyzed round window.
- This is appropriate for the **fixed-key `T`-only** setting because those rows have zero initial difference, so feed-forward is trivial **on that 256-bit slice**.
- It is **not** the same as a general proof about all 16 output words under free-start / arbitrary initial differences.

So the artifact is mostly fine, but the surrounding prose must stay disciplined:
- **valid claim:** fixed-key 256-bit collision-slice trail bound for ChaCha14
- **invalid overread:** full ChaCha block feed-forward collision proof under arbitrary initial-difference classes

**Recommendation:** add one sentence to the report/spec text explicitly saying:
> The ChaCha certificates concern the permutation, plus the 256-bit output slice where feed-forward is trivial in the fixed-key `T`-only setting; they are not full-block feed-forward proofs for arbitrary initial masks.

---

### 2. `BLINCS-0x65` Lean mechanization is structural, not a full mechanization of Theorem I / II advantage accounting

`Blincs0x65.lean` is good, but what it proves is mostly:
- packing injectivity
- seek legality
- chunk-counter disjointness
- payload bounds
- exact wire size `6516`
- exact short-message verify count `635`
- short-core slice immunity
- `b <= 32` Half-Round-0 non-skipping structural lemma
- tweak-1 `K_M` reflexivity

That is **not** the same as a machine-checked proof of the full prose theorems:
- Theorem I short-message mu-SUF-CMA bound
- Theorem II arbitrary-length extension
- the explicit `U = 10^15`, `q_s = 10^9`, `g = 10` numerical accounting
- the quantum/NIST `MAXDEPTH` discussion

This is not a break, but it is a real proof-packaging gap.

**Recommendation:** add a dedicated `Blincs0x65Security.lean` that states and closes the exact numeric claims used in `BLINCS_0x65.md`, even if some reductions remain abstract/hybridized.

---

## LOW

### 3. `run_cnc_free_r4.py` comment/code mismatch on one Matsui cut

The comment says the CnC construction uses both:
- `w0 <= B - 12`
- `w3 <= B - 12`

The code only enforces:
- `w3 <= B - 12`

This does **not** make the proof unsound. It only makes the implementation weaker than the comment claims; the UNSAT certificates remain valid if found.

**Recommendation:** fix the comment, or add the symmetric cut if intended.

---

### 4. Deterministic default signing leaks repeated-message equality

`0x65` deliberately supports deterministic signing with `opt_rand = 0^32`, and because `0xD KDF_SALT` absorbs `opt_rand`, repeated messages under deterministic mode repeat `R`.

That is fine for **EUF/SUF-CMA**, but it does leak message equality across signatures.

This is not a forgery break; it is an engineering/privacy trade-off.

**Recommendation:** make the hedged mode recommendation more prominent normatively, even if deterministic mode remains allowed.

---

### 5. Quantum section should be labeled “engineering estimate,” not theorem-like

The `MAXDEPTH` / SHARCS discussion is directionally reasonable, but it is not mechanized and depends on informal cost factors for reversible BLAKE3 evaluation.

**Recommendation:** explicitly mark that section as contextual engineering analysis, not a formal theorem on par with the classical reductions.

---

### 6. Reproducibility friction: `arx_sat_fb3.py` exhaustive xdp3 CNF self-test depends on `pysat`

The source advertises an exhaustive `add_xdp3_lb` clause-level self-test, but `pysat` was not installed in this environment, so I could not rerun that particular exhaustive harness here.

This does **not** invalidate the certificates already present, but it does reduce one layer of out-of-the-box reproducibility.

**Recommendation:** vendor or pin the dependency in a reproducible environment file.

---

## VERIFIED-SOLID

### A. `BLINCS-0x65` BLAKE3 API fidelity looks real

I independently checked the core claim that `blincs_0x65_ref.py` matches literal unmodified keyed `BLAKE3` XOF seeking.

Results:
- built-in self-test passed `25/25`
- independent fuzz/spot run passed **571** additional `b3sum --keyed --raw --seek` comparisons
- max-seek edge case also matched at:
  - `t = (0xF << 54) | (2^54 - 1)`
  - `64*t = 18446744073709551552 < 2^64`

This is the strongest part of the `0x65` story, and I found no API-fidelity break.

---

### B. Domain separation / seek arithmetic is sound

I checked the full domain table against the Python and Lean artifacts.

The `0x65` packing story is coherent:
- `t = (dom << 54) | payload`
- `dom in [1..15]`, `payload < 2^54`
- hence `t < 2^58`
- hence `64*t < 2^64`

The long-message disjointness argument also checks out:
- for `|M| < 2^64`, BLAKE3 chunk counters stay `< 2^54`
- structured domains `0x1..0xF` all have high nibble bits set in `t[57:54]`
- no counter overlap found

I found no hidden `0x0`/`0x2`/structured collision.

---

### C. Short-Message Core vs arbitrary-length split is legitimate

For `|M| <= 64`:
- the code path really stays in single-call keyed BLAKE3 with `flags = 27`
- verify count really is `635`
- max tree/chain/grind input width really is `32` bytes outside `H_MSG`

For long messages:
- only `0x0 H_SALT` and `0x2 H_MSG` use BLAKE3 chunk/tree mode
- my KAT verification confirmed both a 32-byte and a 2500-byte signature verify correctly

So the spec’s “Theorem I vs Theorem II” separation is structurally honest.

---

### D. Counter-window numerics check out

I independently recomputed the headline bounds:
- FORS occupancy, `q_s = 10^9`, `2^31` buckets:
  - per-target cover probability ≈ `2^-133.77`
  - with `g = 10` grinding: ≈ `2^-143.77`
- WOTS+C digit-sum success probability for `sum(d_i)=72` over 64 base-4 digits:
  - single-trial success ≈ `2^-9.6956`
  - failure over `2^17` trials ≈ `2^-228.17`
- `pk_seed` collision across `U = 10^15` users with 192 random bits:
  - ≈ `2^-93.34`

These numbers are internally consistent with the prose.

---

### E. Wire format / SUF-CMA anti-malleability checks are solid

I found no trivial signature malleability hole.

Positives:
- exact wire length `6516`
- all bytes consumed by verification
- canonical counter rejection present (`ctr_f >= 2^20`, `ctr_w >= 2^17`)
- `sum(d_c) = 72` enforced
- `Parse(X)` grind conditions enforced
- wire tampering in self-tests is rejected early

This is cleaner than many “spec-only” submissions.

---

### F. `0x65` is an engineering improvement over `0x64-fB3` overall, with one explicit cost

Compared to `0x64-fB3`, `0x65` gives:
- **much cleaner reliance set**: literal unmodified BLAKE3 only
- **better long-message performance**: native BLAKE3 tree behavior rather than custom 64-byte leaf trees
- **removal of public-domain `b=64` tree/OTK calls** on `0x7` / `0xA`
- **tighter counters** and smaller wire / PK

The main cost is explicit:
- short-message verify goes from **499** (`0x64-fB3`) to **635** (`0x65`)
- keygen cost also rises versus `0x64-fB3`

That trade looks reasonable if the design goal is “strongest possible story without leaving standard BLAKE3.”

---

### G. ARX parity / symmetry logic checked out

I specifically checked the round-parity concern.

For windows ending at round 13 (DIAG):
- `r=2` gives `start_round = 0` → `COL, DIAG`
- `r=3` gives `start_round = 1` → `DIAG, COL, DIAG`

This matches the script logic and stored result metadata.

I also found the symmetry reasoning coherent:
- `colDiagInvolution_swaps_col_diag` supports COL/DIAG start equivalence for row-closed classes
- column-0 symmetry breaking is used only where sound

No parity bug found.

---

### H. ARX proof scope is honestly stated

The most important prose disclaimer is present and correct:
- the SAT/DRAT/Lean results are **single-trail** bounds
- they do **not** by themselves rule out hull, boomerang, rebound, or differential-linear amplifications

That honesty materially improves credibility.

---

### I. Independent certificate evidence is credible

What I personally confirmed:
- `lake build Blincs128` succeeded
- ledger/hash spot checks matched
- `drat-trim` independently verified sampled certificate material, including:
  - `certs/CNC_diff_blake_free_r4_B27_k25`
- additional background verification logs present in the environment also showed multiple successful `drat-trim` checks on representative certs

I did not exhaustively re-check all 236+ certs in this session, but I saw no concrete sign that the sampled ledger/cert pipeline was fabricated.

---

## Bottom Line

### On `BLINCS-0x65`

I do **not** see a cryptographic break.

I also do **not** see an obvious missed improvement over `0x64-fB3` or live `0x63` **within the constraint “stay on unmodified BLAKE3.”** The one unavoidable sore spot is that short `0x2/H_MSG` still inherits the native 64-byte single-block profile, but `0x65` correctly isolates that fact into the reliance set “standard keyed BLAKE3 TCR/PRF,” instead of pretending to beat it structurally.

### On the ARX SAT/DRAT/Lean breakthrough

I do **not** see a round-parity or symmetry-breaking bug in the requested scripts.  
I do see one comment/code mismatch and one place where the prose must stay careful about ChaCha feed-forward scope, but I do **not** see a collapse of the core claims.

---

## Recommended Next Actions

1. **Add `Blincs0x65Security.lean`** to mechanize the actual theorem statements/numerics, not just the structural lemmas.
2. **Tighten wording on ChaCha feed-forward scope** in `BIT_LEVEL_ARX_BREAKTHROUGH.md`.
3. **Fix the `run_cnc_free_r4.py` comment** to match the implemented cuts.
4. **Document hedged signing as the preferred deployment mode** when equality leakage matters.
5. **Add reproducible dependency pinning** for `pysat` so `arx_sat_fb3.py selftest` can be rerun trivially.

---

## Final Disposition

**Severity summary:**
- **CRITICAL:** 0
- **HIGH:** 0
- **MEDIUM:** 2
- **LOW:** 4
- **VERIFIED-SOLID:** substantial

**Overall judgment:** `BLINCS-0x65` and the ARX proof package survive this cross-audit well. The remaining work is mostly about tightening formal packaging and scope labels, not fixing a discovered break.
