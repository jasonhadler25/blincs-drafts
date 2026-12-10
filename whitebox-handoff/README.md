# BLINCS White-Box Cryptanalysis & Catastrophic BLAKE3 Failure Immunity — Draft Handoff Bundle

This directory collects all draft papers, technical notes, catastrophic-failure immunity catalogs, Lean 4 / HOL Light formal proofs, SAT/DRAT scripts and result logs, and independent adversarial referee reports produced so far on:

1. **White-box cryptanalysis of BLAKE3 (and ARX relatives: ChaCha, Salsa20, BLAKE2s, BLAKE2b, Forró)**; and
2. **Catalogs of catastrophic failures of full BLAKE3 that provably do not threaten `BLINCS[BLAKE3]`**.

> **Status note for handoff:** The published PDF at the repository root ([`BLINCS_0x66_BLAKE3_WHITEBOX.pdf`](../docs/BLINCS_0x66_BLAKE3_WHITEBOX.pdf), [`.tex`](../BLINCS_0x66_BLAKE3_WHITEBOX.tex)) is a complete audited white-box draft for the **superseded `0x66` `m = 0` (key-slot)** experiment. We have **not** yet written a finished LaTeX paper targeting the locked conservative **Option-4 (`t = 0`, literal `blake3::keyed_hash`, 100% single-block `<= 64 B`) `BLINCS-0x67[BLAKE3]`** architecture, nor the standalone pure-ARX LaTeX paper. Everything below is ready to adapt and build on.

---

## 1. Catastrophic BLAKE3 Failure Immunity Catalogs (`catastrophic-failure-catalogs/`)

These are the core catalogs proving specific catastrophic breaks of full BLAKE3 leave `BLINCS[BLAKE3]` security intact:

- **[`SINGLE_CALL_FB3_BREAKTHROUGH.md`](catastrophic-failure-catalogs/SINGLE_CALL_FB3_BREAKTHROUGH.md)** & **[`FINAL_AUDITED_BREAKTHROUGH.md`](catastrophic-failure-catalogs/FINAL_AUDITED_BREAKTHROUGH.md)** — **Most directly applicable to traditional fixed-key BLAKE3 (`0x63` / Option 1 / Option 4)!**
  - Theorem E1 & E2: Register-level necessity matrix + **8 concrete catastrophic breaks of $f_{\mathrm{B3}}$** (unkeyed collisions, `t >= 2^{58}`, `h = IV_B3`, ignored XOF tail words, ignored message bytes, `sm-ud` break on `0x9`, known-message `0^b <-> 1^b` collision) that provably cannot break `BLINCS-128[BLAKE3]`.
  - Audited by two hostile referees ([`audits/referee_opus.md`](audits/referee_opus.md), [`audits/referee_gpt54.md`](audits/referee_gpt54.md)); `FINAL_AUDITED_BREAKTHROUGH.md` summarizes the post-audit fixes (including the E2.3 fix and honest-target `h-sm-tcr` oracle separation).
- **[`BLINCS_0x64_FB3.md`](catastrophic-failure-catalogs/BLINCS_0x64_FB3.md)** & **[`BLINCS_0x64_FB3_HARDENED.md`](catastrophic-failure-catalogs/BLINCS_0x64_FB3_HARDENED.md)** — **10-item catastrophic-break immunity catalog** + 7-round ARX analysis + Round-1 annihilation study (audited in `audits/audit1..audit4`).
- **[`BLINCS_0x64_CHACHA14.md`](catastrophic-failure-catalogs/BLINCS_0x64_CHACHA14.md)** — Parallel 7-item immunity catalog and 14-round ARX comparison for a ChaCha14 variant.

---

## 2. Draft Papers & White-Box Research Notes (`papers-and-notes/` + repo root)

- **[`../docs/BLINCS_0x66_BLAKE3_WHITEBOX.pdf`](../docs/BLINCS_0x66_BLAKE3_WHITEBOX.pdf)** ([`.tex`](../BLINCS_0x66_BLAKE3_WHITEBOX.tex), [`paper2_layperson_explainer.md`](papers-and-notes/paper2_layperson_explainer.md)) — Full 24-page audited draft paper (*Transparent-Box Hash-Based Signatures*, `0x66` `m = 0` era): ideal-permutation `L o P_14` analysis, exact 1-single-round diffusion algebra, Lai–Massey MITM on two-call nodes, exact `ChaCha14-RevCarry` isomorphism, machine-checked bit-level ARX trail bounds (`drat-trim` + Lean 4), and plain-language explainer.
- **[`BIT_LEVEL_ARX_BREAKTHROUGH.md`](papers-and-notes/BIT_LEVEL_ARX_BREAKTHROUGH.md)** — Consolidated technical note on exact bit-level differential, linear, and collision trail bounds across `BLAKE3` (7R), `BLAKE2s` (10R), `BLAKE2b` (12R), `ChaCha`, `Salsa20`, and `Forró` (the material intended for the standalone pure-ARX paper).
- **[`BLINCS_0x65_PAPER.pdf`](papers-and-notes/BLINCS_0x65_PAPER.pdf)** ([`.tex`](papers-and-notes/BLINCS_0x65_PAPER.tex)) — Earlier unified `0x65` white-box/black-box draft paper.
- **[`BLINCS_0x67_GITHUB_PROPOSAL.md`](papers-and-notes/BLINCS_0x67_GITHUB_PROPOSAL.md)** — Draft proposal from the superseded `m = 0` `0x67` iteration (includes earlier 10-break summary & dual reviews in `audits/review_0x67_*.md`).

---

## 3. Machine-Checked Formal Proofs (`formal-proofs/` + `../code/`)

### Lean 4 (`v4.36.0`, zero `sorry`, zero `native_decide`, zero custom axioms)
- **[`formal-proofs/lean4/Blincs0x67Whitebox.lean`](formal-proofs/lean4/Blincs0x67Whitebox.lean)** — Machine-checked structural proofs of **10 Catastrophic `BLAKE3` Break Immunity Theorems (`catastrophic_break_01..10`)** (written against the `0x67` `m = 0` / XOF draft; readily adaptable to Option-4 `t = 0` single-block `data || addr_8`!).
- **[`formal-proofs/lean4/TraceClassification.lean`](formal-proofs/lean4/TraceClassification.lean)** — Full tweaked, arbitrary-index structural forgery-to-BLAKE3-break theorem (`blincs0x63_forgery_forces_blake3_break_or_itsr`).
- **[`formal-proofs/lean4/SymmetricBounds.lean`](formal-proofs/lean4/SymmetricBounds.lean)** — Pure ARX state-level algebraic theorems (zero mention of BLINCS): 16-word column/diagonal conjugation for `ChaCha`/`BLAKE2s`/`BLAKE2b`/`BLAKE3`, `Salsa20` transpose + unbounded-round all-MSB invariant + feedforward collision, 1-step `ChaCha`/`BLAKE` destruction of all-MSB, 31/31 & 63/63 rotational-symmetry breaking, bit-reversal involution & non-homomorphism witness.
- **[`../code/BitLevelArxBounds.lean`](../code/BitLevelArxBounds.lean)** & **[`../code/Blincs0x66Transparent.lean`](../code/Blincs0x66Transparent.lean)** — Previously published Lean 4 modules for `BLINCS_0x66_BLAKE3_WHITEBOX.pdf` (with [`../code/lean4_v436_build_and_axiom_audit.log`](../code/lean4_v436_build_and_axiom_audit.log)).

### HOL Light (`3.2.0`)
- **[`formal-proofs/hol-light/blincs_0x67_whitebox.ml`](formal-proofs/hol-light/blincs_0x67_whitebox.ml)** — HOL Light mirror of the catastrophic-break immunity theorems (note: Breaks 1–4 verified; Break 5 `CATASTROPHIC_BREAK_05_ZERO_COUNTER_ISOLATED` still needs a minor tactic cleanup).
- **[`formal-proofs/hol-light/arx_symmetric_bounds.ml`](formal-proofs/hol-light/arx_symmetric_bounds.ml)** — HOL Light mirror of `SymmetricBounds.lean` (note: `SALSA_ROUNDS_ALL_MSB_INVARIANT` still needs a minor tactic cleanup).

---

## 4. SAT/DRAT Encoders, Exact ARX Analyzers & Result Logs (`sat-drat-scripts/`, `sat-drat-logs/`)

- **SAT/DRAT generators & verification tools (`sat-drat-scripts/`):**
  - `arx_sat_fb3.py` (traditional `m`-slot `BLAKE3` compression, fixed-key & free-start, `b = 4..64`!), `arx_sat_m0.py` (`m = 0` `BLAKE3` & `ChaCha`), `arx_sat_salsa_b2b.py` (`Salsa20` & `BLAKE2b`), `arx_sat_forro.py` (`Forró`), `verify_encodings.py`, `verify_mc.c`, `verify_mc_new.c`, `exact_active_g*.c`, and campaign runner scripts.
  - *Note:* Multi-gigabyte raw `.cnf`/`.drat` proof files are omitted from git; every bound can be regenerated and checked via `cadical` + `drat-trim` using these exact scripts.
- **Exact solver & `drat-trim` result logs (`sat-drat-logs/`):**
  - Full run logs for traditional `m`-slot `BLAKE3` (`job_fb3_*`, `b = 4, 16, 20, 32, 40, 64`), `m = 0` `BLAKE3`/`ChaCha`, `certs_paper2/` (`BLAKE2b`, `Salsa20`, `Forró`, `BLAKE3` CnC), and `certs_0x67/`.

---

## 5. Independent Adversarial Audits (`audits/`)

All independent `opus-5.5` and `gpt-5.4` hostile referee reports (`referee_opus.md`, `referee_gpt54.md`, `audit1`–`audit7`, `review_0x67_*`) are included verbatim so Devon can see every pitfall, overclaim, and subtlety already caught (e.g., why single-trail `drat-trim` bounds are a necessary-condition sanity check rather than a full proof against multi-trail / boomerang / differential-linear / rebound / algebraic attacks, and why Option 4's traditional fixed-key `t = 0` `data || addr_8` discipline was adopted over `m = 0` and `Bound-m`).
