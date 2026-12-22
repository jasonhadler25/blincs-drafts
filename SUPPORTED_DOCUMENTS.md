# SLINCS & BLINCS — Supported Set of Documents and Artifacts

Canonical index of the **supported document suite**, locked vNext pre-freeze review drafts, formal proofs, reference implementations, and empirical companions for **SLINCS** and **BLINCS**.

---

## 1. Core Paper Suite (`servil-software-factory/blincs-paper`)

These six manuscripts form the published baseline suite (currently at `r2`/`r3` on upstream `main`, being updated to locked vNext `blincs-128-vnext-2026-12-21-final` via opt-in review PRs):

1. **BLINCS Specification (`BLINCS_SPEC.pdf`)**
   - *Role:* Normative parameters, primitive requirements, counter-tweak domains, wire format, Algorithms 1–4, `MUST`/`SHOULD` rules, and conformance KATs.
   - *Published baseline:* [`servil-software-factory/blincs-paper/BLINCS_SPEC.tex`](https://github.com/servil-software-factory/blincs-paper/blob/main/BLINCS_SPEC.tex) · [Live PDF](https://servil-software-factory.github.io/blincs-paper/BLINCS_SPEC.pdf)
2. **SLINCS and BLINCS: Design Rationale and Scope (`SLINCS_DESIGN_AND_MOTIVATION.pdf`)**
   - *Role:* Priority hierarchy, architectural pillars, security engineering rationale, and non-goals/anti-requirements (see [`ANTI_REQUIREMENTS.md`](ANTI_REQUIREMENTS.md)).
   - *Published baseline:* [`servil-software-factory/blincs-paper/SLINCS_DESIGN_AND_MOTIVATION.tex`](https://github.com/servil-software-factory/blincs-paper/blob/main/SLINCS_DESIGN_AND_MOTIVATION.tex) · [Live PDF](https://servil-software-factory.github.io/blincs-paper/SLINCS_DESIGN_AND_MOTIVATION.pdf)
3. **SLINCS: Stateless Digital Signatures from Symmetric Primitives (`BLINCS_SECURITY_REDUCTION.pdf`)**
   - *Role:* Standard-model `MU-EUF-CMA` security reduction over generic `(Π_PRF, Π_THF, Π_msg)`, exact Binomial and worst-user Multinomial Negative Association FORS bounds, and Lean 4 + HOL Light formal verification. *(Note: filename predates the SLINCS/BLINCS split; the paper covers generic SLINCS-N.)*
   - *Published baseline:* [`servil-software-factory/blincs-paper/BLINCS_SECURITY_REDUCTION.tex`](https://github.com/servil-software-factory/blincs-paper/blob/main/BLINCS_SECURITY_REDUCTION.tex) · [Live PDF](https://servil-software-factory.github.io/blincs-paper/BLINCS_SECURITY_REDUCTION.pdf)
4. **BLINCS White-Box Cryptanalysis (`BLINCS_WHITEBOX.pdf`)**
   - *Role:* Full-round `BLAKE3f` PNB / MITM / `drat-trim` SAT differential & linear bounds and gate-level CRQC / Bernstein–Lange `AT` quantum inversion cost modeling.
   - *Companion source:* [`devonjonte/blincs-paper` (`BLINCS_WHITEBOX.tex`)](https://github.com/devonjonte/blincs-paper)
5. **BLINCS in Context (`BLINCS_COMPARISON.pdf`)**
   - *Role:* Security, embedded (Cortex-M33 & M55+Helium), $\mathbb{F}_2$-R1CS, and host silicon comparison against SLH-DSA, NIST SP 800-230, Bonsai, leanSPHINCS, HSS/LMS, FAEST, ML-DSA, and FN-DSA.
   - *Published baseline:* [`servil-software-factory/blincs-paper/BLINCS_COMPARISON.tex`](https://github.com/servil-software-factory/blincs-paper/blob/main/BLINCS_COMPARISON.tex) · [Live PDF](https://servil-software-factory.github.io/blincs-paper/BLINCS_COMPARISON.pdf)
6. **When Trails Align (`WHEN_TRAILS_ALIGN.pdf`)**
   - *Role:* Companion symmetric-cryptanalysis study of exact signed linear hulls, quasidifferential interference, and coupled-carry ghosts across ARX, SPN, and sponge primitives.
   - *Companion source:* [`devonjonte/blincs-paper` (`WHEN_TRAILS_ALIGN.tex`)](https://github.com/devonjonte/blincs-paper)

---

## 2. Locked vNext Pre-Freeze Convergence Package (`jasonhadler25/blincs-drafts`)

The current reviewable drafts and machine-checked artifacts for the locked zero-`Double` vNext target (`blincs-128-vnext-2026-12-21-final`), hosted on this repository and its [GitHub Pages review hub](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/):

- **Default-First vNext Specification (5 pp., Core + Optional Annexes A–C):**
  - [PDF (`BLINCS_VNEXT_SPEC.pdf`)](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/papers/BLINCS_VNEXT_SPEC.pdf) · [Interactive Lock Summary (`vnext-lock.html`)](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/vnext-lock.html)
- **Security Reduction vNext Surgical Review Stack (over decluttered PR `#12`):**
  - **Base — PR `#12`** (decluttered 34-page edition + TikZ diagrams): [GitHub PR #12](https://github.com/jasonhadler25/blincs-drafts/pull/12) · [PDF](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/pr12-BLINCS_SECURITY_REDUCTION.pdf) · [Side-by-side diff](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/pr12-diff.html)
  - **Diff 1/3 — PR `#13`** *(approved)*: Generic 58-bit `[57:56]`/`[55:51]` tweak layout, optional public 64-byte bijection `π`, Table 3 & Fig 4a — [GitHub PR #13](https://github.com/jasonhadler25/blincs-drafts/pull/13) · [Visual diff](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/pr13-diff.html)
  - **Diff 2/3 — PR `#14`**: 32-byte `master_seed` (`0xE:4/1/0`), 3-call `HedgedPRF` (`HPRF`), 3-step `H_MSG`, self-describing `VK`, Fig 2 & `SLINCS-s` — [GitHub PR #14](https://github.com/jasonhadler25/blincs-drafts/pull/14) · [Visual diff](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/pr14-diff.html)
  - **Diff 3/3 — PR `#15`**: Definition 1 & Theorem 1 alignment (`0xE:4/1/0` `PRG_S`, `HedgedPRF`/`HPRF`, root-committed `ITSR`) — [GitHub PR #15](https://github.com/jasonhadler25/blincs-drafts/pull/15) · [Visual diff](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/pr15-diff.html) · [Combined 34-page PDF](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/pr15-BLINCS_SECURITY_REDUCTION.pdf)
- **Matched-`(N, q)` Comparison Draft:**
  - [GitHub PR #8](https://github.com/jasonhadler25/blincs-drafts/pull/8) · [PDF (`BLINCS_COMPARISON-matched-nq.pdf`)](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/papers/BLINCS_COMPARISON-matched-nq.pdf)
- **Mathlib-Free Lean 4.36.0 vNext Proof Core (22 modules, `232` axiom reports, `0 sorryAx`, `63/63` controls, `38/38` refutations):**
  - [GitHub PR #10](https://github.com/jasonhadler25/blincs-drafts/pull/10) · [Tarball (`slincs-vnext-22mod-lean4.tar.gz`)](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/lean/slincs-vnext-22mod-lean4.tar.gz) · [Module 21](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/lean/VNextSelfDescribingH40AndTripwire.lean) · [Module 22](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/lean/VNextZeroDoubleHMsgAndSlotGrind.lean)
- **Dual-Verified Ode 2.0 Machine-Code Suite, Lean 4.36.0 Bridge Proofs & Default-First Rust Crate (`blincs-vnext`):**
  - **68 symmetric ELF64 objects** (34 ARM64 `95,608 B` + 34 x86-64 `127,098 B`, dual-audited `shown` by Lean 4 `odeverify` + Rust `ode-verify2`), **2 Mathlib-free Lean 4.36.0 semantic bridge proofs** (`0 sorryAx`), and Default-First Rust crate (`44/44` tests incl. live POSIX `fork()`, Apple M6 Core Multi-Key BatchVerify `19.40 µs/sig` = `1.64×` faster than stock `blake3 1.8.2`):
  - [Interactive Report (`ode-blincs.html`)](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/ode-blincs.html) · [Portable Bundle (`blincs-vnext-ode-20261222.tar.gz`)](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/ode/blincs-vnext-ode-20261222.tar.gz) · [68-Object Manifest (`ode_manifest.json`)](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/ode/ode_manifest.json)
- **5-Way Cross-Checked Reference Implementations & KATs (`Dual-Verified Ode ≡ Stock Rust ≡ C++17 ≡ Python 3 ≡ stock b3sum`, 7/7 + `Mix64*` bit-exact):**
  - [`blincs_vnext_kats.json`](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/ref/blincs_vnext_kats.json) · [`blincs_vnext_ref.py`](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/ref/blincs_vnext_ref.py) · [`blincs_vnext_ref.cpp`](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/ref/blincs_vnext_ref.cpp)
- **Companion Pre-Freeze Evaluations & Blind Audits:**
  - *Hedged NMAC in Three Calls or Four* (evaluating 3-call `HPRF` vs 4-call `Double`): [7-page PDF](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/papers/HEDGED_2_NMAC_ANALYSIS.pdf) · [Summary page](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/hedged-2-nmac.html) · [`HedgedNmacSeparations.lean`](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/lean/HedgedNmacSeparations.lean)
  - Deep Cryptanalytic Review (`Mix64*`, Keccak `P6(c)` + Door 3, WOTS-MT/hypertree audit): [`deep-review-20261221.html`](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/deep-review-20261221.html)
  - Fresh-Context Blind Audits: [Operator Audit](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/audits/vnext-operator-fable.md) · [Implementor Audit](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/audits/vnext-implementor-fable.md) · [Cold-Read Crypto Audit Triage (22 Dec)](https://jasonhadler25.github.io/blincs-drafts/slincs-20261220-hub/audits/ode-blind-triage-20261222.md)

---

## 3. Software Implementations, Formal Refinement Proofs, and Benchmarks

- **Production Rust Crate & End-to-End Rust→Lean Proofs:** [`servil-software-factory/blincs`](https://github.com/servil-software-factory/blincs) *(currently `r2` wire format with 407-module Aeneas/Lean 4 proofs; to be updated to locked vNext once the paper suite freezes).*
- **Symmetric-Interface & Hash-Frontier Research:** [`devonjonte/hash-collision-frontier`](https://github.com/devonjonte/hash-collision-frontier) and [`devonjonte/blincs-paper`](https://github.com/devonjonte/blincs-paper) (`THREE_RULE_SYMMETRIC_INTERFACE.pdf`, `Mix64*`, Keccak Door 3).
- **Empirical Benchmarks (empirical cross-checks, not proof sources):** [`servil-software-factory/bench-sigs`](https://github.com/servil-software-factory/bench-sigs) and [`servil-software-factory/bench-hashes`](https://github.com/servil-software-factory/bench-hashes).

---

*See also: [`ANTI_REQUIREMENTS.md`](ANTI_REQUIREMENTS.md) for the explicit catalog of non-goals and scope boundaries.*
