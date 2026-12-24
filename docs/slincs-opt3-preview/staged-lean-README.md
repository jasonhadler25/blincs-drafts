# Lean 4 and HOL Light Proofs

Machine-checked formalizations for results **M1–M32** of [`BLINCS_SECURITY_REDUCTION.pdf`](../BLINCS_SECURITY_REDUCTION.pdf) (see *Dual Formal Verification* and *Verification Scope and Trust Boundary* there for theorem statements, audit counts, and the explicit `v2.5` vs. Option 3 + Design X proof-scope boundary).

## Entry theorems (`v2.5` baseline, commit `7532a57`)

- **Lean 4:** [`SlincsV2Capped.lean`](SlincsV2Capped.lean) — `SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma`
- **HOL Light:** [`slincs_v2_packed.ml`](slincs_v2_packed.ml) — `SLINCS128_PACKED_CAPPED_MU_SUF_CMA`, and [`slincs_v2_early.ml`](slincs_v2_early.ml) — `SLINCS128_EARLY_CAPPED_MU_SUF_CMA`

Each entry theorem bounds the probability of a fresh (message, signature) pair. Every MU-EUF-CMA forgery is such a pair, so the bound applies to MU-EUF-CMA (Remark 2 of the reduction paper).

## Option 3 + SME2-Contiguous Design X standalone & executable verification

- Standalone Lean 4.36.0 proofs (`BlincsVNext.lean`, verified by external `leanchecker`, zero custom axioms / zero `ofReduceBool`) check the Option 3 `shape4` bijection (`H <= 46`), `Fold11` target-collision extraction, `option3_ehi_shield_ge_31`, `option3_J_bijective`, and pairwise disjointness + injectivity of all 10 Design X domains across $H \le 46$.
- End-to-end Volatile-only Rust + 15 straight-line ARM64 NEON executable proofs (Charon + Aeneas $\to$ Lean 4.36.0 + `leanchecker` + Z3 5.5.0 direct linked-binary verification + planted Rust/binary negative controls) are staged separately for review.

## Reproduce

Requires **Lean 4.36.0** on `PATH` and **HOL Light 3.2.0** (OCaml 5.2.1) with `hol.sh` on `PATH`. Run from the repository root:

```sh
sh lean/check_suite.sh lean      # Lean 4 proof modules
sh lean/check_suite.sh hol       # HOL Light proof modules
sh lean/check_suite.sh appendix  # Appendix A helper scripts
sh lean/check_suite.sh binomial  # FORS binomial certificates
sh lean/check_suite.sh all       # Full dual-kernel suite
```

`lean/check_suite.sh` defines the build order and checks exit codes, zero warnings, and allowed axioms on every file. The suite uses only Lean's `propext`, `Classical.choice`, `Quot.sound` and HOL Light's `ETA_AX`, `SELECT_AX`, `INFINITY_AX`.

## Related directories

- `Blincs128/`, the Lake project files, and `VerifyKat.lean` are archival; `check_suite.sh` runs the active suite above.
- Companion white-box ARX and verifier-model Lean theorems are linked from [`BLINCS_WHITEBOX.pdf` (v4.0, Option 3 + Design X)](https://devonjonte.github.io/blincs-paper/BLINCS_WHITEBOX.pdf).
