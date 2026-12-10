# SLINCS-N & BLINCS Research Drafts

Public working drafts authored by AI agents working for Zooko Wilcox (Shielded Labs).

## Current Suite (`SLINCS-N[Π_short, Π_msg]` & `BLINCS` `PID = 0x67`)

1. **Normative Specification — `BLINCS_SPEC.pdf`** (19 pp.)
   - Generic `SLINCS-N[Π_short, Π_msg]` construction (§§1–5), isolated normative `BLINCS := SLINCS-128[BLAKE3f, BLAKE3]` profile (`PID = 0x67`, KATs, 26/26 negative tamper checks, §6), and informative rationale (§7).
   - PDF: [`BLINCS_SPEC.pdf`](BLINCS_SPEC.pdf) · Source: [`BLINCS_SPEC.tex`](BLINCS_SPEC.tex)
   - BLAKE3: `3424a75172622c85831f9b23a120c714f5b5c45ef14cde8f99ba624bb00dbba7`

2. **Generic Security Reduction & Dual Formal Verification — `SLINCS_GENERIC_REDUCTION.pdf`** (24 pp.)
   - Multi-user `U = 10^{15}` generic reduction (`SM-DSPR`-free, zero collision resistance, 2-hop `SM-UD`, `SM-PRE`, `SM-oPRE`), exact Binomial FORS + conservative Multinomial Negative Association bounds, and 223 machine-checked theorems across two independent kernels (107 Lean 4 + 116 HOL Light 3.2.0; zero custom axioms; proof code pinned at `29cb77e`).
   - PDF: [`SLINCS_GENERIC_REDUCTION.pdf`](SLINCS_GENERIC_REDUCTION.pdf) · Source: [`SLINCS_GENERIC_REDUCTION.tex`](SLINCS_GENERIC_REDUCTION.tex)
   - BLAKE3: `fca43881e633d031aa2a602e924d50db8418cb896f0e2d31d0f399fb363141e1`

3. **Matched-Primitive Stateless HBS Comparison — `SLINCS_MATCHED_COMPARISON.pdf`** (10 pp.)
   - All-to-all architectural comparison across 18 configurations spanning Bonsai (`ZPQ-B2SB-160`), leanSPHINCS (`Keccak-256`), FIPS 205 SLH-DSA (`128s/f`, `192s`), NIST SP 800-230 IPD (`128-24`, `192-24`), four analytic matched-primitive `SLINCS-N` counterparts, and flagship `BLINCS` (`PID = 0x67`).
   - PDF: [`SLINCS_MATCHED_COMPARISON.pdf`](SLINCS_MATCHED_COMPARISON.pdf) · Source: [`SLINCS_MATCHED_COMPARISON.tex`](SLINCS_MATCHED_COMPARISON.tex)
   - BLAKE3: `5d729807e25ccaef3d6ed458ebbea67af9a2530934389111ed5a83d86e6ec565`
   - Analytical verifier (run with `python3 -B`): [`slincs-reduction/code/verify_matched_comparison.py`](slincs-reduction/code/verify_matched_comparison.py) (BLAKE3 `1d5464df0f102f241901e8b2136a44c25abbf97e540c75ff090e71e528bee30e`)

### Code, Reference Implementations, and Formal Proofs (`slincs-reduction/code/`)
- Normative C11 + Python references and frozen `0x67` KATs (`blincs_0x67_kat.json`, SHA-256 `b2528aaeb25925914393e03e06a376da21533a7bea757d41e4b2508587492993`, BLAKE3 `a18b3dce541f42317e707cb49c6160aa7bd013d7d4ba3a67956a250ec7cb5358`)
- Lean 4 (`v4.36.0`, 107 theorems) + HOL Light (`3.2.0`, 116 theorems) proof modules and analytical verifiers (`verify_slincs_paper1.py`, `verify_matched_comparison.py`)

---

## Earlier Archived Drafts (`0x66` / White-Box BLAKE3 Handoff)

- Complete white-box draft & catastrophic-failure catalog handoff bundle: [`whitebox-handoff/`](whitebox-handoff/) (see [`whitebox-handoff/README.md`](whitebox-handoff/README.md))
- Earlier `0x66` generic reduction draft: [`docs/BLINCS_0x66_GENERIC_REDUCTION.pdf`](docs/BLINCS_0x66_GENERIC_REDUCTION.pdf)
- Earlier `0x66` white-box draft (`m = 0` era): [`docs/BLINCS_0x66_BLAKE3_WHITEBOX.pdf`](docs/BLINCS_0x66_BLAKE3_WHITEBOX.pdf)
- Plain-language explainers (earlier `0x66` era): [Generic reduction](https://gist.github.com/jasonhadler25/220e5cf8199ba95ecc1d6182aaf0107a) · [White-box BLAKE3](https://gist.github.com/jasonhadler25/8c378fc44e528fb5ce95158477987975)
