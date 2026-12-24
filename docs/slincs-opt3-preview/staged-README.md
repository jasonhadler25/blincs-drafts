# BLINCS

*Zooko Wilcox (Shielded Labs) with extensive use of AI*

**SLINCS** is a framework for stateless post-quantum signatures; **BLINCS** instantiates it with unmodified stock keyed BLAKE3 (24-byte verifying keys / 39-char Base32, single binary FORS $F_2(11 \times 2^{12})$ + `Fold11`, 21-call `QuadFold64`, 3-call `Hedged-1-NMAC`, and a unified verifier serving both **Volatile** `[10,10,14]` — 5,972 B signatures, 515 compressions to verify, 1.14 B budget — and **Persistent** `[18,13]` — 4,900 B signatures, 402 compressions to verify, 1.61 B budget, plus custom `shape4` up to $H \le 46$ / 52.8 T signatures). The black-box `MU-EUF-CMA` reduction (`v2.5` baseline) is checked in Lean 4 and HOL Light, with BLINCS wire/tweak/Fold11 invariants and Volatile-only Rust+NEON executable proofs checked in Lean 4.36.0 + `leanchecker` + Z3. See the [BLINCS web portal](https://servil-software-factory.github.io/blincs-paper/) and [the Rust implementation](https://github.com/servil-software-factory/blincs).

## Supported Set of Documents

- [Design Rationale and Scope](SLINCS_DESIGN_AND_MOTIVATION.pdf) · [LaTeX](SLINCS_DESIGN_AND_MOTIVATION.tex)
- [BLINCS Specification](BLINCS_SPEC.pdf) · [LaTeX](BLINCS_SPEC.tex) · [KATs](blincs_v2_kat.json)
- [SLINCS: Stateless Digital Signatures from Symmetric Primitives](BLINCS_SECURITY_REDUCTION.pdf) · [LaTeX](BLINCS_SECURITY_REDUCTION.tex) · [Lean 4 & HOL Light proofs](lean/README.md)
- [BLINCS in Context: Post-Quantum Signature Trade-Offs](BLINCS_COMPARISON.pdf) · [LaTeX](BLINCS_COMPARISON.tex)
- [BLINCS White-Box Cryptanalysis (v4.0, 15-row invocation map)](https://github.com/devonjonte/blincs-paper/blob/a7db86b4/BLINCS_WHITEBOX.pdf) · [Primitive Headroom Chart](https://servil-software-factory.github.io/blincs-paper/margins.html) · [15-Family SLINCS Sufficiency](https://devonjonte.github.io/blincs-paper/slincs-sufficiency.html)
- [A Three-Rule Interface for Symmetric Cryptography](https://devonjonte.github.io/blincs-paper/THREE_RULE_SYMMETRIC_INTERFACE.pdf)

## Reproduce the checks

From this directory, with Python 3, a C11 compiler, Lean 4.36.0, and HOL Light 3.2.0 (`lean` and `hol.sh` on `PATH`):

```sh
(
  set -eu
  python3 -B blincs_ref.py --verify-kat blincs_v2_kat.json
  python3 -B check_fors_bounds.py
  python3 -B check_comparison_counts.py
  sh lean/check_suite.sh all
)
```

[RECEIPTS.tsv](RECEIPTS.tsv) records byte lengths, SHA-256, and BLAKE3 digests for all other tracked files.

## License

Multi-licensed under your choice of [MIT](LICENSE-MIT), [Apache-2.0](LICENSE-APACHE), [TGPPL-1.0](LICENSE-TGPPL), or [BOSL-1.0](LICENSE-BOSL.txt).
