# BLINCS (`SLINCS-128[BLAKE3]`)

*Zooko Wilcox (Shielded Labs) with extensive use of AI*

**BLINCS** is a stateless hash-based signature scheme built from keyed BLAKE3. Its verifying key is **48 bytes** and its signature is **6,656 bytes**. The signing budget is **one billion signatures per key**, counted across all copies and replicas. The signer cannot enforce that budget by itself.

The wire and algorithm revision is `2026-12-10-r2`. The new proofs and documentation do not change the suite, the reference implementations or the [test vectors](blincs_v2_kat.json).

## Papers

| Document | What to look for |
| --- | --- |
| [BLINCS Specification](BLINCS_SPEC.pdf) · [LaTeX](BLINCS_SPEC.tex) · [pinned PDF](https://github.com/servil-software-factory/blincs-paper/blob/1490aa15ebf40d29d5350067c2c9421554eb5f4a/BLINCS_SPEC.pdf) | **Normative**, 21 pages. Document revision `2026-12-11-r3`. Key generation, hedged signing, streaming verification, cache validation, operational requirements and known-answer tests. |
| [Design Rationale and Scope](SLINCS_DESIGN_AND_MOTIVATION.pdf) · [LaTeX](SLINCS_DESIGN_AND_MOTIVATION.tex) | 13 pages. How BLAKE3, signature research, implementation constraints and white-box analysis shaped the design. Includes wider profiles and twelve non-goals. |
| [Standard-Model Security Reductions and Dual Formal Verification](BLINCS_SECURITY_REDUCTION.pdf) · [LaTeX](BLINCS_SECURITY_REDUCTION.tex) | **v2.5**, 26 pages. Strong unforgeability for up to $10^{15}$ users, nine reductions, FORS occupancy and an index of 32 results checked independently in Lean 4 and HOL Light. |
| [BLINCS in Context: Post-Quantum Signature Trade-Offs](BLINCS_COMPARISON.pdf) · [LaTeX](BLINCS_COMPARISON.tex) | **v2.6**, 21 pages. Comparisons with SLH-DSA, SP 800-230, Bonsai, leanSPHINCS, HSS/LMS, FAEST, ML-DSA and FN-DSA. Includes seven-host measurements (`bench-sigs` at `260838c4`, dataset `2026-12-10-blincs-128`), embedded models and binary-field circuit costs. |

The papers use [blincs-style.sty](blincs-style.sty) and [the Shielded Labs logo](shielded-labs-logo.png). The companion [white-box study](https://github.com/devonjonte/blincs-paper/blob/e51e378/BLINCS_WHITEBOX.pdf) by Devon Jonte (v2.2, Study V9) analyzes the concrete primitive and reversible-circuit costs.

## Scheme at a glance

- A 64-byte keypair seed consists of `sk_seed || P`. The verifying key is `P || root`, with a 256-bit public seed and a 128-bit root.
- Twelve structured domains use one compression block per call. All outputs stay within the first 32 folded bytes of each output block. Dual PRF splits a 32-byte result into two 16-byte secrets. Only `H_SALT` and `H_MSG` process the raw message.
- The `[8,8,14]` hypertree authenticates a FORS forest of 16 trees of height 11. `QuadFold` combines four nodes at a time. `WOTS-MT` uses $w=5$, $L=64$ and a fixed verifier sum $S=89$; four-slice combinatorial unranking gives bucket counts `(23,14,12,9,6)` without lookup tables or retries.

| BLAKE3 compressions, 0–64 byte messages | Calls |
| --- | ---: |
| KeyGen | 5,079,039 |
| Sign, uncached | 5,319,672 |
| Sign, full 512 KiB cache, before the mandatory C3 check | 240,832 |
| Verify | 560 |

The top-layer cache is optional and rebuildable. Pre-release `VerifyCore` adds 557 calls and satisfies C3. See the specification for smaller caches, the standalone C3 path check and variable-length messages.

## What the proofs establish

The [proof guide](lean/README.md) gives the build order and trust boundary for the [pinned sources at `7532a57`](https://github.com/servil-software-factory/blincs-paper/tree/7532a57fda904a043bc89aeafcef0cafe9965acd/lean). Table 9 of the security paper links to the declarations. The audits cover **221 Lean 4** statements in 13 proof files and **251 HOL Light** statements in 15 proof files. These are audit counts, not separate security claims.

For SLINCS-128, both kernels start from a classical adaptive byte game for multi-user strong unforgeability (`MU-SUF-CMA`). A forgery may be a new signature on an old message. The bounds account for strategy coins, cached random functions, independent challenge inputs, packed counters, concrete CNS and wire encodings, seed multiplicities and indexed collision and preimage witnesses. They charge two unconditional PRF gaps and a seed term, then use one common good-seed distribution for target collisions, three undetectability gaps, subset resilience, opening preimages and chain preimages.

[BDHMS24](https://eprint.iacr.org/2024/910) proves single-key EUF-CMA for SPHINCS+ in EasyCrypt. Its FORS proof already uses an opening-preimage game and reduces it further to a decisional term plus three times a target-collision term. SLINCS retains a multi-key form of the opening game directly. The security goals and assumptions differ; the three versus fourteen Winternitz hybrid steps do not by themselves order the schemes' security.

The kernels also check six single-user rational FORS bounds and prove negative association for multinomial counts. At $10^9$, $10^{10}$ and $10^{11}$ signatures per key, the worst-user occupancy margins across $10^{15}$ keys are **133.21, 112.38 and 69.65 bits** under idealized classical hashing. At $10^{11}$ signatures the single-user numerical value is 70.25 bits; the rational certificate implies a conservative floor above 69.64 bits. These are coverage calculations, not whole-scheme security levels. The adaptive ideal-hash coupling and simulator resource accounting are paper arguments. Neither kernel proves BLAKE3 security, implementation equivalence, quantum execution or the full wider-profile reductions.

## Reproduce the checks

From this directory, with Python 3 (assertions enabled) and a C11 compiler:

```sh
(
  set -eu
  python3 -B blincs_ref.py --verify-kat blincs_v2_kat.json
  python3 -B check_fors_bounds.py
  python3 -B check_comparison_counts.py

  mkdir -p "$HOME/tmp"
  work=$(mktemp -d "$HOME/tmp/blincs-kat.XXXXXXXX")
  trap 'rm -rf "$work"' EXIT
  cc -O3 -std=c11 -Wall -Wextra -Werror gen_kat_v2.c -o "$work/gen_kat_v2"
  "$work/gen_kat_v2" "$work/check.json"
  cmp blincs_v2_kat.json "$work/check.json"
)
```

The [Python reference](blincs_ref.py) checks 14 domain vectors, five chunk-boundary vectors, one WOTS-MT vector, three end-to-end signatures and 87 negative tests. The [C generator](gen_kat_v2.c) reproduces the JSON byte for byte. [Integer enclosures](check_fors_bounds.py) check all nine single-user/worst-user pairs outside the kernels. The [comparison checker](check_comparison_counts.py) includes 175 assertions and checks the 72 displayed benchmark medians in Table 12 against the dataset arrays.

With Lean 4.36.0 and HOL Light 3.2.0 (`lean` and `hol.sh` on `PATH`):

```sh
sh lean/check_suite.sh all
```

[RECEIPTS.tsv](RECEIPTS.tsv) records byte lengths, SHA-256 and BLAKE3 for all other tracked files in the [primary repository](https://github.com/servil-software-factory/blincs-paper), including its archival material.

## License

Multi-licensed under your choice of [MIT](LICENSE-MIT), [Apache-2.0](LICENSE-APACHE), [TGPPL-1.0](LICENSE-TGPPL), or [BOSL-1.0](LICENSE-BOSL.txt).
