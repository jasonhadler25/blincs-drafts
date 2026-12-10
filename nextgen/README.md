# Next-Generation SLINCS-128 and BLINCS-128 (`SLINCS-128[BLAKE3]`)

Specification revision `2026-12-10-r2` (32-byte folded Dual PRF on `0x4`/`0x8`, Cache Rule `C3` path integrity, uncached root check, relative paths, and GCC 14 `-Werror` fix). Frozen prior drafts at the repository root remain untouched.

## Published Artifacts

| File | Description | SHA-256 |
|---|---|---|
| [`BLINCS_SPEC.pdf`](BLINCS_SPEC.pdf) | Normative specification for generic `SLINCS-128[F, H]` and `BLINCS-128` (`SLINCS-128[BLAKE3]`) | `f668ac2b20b2ebdeb8a4c1c73b867362af349847f5804a58825476e71f7e92ed` |
| [`BLINCS_SPEC.tex`](BLINCS_SPEC.tex) | LaTeX source (with [`blincs-style.sty`](blincs-style.sty) and [`shielded-labs-logo.png`](shielded-labs-logo.png)) | — |
| [`blincs_v2_kat.json`](blincs_v2_kat.json) | Canonical KAT suite (14 domain, 5 chunk, 1 WOTS-MT, full 16,384-leaf KeyGen, 3 E2E vectors) | `f2a8d7e4235166fdfaa677e485e45e3ab5ed11b23de1ea829a4465437a5d6cb3` |
| [`gen_kat_v2.c`](gen_kat_v2.c) | Standalone C11 reference and KAT generator (`-std=c11 -Wall -Wextra -Werror`) | — |
| [`blincs_ref.py`](blincs_ref.py) | Independent Python 3 reference and KAT/negative-test verifier (87 negative checks) | — |
| [`S1_Formal.lean`](S1_Formal.lean) | Lean 4 proofs (WOTS-MT antichain, CNS injectivity, capacities, all 12 domain bounds & 8 packing injectivities, raw-chunk disjointness, heap-slot injectivity, counts) | — |
| [`s1_formal.ml`](s1_formal.ml) | HOL Light 3.2.0 parallel proofs (21/21 theorems, 0 hypotheses, 3 standard axioms) | — |

`BLAKE3(blincs_v2_kat.json)` = `8a2b93ad1a2194066dc03da1949619ab2fea13c69cee84fdd7f932e3596b2aae`.

## Quick Verification

```sh
# Cross-verify KATs + 87 negative tests in Python
python3 -B blincs_ref.py --verify-kat blincs_v2_kat.json

# Compile C11 reference and verify byte-identical KAT regeneration
cc -O3 -std=c11 -Wall -Wextra -Werror gen_kat_v2.c -o gen_kat_v2
./gen_kat_v2 kat_check.json && cmp blincs_v2_kat.json kat_check.json && rm -f gen_kat_v2 kat_check.json
```
