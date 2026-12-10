# Next-Generation SLINCS-128 and BLINCS-128 (`SLINCS-128[BLAKE3]`)

Specification revision `2026-12-10-r1`. Frozen prior drafts at the repository root remain untouched.

## Published Artifacts

| File | Description | SHA-256 |
|---|---|---|
| [`BLINCS_SPEC.pdf`](BLINCS_SPEC.pdf) | Normative specification for generic `SLINCS-128[F, H]` and `BLINCS-128` (`SLINCS-128[BLAKE3]`) | `fe4415948b021cf37920b3b5dc876cd69d1b7309dc4af75a2ef35ffa33ca2b25` |
| [`BLINCS_SPEC.tex`](BLINCS_SPEC.tex) | LaTeX source (with [`blincs-style.sty`](blincs-style.sty) and [`shielded-labs-logo.png`](shielded-labs-logo.png)) | — |
| [`blincs_v2_kat.json`](blincs_v2_kat.json) | Canonical KAT suite (14 domain, 5 chunk, 1 WOTS-MT, full 16,384-leaf KeyGen, 3 E2E vectors) | `e08ad9e2f9b5e0c16fc7be8cc1cdf31768f26754747e12dafba59b738ac1d061` |
| [`gen_kat_v2.c`](gen_kat_v2.c) | Standalone C11 reference and KAT generator (`-std=c11 -Wall -Wextra -Werror`) | — |
| [`blincs_ref.py`](blincs_ref.py) | Independent Python 3 reference and KAT/negative-test verifier (87 negative checks) | — |
| [`S1_Formal.lean`](S1_Formal.lean) | Lean 4 proofs (WOTS-MT antichain, CNS injectivity, capacities, all 12 domain bounds & 8 packing injectivities, raw-chunk disjointness, heap-slot injectivity, counts) | — |
| [`s1_formal.ml`](s1_formal.ml) | HOL Light 3.2.0 parallel proofs (21/21 theorems, 0 hypotheses, 3 standard axioms) | — |

`BLAKE3(blincs_v2_kat.json)` = `8f7ee0c352dea442f975574ad542a70b20b9e66a093c0592e05b0b65650f4e1f`.

## Quick Verification

```sh
# Cross-verify KATs + 87 negative tests in Python
python3 -B blincs_ref.py --verify-kat blincs_v2_kat.json

# Compile C11 reference and verify byte-identical KAT regeneration
cc -O3 -std=c11 -Wall -Wextra -Werror gen_kat_v2.c -o gen_kat_v2
./gen_kat_v2 /tmp/kat_check.json && cmp blincs_v2_kat.json /tmp/kat_check.json
```
