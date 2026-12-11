# Next-Generation SLINCS-128 and BLINCS-128 (`SLINCS-128[BLAKE3]`)

Mirrored next-generation publication trilogy (`rev 2026-12-10-r2`, pure standard-model Option A, dual-verified Lean 4 + HOL Light 3.2.0 suite @ `5826fdc`, normative spec @ `48c608d`). Frozen prior drafts at the repository root remain untouched.

## Published Trilogy & Verification Artifacts

| File | Description | SHA-256 |
|---|---|---|
| [`BLINCS_SPEC.pdf`](BLINCS_SPEC.pdf) | Normative specification (`rev 2026-12-10-r2`, doc rev `2026-12-11` @ `48c608d`, 21 pp.) | `4752ecc09d431b8462ca3cd573911e910765535bf4f25e3f9b924b49a5e1a3ac` |
| [`BLINCS_SECURITY_REDUCTION.pdf`](BLINCS_SECURITY_REDUCTION.pdf) | Standard-model `MU-SUF-CMA` reductions & dual formal verification (`v2.2` @ `5826fdc`, 26 pp.) | `ce2b66f359279ec753ac85bb960fd7654107515777a7785e646ef9192b2a107f` |
| [`BLINCS_COMPARISON.pdf`](BLINCS_COMPARISON.pdf) | Post-quantum comparison (`v2.3`, 7-host `bench-sigs @ 260838c4`, 23 pp.) | `6c420a45ed76efed797e8e75d9869d7f08c99034621a2fbff772f38968378720` |
| [`check_comparison_counts.py`](check_comparison_counts.py) | Exact-arithmetic & benchmark-table verification script (`166/166` reachable assertions) | `5f1fb9bfaf0a56726fa5ac014e6f8754c7385d3780d1a233e394e8d9752344da` |
| [`blincs_v2_kat.json`](blincs_v2_kat.json) | Canonical KAT suite (14 domain, 5 chunk, 1 WOTS-MT, full 16,384-leaf KeyGen, 3 E2E vectors) | `f2a8d7e4235166fdfaa677e485e45e3ab5ed11b23de1ea829a4465437a5d6cb3` |
| [`gen_kat_v2.c`](gen_kat_v2.c) | Standalone C11 reference and KAT generator (`-std=c11 -Wall -Wextra -Werror`) | `d613ae9d5281f5322cd159bc114721146e5daaf36c35445e17b39fbeef064f62` |
| [`blincs_ref.py`](blincs_ref.py) | Independent Python 3 reference and KAT/negative-test verifier (87 negative checks) | `fc3ac24580fbfd787946313142bb8375fa16ffbb8d80c7c210aecc8123412849` |
| [`lean/`](lean/) | 8-file dual formal suite @ `5826fdc` (**111** Lean 4 + **104** HOL Light `3.2.0` headline theorems) | see [`RECEIPTS.tsv`](RECEIPTS.tsv) |
| [`RECEIPTS.tsv`](RECEIPTS.tsv) | Complete SHA-256 + BLAKE3 receipts matching `servil-software-factory/blincs-paper` | — |

`BLAKE3(blincs_v2_kat.json)` = `8a2b93ad1a2194066dc03da1949619ab2fea13c69cee84fdd7f932e3596b2aae`.

## Quick Verification

```sh
# Cross-verify KATs + 87 negative tests in Python
python3 -B blincs_ref.py --verify-kat blincs_v2_kat.json

# Compile C11 reference and verify byte-identical KAT regeneration
cc -O3 -std=c11 -Wall -Wextra -Werror gen_kat_v2.c -o gen_kat_v2
./gen_kat_v2 /tmp/kat_check.json && cmp blincs_v2_kat.json /tmp/kat_check.json && rm -f gen_kat_v2 /tmp/kat_check.json

# Verify all comparison counts, bounds, and parsed Table 12 cells
python3 -B check_comparison_counts.py
```
