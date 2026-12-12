# SLINCS-128 / BLINCS: Lean 4 and HOL Light

This directory contains the proofs behind **M1–M32** in [`BLINCS_SECURITY_REDUCTION.pdf`](../BLINCS_SECURITY_REDUCTION.pdf), for suite revision `2026-12-10-r2`. The PDF pins the source commit. Start with the statements of the two byte-game bounds:

* Lean: [`SlincsV2Capped.lean`](SlincsV2Capped.lean), `SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma`.
* HOL Light: [`slincs_v2_packed.ml`](slincs_v2_packed.ml), `SLINCS128_PACKED_CAPPED_MU_SUF_CMA`, and [`slincs_v2_early.ml`](slincs_v2_early.ml), `SLINCS128_EARLY_CAPPED_MU_SUF_CMA`.

Both take arbitrary keyed short-input and message primitives. The scheme uses the packed counters, Dual PRF halves, fixed-sum four-slice CNS map, `[8,8,14]` tree, 48-byte verifying key and 6,656-byte signature. The left side is a fresh **message/signature pair**, not necessarily a new message. The right side has the seed term, two unconditional PRF gaps, and seven reductions under the same good-seed law: indexed TCR, three UD gaps, ITSR, opening PRE and WOTS PRE. Each distinguishing gap takes its absolute value **after** averaging over the private strategy coins.

## Reproduce the checks

From the repository root, with `lean` (v4.36.0) on `PATH`:

```sh
sh lean/check_suite.sh lean
```

With HOL Light 3.2.0 (tested on OCaml 5.2.1) and its `hol.sh` on `PATH`:

```sh
sh lean/check_suite.sh hol        # integrated suite, including Library/transc.ml last
sh lean/check_suite.sh appendix   # separate HOL session
sh lean/check_suite.sh binomial   # separate HOL session; the slow exact certificates
```

`sh lean/check_suite.sh all` runs all four. The script is the build order. It creates a fresh temporary Lean module path, promotes warnings to errors, checks the output of every `#print axioms`, and rejects failed HOL loads even if the interactive toplevel exits successfully. The HOL scripts check empty hypotheses and the exact axiom set `ETA_AX`, `SELECT_AX`, `INFINITY_AX`. [`slincs_v2_audit.ml`](slincs_v2_audit.ml) also checks that the 147 new headline statements have no free term variables. To examine a conclusion interactively, run `hol.sh` in this directory and `#use` the files in the order listed in `check_suite.sh`. No Mathlib, evaluator shortcuts or added axioms are required. The older `Blincs128/`, Lake project and `VerifyKat.lean` are archival, not the build for these proofs.

## Audit inventory

Entries count selected theorem checks, not source lines or independent security claims. Lean allows only subsets of `propext`, `Classical.choice`, `Quot.sound`. The two developments are independent, not translations checked against a common formal semantics.

| Lean module | HOL module(s) | Lean | HOL | What to inspect |
|---|---|---:|---:|---|
| `S1_Formal` | `s1_formal` | 29 | 25 | CNS ranking and unranking, antichain, counters, heap and dimensions |
| `SlincsV2Fors` | `slincs_v2_fors` | 18 | 20 | Exact single-user binomial bounds, six certificates, setup margins |
| `SlincsV2Reduction` | `slincs_v2_reduction` | 12 | 12 | Comparative four-game DSPR algebra and section codecs |
| `SlincsV2EndToEnd` | `slincs_v2_end_to_end` | 52 | 47 | Tree and suffix extraction, honest signatures, adaptive runs, lazy/full equivalence, nine wrappers and counting bound |
| `SlincsV2Prob` | `slincs_v2_prob` | 39 | 38 | Weighted products, 16 marginals, NA, CNS specialization, collision bounds and structural costs |
| `SlincsV2MuNa` | `slincs_v2_mu_na` | 9 | 10 | Worst-user occupancy, coverage, truncated moment, spill and conditional side information |
| `SlincsV2Log`, `SlincsV2Registration` | `slincs_v2_log`, `slincs_v2_registration` | 13 | 19 | Indexed witnesses, causal blind registration, public second phase |
| `SlincsV2Views` | `slincs_v2_views` | 10 | 11 | Joint views and resampling private UD inputs at adaptive cuts |
| `SlincsV2Sampling` | `slincs_v2_sampling` | 11 | 11 | Coordinate tables, adaptive RF cache, uniform split and seed transport |
| `SlincsV2Targets` | `slincs_v2_targets` | 8 | 14 | Indexed preimages, challenge books, masking and independent starts |
| `SlincsV2Capped`, `SlincsV2Wire` | `slincs_v2_capped`, `slincs_v2_packed`, `slincs_v2_unique`, `slincs_v2_early` | 20 | 44 | Packed games, conditional bounds, budgets, byte round trips, register uniqueness and setup |
| **13 Lean and 15 HOL proof files** | | **221** | **251** | **32 results indexed in the paper** |

## Interpreting the theorems

* Lean uses finite natural weights and interactive trees with early termination. Divide `capped_byte_bound` by `T*G*D`: `T` is total mass, `G` is good mass (proved positive), `D` the birthday or triple-bound denominator. `Player U M n per` enforces total and per-user caps on every branch. The final message type covers all byte lists shorter than 2⁶⁴ bytes.
* HOL uses finite real PMFs and state machines over a finite permitted message list. The early-stopping theorem pads with a different message while respecting remaining budgets and preserving strong freshness. The abstract messages may be instantiated with the same bounded byte strings. In both models use `per = 10^9`, `n` (or `q`) at most `U*per`, and `1 ≤ U ≤ 10^15` for the design envelope.
* The uniform grids are mathematical distributions, not allocated arrays. The UD observable includes the collision test. The diagonal coupling is replaced by separate reduction and challenger draws, even though a cut may depend on earlier layers. TCR registration reads completed rows in 21 rounds in Lean; HOL reconstructs the next request from the already issued prefix. These constructions prove access properties, **not** the running time of evaluating the proof definitions. Time and storage of an efficient memoized realization remain paper arguments.
* `SLINCS_FORS_MU_NA_SIDE` proves the real log-MGF bound. `fors_mu_na_side` gives the integer geometric tangent bound with base `(R+1)/R` and threshold `T ≥ R`. Both start with multinomial occupancies, not a random-oracle adversary. [`check_fors_bounds.py`](../check_fors_bounds.py) checks the table rounding separately using integer enclosures; it is not a kernel certificate. The six single-user rational floors **are** checked in both kernels.
* The reductions do not prove the security of the primitive games. BLAKE3 code, implementation refinement, timing, quantum execution, the adaptive ideal-hash occupancy coupling and the complete sibling reductions are outside the machine-checked statements.
