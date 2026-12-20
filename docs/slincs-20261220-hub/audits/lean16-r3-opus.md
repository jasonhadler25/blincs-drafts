# Round-3 Referee Report: SLINCS vNext Modules 14–16, `VNextMaster`, `check.py`

I reviewed the attached artifacts by reading them. I re-ran nothing. Every claim below about compile and replay behavior comes from the attached log.

## (1) Soundness, non-vacuity, scope honesty, docstring/type consistency

**`ProfileAndRootBinding.lean` (Module 15): sound.**
- **Packing and injectivity:**
  - `packProfileHeader` is a mixed-radix packing with radices 4·4·32·32·32·4 = 2^21.
  - `packProfileHeader_lt` and `packProfileHeader_injective` are correct and non-vacuous. The control `profile-header-bad-20b` confirms the `2^21` bound is tight.
  - `profileSeedInput_injective` is correct.
- **`bound_hmsg_eo_oracle_count_bound`:**
  - The induction is correct, giving `q·K·M^(q-1)`.
  - `refute-bound-eo-needs-hbal` shows `hbal` is load-bearing.
  - `refute-bound-eo-zero-hits` shows the bound cannot collapse to `0`.
  - The non-adaptive scope is stated.
- **Renamed chain lemma:** `unbound_chain_advancement_lemma` is now named honestly.
- **Non-blocking note:** `_hpks_nodup` is never used by the proof. Distinctness only justifies the independence model built into `allFinTuples`; Lean does not enforce that link. The docstring wording ("so the bound inputs … receive independent uniform digests") reads as if Lean enforces it. It should say "modeling precondition (not used in the counting proof)".
- **Non-blocking note:** the 35-byte, 3-byte and counter-untouched claims are constants and prose (`profileDeriveBlockBytes := 3 + 32`). No byte serialization is modeled. This is acceptable as labeled, but it is arithmetic, not a BLAKE3 model.

**`SetupBarrierAndTwoParam.lean` (Module 16): sound.**
- **Majority lemmas (Part A):** correct, with honest scope.
- **Barrier lemma (Part B):** `direct_lazy_tcr_misses_unregistered_slot` is a correct pigeonhole.
- **Barrier docstring overreach (non-blocking):** the docstring says "for ANY direct index-returning SM-TCR reduction". No reduction or forger is modeled. Lean only proves that an unregistered slot exists.
- **`omega_capped_matching_outputs_le_omega` and `two_param_omega_smtcr_oracle_count_bound`:**
  - Both are correct and give `q·ω·M^(q-1)`, with no dependence on `p`.
  - `refute-two-param-omega2-cap-1q` shows `ω` is tight and cannot be replaced by `ω-1`.
  - `refute-two-param-zero-hits-q1` shows the bound is positive.
  - Using explicit `(Tweak × Input)` query pairs is a correct upgrade.
- **Non-blocking note:** as in Module 15, `_hq_nodup` and `_hq_fresh` are unused by the proof. They are modeling preconditions only. A query equal to a target input, or a repeated query, would break the independence model, and Lean does not detect this. The docstring should state this explicitly.
- **Non-blocking note:** `two_param_omega_independent_of_p_zero_at_q0` is trivially true. `allFinTuples M 0 = [[]]` and `anyQueryHitsTarget _ [] _ = false`, so `hcap` does no work. It is not false, but it should be labeled a degenerate sanity corollary rather than an independence result.

**`VNextMaster.lean`: consistent.**
- The module list (15 + 1) matches the imports.
- `vnext_profile_and_root_binding` has 4 top-level conjuncts, which match the docstring items (1)–(4).
- `vnext_setup_barrier_and_two_param` matches its docstring: majority, barrier, `(q-bound, q=0)`.
- The axiom set for `vnext_profile_and_root_binding` (no `Classical.choice`) agrees with its dependencies.

**`BinaryDualParity.lean`:** no new issues. The scope note about the `(p0, q0)` kernel versus the folded prefix is honest.

## (2) Axioms

- The log shows 16 modules and 141 reports, which match the per-module counts.
- Every report is a subset of `{propext, Classical.choice, Quot.sound}`. There is no `sorryAx` and no custom axiom.
- The replay is fail-closed:
  - `check_axioms` compares parsed reports against the `#print axioms` directives in order.
  - A header-count cross-check catches unparsed reports.
  - `warningAsError=true` also rejects `sorry`.

**Result: PASS.**

## (3) Controls and refutations

- **Module 14–16 controls are genuine.**
  - `profile-header-bad-20b`, `profile-drop-h0-pack`, `bound-eo-zero-hits`, `bl12-claim-strict-even`, `two-param-bad-omega-minus1` and `two-param-zero-hits` all mutate to false statements.
  - Each one is either backed by a kernel refutation or is evidently false.
- **All 22 refutations are genuine.** Each is a real `¬Mutant` proof built from concrete counterexamples and checked under the strict axiom filter, with no tautologies.
- **Three legacy controls are rejected only by tactic brittleness.** None has a paired kernel refutation showing the mutant is false:

  | Control | Rejection | Concern |
  |---|---|---|
  | `colat-rawmsg-vacuous` | "Insufficient number of fields … `True.intro`" | The mutated goal reduced to `True`. The mutant is likely provable, so this is a proof-script artifact, not a semantic rejection. |
  | `wrong-owf-dc0` | "Invalid rewrite argument" | Fails because the rewrite target became `True`. Falsity is not demonstrated. |
  | `bad-anchor-dc` | "`simp` made no progress" | A tactic-lint-class failure. Falsity is not demonstrated. |

  These conflict with the requirement of "no syntax/lint tricks".
- **The `check.py` docstring is stale.** It says "48 strict semantic controls + 20 kernel refutations", but the code and log show 47 and 22.

## Blockers

These are not soundness bugs. The proofs and axioms are clean. The blockers are artifact-integrity defects that fall directly under checks (1) and (3):

1. **Stale `check.py` docstring:** "48 … 20" contradicts the actual 47/22.
2. **Non-genuine legacy controls:** `colat-rawmsg-vacuous`, `wrong-owf-dc0` and `bad-anchor-dc` need either a paired `¬Mutant` kernel refutation each, or reclassification or removal as brittleness checks.

**Recommended before archive (non-blocking):**
- Label `_hq_nodup`, `_hq_fresh` and `_hpks_nodup` as unused modeling preconditions.
- Label the `q=0` corollary as degenerate.
- Soften the "ANY reduction" wording in the barrier docstring.

Verdict: No. Blockers: (a) `check.py` docstring says 48 controls / 20 refutations, but there are 47 / 22; (b) controls `colat-rawmsg-vacuous`, `wrong-owf-dc0` and `bad-anchor-dc` are rejected only by tactic brittleness and need paired kernel refutations or removal. Modules 14–16, `VNextMaster` and all 141 axiom reports are otherwise sound and clean.
