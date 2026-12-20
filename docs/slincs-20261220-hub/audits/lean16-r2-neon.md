### Round-2 Lean 4.36.0 Proof-Kernel Audit (`vnext-general/`, manifest `b4bd105c008a82d0...`)

#### 1. Zero Tautologies, Circularity, or Hidden Hypotheses
- **`proof/BinaryDualParity.lean`**:
  - Little-endian bit/byte layout is explicitly documented and matches `foldPrefixBit` (`8 * byteIdx + bitIdx`, `p0` in bytes `0..n-1`, `q0` in `n..2n-1`).
  - Scope of `pack2_universal_pq_kernel_iff` (exact kernel `{(0,0), (allOnes, allOnes)}` of the unfolded `(p0, q0)` pair for any `N` with `gcd(31, N) = 1`, verbatim equal to `blk[0..31]` at `N=128`) vs. the folded prefix at `N ∈ {144, 160}` is accurately stated.
  - `pack2_{128,144,160}_single_child_activates_prefix` prove genuine, non-trivial bit-chasing single-child zero-nullity on the actual modulo-`P` XOR-folded `foldPrefix` for `(n, P) ∈ {(16,32), (18,28), (20,24)}`.
  - `binFold_pack2_univ_collision_extract` concretely instantiates `binFold_pack2_collision_extract` on `pack2_univ`.
- **`proof/ProfileAndRootBinding.lean`**:
  - `packProfileHeader` / `boundTweakInt` are concrete 21-bit / 79-bit integer bit-packings with `packProfileHeader_lt`, `packProfileHeader_injective`, `boundTweakInt_injective`, and `canonical_profiles_packed_tweaks_disjoint` (`prof_H30 ≠ prof_H31`).
  - `unbound_cross_profile_wots_forges_every_higher_cut` and `unbound_hmsg_breaks_exclusive_ownership` are constructive, non-tautological attacks (deterministic chain advancement for `d ≥ d1`; 1-call alternate-key construction for any `seed2 ≠ pk1.seed`).
  - `bound_hmsg_eo_oracle_count_bound` proves a genuine finite-oracle counting bound (`≤ q * K * M^(q-1)` out of `M^q` uniform digest tuples in `allFinTuples M q`) by induction on `pks`, cleanly parameterized by the per-`(seed, root)` preimage cap `K`.
  - `keyed_0x1_block_fit_vs_unkeyed_overflow` explicitly separates keyed (`32 + n ≤ 64`) from unkeyed (`32 + 2n > 64` at `n ∈ {18, 20}`).
- **`proof/SetupBarrierAndTwoParam.lean`**:
  - Part A (`two_choice_majority_pigeonhole`, `odd_domain_strict_zero_query_bias`, `imbalanced_zero_query_nonuniform_advantage`) is honestly scoped as elementary finite majority/advice counting.
  - Part B (`direct_lazy_tcr_misses_unregistered_slot`) proves via `Nodup` pigeonhole on `List.finRange (U * C_pub)` that any registration list `reg` of length `≤ U * C_top + Q_s * C_sign < U * C_pub` misses a valid slot `t*` at every index `i < reg.length`.
  - Part C (`omega_capped_matching_outputs_le_omega`, `two_param_omega_smtcr_oracle_count_bound`) takes the explicit `ω`-capped tweak multiplicity hypothesis `∀ t, (targets.filter (fun p => p.1 == t)).length ≤ ω` (no hidden seed-injectivity assumption) and proves the finite random-oracle counting bound `≤ q * ω * M^(q-1)` out of `M^q` tuples, independent of `targets.length` and `0` at `q = 0`.
  - *Minor non-blocking docstring nit:* the module header bullet 5 mentions a corollary name `two_param_omega_independent_of_p_zero_at_q0` that is not declared separately (its content is already immediate from `two_param_omega_smtcr_oracle_count_bound`).
- **`proof/VNextMaster.lean`**: cleanly composes the upgraded theorems into `vnext_option1B_universal_pack`, `vnext_profile_and_root_binding`, and `vnext_setup_barrier_and_two_param`.

#### 2. Axiom Hygiene (`tmp/axioms16.txt`)
- All **140/140** `#print axioms` reports across all **16** modules match `final16-r2-clean.log` (`CLEAN_REPLAY_OK`, manifest `b4bd105c008a82d0...`).
- Every report depends exclusively on subsets of `{propext, Classical.choice, Quot.sound}` (or zero axioms). Zero `sorryAx`, zero `Lean.ofReduceBool` / `Lean.trustCompiler`, zero custom axioms.

#### 3. Kernel Refutations (`check.py` & `final16-r2-clean.log`)
- All **47/47** negative controls are rejected and all **21/21** kernel refutations compile and pass `check_axioms`.
- The new refutations for the upgraded modules are genuine, non-trivial soundness/sharpness checks:
  - `refute-opt1b-plain-p0-injective` (plain `p0` bypass at `N=144`),
  - `refute-unbound-eo-holds` (EO failure without `PK.root` in `H_msg`),
  - `refute-bound-eo-zero-hits` (non-vacuity of `anyBoundKeyVerifies`),
  - `refute-profile-header-drop-h0` (injectivity failure on `prof_H30 ≠ prof_H31` when `h0` is dropped),
  - `refute-even-list-strict-majority` (balanced even-length counterexample `[true, false]`),
  - `refute-two-param-omega2-cap-1q` (sharpness of the `ω` factor at `ω = 2, q = 1`: hit count `2 > 1`),
  - `refute-two-param-zero-hits-q1` (non-vacuity of `anyQueryHitsTarget` at `q = 1`).

**Verdict: Yes**
