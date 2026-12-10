import Blincs128.InteractiveGames
import Blincs128.Fors0x67
import Blincs128.StatefulReduction
import Blincs128.VerifiedSoftware

-- =============================================================================
-- COMPLETE AXIOM AUDIT FOR SLINCS-N[Pi_short, Pi_msg] & BLINCS (Lean 4 v4.36.0)
-- Audits InteractiveGames, Fors0x67, StatefulReduction, and VerifiedSoftware.
-- Expected: ONLY standard Lean axioms (propext, Quot.sound, Classical.choice)
-- or zero axioms. ZERO sorryAx, ZERO ofReduceBool, ZERO custom axioms!
-- =============================================================================

-- Module 1: Blincs128.InteractiveGames (Probability Algebra, SM-DSPR, WOTS+, BadCol, addr_8)
#print axioms Blincs128.InteractiveGames.count_mono
#print axioms Blincs128.InteractiveGames.count_or_le_add
#print axioms Blincs128.InteractiveGames.count_partition_bool
#print axioms Blincs128.InteractiveGames.count_compl
#print axioms Blincs128.InteractiveGames.natDist_triangle
#print axioms Blincs128.InteractiveGames.natDist_telescope
#print axioms Blincs128.InteractiveGames.count_le_of_inj
#print axioms Blincs128.InteractiveGames.spWitness_spec
#print axioms Blincs128.InteractiveGames.four_game_fiber_bound
#print axioms Blincs128.InteractiveGames.four_game_partition
#print axioms Blincs128.InteractiveGames.four_game_dspr_exact_identity
#print axioms Blincs128.InteractiveGames.four_game_bh19_factor3_bound
#print axioms Blincs128.InteractiveGames.dspr_factor3_sharp_counterexample
#print axioms Blincs128.InteractiveGames.four_game_interactive_random_oracle_lift
#print axioms Blincs128.InteractiveGames.wotsChecksum_le_max
#print axioms Blincs128.InteractiveGames.wots16_top_csum_digit_le_1
#print axioms Blincs128.InteractiveGames.wots8_top_csum_digit_le_4
#print axioms Blincs128.InteractiveGames.wots4_top_csum_digit_le_3
#print axioms Blincs128.InteractiveGames.wotsChecksum_strict_drop
#print axioms Blincs128.InteractiveGames.exists_digit_lt_of_lt
#print axioms Blincs128.InteractiveGames.exists_highest_forged_layer
#print axioms Blincs128.InteractiveGames.badCol_hybrid_telescope
#print axioms Blincs128.InteractiveGames.chainIter_add
#print axioms Blincs128.InteractiveGames.chain_suffix_first_collision
#print axioms Blincs128.InteractiveGames.wots_chain_suffix_badcol_or_pre
#print axioms Blincs128.InteractiveGames.wots_chain_w2_direct_pre
#print axioms Blincs128.InteractiveGames.wots_equal_digit_suffix_badcol
#print axioms Blincs128.InteractiveGames.layer_chunk_collision
#print axioms Blincs128.InteractiveGames.shared_sm_ud_w16
#print axioms Blincs128.InteractiveGames.shared_sm_ud_w8
#print axioms Blincs128.InteractiveGames.shared_sm_ud_w4
#print axioms Blincs128.InteractiveGames.shared_sm_ud_w2
#print axioms Blincs128.InteractiveGames.multiLayerFold_honest_tcr
#print axioms Blincs128.InteractiveGames.blincs_0x67_suf_cma_game_composition
#print axioms Blincs128.InteractiveGames.heapId_root_eq_one
#print axioms Blincs128.InteractiveGames.heapId_lt_pow
#print axioms Blincs128.InteractiveGames.heapId_injective
#print axioms Blincs128.InteractiveGames.addr64Tag_packSimple
#print axioms Blincs128.InteractiveGames.packSimple64_injective
#print axioms Blincs128.InteractiveGames.addr64Tag_packFors
#print axioms Blincs128.InteractiveGames.addr64Tag_packWots
#print axioms Blincs128.InteractiveGames.addr64Tag_packWotsOtk
#print axioms Blincs128.InteractiveGames.addr64Tag_packHtNode
#print axioms Blincs128.InteractiveGames.addr64_disjoint_of_tag_ne
#print axioms Blincs128.InteractiveGames.packFors64_injective
#print axioms Blincs128.InteractiveGames.packWots64_injective
#print axioms Blincs128.InteractiveGames.packWotsOtk64_injective
#print axioms Blincs128.InteractiveGames.packHtNode64_injective
#print axioms Blincs128.InteractiveGames.packWots64_step_zero_carry
#print axioms Blincs128.InteractiveGames.packFors64_idx_zero_carry
#print axioms Blincs128.InteractiveGames.packWotsOtk64_grp_zero_carry
#print axioms Blincs128.InteractiveGames.merkle_auth_path_collision
#print axioms Blincs128.InteractiveGames.merkle_equal_leaf_diff_path_collision
#print axioms Blincs128.InteractiveGames.binFoldLayer_collision
#print axioms Blincs128.InteractiveGames.binFoldLift_honest_tcr
#print axioms Blincs128.InteractiveGames.slincs_three_levels_spec

-- Module 2: Blincs128.Fors0x67 (Exact Finite Binomial FORS Soundness & Certificates)
#print axioms Blincs128.Fors0x67.exactBinom_le_series_ub
#print axioms Blincs128.Fors0x67.bernoulli_pow_sub_le
#print axioms Blincs128.Fors0x67.binom_tail_ratio_le
#print axioms Blincs128.Fors0x67.forsExactExpectation_le_forsBinomUpperBound
#print axioms Blincs128.Fors0x67.fors_slincs_128_binom_1e9_gt_139p83
#print axioms Blincs128.Fors0x67.fors_slincs_128_binom_100x_gt_99p12
#print axioms Blincs128.Fors0x67.fors_slincs_144_binom_1e9_gt_163p93
#print axioms Blincs128.Fors0x67.fors_slincs_144_binom_100x_gt_121p16
#print axioms Blincs128.Fors0x67.fors_slincs_160_binom_1e9_gt_179p92
#print axioms Blincs128.Fors0x67.fors_slincs_160_binom_100x_gt_135p91
#print axioms Blincs128.Fors0x67.pk_seed_mu_separation_1e15

-- Module 3: Blincs128.StatefulReduction (Full Executable Spec + End-to-End Stateful MU-SUF-CMA Reduction)
#print axioms Blincs128.StatefulReduction.wots_antichain
#print axioms Blincs128.StatefulReduction.binFoldLayer_exact_tcr
#print axioms Blincs128.StatefulReduction.binFoldLift_exact_tcr
#print axioms Blincs128.StatefulReduction.binFoldRoot_exact_tcr
#print axioms Blincs128.StatefulReduction.binFoldRoot_honest_tcr
#print axioms Blincs128.StatefulReduction.merklePathEval_merkleAuth
#print axioms Blincs128.StatefulReduction.merklePathEval_exact_tcr
#print axioms Blincs128.StatefulReduction.merklePathEval_collision
#print axioms Blincs128.StatefulReduction.wotsVerifyOf_wotsSignOf
#print axioms Blincs128.StatefulReduction.htTopVerify_htTopAuthOf
#print axioms Blincs128.StatefulReduction.slincs_correctness
#print axioms Blincs128.StatefulReduction.runOracle_congr
#print axioms Blincs128.StatefulReduction.slincs_sign_lazy_eq_full
#print axioms Blincs128.StatefulReduction.hybridCutLayer_zero
#print axioms Blincs128.StatefulReduction.wotsChainRun_collision
#print axioms Blincs128.StatefulReduction.htTopVerify_collision
#print axioms Blincs128.StatefulReduction.hybridCutSpec_g3_cutStep
#print axioms Blincs128.StatefulReduction.honestCkptFromCut_eq_fixed
#print axioms Blincs128.StatefulReduction.wots_layer_extract_g3
#print axioms Blincs128.StatefulReduction.ht_top_down_extract_g3
#print axioms Blincs128.StatefulReduction.g3_win_not_badcol_implies_itsr_or_opre_or_pre
#print axioms Blincs128.StatefulReduction.g0_lazy_eq_full
#print axioms Blincs128.StatefulReduction.g2_eq_h0
#print axioms Blincs128.StatefulReduction.g3_pointwise_exhaustion
#print axioms Blincs128.StatefulReduction.slincs_stateful_suf_cma_reduction
#print axioms Blincs128.StatefulReduction.honest_sig_not_preWin
#print axioms Blincs128.StatefulReduction.honest_sig_not_opreWin
#print axioms Blincs128.StatefulReduction.honest_sig_not_badCol

-- Module 4: Blincs128.VerifiedSoftware (Concrete Byte-Level BLINCS Refinement & End-to-End Chaining)
#print axioms Blincs128.VerifiedSoftware.readBitsLE_lt
#print axioms Blincs128.VerifiedSoftware.node16Digits_inj
#print axioms Blincs128.VerifiedSoftware.blincs_verify_refines_spec
#print axioms Blincs128.VerifiedSoftware.blincs_sign_refines_spec
#print axioms Blincs128.VerifiedSoftware.blincs_keygen_refines_spec
#print axioms Blincs128.VerifiedSoftware.decodeVKBytes_encodeVKBytes
#print axioms Blincs128.VerifiedSoftware.encodeVKBytes_injective
#print axioms Blincs128.VerifiedSoftware.encodeSigBytes_size_eq
#print axioms Blincs128.VerifiedSoftware.decodeSigBytes_encodeSigBytes
#print axioms Blincs128.VerifiedSoftware.encodeSigBytes_injective
#print axioms Blincs128.VerifiedSoftware.blincs_verified_software_suf_cma
#print axioms Blincs128.VerifiedSoftware.blincs_sign_lazy_bytes_eq
