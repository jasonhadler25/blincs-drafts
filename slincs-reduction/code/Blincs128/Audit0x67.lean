import Blincs128.InteractiveGames
import Blincs128.Fors0x67

-- Section 1: Exact Finite-Support Probability Algebra & Hybrid Telescope
#print axioms Blincs128.InteractiveGames.count_mono
#print axioms Blincs128.InteractiveGames.count_or_le_add
#print axioms Blincs128.InteractiveGames.count_partition_bool
#print axioms Blincs128.InteractiveGames.natDist_triangle
#print axioms Blincs128.InteractiveGames.natDist_telescope

-- Section 2: Exact 4-Game Interactive SM-DSPR Bridge (matching ePrint 2024/910)
#print axioms Blincs128.InteractiveGames.four_game_fiber_bound
#print axioms Blincs128.InteractiveGames.four_game_partition
#print axioms Blincs128.InteractiveGames.four_game_dspr_exact_identity
#print axioms Blincs128.InteractiveGames.four_game_bh19_factor3_bound
#print axioms Blincs128.InteractiveGames.four_game_interactive_random_oracle_lift

-- Section 3: Arbitrary-w WOTS+ Antichain & Highest Forged Layer
#print axioms Blincs128.InteractiveGames.wotsChecksum_le_max
#print axioms Blincs128.InteractiveGames.wots16_top_csum_digit_le_1
#print axioms Blincs128.InteractiveGames.wots8_top_csum_digit_le_4
#print axioms Blincs128.InteractiveGames.wots4_top_csum_digit_le_3
#print axioms Blincs128.InteractiveGames.wotsChecksum_strict_drop
#print axioms Blincs128.InteractiveGames.exists_digit_lt_of_lt
#print axioms Blincs128.InteractiveGames.exists_highest_forged_layer

-- Section 4: BadCol-Before-SM-UD Repair (bots working for Ulrich), Chain & Multi-Level Fold
#print axioms Blincs128.InteractiveGames.badCol_hybrid_telescope
#print axioms Blincs128.InteractiveGames.chainIter_add
#print axioms Blincs128.InteractiveGames.chain_suffix_first_collision
#print axioms Blincs128.InteractiveGames.wots_chain_suffix_badcol_or_pre
#print axioms Blincs128.InteractiveGames.wots_chain_w2_direct_pre
#print axioms Blincs128.InteractiveGames.wots_equal_digit_suffix_badcol
#print axioms Blincs128.InteractiveGames.layer_chunk_collision
#print axioms Blincs128.InteractiveGames.multiLayerFold_honest_tcr
#print axioms Blincs128.InteractiveGames.blincs_0x67_suf_cma_game_composition

-- Section 5: Frozen 64-bit addr_8 Disjointness, Injectivity, Heap-ID, Zero-Carry, Merkle & 3-Level Spec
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

-- Fors0x67: End-to-End Exact Binomial FORS Expectation (SLINCS-128/144/160) & Multi-User Separation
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
