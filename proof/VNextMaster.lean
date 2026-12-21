import UnifiedTweak
import ProfileCounts
import WholeSecrets
import TriFold
import ParityLock
import FoldOptimality
import KFold
import DoubleProcess
import DoubleIndiff
import GeneralTree
import GeneralExtract
import GeneralUD
import BinaryDualParity
import ProfileAndRootBinding
import SetupBarrierAndTwoParam
import Mix64Prime
import VNextFreezeIntegration
import VNextByteLayouts
import VNextDeepReviewBreakthroughs
import VNextSelfDescribingH40AndTripwire
import VNextZeroDoubleHMsgAndSlotGrind

/-!
Top-level composition certificates for SLINCS vNext (`#150, #152–#156` + DJB Panel B structural fixes),
uniting all 15 standalone modules (16 modules including `VNextMaster`) in one closure:
  • `UnifiedTweak`   : single 58-bit tweak across 0x0..0xD (incl. bit-53 `Double` pass separation)
  • `ProfileCounts`  : exact counts for all 7 canonical profiles
  • `WholeSecrets`   : `#152` whole-secret `divmod(i, g)` grouping & slice legality
  • `TriFold`        : honest-trace arity-2/3 TriFold extraction
  • `ParityLock`     : Parity-Locked TriFold positive + exact `2^128 - 1` fiber + universal `3n->2n` pigeonhole
  • `FoldOptimality` : cyclic-rotation MDS impossibility, exact branch-3 `GF(2^8)` `[4,2]` fold,
                       equal-edit-free `GF(2^8)` TriFold, and exact two-way fiber characterization
  • `KFold`          : general carry-greedy `k`-ary fold (`kTrace_isSome_iff` exact step count,
                       tree lower bound, universal collision extraction), Horner `GF(2^8)` (`k ≤ 8` + `k = 9` sharp),
                       `rotl_bytes(4·i)` even-`mx` forcing + `k = 5` cancellation, and full `zeroIdxSlot` bijection
  • `DoubleProcess`  : `#156` masked-word-first `Double` (`Pass1 = A`) + `#153` unconditional adaptive
                       broken-`Π_msg` salt-sampler count bound + conditional stuck-RNG query separation
  • `DoubleIndiff`   : `#156` `DoubleAB` (`Pass1 = A || B`) per-`(A, tag)` Pass-2 collision bound,
                       `(2^w)^(3q)` adaptive broken-`Π_msg` TV count inequality, & XOR/fixed-list hit-count bounds
  • `GeneralTree`    : recursive `d`-layer (`1 <= d <= 4`) hypertree + `WellFormedSig` inside `verify`
  • `GeneralExtract` : non-vacuous site-indexed `ColAt` + `WotsCutHit` + `ExactHit` + `FreshItsrWin`
  • `GeneralUD`      : `#155` classify-before-UD (`w - 2` single-score UD + 1 OWF) for arbitrary `2 <= w <= 5`
  • `BinaryDualParity` : `#150` Option 1B universal 64 B `Pack_2` (`gcd(31, N)=1`, zero-nullity mod-`P` fold for `N ∈ {128,144,160}`, concrete `binFold_pack2_univ_collision_extract`)
  • `ProfileAndRootBinding` : 21-bit profile key-derivation binding (`profileSeedInput`, `35 ≤ 64 B`), deterministic unbound EO break, non-adaptive finite-oracle `PK.root`-in-`0x1` EO counting bound, keyed `0x1` fit (`≤ 64 B`)
  • `SetupBarrierAndTwoParam` : finite majority bounds, unregistered-slot lazy-`SM-TCR` barrier, and non-adaptive finite random-oracle `ω`-capped two-parameter `(p, q)` `SM-TCR` bound (`≤ q·ω·M^(q-1)`, independent of `p`, `0` at `q=0`)
  • `Mix64Prime`     : `#150` P1 byte-aligned reversed-Feistel 64 B bijection (`8/32/40/64`-bit shifts), Freshman's-Dream odd-weight invertibility over `F_2[x]/(x^128+1)`, exact zero-kernel on every 1-child lane and both 2-child `R0_Col`/`R0_Diag` halves (subsuming `N ∈ {144,160}`), `k=4` bijection-invariance ceiling, and earlier `Mix64` comparison witnesses
  • `VNextFreezeIntegration` : post-audit integration (`kFold` + `Mix64'` collision extraction, `m=72, k=3` carry-vs-eager distinction, canonical non-redundant 32-bit header, fixed global `≤ 52 b` tweak offsets, internal-only heaps, `0xD/0xE` domain disjointness, `pad32WithHdr` `0x1` injectivity, and 12/12 exact CNS binomial capacities verified via factorial ratio)
-/
namespace SlincsVNext.Master
open SlincsVNext.Tweak SlincsVNext.Counts SlincsVNext.Grouping
open SlincsVNext.ParityLock SlincsVNext.FoldOptimality SlincsVNext.KFold
open SlincsVNext.DoubleProcess SlincsVNext.DoubleIndiff
open SlincsVNext.General SlincsVNext.Extract SlincsVNext.UD
open SlincsVNext.BinaryDualParity SlincsVNext.SetupBarrierAndTwoParam

/-- Joint vNext profile, 58-bit range/injectivity, `Double` pass separation, and `#152`
whole-secret site-legality certificate across ALL 7 canonical profiles, plus concrete
`slincs128_1e9` count anchors and `g ∈ {2,3}` grouping anchors. -/
theorem vnext_canonical_profiles_and_tweaks :
    (∀ P ∈ [slincs128_1e3, slincs128_1e6, slincs128_1e9, slincs128_2e9,
            slincs128_32e9, slincs144_1e9, slincs160_1e9],
      P.Valid ∧
      (∀ s : Site P, s.Legal → encode s / 2 ^ 54 = s.dom ∧ encode s < 15 * 2 ^ 54 ∧ 64 * encode s + 31 < 2 ^ 64) ∧
      (∀ s1 s2 : Site P, s1.Legal → s2.Legal → encode s1 = encode s2 → s1 = s2) ∧
      (∀ dom tag1 tag2, isDoubleDom dom → tag1 < 2 ^ 53 → tag2 < 2 ^ 53 →
        encode (pass0Site P dom tag1) ≠ encode (pass1Site P dom tag2)) ∧
      (∀ J i idx, J < 2 ^ P.H → i < P.k → idx < 2 ^ P.a →
        (Site.forsPrg J i (idx / P.g) : Site P).Legal)) ∧
    (verifyCalls slincs128_1e9 = 598 ∧ sigBytes slincs128_1e9 = 6656 ∧ vkBytes slincs128_1e9 = 48) ∧
    (ceilDiv 2048 2 = 1024 ∧ ceilDiv 2048 3 = 683 ∧ ceilDiv 64 3 = 22) := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := all_canonical_valid
  obtain ⟨_, _, _, hv, hs, hvk, _⟩ := blincs_vnext_anchor
  obtain ⟨_, g2, _, _, _, _, _, _, _, _, g11, g12⟩ := grouping_anchors
  refine ⟨?_, ⟨hv, hs, hvk⟩, ⟨g2, g11, g12⟩⟩
  intro P hP
  have hvP : P.Valid := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact ⟨hvP,
         fun s hs => encode_range hvP s hs,
         fun _ _ h1 h2 eq => encode_injective hvP h1 h2 eq,
         fun _ _ _ hd t1 t2 => double_passes_disjoint hvP hd t1 t2,
         fun J i idx hJ hi hidx => (forsPrg_site_legal hvP hJ hi hidx).1⟩

/-- Complete joint folding characterization certificate:
  (1) universal pigeonhole fiber lower bound (`pigeonhole_fiber`),
  (2) cyclic-rotation MDS impossibility (`cyclic_poly_mds_impossible`),
  (3) Parity-Locked TriFold symmetric `0xFFFFFFFF` cancellation (`parityLock_equal_allOnes_cancel`),
  (4) `GF(2^8)` `[4,2]` binary fold: leading-window injectivity + exact branch number 3 (lower bound & attainment),
  (5) `GF(2^8)` `{1, x, x^3}` TriFold: all 7 single/equal-multi-child non-cancellations + exact two-way fiber IFF. -/
theorem vnext_folding_dichotomy :
    (∀ (A B K : Nat) (f : Fin A → Fin B), 0 < B → K * B ≤ A →
      ∃ y : Fin B, K ≤ ((List.finRange A).filter fun x => decide (f x = y)).length) ∧
    (∀ rs : List Nat,
      ¬ ((∀ x y : BitVec 32, rotPoly rs x = rotPoly rs y → x = y) ∧
         (∀ x y : BitVec 32, x ^^^ rotPoly rs x = y ^^^ rotPoly rs y → x = y))) ∧
    (∀ c0 c1 c2 : Node128,
      xorNode c1 allOnesNode ≠ c1 ∧
      xorNode c2 allOnesNode ≠ c2 ∧
      leadHalf c0 (xorNode c1 allOnesNode) (xorNode c2 allOnesNode) = leadHalf c0 c1 c2) ∧
    ((∀ a0 a1 b0 b1 : Node128B, leadQuarters (mds42 a0 a1) = leadQuarters (mds42 b0 b1) → a0 = b0 ∧ a1 = b1) ∧
     (∀ a0 a1 b0 b1 : Node128B, (a0, a1) ≠ (b0, b1) → 3 ≤ blockDiffs (mds42 a0 a1) (mds42 b0 b1)) ∧
     (∃ a0 a1 b0 b1 : Node128B, (a0, a1) ≠ (b0, b1) ∧ blockDiffs (mds42 a0 a1) (mds42 b0 b1) = 3)) ∧
    ((∀ c0 c1 c2 δ : Node128B, δ ≠ zeroB →
        gfParity (xorB c0 δ) c1 c2 ≠ gfParity c0 c1 c2 ∧
        gfParity c0 (xorB c1 δ) c2 ≠ gfParity c0 c1 c2 ∧
        gfParity c0 c1 (xorB c2 δ) ≠ gfParity c0 c1 c2 ∧
        gfParity (xorB c0 δ) (xorB c1 δ) c2 ≠ gfParity c0 c1 c2 ∧
        gfParity (xorB c0 δ) c1 (xorB c2 δ) ≠ gfParity c0 c1 c2 ∧
        gfParity c0 (xorB c1 δ) (xorB c2 δ) ≠ gfParity c0 c1 c2 ∧
        gfParity (xorB c0 δ) (xorB c1 δ) (xorB c2 δ) ≠ gfParity c0 c1 c2) ∧
     (∀ c0 c1 c2 c0' c1' c2' : Node128B,
        gfLeadHalf c0' c1' c2' = gfLeadHalf c0 c1 c2 ↔
        (c0' = c0 ∧ c1' = xorB c1 (xtime2B (xorB c2 c2'))))) :=
  ⟨fun _ _ _ f hB hKA => pigeonhole_fiber hB hKA f,
   cyclic_poly_mds_impossible,
   parityLock_equal_allOnes_cancel,
   ⟨fun _ _ _ _ h => mds42_lead_injective h,
    fun _ _ _ _ h => mds42_branch_number_three h,
    mds42_branch_number_attained⟩,
   ⟨gf_trifold_no_equal_cancel,
    gf_trifold_lead_kernel_iff⟩⟩

/-- Joint `#153 + #156` adaptive ideal-Pass-1 salt-sampler certificate:
  (1) common-denominator normalization `(2^w)^q * (2^w)^q`,
  (2) unconditional adaptive count bound `<= (q*(q-1)/2) * (2^w)^(q-1) * (2^w)^q` for ANY deterministic `Π_msg`, `0x3`, `F0`,
  (3) conditional stuck-RNG query separation whenever `(D, lenTag)` differs across two messages. -/
theorem vnext_process_hedged_salt {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (adv : List (BitVec w) → Msg)
    (E : List (BitVec w) → Bool) (q : Nat) :
    (totalAdaptiveCount firstEval piMsg lenTag F0 adv (fun _ => true) q = (2 ^ w) ^ q * (2 ^ w) ^ q ∧
     totalUniformCount w (fun _ => true) q = (2 ^ w) ^ q * (2 ^ w) ^ q) ∧
    (let realC := totalAdaptiveCount firstEval piMsg lenTag F0 adv E q
     let idealC := totalUniformCount w E q
     let err := (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q
     realC ≤ idealC + err ∧ idealC ≤ realC + err) ∧
    (∀ Z M1 M2,
      (processDigest firstEval piMsg Z M1 ≠ processDigest firstEval piMsg Z M2 ∨ lenTag M1 ≠ lenTag M2) →
      processPass1Query firstEval piMsg lenTag F0 Z M1 ≠
      processPass1Query firstEval piMsg lenTag F0 Z M2) :=
  ⟨totalCounts_const_true firstEval piMsg lenTag F0 adv q,
   adaptive_process_unconditional_tv_bound firstEval piMsg lenTag F0 adv E q,
   fun _ _ _ h => process_stuck_opt_hedged firstEval piMsg lenTag F0 h⟩

/-- Deterministic endpoints of the general-`d` (`1 <= d <= 4`), general-`w` (`2 <= w <= 5`)
classify-before-UD (`#155`) reduction: joins the `t = 0` pointwise forgery exhaustion with the
`t = w - 2` terminal one-step OWF witness extraction (probability telescoping across intermediate
hybrids is on top of `GeneralUD`'s non-interference lemmas). -/
theorem vnext_general_reduction_core {P : Profile} {N Pk Msg Rand : Type}
    (Pi : Prim P N Pk Msg Rand) (pk : Pk) (c : Coins P N) (hP : P.Valid)
    (qs : List (Rand × Msg)) (m : Msg) (s : Sig P N Rand)
    (hfresh : FreshQuery qs m)
    (hver : verify Pi pk (htRoot Pi pk c 0 (P.d - 1) 0) m s) :
    (let (J, fidx) := Pi.hMsg pk s.rand m
     (∃ site : Site P, site.Legal ∧ ColAt Pi pk c site) ∨
     WotsCutHit Pi pk c 0 J fidx s ∨
     ExactHit Pi pk c qs J fidx s ∨
     FreshItsrWin Pi pk qs m J fidx) ∧
    (∀ J fidx, WotsCutHitA Pi pk c (P.w - 2) J fidx s →
      ∃ l, l < P.d ∧ ∃ ch : Fin P.L,
        let tr := htTree P J l; let lf := htLeaf P J l
        let df := Pi.ac.cut (verifyUp Pi pk J fidx s l) ch
        let dc := Pi.ac.cut (layerTargetA Pi pk c (P.w - 2) l tr lf) ch
        let y  := chainIter (Pi.wotsStep pk l tr lf ch) df (dc - 1 - df) (s.wotsSig l ch)
        1 ≤ dc ∧ dc < P.w ∧
          Pi.wotsStep pk l tr lf ch (dc - 1) y =
            Pi.wotsStep pk l tr lf ch (dc - 1) (c.wotsRow (dc - 1) l tr lf ch)) :=
  ⟨general_early_exhaustion Pi pk hP c qs m s hfresh hver,
   fun J fidx hhit => terminal_owf_witness Pi pk c J fidx s hhit⟩

/-- Joint `#150` Step-2 general `k`-ary folding & parity-lock certificate:
  (1) carry-greedy `kFold` exact active-step trace (`kTrace_isSome_iff`) + universal tree lower bound + collision extraction,
  (2) strict advantage over naive round-greedy (`k=3, m=5 : 2 < 3`) + canonical `(N, B_max)` count anchors,
  (3) Horner `GF(2^8)` multi-arity parity lock (`k ≤ 8` equal-subset immunity + sharp `k = 9` cancellation),
  (4) `rotl_bytes(c_i, 4·i)` even-`mx` forcing + 5-child equal-`(0,4)` cancellation (`parityRotBytes4K_k5_cancel`),
  (5) Step-2 tweak width bounds (`0x7 < 2^5`, `0xA < 2^7`) + full `zeroIdxSlot` bijection (range + injective + surjective). -/
theorem vnext_kfold_and_step2_choices :
    ((∀ {N : Type} (comp : Nat → List N → N) (k : Nat) (hk : 2 ≤ k) (s : Nat) (xs : List N) (st : Nat),
        (kTrace comp k hk s xs st).isSome ↔ s ≤ st ∧ st < s + kCalls k xs.length) ∧
     (∀ k (_hk : 2 ≤ k) (t : FoldTree), t.Valid k → kCalls k t.leaves ≤ t.calls) ∧
     (∀ {N : Type} (comp : Nat → List N → N) (k : Nat) (hk : 2 ≤ k) (dflt : N) (s : Nat) (xs ys : List N),
        xs.length = ys.length → 2 ≤ xs.length → xs ≠ ys →
        kFold comp k hk dflt s xs = kFold comp k hk dflt s ys →
        ∃ st g' g, s ≤ st ∧ st < s + kCalls k xs.length ∧
          kTrace comp k hk s ys st = some g ∧ 2 ≤ g.length ∧ g.length ≤ k ∧
          g'.length = g.length ∧ g' ≠ g ∧ comp st g' = comp st g)) ∧
    ((kFoldCount 3 (by decide) 5 = 2 ∧ roundGreedyCalls 3 (by decide) 5 = 3) ∧
     (foldArity 64 16 = 3 ∧ kCalls 3 16 = 8 ∧ kCalls 3 64 = 32 ∧
      foldArity 64 18 = 2 ∧ kCalls 2 18 = 17 ∧ kCalls 2 72 = 71 ∧
      foldArity 64 20 = 2 ∧ kCalls 2 18 = 17 ∧ kCalls 2 81 = 80 ∧
      foldArity 128 16 = 7 ∧ kCalls 7 16 = 3 ∧ kCalls 7 64 = 11 ∧
      foldArity 128 18 = 6 ∧ kCalls 6 18 = 4 ∧ kCalls 6 72 = 15 ∧
      foldArity 128 20 = 5 ∧ kCalls 5 18 = 5 ∧ kCalls 5 81 = 20)) ∧
    ((∀ cs mask δ, cs.length = mask.length → mask.length ≤ 8 →
        (∃ b ∈ mask, b = true) → δ ≠ zeroB →
        gfHornerParity (List.zipWith (fun c b => if b then xorB c δ else c) cs mask) ≠ gfHornerParity cs) ∧
     (let oneB : Node128B := fun _ => 1#8
      let mask9 : List Bool := [true, true, false, true, true, false, false, false, true]
      gfHornerParity (mask9.map fun b => if b then oneB else zeroB) = zeroB)) ∧
    ((∀ dc1 dc2, parityRotBytes4 zeroB dc1 dc2 = zeroB → (dc1 ≠ zeroB ∨ dc2 ≠ zeroB) →
        hasEvenWordNonzero dc1 ∨ hasEvenWordNonzero dc2) ∧
     (∀ c0 c1 c2 c3 c4 δ,
        parityRotBytes4K [xorB c0 δ, c1, c2, c3, xorB c4 δ] = parityRotBytes4K [c0, c1, c2, c3, c4])) ∧
    ((∀ k, 2 ≤ k → (∀ m, m ≤ 18 → kCalls k m < 2 ^ 5) ∧ (∀ m, m ≤ 81 → kCalls k m < 2 ^ 7)) ∧
     (∀ h lv pos, lv < h → pos < 2 ^ (h - 1 - lv) → 1 ≤ zeroIdxSlot h lv pos ∧ zeroIdxSlot h lv pos < 2 ^ h) ∧
     (∀ h lv1 pos1 lv2 pos2, lv1 < h → pos1 < 2 ^ (h - 1 - lv1) →
        lv2 < h → pos2 < 2 ^ (h - 1 - lv2) →
        zeroIdxSlot h lv1 pos1 = zeroIdxSlot h lv2 pos2 → lv1 = lv2 ∧ pos1 = pos2) ∧
     (∀ h j, 1 ≤ j → j < 2 ^ h →
        ∃ lv pos, lv < h ∧ pos < 2 ^ (h - 1 - lv) ∧ zeroIdxSlot h lv pos = j)) :=
  ⟨⟨fun comp k hk s xs st => kTrace_isSome_iff comp k hk s xs st,
    fun _ hk t hv => kCalls_optimal_lower_bound hk t hv,
    fun comp k hk dflt s xs ys hl h2 hne heq => kFold_collision_extract comp k hk dflt s xs ys hl h2 hne heq⟩,
   ⟨carry_greedy_beats_round_greedy, kFold_canonical_anchors⟩,
   ⟨gfHornerParity_equal_subset_activates, gfHornerParity_sharp_k9⟩,
   ⟨rotlBytes4_bypass_forces_even_mx, parityRotBytes4K_k5_cancel⟩,
   ⟨kFold_tweak_step_bounds,
    fun _ _ _ h1 h2 => zeroIdxSlot_range h1 h2,
    fun _ _ _ _ _ h1 h2 h3 h4 heq => zeroIdxSlot_injective h1 h2 h3 h4 heq,
    zeroIdxSlot_surjective⟩⟩

/-- Joint `#156` `DoubleAB` (`Pass1 = A || B`) finite-distribution & algebraic building-block certificate:
  (1) per-`(A, tag)` Pass-2 collision upper bound `≤ sameATagPairs qs · (2^w)^(q-1)` over i.i.d. `ys`
      (and `0` whenever all `(A, tag)` differ),
  (2) `(2^w)^(3q)` adaptive broken-`Π_msg` TV count inequality `|realC - idealC| ≤ 2 · binom(q,2) · (2^w)^(q-1) · (2^w)^(2q)`,
  (3) algebraic `B`-recovery equivalence `B ⊕ y = U ↔ B = U ⊕ y` + fixed-list hit-count bound `≤ L.length`. -/
theorem vnext_double_ab_and_indiff {w : Nat} {Msg : Type}
    (F0x3 : BitVec w → BitVec w) (PiMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat) (adv : List (BitVec w) → Msg)
    (E : List (BitVec w) → Bool) (q : Nat) :
    (∀ qs : List (BitVec w × BitVec w × Nat),
      (allOpts w qs.length).countP (fun ys => !decide (pass2Inputs qs ys).Nodup) ≤
        sameATagPairs qs * (2 ^ w) ^ (qs.length - 1)) ∧
    (totalAdaptiveABCount F0x3 PiMsg lenTag adv (fun _ => true) q = (2 ^ w) ^ q * ((2 ^ w) ^ q * (2 ^ w) ^ q) ∧
     totalUniformABCount w (fun _ => true) q = (2 ^ w) ^ q * ((2 ^ w) ^ q * (2 ^ w) ^ q)) ∧
    (let realC := totalAdaptiveABCount F0x3 PiMsg lenTag adv E q
     let idealC := totalUniformABCount w E q
     let err := 2 * ((q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q * (2 ^ w) ^ q)
     realC ≤ idealC + err ∧ idealC ≤ realC + err) ∧
    (∀ (U y B : BitVec w), B ^^^ y = U ↔ B = U ^^^ y) ∧
    (∀ (A B : BitVec w) (tag : Nat) (L : List (BitVec w × BitVec w × Nat)),
      (allBV w).countP (fun y => decide ((B ^^^ y, A, tag) ∈ L)) ≤ L.length) :=
  ⟨doubleAB_pass2_collision_bound,
   totalABCounts_const_true F0x3 PiMsg lenTag adv q,
   adaptive_processAB_tv_bound F0x3 PiMsg lenTag adv E q,
   double_unique_B_recovery,
   double_early_h1_hit_bound⟩

/-- Joint `#150` Option 1B Universal 64-Byte Binary Dual-Parity `Pack` certificate (LE byte/bit layout):
  (1) `Pack_1` injectivity & full-block activation,
  (2) pre-fold `(p0, q0)` exact kernel across ALL THREE `N ∈ {128, 144, 160}` (`gcd(31, N) = 1`,
      verbatim equal to `blk[0..31]` at `N = 128`),
  (3) exact single-child zero-nullity (`ΔL ≠ 0` or `ΔR ≠ 0` activates `blk[0..P-1]`) for ALL THREE
      `N ∈ {128, 144, 160}` under the actual modulo-`P` XOR-fold,
  (4) concrete `binFold_pack2_univ_collision_extract` instantiated on `pack2_univ` + exact Option 1B counts. -/
theorem vnext_option1B_universal_pack :
    ((∀ x y : BitVec 128, pack1_128 x = pack1_128 y → x = y) ∧
     (∀ x y : BitVec 128, x ≠ y →
        (pack1_128 x).1 ≠ (pack1_128 y).1 ∧ (pack1_128 x).2.1 ≠ (pack1_128 y).2.1 ∧
        (pack1_128 x).2.2.1 ≠ (pack1_128 y).2.2.1 ∧ (pack1_128 x).2.2.2 ≠ (pack1_128 y).2.2.2)) ∧
    ((Nat.Coprime 31 128 ∧ Nat.Coprime 31 144 ∧ Nat.Coprime 31 160) ∧
     (∀ {N : Nat}, 0 < N → Nat.Coprime 31 N → ∀ L R L' R' : BitVec N,
        (parity0 L' R' = parity0 L R ∧ parityQ L' R' = parityQ L R) ↔
        ((L' = L ∧ R' = R) ∨ (L' = L ^^^ allOnes N ∧ R' = R ^^^ allOnes N)))) ∧
    ((∀ L R L' R' : BitVec 128,
        (L' ≠ L → foldPrefix (n := 16) (P := 32) L' R ≠ foldPrefix (n := 16) (P := 32) L R) ∧
        (R' ≠ R → foldPrefix (n := 16) (P := 32) L R' ≠ foldPrefix (n := 16) (P := 32) L R)) ∧
     (∀ L R L' R' : BitVec 144,
        (L' ≠ L → foldPrefix (n := 18) (P := 28) L' R ≠ foldPrefix (n := 18) (P := 28) L R) ∧
        (R' ≠ R → foldPrefix (n := 18) (P := 28) L R' ≠ foldPrefix (n := 18) (P := 28) L R)) ∧
     (∀ L R L' R' : BitVec 160,
        (L' ≠ L → foldPrefix (n := 20) (P := 24) L' R ≠ foldPrefix (n := 20) (P := 24) L R) ∧
        (R' ≠ R → foldPrefix (n := 20) (P := 24) L R' ≠ foldPrefix (n := 20) (P := 24) L R))) ∧
    ((∀ {n P : Nat} (x y : BitVec (8 * n)),
        pack1_via_pack2 (n := n) (P := P) x = pack1_via_pack2 (n := n) (P := P) y → x = y) ∧
     (∀ x : BitVec 128, foldPrefix (n := 16) (P := 32) x (rotl 128 x 64) = 0 ↔ x = 0 ∨ x = allOnes 128) ∧
     (∀ x : BitVec 144, foldPrefix (n := 18) (P := 28) x (rotl 144 x 64) = 0 ↔ x = 0 ∨ x = allOnes 144) ∧
     (∀ x : BitVec 160, foldPrefix (n := 20) (P := 24) x (rotl 160 x 64) = 0 ↔ x = 0 ∨ x = allOnes 160)) ∧
    (∀ {n P : Nat}
      (comp : Nat → BitVec (8 * P) × BitVec (8 * n) × BitVec (8 * n) → BitVec (8 * n))
      (dflt : BitVec (8 * n)) (s : Nat) (xs ys : List (BitVec (8 * n))),
      xs.length = ys.length → 2 ≤ xs.length → xs ≠ ys →
      kFold (binPackComp (pack2_univ (n := n) (P := P)) comp dflt) 2 (by decide) dflt s xs =
      kFold (binPackComp (pack2_univ (n := n) (P := P)) comp dflt) 2 (by decide) dflt s ys →
      ∃ st L' R' L R, s ≤ st ∧ st < s + (xs.length - 1) ∧
        kTrace (binPackComp (pack2_univ (n := n) (P := P)) comp dflt) 2 (by decide) s ys st = some [L, R] ∧
        (L', R') ≠ (L, R) ∧
        pack2_univ (n := n) (P := P) L' R' ≠ pack2_univ (n := n) (P := P) L R ∧
        comp st (pack2_univ (n := n) (P := P) L' R') = comp st (pack2_univ (n := n) (P := P) L R)) :=
  ⟨⟨fun _ _ h => pack1_128_injective h, fun _ _ h => pack1_128_all_four_active h⟩,
   ⟨gcd_31_canonical, fun hN hcop L R L' R' => pack2_universal_pq_kernel_iff hN hcop L R L' R'⟩,
   ⟨pack2_128_single_child_activates_prefix,
    pack2_144_single_child_activates_prefix,
    pack2_160_single_child_activates_prefix⟩,
   ⟨fun _ _ h => pack1_via_pack2_injective h,
    pack1_via_pack2_prefix_kernel_iff_128,
    pack1_via_pack2_prefix_kernel_iff_144,
    pack1_via_pack2_prefix_kernel_iff_160⟩,
   fun comp dflt s xs ys hlen h2 hne heq =>
     binFold_pack2_univ_collision_extract comp dflt s xs ys hlen h2 hne heq⟩

/-- Joint vNext Concrete 21-Bit Profile Key-Derivation Binding & Non-Adaptive Finite-Oracle
`PK.root`-in-`0x1` BUFF Certificate (aligned 1-for-1 with all four conjuncts):
  (1) bit-level 21-bit `profileSeedInput` injectivity & `prof_H30 ≠ prof_H31` key separation (`35 ≤ 64 B`, leaving the 64-bit BLAKE3 counter untouched),
  (2) deterministic 1-call Exclusive Ownership break on unbound `H_msg`,
  (3) non-adaptive finite-oracle `q * K * M^(q - 1)` BUFF EO count bound over pairwise distinct trial keys `pks.Nodup`,
  (4) keyed BLAKE3 `0x1` single-block fit (`32 + n ≤ 64`) vs. unkeyed overflow (`68, 72 > 64`). -/
theorem vnext_profile_and_root_binding :
    ((∀ {Seed : Type} {p1 p2 : SlincsVNext.ProfileAndRootBinding.PackedProfile} {s1 s2 : Seed},
        p1.Valid → p2.Valid →
        SlincsVNext.ProfileAndRootBinding.profileSeedInput p1 s1 =
          SlincsVNext.ProfileAndRootBinding.profileSeedInput p2 s2 → p1 = p2 ∧ s1 = s2) ∧
     (∀ {Seed : Type} (s1 s2 : Seed),
        SlincsVNext.ProfileAndRootBinding.prof_H30 ≠ SlincsVNext.ProfileAndRootBinding.prof_H31 ∧
        SlincsVNext.ProfileAndRootBinding.profileDeriveBlockBytes ≤ 64 ∧
        SlincsVNext.ProfileAndRootBinding.profileSeedInput SlincsVNext.ProfileAndRootBinding.prof_H30 s1 ≠
          SlincsVNext.ProfileAndRootBinding.profileSeedInput SlincsVNext.ProfileAndRootBinding.prof_H31 s2)) ∧
    (∀ {Seed Root Salt Msg Digest Body : Type}
      (hMsg : Seed → Salt → Msg → Digest) (recomputeRoot : Seed → Body → Digest → Root)
      (pk1 : SlincsVNext.ProfileAndRootBinding.PubKey Seed Root) (m : Msg)
      (σ : SlincsVNext.ProfileAndRootBinding.Sig Salt Body) (seed2 : Seed),
      seed2 ≠ pk1.seed →
      ∃ pk2 : SlincsVNext.ProfileAndRootBinding.PubKey Seed Root,
        pk2 ≠ pk1 ∧ SlincsVNext.ProfileAndRootBinding.verifyUnbound hMsg recomputeRoot pk2 m σ) ∧
    (∀ {Seed Root Body : Type} [DecidableEq Root] {M : Nat}
      (recomputeRoot : Seed → Body → Fin M → Root) (body : Body) (K : Nat),
      (∀ seed root, (List.finRange M).countP (fun d => decide (recomputeRoot seed body d = root)) ≤ K) →
      ∀ pks : List (SlincsVNext.ProfileAndRootBinding.PubKey Seed Root), pks.Nodup →
        (SlincsVNext.ProfileAndRootBinding.allFinTuples M pks.length).countP
          (SlincsVNext.ProfileAndRootBinding.anyBoundKeyVerifies recomputeRoot body pks) ≤
          pks.length * K * M ^ (pks.length - 1)) ∧
    ((SlincsVNext.ProfileAndRootBinding.keyed0x1BlockBytes 16 = 48 ∧ SlincsVNext.ProfileAndRootBinding.keyed0x1BlockBytes 16 ≤ 64) ∧
     (SlincsVNext.ProfileAndRootBinding.keyed0x1BlockBytes 18 = 50 ∧ SlincsVNext.ProfileAndRootBinding.keyed0x1BlockBytes 18 ≤ 64) ∧
     (SlincsVNext.ProfileAndRootBinding.keyed0x1BlockBytes 20 = 52 ∧ SlincsVNext.ProfileAndRootBinding.keyed0x1BlockBytes 20 ≤ 64) ∧
     (SlincsVNext.ProfileAndRootBinding.unkeyed0x1BlockBytes 18 = 68 ∧ 64 < SlincsVNext.ProfileAndRootBinding.unkeyed0x1BlockBytes 18) ∧
     (SlincsVNext.ProfileAndRootBinding.unkeyed0x1BlockBytes 20 = 72 ∧ 64 < SlincsVNext.ProfileAndRootBinding.unkeyed0x1BlockBytes 20)) :=
  ⟨⟨fun hv1 hv2 heq => SlincsVNext.ProfileAndRootBinding.profileSeedInput_injective hv1 hv2 heq,
    fun s1 s2 => SlincsVNext.ProfileAndRootBinding.canonical_profiles_derived_keys_disjoint s1 s2⟩,
   fun hMsg rr pk1 m σ s2 hne =>
     SlincsVNext.ProfileAndRootBinding.unbound_hmsg_breaks_exclusive_ownership hMsg rr pk1 m σ s2 hne,
   fun rr body K hbal pks hnd =>
     SlincsVNext.ProfileAndRootBinding.bound_hmsg_eo_oracle_count_bound rr body K hbal pks hnd,
   SlincsVNext.ProfileAndRootBinding.keyed_0x1_block_fit_vs_unkeyed_overflow⟩

/-- Joint Finite Majority, Unregistered-Slot Direct-Reduction Barrier, and Non-Adaptive Finite-Oracle
`ω`-Capped Two-Parameter `(p, q)` `SM-TCR` Counting Certificate (`≤ q * ω * M^(q - 1)`, independent of `p`, `0` at `q = 0`). -/
theorem vnext_setup_barrier_and_two_param :
    (∀ l : List Bool, countVal true l ≠ countVal false l →
      l.length < 2 * countVal true l ∨ l.length < 2 * countVal false l) ∧
    (∀ U C_top C_pub Q_s C_sign : Nat,
      C_top ≤ C_pub → Q_s * C_sign < U * (C_pub - C_top) →
      ∀ reg : List (Fin (U * C_pub)), reg.length ≤ U * C_top + Q_s * C_sign →
        ∃ slot : Fin (U * C_pub), ∀ (i : Nat) (hi : i < reg.length), reg[i]'hi ≠ slot) ∧
    ((∀ {Tweak Input : Type} [DecidableEq Tweak] {M ω : Nat}
        (targets : List (Tweak × Input × Fin M)),
        (∀ t : Tweak, (targets.filter fun r => r.1 == t).length ≤ ω) →
        ∀ qs : List (Tweak × Input), qs.Nodup →
          (∀ q ∈ qs, q ∉ targets.map fun r => (r.1, r.2.1)) →
          (SlincsVNext.ProfileAndRootBinding.allFinTuples M qs.length).countP
            (anyQueryHitsTarget targets qs) ≤ qs.length * ω * M ^ (qs.length - 1)) ∧
     (∀ {Tweak Input : Type} [DecidableEq Tweak] {M ω : Nat}
        (targets : List (Tweak × Input × Fin M)),
        (∀ t : Tweak, (targets.filter fun r => r.1 == t).length ≤ ω) →
        (SlincsVNext.ProfileAndRootBinding.allFinTuples M 0).countP
          (anyQueryHitsTarget targets []) = 0)) :=
  ⟨imbalanced_zero_query_nonuniform_advantage,
   fun U Ct Cp Qs Cs h1 h2 reg hr => direct_lazy_tcr_misses_unregistered_slot U Ct Cp Qs Cs h1 h2 reg hr,
   ⟨fun targets hcap qs hnd hfr => two_param_omega_smtcr_oracle_count_bound targets hcap qs hnd hfr,
    fun targets hcap => two_param_omega_independent_of_p_zero_at_q0 targets hcap⟩⟩

/-- Joint `#150` P1 `Mix64'` Certificate: byte-aligned reversed-Feistel 64 B bijection,
zero-kernel on every `1-child` lane and both `2-child` `R0_Col`/`R0_Diag` halves,
and the `k = 4` bijection-invariance ceiling. -/
theorem vnext_mix64_prime :
    (8 % 8 = 0 ∧ 32 % 8 = 0 ∧ 40 % 8 = 0 ∧ 64 % 8 = 0) ∧
    SlincsVNext.Mix64Prime.IsBijective SlincsVNext.Mix64Prime.mix64Prime ∧
    (∀ c0,
      let (a0, a1, a2, a3) := SlincsVNext.Mix64Prime.mix64Prime (c0, 0, 0, 0)
      (a0 = 0 → c0 = 0) ∧ (a1 = 0 → c0 = 0) ∧ (a2 = 0 → c0 = 0) ∧ (a3 = 0 → c0 = 0)) ∧
    (∀ c0 c1,
      (SlincsVNext.Mix64Prime.mix64Prime (c0, c1, 0, 0)).1 = 0 →
      (SlincsVNext.Mix64Prime.mix64Prime (c0, c1, 0, 0)).2.1 = 0 →
      c0 = 0 ∧ c1 = 0) ∧
    (∀ c0 c1,
      (SlincsVNext.Mix64Prime.mix64Prime (c0, c1, 0, 0)).2.2.1 = 0 →
      (SlincsVNext.Mix64Prime.mix64Prime (c0, c1, 0, 0)).2.2.2 = 0 →
      c0 = 0 ∧ c1 = 0) ∧
    (∃ Δx, Δx ≠ (0, 0, 0, 0) ∧
      (SlincsVNext.Mix64Prime.mix64Prime Δx).1 = 0 ∧
      (SlincsVNext.Mix64Prime.mix64Prime Δx).2.1 = 0) :=
  ⟨SlincsVNext.Mix64Prime.mix64Prime_rotations_byte_aligned,
   SlincsVNext.Mix64Prime.mix64Prime_bijective,
   SlincsVNext.Mix64Prime.mix64Prime_1child_each_lane_zero_kernel,
   SlincsVNext.Mix64Prime.mix64Prime_2child_r0col_zero_kernel,
   SlincsVNext.Mix64Prime.mix64Prime_2child_r0diag_zero_kernel,
   SlincsVNext.Mix64Prime.mix64Prime_4child_r0col_cancel⟩

/-- Joint Pre-Freeze Integration Certificate (post-audit v2). -/
theorem vnext_freeze_integration :
    (SlincsVNext.FreezeIntegration.carrySchedule72 ≠
     SlincsVNext.FreezeIntegration.eagerSchedule72) ∧
    (∀ p q : SlincsVNext.FreezeIntegration.CanonProfileHeader32,
      p.Valid → q.Valid →
      SlincsVNext.FreezeIntegration.packCanonHeader32 p =
      SlincsVNext.FreezeIntegration.packCanonHeader32 q → p = q) ∧
    (¬ (⟨1, 1, 16, 5, 0⟩ : SlincsVNext.FreezeIntegration.CanonProfileHeader32).Valid) ∧
    (SlincsVNext.FreezeIntegration.groupWidth 512 256 128 = 2 ∧
     SlincsVNext.FreezeIntegration.groupWidth 1600 1088 128 = 8 ∧
     SlincsVNext.FreezeIntegration.groupWidth 1600 1344 128 = 10) ∧
    (∀ n r1 r2 h1 h2, r1.length = n → r2.length = n → h1.length = 4 → h2.length = 4 →
      SlincsVNext.FreezeIntegration.pad32WithHdr r1 h1 =
      SlincsVNext.FreezeIntegration.pad32WithHdr r2 h2 → r1 = r2 ∧ h1 = h2) :=
  ⟨SlincsVNext.FreezeIntegration.n144_carry_vs_eager_differ.2.2.2.2,
   SlincsVNext.FreezeIntegration.packCanonHeader32_injective,
   SlincsVNext.FreezeIntegration.shake128_144_invalid,
   ⟨SlincsVNext.FreezeIntegration.groupWidth_canonical_matrix.1.1,
    SlincsVNext.FreezeIntegration.groupWidth_canonical_matrix.2.1.1,
    SlincsVNext.FreezeIntegration.groupWidth_canonical_matrix.2.2.1⟩,
   SlincsVNext.FreezeIntegration.pad32WithHdr_injective⟩

/-- Joint Byte-Layout, Anti-Forgery & Two-Stage Binding Certificate (Module 19, post-#10 audit fixes). -/
theorem vnext_byte_layouts_and_codecs :
    (∀ d ∈ [0x4, 0x5, 0x6, 0x7, 0x8, 0x9, 0xA, 0xB],
      SlincsVNext.ByteLayouts.domainPayloadBits d ≤ 53 ∧
      SlincsVNext.ByteLayouts.domainPayloadBits d ≤ 54 ∧ d < 16) ∧
    (∀ m1 m2 : List (BitVec 8), m1.length ≤ 64 → m2.length ≤ 64 →
      SlincsVNext.ByteLayouts.encodeShortBound m1 =
      SlincsVNext.ByteLayouts.encodeShortBound m2 → m1 = m2) ∧
    (SlincsVNext.ByteLayouts.mix64pEligible 0x8 = false) ∧
    (∀ s ∈ [0, 1, 4, 5, 8], ∀ x : SlincsVNext.Mix64Prime.Lane,
      SlincsVNext.ByteLayouts.laneToBytesLE (SlincsVNext.Mix64Prime.rotl128 x (8 * s)) =
      SlincsVNext.ByteLayouts.rotlBytes (SlincsVNext.ByteLayouts.laneToBytesLE x) s) ∧
    (SlincsVNext.ByteLayouts.canonicalDigestBits.all
      (fun t => t.2.1 + t.2.2.2 * t.2.2.1 ≤ 256) = true) ∧
    (∀ c1 c2 m1 m2 : List (BitVec 8), c1.length < 256 → c2.length < 256 →
      SlincsVNext.ByteLayouts.ctxFrame c1 m1 = SlincsVNext.ByteLayouts.ctxFrame c2 m2 →
      c1 = c2 ∧ m1 = m2) :=
  ⟨SlincsVNext.ByteLayouts.all_vnext_tweaks_fit_54b,
   SlincsVNext.ByteLayouts.encodeShortBound_injective,
   SlincsVNext.ByteLayouts.mix64p_excludes_0x8,
   SlincsVNext.ByteLayouts.rotl128_byte_direction_matches,
   SlincsVNext.ByteLayouts.all_profiles_true_digest_fit_256.1,
   SlincsVNext.ByteLayouts.ctxFrame_injective⟩

/-- Joint Deep Pre-Freeze Cryptanalytic Breakthrough Certificate (Module 20). -/
theorem vnext_deep_review_breakthroughs :
    (∀ v : BitVec 64, SlincsVNext.DeepReview.mix64PP (0, 0, 0, SlincsVNext.DeepReview.dup64 v) =
      (0, 0, 0, SlincsVNext.DeepReview.dup64 v)) ∧
    ((∀ x y, SlincsVNext.DeepReview.mix64Star x = SlincsVNext.DeepReview.mix64Star y → x = y) ∧
     (∀ y, ∃ x, SlincsVNext.DeepReview.mix64Star x = y)) ∧
    (∀ c2 c3 : SlincsVNext.Mix64Prime.Lane,
      (SlincsVNext.DeepReview.mix64Star (0, 0, c2, c3)).1 = 0 →
      (SlincsVNext.DeepReview.mix64Star (0, 0, c2, c3)).2.1 = 0 → c2 = 0 ∧ c3 = 0) ∧
    (((List.range 32).all fun m => 1 ≤ SlincsVNext.DeepReview.chiRowExtraNL [1, 4] m) = true) ∧
    (∀ {w : Nat} (F0 F1 : BitVec w → BitVec w → BitVec w) (X Z1 Z2 : BitVec w), Z1 ≠ Z2 →
      (F0 X Z1 = F0 X Z2 → Z1 ^^^ F0 X Z1 ≠ Z2 ^^^ F0 X Z2) ∧
      (Z1 ^^^ F0 X Z1 = Z2 ^^^ F0 X Z2 →
        SlincsVNext.DeepReview.doubleAB F0 F1 X Z1 ≠ SlincsVNext.DeepReview.doubleAB F0 F1 X Z2)) :=
  ⟨SlincsVNext.DeepReview.mix64PP_64bit_fixed_point,
   SlincsVNext.DeepReview.mix64Star_bijective,
   SlincsVNext.DeepReview.mix64Star_hi2child_r0col_zero_kernel,
   SlincsVNext.DeepReview.keccak_rot_R0_linear_struct_unsat.1,
   fun F0 F1 X Z1 Z2 hne => SlincsVNext.DeepReview.doubleAB_fixedX_collision_barrier F0 F1 X Z1 Z2 hne⟩

/-- Joint Self-Describing `VK`, `[57:56]` `H ≤ 40` Tweak, `TripwireKey` & `#158` Red-Team Hardening Certificate (Module 21). -/
theorem vnext_self_describing_h40_and_tripwire :
    (∀ sec1 sec2 p q, p.Valid sec1 → q.Valid sec2 →
      SlincsVNext.SelfDescH40.packShape32 p = SlincsVNext.SelfDescH40.packShape32 q → p = q) ∧
    (∀ {H a logK : Nat}, H + logK + a ≤ 56 → ∀ s : SlincsVNext.SelfDescH40.SiteH40, s.Legal H a logK →
      SlincsVNext.SelfDescH40.encodeH40 a logK s < 2 ^ 58 ∧
      64 * SlincsVNext.SelfDescH40.encodeH40 a logK s + 31 < 2 ^ 64) ∧
    (∀ {H a logK : Nat}, H + logK + a ≤ 56 → ∀ {s1 s2 : SlincsVNext.SelfDescH40.SiteH40},
      s1.Legal H a logK → s2.Legal H a logK →
      SlincsVNext.SelfDescH40.encodeH40 a logK s1 = SlincsVNext.SelfDescH40.encodeH40 a logK s2 → s1 = s2) ∧
    (∀ mask devId cnt,
      SlincsVNext.SelfDescH40.twkDecrypt mask (SlincsVNext.SelfDescH40.twkEncrypt mask devId cnt) = (devId, cnt)) ∧
    (∀ {meta1 meta2 ctx1 ctx2 m1 m2 : List (BitVec 8)},
      meta1.length = 8 → meta2.length = 8 → ctx1.length < 256 → ctx2.length < 256 →
      SlincsVNext.SelfDescH40.twkHedgedInput meta1 ctx1 m1 =
      SlincsVNext.SelfDescH40.twkHedgedInput meta2 ctx2 m2 →
      meta1 = meta2 ∧ ctx1 = ctx2 ∧ m1 = m2) ∧
    (∀ r0 r0' ctr : BitVec 32,
      SlincsVNext.SelfDescH40.rSlotMask r0 ctr = SlincsVNext.SelfDescH40.rSlotMask r0' ctr ↔ r0 = r0') :=
  ⟨SlincsVNext.SelfDescH40.packShape32_injective,
   fun {_ _ _} hfit s hs => SlincsVNext.SelfDescH40.encodeH40_lt_2p58_and_seek_safe hfit s hs,
   fun {_ _ _} hfit {_ _} h1 h2 heq => SlincsVNext.SelfDescH40.encodeH40_injective hfit h1 h2 heq,
   SlincsVNext.SelfDescH40.twk_encrypt_decrypt_roundtrip,
   fun {_ _ _ _ _ _} hm1 hm2 hc1 hc2 heq => SlincsVNext.SelfDescH40.twkHedgedInput_injective hm1 hm2 hc1 hc2 heq,
   SlincsVNext.SelfDescH40.rSlot_mask_bijective_and_disjoint.1⟩

/-- Joint Zero-`Double` 3-Step `H_msg` & Conditioned `R_slot` Epoch-Grinding Certificate (Module 22). -/
theorem vnext_zero_double_hmsg_and_slot_grind :
    (28 + 4 + 16 ≤ 64 ∧ 28 + 4 + 18 ≤ 64 ∧ 28 + 4 + 20 ≤ 64) ∧
    (∀ {F Jtot : Nat} (A : Fin Jtot → Bool) (f : Fin F),
      (SlincsVNext.ZeroDoubleHMsg.allDigests F Jtot).countP (fun p => A p.2 && decide (p.1 = f)) =
      (List.finRange Jtot).countP A) ∧
    (∀ {w : Nat} (ctr y : BitVec w),
      (SlincsVNext.ZeroDoubleHMsg.allBV w).countP (fun r0 => decide (r0 ^^^ ctr = y)) = 1) ∧
    (∀ {F : Nat} (target : Fin F),
      (List.finRange F).countP (fun f => decide (f = target)) = 1 ∧ (2 ^ 8) ^ 16 = 2 ^ 128) :=
  ⟨SlincsVNext.ZeroDoubleHMsg.kMsgBlock_fits_64B,
   fun A f => SlincsVNext.ZeroDoubleHMsg.grind_preserves_fors_uniformity A f,
   fun ctr y => SlincsVNext.ZeroDoubleHMsg.rSlot_xor_mask_uniform ctr y,
   fun target => SlincsVNext.ZeroDoubleHMsg.slotFilter_r1_exact_cover target⟩

end SlincsVNext.Master

open SlincsVNext.Master
#print axioms vnext_canonical_profiles_and_tweaks
#print axioms vnext_folding_dichotomy
#print axioms vnext_process_hedged_salt
#print axioms vnext_general_reduction_core
#print axioms vnext_kfold_and_step2_choices
#print axioms vnext_double_ab_and_indiff
#print axioms vnext_option1B_universal_pack
#print axioms vnext_profile_and_root_binding
#print axioms vnext_setup_barrier_and_two_param
#print axioms vnext_mix64_prime
#print axioms vnext_freeze_integration
#print axioms vnext_byte_layouts_and_codecs
#print axioms vnext_deep_review_breakthroughs
#print axioms vnext_self_describing_h40_and_tripwire
#print axioms vnext_zero_double_hmsg_and_slot_grind
