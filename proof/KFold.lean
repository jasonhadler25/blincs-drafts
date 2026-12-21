import FoldOptimality

/-!
General carry-greedy `k`-ary folding, exact call-count optimality,
universal `k`-ary collision extraction, Horner `GF(2^8)` multi-arity
parity lock (`k ≤ 8` exact equal-subset sharpness), Devon's `#150`
`rotl_bytes(c_i, 4·i)` word-parity proof & `k ≥ 5` wraparound bound,
and `#150` Step-2 zero-indexed tree / step-width sizing across `(N, B_max)`.
-/
namespace SlincsVNext.KFold
open SlincsVNext.FoldOptimality

/-! ### 1. Carry-greedy `k`-ary fold & exact call count `⌈(m-1)/(k-1)⌉` -/

/-- Exact minimum number of `≤ k`-ary compressions to reduce `m` leaves to 1 root. -/
def kCalls (k m : Nat) : Nat :=
  if m ≤ 1 then 0 else (m + k - 3) / (k - 1)

/-- One carry-greedy pass: fold `⌊m/k⌋` full `k`-tuples sequentially from `s`,
carrying any remainder `m mod k` verbatim to the next pass. -/
def kPass {N : Type} (comp : Nat → List N → N) (k : Nat) (hk : 2 ≤ k)
    (s : Nat) (xs : List N) : List N :=
  if _h : k ≤ xs.length then
    comp s (xs.take k) :: kPass comp k hk (s + 1) (xs.drop k)
  else xs
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

/-- Honest `k`-tuple input block evaluated at step `st` during one pass. -/
def kPassTrace {N : Type} (k : Nat) (hk : 2 ≤ k)
    (s : Nat) (xs : List N) (st : Nat) : Option (List N) :=
  if _h : k ≤ xs.length then
    if st = s then some (xs.take k) else kPassTrace k hk (s + 1) (xs.drop k) st
  else none
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

theorem kPass_length {N : Type} (comp : Nat → List N → N) (k : Nat) (hk : 2 ≤ k) :
    ∀ (s : Nat) (xs : List N),
      (kPass comp k hk s xs).length = xs.length / k + xs.length % k := by
  intro s xs
  fun_induction kPass comp k hk s xs with
  | case1 s xs h ih =>
      simp only [List.length_cons, ih, List.length_drop]
      have hdiv : xs.length / k = (xs.length - k) / k + 1 :=
        Nat.div_eq_sub_div (by omega) h
      have hmod : xs.length % k = (xs.length - k) % k :=
        Nat.mod_eq_sub_mod h
      omega
  | case2 s xs h =>
      have hdiv : xs.length / k = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : xs.length % k = xs.length := Nat.mod_eq_of_lt (by omega)
      omega

theorem kPass_diff {N : Type} (comp : Nat → List N → N) (k : Nat) (hk : 2 ≤ k) :
    ∀ (s : Nat) (xs ys : List N),
      xs.length = ys.length → xs ≠ ys →
      kPass comp k hk s xs ≠ kPass comp k hk s ys ∨
      ∃ st g' g, s ≤ st ∧ st < s + xs.length / k ∧
        kPassTrace k hk s ys st = some g ∧ g.length = k ∧ g'.length = k ∧
        g' ≠ g ∧ comp st g' = comp st g := by
  intro s xs
  fun_induction kPass comp k hk s xs with
  | case1 s xs h ih =>
      intro ys hlen hne
      have hy : k ≤ ys.length := by omega
      have htake_len : (xs.take k).length = k := by simp [List.length_take]; omega
      have hytake_len : (ys.take k).length = k := by simp [List.length_take]; omega
      have hdrop_len : (xs.drop k).length = (ys.drop k).length := by simp [List.length_drop]; omega
      have hys_unfold : kPass comp k hk s ys =
          comp s (ys.take k) :: kPass comp k hk (s + 1) (ys.drop k) := by
        conv => lhs; unfold kPass
        simp only [hy, ↓reduceDIte]
      by_cases hg : xs.take k = ys.take k
      · have hne_drop : xs.drop k ≠ ys.drop k := by
          intro hdeq; apply hne
          rw [← List.take_append_drop k xs, ← List.take_append_drop k ys, hg, hdeq]
        rcases ih (ys.drop k) hdrop_len hne_drop with
            hnext | ⟨st, g', g, h1, h2, htr, hgl, hg'l, hdiff, hcol⟩
        · left; rw [hys_unfold]
          intro heq; exact hnext (List.cons.inj heq).2
        · right
          have hdiv : xs.length / k = (xs.length - k) / k + 1 :=
            Nat.div_eq_sub_div (by omega) h
          refine ⟨st, g', g, by omega, ?_, ?_, hgl, hg'l, hdiff, hcol⟩
          · simp only [List.length_drop] at h2; omega
          · conv => lhs; unfold kPassTrace
            simp only [hy, ↓reduceDIte, show st ≠ s by omega, ↓reduceIte]
            exact htr
      · by_cases hc : comp s (xs.take k) = comp s (ys.take k)
        · right
          have hdiv : 1 ≤ xs.length / k := Nat.div_pos h (by omega)
          refine ⟨s, xs.take k, ys.take k, Nat.le_refl _, by omega, ?_, hytake_len, htake_len, hg, hc⟩
          conv => lhs; unfold kPassTrace
          simp only [hy, ↓reduceDIte, ↓reduceIte]
        · left; rw [hys_unfold]
          intro heq; exact hc (List.cons.inj heq).1
  | case2 s xs h =>
      intro ys hlen hne
      have hy : ¬ k ≤ ys.length := by omega
      left
      conv => rhs; unfold kPass
      simp only [hy, ↓reduceDIte]
      exact hne

theorem kPass_len_lt {k m : Nat} (hk : 2 ≤ k) (hm : k < m) :
    m / k + m % k < m := by
  have hdm : k * (m / k) + m % k = m := Nat.div_add_mod m k
  have hq : 1 ≤ m / k := Nat.div_pos (by omega) (by omega)
  have hmul : 2 * (m / k) ≤ k * (m / k) := Nat.mul_le_mul_right (m / k) hk
  omega

/-- Full carry-greedy `k`-ary fold from starting step `s`. -/
def kFold {N : Type} (comp : Nat → List N → N) (k : Nat) (hk : 2 ≤ k)
    (dflt : N) (s : Nat) (xs : List N) : N :=
  if _h : k < xs.length then
    kFold comp k hk dflt (s + xs.length / k) (kPass comp k hk s xs)
  else if 2 ≤ xs.length then
    comp s xs
  else
    xs.headD dflt
termination_by xs.length
decreasing_by
  rw [kPass_length]
  exact kPass_len_lt hk _h

/-- Total number of compression calls executed by carry-greedy `kFold`. -/
def kFoldCount (k : Nat) (hk : 2 ≤ k) (m : Nat) : Nat :=
  if _h : k < m then
    m / k + kFoldCount k hk (m / k + m % k)
  else if 2 ≤ m then 1 else 0
termination_by m
decreasing_by exact kPass_len_lt hk _h

/-- Exact honest input block at step `st` across the full carry-greedy `kFold`. -/
def kTrace {N : Type} (comp : Nat → List N → N) (k : Nat) (hk : 2 ≤ k)
    (s : Nat) (xs : List N) (st : Nat) : Option (List N) :=
  if _h : k < xs.length then
    if st < s + xs.length / k then
      kPassTrace k hk s xs st
    else
      kTrace comp k hk (s + xs.length / k) (kPass comp k hk s xs) st
  else if 2 ≤ xs.length then
    if st = s then some xs else none
  else none
termination_by xs.length
decreasing_by
  rw [kPass_length]
  exact kPass_len_lt hk _h

private theorem next_ge_two {k m : Nat} (hk : 2 ≤ k) (hm : k < m) :
    2 ≤ m / k + m % k := by
  have hdm : k * (m / k) + m % k = m := Nat.div_add_mod m k
  have hq : 1 ≤ m / k := Nat.div_pos (by omega) (by omega)
  by_cases hr : m % k = 0
  · have hq2 : 2 ≤ m / k := Classical.byContradiction fun hlt => by
      have hq1 : m / k = 1 := by omega
      rw [hq1, hr, Nat.mul_one, Nat.add_zero] at hdm
      omega
    omega
  · omega

/-- Carry-greedy `kFold` uses EXACTLY `kCalls k m = ⌈(m-1)/(k-1)⌉` calls
for EVERY `k ≥ 2` and EVERY `m : Nat`! -/
theorem kFoldCount_eq_kCalls (k : Nat) (hk : 2 ≤ k) :
    ∀ m : Nat, kFoldCount k hk m = kCalls k m := by
  intro m
  fun_induction kFoldCount k hk m with
  | case1 m h ih =>
      rw [ih]
      have hdm : k * (m / k) + m % k = m := Nat.div_add_mod m k
      have hnext_ge2 : 2 ≤ m / k + m % k := next_ge_two hk h
      simp only [kCalls, show ¬ (m ≤ 1) by omega, show ¬ (m / k + m % k ≤ 1) by omega, ↓reduceIte]
      have hnum : (m / k + m % k + k - 3) + (m / k) * (k - 1) = m + k - 3 := by
        have hmul : (m / k) * (k - 1) + m / k = k * (m / k) := by
          calc (m / k) * (k - 1) + m / k
              = (m / k) * (k - 1) + (m / k) * 1 := by rw [Nat.mul_one]
            _ = (m / k) * (k - 1 + 1) := by rw [← Nat.mul_add]
            _ = (m / k) * k := by rw [Nat.sub_add_cancel (by omega)]
            _ = k * (m / k) := Nat.mul_comm _ _
        omega
      have hadd := Nat.add_mul_div_right (m / k + m % k + k - 3) (m / k) (show 0 < k - 1 by omega)
      rw [hnum] at hadd
      omega
  | case2 m h h2 =>
      simp only [kCalls, show ¬ (m ≤ 1) by omega, ↓reduceIte]
      have hlo : k - 1 ≤ m + k - 3 := by omega
      have hhi : m + k - 3 < 2 * (k - 1) := by omega
      rw [Nat.div_eq_sub_div (by omega) hlo, Nat.div_eq_of_lt (by omega)]
  | case3 m h h2 =>
      simp only [kCalls, show m ≤ 1 by omega, ↓reduceIte]

/-- Exact active-step characterization of `kPassTrace`: step `st` is evaluated during
one carry-greedy pass iff `s ≤ st < s + xs.length / k`. -/
theorem kPassTrace_isSome_iff {N : Type} (k : Nat) (hk : 2 ≤ k) :
    ∀ (s : Nat) (xs : List N) (st : Nat),
      (kPassTrace k hk s xs st).isSome ↔ s ≤ st ∧ st < s + xs.length / k := by
  intro s xs st
  fun_induction kPassTrace k hk s xs st with
  | case1 xs h =>
      have hpos : 1 ≤ xs.length / k := Nat.div_pos h (by omega)
      simp only [Option.isSome_some, true_iff]; omega
  | case2 s xs h hne ih =>
      have hdiv : xs.length / k = (xs.length - k) / k + 1 := Nat.div_eq_sub_div (by omega) h
      rw [ih]; simp only [List.length_drop]; omega
  | case3 s xs h =>
      have hdiv : xs.length / k = 0 := Nat.div_eq_of_lt (by omega)
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega

/-- Exact active-step characterization directly on `kFold`'s real trace `kTrace`:
step `st` is evaluated by carry-greedy `kFold` iff `s ≤ st < s + kCalls k xs.length`.
Directly certifies that `kFold` executes EXACTLY `kCalls k xs.length` compressions. -/
theorem kTrace_isSome_iff {N : Type} (comp : Nat → List N → N) (k : Nat) (hk : 2 ≤ k) :
    ∀ (s : Nat) (xs : List N) (st : Nat),
      (kTrace comp k hk s xs st).isSome ↔ s ≤ st ∧ st < s + kCalls k xs.length := by
  intro s xs st
  fun_induction kTrace comp k hk s xs st with
  | case1 s xs h hlt =>
      rw [kPassTrace_isSome_iff k hk s xs st]
      have hcnt : kCalls k xs.length = xs.length / k + kCalls k (xs.length / k + xs.length % k) := by
        rw [← kFoldCount_eq_kCalls k hk xs.length,
            ← kFoldCount_eq_kCalls k hk (xs.length / k + xs.length % k)]
        conv => lhs; unfold kFoldCount
        simp only [h, ↓reduceDIte]
      rw [hcnt]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  | case2 s xs h hge ih =>
      have hplen : (kPass comp k hk s xs).length = xs.length / k + xs.length % k :=
        kPass_length comp k hk s xs
      have hcnt : kCalls k xs.length = xs.length / k + kCalls k (xs.length / k + xs.length % k) := by
        rw [← kFoldCount_eq_kCalls k hk xs.length,
            ← kFoldCount_eq_kCalls k hk (xs.length / k + xs.length % k)]
        conv => lhs; unfold kFoldCount
        simp only [h, ↓reduceDIte]
      rw [ih, hplen, hcnt]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.add_assoc s _ _ ▸ h2⟩
      · intro ⟨_, h2⟩
        exact ⟨Nat.le_of_not_lt hge, (Nat.add_assoc s _ _).symm ▸ h2⟩
  | case3 xs h h2 =>
      have hc1 : kCalls k xs.length = 1 := by
        rw [← kFoldCount_eq_kCalls k hk xs.length]
        conv => lhs; unfold kFoldCount
        simp only [h, ↓reduceDIte, h2, ↓reduceIte]
      simp only [Option.isSome_some, true_iff]; omega
  | case4 s xs h h2 hne =>
      have hc1 : kCalls k xs.length = 1 := by
        rw [← kFoldCount_eq_kCalls k hk xs.length]
        conv => lhs; unfold kFoldCount
        simp only [h, ↓reduceDIte, h2, ↓reduceIte]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  | case5 s xs h h2 =>
      have hc0 : kCalls k xs.length = 0 := by simp [kCalls, show xs.length ≤ 1 by omega]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega

/-! ### 2. Information-theoretic lower bound: EVERY `≤ k`-ary tree uses `≥ kCalls k m` calls -/

/-- Arbitrary reduction tree of compression calls. -/
inductive FoldTree where
  | leaf : FoldTree
  | node : List FoldTree → FoldTree

mutual
  def FoldTree.Valid (k : Nat) : FoldTree → Prop
    | .leaf => True
    | .node cs => 2 ≤ cs.length ∧ cs.length ≤ k ∧ FoldTree.ValidList k cs
  def FoldTree.ValidList (k : Nat) : List FoldTree → Prop
    | [] => True
    | c :: cs => c.Valid k ∧ FoldTree.ValidList k cs
end

mutual
  def FoldTree.leaves : FoldTree → Nat
    | .leaf => 1
    | .node cs => FoldTree.leavesList cs
  def FoldTree.leavesList : List FoldTree → Nat
    | [] => 0
    | c :: cs => c.leaves + FoldTree.leavesList cs
end

mutual
  def FoldTree.calls : FoldTree → Nat
    | .leaf => 0
    | .node cs => 1 + FoldTree.callsList cs
  def FoldTree.callsList : List FoldTree → Nat
    | [] => 0
    | c :: cs => c.calls + FoldTree.callsList cs
end

mutual
  theorem FoldTree.leaves_le_calls (k : Nat) (hk : 2 ≤ k) :
      ∀ t : FoldTree, t.Valid k → 1 ≤ t.leaves ∧ t.leaves - 1 ≤ (k - 1) * t.calls
    | .leaf, _ => by simp [FoldTree.leaves, FoldTree.calls]
    | .node cs, ⟨h2, hle, hvl⟩ => by
        have ⟨hL1, hL2⟩ := FoldTree.leavesList_le_calls k hk cs hvl
        simp only [FoldTree.leaves, FoldTree.calls, Nat.mul_add, Nat.mul_one]
        omega

  theorem FoldTree.leavesList_le_calls (k : Nat) (hk : 2 ≤ k) :
      ∀ cs : List FoldTree, FoldTree.ValidList k cs →
        cs.length ≤ FoldTree.leavesList cs ∧
        FoldTree.leavesList cs ≤ cs.length + (k - 1) * FoldTree.callsList cs
    | [], _ => by simp [FoldTree.leavesList, FoldTree.callsList]
    | c :: cs, ⟨hc, hcs⟩ => by
        have ⟨h1, h2⟩ := FoldTree.leaves_le_calls k hk c hc
        have ⟨h3, h4⟩ := FoldTree.leavesList_le_calls k hk cs hcs
        simp only [FoldTree.leavesList, FoldTree.callsList, List.length_cons, Nat.mul_add]
        omega
end

/-- Exact information-theoretic optimality: NO `≤ k`-ary reduction tree on `m` leaves
can use fewer than `kCalls k m` compressions (which carry-greedy `kFold` attains!). -/
theorem kCalls_optimal_lower_bound {k : Nat} (hk : 2 ≤ k) (t : FoldTree) (hv : t.Valid k) :
    kCalls k t.leaves ≤ t.calls := by
  unfold kCalls
  split
  · exact Nat.zero_le _
  · have ⟨_, hbound⟩ := FoldTree.leaves_le_calls k hk t hv
    have hmul : t.leaves + k - 3 < (k - 1) * (t.calls + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hlt := Nat.div_lt_of_lt_mul hmul
    omega

/-- Naive round-greedy folding (which compresses leftover `r ≥ 2` elements within the same
round instead of carrying them) is STRICTLY suboptimal at `(k = 3, m = 5)`. -/
def roundGreedyCalls (k : Nat) (hk : 2 ≤ k) (m : Nat) : Nat :=
  if _h : 2 ≤ m then
    (m / k + if 2 ≤ m % k then 1 else 0) +
      roundGreedyCalls k hk (m / k + if 1 ≤ m % k then 1 else 0)
  else 0
termination_by m
decreasing_by
  have hdm : k * (m / k) + m % k = m := Nat.div_add_mod m k
  split
  · by_cases hq : m / k = 0
    · rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; omega
    · have hmul : 2 * (m / k) ≤ k * (m / k) := Nat.mul_le_mul_right (m / k) hk
      omega
  · by_cases hq : m / k = 0
    · rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; omega
    · have hmul : 2 * (m / k) ≤ k * (m / k) := Nat.mul_le_mul_right (m / k) hk
      omega

theorem carry_greedy_beats_round_greedy :
    kFoldCount 3 (by decide) 5 = 2 ∧ roundGreedyCalls 3 (by decide) 5 = 3 := by
  constructor
  · rw [kFoldCount_eq_kCalls]; decide
  · unfold roundGreedyCalls; simp only [show 2 ≤ 5 by decide, ↓reduceDIte]
    unfold roundGreedyCalls; simp only [show 2 ≤ 5 / 3 + (if 1 ≤ 5 % 3 then 1 else 0) by decide, ↓reduceDIte]
    unfold roundGreedyCalls; simp only [show ¬ (2 ≤ (5 / 3 + (if 1 ≤ 5 % 3 then 1 else 0)) / 3 +
      (if 1 ≤ (5 / 3 + (if 1 ≤ 5 % 3 then 1 else 0)) % 3 then 1 else 0)) by decide, ↓reduceDIte]
    decide

/-! ### 3. Universal `k`-ary collision extraction -/

/-- Universal honest-target collision extraction for carry-greedy `kFold` (`∀ k ≥ 2`). -/
theorem kFold_collision_extract {N : Type} (comp : Nat → List N → N) (k : Nat) (hk : 2 ≤ k)
    (dflt : N) :
    ∀ (s : Nat) (xs ys : List N),
      xs.length = ys.length → 2 ≤ xs.length → xs ≠ ys →
      kFold comp k hk dflt s xs = kFold comp k hk dflt s ys →
      ∃ st g' g, s ≤ st ∧ st < s + kCalls k xs.length ∧
        kTrace comp k hk s ys st = some g ∧
        2 ≤ g.length ∧ g.length ≤ k ∧ g'.length = g.length ∧
        g' ≠ g ∧ comp st g' = comp st g := by
  intro s xs
  fun_induction kFold comp k hk dflt s xs with
  | case1 s xs h ih =>
      intro ys hlen _ hne heq
      have hy : k < ys.length := by omega
      have hys_unfold : kFold comp k hk dflt s ys =
          kFold comp k hk dflt (s + ys.length / k) (kPass comp k hk s ys) := by
        conv => lhs; unfold kFold
        simp only [hy, ↓reduceDIte]
      rw [hys_unfold] at heq
      have hcnt : kCalls k xs.length = xs.length / k + kCalls k (xs.length / k + xs.length % k) := by
        rw [← kFoldCount_eq_kCalls k hk xs.length,
            ← kFoldCount_eq_kCalls k hk (xs.length / k + xs.length % k)]
        conv => lhs; unfold kFoldCount
        simp only [h, ↓reduceDIte]
      rcases kPass_diff comp k hk s xs ys hlen hne with
          hnext_ne | ⟨st, g', g, h1, h2, htr, hgl, hg'l, hdiff, hcol⟩
      · have hplen : (kPass comp k hk s xs).length = (kPass comp k hk s ys).length := by
          rw [kPass_length, kPass_length, hlen]
        have hpge2 : 2 ≤ (kPass comp k hk s xs).length := by
          rw [kPass_length]; exact next_ge_two hk h
        have hheq : kFold comp k hk dflt (s + xs.length / k) (kPass comp k hk s xs) =
                    kFold comp k hk dflt (s + xs.length / k) (kPass comp k hk s ys) := by
          simpa [hlen] using heq
        rcases ih (kPass comp k hk s ys) hplen hpge2 hnext_ne hheq with
            ⟨st, g', g, h1, h2, htr, hgl2, hglk, hg'l, hdiff, hcol⟩
        rw [kPass_length] at h2
        refine ⟨st, g', g, Nat.le_trans (Nat.le_add_right _ _) h1, by rw [hcnt]; omega, ?_, hgl2, hglk, hg'l, hdiff, hcol⟩
        conv => lhs; unfold kTrace
        have hnotlt : ¬ st < s + ys.length / k := by rw [← hlen]; omega
        simp only [hy, ↓reduceDIte, hnotlt, ↓reduceIte]
        simpa [hlen] using htr
      · refine ⟨st, g', g, h1, by omega, ?_, by omega, by omega, by omega, hdiff, hcol⟩
        conv => lhs; unfold kTrace
        have hlt : st < s + ys.length / k := by rw [← hlen]; omega
        simp only [hy, ↓reduceDIte, hlt, ↓reduceIte]
        exact htr
  | case2 s xs h h2 =>
      intro ys hlen _ hne heq
      have hy : ¬ k < ys.length := by omega
      have hy2 : 2 ≤ ys.length := by omega
      have hys_unfold : kFold comp k hk dflt s ys = comp s ys := by
        conv => lhs; unfold kFold
        simp only [hy, ↓reduceDIte, hy2, ↓reduceIte]
      rw [hys_unfold] at heq
      have hc1 : kCalls k xs.length = 1 := by
        rw [← kFoldCount_eq_kCalls k hk xs.length]
        conv => lhs; unfold kFoldCount
        simp only [h, ↓reduceDIte, h2, ↓reduceIte]
      refine ⟨s, xs, ys, Nat.le_refl _, by omega, ?_, hy2, by omega, hlen, hne, heq⟩
      conv => lhs; unfold kTrace
      simp only [hy, ↓reduceDIte, hy2, ↓reduceIte]
  | case3 s xs h h2 =>
      intro ys _ hge2 _ _
      omega

/-! ### 4. Horner `GF(2^8)` Multi-Arity Parity Lock & Exact `k ≤ 8` Sharpness -/

/-- Branch-free Horner `GF(2^8)` parity word `⊕_{j=0}^{k-1} x^j · c_j` for ANY arity `k`. -/
def gfHornerParity : List Node128B → Node128B
  | []      => zeroB
  | c :: cs => xorB c (xtimeB (gfHornerParity cs))

private theorem bv8_xor_assoc_comm (a b c d : BitVec 8) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc b c d, BitVec.xor_comm b c,
      BitVec.xor_assoc c b d, ← BitVec.xor_assoc]

private theorem bv8_xor_zero_eq (a b : BitVec 8) : a ^^^ b = 0#8 → a = b := by
  intro h
  have := congrArg (· ^^^ b) h
  simpa [BitVec.xor_assoc] using this

theorem gfHornerParity_xor : ∀ (xs ys : List Node128B),
    xs.length = ys.length →
    xorB (gfHornerParity xs) (gfHornerParity ys) =
      gfHornerParity (List.zipWith xorB xs ys)
  | [], [], _ => by funext i; simp [gfHornerParity, zeroB, xorB]
  | x :: xs, y :: ys, hlen => by
      have hrl : xs.length = ys.length := by simp at hlen; omega
      funext i
      have ih := congrFun (gfHornerParity_xor xs ys hrl) i
      simp only [gfHornerParity, List.zipWith_cons_cons, xorB, xtimeB] at ih ⊢
      rw [← ih, xtime8_xor]
      exact bv8_xor_assoc_comm _ _ _ _

/-- Bytewise Horner parity of a subset mask `mask` times a single byte difference `δ`. -/
def gfHornerMask8 : List Bool → BitVec 8 → BitVec 8
  | [], _ => 0#8
  | b :: bs, δ => (if b then δ else 0#8) ^^^ xtime8 (gfHornerMask8 bs δ)

theorem gfHornerParity_masked (δ : Node128B) : ∀ (mask : List Bool),
    gfHornerParity (mask.map fun b => if b then δ else zeroB) =
      fun i => gfHornerMask8 mask (δ i)
  | [] => by funext i; rfl
  | b :: bs => by
      funext i
      have ih := congrFun (gfHornerParity_masked δ bs) i
      cases b <;> simp [gfHornerParity, gfHornerMask8, xorB, xtimeB, zeroB, ih]

/-- Standard `GF(2^8)` multiply (`x^8 + x^4 + x^3 + x + 1`, poly `0x1B`). -/
def gfMul8 (a b : BitVec 8) : BitVec 8 :=
  let rec go : Nat → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8
    | 0, _, _, acc => acc
    | n + 1, x, y, acc =>
        go n (xtime8 x) (y >>> 1) (if y.getLsbD 0 then acc ^^^ x else acc)
  go 8 b a 0#8

private theorem gfMul8_xtime_left (a b : BitVec 8) :
    gfMul8 (xtime8 a) b = xtime8 (gfMul8 a b) := by
  -- Both sides are GF(2)-linear in `b`; verify on all 8 basis bits by checking
  -- linearity + 8 basis evaluations (`256 * 8 = 2048` steps, instant!).
  have hlin : ∀ (f : BitVec 8 → BitVec 8),
      (∀ x y, f (x ^^^ y) = f x ^^^ f y) →
      (∀ k : Fin 8, f (1#8 <<< k.val) = 0#8) →
      ∀ x, f x = 0#8 := by
    intro f hf hbasis x
    have hx : x =
        (if x.getLsbD 0 then 1#8 <<< 0 else 0#8) ^^^
        (if x.getLsbD 1 then 1#8 <<< 1 else 0#8) ^^^
        (if x.getLsbD 2 then 1#8 <<< 2 else 0#8) ^^^
        (if x.getLsbD 3 then 1#8 <<< 3 else 0#8) ^^^
        (if x.getLsbD 4 then 1#8 <<< 4 else 0#8) ^^^
        (if x.getLsbD 5 then 1#8 <<< 5 else 0#8) ^^^
        (if x.getLsbD 6 then 1#8 <<< 6 else 0#8) ^^^
        (if x.getLsbD 7 then 1#8 <<< 7 else 0#8) := by
      revert x; decide
    have hf0 : f 0#8 = 0#8 := by
      have h00 := hf 0#8 0#8
      simp only [BitVec.xor_self] at h00
      have hcancel := congrArg (· ^^^ f 0#8) h00
      simpa [BitVec.xor_assoc] using hcancel.symm
    have hbit : ∀ (k : Fin 8) (c : Bool), f (if c then 1#8 <<< k.val else 0#8) = 0#8 := by
      intro k c; cases c <;> simp [hf0, hbasis k]
    rw [hx]
    simp only [hf, hbit ⟨0, by decide⟩, hbit ⟨1, by decide⟩, hbit ⟨2, by decide⟩,
               hbit ⟨3, by decide⟩, hbit ⟨4, by decide⟩, hbit ⟨5, by decide⟩,
               hbit ⟨6, by decide⟩, hbit ⟨7, by decide⟩, BitVec.xor_self]
  -- Prove gfMul8 is XOR-linear in its 2nd argument (`go` invariant).
  have hgo_xor : ∀ n x y1 y2 a1 a2,
      gfMul8.go n (x ^^^ y1) y2 (a1 ^^^ a2) =
        gfMul8.go n x y2 a1 ^^^ gfMul8.go n y1 y2 a2 := by
    intro n
    induction n with
    | zero => intro x y1 y2 a1 a2; rfl
    | succ n ih =>
        intro x y1 y2 a1 a2
        simp only [gfMul8.go, xtime8_xor]
        cases y2.getLsbD 0
        · exact ih _ _ _ _ _
        · simp only [↓reduceIte]
          rw [bv8_xor_assoc_comm a1 a2 x y1]
          exact ih _ _ _ _ _
  have hmul_xor : ∀ u v1 v2, gfMul8 u (v1 ^^^ v2) = gfMul8 u v1 ^^^ gfMul8 u v2 := by
    intro u v1 v2
    unfold gfMul8
    have := hgo_xor 8 v1 v2 u 0#8 0#8
    simpa using this
  have hbasis : ∀ (k : Fin 8), ∀ a : BitVec 8,
      gfMul8 (xtime8 a) (1#8 <<< k.val) ^^^ xtime8 (gfMul8 a (1#8 <<< k.val)) = 0#8 := by
    decide
  have h0 := hlin (fun v => gfMul8 (xtime8 a) v ^^^ xtime8 (gfMul8 a v))
    (fun v1 v2 => by
      rw [hmul_xor, hmul_xor, xtime8_xor]
      exact bv8_xor_assoc_comm _ _ _ _)
    (fun k => hbasis k a)
    b
  exact bv8_xor_zero_eq _ _ h0

private theorem gfMul8_xor_right (a b1 b2 : BitVec 8) :
    gfMul8 a (b1 ^^^ b2) = gfMul8 a b1 ^^^ gfMul8 a b2 := by
  have hgo : ∀ n x y1 y2 a1 a2,
      gfMul8.go n (x ^^^ y1) y2 (a1 ^^^ a2) =
        gfMul8.go n x y2 a1 ^^^ gfMul8.go n y1 y2 a2 := by
    intro n; induction n with
    | zero => intro _ _ _ _ _; rfl
    | succ n ih =>
        intro x y1 y2 a1 a2
        simp only [gfMul8.go, xtime8_xor]
        cases y2.getLsbD 0
        · exact ih _ _ _ _ _
        · simp only [↓reduceIte]; rw [bv8_xor_assoc_comm a1 a2 x y1]; exact ih _ _ _ _ _
  unfold gfMul8; simpa using hgo 8 b1 b2 a 0#8 0#8

private theorem gfMul8_zero_right (a : BitVec 8) : gfMul8 a 0#8 = 0#8 := by
  revert a; decide

private theorem gfMul8_one_left (b : BitVec 8) : gfMul8 1#8 b = b := by
  revert b; decide

/-- Left-multiplication in `GF(2^8)` is associative: `gfMul8 a (gfMul8 b c) = gfMul8 (gfMul8 a b) c`. -/
private theorem gfMul8_assoc (a b c : BitVec 8) :
    gfMul8 a (gfMul8 b c) = gfMul8 (gfMul8 a b) c := by
  -- Prove by XOR-linearity in `c` + checking the 8 basis vectors (`256*8` per step? Even faster:
  -- check XOR-linearity in `b` AND `c` via the `go` loop over `a`'s 8 bits!).
  have hstep : ∀ n x y acc,
      gfMul8 (gfMul8.go n x y acc) c =
        gfMul8.go n (gfMul8 x c) y (gfMul8 acc c) := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
        intro x y acc
        simp only [gfMul8.go]
        rw [ih, gfMul8_xtime_left]
        cases y.getLsbD 0
        · rfl
        · simp only [↓reduceIte]
          -- Need gfMul8 (acc ^^^ x) c = gfMul8 acc c ^^^ gfMul8 x c
          -- Prove left-XOR linearity directly from `go`!
          have hleft : ∀ u1 u2, gfMul8 (u1 ^^^ u2) c = gfMul8 u1 c ^^^ gfMul8 u2 c := by
            intro u1 u2
            have hg : ∀ m z w1 w2 r1 r2,
                gfMul8.go m z (w1 ^^^ w2) (r1 ^^^ r2) =
                  gfMul8.go m z w1 r1 ^^^ gfMul8.go m z w2 r2 := by
              intro m; induction m with
              | zero => intro _ _ _ _ _; rfl
              | succ m ihm =>
                  intro z w1 w2 r1 r2
                  simp only [gfMul8.go]
                  have hlsb : (w1 ^^^ w2).getLsbD 0 = (w1.getLsbD 0 != w2.getLsbD 0) := by
                    simp
                  have hshr : (w1 ^^^ w2) >>> 1 = (w1 >>> 1) ^^^ (w2 >>> 1) := by
                    apply BitVec.eq_of_getLsbD_eq; intro idx
                    simp [BitVec.getLsbD_ushiftRight]
                  rw [hlsb, hshr]
                  cases h1 : w1.getLsbD 0 <;> cases h2 : w2.getLsbD 0
                  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    exact ihm _ _ _ _ _
                  · simp only [bne, Bool.false_beq, Bool.false_eq_true, ↓reduceIte]
                    rw [BitVec.xor_assoc]; exact ihm _ _ _ _ _
                  · simp only [bne, Bool.true_beq, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                    have hrew : (r1 ^^^ r2) ^^^ z = (r1 ^^^ z) ^^^ r2 := by
                      rw [BitVec.xor_assoc, BitVec.xor_comm r2 z, ← BitVec.xor_assoc]
                    rw [hrew]; exact ihm _ _ _ _ _
                  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    have hcancel : (r1 ^^^ z) ^^^ (r2 ^^^ z) = r1 ^^^ r2 := by
                      rw [bv8_xor_assoc_comm, BitVec.xor_self, BitVec.xor_zero]
                    rw [← hcancel]; exact ihm _ _ _ _ _
            unfold gfMul8; simpa using hg 8 c u1 u2 0#8 0#8
          rw [hleft]
  have hzero_left : ∀ x : BitVec 8, gfMul8 0#8 x = 0#8 := by decide
  have h := hstep 8 b a 0#8
  rw [hzero_left c] at h
  exact h.symm

/-- Depth-16 nibble lookup for the exact `GF(2^8)` (`0x11B`) multiplicative inverse
(zero recursion depth overhead during kernel `decide`). -/
private def invRow (hi : Nat) (lo : Nat) : Nat :=
  match hi with
  | 0  => match lo with | 0=>0x00 | 1=>0x01 | 2=>0x8D | 3=>0xF6 | 4=>0xCB | 5=>0x52 | 6=>0x7B | 7=>0xD1 | 8=>0xE8 | 9=>0x4F | 10=>0x29 | 11=>0xC0 | 12=>0xB0 | 13=>0xE1 | 14=>0xE5 | _=>0xC7
  | 1  => match lo with | 0=>0x74 | 1=>0xB4 | 2=>0xAA | 3=>0x4B | 4=>0x99 | 5=>0x2B | 6=>0x60 | 7=>0x5F | 8=>0x58 | 9=>0x3F | 10=>0xFD | 11=>0xCC | 12=>0xFF | 13=>0x40 | 14=>0xEE | _=>0xB2
  | 2  => match lo with | 0=>0x3A | 1=>0x6E | 2=>0x5A | 3=>0xF1 | 4=>0x55 | 5=>0x4D | 6=>0xA8 | 7=>0xC9 | 8=>0xC1 | 9=>0x0A | 10=>0x98 | 11=>0x15 | 12=>0x30 | 13=>0x44 | 14=>0xA2 | _=>0xC2
  | 3  => match lo with | 0=>0x2C | 1=>0x45 | 2=>0x92 | 3=>0x6C | 4=>0xF3 | 5=>0x39 | 6=>0x66 | 7=>0x42 | 8=>0xF2 | 9=>0x35 | 10=>0x20 | 11=>0x6F | 12=>0x77 | 13=>0xBB | 14=>0x59 | _=>0x19
  | 4  => match lo with | 0=>0x1D | 1=>0xFE | 2=>0x37 | 3=>0x67 | 4=>0x2D | 5=>0x31 | 6=>0xF5 | 7=>0x69 | 8=>0xA7 | 9=>0x64 | 10=>0xAB | 11=>0x13 | 12=>0x54 | 13=>0x25 | 14=>0xE9 | _=>0x09
  | 5  => match lo with | 0=>0xED | 1=>0x5C | 2=>0x05 | 3=>0xCA | 4=>0x4C | 5=>0x24 | 6=>0x87 | 7=>0xBF | 8=>0x18 | 9=>0x3E | 10=>0x22 | 11=>0xF0 | 12=>0x51 | 13=>0xEC | 14=>0x61 | _=>0x17
  | 6  => match lo with | 0=>0x16 | 1=>0x5E | 2=>0xAF | 3=>0xD3 | 4=>0x49 | 5=>0xA6 | 6=>0x36 | 7=>0x43 | 8=>0xF4 | 9=>0x47 | 10=>0x91 | 11=>0xDF | 12=>0x33 | 13=>0x93 | 14=>0x21 | _=>0x3B
  | 7  => match lo with | 0=>0x79 | 1=>0xB7 | 2=>0x97 | 3=>0x85 | 4=>0x10 | 5=>0xB5 | 6=>0xBA | 7=>0x3C | 8=>0xB6 | 9=>0x70 | 10=>0xD0 | 11=>0x06 | 12=>0xA1 | 13=>0xFA | 14=>0x81 | _=>0x82
  | 8  => match lo with | 0=>0x83 | 1=>0x7E | 2=>0x7F | 3=>0x80 | 4=>0x96 | 5=>0x73 | 6=>0xBE | 7=>0x56 | 8=>0x9B | 9=>0x9E | 10=>0x95 | 11=>0xD9 | 12=>0xF7 | 13=>0x02 | 14=>0xB9 | _=>0xA4
  | 9  => match lo with | 0=>0xDE | 1=>0x6A | 2=>0x32 | 3=>0x6D | 4=>0xD8 | 5=>0x8A | 6=>0x84 | 7=>0x72 | 8=>0x2A | 9=>0x14 | 10=>0x9F | 11=>0x88 | 12=>0xF9 | 13=>0xDC | 14=>0x89 | _=>0x9A
  | 10 => match lo with | 0=>0xFB | 1=>0x7C | 2=>0x2E | 3=>0xC3 | 4=>0x8F | 5=>0xB8 | 6=>0x65 | 7=>0x48 | 8=>0x26 | 9=>0xC8 | 10=>0x12 | 11=>0x4A | 12=>0xCE | 13=>0xE7 | 14=>0xD2 | _=>0x62
  | 11 => match lo with | 0=>0x0C | 1=>0xE0 | 2=>0x1F | 3=>0xEF | 4=>0x11 | 5=>0x75 | 6=>0x78 | 7=>0x71 | 8=>0xA5 | 9=>0x8E | 10=>0x76 | 11=>0x3D | 12=>0xBD | 13=>0xBC | 14=>0x86 | _=>0x57
  | 12 => match lo with | 0=>0x0B | 1=>0x28 | 2=>0x2F | 3=>0xA3 | 4=>0xDA | 5=>0xD4 | 6=>0xE4 | 7=>0x0F | 8=>0xA9 | 9=>0x27 | 10=>0x53 | 11=>0x04 | 12=>0x1B | 13=>0xFC | 14=>0xAC | _=>0xE6
  | 13 => match lo with | 0=>0x7A | 1=>0x07 | 2=>0xAE | 3=>0x63 | 4=>0xC5 | 5=>0xDB | 6=>0xE2 | 7=>0xEA | 8=>0x94 | 9=>0x8B | 10=>0xC4 | 11=>0xD5 | 12=>0x9D | 13=>0xF8 | 14=>0x90 | _=>0x6B
  | 14 => match lo with | 0=>0xB1 | 1=>0x0D | 2=>0xD6 | 3=>0xEB | 4=>0xC6 | 5=>0x0E | 6=>0xCF | 7=>0xAD | 8=>0x08 | 9=>0x4E | 10=>0xD7 | 11=>0xE3 | 12=>0x5D | 13=>0x50 | 14=>0x1E | _=>0xB3
  | _  => match lo with | 0=>0x5B | 1=>0x23 | 2=>0x38 | 3=>0x34 | 4=>0x68 | 5=>0x46 | 6=>0x03 | 7=>0x8C | 8=>0xDD | 9=>0x9C | 10=>0x7D | 11=>0xA0 | 12=>0xCD | 13=>0x1A | 14=>0x41 | _=>0x1C

def gfInv8 (a : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (invRow (a.toNat / 16) (a.toNat % 16))

private theorem gfMul8_inv_left : ∀ a : BitVec 8, a ≠ 0#8 → gfMul8 (gfInv8 a) a = 1#8 := by
  decide

/-- Product of ANY two nonzero bytes in `GF(2^8)` is nonzero (zero divisors impossible). -/
theorem gfMul8_ne_zero (a b : BitVec 8) (ha : a ≠ 0#8) (hb : b ≠ 0#8) :
    gfMul8 a b ≠ 0#8 := by
  intro h0
  have h1 := congrArg (gfMul8 (gfInv8 a)) h0
  rw [gfMul8_assoc, gfMul8_inv_left a ha, gfMul8_one_left, gfMul8_zero_right] at h1
  exact hb h1

private def maskFromByte (m : BitVec 8) : List Bool :=
  (List.finRange 8).map fun j => m.getLsbD j.val

private theorem gfHornerMask8_eq_gfMul8 (m δ : BitVec 8) :
    gfHornerMask8 (maskFromByte m) δ = gfMul8 m δ := by
  -- Both sides are XOR-linear in `δ`; check on the 8 basis bits of `δ` (`256 * 8`, instant!).
  have hhorner_xor : ∀ bs x y, gfHornerMask8 bs (x ^^^ y) = gfHornerMask8 bs x ^^^ gfHornerMask8 bs y := by
    intro bs; induction bs with
    | nil => intro _ _; simp [gfHornerMask8]
    | cons b t ih =>
        intro x y; simp only [gfHornerMask8, ih, xtime8_xor]
        cases b <;> simp [bv8_xor_assoc_comm]
  have hbasis : ∀ (k : Fin 8), ∀ a : BitVec 8,
      gfHornerMask8 (maskFromByte a) (1#8 <<< k.val) = gfMul8 a (1#8 <<< k.val) := by
    decide
  have hδ : δ =
      (if δ.getLsbD 0 then 1#8 <<< 0 else 0#8) ^^^
      (if δ.getLsbD 1 then 1#8 <<< 1 else 0#8) ^^^
      (if δ.getLsbD 2 then 1#8 <<< 2 else 0#8) ^^^
      (if δ.getLsbD 3 then 1#8 <<< 3 else 0#8) ^^^
      (if δ.getLsbD 4 then 1#8 <<< 4 else 0#8) ^^^
      (if δ.getLsbD 5 then 1#8 <<< 5 else 0#8) ^^^
      (if δ.getLsbD 6 then 1#8 <<< 6 else 0#8) ^^^
      (if δ.getLsbD 7 then 1#8 <<< 7 else 0#8) := by
    revert δ; decide
  have h0_h : gfHornerMask8 (maskFromByte m) 0#8 = 0#8 := by revert m; decide
  have hbit : ∀ (k : Fin 8) (c : Bool),
      gfHornerMask8 (maskFromByte m) (if c then 1#8 <<< k.val else 0#8) =
        gfMul8 m (if c then 1#8 <<< k.val else 0#8) := by
    intro k c; cases c
    · simp [h0_h, gfMul8_zero_right]
    · simp [hbasis k m]
  rw [hδ]
  simp only [hhorner_xor, gfMul8_xor_right, hbit ⟨0, by decide⟩, hbit ⟨1, by decide⟩,
             hbit ⟨2, by decide⟩, hbit ⟨3, by decide⟩, hbit ⟨4, by decide⟩,
             hbit ⟨5, by decide⟩, hbit ⟨6, by decide⟩, hbit ⟨7, by decide⟩]

private theorem mask_pad_zero (bs : List Bool) (δ : BitVec 8) :
    gfHornerMask8 (bs ++ [false]) δ = gfHornerMask8 bs δ := by
  induction bs with
  | nil => simp [gfHornerMask8, xtime8]
  | cons b t ih => simp [gfHornerMask8, ih]

private theorem mask_pad_replicate (bs : List Bool) (n : Nat) (δ : BitVec 8) :
    gfHornerMask8 (bs ++ List.replicate n false) δ = gfHornerMask8 bs δ := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ', ← List.append_assoc, mask_pad_zero, ih]

private def listToByte8 : List Bool → BitVec 8
  | [] => 0#8
  | b :: bs => (if b then 1#8 else 0#8) ||| (listToByte8 bs <<< 1)

private theorem maskFromByte_listToByte8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    maskFromByte (listToByte8 [b0, b1, b2, b3, b4, b5, b6, b7]) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  revert b0 b1 b2 b3 b4 b5 b6 b7; decide

private theorem listToByte8_ne_zero (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (h : (b0 || b1 || b2 || b3 || b4 || b5 || b6 || b7) = true) :
    listToByte8 [b0, b1, b2, b3, b4, b5, b6, b7] ≠ 0#8 := by
  revert h; revert b0 b1 b2 b3 b4 b5 b6 b7; decide

/-- For EVERY arity `k ≤ 8`, EVERY nonempty subset `mask` of children edited by the SAME
nonzero difference `δ ≠ zeroB` strictly changes `gfHornerParity` (zero single-child AND
zero equal-subset cancellations across all `2^k - 1` subsets!). -/
theorem gfHornerParity_equal_subset_activates (cs : List Node128B) (mask : List Bool) (δ : Node128B)
    (hlen : cs.length = mask.length) (hk : mask.length ≤ 8)
    (hnonempty : ∃ b ∈ mask, b = true) (hδ : δ ≠ zeroB) :
    gfHornerParity (List.zipWith (fun c b => if b then xorB c δ else c) cs mask) ≠
      gfHornerParity cs := by
  intro heq
  have hbyte : ∃ i : Fin 16, δ i ≠ 0#8 := Classical.byContradiction fun hall => by
    apply hδ; funext i
    exact Classical.byContradiction fun hne => hall ⟨i, hne⟩
  obtain ⟨i, hi⟩ := hbyte
  have hzip_len : (List.zipWith (fun c b => if b then xorB c δ else c) cs mask).length = cs.length := by
    simp [hlen]
  have hxor := gfHornerParity_xor (List.zipWith (fun c b => if b then xorB c δ else c) cs mask) cs hzip_len
  have hdiff_zip : List.zipWith xorB (List.zipWith (fun c b => if b then xorB c δ else c) cs mask) cs =
      mask.map (fun b => if b then δ else zeroB) := by
    clear heq hxor hzip_len hk hnonempty
    induction cs generalizing mask with
    | nil => cases mask <;> simp at hlen ⊢
    | cons c cr ih =>
        cases mask with
        | nil => simp at hlen
        | cons b br =>
            simp only [List.length_cons] at hlen
            simp only [List.zipWith_cons_cons, List.map_cons, ih br (by omega)]
            congr 1
            cases b
            · funext j; simp [xorB, zeroB]
            · funext j; simp only [↓reduceIte, xorB]
              rw [BitVec.xor_comm (c j) (δ j), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [heq, hdiff_zip, gfHornerParity_masked] at hxor
  have hzero : gfHornerMask8 mask (δ i) = 0#8 := by
    have h0 := congrFun hxor i
    simpa [xorB] using h0.symm
  let padded := mask ++ List.replicate (8 - mask.length) false
  have hp_len : padded.length = 8 := by simp [padded]; omega
  have hp_mem : ∃ b ∈ padded, b = true := by
    obtain ⟨b, hm, rfl⟩ := hnonempty
    exact ⟨true, List.mem_append_left _ hm, rfl⟩
  match hp_eq : padded with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      have hdisj : (b0 || b1 || b2 || b3 || b4 || b5 || b6 || b7) = true := by
        obtain ⟨b, hb, rfl⟩ := hp_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hm_ne : listToByte8 [b0, b1, b2, b3, b4, b5, b6, b7] ≠ 0#8 :=
        listToByte8_ne_zero b0 b1 b2 b3 b4 b5 b6 b7 hdisj
      have hnz := gfMul8_ne_zero (listToByte8 [b0, b1, b2, b3, b4, b5, b6, b7]) (δ i) hm_ne hi
      rw [← gfHornerMask8_eq_gfMul8, maskFromByte_listToByte8, ← hp_eq] at hnz
      rw [mask_pad_replicate mask (8 - mask.length) (δ i)] at hnz
      exact hnz hzero
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hp_len

/-- Exact sharpness of `k ≤ 8`: at `k = 9`, the AES polynomial `x^8 + x^4 + x^3 + x + 1`
gives a 5-child equal edit `{0, 1, 3, 4, 8}` whose Horner parity cancels to `zeroB`. -/
theorem gfHornerParity_sharp_k9 :
    let oneB : Node128B := fun _ => 1#8
    let mask9 : List Bool := [true, true, false, true, true, false, false, false, true]
    gfHornerParity (mask9.map fun b => if b then oneB else zeroB) = zeroB := by
  funext i
  rw [gfHornerParity_masked]
  dsimp only [zeroB]
  decide

/-! ### 5. `#150` Step-2 choices: `k = ⌊B_max/n⌋ - 1`, 0-indexed tree levels, & `rotl_bytes(4·i)` -/

/-- Branch-free Parity-Locked Fold arity formula (`#150` Item 2). -/
def foldArity (Bmax nBytes : Nat) : Nat := Bmax / nBytes - 1

/-- Canonical `(N, B_max)` arity and step-count anchors (64 B and 128 B blocks). -/
theorem kFold_canonical_anchors :
    foldArity 64 16 = 3 ∧ kCalls 3 16 = 8 ∧ kCalls 3 64 = 32 ∧
    foldArity 64 18 = 2 ∧ kCalls 2 18 = 17 ∧ kCalls 2 72 = 71 ∧
    foldArity 64 20 = 2 ∧ kCalls 2 18 = 17 ∧ kCalls 2 81 = 80 ∧
    foldArity 128 16 = 7 ∧ kCalls 7 16 = 3 ∧ kCalls 7 64 = 11 ∧
    foldArity 128 18 = 6 ∧ kCalls 6 18 = 4 ∧ kCalls 6 72 = 15 ∧
    foldArity 128 20 = 5 ∧ kCalls 5 18 = 5 ∧ kCalls 5 81 = 20 := by
  decide

private theorem kCalls_le_pred {k m : Nat} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    kCalls k m ≤ m - 1 := by
  simp only [kCalls, show ¬ (m ≤ 1) by omega, ↓reduceIte]
  have h1 : (m - 1) * 1 ≤ (m - 1) * (k - 1) := Nat.mul_le_mul_left (m - 1) (by omega)
  have hmul : m * (k - 1) = (m - 1) * (k - 1) + (k - 1) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  have hlt : m + k - 3 < (k - 1) * m := by
    rw [Nat.mul_comm]; omega
  have hd := Nat.div_lt_of_lt_mul hlt
  omega

/-- Tweak step-width safety for ALL `k ≥ 2`:
`0x7` (FORS fold) fits in 5 bits (`< 32`) for `k_FORS ≤ 18`;
`0xA` (WOTS fold) fits in 7 bits (`< 128`) for `L ≤ 81`. -/
theorem kFold_tweak_step_bounds :
    ∀ k, 2 ≤ k →
      (∀ m, m ≤ 18 → kCalls k m < 2 ^ 5) ∧
      (∀ m, m ≤ 81 → kCalls k m < 2 ^ 7) := by
  intro k hk
  constructor <;> intro m hm
  · by_cases h2 : 2 ≤ m
    · have := kCalls_le_pred hk h2; omega
    · simp [kCalls, show m ≤ 1 by omega]
  · by_cases h2 : 2 ≤ m
    · have := kCalls_le_pred hk h2; omega
    · simp [kCalls, show m ≤ 1 by omega]

/-- Uniform 0-indexed tree level (`lv ∈ [0, h)`, `pos < 2^(h - 1 - lv)`) to
1-based heap slot (`1 .. 2^h - 1`), leaving slot `0` unused (`#150` Choices 3 & 4). -/
def zeroIdxSlot (h lv pos : Nat) : Nat := 2 ^ (h - 1 - lv) + pos

theorem zeroIdxSlot_range {h lv pos : Nat} (hlv : lv < h) (hp : pos < 2 ^ (h - 1 - lv)) :
    1 ≤ zeroIdxSlot h lv pos ∧ zeroIdxSlot h lv pos < 2 ^ h := by
  unfold zeroIdxSlot
  have h1 : 1 ≤ 2 ^ (h - 1 - lv) := Nat.one_le_pow _ 2 (by decide)
  have h2 : 2 ^ (h - 1 - lv) + 2 ^ (h - 1 - lv) = 2 ^ (h - lv) := by
    rw [← Nat.two_mul, ← Nat.pow_succ', show (h - 1 - lv).succ = h - lv by omega]
  have h3 : 2 ^ (h - lv) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem zeroIdxSlot_injective {h lv1 pos1 lv2 pos2 : Nat}
    (hlv1 : lv1 < h) (hp1 : pos1 < 2 ^ (h - 1 - lv1))
    (hlv2 : lv2 < h) (hp2 : pos2 < 2 ^ (h - 1 - lv2))
    (heq : zeroIdxSlot h lv1 pos1 = zeroIdxSlot h lv2 pos2) :
    lv1 = lv2 ∧ pos1 = pos2 := by
  unfold zeroIdxSlot at heq
  have hlv : lv1 = lv2 := Classical.byContradiction fun hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 2 ^ ((h - 1 - lv2) + 1) ≤ 2 ^ (h - 1 - lv1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ', Nat.two_mul] at hle
      omega
    · have hle : 2 ^ ((h - 1 - lv1) + 1) ≤ 2 ^ (h - 1 - lv2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ', Nat.two_mul] at hle
      omega
  subst hlv
  exact ⟨rfl, by omega⟩

theorem zeroIdxSlot_surjective :
    ∀ (h j : Nat), 1 ≤ j → j < 2 ^ h →
      ∃ lv pos, lv < h ∧ pos < 2 ^ (h - 1 - lv) ∧ zeroIdxSlot h lv pos = j
  | 0, j, h1, hlt => by simp at hlt; omega
  | h + 1, j, h1, hlt => by
      by_cases hj : j = 1
      · refine ⟨h, 0, by omega, by simp, ?_⟩
        simp [zeroIdxSlot, hj]
      · have hj2 : 2 ≤ j := by omega
        have hhalf_lo : 1 ≤ j / 2 := by omega
        have hhalf_hi : j / 2 < 2 ^ h := by
          rw [Nat.pow_succ, Nat.mul_comm] at hlt; omega
        obtain ⟨lv, pos, hlv, hpos, heq⟩ := zeroIdxSlot_surjective h (j / 2) hhalf_lo hhalf_hi
        refine ⟨lv, 2 * pos + j % 2, by omega, ?_, ?_⟩
        · have hsub : h + 1 - 1 - lv = (h - 1 - lv) + 1 := by omega
          rw [hsub, Nat.pow_succ]
          omega
        · unfold zeroIdxSlot at heq ⊢
          have hsub : h + 1 - 1 - lv = (h - 1 - lv) + 1 := by omega
          rw [hsub, Nat.pow_succ]
          omega

/-- Bytewise cyclic left rotation of a 16-byte (`N = 128`) node by `s` bytes. -/
def rotlBytes16 (s : Nat) (x : Node128B) : Node128B :=
  fun i => x ⟨(i.val + s) % 16, Nat.mod_lt _ (by decide)⟩

/-- General `k`-child 4-byte-shifted parity `⊕_{i=0}^{k-1} rotl_bytes(c_i, 4·i)`. -/
def parityRotBytes4K (cs : List Node128B) : Node128B :=
  let rec go : Nat → List Node128B → Node128B
    | _, [] => zeroB
    | idx, c :: rest => xorB (rotlBytes16 (4 * idx) c) (go (idx + 1) rest)
  go 0 cs

/-- Devon's `#150` 4-byte-shifted parity for `k = 3`: `c0 ⊕ rotl_bytes(c1, 4) ⊕ rotl_bytes(c2, 8)`. -/
def parityRotBytes4 (c0 c1 c2 : Node128B) : Node128B :=
  xorB c0 (xorB (rotlBytes16 4 c1) (rotlBytes16 8 c2))

/-- A 16-byte node has a nonzero byte in an EVEN 32-bit word (`word 0` or `word 2`,
corresponding to BLAKE3 `mx` words `m[8], m[10], m[12], m[14]`). -/
def hasEvenWordNonzero (x : Node128B) : Prop :=
  ∃ i : Fin 16, (i.val / 4) % 2 = 0 ∧ x i ≠ 0#8

/-- Under `rotl_bytes(c_i, 4·i)` at `k = 3, n = 16`, EVERY nonzero 2-child bypass
(`Δc0 = 0`, `Δp = 0`) MUST activate at least one EVEN (`mx`) 32-bit word in `c1` or `c2`! -/
theorem rotlBytes4_bypass_forces_even_mx (dc1 dc2 : Node128B)
    (hdp : parityRotBytes4 zeroB dc1 dc2 = zeroB)
    (hne : dc1 ≠ zeroB ∨ dc2 ≠ zeroB) :
    hasEvenWordNonzero dc1 ∨ hasEvenWordNonzero dc2 := by
  have hrel : ∀ i : Fin 16, dc1 ⟨(i.val + 4) % 16, Nat.mod_lt _ (by decide)⟩ =
      dc2 ⟨(i.val + 8) % 16, Nat.mod_lt _ (by decide)⟩ := by
    intro i
    have h0 := congrFun hdp i
    simp only [parityRotBytes4, xorB, zeroB, rotlBytes16] at h0
    have h1 : dc1 ⟨(i.val + 4) % 16, Nat.mod_lt _ (by decide)⟩ ^^^
              dc2 ⟨(i.val + 8) % 16, Nat.mod_lt _ (by decide)⟩ = 0#8 := by
      simpa using h0
    exact bv8_xor_zero_eq _ _ h1
  have hshift : ∀ j : Fin 16, dc1 j = dc2 ⟨(j.val + 4) % 16, Nat.mod_lt _ (by decide)⟩ := by
    intro j
    let i : Fin 16 := ⟨(j.val + 12) % 16, Nat.mod_lt _ (by decide)⟩
    have hi := hrel i
    have hf1 : (⟨(i.val + 4) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = j := by
      apply Fin.ext; dsimp only [i]; omega
    have hf2 : (⟨(i.val + 8) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) =
        ⟨(j.val + 4) % 16, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext; dsimp only [i]; omega
    rw [hf1, hf2] at hi
    exact hi
  have hex : ∃ j : Fin 16, dc1 j ≠ 0#8 := by
    rcases hne with h1 | h2
    · exact Classical.byContradiction fun hall => by
        apply h1; funext j
        exact Classical.byContradiction fun hnj => hall ⟨j, hnj⟩
    · exact Classical.byContradiction fun hall => by
        apply h2; funext k
        let j : Fin 16 := ⟨(k.val + 12) % 16, Nat.mod_lt _ (by decide)⟩
        have hjk : (⟨(j.val + 4) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = k := by
          apply Fin.ext; dsimp only [j]; omega
        have hdj : dc1 j = 0#8 := Classical.byContradiction fun hnj => hall ⟨j, hnj⟩
        have hs := hshift j
        rw [hjk, hdj] at hs
        exact hs.symm
  obtain ⟨j, hj⟩ := hex
  by_cases he : (j.val / 4) % 2 = 0
  · exact Or.inl ⟨j, he, hj⟩
  · right
    let k : Fin 16 := ⟨(j.val + 4) % 16, Nat.mod_lt _ (by decide)⟩
    refine ⟨k, ?_, ?_⟩
    · dsimp only [k]; omega
    · rw [← hshift j]; exact hj

/-- Wraparound caution for uncapped `k ≥ 5` at `n = 16` (`B_max = 128` B):
`rotlBytes16 (4 * 4) x = rotlBytes16 0 x`, so applying the SAME nonzero edit `δ`
to BOTH child `0` and child `4` of any 5-child block cancels `parityRotBytes4K`
identically (unless fan-in is capped at `k ≤ 4` or paired with bytewise `xtime^i`). -/
theorem rotlBytes4_wraparound_at_k5 (x : Node128B) :
    rotlBytes16 (4 * 4) x = rotlBytes16 0 x := by
  funext i
  simp only [rotlBytes16]
  have heq : (⟨(i.val + 4 * 4) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) =
      ⟨(i.val + 0) % 16, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [heq]

theorem parityRotBytes4K_k5_cancel (c0 c1 c2 c3 c4 δ : Node128B) :
    parityRotBytes4K [xorB c0 δ, c1, c2, c3, xorB c4 δ] =
      parityRotBytes4K [c0, c1, c2, c3, c4] := by
  funext i
  simp only [parityRotBytes4K, parityRotBytes4K.go, xorB, zeroB, rotlBytes16]
  have h16 : (⟨(i.val + 4 * 4) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) =
      ⟨(i.val + 4 * 0) % 16, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [h16]
  -- Now `(c0[i] ^^^ δ[i]) ^^^ (c1[...] ^^^ (c2[...] ^^^ (c3[...] ^^^ ((c4[i] ^^^ δ[i]) ^^^ 0))))`
  -- cancels the two copies of `δ[i]` by XOR associativity/commutativity!
  generalize c0 ⟨(i.val + 4 * 0) % 16, _⟩ = a0
  generalize δ ⟨(i.val + 4 * 0) % 16, _⟩ = d
  generalize c1 ⟨(i.val + 4 * 1) % 16, _⟩ = a1
  generalize c2 ⟨(i.val + 4 * 2) % 16, _⟩ = a2
  generalize c3 ⟨(i.val + 4 * 3) % 16, _⟩ = a3
  generalize c4 ⟨(i.val + 4 * 0) % 16, _⟩ = a4
  simp only [BitVec.xor_zero]
  rw [BitVec.xor_assoc a0 d, BitVec.xor_comm d (a1 ^^^ (a2 ^^^ (a3 ^^^ (a4 ^^^ d)))),
      BitVec.xor_assoc a1, BitVec.xor_assoc a2, BitVec.xor_assoc a3,
      BitVec.xor_assoc a4 d d, BitVec.xor_self, BitVec.xor_zero]

#print axioms kFoldCount_eq_kCalls
#print axioms kTrace_isSome_iff
#print axioms kCalls_optimal_lower_bound
#print axioms carry_greedy_beats_round_greedy
#print axioms kFold_collision_extract
#print axioms gfMul8_ne_zero
#print axioms gfHornerParity_equal_subset_activates
#print axioms gfHornerParity_sharp_k9
#print axioms kFold_canonical_anchors
#print axioms kFold_tweak_step_bounds
#print axioms zeroIdxSlot_range
#print axioms zeroIdxSlot_injective
#print axioms zeroIdxSlot_surjective
#print axioms rotlBytes4_bypass_forces_even_mx
#print axioms rotlBytes4_wraparound_at_k5
#print axioms parityRotBytes4K_k5_cancel

end SlincsVNext.KFold
