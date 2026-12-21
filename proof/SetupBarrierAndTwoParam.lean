import ProfileAndRootBinding

/-!
SLINCS vNext Module 16: Finite Majority/Advice Lemmas, Unregistered-Slot Direct-Reduction
Barrier, and Exact Finite-Oracle `ω`-Capped Two-Parameter `(p, q)` `SM-TCR` Counting Bound.

Formally verifies (Mathlib-free, zero sorry, zero hidden seed-injectivity traps):
  Part A — Finite Combinatorial Majority & Advice Lemmas (scoped honestly):
    1. `two_choice_majority_pigeonhole` / `odd_domain_strict_zero_query_bias` /
       `imbalanced_zero_query_nonuniform_advantage`: elementary finite counting lemmas
       showing why 0-query 1-bit advice beats `1/2` on any imbalanced finite domain
       (circuit-size / memory-time tradeoffs of Bernstein–Lange 2012 lie outside this file).

  Part B — Unregistered-Slot Combinatorial Pigeonhole Barrier:
    2. `visited_budget_strictly_below_full_tree` & `direct_lazy_tcr_misses_unregistered_slot`:
       for ANY registration list `reg : List (Fin (U * C_pub))` of size
       `≤ U * C_top + Q_s * C_sign < U * C_pub`, proves constructively that there EXISTS a valid
       slot `t*` NOT in `reg` (the combinatorial pigeonhole underlying why a direct index-returning
       lazy-`SM-TCR` reduction cannot cover all `U * C_pub` tree slots without guessing, programming,
       or registering all `U * C_pub` slots).

  Part C — Non-Adaptive Finite Random-Oracle `ω`-Capped Two-Parameter `(p, q)` `SM-TCR` Bound:
    3. `omega_capped_matching_outputs_le_omega`: under the explicit `ω`-capped tweak multiplicity
       condition `∀ t, (targets.filter (fun r => r.1 == t)).length ≤ ω` (holding off SLINCS's
       explicit `BadSeed_ω` event, probability `≤ ε_seed(U, ω)` — NOT hidden!), any single query
       tweak `t` has at most `ω` matching registered targets and hence at most `ω` matching
       output values in `Fin M`.
    4. `two_param_omega_smtcr_oracle_count_bound`: **non-adaptive** bound over explicit
       `(Tweak × Input)` query lists `qs` carrying **modeling preconditions** `_hq_nodup : qs.Nodup`
       and `_hq_fresh : ∀ q ∈ qs, q ∉ targets.map (fun r => (r.1, r.2.1))` (justifying independent
       uniform ROM replies in `allFinTuples M qs.length`; unused by the combinatorial induction itself).
       Across ALL `M^q` uniform reply tuples, at most `q * ω * M ^ (q - 1)` hit ANY matching-tweak
       target (`≤ ω * q / M`, independent of `p`).
    5. `two_param_omega_independent_of_p_zero_at_q0`: degenerate `q = 0` sanity corollary
       (`allFinTuples M 0 = [[]]` yields `0` hits for `qs = []`).
-/
namespace SlincsVNext.SetupBarrierAndTwoParam
open SlincsVNext.ProfileAndRootBinding

/-! ### Part A: Finite Combinatorial Majority & Advice Lemmas -/

def countVal (b : Bool) (l : List Bool) : Nat :=
  (l.filter (· == b)).length

theorem count_true_add_false (l : List Bool) :
    countVal true l + countVal false l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases x <;> simp [countVal] at ih ⊢ <;> omega

theorem two_choice_majority_pigeonhole (l : List Bool) :
    l.length ≤ 2 * countVal true l ∨ l.length ≤ 2 * countVal false l := by
  have h := count_true_add_false l; omega

theorem odd_domain_strict_zero_query_bias (l : List Bool) (k : Nat) (hodd : l.length = 2 * k + 1) :
    k + 1 ≤ countVal true l ∨ k + 1 ≤ countVal false l := by
  have h := count_true_add_false l; omega

theorem imbalanced_zero_query_nonuniform_advantage (l : List Bool)
    (himb : countVal true l ≠ countVal false l) :
    l.length < 2 * countVal true l ∨ l.length < 2 * countVal false l := by
  have h := count_true_add_false l; omega

/-! ### Part B: Unregistered-Slot Direct-Reduction Barrier -/

theorem visited_budget_strictly_below_full_tree (U C_top C_pub Q_s C_sign : Nat)
    (hgt : C_top ≤ C_pub)
    (hgap : Q_s * C_sign < U * (C_pub - C_top)) :
    U * C_top + Q_s * C_sign < U * C_pub := by
  have hdist : U * C_top + U * (C_pub - C_top) = U * C_pub := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hgt]
  omega

theorem fin_list_missing_elem {M : Nat} (reg : List (Fin M)) (hsmall : reg.length < M) :
    ∃ slot : Fin M, slot ∉ reg := by
  have hlen_le : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
      l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
    intro α _ l1
    induction l1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
        intro l2 hnd1 hsub1
        rw [List.nodup_cons] at hnd1
        have ha : a ∈ l2 := hsub1 a (by simp)
        have hsub' : ∀ z ∈ t, z ∈ l2.erase a := by
          intro z hz
          have hne : z ≠ a := fun he => hnd1.1 (he ▸ hz)
          exact (List.mem_erase_of_ne hne).mpr (hsub1 z (by simp [hz]))
        have hrec := ih (l2.erase a) hnd1.2 hsub'
        have her : (l2.erase a).length + 1 = l2.length := by
          rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
        simp only [List.length_cons]; omega
  refine Classical.byContradiction fun hall => ?_
  have hcov : ∀ z ∈ List.finRange M, z ∈ reg := by
    intro z _
    refine Classical.byContradiction fun hnot => hall ⟨z, hnot⟩
  have hle := hlen_le (List.finRange M) reg (List.nodup_finRange M) hcov
  rw [List.length_finRange] at hle
  omega

/-- Direct index-returning `SM-TCR` reduction barrier: any reduction registering a list `reg`
of at most `U * C_top + Q_s * C_sign < U * C_pub` verification slots misses some valid slot `t*`,
so NO index `i < reg.length` satisfies `reg[i] = t*`. -/
theorem direct_lazy_tcr_misses_unregistered_slot (U C_top C_pub Q_s C_sign : Nat)
    (hgt : C_top ≤ C_pub)
    (hgap : Q_s * C_sign < U * (C_pub - C_top))
    (reg : List (Fin (U * C_pub)))
    (hreg_le : reg.length ≤ U * C_top + Q_s * C_sign) :
    ∃ slot : Fin (U * C_pub), ∀ (i : Nat) (hi : i < reg.length), reg[i]'hi ≠ slot := by
  have hlt : reg.length < U * C_pub :=
    Nat.lt_of_le_of_lt hreg_le (visited_budget_strictly_below_full_tree U C_top C_pub Q_s C_sign hgt hgap)
  obtain ⟨slot, hnot⟩ := fin_list_missing_elem reg hlt
  exact ⟨slot, fun i hi heq => hnot (heq ▸ List.getElem_mem hi)⟩

/-! ### Part C: Non-Adaptive Finite Random-Oracle `ω`-Capped Two-Parameter `(p, q)` `SM-TCR` Bound -/

/-- Whether a reply `y : Fin M` for a fresh non-target query at tweak `t` collides with ANY
registered target `(t, x_i, y_i)` in `targets`. -/
def hitsRegisteredTarget {Tweak Input : Type} [DecidableEq Tweak] {M : Nat}
    (targets : List (Tweak × Input × Fin M)) (t : Tweak) (y : Fin M) : Bool :=
  targets.any fun r => r.1 == t && r.2.2 == y

/-- Whether ANY of the `q` explicit `(Tweak × Input)` adversarial queries `qs` collides with ANY
matching-tweak target under uniform random-oracle reply tuple `ys`. -/
def anyQueryHitsTarget {Tweak Input : Type} [DecidableEq Tweak] {M : Nat}
    (targets : List (Tweak × Input × Fin M)) : List (Tweak × Input) → List (Fin M) → Bool
  | [], _ => false
  | _, [] => false
  | (t, _) :: ts, y :: ys => hitsRegisteredTarget targets t y || anyQueryHitsTarget targets ts ys

/-- Under the explicit `ω`-capped tweak multiplicity condition (holding off `BadSeed_ω`),
at most `ω` output values `y ∈ Fin M` hit a registered target at tweak `t`! -/
theorem omega_capped_matching_outputs_le_omega {Tweak Input : Type} [DecidableEq Tweak] {M ω : Nat}
    (targets : List (Tweak × Input × Fin M))
    (hcap : ∀ t : Tweak, (targets.filter fun r => r.1 == t).length ≤ ω)
    (t : Tweak) :
    (List.finRange M).countP (hitsRegisteredTarget targets t) ≤ ω := by
  have hcount_le_map : ∀ (l : List (Fin M)) (s : List (Fin M)),
      l.Nodup → l.countP (fun y => decide (y ∈ s)) ≤ s.length := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a tl ih =>
        intro s hnd
        rw [List.nodup_cons] at hnd
        simp only [List.countP_cons]
        by_cases ha : a ∈ s
        · simp only [ha, decide_true, ↓reduceIte]
          have hsub : tl.countP (fun y => decide (y ∈ s)) ≤ tl.countP (fun y => decide (y ∈ s.erase a)) := by
            have hmono : ∀ {α : Type} (xs : List α) (p1 p2 : α → Bool),
                (∀ x ∈ xs, p1 x = true → p2 x = true) → xs.countP p1 ≤ xs.countP p2 := by
              intro α xs p1 p2 himp
              induction xs with
              | nil => simp
              | cons z zs ihz =>
                  simp only [List.countP_cons]
                  have hrest := ihz (fun w hw => himp w (by simp [hw]))
                  cases hz1 : p1 z with
                  | false => cases p2 z <;> simp <;> omega
                  | true  => have hz2 := himp z (by simp) hz1; simp [hz2]; omega
            refine hmono tl _ _ fun x hx hxs => ?_
            have hne : x ≠ a := fun he => hnd.1 (he ▸ hx)
            rw [decide_eq_true_eq] at hxs ⊢
            exact (List.mem_erase_of_ne hne).mpr hxs
          have hrec := ih (s.erase a) hnd.2
          have her : (s.erase a).length + 1 = s.length := by
            rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
          omega
        · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih s hnd.2
  let matchingYs : List (Fin M) := (targets.filter fun r => r.1 == t).map (fun r => r.2.2)
  have heq_pred : hitsRegisteredTarget targets t = fun y => decide (y ∈ matchingYs) := by
    funext y
    cases h : decide (y ∈ matchingYs) with
    | true =>
        rw [decide_eq_true_eq] at h
        simp only [matchingYs, List.mem_map, List.mem_filter] at h
        obtain ⟨⟨t', x', y'⟩, ⟨hm, ht'⟩, hy'⟩ := h
        subst hy'
        simp only [hitsRegisteredTarget, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨t', x', y'⟩, hm, beq_iff_eq.mp ht', rfl⟩
    | false =>
        rw [decide_eq_false_iff_not] at h
        cases h2 : hitsRegisteredTarget targets t y with
        | false => rfl
        | true =>
            simp only [hitsRegisteredTarget, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
            obtain ⟨⟨t', x', y'⟩, hm, ht', hy'⟩ := h2
            subst ht'; subst hy'
            exfalso; apply h
            simp only [matchingYs, List.mem_map, List.mem_filter]
            exact ⟨⟨t', x', y'⟩, ⟨hm, beq_self_eq_true t'⟩, rfl⟩
  rw [heq_pred]
  have h1 := hcount_le_map (List.finRange M) matchingYs (List.nodup_finRange M)
  have hlen : matchingYs.length = (targets.filter fun r => r.1 == t).length := List.length_map _
  have h2 := hcap t
  omega

/-- **Non-Adaptive Finite Random-Oracle `ω`-Capped Two-Parameter `(p, q)` `SM-TCR` Bound:**
For ANY `p` registered target triples `targets : List (Tweak × Input × Fin M)` satisfying
`ω`-capped tweak multiplicity (`∀ t, count(t) ≤ ω`, holding off `BadSeed_ω`) and ANY fixed
list `qs : List (Tweak × Input)` (with `_hq_nodup` and `_hq_fresh` recorded as **modeling
preconditions** justifying independent uniform ROM replies in `allFinTuples M qs.length`,
not used by the combinatorial induction itself), across ALL `M^q` uniform reply tuples,
at most **`q * ω * M ^ (q - 1)`** hit ANY matching-tweak target (`≤ ω * q / M`, independent
of `p = targets.length`; non-adaptive fixed-query-list bound). -/
theorem two_param_omega_smtcr_oracle_count_bound
    {Tweak Input : Type} [DecidableEq Tweak] {M ω : Nat}
    (targets : List (Tweak × Input × Fin M))
    (hcap : ∀ t : Tweak, (targets.filter fun r => r.1 == t).length ≤ ω)
    (qs : List (Tweak × Input))
    (_hq_nodup : qs.Nodup)
    (_hq_fresh : ∀ q ∈ qs, q ∉ targets.map fun r => (r.1, r.2.1)) :
    (allFinTuples M qs.length).countP (anyQueryHitsTarget targets qs) ≤
      qs.length * ω * M ^ (qs.length - 1) := by
  induction qs with
  | nil => simp [allFinTuples, anyQueryHitsTarget]
  | cons q rest ih =>
      rcases q with ⟨t, x'⟩
      have ih := ih (List.nodup_cons.mp _hq_nodup).2 (fun r hr => _hq_fresh r (by simp [hr]))
      simp only [List.length_cons, allFinTuples, List.countP_flatMap]
      have hstep : ∀ y : Fin M,
          ((allFinTuples M rest.length).map (y :: ·)).countP (anyQueryHitsTarget targets ((t, x') :: rest)) ≤
          (if hitsRegisteredTarget targets t y then M ^ rest.length
           else (allFinTuples M rest.length).countP (anyQueryHitsTarget targets rest)) := by
        intro y
        rw [List.countP_map]
        cases hhit : hitsRegisteredTarget targets t y with
        | true =>
            have : (fun ys => anyQueryHitsTarget targets ((t, x') :: rest) (y :: ys)) = fun _ => true := by
              funext ys; simp [anyQueryHitsTarget, hhit]
            change (allFinTuples M rest.length).countP (fun ys => anyQueryHitsTarget targets ((t, x') :: rest) (y :: ys)) ≤ M ^ rest.length
            rw [this, List.countP_true, allFinTuples_length]; exact Nat.le_refl _
        | false =>
            have : (fun ys => anyQueryHitsTarget targets ((t, x') :: rest) (y :: ys)) = anyQueryHitsTarget targets rest := by
              funext ys; simp [anyQueryHitsTarget, hhit]
            change (allFinTuples M rest.length).countP (fun ys => anyQueryHitsTarget targets ((t, x') :: rest) (y :: ys)) ≤ _
            rw [this]; exact Nat.le_refl _
      have hsum_le : ∀ {α : Type} (l : List α) (f g : α → Nat),
          (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
        intro α l f g hle
        induction l with
        | nil => simp
        | cons x xs ihs =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := hle x (by simp)
            have h2 := ihs (fun y hy => hle y (by simp [hy]))
            omega
      have h1 := hsum_le (List.finRange M)
        (fun y => ((allFinTuples M rest.length).map (y :: ·)).countP (anyQueryHitsTarget targets ((t, x') :: rest)))
        (fun y => if hitsRegisteredTarget targets t y then M ^ rest.length
                  else (allFinTuples M rest.length).countP (anyQueryHitsTarget targets rest))
        (fun y _ => hstep y)
      have hif_sum : ∀ {α : Type} (l : List α) (p : α → Bool) (A B : Nat),
          (l.map fun x => if p x then A else B).sum ≤ l.countP p * A + l.length * B := by
        intro α l p A B
        induction l with
        | nil => simp
        | cons x xs ihs =>
            cases hp : p x <;> simp only [List.map_cons, List.sum_cons, List.countP_cons,
              List.length_cons, hp, ↓reduceIte, Bool.false_eq_true]
            · rw [Nat.add_mul, Nat.zero_mul, Nat.add_mul, Nat.one_mul]; omega
            · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
      have h2 := hif_sum (List.finRange M)
        (hitsRegisteredTarget targets t)
        (M ^ rest.length)
        ((allFinTuples M rest.length).countP (anyQueryHitsTarget targets rest))
      rw [List.length_finRange] at h2
      have hω := omega_capped_matching_outputs_le_omega targets hcap t
      have hmulω : (List.finRange M).countP (hitsRegisteredTarget targets t) * M ^ rest.length ≤
          ω * M ^ rest.length := Nat.mul_le_mul_right _ hω
      have hmulRest : M * (allFinTuples M rest.length).countP (anyQueryHitsTarget targets rest) ≤
          M * (rest.length * ω * M ^ (rest.length - 1)) := Nat.mul_le_mul_left M ih
      have hpow : M * (rest.length * ω * M ^ (rest.length - 1)) = rest.length * ω * M ^ rest.length := by
        cases hr : rest.length with
        | zero => simp
        | succ r =>
            simp only [Nat.add_sub_cancel, Nat.pow_succ]
            rw [Nat.mul_comm (M ^ r) M, ← Nat.mul_assoc, Nat.mul_comm M ((r + 1) * ω), Nat.mul_assoc]
      rw [hpow] at hmulRest
      have hrhs : (rest.length + 1) * ω * M ^ (rest.length + 1 - 1) =
          ω * M ^ rest.length + rest.length * ω * M ^ rest.length := by
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_comm]
      rw [hrhs]
      calc ((List.finRange M).map (List.countP (anyQueryHitsTarget targets ((t, x') :: rest)) ∘
              fun y => (allFinTuples M rest.length).map (y :: ·))).sum
          ≤ ((List.finRange M).map fun y =>
              if hitsRegisteredTarget targets t y then M ^ rest.length
              else (allFinTuples M rest.length).countP (anyQueryHitsTarget targets rest)).sum := h1
        _ ≤ (List.finRange M).countP (hitsRegisteredTarget targets t) * M ^ rest.length +
            M * (allFinTuples M rest.length).countP (anyQueryHitsTarget targets rest) := h2
        _ ≤ ω * M ^ rest.length + rest.length * ω * M ^ rest.length := Nat.add_le_add hmulω hmulRest

/-- Degenerate `q = 0` sanity corollary (`allFinTuples M 0 = [[]]` gives `0` hits on `qs = []`). -/
theorem two_param_omega_independent_of_p_zero_at_q0
    {Tweak Input : Type} [DecidableEq Tweak] {M ω : Nat}
    (targets : List (Tweak × Input × Fin M))
    (hcap : ∀ t : Tweak, (targets.filter fun r => r.1 == t).length ≤ ω) :
    (allFinTuples M 0).countP (anyQueryHitsTarget targets []) = 0 := by
  have h := two_param_omega_smtcr_oracle_count_bound targets hcap [] List.nodup_nil (by simp)
  simpa using h

#print axioms two_choice_majority_pigeonhole
#print axioms odd_domain_strict_zero_query_bias
#print axioms imbalanced_zero_query_nonuniform_advantage
#print axioms visited_budget_strictly_below_full_tree
#print axioms direct_lazy_tcr_misses_unregistered_slot
#print axioms omega_capped_matching_outputs_le_omega
#print axioms two_param_omega_smtcr_oracle_count_bound
#print axioms two_param_omega_independent_of_p_zero_at_q0

end SlincsVNext.SetupBarrierAndTwoParam
