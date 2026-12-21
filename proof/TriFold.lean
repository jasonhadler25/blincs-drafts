import ProfileCounts
/-!
Greedy 3-ary folding (Parity-Locked TriFold topology) for arbitrary list
length `m >= 1`: consumes 3-element groups per layer (or a final 2-element
pair), increments the step counter once per compression, uses exactly
`m / 2` compressions (`triCalls_eq_div2`), records the exact honest input
block at every step (`triTrace`), and extracts an honest-target
single-compression collision of matching arity (2 or 3) at `st < m / 2`.
-/
namespace SlincsVNext.Fold
open SlincsVNext.Counts

/-- One folding pass over a list: compress each 3-tuple sequentially from `s`. -/
def triPass {N : Type} (comp : Nat → List N → N) : Nat → List N → List N
  | s, a :: b :: c :: rest => comp s [a, b, c] :: triPass comp (s + 1) rest
  | _, rem => rem

/-- Honest 3-tuple input block evaluated at step `st` during one pass. -/
def triPassTrace {N : Type} : Nat → List N → Nat → Option (List N)
  | s, a :: b :: c :: rest, st =>
      if st = s then some [a, b, c] else triPassTrace (s + 1) rest st
  | _, _, _ => none

theorem triPass_length {N : Type} (comp : Nat → List N → N) :
    ∀ (s : Nat) (xs : List N),
      (triPass comp s xs).length = xs.length / 3 + xs.length % 3
  | _, [] => by simp [triPass]
  | _, [_] => by simp [triPass]
  | _, [_, _] => by simp [triPass]
  | s, _ :: _ :: _ :: rest => by
      simp only [triPass, List.length_cons, triPass_length comp (s + 1) rest]
      omega

theorem triPassTrace_none_of_lt {N : Type} :
    ∀ (s : Nat) (xs : List N) (st : Nat), st < s → triPassTrace s xs st = none
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | _, [_, _], _, _ => rfl
  | s, _ :: _ :: _ :: rest, st, hlt => by
      simp only [triPassTrace, show st ≠ s by omega, ↓reduceIte]
      exact triPassTrace_none_of_lt (s + 1) rest st (by omega)

theorem triPassTrace_none_of_ge {N : Type} :
    ∀ (s : Nat) (xs : List N) (st : Nat), s + xs.length / 3 ≤ st → triPassTrace s xs st = none
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | _, [_, _], _, _ => rfl
  | s, _ :: _ :: _ :: rest, st, hge => by
      simp only [List.length_cons] at hge
      simp only [triPassTrace, show st ≠ s by omega, ↓reduceIte]
      exact triPassTrace_none_of_ge (s + 1) rest st (by omega)

/-- Exact honest-target collision descent for one 3-ary pass: either the next-layer
lists differ, OR some step `s <= st < s + xs.length / 3` collides against the
exact honest 3-element input block `triPassTrace s ys st = some g`. -/
theorem triPass_diff {N : Type} (comp : Nat → List N → N) :
    ∀ (s : Nat) (xs ys : List N),
      xs.length = ys.length → xs ≠ ys →
      triPass comp s xs ≠ triPass comp s ys ∨
      ∃ st g' g, s ≤ st ∧ st < s + xs.length / 3 ∧
        triPassTrace s ys st = some g ∧ g.length = 3 ∧ g'.length = 3 ∧
        g' ≠ g ∧ comp st g' = comp st g
  | _, [], [], _, hne => absurd rfl hne
  | _, [x], [y], _, hne => Or.inl hne
  | _, [x1, x2], [y1, y2], _, hne => Or.inl hne
  | s, x1 :: x2 :: x3 :: xr, y1 :: y2 :: y3 :: yr, hlen, hne => by
      have hrl : xr.length = yr.length := by simp only [List.length_cons] at hlen; omega
      by_cases hg : [x1, x2, x3] = [y1, y2, y3]
      · simp only [List.cons.injEq, and_true] at hg
        obtain ⟨rfl, rfl, rfl⟩ := hg
        have hne_r : xr ≠ yr := fun h => hne (by rw [h])
        rcases triPass_diff comp (s + 1) xr yr hrl hne_r with
            hnext | ⟨st, g', g, h1, h2, htr, hgl, hg'l, hdiff, hcol⟩
        · exact Or.inl fun h => hnext (List.cons.inj h).2
        · refine Or.inr ⟨st, g', g, by omega, ?_, ?_, hgl, hg'l, hdiff, hcol⟩
          · simp only [List.length_cons]; omega
          · simp only [triPassTrace, show st ≠ s by omega, ↓reduceIte]; exact htr
      · by_cases hc : comp s [x1, x2, x3] = comp s [y1, y2, y3]
        · refine Or.inr ⟨s, [x1, x2, x3], [y1, y2, y3], Nat.le_refl _, ?_, ?_, rfl, rfl, hg, hc⟩
          · simp only [List.length_cons]; omega
          · simp only [triPassTrace, ↓reduceIte]
        · exact Or.inl fun h => hc (List.cons.inj h).1
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | _, [_], _ :: _ :: _, hlen, _ => by simp at hlen
  | _, _ :: _ :: _, [_], hlen, _ => by simp at hlen
  | _, [_, _], _ :: _ :: _ :: _, hlen, _ => by simp at hlen
  | _, _ :: _ :: _ :: _, [_, _], hlen, _ => by simp at hlen

/-- Complete greedy 3-ary fold starting at step counter `s`. -/
def triFold {N : Type} (defVal : N) (comp : Nat → List N → N) (s : Nat) (xs : List N) : N :=
  match xs with
  | [] => defVal
  | [x] => x
  | [x, y] => comp s [x, y]
  | a :: b :: c :: rest =>
      let n := (a :: b :: c :: rest).length / 3
      triFold defVal comp (s + n) (triPass comp s (a :: b :: c :: rest))
termination_by xs.length
decreasing_by
  rw [triPass_length]
  simp only [List.length_cons]
  omega

/-- Exact honest input block evaluated at step `st` during `triFold comp s xs`. -/
def triTrace {N : Type} (comp : Nat → List N → N) (s : Nat) (xs : List N) (st : Nat) : Option (List N) :=
  match xs with
  | [] => none
  | [_] => none
  | [x, y] => if st = s then some [x, y] else none
  | a :: b :: c :: rest =>
      let cur := a :: b :: c :: rest
      match triPassTrace s cur st with
      | some g => some g
      | none => triTrace comp (s + cur.length / 3) (triPass comp s cur) st
termination_by xs.length
decreasing_by
  rw [triPass_length]
  simp only [List.length_cons]
  omega

/-- Exact honest-target, arity-checked collision descent for the full greedy 3-ary fold:
any distinct equal-length inputs with the same folded root yield a single
compression collision against the exact honest trace block `triTrace comp s ys st = some g`
of valid arity `g.length = 2 ∨ g.length = 3` (matching `g'.length`) at `s <= st < s + xs.length / 2`. -/
theorem triFold_diff_col {N : Type} (defVal : N) (comp : Nat → List N → N)
    (s : Nat) (xs ys : List N) (hlen : xs.length = ys.length)
    (hne : xs ≠ ys) (heq : triFold defVal comp s xs = triFold defVal comp s ys) :
    ∃ st g' g, s ≤ st ∧ st < s + xs.length / 2 ∧
      triTrace comp s ys st = some g ∧ (g.length = 2 ∨ g.length = 3) ∧
      g'.length = g.length ∧ g' ≠ g ∧ comp st g' = comp st g := by
  match xs, ys with
  | [], [] => exact absurd rfl hne
  | [x], [y] =>
      unfold triFold at heq
      exact absurd (by rw [heq]) hne
  | [x1, x2], [y1, y2] =>
      unfold triFold at heq
      refine ⟨s, [x1, x2], [y1, y2], Nat.le_refl _, by simp, ?_, Or.inl rfl, rfl, hne, heq⟩
      unfold triTrace; simp only [↓reduceIte]
  | x1 :: x2 :: x3 :: xr, y1 :: y2 :: y3 :: yr =>
      let xs' := x1 :: x2 :: x3 :: xr
      let ys' := y1 :: y2 :: y3 :: yr
      have hlen' : xs'.length = ys'.length := hlen
      have hlenP : (triPass comp s xs').length = (triPass comp s ys').length := by
        rw [triPass_length, triPass_length, hlen']
      have heq' : triFold defVal comp (s + xs'.length / 3) (triPass comp s xs') =
                  triFold defVal comp (s + xs'.length / 3) (triPass comp s ys') := by
        conv at heq => lhs; unfold triFold
        conv at heq => rhs; unfold triFold
        simpa only [xs', ys', ← hlen'] using heq
      rcases triPass_diff comp s xs' ys' hlen' hne with
          hnext | ⟨st, g', g, h1, h2, htr, hgl, hg'l, hdiff, hcol⟩
      · obtain ⟨st, g', g, h1, h2, htr, har, hg'l, hdiff, hcol⟩ :=
          triFold_diff_col defVal comp (s + xs'.length / 3)
            (triPass comp s xs') (triPass comp s ys') hlenP hnext heq'
        refine ⟨st, g', g, by omega, ?_, ?_, har, hg'l, hdiff, hcol⟩
        · rw [triPass_length] at h2; dsimp only [xs'] at h2; omega
        · unfold triTrace
          have hnone : triPassTrace s ys' st = none :=
            triPassTrace_none_of_ge s ys' st (by omega)
          dsimp only [ys'] at hnone hlen' ⊢
          rw [hnone, ← hlen']; exact htr
      · refine ⟨st, g', g, h1, ?_, ?_, Or.inr hgl, by omega, hdiff, hcol⟩
        · dsimp only [xs'] at h2; omega
        · unfold triTrace; dsimp only [ys'] at htr ⊢; rw [htr]
  | [], _ :: _ => simp at hlen
  | _ :: _, [] => simp at hlen
  | [_], _ :: _ :: _ => simp at hlen
  | _ :: _ :: _, [_] => simp at hlen
  | [_, _], _ :: _ :: _ :: _ => simp at hlen
  | _ :: _ :: _ :: _, [_, _] => simp at hlen
termination_by xs.length
decreasing_by
  rw [triPass_length]
  simp only [List.length_cons]
  omega

end SlincsVNext.Fold
open SlincsVNext.Fold
#print axioms triPass_length
#print axioms triPassTrace_none_of_lt
#print axioms triPassTrace_none_of_ge
#print axioms triPass_diff
#print axioms triFold_diff_col
