import DoubleProcess

/-!
Finite-distribution count bounds and algebraic building-block lemmas for `#156` `Double`:
  • `DoubleA`  (`Pass1 = A`,      `out = F1((B ⊕ y) || A) ⊕ y`)
  • `DoubleAB` (`Pass1 = A || B`, `out = F1((B ⊕ y) || A) ⊕ y`, `#156` 7863514848)

Proves:
  1. Per-`(A, tag)` Pass-2 collision count upper bound `≤ sameATagPairs qs · (2^w)^(q-1)` over
     uniform i.i.d. Pass-0 outputs `ys ∈ allOpts w q` (valid under ideal `F0` whenever
     Pass-0 inputs `(A_i, B_i, tag_i)` are pairwise distinct; equals `0` when all `(A_i, tag_i)` differ).
  2. Finite product-space `(2^w)^(3q)` total-variation count inequality
     `|realC - idealC| ≤ 2 · binom(q, 2) · (2^w)^(q-1) · (2^w)^(2q)` for adaptive `DoubleAB`
     against arbitrary deterministic `adv`, `PiMsg`, and `F0x3` (exact common denominator `(2^w)^(3q)`).
  3. Two algebraic/combinatorial building-block lemmas:
     unique XOR recovery (`B ⊕ y = U ↔ B = U ⊕ y`) and a fixed-list membership count bound
     (`countP (fun y => (B ⊕ y, A, tag) ∈ L) ≤ L.length` over `y ∈ allBV w`).
-/
namespace SlincsVNext.DoubleIndiff
open SlincsVNext.DoubleProcess

/-! ### 1. Exact per-`(A, tag)` Pass-2 collision bound for `DoubleAB` (`Pass1 = A || B`) -/

/-- Count of unordered pairs `i < j` in `qs` that share the exact same `(A, tag)`. -/
def sameATagPairs {w : Nat} : List (BitVec w × BitVec w × Nat) → Nat
  | [] => 0
  | (A, _, tag) :: rest =>
      (rest.countP fun q => decide (q.1 = A ∧ q.2.2 = tag)) + sameATagPairs rest

/-- Pass-2 inputs `(B_i ⊕ y_i, A_i, tag_i)` produced by `DoubleAB` on query list `qs`
given Pass-0 outputs `ys` (`y_i = F0(A_i || B_i, tag_i)`). -/
def pass2Inputs {w : Nat} (qs : List (BitVec w × BitVec w × Nat)) (ys : List (BitVec w)) :
    List (BitVec w × BitVec w × Nat) :=
  List.zipWith (fun q y => (q.2.1 ^^^ y, q.1, q.2.2)) qs ys

private theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
      simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
      exact ⟨fun ⟨x, hx, heq⟩ => hnd.1 (hinj x a heq ▸ hx), nodup_map_inj f hinj hnd.2⟩

private theorem allBV_nodup (w : Nat) : (allBV w).Nodup := by
  unfold allBV
  refine nodup_map_inj (fun i : Fin (2 ^ w) => BitVec.ofNat w i.val) ?_ (List.nodup_finRange (2 ^ w))
  intro a b h
  apply Fin.ext
  have h1 := congrArg BitVec.toNat h
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h1

private theorem countP_eq_one_of_nodup_mem {α : Type} [DecidableEq α]
    (l : List α) (c : α) (hnd : l.Nodup) (hmem : c ∈ l) :
    l.countP (fun y => decide (y = c)) = 1 := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp only [List.countP_cons, decide_true, ↓reduceIte]
        have hzero : xs.countP (fun y => decide (y = c)) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz; simp only [decide_eq_true_eq]
          intro hzc; subst hzc; exact hnd.1 hz
        omega
      · have hne : x ≠ c := fun h => hnd.1 (h ▸ htail)
        simp only [List.countP_cons, show decide (x = c) = false by simp [hne], Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2 htail

private theorem countP_allBV_eq_one {w : Nat} (c : BitVec w) :
    (allBV w).countP (fun y => decide (y = c)) = 1 :=
  countP_eq_one_of_nodup_mem (allBV w) c (allBV_nodup w) (mem_allBV c)

private theorem countP_allBV_xor_eq_one {w : Nat} (b target : BitVec w) :
    (allBV w).countP (fun y => decide (b ^^^ y = target)) = 1 := by
  have hiff : ∀ y : BitVec w, decide (b ^^^ y = target) = decide (y = b ^^^ target) := by
    intro y
    by_cases h : b ^^^ y = target
    · have hy : y = b ^^^ target := by
        rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      rw [decide_eq_true h, decide_eq_true hy]
    · have hy : y ≠ b ^^^ target := fun heq => h (by
        rw [heq, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor])
      rw [decide_eq_false h, decide_eq_false hy]
  simp only [hiff]
  exact countP_allBV_eq_one (b ^^^ target)

private theorem countP_or_le {α : Type} (l : List α) (p1 p2 : α → Prop)
    [DecidablePred p1] [DecidablePred p2] :
    l.countP (fun x => decide (p1 x ∨ p2 x)) ≤
      l.countP (fun x => decide (p1 x)) + l.countP (fun x => decide (p2 x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.countP_cons]
      by_cases h1 : p1 a <;> by_cases h2 : p2 a
      · simp only [h1, h2, true_or, decide_true, ↓reduceIte]; omega
      · simp only [h1, h2, true_or, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [h1, h2, or_true, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [h1, h2, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem countP_allBV_mem_pass2 {w : Nat} (A B : BitVec w) (tag : Nat) :
    ∀ (qs : List (BitVec w × BitVec w × Nat)) (ys : List (BitVec w)),
      qs.length = ys.length →
      (allBV w).countP (fun y => decide ((B ^^^ y, A, tag) ∈ pass2Inputs qs ys)) ≤
        qs.countP (fun q => decide (q.1 = A ∧ q.2.2 = tag))
  | [], [], _ => by simp [pass2Inputs]
  | (A', B', tag') :: qr, y' :: yr, hlen => by
      have hrl : qr.length = yr.length := by simp at hlen; omega
      have ih := countP_allBV_mem_pass2 A B tag qr yr hrl
      have hmem_eq : ∀ y, decide ((B ^^^ y, A, tag) ∈ pass2Inputs ((A', B', tag') :: qr) (y' :: yr)) =
          decide ((B ^^^ y, A, tag) = (B' ^^^ y', A', tag') ∨ (B ^^^ y, A, tag) ∈ pass2Inputs qr yr) := by
        intro y; simp [pass2Inputs, List.mem_cons]
      simp only [hmem_eq]
      have hle := countP_or_le (allBV w)
        (fun y => (B ^^^ y, A, tag) = (B' ^^^ y', A', tag'))
        (fun y => (B ^^^ y, A, tag) ∈ pass2Inputs qr yr)
      by_cases hat : A' = A ∧ tag' = tag
      · rcases hat with ⟨rfl, rfl⟩
        have h1 : (allBV w).countP (fun y => decide ((B ^^^ y, A', tag') = (B' ^^^ y', A', tag'))) = 1 := by
          have heq : ∀ y, decide ((B ^^^ y, A', tag') = (B' ^^^ y', A', tag')) =
              decide (B ^^^ y = B' ^^^ y') := by
            intro y; simp [Prod.mk.injEq]
          simp only [heq]
          exact countP_allBV_xor_eq_one B (B' ^^^ y')
        simp only [List.countP_cons, and_self, decide_true, ↓reduceIte]
        omega
      · have h0 : (allBV w).countP (fun y => decide ((B ^^^ y, A, tag) = (B' ^^^ y', A', tag'))) = 0 := by
          rw [List.countP_eq_zero]
          intro y _; simp only [decide_eq_true_eq, Prod.mk.injEq]
          intro ⟨_, hA, ht⟩; exact hat ⟨hA.symm, ht.symm⟩
        simp only [List.countP_cons, show decide (A' = A ∧ tag' = tag) = false by simp [hat],
                   Bool.false_eq_true, ↓reduceIte]
        omega

private theorem countP_flatMap_le {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) (K : Nat)
    (h : ∀ a ∈ l, (f a).countP p ≤ K) :
    (l.flatMap f).countP p ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.countP_append, List.length_cons]
      have ha := h a (List.Mem.head _)
      have ht := ih (fun x hx => h x (List.Mem.tail _ hx))
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem countP_flatMap_sum {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = l.foldl (fun acc a => acc + (f a).countP p) 0 := by
  have aux : ∀ (l : List α) (init : Nat),
      init + (l.flatMap f).countP p = l.foldl (fun acc a => acc + (f a).countP p) init := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a t ih =>
        intro init
        simp only [List.flatMap_cons, List.countP_append, List.foldl_cons]
        rw [← Nat.add_assoc, ih]
  simpa using aux l 0

private theorem allOpts_succ_eq_flatMap (w q : Nat) :
    allOpts w (q + 1) = (allBV w).flatMap (fun b => (allOpts w q).map (b :: ·)) := by
  rfl

private theorem countP_allOpts_map_le {w : Nat} (p : List (BitVec w) → Bool) (q : Nat) :
    (allOpts w (q + 1)).countP (fun ys => match ys with | [] => false | _ :: yr => p yr) =
      2 ^ w * (allOpts w q).countP p := by
  rw [allOpts_succ_eq_flatMap]
  have h1 : ∀ (l : List (BitVec w)),
      (l.flatMap fun b => (allOpts w q).map (b :: ·)).countP
        (fun ys => match ys with | [] => false | _ :: yr => p yr) =
      l.length * (allOpts w q).countP p := by
    intro l; induction l with
    | nil => simp
    | cons b t ih =>
        simp only [List.flatMap_cons, List.countP_append, List.countP_map, List.length_cons]
        have hcomp : ((fun ys => match ys with | [] => false | _ :: yr => p yr) ∘ (b :: ·)) = p := by
          funext yr; rfl
        rw [hcomp, ih, Nat.add_mul, Nat.one_mul]; omega
  simpa [allBV_length] using h1 (allBV w)

private theorem allOpts_mem_length {w : Nat} :
    ∀ {q : Nat} {ys : List (BitVec w)}, ys ∈ allOpts w q → ys.length = q
  | 0, ys, h => by simp [allOpts] at h; subst h; rfl
  | q + 1, ys, h => by
      rw [allOpts_succ_eq_flatMap, List.mem_flatMap] at h
      rcases h with ⟨b, _, hmem⟩
      rw [List.mem_map] at hmem
      rcases hmem with ⟨yr, hyr, rfl⟩
      simp [allOpts_mem_length hyr]

/-- Per-`(A, tag)` Pass-2 collision count upper bound for `DoubleAB`:
treating Pass-0 outputs `ys` as uniform i.i.d. over `allOpts w qs.length` (valid under
ideal `F0` whenever Pass-0 inputs `(A_i, B_i, tag_i)` in `qs` are pairwise distinct),
the number of tuples `ys` causing any Pass-2 input repeat `(B_i ⊕ y_i, A_i, tag_i)` is
at most `sameATagPairs qs · (2^w)^(q - 1)` (giving collision probability `≤ sameATagPairs qs / 2^w`,
and `= 0` when all `(A_i, tag_i)` are pairwise distinct). -/
theorem doubleAB_pass2_collision_bound {w : Nat} :
    ∀ (qs : List (BitVec w × BitVec w × Nat)),
      (allOpts w qs.length).countP (fun ys => !decide (pass2Inputs qs ys).Nodup) ≤
        sameATagPairs qs * (2 ^ w) ^ (qs.length - 1)
  | [] => by simp [allOpts, pass2Inputs, sameATagPairs]
  | (A, B, tag) :: qr => by
      have ih := doubleAB_pass2_collision_bound qr
      simp only [List.length_cons, Nat.add_sub_cancel, sameATagPairs]
      -- Split bad event on `y :: yr` into: (head collides with tail) OR (tail already collides).
      have hsub : ∀ ys ∈ allOpts w (qr.length + 1),
          (!decide (pass2Inputs ((A, B, tag) :: qr) ys).Nodup = true) →
          (match ys with
           | [] => false
           | y :: yr => decide ((B ^^^ y, A, tag) ∈ pass2Inputs qr yr)) = true ∨
          (match ys with
           | [] => false
           | _ :: yr => !decide (pass2Inputs qr yr).Nodup) = true := by
        intro ys _ hbad
        cases ys with
        | nil => simp [pass2Inputs] at hbad
        | cons y yr =>
            have hnotnd : ¬ (pass2Inputs ((A, B, tag) :: qr) (y :: yr)).Nodup := by
              simpa [Bool.not_eq_true', decide_eq_false_iff_not] using hbad
            simp only [pass2Inputs, List.zipWith_cons_cons, List.nodup_cons] at hnotnd
            by_cases hm : (B ^^^ y, A, tag) ∈ pass2Inputs qr yr
            · left; simpa using hm
            · right
              have hnotyr : ¬ (pass2Inputs qr yr).Nodup := fun h => hnotnd ⟨hm, h⟩
              simpa [Bool.not_eq_true', decide_eq_false_iff_not] using hnotyr
      have hunion : ∀ (l : List (List (BitVec w))) (p1 p2 p : List (BitVec w) → Bool),
          (∀ x ∈ l, p x = true → p1 x = true ∨ p2 x = true) →
          l.countP p ≤ l.countP p1 + l.countP p2 := by
        intro l p1 p2 p h
        induction l with
        | nil => simp
        | cons x xs ihu =>
            simp only [List.countP_cons]
            have hx := h x (List.Mem.head _)
            have hxs := ihu (fun z hz => h z (List.Mem.tail _ hz))
            cases hp : p x <;> cases hp1 : p1 x <;> cases hp2 : p2 x <;> simp_all <;> omega
      have h1 := hunion (allOpts w (qr.length + 1))
        (fun ys => match ys with | [] => false | y :: yr => decide ((B ^^^ y, A, tag) ∈ pass2Inputs qr yr))
        (fun ys => match ys with | [] => false | _ :: yr => !decide (pass2Inputs qr yr).Nodup)
        (fun ys => !decide (pass2Inputs ((A, B, tag) :: qr) ys).Nodup)
        hsub
      -- Term 2: `2^w * countP_tail ≤ sameATagPairs qr * (2^w)^qr.length`.
      have hterm2 : (allOpts w (qr.length + 1)).countP
          (fun ys => match ys with | [] => false | _ :: yr => !decide (pass2Inputs qr yr).Nodup) ≤
          sameATagPairs qr * (2 ^ w) ^ qr.length := by
        rw [countP_allOpts_map_le]
        cases hql : qr.length with
        | zero =>
            cases qr with
            | nil => simp [sameATagPairs, pass2Inputs, allOpts]
            | cons _ _ => simp at hql
        | succ m =>
            rw [hql] at ih
            simp only [Nat.add_sub_cancel] at ih
            have hm : 2 ^ w * (sameATagPairs qr * (2 ^ w) ^ m) =
                sameATagPairs qr * (2 ^ w) ^ (m + 1) := by
              rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (2 ^ w) ((2 ^ w) ^ m)]
            exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ w) ih) (Nat.le_of_eq hm)
      -- Term 1: flip sum over `(y, yr)` to sum over `yr ∈ allOpts w qr.length` of `countP y`.
      have hterm1 : (allOpts w (qr.length + 1)).countP
          (fun ys => match ys with | [] => false | y :: yr => decide ((B ^^^ y, A, tag) ∈ pass2Inputs qr yr)) ≤
          (qr.countP fun q => decide (q.1 = A ∧ q.2.2 = tag)) * (2 ^ w) ^ qr.length := by
        have hswap : ∀ (bs : List (BitVec w)) (yrs : List (List (BitVec w)))
            (f : BitVec w → List (BitVec w) → Bool),
            (bs.flatMap fun b => yrs.map (b :: ·)).countP
              (fun ys => match ys with | [] => false | y :: yr => f y yr) =
            (yrs.flatMap fun yr => bs.map fun b => b :: yr).countP
              (fun ys => match ys with | [] => false | y :: yr => f y yr) := by
          intro bs yrs f
          induction bs with
          | nil =>
              induction yrs with
              | nil => simp
              | cons yr t ihy => simp only [List.flatMap_cons, List.map_nil, List.nil_append]; exact ihy
          | cons b bt ihb =>
              simp only [List.flatMap_cons, List.countP_append, List.countP_map, ihb]
              clear ihb
              induction yrs with
              | nil => simp
              | cons yr t ihy =>
                  simp only [List.flatMap_cons, List.map_cons, List.countP_append, List.countP_cons,
                             Function.comp_def] at ihy ⊢
                  omega
        rw [allOpts_succ_eq_flatMap, hswap]
        have hle2 := countP_flatMap_le (allOpts w qr.length)
          (fun yr => (allBV w).map (· :: yr))
          (fun ys => match ys with | [] => false | y :: yr => decide ((B ^^^ y, A, tag) ∈ pass2Inputs qr yr))
          (qr.countP fun q => decide (q.1 = A ∧ q.2.2 = tag))
          (fun yr hyr => by
            rw [List.countP_map]
            exact countP_allBV_mem_pass2 A B tag qr yr (allOpts_mem_length hyr).symm)
        rw [allOpts_length, Nat.mul_comm] at hle2
        exact hle2
      rw [Nat.add_mul]
      omega

/-- Corollary (Stuck `opt_rand` / distinct `(D, lenTag)`): when all queries have pairwise
distinct `(A, tag)`, `sameATagPairs qs = 0`, so `DoubleAB` has **EXACTLY ZERO** Pass-2 collisions! -/
theorem doubleAB_distinct_A_zero_collisions {w : Nat}
    (qs : List (BitVec w × BitVec w × Nat))
    (hnd : (qs.map fun q => (q.1, q.2.2)).Nodup) :
    sameATagPairs qs = 0 := by
  induction qs with
  | nil => rfl
  | cons q qr ih =>
      rcases q with ⟨A, B, tag⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      simp only [sameATagPairs, ih hnd.2, Nat.add_zero]
      rw [List.countP_eq_zero]
      intro q' hq'
      simp only [decide_eq_true_eq]
      intro ⟨hA, ht⟩
      exact hnd.1 ⟨q', hq', Prod.ext hA ht⟩

/-! ### 2. Unconditional Adaptive Broken-`Π_msg` Salt-Sampler Bound for `DoubleAB` (`Pass1 = A || B`) -/

/-- Exact 3-step adaptive `Process` with `DoubleAB` (`Pass1 = D || opt_rand`,
`Pass2 = (opt_rand ⊕ y) || D`, output `F1 ⊕ y`): lazy Pass-0 table `t0` keyed on
`(D, opt_rand, tag)` using fresh coins `ys`, and lazy Pass-1 table `t1` keyed on
`(opt_rand ⊕ y, D, tag)` using fresh coins `rs`. Works for ARBITRARY (even broken/constant)
`Π_msg` and `F_{0x3}` and arbitrary deterministic adaptive `adv`. -/
def evalAdaptiveProcessAB {w : Nat} {Msg : Type}
    (F0x3 : BitVec w → BitVec w)
    (PiMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (adv : List (BitVec w) → Msg) :
    List (BitVec w) → List (BitVec w) → List (BitVec w) →
    List ((BitVec w × BitVec w × Nat) × BitVec w) →
    List ((BitVec w × BitVec w × Nat) × BitVec w) →
    List (BitVec w) → List (BitVec w)
  | [], _, _, _, _, hist => hist
  | opt :: opts, y :: ys, r :: rs, t0, t1, hist =>
      let M := adv hist
      let k := F0x3 opt
      let D := PiMsg k M
      let tag := lenTag M
      let in0 := (D, opt, tag)
      let (yVal, t0') :=
        match t0.find? (fun p => decide (p.1 = in0)) with
        | some (_, prev) => (prev, t0)
        | none => (y, (in0, y) :: t0)
      let in1 := (opt ^^^ yVal, D, tag)
      let (rVal, t1') :=
        match t1.find? (fun p => decide (p.1 = in1)) with
        | some (_, prev) => (prev, t1)
        | none => (r, (in1, r) :: t1)
      let salt := rVal ^^^ yVal
      evalAdaptiveProcessAB F0x3 PiMsg lenTag adv opts ys rs t0' t1' (hist ++ [salt])
  | _, _, _, _, _, hist => hist

/-- When `opts` has no repeats (`opts.Nodup`) AND masked words `zipWith xor opts ys` have no repeats,
every Pass-0 input `(D, opt, tag)` is fresh (`yVal = y`) AND every Pass-1 input `(opt ⊕ y, D, tag)`
is fresh (`rVal = r`), so the adaptive `DoubleAB` outputs are EXACTLY `zipWith xor rs ys`! -/
private theorem evalAdaptiveProcessAB_fresh {w : Nat} {Msg : Type}
    (F0x3 : BitVec w → BitVec w) (PiMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat) (adv : List (BitVec w) → Msg) :
    ∀ (opts ys rs : List (BitVec w))
      (t0 t1 : List ((BitVec w × BitVec w × Nat) × BitVec w))
      (hist : List (BitVec w)),
      opts.length = ys.length → opts.length = rs.length →
      opts.Nodup → (List.zipWith (· ^^^ ·) opts ys).Nodup →
      (∀ p ∈ t0, p.1.2.1 ∉ opts) →
      (∀ p ∈ t1, p.1.1 ∉ List.zipWith (· ^^^ ·) opts ys) →
      evalAdaptiveProcessAB F0x3 PiMsg lenTag adv opts ys rs t0 t1 hist =
        hist ++ List.zipWith (· ^^^ ·) rs ys
  | [], [], [], _, _, hist, _, _, _, _, _, _ => by simp [evalAdaptiveProcessAB]
  | opt :: opts, y :: ys, r :: rs, t0, t1, hist, hly, hlr, hnd0, hnd1, hdisj0, hdisj1 => by
      simp only [List.length_cons] at hly hlr
      simp only [List.nodup_cons] at hnd0
      simp only [List.zipWith_cons_cons, List.nodup_cons] at hnd1
      have hmiss0 : t0.find? (fun p => decide (p.1 = (PiMsg (F0x3 opt) (adv hist), opt, lenTag (adv hist)))) = none := by
        rw [List.find?_eq_none]
        intro p hp; simp only [decide_eq_true_eq]
        intro heq
        have hopt : p.1.2.1 = opt := by rw [heq]
        exact hdisj0 p hp (hopt ▸ List.Mem.head _)
      have hmiss1 : t1.find? (fun p => decide (p.1 = (opt ^^^ y, PiMsg (F0x3 opt) (adv hist), lenTag (adv hist)))) = none := by
        rw [List.find?_eq_none]
        intro p hp; simp only [decide_eq_true_eq]
        intro heq
        have hu : p.1.1 = opt ^^^ y := by rw [heq]
        exact hdisj1 p hp (hu ▸ List.Mem.head _)
      simp only [evalAdaptiveProcessAB, hmiss0, hmiss1]
      have hdisj0' : ∀ p ∈ ((PiMsg (F0x3 opt) (adv hist), opt, lenTag (adv hist)), y) :: t0, p.1.2.1 ∉ opts := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htail
        · exact hnd0.1
        · intro hm; exact hdisj0 p htail (List.Mem.tail _ hm)
      have hdisj1' : ∀ p ∈ ((opt ^^^ y, PiMsg (F0x3 opt) (adv hist), lenTag (adv hist)), r) :: t1,
          p.1.1 ∉ List.zipWith (· ^^^ ·) opts ys := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htail
        · exact hnd1.1
        · intro hm; exact hdisj1 p htail (List.Mem.tail _ hm)
      rw [evalAdaptiveProcessAB_fresh F0x3 PiMsg lenTag adv opts ys rs _ _ _
            (by omega) (by omega) hnd0.2 hnd1.2 hdisj0' hdisj1']
      simp [List.append_assoc]
  | [], _ :: _, _, _, _, _, hly, _, _, _, _, _ => by simp at hly
  | _ :: _, [], _, _, _, _, hly, _, _, _, _, _ => by simp at hly
  | _ :: _, _ :: _, [], _, _, _, _, hlr, _, _, _, _ => by simp at hlr

/-- XOR with a fixed vector `xs` of length `q` preserves `countP` over `allOpts w q`
(bijection `ys ↦ zipWith xor xs ys` on `(BitVec w)^q`). -/
private theorem countP_allOpts_xor_bijection {w : Nat} (p : List (BitVec w) → Bool) :
    ∀ (q : Nat) (xs : List (BitVec w)), xs.length = q →
      (allOpts w q).countP (fun ys => p (List.zipWith (· ^^^ ·) xs ys)) =
      (allOpts w q).countP p
  | 0, [], _ => by simp [allOpts]
  | q + 1, x :: xr, hlen => by
      simp only [List.length_cons] at hlen
      have hx_bij : ∀ (f : BitVec w → Nat),
          (allBV w).foldl (fun acc b => acc + f (x ^^^ b)) 0 =
          (allBV w).foldl (fun acc b => acc + f b) 0 := by
        intro f
        have hperm : ((allBV w).map (x ^^^ ·)).Perm (allBV w) := by
          have hnd_all : (allBV w).Nodup := allBV_nodup w
          have hnd_map : ((allBV w).map (x ^^^ ·)).Nodup :=
            nodup_map_inj (x ^^^ ·) (fun a b h => by
              have := congrArg (x ^^^ ·) h
              simpa [← BitVec.xor_assoc] using this) hnd_all
          rw [List.perm_ext_iff_of_nodup hnd_map hnd_all]
          intro z
          constructor
          · intro _; exact mem_allBV z
          · intro _; exact List.mem_map.mpr ⟨x ^^^ z, mem_allBV _, by
              rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]⟩
        have hfold_perm : ∀ {l1 l2 : List (BitVec w)}, l1.Perm l2 →
            ∀ init, l1.foldl (fun acc b => acc + f b) init = l2.foldl (fun acc b => acc + f b) init := by
          intro l1 l2 hp
          induction hp with
          | nil => intro _; rfl
          | cons a _ ih => intro init; simp only [List.foldl_cons]; exact ih _
          | swap a b l =>
              intro init; simp only [List.foldl_cons]
              rw [show init + f b + f a = init + f a + f b by omega]
          | trans _ _ ih1 ih2 => intro init; rw [ih1, ih2]
        have hfold_map : ((allBV w).map (x ^^^ ·)).foldl (fun acc b => acc + f b) 0 =
            (allBV w).foldl (fun acc b => acc + f (x ^^^ b)) 0 := by
          rw [List.foldl_map]
        rw [← hfold_map]
        exact hfold_perm hperm 0
      rw [allOpts_succ_eq_flatMap, countP_flatMap_sum, countP_flatMap_sum]
      have hinner : ∀ b : BitVec w,
          ((allOpts w q).map (b :: ·)).countP (fun ys => p (List.zipWith (· ^^^ ·) (x :: xr) ys)) =
          ((allOpts w q).map ((x ^^^ b) :: ·)).countP p := by
        intro b
        rw [List.countP_map, List.countP_map]
        have heq := countP_allOpts_xor_bijection (fun yr => p ((x ^^^ b) :: yr)) q xr (by omega)
        simpa [Function.comp_def, List.zipWith_cons_cons] using heq
      have hfold_congr : ∀ (l : List (BitVec w)) (g1 g2 : BitVec w → Nat) (init : Nat),
          (∀ b, g1 b = g2 b) →
          l.foldl (fun acc b => acc + g1 b) init = l.foldl (fun acc b => acc + g2 b) init := by
        intro l g1 g2 init h
        induction l generalizing init with
        | nil => rfl
        | cons a t ih => simp only [List.foldl_cons, h a]; exact ih _
      rw [hfold_congr (allBV w) _ (fun b => ((allOpts w q).map ((x ^^^ b) :: ·)).countP p) 0 hinner]
      exact hx_bij (fun b => ((allOpts w q).map (b :: ·)).countP p)
  | 0, _ :: _, hlen => by simp at hlen
  | _ + 1, [], hlen => by simp at hlen

/-- Total count of real adaptive `DoubleAB` triples `(opts, ys, rs) ∈ (BitVec w)^(3q)`
satisfying event `E`. -/
def totalAdaptiveABCount {w : Nat} {Msg : Type}
    (F0x3 : BitVec w → BitVec w) (PiMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat) (adv : List (BitVec w) → Msg)
    (E : List (BitVec w) → Bool) (q : Nat) : Nat :=
  (allOpts w q).foldl (fun acc1 opts =>
    acc1 + (allOpts w q).foldl (fun acc2 ys =>
      acc2 + (allOpts w q).countP (fun rs =>
        E (evalAdaptiveProcessAB F0x3 PiMsg lenTag adv opts ys rs [] [] []))) 0) 0

/-- Ideal uniform count on the exact same denominator `(2^w)^(3q)`. -/
def totalUniformABCount (w : Nat) (E : List (BitVec w) → Bool) (q : Nat) : Nat :=
  (2 ^ w) ^ q * ((2 ^ w) ^ q * (allOpts w q).countP E)

private theorem foldl_diff_bound {α : Type} (l : List α) (f g : α → Nat) (M : Nat)
    (hf : ∀ x ∈ l, f x ≤ M) (hg : ∀ x ∈ l, g x ≤ M)
    (bad : α → Bool) (heq : ∀ x ∈ l, bad x = false → f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 + l.countP bad * M ∧
    l.foldl (fun acc x => acc + g x) 0 ≤ l.foldl (fun acc x => acc + f x) 0 + l.countP bad * M := by
  have hshift : ∀ (xs : List α) (h : α → Nat) (init : Nat),
      xs.foldl (fun acc x => acc + h x) init = init + xs.foldl (fun acc x => acc + h x) 0 := by
    intro xs h; induction xs with
    | nil => intro init; simp
    | cons a t ih =>
        intro init; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + h a), ih (h a)]; omega
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.countP_cons]
      rw [hshift t f (f a), hshift t g (g a)]
      have ⟨ih1, ih2⟩ := ih (fun x hx => hf x (List.Mem.tail _ hx))
                           (fun x hx => hg x (List.Mem.tail _ hx))
                           (fun x hx hb => heq x (List.Mem.tail _ hx) hb)
      have hfa := hf a (List.Mem.head _)
      have hga := hg a (List.Mem.head _)
      cases hb : bad a
      · have heqa := heq a (List.Mem.head _) hb
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [↓reduceIte]
        rw [Nat.add_mul, Nat.one_mul]
        omega

private theorem foldl_const_eq {α : Type} (l : List α) (C : Nat) :
    l.foldl (fun acc _ => acc + C) 0 = l.length * C := by
  have aux : ∀ (xs : List α) (init : Nat),
      xs.foldl (fun acc _ => acc + C) init = init + xs.length * C := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons _ t ih =>
        intro init; simp only [List.foldl_cons, List.length_cons, ih]
        rw [Nat.add_mul, Nat.one_mul]; omega
  simpa using aux l 0

private theorem foldl_le_mul {α : Type} (l : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ l, f x ≤ M) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.length * M := by
  have aux : ∀ (xs : List α) (init : Nat),
      (∀ x ∈ xs, f x ≤ M) →
      xs.foldl (fun acc x => acc + f x) init ≤ init + xs.length * M := by
    intro xs; induction xs with
    | nil => intro init _; simp
    | cons a t ih =>
        intro init hall
        simp only [List.foldl_cons, List.length_cons]
        have ha := hall a (List.Mem.head _)
        have ht := ih (init + f a) (fun x hx => hall x (List.Mem.tail _ hx))
        rw [Nat.add_mul, Nat.one_mul]; omega
  simpa using aux l 0 h

private theorem zipWith_xor_comm {w : Nat} :
    ∀ (xs ys : List (BitVec w)),
      List.zipWith (· ^^^ ·) xs ys = List.zipWith (· ^^^ ·) ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xr, y :: yr => by
      simp only [List.zipWith_cons_cons, BitVec.xor_comm x y, zipWith_xor_comm xr yr]

/-- Exact common denominator `(2^w)^(3q)` for both real and ideal `DoubleAB` counts. -/
theorem totalABCounts_const_true {w : Nat} {Msg : Type}
    (F0x3 : BitVec w → BitVec w) (PiMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat) (adv : List (BitVec w) → Msg) (q : Nat) :
    totalAdaptiveABCount F0x3 PiMsg lenTag adv (fun _ => true) q = (2 ^ w) ^ q * ((2 ^ w) ^ q * (2 ^ w) ^ q) ∧
    totalUniformABCount w (fun _ => true) q = (2 ^ w) ^ q * ((2 ^ w) ^ q * (2 ^ w) ^ q) := by
  have hct : (allOpts w q).countP (fun _ => true) = (2 ^ w) ^ q := by
    rw [List.countP_true, allOpts_length]
  constructor
  · unfold totalAdaptiveABCount
    simp only [foldl_const_eq, allOpts_length, hct]
  · unfold totalUniformABCount; rw [hct]

/-- **Adaptive Broken-`Π_msg` TV Count Bound for `DoubleAB` (`Pass1 = A || B`):**
For EVERY `w, q`, EVERY deterministic adaptive adversary `adv`, EVERY arbitrary (even constant
or adversarially colliding!) `Π_msg` and `F_{0x3}`, and EVERY boolean distinguisher `E`:
  `|realC - idealC| ≤ 2 · binom(q, 2) · (2^w)^(q - 1) · (2^w)^(2q)`
Dividing by the exact common denominator `(2^w)^(3q)` (`totalABCounts_const_true`) gives
TV distance `≤ 2 · binom(q, 2) / 2^w = q(q-1) / 2^w` (`< 2^(-195)` at `q = 10^9`, `w = 256`). -/
theorem adaptive_processAB_tv_bound {w : Nat} {Msg : Type}
    (F0x3 : BitVec w → BitVec w) (PiMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat) (adv : List (BitVec w) → Msg)
    (E : List (BitVec w) → Bool) (q : Nat) :
    let realC := totalAdaptiveABCount F0x3 PiMsg lenTag adv E q
    let idealC := totalUniformABCount w E q
    let err := 2 * ((q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q * (2 ^ w) ^ q)
    realC ≤ idealC + err ∧ idealC ≤ realC + err := by
  let f1 : List (BitVec w) → Nat := fun opts =>
    (allOpts w q).foldl (fun acc2 ys =>
      acc2 + (allOpts w q).countP (fun rs =>
        E (evalAdaptiveProcessAB F0x3 PiMsg lenTag adv opts ys rs [] [] []))) 0
  let g1 : List (BitVec w) → Nat := fun _ => (2 ^ w) ^ q * (allOpts w q).countP E
  have hg1_sum : (allOpts w q).foldl (fun acc opts => acc + g1 opts) 0 = totalUniformABCount w E q := by
    simp only [g1, foldl_const_eq, allOpts_length, totalUniformABCount]
  -- For any `opts` with `opts.Nodup`, bound `|f1 opts - g1 opts| ≤ binom(q,2)*(2^w)^(q-1)*(2^w)^q`.
  have hinner : ∀ opts ∈ allOpts w q, opts.Nodup →
      let errIn := (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q
      f1 opts ≤ g1 opts + errIn ∧ g1 opts ≤ f1 opts + errIn := by
    intro opts hopts hnd
    have hlen_o : opts.length = q := allOpts_mem_length hopts
    let f2 : List (BitVec w) → Nat := fun ys =>
      (allOpts w q).countP (fun rs =>
        E (evalAdaptiveProcessAB F0x3 PiMsg lenTag adv opts ys rs [] [] []))
    let g2 : List (BitVec w) → Nat := fun _ => (allOpts w q).countP E
    have hbad_cnt : (allOpts w q).countP (fun ys => !decide (List.zipWith (· ^^^ ·) opts ys).Nodup) ≤
        (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) := by
      have hbij := countP_allOpts_xor_bijection (fun xs => !decide xs.Nodup) q opts hlen_o
      rw [hbij]
      exact repeat_opts_birthday_bound w q
    have hfb : ∀ ys ∈ allOpts w q, f2 ys ≤ (2 ^ w) ^ q := fun _ _ =>
      Nat.le_trans List.countP_le_length (Nat.le_of_eq (allOpts_length w q))
    have hgb : ∀ ys ∈ allOpts w q, g2 ys ≤ (2 ^ w) ^ q := fun _ _ =>
      Nat.le_trans List.countP_le_length (Nat.le_of_eq (allOpts_length w q))
    have heq2 : ∀ ys ∈ allOpts w q, (!decide (List.zipWith (· ^^^ ·) opts ys).Nodup) = false →
        f2 ys = g2 ys := by
      intro ys hys hok
      have hnd1 : (List.zipWith (· ^^^ ·) opts ys).Nodup := by
        simpa using hok
      have hlen_y : ys.length = q := allOpts_mem_length hys
      have hfun : ∀ rs ∈ allOpts w q,
          E (evalAdaptiveProcessAB F0x3 PiMsg lenTag adv opts ys rs [] [] []) =
          E (List.zipWith (· ^^^ ·) ys rs) := by
        intro rs hrs
        have hlen_r : rs.length = q := allOpts_mem_length hrs
        rw [evalAdaptiveProcessAB_fresh F0x3 PiMsg lenTag adv opts ys rs [] [] []
              (by omega) (by omega) hnd hnd1 (by simp) (by simp)]
        simp only [List.nil_append, zipWith_xor_comm rs ys]
      have hcp_eq : ∀ (l : List (List (BitVec w))) (p1 p2 : List (BitVec w) → Bool),
          (∀ x ∈ l, p1 x = p2 x) → l.countP p1 = l.countP p2 := by
        intro l p1 p2 hp
        induction l with
        | nil => rfl
        | cons a t ihc =>
            simp only [List.countP_cons, hp a (List.Mem.head _),
                       ihc (fun x hx => hp x (List.Mem.tail _ hx))]
      change (allOpts w q).countP _ = (allOpts w q).countP E
      rw [hcp_eq (allOpts w q) _ (fun rs => E (List.zipWith (· ^^^ ·) ys rs)) hfun]
      exact countP_allOpts_xor_bijection E q ys hlen_y
    have ⟨h1, h2⟩ := foldl_diff_bound (allOpts w q) f2 g2 ((2 ^ w) ^ q) hfb hgb
      (fun ys => !decide (List.zipWith (· ^^^ ·) opts ys).Nodup) heq2
    have hg2_eq : (allOpts w q).foldl (fun acc ys => acc + g2 ys) 0 = g1 opts := by
      simp only [g2, g1, foldl_const_eq, allOpts_length]
    rw [hg2_eq] at h1 h2
    have hmul := Nat.mul_le_mul_right ((2 ^ w) ^ q) hbad_cnt
    exact ⟨Nat.le_trans h1 (Nat.add_le_add_left hmul _), Nat.le_trans h2 (Nat.add_le_add_left hmul _)⟩
  -- Outer sum over `opts ∈ allOpts w q`: split into `opts.Nodup` (error `errIn` each)
  -- and `!opts.Nodup` (error `≤ (2^w)^q * (2^w)^q` each, count `≤ binom(q,2)*(2^w)^(q-1)`).
  let M : Nat := (2 ^ w) ^ q * (2 ^ w) ^ q
  let errIn : Nat := (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q
  have houter : ∀ (l : List (List (BitVec w))),
      (∀ opts ∈ l, opts ∈ allOpts w q) →
      l.foldl (fun acc x => acc + f1 x) 0 ≤
        l.foldl (fun acc x => acc + g1 x) 0 + l.length * errIn + l.countP (fun x => !decide x.Nodup) * M ∧
      l.foldl (fun acc x => acc + g1 x) 0 ≤
        l.foldl (fun acc x => acc + f1 x) 0 + l.length * errIn + l.countP (fun x => !decide x.Nodup) * M := by
    intro l
    have hshift : ∀ (xs : List (List (BitVec w))) (h : List (BitVec w) → Nat) (init : Nat),
        xs.foldl (fun acc x => acc + h x) init = init + xs.foldl (fun acc x => acc + h x) 0 := by
      intro xs h; induction xs with
      | nil => intro init; simp
      | cons a t ih =>
          intro init; simp only [List.foldl_cons, Nat.zero_add]
          rw [ih (init + h a), ih (h a)]; omega
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
        intro hall
        have ha_mem := hall a (List.Mem.head _)
        have ⟨ih1, ih2⟩ := ih (fun x hx => hall x (List.Mem.tail _ hx))
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons, List.countP_cons]
        rw [hshift t f1 (f1 a), hshift t g1 (g1 a)]
        have hfa_le : f1 a ≤ M := by
          have := foldl_le_mul (allOpts w q)
            (fun ys => (allOpts w q).countP fun rs =>
              E (evalAdaptiveProcessAB F0x3 PiMsg lenTag adv a ys rs [] [] []))
            ((2 ^ w) ^ q)
            (fun _ _ => Nat.le_trans List.countP_le_length (Nat.le_of_eq (allOpts_length w q)))
          simpa [f1, M, allOpts_length] using this
        have hga_le : g1 a ≤ M := by
          exact Nat.mul_le_mul_left ((2 ^ w) ^ q)
            (Nat.le_trans List.countP_le_length (Nat.le_of_eq (allOpts_length w q)))
        by_cases hnd : a.Nodup
        · have ⟨h1, h2⟩ := hinner a ha_mem hnd
          simp only [hnd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · simp only [hnd, decide_false, Bool.not_false, ↓reduceIte]
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
          omega
  have ⟨ho1, ho2⟩ := houter (allOpts w q) (fun _ h => h)
  rw [hg1_sum, allOpts_length] at ho1 ho2
  have hbad_o := repeat_opts_birthday_bound w q
  have htermA : (2 ^ w) ^ q * errIn = (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q * (2 ^ w) ^ q := by
    simp only [errIn]
    rw [Nat.mul_comm ((2 ^ w) ^ q) _]
  have htermB : (allOpts w q).countP (fun x => !decide x.Nodup) * M ≤
      (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q * (2 ^ w) ^ q := by
    have := Nat.mul_le_mul_right M hbad_o
    simpa [M, Nat.mul_assoc] using this
  change (allOpts w q).foldl (fun acc x => acc + f1 x) 0 ≤ _ ∧
         totalUniformABCount w E q ≤ (allOpts w q).foldl (fun acc x => acc + f1 x) 0 + _
  omega

/-! ### 3. Algebraic Recovery & Fixed-List Hit-Count Building Blocks -/

/-- Unique XOR recovery equivalence: given `(U, y)`, `B := U ⊕ y` is the unique
solution to `B ⊕ y = U`. -/
theorem double_unique_B_recovery {w : Nat} (U y B : BitVec w) :
    B ^^^ y = U ↔ B = U ^^^ y := by
  constructor
  · intro h; rw [← h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · intro h; rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Fixed-list membership count upper bound (shared building block for `DoubleA`/`DoubleAB`):
for any fixed list `L` of `(U_i, A_i, tag_i)` entries and any `(A, B, tag)`, the number of
`y ∈ allBV w` satisfying `(B ⊕ y, A, tag) ∈ L` is at most `L.length` (fraction `≤ L.length / 2^w`). -/
theorem double_early_h1_hit_bound {w : Nat} (A B : BitVec w) (tag : Nat) :
    ∀ L : List (BitVec w × BitVec w × Nat),
      (allBV w).countP (fun y => decide ((B ^^^ y, A, tag) ∈ L)) ≤ L.length
  | [] => by simp
  | (U', A', tag') :: rest => by
      have ih := double_early_h1_hit_bound A B tag rest
      have hmem_eq : ∀ y, decide ((B ^^^ y, A, tag) ∈ (U', A', tag') :: rest) =
          decide ((B ^^^ y, A, tag) = (U', A', tag') ∨ (B ^^^ y, A, tag) ∈ rest) := by
        intro y; simp [List.mem_cons]
      simp only [hmem_eq, List.length_cons]
      have hsplit := countP_or_le (allBV w)
        (fun y => (B ^^^ y, A, tag) = (U', A', tag'))
        (fun y => (B ^^^ y, A, tag) ∈ rest)
      have hhead : (allBV w).countP (fun y => decide ((B ^^^ y, A, tag) = (U', A', tag'))) ≤ 1 := by
        by_cases hat : A = A' ∧ tag = tag'
        · rcases hat with ⟨rfl, rfl⟩
          have heq : ∀ y, decide ((B ^^^ y, A, tag) = (U', A, tag)) = decide (B ^^^ y = U') := by
            intro y; simp [Prod.mk.injEq]
          simp only [heq, countP_allBV_xor_eq_one B U']
          exact Nat.le_refl 1
        · have h0 : (allBV w).countP (fun y => decide ((B ^^^ y, A, tag) = (U', A', tag'))) = 0 := by
            rw [List.countP_eq_zero]
            intro y _; simp only [decide_eq_true_eq, Prod.mk.injEq]
            intro ⟨_, hA, ht⟩; exact hat ⟨hA, ht⟩
          omega
      omega

#print axioms doubleAB_pass2_collision_bound
#print axioms doubleAB_distinct_A_zero_collisions
#print axioms totalABCounts_const_true
#print axioms adaptive_processAB_tv_bound
#print axioms double_unique_B_recovery
#print axioms double_early_h1_hit_bound

end SlincsVNext.DoubleIndiff
