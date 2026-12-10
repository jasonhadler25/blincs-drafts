/-!
# Interactive Game-Based Security Reduction Building Blocks for `SLINCS-N[Π_short, Π_msg]`

Machine-checked in Lean 4 (`v4.36.0`, zero `sorry`, zero `native_decide`, zero custom axioms).
This module formalizes the finite-support probabilistic game algebra, 4-game `SM-DSPR` lift,
arbitrary-`w` WOTS+ antichain & chain-extraction lemmas, `BadCol`-before-`SM-UD` hybrid telescope,
frozen 64-bit `addr_8` disjointness/injectivity/zero-carry invariants, honest-path Merkle &
multi-level fold collision extraction, and exact 3-level (`N ∈ {128, 144, 160}`, `w = 4` primary,
binary `C_2` everywhere, `d` wire checkpoints `ckpts[0..d-1]`, dedicated `0xC` `HT_ROOT`) wire, cache, and
top-layer KeyGen arithmetic for `SLINCS-N[Π_short, Π_msg]`.
-/

namespace Blincs128.InteractiveGames

/-! ## Section 1: Exact Finite-Support Probability Algebra over `Fin N` -/

/-- Exact event count over a finite uniform sample space `Fin N`. -/
def count {N : Nat} (P : Fin N → Bool) : Nat :=
  ((List.finRange N).filter P).length

theorem filter_length_mono {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      have htl : ∀ x ∈ tl, P x = true → Q x = true := fun x hx => h x (List.mem_cons_of_mem a hx)
      have ih' := ih htl
      simp only [List.filter]
      cases hPa : P a with
      | false =>
          cases hQa : Q a with
          | false => exact ih'
          | true => simp; omega
      | true =>
          have hQa : Q a = true := h a List.mem_cons_self hPa
          rw [hQa]
          simp; omega

theorem count_mono {N : Nat} {P Q : Fin N → Bool}
    (h : ∀ x : Fin N, P x = true → Q x = true) :
    count P ≤ count Q :=
  filter_length_mono (List.finRange N) P Q (fun x _ hx => h x hx)

theorem filter_length_or_le {α : Type} (l : List α) (P Q : α → Bool) :
    (l.filter (fun x => P x || Q x)).length ≤ (l.filter P).length + (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter]
      cases P a <;> cases Q a <;> simp <;> omega

/-- Finite union bound: `Pr[P ∨ Q] ≤ Pr[P] + Pr[Q]`. -/
theorem count_or_le_add {N : Nat} (P Q : Fin N → Bool) :
    count (fun x => P x || Q x) ≤ count P + count Q :=
  filter_length_or_le (List.finRange N) P Q

theorem filter_length_partition {α : Type} (l : List α) (P B : α → Bool) :
    (l.filter P).length =
      (l.filter (fun x => P x && B x)).length + (l.filter (fun x => P x && !B x)).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter]
      cases P a <;> cases B a <;> simp <;> omega

/-- Exact Law of Total Probability (boolean event partition). -/
theorem count_partition_bool {N : Nat} (P B : Fin N → Bool) :
    count P = count (fun x => P x && B x) + count (fun x => P x && !B x) :=
  filter_length_partition (List.finRange N) P B

theorem filter_length_compl {α : Type} (l : List α) (P : α → Bool) :
    (l.filter P).length + (l.filter (fun x => !P x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter, List.length]
      cases P a <;> simp <;> omega

theorem count_compl {N : Nat} (P : Fin N → Bool) :
    count P + count (fun x => !P x) = N := by
  unfold count
  rw [filter_length_compl, List.length_finRange]

/-- Unsigned absolute difference `|a - b|` in `Nat`. -/
def natDist (a b : Nat) : Nat := if a ≤ b then b - a else a - b

theorem natDist_triangle (a b c : Nat) :
    natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist
  split <;> split <;> split <;> omega

/-- Exact `k`-step hybrid game-hopping triangle telescope over arbitrary game counts. -/
def sumSteps : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, g => sumSteps k g + natDist (g k) (g (k + 1))

theorem natDist_telescope (g : Nat → Nat) : ∀ k : Nat,
    natDist (g 0) (g k) ≤ sumSteps k g
  | 0 => by simp [natDist, sumSteps]
  | k + 1 => by
      simp only [sumSteps]
      have h1 := natDist_triangle (g 0) (g k) (g (k + 1))
      have ih := natDist_telescope g k
      omega

/-- Exact injective-map counting lemma: if `φ` maps `l₁` injectively into `l₂`
(with `l₁` duplicate-free), then `l₁.length ≤ l₂.length`. -/
theorem length_le_of_inj_mem {α β : Type} [DecidableEq α] [DecidableEq β]
    (l₁ : List α) (l₂ : List β) (φ : α → β)
    (hnodup : l₁.Nodup)
    (hmem : ∀ x ∈ l₁, φ x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, φ x = φ y → x = y) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a tl ih =>
      rw [List.nodup_cons] at hnodup
      obtain ⟨ha_not_tl, hnodup_tl⟩ := hnodup
      have hfa_mem : φ a ∈ l₂ := hmem a List.mem_cons_self
      have hlen_erase : (l₂.erase (φ a)).length + 1 = l₂.length := by
        have h1 := List.length_erase_of_mem hfa_mem
        have hpos : 0 < l₂.length := List.length_pos_of_mem hfa_mem
        omega
      have hmem_tl : ∀ x ∈ tl, φ x ∈ l₂.erase (φ a) := by
        intro x hx
        have hne : φ x ≠ φ a := by
          intro heq
          have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self heq
          exact ha_not_tl (hxa ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hmem x (List.mem_cons_of_mem a hx))
      have hinj_tl : ∀ x ∈ tl, ∀ y ∈ tl, φ x = φ y → x = y :=
        fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
      have hsub := ih (l₂.erase (φ a)) hnodup_tl hmem_tl hinj_tl
      simp only [List.length_cons]
      omega

theorem count_le_of_inj {N : Nat} {P Q : Fin N → Bool} (φ : Fin N → Fin N)
    (hmap : ∀ x : Fin N, P x = true → Q (φ x) = true)
    (hinj : ∀ x y : Fin N, P x = true → P y = true → φ x = φ y → x = y) :
    count P ≤ count Q := by
  unfold count
  apply length_le_of_inj_mem
  · exact (List.nodup_finRange N).filter P
  · intro x hx
    rw [List.mem_filter] at hx ⊢
    exact ⟨List.mem_finRange (φ x), hmap x hx.2⟩
  · intro x hx y hy hxy
    rw [List.mem_filter] at hx hy
    exact hinj x y hx.2 hy.2 hxy

/-! ## Section 2: Exact 4-Game Interactive `SM-DSPR` Bridge (ePrint 2024/910) -/

/-- Exact second-preimage predicate `SP(x) := ∃ x' ≠ x, f(x') = f(x)`. -/
def hasSP {X Y : Nat} (f : Fin X → Fin Y) (x : Fin X) : Bool :=
  (List.finRange X).any (fun x' => decide (x' ≠ x ∧ f x' = f x))

/-- Game 0 (`PRE` / `oPRE`): adversary `A(f(x))` outputs any preimage `x*` of `f(x)`. -/
def winPRE {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) (x : Fin X) : Bool :=
  decide (f (A (f x)) = f x)

/-- Game 1 (`TCR` / `SPR`): adversary `A(f(x))` outputs a *distinct* second preimage `x* ≠ x`. -/
def winTCR {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) (x : Fin X) : Bool :=
  decide (f (A (f x)) = f x ∧ A (f x) ≠ x)

/-- Game 2 (`PRE ∧ SP`): `A` succeeds on an input possessing a second preimage. -/
def winG2 {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) (x : Fin X) : Bool :=
  winPRE f A x && hasSP f x

/-- Game 2 exact-hit sub-event (`x* = x ∧ SP(x)`). -/
def winG2Eq {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) (x : Fin X) : Bool :=
  decide (A (f x) = x) && hasSP f x

/-- Game 3 (`PRE ∧ ¬SP`): `A` succeeds on a unique-preimage input (`SP(x) = false`). -/
def winG3 {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) (x : Fin X) : Bool :=
  winPRE f A x && !hasSP f x

/-- The canonical BH19/HK22/2024-910 `DSPR` distinguisher `D_A(x) := (A(f(x)) ≠ x)`. -/
def dsprDistinguisher {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) (x : Fin X) : Bool :=
  decide (A (f x) ≠ x)

/-- `DSPR` winning event `D(x) = SP(x)`. -/
def winDSPR {X Y : Nat} (f : Fin X → Fin Y) (D : Fin X → Bool) (x : Fin X) : Bool :=
  decide (D x = hasSP f x)

/-- Exact deterministic second-preimage witness `φ(x) = first x' ∈ Fin X` with `x' ≠ x ∧ f x' = f x`. -/
def spWitness {X Y : Nat} (f : Fin X → Fin Y) (x : Fin X) : Fin X :=
  match (List.finRange X).find? (fun x' => decide (x' ≠ x ∧ f x' = f x)) with
  | some x' => x'
  | none => x

theorem spWitness_spec {X Y : Nat} (f : Fin X → Fin Y) (x : Fin X)
    (hsp : hasSP f x = true) :
    spWitness f x ≠ x ∧ f (spWitness f x) = f x := by
  unfold spWitness
  unfold hasSP at hsp
  rw [List.any_eq_true] at hsp
  obtain ⟨x0, hx0_mem, hx0_p⟩ := hsp
  cases hfind : (List.finRange X).find? (fun x' => decide (x' ≠ x ∧ f x' = f x)) with
  | none =>
      have hnone := List.find?_eq_none.mp hfind x0 hx0_mem
      rw [hx0_p] at hnone
      contradiction
  | some w =>
      have hw := List.find?_some hfind
      simpa using hw

/-- **Core Conditional-Fiber Lemma (ePrint 2024/910 / BH19):**
On every fiber `f⁻¹(y)` of size `≥ 2`, guessing the exact hidden input `x`
is at most as likely as hitting a distinct sibling `x' ≠ x` (`Pr[x* = x ∧ SP] ≤ Pr[TCR]`). -/
theorem four_game_fiber_bound {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) :
    count (winG2Eq f A) ≤ count (winTCR f A) := by
  apply count_le_of_inj (spWitness f)
  · intro x hx
    unfold winG2Eq at hx
    rw [Bool.and_eq_true] at hx
    have hAx : A (f x) = x := of_decide_eq_true hx.1
    have hsp : hasSP f x = true := hx.2
    obtain ⟨hne, hfeq⟩ := spWitness_spec f x hsp
    unfold winTCR
    rw [decide_eq_true_eq]
    rw [hfeq, hAx]
    exact ⟨rfl, hne.symm⟩
  · intro x y hx hy hφ
    unfold winG2Eq at hx hy
    rw [Bool.and_eq_true] at hx hy
    have hAx : A (f x) = x := of_decide_eq_true hx.1
    have hAy : A (f y) = y := of_decide_eq_true hy.1
    obtain ⟨_, hfx⟩ := spWitness_spec f x hx.2
    obtain ⟨_, hfy⟩ := spWitness_spec f y hy.2
    have hfxy : f x = f y := by rw [← hfx, hφ, hfy]
    rw [← hAx, hfxy, hAy]

/-- **Game 0 Exact Decomposition:** `Pr[PRE] = Pr[TCR] + Pr[x* = x ∧ SP] + Pr[PRE ∧ ¬SP]`. -/
theorem four_game_partition {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) :
    count (winPRE f A) = count (winTCR f A) + count (winG2Eq f A) + count (winG3 f A) := by
  have h1 := count_partition_bool (winPRE f A) (hasSP f)
  have h2 := count_partition_bool (fun x => winPRE f A x && hasSP f x) (fun x => decide (A (f x) ≠ x))
  have htcr : count (fun x => (winPRE f A x && hasSP f x) && decide (A (f x) ≠ x)) = count (winTCR f A) := by
    unfold count; congr 1; apply List.filter_congr
    intro x _
    unfold winPRE winTCR
    by_cases hfeq : f (A (f x)) = f x
    · by_cases hne : A (f x) ≠ x
      · have hsp : hasSP f x = true := by
          unfold hasSP; rw [List.any_eq_true]
          exact ⟨A (f x), List.mem_finRange _, decide_eq_true ⟨hne, hfeq⟩⟩
        simp [hfeq, hne, hsp]
      · simp [hfeq, hne]
    · simp [hfeq]
  have hg2eq : count (fun x => (winPRE f A x && hasSP f x) && !decide (A (f x) ≠ x)) = count (winG2Eq f A) := by
    unfold count; congr 1; apply List.filter_congr
    intro x _
    unfold winPRE winG2Eq
    by_cases heq : A (f x) = x <;> simp [heq]
  unfold winG3
  omega

/-- **Exact 4-Game `DSPR` Identity (zero subtraction underflow):**
`count(winDSPR f D_A) + count(winG2Eq f A) = count(hasSP f) + count(winG3 f A)`. -/
theorem four_game_dspr_exact_identity {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) :
    count (winDSPR f (dsprDistinguisher f A)) + count (winG2Eq f A) =
      count (hasSP f) + count (winG3 f A) := by
  have hD := count_partition_bool (winDSPR f (dsprDistinguisher f A)) (hasSP f)
  have hS := count_partition_bool (hasSP f) (fun x => decide (A (f x) ≠ x))
  have hD1 : count (fun x => winDSPR f (dsprDistinguisher f A) x && hasSP f x) =
      count (fun x => hasSP f x && decide (A (f x) ≠ x)) := by
    unfold count; congr 1; apply List.filter_congr
    intro x _
    unfold winDSPR dsprDistinguisher
    cases hasSP f x <;> simp
  have hD0 : count (fun x => winDSPR f (dsprDistinguisher f A) x && !hasSP f x) =
      count (winG3 f A) := by
    unfold count; congr 1; apply List.filter_congr
    intro x _
    unfold winDSPR dsprDistinguisher winG3 winPRE
    cases hsp : hasSP f x with
    | true => simp
    | false =>
        simp only [Bool.not_false, Bool.and_true]
        by_cases heq : A (f x) = x
        · simp [heq]
        · have hne : f (A (f x)) ≠ f x := by
            intro hfeq
            have htrue : hasSP f x = true := by
              unfold hasSP; rw [List.any_eq_true]
              exact ⟨A (f x), List.mem_finRange _, decide_eq_true ⟨heq, hfeq⟩⟩
            rw [hsp] at htrue; contradiction
          simp [heq, hne]
  have hS0 : count (fun x => hasSP f x && !decide (A (f x) ≠ x)) = count (winG2Eq f A) := by
    unfold count; congr 1; apply List.filter_congr
    intro x _
    unfold winG2Eq
    by_cases heq : A (f x) = x <;> simp [heq]
  omega

/-- **THEOREM (Exact BH19 / HK22 / ePrint 2024/910 4-Game Factor-3 Theorem):**
`Pr[G_0(PRE)] ≤ 3 · Pr[G_1(TCR)] + (Pr[D_A(x) = SP(x)] - Pr[SP(x) = 1])`. -/
theorem four_game_bh19_factor3_bound {X Y : Nat} (f : Fin X → Fin Y) (A : Fin Y → Fin X) :
    count (winPRE f A) + count (hasSP f) ≤
      3 * count (winTCR f A) + count (winDSPR f (dsprDistinguisher f A)) := by
  have hp := four_game_partition f A
  have hf := four_game_fiber_bound f A
  have hd := four_game_dspr_exact_identity f A
  omega

/-- **Sharpness Witness for the Factor-3 `DSPR` Bound (Proposition A.1(3)):**
On `X = Y = Fin 4` with `f = (0, 0, 1, 1)` (two 2-to-1 fibers, `hasSP = 4`) and constant
adversary `A ≡ 0`: `count(PRE) = 2`, `count(TCR) = 1`, `count(winDSPR) = 3`, so the factor-3
bound holds with equality (`2 + 4 = 3·1 + 3`) while the factor-2 bound strictly fails
(`2 + 4 > 2·1 + 3`). -/
theorem dspr_factor3_sharp_counterexample :
    ∃ (f : Fin 4 → Fin 4) (A : Fin 4 → Fin 4),
      count (winPRE f A) + count (hasSP f) =
        3 * count (winTCR f A) + count (winDSPR f (dsprDistinguisher f A)) ∧
      2 * count (winTCR f A) + count (winDSPR f (dsprDistinguisher f A)) <
        count (winPRE f A) + count (hasSP f) := by
  refine ⟨fun x => if x.val < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
          fun _ => ⟨0, by decide⟩, ?_, ?_⟩ <;> decide

/-- Sum of a `Nat`-valued function over `Fin M`. -/
def finSum {M : Nat} (g : Fin M → Nat) : Nat :=
  (List.finRange M).foldl (fun acc i => acc + g i) 0

theorem finSum_add {M : Nat} (g h : Fin M → Nat) :
    finSum (fun i => g i + h i) = finSum g + finSum h := by
  unfold finSum
  suffices ∀ (l : List (Fin M)) (a b : Nat),
      l.foldl (fun acc i => acc + (g i + h i)) (a + b) =
      l.foldl (fun acc i => acc + g i) a + l.foldl (fun acc i => acc + h i) b by
    exact this (List.finRange M) 0 0
  intro l
  induction l with
  | nil => intro a b; rfl
  | cons x tl ih =>
      intro a b
      simp only [List.foldl_cons]
      have heq : a + b + (g x + h x) = (a + g x) + (b + h x) := by omega
      rw [heq]
      exact ih (a + g x) (b + h x)

theorem finSum_const {M : Nat} (c : Nat) :
    finSum (fun (_ : Fin M) => c) = M * c := by
  unfold finSum
  suffices ∀ (l : List (Fin M)) (a : Nat),
      l.foldl (fun acc _ => acc + c) a = a + l.length * c by
    have h := this (List.finRange M) 0
    rw [List.length_finRange, Nat.zero_add] at h
    exact h
  intro l
  induction l with
  | nil => intro a; simp
  | cons x tl ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (a + c), Nat.succ_mul]
      omega

theorem finSum_mul_const {M : Nat} (k : Nat) (g : Fin M → Nat) :
    finSum (fun i => k * g i) = k * finSum g := by
  unfold finSum
  suffices ∀ (l : List (Fin M)) (a : Nat),
      l.foldl (fun acc i => acc + k * g i) (k * a) = k * l.foldl (fun acc i => acc + g i) a by
    have h := this (List.finRange M) 0
    simpa using h
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x tl ih =>
      intro a
      simp only [List.foldl_cons]
      have heq : k * a + k * g x = k * (a + g x) := (Nat.mul_add k a (g x)).symm
      rw [heq]
      exact ih (a + g x)

theorem finSum_le {M : Nat} (g h : Fin M → Nat) (hle : ∀ i : Fin M, g i ≤ h i) :
    finSum g ≤ finSum h := by
  unfold finSum
  suffices ∀ (l : List (Fin M)) (a b : Nat), a ≤ b →
      l.foldl (fun acc i => acc + g i) a ≤ l.foldl (fun acc i => acc + h i) b by
    exact this (List.finRange M) 0 0 (Nat.le_refl 0)
  intro l
  induction l with
  | nil => intro a b hab; exact hab
  | cons x tl ih =>
      intro a b hab
      simp only [List.foldl_cons]
      exact ih (a + g x) (b + h x) (Nat.add_le_add hab (hle x))

/-- **INTERACTIVE RANDOMIZED LIFT (Exact Multi-Target `SM-oPRE` 4-Game Theorem):**
Averages `four_game_bh19_factor3_bound` over arbitrary adversary random tapes and
interactive oracle transcripts `m ∈ Fin M` on all other targets. -/
theorem four_game_interactive_random_oracle_lift {M X Y : Nat}
    (f : Fin X → Fin Y) (A : Fin M → Fin Y → Fin X) :
    finSum (fun m => count (winPRE f (A m))) + M * count (hasSP f) ≤
      3 * finSum (fun m => count (winTCR f (A m))) +
      finSum (fun m => count (winDSPR f (dsprDistinguisher f (A m)))) := by
  have hpoint : ∀ m : Fin M,
      count (winPRE f (A m)) + count (hasSP f) ≤
        3 * count (winTCR f (A m)) + count (winDSPR f (dsprDistinguisher f (A m))) :=
    fun m => four_game_bh19_factor3_bound f (A m)
  have hsum := finSum_le _ _ hpoint
  rw [finSum_add, finSum_const, finSum_add, finSum_mul_const] at hsum
  exact hsum

/-! ## Section 3: Arbitrary-`w` WOTS+ Checksum Antichain & Highest Forged Layer -/

def baseWDigit (w val j : Nat) : Nat := (val / (w ^ j)) % w

def wotsChecksum (w : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun acc d => acc + (w - 1 - d)) 0

theorem wotsChecksum_le_max (w : Nat) (digits : List Nat) :
    wotsChecksum w digits ≤ digits.length * (w - 1) := by
  unfold wotsChecksum
  suffices ∀ (l : List Nat) (a : Nat),
      l.foldl (fun acc d => acc + (w - 1 - d)) a ≤ a + l.length * (w - 1) by
    have h := this digits 0
    simpa using h
  intro l
  induction l with
  | nil => intro a; simp
  | cons d tl ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons]
      have hstep := ih (a + (w - 1 - d))
      have hmul : (tl.length + 1) * (w - 1) = (w - 1) + tl.length * (w - 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega

/-- `w = 16, L1 = 32`: top checksum digit `c_2 = C / 256 ≤ 1` ALWAYS. -/
theorem wots16_top_csum_digit_le_1 (digits : List Nat) (hlen : digits.length = 32) :
    wotsChecksum 16 digits / (16 ^ 2) ≤ 1 := by
  have hle := wotsChecksum_le_max 16 digits
  rw [hlen] at hle
  omega

/-- `w = 8, L1 = 43`: top checksum digit `c_2 = C / 64 ≤ 4` ALWAYS. -/
theorem wots8_top_csum_digit_le_4 (digits : List Nat) (hlen : digits.length = 43) :
    wotsChecksum 8 digits / (8 ^ 2) ≤ 4 := by
  have hle := wotsChecksum_le_max 8 digits
  rw [hlen] at hle
  omega

/-- `w = 4, L1 = 64`: top checksum digit `c_3 = C / 64 ≤ 3` ALWAYS. -/
theorem wots4_top_csum_digit_le_3 (digits : List Nat) (hlen : digits.length = 64) :
    wotsChecksum 4 digits / (4 ^ 3) ≤ 3 := by
  have hle := wotsChecksum_le_max 4 digits
  rw [hlen] at hle
  omega

/-- Exact WOTS+ incomparability core: message-digit weak dominance forces strict checksum drop. -/
theorem wotsChecksum_strict_drop (w : Nat) :
    ∀ (d1 d2 : List Nat),
      d1.length = d2.length →
      (∀ x ∈ d1, x < w) →
      (∀ x ∈ d2, x < w) →
      (∀ i (h1 : i < d1.length) (h2 : i < d2.length), d2[i]'h2 ≤ d1[i]'h1) →
      d1 ≠ d2 →
      wotsChecksum w d1 < wotsChecksum w d2 := by
  suffices ∀ (d1 d2 : List Nat) (a1 a2 : Nat),
      d1.length = d2.length →
      (∀ x ∈ d1, x < w) →
      (∀ x ∈ d2, x < w) →
      (∀ i (h1 : i < d1.length) (h2 : i < d2.length), d2[i]'h2 ≤ d1[i]'h1) →
      (a1 ≤ a2) →
      (a1 < a2 ∨ d1 ≠ d2) →
      d1.foldl (fun acc d => acc + (w - 1 - d)) a1 <
      d2.foldl (fun acc d => acc + (w - 1 - d)) a2 by
    intro d1 d2 hl h1 h2 hdom hne
    exact this d1 d2 0 0 hl h1 h2 hdom (Nat.le_refl 0) (Or.inr hne)
  intro d1
  induction d1 with
  | nil =>
      intro d2 a1 a2 hl _ _ _ _ hor
      cases d2 with
      | nil =>
          cases hor with
          | inl hlt => exact hlt
          | inr hne => exact absurd rfl hne
      | cons _ _ => simp at hl
  | cons x1 tl1 ih =>
      intro d2 a1 a2 hl h1 h2 hdom hle hor
      cases d2 with
      | nil => simp at hl
      | cons x2 tl2 =>
          simp only [List.foldl_cons]
          have hlen_tl : tl1.length = tl2.length := by simpa using hl
          have hx1 : x1 < w := h1 x1 List.mem_cons_self
          have hx2 : x2 < w := h2 x2 List.mem_cons_self
          have hdom0 : x2 ≤ x1 := hdom 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have hdom_tl : ∀ i (ht1 : i < tl1.length) (ht2 : i < tl2.length),
              tl2[i]'ht2 ≤ tl1[i]'ht1 := fun i ht1 ht2 =>
            hdom (i + 1) (Nat.succ_lt_succ ht1) (Nat.succ_lt_succ ht2)
          have hle' : a1 + (w - 1 - x1) ≤ a2 + (w - 1 - x2) := by omega
          have hor' : a1 + (w - 1 - x1) < a2 + (w - 1 - x2) ∨ tl1 ≠ tl2 := by
            by_cases hxeq : x1 = x2
            · cases hor with
              | inl hlt => left; omega
              | inr hne => right; intro htleq; exact hne (by rw [hxeq, htleq])
            · left; omega
          exact ih tl2 (a1 + (w - 1 - x1)) (a2 + (w - 1 - x2)) hlen_tl
            (fun y hy => h1 y (List.mem_cons_of_mem x1 hy))
            (fun y hy => h2 y (List.mem_cons_of_mem x2 hy))
            hdom_tl hle' hor'

/-- Strict integer order `a < b < w^k` implies a strictly smaller base-`w` digit. -/
theorem exists_digit_lt_of_lt (w : Nat) (hw : 2 ≤ w) :
    ∀ (k a b : Nat), a < b → b < w ^ k →
      ∃ j < k, baseWDigit w a j < baseWDigit w b j
  | 0, _, _, _, hb => by simp at hb; omega
  | k + 1, a, b, hab, hb => by
      have hwpos : 0 < w := by omega
      have hwp : w ^ (k + 1) = w ^ k * w := Nat.pow_succ w k
      have hdiv_lt : b / w < w ^ k := by
        rw [Nat.div_lt_iff_lt_mul hwpos, ← hwp]; exact hb
      by_cases hq : a / w < b / w
      · obtain ⟨j, hj, hdig⟩ := exists_digit_lt_of_lt w hw k (a / w) (b / w) hq hdiv_lt
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        unfold baseWDigit at hdig ⊢
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        exact hdig
      · have hqeq : a / w = b / w := by
          have hle : a / w ≤ b / w := Nat.div_le_div_right (Nat.le_of_lt hab)
          omega
        have hrem_lt : a % w < b % w := by
          have ha := Nat.div_add_mod a w
          have hb' := Nat.div_add_mod b w
          rw [hqeq] at ha
          omega
        exact ⟨0, Nat.zero_lt_succ k, by simpa [baseWDigit] using hrem_lt⟩

/-- Top-down hypertree highest-forged-layer isolation lemma. -/
theorem exists_highest_forged_layer {d : Nat} (fresh : Fin d → Bool)
    (hex : ∃ ℓ : Fin d, fresh ℓ = true) :
    ∃ ℓStar : Fin d, fresh ℓStar = true ∧ ∀ ℓ : Fin d, ℓStar.val < ℓ.val → fresh ℓ = false := by
  induction d with
  | zero => obtain ⟨ℓ, _⟩ := hex; exact Fin.elim0 ℓ
  | succ n ih =>
      by_cases htop : fresh ⟨n, Nat.lt_succ_self n⟩ = true
      · refine ⟨⟨n, Nat.lt_succ_self n⟩, htop, ?_⟩
        intro ℓ hlt
        have hlt2 := ℓ.isLt
        dsimp at hlt
        omega
      · have htop_f : fresh ⟨n, Nat.lt_succ_self n⟩ = false := by
          cases h : fresh ⟨n, Nat.lt_succ_self n⟩ <;> simp_all
        let fresh' : Fin n → Bool := fun i => fresh ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        have hex' : ∃ i : Fin n, fresh' i = true := by
          obtain ⟨ℓ, hℓ⟩ := hex
          by_cases hlt : ℓ.val < n
          · exact ⟨⟨ℓ.val, hlt⟩, hℓ⟩
          · have hlt2 := ℓ.isLt
            have heq : ℓ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
            rw [heq, htop_f] at hℓ; contradiction
        obtain ⟨iStar, hiT, hiMax⟩ := ih fresh' hex'
        refine ⟨⟨iStar.val, Nat.lt_succ_of_lt iStar.isLt⟩, hiT, ?_⟩
        intro ℓ hlt
        by_cases hln : ℓ.val < n
        · exact hiMax ⟨ℓ.val, hln⟩ hlt
        · have hlt2 := ℓ.isLt
          have heq : ℓ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact htop_f

/-! ## Section 4: Exact `BadCol`-Preserving Hybrid, Arbitrary-`w` Chain Extraction & `BLINCS-0x67` -/

/-- **Finding 2 Formalization (bots working for Ulrich):**
In `G_2`, partition `Win_0` by `BadCol_0` BEFORE any `SM-UD` hop, charge `BadCol_0`
once to two-phase `SMTCR`, and telescope `h(0) = count(Win_0 ∧ ¬BadCol_0)` across
`k` `SM-UD` hybrid hops to `h(k)` (`SMPRE`). -/
theorem badCol_hybrid_telescope {N : Nat} (Win0 BadCol0 : Fin N → Bool)
    (h : Nat → Nat) (k : Nat)
    (h0 : h 0 = count (fun x => Win0 x && !BadCol0 x)) :
    count Win0 ≤ count BadCol0 + sumSteps k h + h k := by
  have hpart := count_partition_bool Win0 BadCol0
  have hbad : count (fun x => Win0 x && BadCol0 x) ≤ count BadCol0 :=
    count_mono (fun x hx => by
      cases hW : Win0 x <;> cases hB : BadCol0 x <;> simp_all)
  have htel := natDist_telescope h k
  have hdiff : h 0 ≤ natDist (h 0) (h k) + h k := by
    unfold natDist
    split <;> omega
  omega

/-- Iterated WOTS+ chain function starting at step `s` for `steps` steps:
`chainIter F s 0 x = x`, `chainIter F s (n + 1) x = chainIter F (s + 1) n (F s x)`. -/
def chainIter {α : Type} (F : Nat → α → α) : Nat → Nat → α → α
  | _, 0, x => x
  | s, n + 1, x => chainIter F (s + 1) n (F s x)

theorem chainIter_add {α : Type} (F : Nat → α → α) :
    ∀ (m n s : Nat) (x : α),
      chainIter F s (m + n) x = chainIter F (s + m) n (chainIter F s m x)
  | 0, n, s, x => by simp [chainIter]
  | m + 1, n, s, x => by
      have h1 : m + 1 + n = (m + n) + 1 := by omega
      rw [h1]
      simp only [chainIter]
      rw [chainIter_add F m n (s + 1) (F s x)]
      have h2 : s + 1 + m = s + (m + 1) := by omega
      rw [h2]

/-- Core suffix collision extraction on any chain segment `[s, s + m)`:
if `u ≠ v` reach the same endpoint after `m` steps, there is an explicit step
`j ∈ [s, s + m)` where the two iterates differ yet collide under `F j`. -/
theorem chain_suffix_first_collision {α : Type} [DecidableEq α]
    (F : Nat → α → α) :
    ∀ (m s : Nat) (u v : α),
      u ≠ v →
      chainIter F s m u = chainIter F s m v →
      ∃ j, s ≤ j ∧ j < s + m ∧
        chainIter F s (j - s) u ≠ chainIter F s (j - s) v ∧
        F j (chainIter F s (j - s) u) = F j (chainIter F s (j - s) v)
  | 0, _, u, v, hne, heq => absurd heq hne
  | m + 1, s, u, v, hne, heq => by
      simp only [chainIter] at heq
      by_cases hstep : F s u = F s v
      · refine ⟨s, Nat.le_refl s, by omega, ?_, ?_⟩
        · simpa [chainIter] using hne
        · simpa [chainIter] using hstep
      · obtain ⟨j, hjs, hjlt, hdiff, hcol⟩ :=
          chain_suffix_first_collision F m (s + 1) (F s u) (F s v) hstep heq
        refine ⟨j, by omega, by omega, ?_, ?_⟩
        · have hsub : j - s = (j - (s + 1)) + 1 := by omega
          rw [hsub]
          simpa [chainIter] using hdiff
        · have hsub : j - s = (j - (s + 1)) + 1 := by omega
          rw [hsub]
          simpa [chainIter] using hcol

/-- **Arbitrary-`w` Strict-Smaller-Digit Extraction (`d* < d ≤ w - 1`):**
Either `F (d - 1) z* = x_d` (direct `SMPRE` preimage!) OR there is an explicit
`SMTCR` collision against an **honest suffix node** at step `j ∈ [d, w - 2]`
(the exact suffix range checked by `BadCol` across all `SM-UD` hops!). -/
theorem wots_chain_suffix_badcol_or_pre {α : Type} [DecidableEq α]
    (F : Nat → α → α) (w d dStar : Nat) (xStar xHonD : α)
    (hdStar : dStar < d) (hd : d ≤ w - 1)
    (htip : chainIter F dStar ((w - 1) - dStar) xStar = chainIter F d ((w - 1) - d) xHonD) :
    let zStar := chainIter F dStar ((d - 1) - dStar) xStar
    let yStar := F (d - 1) zStar
    yStar = xHonD ∨
      ∃ j, d ≤ j ∧ j < w - 1 ∧
        chainIter F d (j - d) yStar ≠ chainIter F d (j - d) xHonD ∧
        F j (chainIter F d (j - d) yStar) = F j (chainIter F d (j - d) xHonD) := by
  intro zStar yStar
  by_cases hy : yStar = xHonD
  · exact Or.inl hy
  · right
    have hsplit : (w - 1) - dStar = ((d - 1) - dStar) + (1 + ((w - 1) - d)) := by omega
    rw [hsplit, chainIter_add] at htip
    have hidx : dStar + ((d - 1) - dStar) = d - 1 := by omega
    rw [hidx] at htip
    have hstep1 : chainIter F (d - 1) (1 + ((w - 1) - d)) zStar =
                  chainIter F d ((w - 1) - d) yStar := by
      have h1 : 1 + ((w - 1) - d) = ((w - 1) - d) + 1 := by omega
      rw [h1]
      simp only [chainIter]
      have hd1 : d - 1 + 1 = d := by omega
      rw [hd1]
    rw [hstep1] at htip
    have hcol := chain_suffix_first_collision F ((w - 1) - d) d yStar xHonD hy htip
    obtain ⟨j, hjd, hjlt, hne, heq⟩ := hcol
    exact ⟨j, hjd, by omega, hne, heq⟩

/-- **Corollary (`w = 2`, 1-step WOTS+):** No suffix steps exist (`[1, 0]` is empty),
so `d* < d` forces `F 0 x* = x_1` deterministically with `0` `SM-UD` hops! -/
theorem wots_chain_w2_direct_pre {α : Type} [DecidableEq α]
    (F : Nat → α → α) (xStar xHon1 : α)
    (htip : chainIter F 0 1 xStar = chainIter F 1 0 xHon1) :
    F 0 xStar = xHon1 := by
  have h := wots_chain_suffix_badcol_or_pre F 2 1 0 xStar xHon1 (by omega) (by omega) htip
  rcases h with hpre | ⟨j, h1, h2, _, _⟩
  · simpa [chainIter] using hpre
  · omega

/-- **Arbitrary-`w` Equal-Digit `SUF-CMA` Extraction (`d* = d`, `x* ≠ x_d`):**
Forces an explicit collision against an honest suffix node at `j ∈ [d, w - 2]`. -/
theorem wots_equal_digit_suffix_badcol {α : Type} [DecidableEq α]
    (F : Nat → α → α) (w d : Nat) (xStar xHonD : α)
    (_hd : d ≤ w - 1) (hne : xStar ≠ xHonD)
    (htip : chainIter F d ((w - 1) - d) xStar = chainIter F d ((w - 1) - d) xHonD) :
    ∃ j, d ≤ j ∧ j < w - 1 ∧
      chainIter F d (j - d) xStar ≠ chainIter F d (j - d) xHonD ∧
      F j (chainIter F d (j - d) xStar) = F j (chainIter F d (j - d) xHonD) := by
  obtain ⟨j, hjd, hjlt, hdiff, hcol⟩ :=
    chain_suffix_first_collision F ((w - 1) - d) d xStar xHonD hne htip
  exact ⟨j, hjd, by omega, hdiff, hcol⟩

/-- **Constructive Single-Layer 3-ary (or k-ary) Honest `SM-TCR` Extractor:**
For any compression map `H : List α → α` applied to chunked layers, if two input
lists of equal length differ at some element yet produce equal layer outputs,
there is an explicit chunk index colliding against the honest chunk. -/
theorem layer_chunk_collision {α : Type} [DecidableEq α]
    (H : Nat → List α → α) :
    ∀ (idx : Nat) (xs ys : List (List α)),
      xs.length = ys.length →
      xs ≠ ys →
      (xs.zipIdx idx).map (fun p => H p.2 p.1) =
      (ys.zipIdx idx).map (fun p => H p.2 p.1) →
      ∃ j u v, u ≠ v ∧ H j u = H j v ∧ (u, j) ∈ xs.zipIdx idx ∧ (v, j) ∈ ys.zipIdx idx
  | _, [], [], _, hne, _ => absurd rfl hne
  | _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _ => by simp at hlen
  | idx, x :: xt, y :: yt, hlen, hne, hmap => by
      simp only [List.zipIdx_cons, List.map_cons, List.cons.injEq] at hmap
      obtain ⟨hhd, htl⟩ := hmap
      by_cases hxy : x = y
      · have htlne : xt ≠ yt := fun h => hne (by rw [hxy, h])
        have htllen : xt.length = yt.length := by simpa using hlen
        obtain ⟨j, u, v, huv, hcol, hu, hv⟩ :=
          layer_chunk_collision H (idx + 1) xt yt htllen htlne htl
        exact ⟨j, u, v, huv, hcol, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
      · exact ⟨idx, x, y, hxy, hhd, List.mem_cons_self, List.mem_cons_self⟩

def sharedSmUdHybrids (w : Nat) : Nat := w - 2

theorem shared_sm_ud_w16 : sharedSmUdHybrids 16 = 14 := rfl
theorem shared_sm_ud_w8  : sharedSmUdHybrids 8  = 6  := rfl
theorem shared_sm_ud_w4  : sharedSmUdHybrids 4  = 2  := rfl
theorem shared_sm_ud_w2  : sharedSmUdHybrids 2  = 0  := rfl

/-- **Abstract Finite-Space Event-Counting Composition Skeleton (`SLINCS-N[Π_short, Π_msg]`):**
Combines `G_0 → G_1` (`PRF`), `P`-seed collision abort (`badSeed`), `BadCol` charged once
in `G_2` before any `SM-UD` hop, `k = w - 2` shared-step `SM-UD` hybrids (`hUd`), and final-hybrid
partition (`itsr + oPRE + PRE`) over a common finite probability space `Fin N`. -/
theorem blincs_0x67_suf_cma_game_composition {N : Nat}
    (winG0 winG1 badSeed badCol : Fin N → Bool)
    (hUd : Nat → Nat) (k : Nat) (itsr oPRE PRE : Nat)
    (hUd0 : hUd 0 = count (fun x => winG1 x && !badSeed x && !badCol x))
    (hFinal : hUd k ≤ itsr + oPRE + PRE) :
    count winG0 ≤
      natDist (count winG0) (count winG1) +
      count badSeed + count badCol +
      sumSteps k hUd + itsr + oPRE + PRE := by
  have h01 : count winG0 ≤ natDist (count winG0) (count winG1) + count winG1 := by
    unfold natDist; split <;> omega
  have h1 : count winG1 ≤ count badSeed + count (fun x => winG1 x && !badSeed x) := by
    have hp := count_partition_bool winG1 badSeed
    have hm : count (fun x => winG1 x && badSeed x) ≤ count badSeed :=
      count_mono (fun x hx => (Bool.and_eq_true _ _ |>.mp hx).2)
    omega
  have h2 : count (fun x => winG1 x && !badSeed x) ≤
      count badCol + count (fun x => winG1 x && !badSeed x && !badCol x) := by
    have hp := count_partition_bool (fun x => winG1 x && !badSeed x) badCol
    have hm : count (fun x => (winG1 x && !badSeed x) && badCol x) ≤ count badCol :=
      count_mono (fun x hx => (Bool.and_eq_true _ _ |>.mp hx).2)
    omega
  have htel := natDist_telescope hUd k
  have hdiff : hUd 0 ≤ natDist (hUd 0) (hUd k) + hUd k := by
    unfold natDist; split <;> omega
  omega

/-- Multi-level `k`-ary tree fold (`0x7` `FORS_ROOT` & `0xA` `WOTS_OTK`):
for any deterministic chunker `chunk` preserving distinctness (`xs ≠ ys → chunk xs ≠ chunk ys`),
if two distinct input vectors reach the same root after `levels` layers, there is an
explicit level `lv < levels` and chunk index where distinct inputs collide under `H lv`. -/
def multiLayerFold {α : Type} (chunk : List α → List (List α)) (H : Nat → Nat → List α → α) :
    Nat → List α → List α
  | 0, xs => xs
  | lv + 1, xs =>
      let prev := multiLayerFold chunk H lv xs
      ((chunk prev).zipIdx 0).map (fun p => H lv p.2 p.1)

theorem multiLayerFold_honest_tcr {α : Type} [DecidableEq α]
    (chunk : List α → List (List α)) (H : Nat → Nat → List α → α)
    (hchunk_len : ∀ xs ys, xs.length = ys.length → (chunk xs).length = (chunk ys).length)
    (hchunk_inj : ∀ xs ys, xs.length = ys.length → xs ≠ ys → chunk xs ≠ chunk ys) :
    ∀ (levels : Nat) (xs ys : List α),
      xs.length = ys.length →
      xs ≠ ys →
      multiLayerFold chunk H levels xs = multiLayerFold chunk H levels ys →
      ∃ lv < levels, ∃ j u v, u ≠ v ∧ H lv j u = H lv j v ∧
        (u, j) ∈ (chunk (multiLayerFold chunk H lv xs)).zipIdx 0 ∧
        (v, j) ∈ (chunk (multiLayerFold chunk H lv ys)).zipIdx 0
  | 0, _, _, _, hne, heq => absurd heq hne
  | lv + 1, xs, ys, hlen, hne, heq => by
      by_cases hprev : multiLayerFold chunk H lv xs = multiLayerFold chunk H lv ys
      · obtain ⟨l0, hl0, j, u, v, huv, hcol, hu, hv⟩ :=
          multiLayerFold_honest_tcr chunk H hchunk_len hchunk_inj lv xs ys hlen hne hprev
        exact ⟨l0, Nat.lt_succ_of_lt hl0, j, u, v, huv, hcol, hu, hv⟩
      · have hplen : (multiLayerFold chunk H lv xs).length =
                     (multiLayerFold chunk H lv ys).length := by
          clear hprev heq
          induction lv with
          | zero => exact hlen
          | succ m ih =>
              simp only [multiLayerFold, List.length_map, List.length_zipIdx]
              exact hchunk_len _ _ ih
        have hclen := hchunk_len _ _ hplen
        have hcne := hchunk_inj _ _ hplen hprev
        simp only [multiLayerFold] at heq
        obtain ⟨j, u, v, huv, hcol, hu, hv⟩ :=
          layer_chunk_collision (H lv) 0 _ _ hclen hcne heq
        exact ⟨lv, Nat.lt_succ_self lv, j, u, v, huv, hcol, hu, hv⟩

/-! ## Section 5: `SLINCS-N[Π_short, Π_msg]` 64-Bit `addr_8` Packing, Disjointness, Injectivity & Merkle Extraction -/

/-- Little-endian 64-bit `addr_8` packers (`PID ∈ [0,256)` in `[63:56]`, `dom ∈ [0,16)` in `[55:52]`,
fast-changing step/index counter in the low 32 bits `lo32 = addr % 2^32`). -/
def packSimple64 (pid dom sub : Nat) : Nat :=
  pid * 2 ^ 56 + dom * 2 ^ 52 + sub

def packFors64 (pid dom leaf r idx : Nat) : Nat :=
  pid * 2 ^ 56 + dom * 2 ^ 52 + leaf * 2 ^ 16 + r * 2 ^ 12 + idx

def packWots64 (pid dom layer gkp chain step : Nat) : Nat :=
  pid * 2 ^ 56 + dom * 2 ^ 52 + layer * 2 ^ 50 + gkp * 2 ^ 12 + chain * 16 + step

def packWotsOtk64 (pid layer gkp lvl grp : Nat) : Nat :=
  pid * 2 ^ 56 + 10 * 2 ^ 52 + layer * 2 ^ 50 + gkp * 2 ^ 12 + lvl * 256 + grp

def packHtNode64 (pid layer tree heapId : Nat) : Nat :=
  pid * 2 ^ 56 + 11 * 2 ^ 52 + layer * 2 ^ 50 + tree * 2 ^ 16 + heapId

/-- Extract `(pid, dom)` tag `bits [63:52]` from any 64-bit `addr_8`. -/
def addr64Tag (a : Nat) : Nat := a / 2 ^ 52

/-- Binary-tree heap index `2^(hMax - h) + u` for height `1 ≤ h ≤ hMax`, index `u < 2^(hMax - h)`.
Height `0` is the leaf level; the tree root sits at `(h = hMax, u = 0)` with `heapId = 1`. -/
def heapId (hMax h u : Nat) : Nat := 2 ^ (hMax - h) + u

/-- The final top-tree root merge `(h = hMax, u = 0)` has `heapId = 1 < 2^hMax`,
falling cleanly inside the verified `1 ≤ h ≤ hMax` address range. -/
theorem heapId_root_eq_one (hMax : Nat) : heapId hMax hMax 0 = 1 := by
  simp [heapId]

/-- **Heap-Index Bijectivity:** `heapId hMax h u` uniquely determines `(h, u)` and fits in `< 2^hMax`. -/
theorem heapId_lt_pow (hMax h u : Nat) (hh1 : 1 ≤ h) (hh2 : h ≤ hMax) (hu : u < 2 ^ (hMax - h)) :
    heapId hMax h u < 2 ^ hMax := by
  unfold heapId
  have h1 : 2 ^ (hMax - h) + 2 ^ (hMax - h) = 2 ^ (hMax - h + 1) := by
    rw [Nat.pow_succ]; omega
  have h2 : 2 ^ (hMax - h + 1) ≤ 2 ^ hMax :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem heapId_injective (hMax h1 h2 u1 u2 : Nat)
    (_hh1a : 1 ≤ h1) (hh1b : h1 ≤ hMax) (hu1 : u1 < 2 ^ (hMax - h1))
    (_hh2a : 1 ≤ h2) (hh2b : h2 ≤ hMax) (hu2 : u2 < 2 ^ (hMax - h2))
    (heq : heapId hMax h1 u1 = heapId hMax h2 u2) :
    h1 = h2 ∧ u1 = u2 := by
  unfold heapId at heq
  have hheq : h1 = h2 := by
    rcases Nat.lt_trichotomy h1 h2 with hlt | heq' | hgt
    · have hstep : hMax - h2 + 1 ≤ hMax - h1 := by omega
      have hp : 2 ^ (hMax - h2 + 1) ≤ 2 ^ (hMax - h1) := Nat.pow_le_pow_right (by omega) hstep
      rw [Nat.pow_succ] at hp
      omega
    · exact heq'
    · have hstep : hMax - h1 + 1 ≤ hMax - h2 := by omega
      have hp : 2 ^ (hMax - h1 + 1) ≤ 2 ^ (hMax - h2) := Nat.pow_le_pow_right (by omega) hstep
      rw [Nat.pow_succ] at hp
      omega
  subst hheq
  exact ⟨rfl, by omega⟩

/-- **Universal Domain-Tag Extraction:** every `SLINCS-N[Π_short, Π_msg]` domain fits in `< 2^64`
and exposes its exact `pid * 16 + dom` tag in bits `[63:52]`, proving all 12 active domains
(`0x0`, `0x2..0xC`) pairwise disjoint! -/
theorem addr64Tag_packSimple (pid dom sub : Nat) (hpid : pid < 256) (hdom : dom < 16)
    (hsub : sub < 2 ^ 32) :
    packSimple64 pid dom sub < 2 ^ 64 ∧ addr64Tag (packSimple64 pid dom sub) = pid * 16 + dom := by
  unfold packSimple64 addr64Tag; omega

theorem packSimple64_injective
    (pid1 dom1 sub1 pid2 dom2 sub2 : Nat)
    (hdom1 : dom1 < 16) (hsub1 : sub1 < 2 ^ 32)
    (hdom2 : dom2 < 16) (hsub2 : sub2 < 2 ^ 32)
    (heq : packSimple64 pid1 dom1 sub1 = packSimple64 pid2 dom2 sub2) :
    pid1 = pid2 ∧ dom1 = dom2 ∧ sub1 = sub2 := by
  unfold packSimple64 at heq; omega

theorem addr64Tag_packFors (pid dom leaf r idx : Nat)
    (hpid : pid < 256) (hdom : dom < 16) (hl : leaf < 2 ^ 36) (hr : r < 16) (hi : idx < 2 ^ 12) :
    packFors64 pid dom leaf r idx < 2 ^ 64 ∧
    addr64Tag (packFors64 pid dom leaf r idx) = pid * 16 + dom := by
  unfold packFors64 addr64Tag; omega

theorem addr64Tag_packWots (pid dom layer gkp chain step : Nat)
    (hpid : pid < 256) (hdom : dom < 16) (hl : layer < 4) (hg : gkp < 2 ^ 38)
    (hc : chain < 256) (hs : step < 16) :
    packWots64 pid dom layer gkp chain step < 2 ^ 64 ∧
    addr64Tag (packWots64 pid dom layer gkp chain step) = pid * 16 + dom := by
  unfold packWots64 addr64Tag; omega

theorem addr64Tag_packWotsOtk (pid layer gkp lvl grp : Nat)
    (hpid : pid < 256) (hl : layer < 4) (hg : gkp < 2 ^ 38) (hv : lvl < 16) (hr : grp < 256) :
    packWotsOtk64 pid layer gkp lvl grp < 2 ^ 64 ∧
    addr64Tag (packWotsOtk64 pid layer gkp lvl grp) = pid * 16 + 10 := by
  unfold packWotsOtk64 addr64Tag; omega

theorem addr64Tag_packHtNode (pid layer tree hId : Nat)
    (hpid : pid < 256) (hl : layer < 4) (ht : tree < 2 ^ 34) (hh : hId < 2 ^ 16) :
    packHtNode64 pid layer tree hId < 2 ^ 64 ∧
    addr64Tag (packHtNode64 pid layer tree hId) = pid * 16 + 11 := by
  unfold packHtNode64 addr64Tag; omega

/-- **Pairwise Domain Disjointness:** any two addresses with distinct `(pid, dom)` tags differ. -/
theorem addr64_disjoint_of_tag_ne (a b : Nat) (hne : addr64Tag a ≠ addr64Tag b) : a ≠ b :=
  fun heq => hne (heq ▸ rfl)

/-- **Within-Domain Injectivity** for all four parameterized `addr_8` families. -/
theorem packFors64_injective
    (pid1 dom1 leaf1 r1 idx1 pid2 dom2 leaf2 r2 idx2 : Nat)
    (hd1 : dom1 < 16) (hl1 : leaf1 < 2 ^ 36) (hr1 : r1 < 16) (hi1 : idx1 < 2 ^ 12)
    (hd2 : dom2 < 16) (hl2 : leaf2 < 2 ^ 36) (hr2 : r2 < 16) (hi2 : idx2 < 2 ^ 12)
    (heq : packFors64 pid1 dom1 leaf1 r1 idx1 = packFors64 pid2 dom2 leaf2 r2 idx2) :
    pid1 = pid2 ∧ dom1 = dom2 ∧ leaf1 = leaf2 ∧ r1 = r2 ∧ idx1 = idx2 := by
  unfold packFors64 at heq; omega

theorem packWots64_injective
    (pid1 dom1 l1 g1 c1 s1 pid2 dom2 l2 g2 c2 s2 : Nat)
    (hd1 : dom1 < 16) (hl1 : l1 < 4) (hg1 : g1 < 2 ^ 38) (hc1 : c1 < 256) (hs1 : s1 < 16)
    (hd2 : dom2 < 16) (hl2 : l2 < 4) (hg2 : g2 < 2 ^ 38) (hc2 : c2 < 256) (hs2 : s2 < 16)
    (heq : packWots64 pid1 dom1 l1 g1 c1 s1 = packWots64 pid2 dom2 l2 g2 c2 s2) :
    pid1 = pid2 ∧ dom1 = dom2 ∧ l1 = l2 ∧ g1 = g2 ∧ c1 = c2 ∧ s1 = s2 := by
  unfold packWots64 at heq; omega

theorem packWotsOtk64_injective
    (pid1 l1 g1 lv1 gr1 pid2 l2 g2 lv2 gr2 : Nat)
    (hl1 : l1 < 4) (hg1 : g1 < 2 ^ 38) (hv1 : lv1 < 16) (hr1 : gr1 < 256)
    (hl2 : l2 < 4) (hg2 : g2 < 2 ^ 38) (hv2 : lv2 < 16) (hr2 : gr2 < 256)
    (heq : packWotsOtk64 pid1 l1 g1 lv1 gr1 = packWotsOtk64 pid2 l2 g2 lv2 gr2) :
    pid1 = pid2 ∧ l1 = l2 ∧ g1 = g2 ∧ lv1 = lv2 ∧ gr1 = gr2 := by
  unfold packWotsOtk64 at heq; omega

theorem packHtNode64_injective
    (pid1 l1 t1 h1 pid2 l2 t2 h2 : Nat)
    (hl1 : l1 < 4) (ht1 : t1 < 2 ^ 34) (hh1 : h1 < 2 ^ 16)
    (hl2 : l2 < 4) (ht2 : t2 < 2 ^ 34) (hh2 : h2 < 2 ^ 16)
    (heq : packHtNode64 pid1 l1 t1 h1 = packHtNode64 pid2 l2 t2 h2) :
    pid1 = pid2 ∧ l1 = l2 ∧ t1 = t2 ∧ h1 = h2 := by
  unfold packHtNode64 at heq; omega

/-- **Zero-Carry Low-32-Bit Increment Invariants:**
Incrementing the WOTS+ step `s → s + 1` (`s + 1 < 16`), FORS leaf/node index `idx → idx + 1`
(`idx + 1 < 2^12`), or WOTS_OTK fold group `grp → grp + 1` (`grp + 1 < 256`) preserves the
upper 32-bit word `addr / 2^32` identically and increments `addr % 2^32` by 1 with zero carry. -/
theorem packWots64_step_zero_carry (pid dom l g c s : Nat) (hs : s + 1 < 16) :
    packWots64 pid dom l g c (s + 1) / 2 ^ 32 = packWots64 pid dom l g c s / 2 ^ 32 ∧
    packWots64 pid dom l g c (s + 1) % 2 ^ 32 = packWots64 pid dom l g c s % 2 ^ 32 + 1 := by
  unfold packWots64; omega

theorem packFors64_idx_zero_carry (pid dom leaf r idx : Nat) (hi : idx + 1 < 2 ^ 12) :
    packFors64 pid dom leaf r (idx + 1) / 2 ^ 32 = packFors64 pid dom leaf r idx / 2 ^ 32 ∧
    packFors64 pid dom leaf r (idx + 1) % 2 ^ 32 = packFors64 pid dom leaf r idx % 2 ^ 32 + 1 := by
  unfold packFors64; omega

theorem packWotsOtk64_grp_zero_carry (pid l g lv grp : Nat) (hg : grp + 1 < 256) :
    packWotsOtk64 pid l g lv (grp + 1) / 2 ^ 32 = packWotsOtk64 pid l g lv grp / 2 ^ 32 ∧
    packWotsOtk64 pid l g lv (grp + 1) % 2 ^ 32 = packWotsOtk64 pid l g lv grp % 2 ^ 32 + 1 := by
  unfold packWotsOtk64; omega

/-- **Honest-Path Merkle Pair & Collision Extractors (`0x6` `FORS_NODE` & `0xB`/`0xC` `HT_NODE`/`HT_ROOT`):**
`merklePair H h idx x ax k` returns the exact ordered child pair `(L1, R1)` hashed at step `k`
(height `h + k`) along the honest authentication path `(x, ax)`. Both theorems below prove that
the adversary's colliding pair `(L2, R2)` collides directly against the honest path's own
`merklePair H h idx x ax (j - h)` at height `j` — covering BOTH differing leaves (`x ≠ y`)
and equal leaves with differing authentication paths (`x = y, ax ≠ ay`, needed for `SUF-CMA` Case (a)). -/
def merkleEval {α : Type} (H : Nat → α → α → α) :
    Nat → Nat → α → List α → α
  | _, _, node, [] => node
  | h, idx, node, sib :: rest =>
      let parent := if idx % 2 = 0 then H h node sib else H h sib node
      merkleEval H (h + 1) (idx / 2) parent rest

def merklePair {α : Type} (H : Nat → α → α → α) :
    Nat → Nat → α → List α → Nat → α × α
  | _, _, node, [], _ => (node, node)
  | _, idx, node, sib :: _, 0 =>
      if idx % 2 = 0 then (node, sib) else (sib, node)
  | h, idx, node, sib :: rest, k + 1 =>
      let parent := if idx % 2 = 0 then H h node sib else H h sib node
      merklePair H (h + 1) (idx / 2) parent rest k

theorem merkle_auth_path_collision {α : Type} [DecidableEq α]
    (H : Nat → α → α → α) :
    ∀ (h idx : Nat) (x y : α) (ax ay : List α),
      ax.length = ay.length →
      x ≠ y →
      merkleEval H h idx x ax = merkleEval H h idx y ay →
      ∃ j L2 R2, h ≤ j ∧ j < h + ax.length ∧
        let (L1, R1) := merklePair H h idx x ax (j - h)
        (L1, R1) ≠ (L2, R2) ∧ H j L1 R1 = H j L2 R2
  | _, _, x, y, [], [], _, hne, heq => absurd heq hne
  | _, _, _, _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _, _, _, _ :: _, [], hlen, _, _ => by simp at hlen
  | h, idx, x, y, sx :: rx, sy :: ry, hlen, hne, heq => by
      simp only [merkleEval] at heq
      let p1 := if idx % 2 = 0 then H h x sx else H h sx x
      let p2 := if idx % 2 = 0 then H h y sy else H h sy y
      by_cases hp : p1 = p2
      · by_cases hbit : idx % 2 = 0
        · refine ⟨h, y, sy, Nat.le_refl h, by simp, ?_⟩
          simp only [Nat.sub_self, merklePair, hbit, ↓reduceIte]
          refine ⟨fun hpair => hne (Prod.mk.inj hpair).1, ?_⟩
          simpa [p1, p2, hbit] using hp
        · refine ⟨h, sy, y, Nat.le_refl h, by simp, ?_⟩
          simp only [Nat.sub_self, merklePair, hbit, ↓reduceIte]
          refine ⟨fun hpair => hne (Prod.mk.inj hpair).2, ?_⟩
          simpa [p1, p2, hbit] using hp
      · have hrl : rx.length = ry.length := by simpa using hlen
        obtain ⟨j, L2, R2, hj1, hj2, hres⟩ :=
          merkle_auth_path_collision H (h + 1) (idx / 2) p1 p2 rx ry hrl hp heq
        refine ⟨j, L2, R2, by omega, by simp; omega, ?_⟩
        have hsub : j - h = (j - (h + 1)) + 1 := by omega
        rw [hsub]
        simpa [merklePair, p1] using hres

theorem merkle_equal_leaf_diff_path_collision {α : Type} [DecidableEq α]
    (H : Nat → α → α → α) :
    ∀ (h idx : Nat) (x : α) (ax ay : List α),
      ax.length = ay.length →
      ax ≠ ay →
      merkleEval H h idx x ax = merkleEval H h idx x ay →
      ∃ j L2 R2, h ≤ j ∧ j < h + ax.length ∧
        let (L1, R1) := merklePair H h idx x ax (j - h)
        (L1, R1) ≠ (L2, R2) ∧ H j L1 R1 = H j L2 R2
  | _, _, _, [], [], _, hne, _ => absurd rfl hne
  | _, _, _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _, _, _ :: _, [], hlen, _, _ => by simp at hlen
  | h, idx, x, sx :: rx, sy :: ry, hlen, hne, heq => by
      simp only [merkleEval] at heq
      have hrl : rx.length = ry.length := by simpa using hlen
      let p1 := if idx % 2 = 0 then H h x sx else H h sx x
      let p2 := if idx % 2 = 0 then H h x sy else H h sy x
      by_cases hsy : sx = sy
      · subst hsy
        have hrne : rx ≠ ry := fun hr => hne (by rw [hr])
        obtain ⟨j, L2, R2, hj1, hj2, hres⟩ :=
          merkle_equal_leaf_diff_path_collision H (h + 1) (idx / 2) p1 rx ry hrl hrne heq
        refine ⟨j, L2, R2, by omega, by simp; omega, ?_⟩
        have hsub : j - h = (j - (h + 1)) + 1 := by omega
        rw [hsub]
        simpa [merklePair, p1] using hres
      · by_cases hp : p1 = p2
        · by_cases hbit : idx % 2 = 0
          · refine ⟨h, x, sy, Nat.le_refl h, by simp, ?_⟩
            simp only [Nat.sub_self, merklePair, hbit, ↓reduceIte]
            refine ⟨fun hpair => hsy (Prod.mk.inj hpair).2, ?_⟩
            simpa [p1, p2, hbit] using hp
          · refine ⟨h, sy, x, Nat.le_refl h, by simp, ?_⟩
            simp only [Nat.sub_self, merklePair, hbit, ↓reduceIte]
            refine ⟨fun hpair => hsy (Prod.mk.inj hpair).1, ?_⟩
            simpa [p1, p2, hbit] using hp
        · obtain ⟨j, L2, R2, hj1, hj2, hres⟩ :=
            merkle_auth_path_collision H (h + 1) (idx / 2) p1 p2 rx ry hrl hp heq
          refine ⟨j, L2, R2, by omega, by simp; omega, ?_⟩
          have hsub : j - h = (j - (h + 1)) + 1 := by omega
          rw [hsub]
          simpa [merklePair, p1] using hres

/-- **Canonical Binary Odd-Lift Fold Layer (`0x7` FORS Root / `0xA` WOTS+ OTK Compression):**
Pairs adjacent elements `(2*grp, 2*grp+1)` with `H lv grp` and lifts any trailing odd element
unmodified to the next level (exact `⌊m/2⌋` binary calls per level, `m - 1` total calls). -/
def binFoldLayer {α : Type} (H : Nat → α → α → α) : Nat → List α → List α
  | _, [] => []
  | _, [x] => [x]
  | grp, x :: y :: rest => H grp x y :: binFoldLayer H (grp + 1) rest

/-- Recursive `steps`-level binary odd-lift fold (`lv` starts at 0). -/
def binFoldLift {α : Type} (H : Nat → Nat → α → α → α) : Nat → Nat → List α → List α
  | 0, _, xs => xs
  | steps + 1, lv, xs => binFoldLift H steps (lv + 1) (binFoldLayer (H lv) 0 xs)

theorem binFoldLayer_collision {α : Type} [DecidableEq α] (H : Nat → α → α → α) :
    ∀ (grp : Nat) (xs ys : List α),
      xs.length = ys.length →
      xs ≠ ys →
      binFoldLayer H grp xs = binFoldLayer H grp ys →
      ∃ g a1 b1 a2 b2,
        grp ≤ g ∧ (a1, b1) ≠ (a2, b2) ∧ H g a1 b1 = H g a2 b2 ∧
        (a1 ∈ xs ∧ b1 ∈ xs)
  | _, [], [], _, hne, _ => absurd rfl hne
  | _, [x], [y], _, hne, heq => by
      simp only [binFoldLayer, List.cons.injEq, and_true] at heq
      exact absurd (by rw [heq]) hne
  | grp, x1 :: x2 :: rx, y1 :: y2 :: ry, hlen, hne, heq => by
      simp only [binFoldLayer, List.cons.injEq] at heq
      by_cases hpair : (x1, x2) = (y1, y2)
      · obtain ⟨hx1, hx2⟩ := Prod.mk.inj hpair
        subst hx1; subst hx2
        have hrne : rx ≠ ry := fun hr => hne (by rw [hr])
        have hrl : rx.length = ry.length := by simpa using hlen
        obtain ⟨g, a1, b1, a2, b2, hg, hneq, hcol, ha, hb⟩ :=
          binFoldLayer_collision H (grp + 1) rx ry hrl hrne heq.2
        exact ⟨g, a1, b1, a2, b2, by omega, hneq, hcol,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)⟩
      · exact ⟨grp, x1, x2, y1, y2, Nat.le_refl grp, hpair, heq.1,
          List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  | _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _ => by simp at hlen
  | _, [_], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _ :: _, [_], hlen, _, _ => by simp at hlen

private theorem binFoldLayer_length {α : Type} (H : Nat → α → α → α) :
    ∀ (grp : Nat) (xs : List α), (binFoldLayer H grp xs).length = (xs.length + 1) / 2
  | _, [] => by simp [binFoldLayer]
  | _, [_] => by simp [binFoldLayer]
  | grp, _ :: _ :: rest => by
      simp only [binFoldLayer, List.length_cons, binFoldLayer_length H (grp + 1) rest]
      omega

/-- **Multi-Level Binary Odd-Lift Fold Honest-Path TCR Lemma:**
If two equal-length input lists `xs ≠ ys` fold to the same output under `binFoldLift H steps lv`,
there exists an explicit level `ℓ` and group index `g` where an honest pair `(a1, b1)` from the
honest level-`ℓ` state collides with a distinct pair `(a2, b2)` under `H ℓ g`. -/
theorem binFoldLift_honest_tcr {α : Type} [DecidableEq α] (H : Nat → Nat → α → α → α) :
    ∀ (steps lv : Nat) (xs ys : List α),
      xs.length = ys.length →
      xs ≠ ys →
      binFoldLift H steps lv xs = binFoldLift H steps lv ys →
      ∃ ℓ g a1 b1 a2 b2,
        lv ≤ ℓ ∧ ℓ < lv + steps ∧ (a1, b1) ≠ (a2, b2) ∧ H ℓ g a1 b1 = H ℓ g a2 b2 ∧
        (a1 ∈ binFoldLift H (ℓ - lv) lv xs ∧ b1 ∈ binFoldLift H (ℓ - lv) lv xs)
  | 0, _, _, _, _, hne, heq => absurd heq hne
  | steps + 1, lv, xs, ys, hlen, hne, heq => by
      simp only [binFoldLift] at heq
      let xs1 := binFoldLayer (H lv) 0 xs
      let ys1 := binFoldLayer (H lv) 0 ys
      by_cases h1 : xs1 = ys1
      · obtain ⟨g, a1, b1, a2, b2, _, hpair, hcol, ha, hb⟩ :=
          binFoldLayer_collision (H lv) 0 xs ys hlen hne h1
        refine ⟨lv, g, a1, b1, a2, b2, Nat.le_refl lv, by omega, hpair, hcol, ?_⟩
        simpa [Nat.sub_self, binFoldLift] using And.intro ha hb
      · have hlen1 : xs1.length = ys1.length := by
          dsimp only [xs1, ys1]
          rw [binFoldLayer_length, binFoldLayer_length, hlen]
        obtain ⟨ℓ, g, a1, b1, a2, b2, hℓ1, hℓ2, hpair, hcol, ha, hb⟩ :=
          binFoldLift_honest_tcr H steps (lv + 1) xs1 ys1 hlen1 h1 heq
        refine ⟨ℓ, g, a1, b1, a2, b2, by omega, by omega, hpair, hcol, ?_⟩
        have hsub : ℓ - lv = (ℓ - (lv + 1)) + 1 := by omega
        rw [hsub]
        simpa [binFoldLift, xs1] using And.intro ha hb

/-- **Exact 3-Level `SLINCS[Π, N]` (`N ∈ {128, 144, 160}`, 1 Canonical Profile per Level,
Universal `[7, 7, 8, 12]` Hypertree, `w = 4` Primary, Binary `C_2` Everywhere, `ckpts[0..3]`,
Dedicated `0xC` `HT_ROOT`) Arithmetic Specification:**
Certifies wire sizes (`SLINCS-128/144/160` + same-geometry `128-w8`/`128-w2` baselines),
single-block `C_1`/`C_2` payloads (`≤ 48 B`, and `48 + 9 = 57 ≤ 64 B` even with 9-byte
Merkle–Damgård padding), `VK = 64 B`, `H + ka ≤ 256` digest budgets, exact WOTS+ checksum
upper bounds (`L_1(w - 1) < w^{L_2}`), exact top-tree cache byte sizes (`SLINCS-128` = exact
`64 KiB` internal / `128 KiB` full), and exact top-layer KeyGen `Π`-invocation counts (`< 2^{21}`). -/
theorem slincs_three_levels_spec :
    -- Locked wire sizes (bytes, wave-major + interleaved wots[l]||ht_auth[l] with ckpts[0..3]):
    -- SLINCS-128 (BLINCS), SLINCS-144, SLINCS-160 (w=4), plus 128-w8 and 128-w2 baselines
    32 + 16 * (4 + 15 + 4 * 68 + 15 * 10 + 34) = 7632 ∧
    32 + 18 * (4 + 16 + 4 * 76 + 16 * 11 + 34) = 9644 ∧
    32 + 20 * (4 + 16 + 4 * 84 + 16 * 12 + 34) = 11672 ∧
    32 + 16 * (4 + 15 + 4 * 46 + 15 * 10 + 34) = 6224 ∧
    32 + 16 * (4 + 15 + 4 * 136 + 15 * 10 + 34) = 11984 ∧
    -- VK = 64 B, single-block C_1/C_2 payloads (<= 48 B; 48 + 9 <= 64 B), H + ka <= 256 b
    (32 + 32 = 64) ∧
    (2 * 16 + 8 = 40) ∧ (2 * 18 + 8 = 44) ∧ (2 * 20 + 8 = 48) ∧ (48 + 9 ≤ 64) ∧
    (34 + 15 * 10 = 184) ∧ (34 + 16 * 11 = 210) ∧ (34 + 16 * 12 = 226) ∧ (226 ≤ 256) ∧
    -- WOTS+ checksum bounds L_1*(w - 1) < w^{L_2} across all profiles (+ SLH-DSA w=16)
    (64 * 3 = 192) ∧ (72 * 3 = 216) ∧ (80 * 3 = 240) ∧ (240 < 4 ^ 4) ∧
    (43 * 7 = 301) ∧ (301 < 8 ^ 3) ∧ (128 * 1 = 128) ∧ (128 < 2 ^ 8) ∧
    (32 * 15 = 480) ∧ (480 < 16 ^ 3) ∧
    -- Exact top-tree caches (internal h=1..11 + 32B root32; full h=0..11 + 32B root32)
    ((2 ^ 12 - 2) * 16 + 32 = 65536)  ∧ ((2 ^ 13 - 2) * 16 + 32 = 131072) ∧
    ((2 ^ 12 - 2) * 18 + 32 = 73724)  ∧ ((2 ^ 13 - 2) * 18 + 32 = 147452) ∧
    ((2 ^ 12 - 2) * 20 + 32 = 81912)  ∧ ((2 ^ 13 - 2) * 20 + 32 = 163832) ∧
    -- Exact top-layer KeyGen Π-call counts (binary C_2 + 1 SK_prf, all < 2^21)
    (2 ^ 12 * (34 + 68 * 3 + 67) + (2 ^ 12 - 1) + 1 = 1253376) ∧ (1253376 < 2 ^ 21) ∧
    (2 ^ 12 * (76 + 76 * 3 + 75) + (2 ^ 12 - 1) + 1 = 1556480) ∧ (1556480 < 2 ^ 21) ∧
    (2 ^ 12 * (84 + 84 * 3 + 83) + (2 ^ 12 - 1) + 1 = 1720320) ∧ (1720320 < 2 ^ 21) ∧
    (2 ^ 12 * (23 + 46 * 7 + 45) + (2 ^ 12 - 1) + 1 = 1601536) ∧ (1601536 < 2 ^ 21) ∧
    (2 ^ 12 * (68 + 136 * 1 + 135) + (2 ^ 12 - 1) + 1 = 1392640) ∧ (1392640 < 2 ^ 21) := by decide

end Blincs128.InteractiveGames
