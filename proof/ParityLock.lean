/-!
Exact algebraic & pigeonhole analysis of Parity-Locked TriFold (0x7, 0xA):
  block(c0, c1, c2) = p || c0 || c1 || c2
  p = c0 ⊕ rotl32(c1, 1) ⊕ rotl32(c2, 2)

Proves BOTH what Parity-Locked TriFold guarantees AND its exact limits:
  1. Positive: injective (preserves SM-TCR), minimum 16B-slot distance >= 2,
     and EVERY single-child change activates the leading 32B half-block `p || c0`.
  2. Exact bypass kernel: for EVERY honest target `(c0, c1, c2)` and EVERY
     nonzero 128-bit `δ`, `(c0, c1 ⊕ rotl32(δ, 1), c2 ⊕ δ)` is a distinct input
     whose entire leading 32B half-block `p || c0` (`m[0..7]`) is BIT-FOR-BIT
     UNCHANGED (exhibiting an explicit 2^128 - 1 family bypassing R0_Col / W[0..7]).
  3. Universal pigeonhole limit: for ANY encoding `E : Fin (K * B) -> Fin B`
     (linear OR nonlinear), some leading half-block fiber has size >= K
     (at 3n -> 2n bits, K = 2^n = 2^128). Only <= 2n-bit inputs (binary fold)
     can make the leading half-block injective.
-/
namespace SlincsVNext.ParityLock

/-- 128-bit node represented as four 32-bit words (matching BLAKE3 / SHA-256). -/
abbrev Node128 := Fin 4 → BitVec 32

def xorNode (a b : Node128) : Node128 := fun j => a j ^^^ b j
def rotl1 (a : Node128) : Node128 := fun j => BitVec.rotateLeft (a j) 1
def rotl2 (a : Node128) : Node128 := fun j => BitVec.rotateLeft (a j) 2
def zeroNode : Node128 := fun _ => 0#32

def parity (c0 c1 c2 : Node128) : Node128 :=
  xorNode (xorNode c0 (rotl1 c1)) (rotl2 c2)

/-- Leading 32 bytes (`m[0..7]` = `p || c0`) entering BLAKE3 `R0_Col` / SHA-256 `W[0..7]`. -/
def leadHalf (c0 c1 c2 : Node128) : Node128 × Node128 := (parity c0 c1 c2, c0)

/-- Full 64-byte TriFold compression block (`p || c0 || c1 || c2`). -/
def fullBlock (c0 c1 c2 : Node128) : Node128 × Node128 × Node128 × Node128 :=
  (parity c0 c1 c2, c0, c1, c2)

private theorem rotateLeft_1_1 (w : BitVec 32) :
    BitVec.rotateLeft (BitVec.rotateLeft w 1) 1 = BitVec.rotateLeft w 2 := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft]
  split <;> split <;> (try split) <;> congr 1 <;> omega

private theorem rotateLeft_xor (w1 w2 : BitVec 32) (k : Nat) :
    BitVec.rotateLeft (w1 ^^^ w2) k = BitVec.rotateLeft w1 k ^^^ BitVec.rotateLeft w2 k := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  split <;> rfl

private theorem rotateLeft_inj_1 {w1 w2 : BitVec 32}
    (h : BitVec.rotateLeft w1 1 = BitVec.rotateLeft w2 1) : w1 = w2 := by
  have lid : ∀ x : BitVec 32, BitVec.rotateLeft (BitVec.rotateLeft x 1) 31 = x := by
    intro x; ext i hi
    simp only [BitVec.getElem_rotateLeft]
    split <;> split <;> congr 1 <;> omega
  have h0 := congrArg (fun x => BitVec.rotateLeft x 31) h
  rwa [lid, lid] at h0

private theorem rotateLeft_inj_2 {w1 w2 : BitVec 32}
    (h : BitVec.rotateLeft w1 2 = BitVec.rotateLeft w2 2) : w1 = w2 := by
  have lid : ∀ x : BitVec 32, BitVec.rotateLeft (BitVec.rotateLeft x 2) 30 = x := by
    intro x; ext i hi
    simp only [BitVec.getElem_rotateLeft]
    split <;> split <;> congr 1 <;> omega
  have h0 := congrArg (fun x => BitVec.rotateLeft x 30) h
  rwa [lid, lid] at h0

private theorem bv_xor_eq_mid {x y z w : BitVec 32} (h : (x ^^^ y) ^^^ z = (x ^^^ w) ^^^ z) : y = w := by
  ext i hi; have h1 := congrArg (fun v : BitVec 32 => v[i]) h
  simp only [BitVec.getElem_xor] at h1
  generalize x[i] = bx at h1; generalize y[i] = by_ at h1 ⊢; generalize z[i] = bz at h1; generalize w[i] = bw at h1 ⊢
  cases bx <;> cases by_ <;> cases bz <;> cases bw <;> simp_all

private theorem bv_xor_eq_right {x y z : BitVec 32} (h : x ^^^ y = x ^^^ z) : y = z := by
  ext i hi; have h1 := congrArg (fun v : BitVec 32 => v[i]) h
  simp only [BitVec.getElem_xor] at h1
  generalize x[i] = bx at h1; generalize y[i] = by_ at h1 ⊢; generalize z[i] = bz at h1 ⊢
  cases bx <;> cases by_ <;> cases bz <;> simp_all

private theorem bv_xor_eq_left {x y z w : BitVec 32} (h : (x ^^^ z) ^^^ w = (y ^^^ z) ^^^ w) : x = y := by
  ext i hi; have h1 := congrArg (fun v : BitVec 32 => v[i]) h
  simp only [BitVec.getElem_xor] at h1
  generalize x[i] = bx at h1 ⊢; generalize y[i] = by_ at h1 ⊢; generalize z[i] = bz at h1; generalize w[i] = bw at h1
  cases bx <;> cases by_ <;> cases bz <;> cases bw <;> simp_all

private theorem bv_xor_self_eq {x y : BitVec 32} (h : x ^^^ y = x) : y = 0#32 := by
  ext i hi; have h1 := congrArg (fun v : BitVec 32 => v[i]) h
  simp only [BitVec.getElem_xor] at h1
  simp only [BitVec.getElem_zero]
  generalize x[i] = bx at h1; generalize y[i] = by_ at h1 ⊢
  cases bx <;> cases by_ <;> simp_all

private theorem bv_xor_cancel_pair (a b c d : BitVec 32) : (a ^^^ (b ^^^ d)) ^^^ (c ^^^ d) = (a ^^^ b) ^^^ c := by
  ext i hi; simp only [BitVec.getElem_xor]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> cases d[i] <;> rfl

/-- 1. Full 64B TriFold block is injective (preserves black-box SM-TCR). -/
theorem fullBlock_injective {a0 a1 a2 b0 b1 b2 : Node128}
    (h : fullBlock a0 a1 a2 = fullBlock b0 b1 b2) : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  unfold fullBlock at h
  rcases Prod.mk.inj h with ⟨_, h1⟩
  rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- 2. Every single-child change activates the leading 32B half-block `p || c0`. -/
theorem single_child_activates_lead (c0 c1 c2 : Node128) :
    (∀ c0', c0' ≠ c0 → leadHalf c0' c1 c2 ≠ leadHalf c0 c1 c2) ∧
    (∀ c1', c1' ≠ c1 → leadHalf c0 c1' c2 ≠ leadHalf c0 c1 c2) ∧
    (∀ c2', c2' ≠ c2 → leadHalf c0 c1 c2' ≠ leadHalf c0 c1 c2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c0' hne heq; exact hne (Prod.mk.inj heq).2
  · intro c1' hne heq
    have hp := (Prod.mk.inj heq).1
    apply hne; funext j
    have hj : (c0 j ^^^ BitVec.rotateLeft (c1' j) 1) ^^^ BitVec.rotateLeft (c2 j) 2 =
              (c0 j ^^^ BitVec.rotateLeft (c1 j) 1) ^^^ BitVec.rotateLeft (c2 j) 2 := congrFun hp j
    exact rotateLeft_inj_1 (bv_xor_eq_mid hj)
  · intro c2' hne heq
    have hp := (Prod.mk.inj heq).1
    apply hne; funext j
    have hj : (c0 j ^^^ BitVec.rotateLeft (c1 j) 1) ^^^ BitVec.rotateLeft (c2' j) 2 =
              (c0 j ^^^ BitVec.rotateLeft (c1 j) 1) ^^^ BitVec.rotateLeft (c2 j) 2 := congrFun hp j
    exact rotateLeft_inj_2 (bv_xor_eq_right hj)

open Classical in
/-- Number of 16-byte slots (out of 4) that differ between two TriFold blocks. -/
noncomputable def slotDiffs (a0 a1 a2 b0 b1 b2 : Node128) : Nat :=
  (if parity a0 a1 a2 = parity b0 b1 b2 then 0 else 1) +
  (if a0 = b0 then 0 else 1) +
  (if a1 = b1 then 0 else 1) +
  (if a2 = b2 then 0 else 1)

/-- 3. Minimum 16B-slot distance is >= 2 for every distinct triple (up from 1 in QuadFold). -/
theorem min_slot_distance_two {a0 a1 a2 b0 b1 b2 : Node128}
    (hne : (a0, a1, a2) ≠ (b0, b1, b2)) : 2 ≤ slotDiffs a0 a1 a2 b0 b1 b2 := by
  unfold slotDiffs
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
  · subst h0 h1 h2; exact absurd rfl hne
  · subst h0 h1
    have hp : parity a0 a1 a2 ≠ parity a0 a1 b2 := fun hp =>
      (single_child_activates_lead a0 a1 b2).2.2 a2 h2 (Prod.ext hp rfl)
    simp only [hp, ↓reduceIte, h2]; omega
  · subst h0 h2
    have hp : parity a0 a1 a2 ≠ parity a0 b1 a2 := fun hp =>
      (single_child_activates_lead a0 b1 a2).2.1 a1 h1 (Prod.ext hp rfl)
    simp only [hp, ↓reduceIte, h1]; omega
  · simp only [h0, h1, h2, ↓reduceIte]; omega
  · subst h1 h2
    have hp : parity a0 a1 a2 ≠ parity b0 a1 a2 := by
      intro hp; apply h0; funext j
      have hj : (a0 j ^^^ BitVec.rotateLeft (a1 j) 1) ^^^ BitVec.rotateLeft (a2 j) 2 =
                (b0 j ^^^ BitVec.rotateLeft (a1 j) 1) ^^^ BitVec.rotateLeft (a2 j) 2 := congrFun hp j
      exact bv_xor_eq_left hj
    simp only [hp, h0, ↓reduceIte]; omega
  · simp only [h0, h1, h2, ↓reduceIte]; omega
  · simp only [h0, h1, h2, ↓reduceIte]; omega
  · simp only [h0, h1, h2, ↓reduceIte]; omega

/-- 4. EXACT R0_Col / W[0..7] BYPASS KERNEL:
for EVERY honest target `(c0, c1, c2)` and EVERY nonzero 128-bit `δ`,
`(c0, c1 ⊕ rotl1 δ, c2 ⊕ δ)` is a distinct input whose ENTIRE leading 32-byte
half-block `m[0..7] = p || c0` is BIT-FOR-BIT IDENTICAL to the honest target! -/
def bypassTriple (c0 c1 c2 δ : Node128) : Node128 × Node128 × Node128 :=
  (c0, xorNode c1 (rotl1 δ), xorNode c2 δ)

theorem coupled_bypass_exact (c0 c1 c2 δ : Node128) (hδ : δ ≠ zeroNode) :
    bypassTriple c0 c1 c2 δ ≠ (c0, c1, c2) ∧
    leadHalf c0 (xorNode c1 (rotl1 δ)) (xorNode c2 δ) = leadHalf c0 c1 c2 := by
  constructor
  · intro heq; apply hδ; funext j
    have h2 : xorNode c2 δ = c2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hj : c2 j ^^^ δ j = c2 j := congrFun h2 j
    exact bv_xor_self_eq hj
  · unfold leadHalf; refine Prod.ext ?_ rfl
    funext j
    simp only [parity, xorNode, rotl1, rotl2, rotateLeft_xor, rotateLeft_1_1]
    exact bv_xor_cancel_pair _ _ _ _

/-- The bypass family is injective in `δ` (all 2^128 - 1 nonzero `δ` yield distinct triples). -/
theorem coupled_bypass_injective (c0 c1 c2 : Node128) {δ1 δ2 : Node128}
    (h : bypassTriple c0 c1 c2 δ1 = bypassTriple c0 c1 c2 δ2) : δ1 = δ2 := by
  have h2 : xorNode c2 δ1 = xorNode c2 δ2 := (Prod.mk.inj (Prod.mk.inj h).2).2
  funext j
  have hj : c2 j ^^^ δ1 j = c2 j ^^^ δ2 j := congrFun h2 j
  exact bv_xor_eq_right hj

/-- 5. UNIVERSAL PIGEONHOLE LIMIT (linear OR nonlinear):
For ANY function `f : Fin A -> Fin B` with `0 < B` and `K * B <= A`,
some output `y : Fin B` has fiber size `>= K`.
In particular, for `3n`-bit inputs (`A = 2^384`) mapped into a `2n`-bit leading
half-block (`B = 2^256`), EVERY encoding has a half-block fiber of size `>= 2^128`. -/
private theorem sum_filter_eq {A B : Nat} (f : Fin A → Fin B) :
    ((List.finRange B).map fun y => ((List.finRange A).filter fun x => decide (f x = y)).length).sum = A := by
  have aux : ∀ (l : List (Fin A)),
      ((List.finRange B).map fun y => (l.filter fun x => decide (f x = y)).length).sum = l.length := by
    intro l; induction l with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      have hz : ∀ (m : List (Fin B)), (m.map fun _ => 0).sum = 0 := by
        intro m; induction m with | nil => rfl | cons _ t ih => simp [ih]
      exact hz _
    | cons a t ih =>
      have splitSum : ∀ (ys : List (Fin B)),
          (ys.map fun y => ((a :: t).filter fun x => decide (f x = y)).length).sum =
          (ys.map fun y => if f a = y then 1 else 0).sum +
          (ys.map fun y => (t.filter fun x => decide (f x = y)).length).sum := by
        intro ys; induction ys with
        | nil => rfl
        | cons y yr ihy =>
          simp only [List.map_cons, List.sum_cons, ihy]
          by_cases hfa : f a = y
          · simp only [List.filter_cons, hfa, decide_true, ↓reduceIte, List.length_cons]; omega
          · simp only [List.filter_cons, hfa, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      have oneHit : ∀ (ys : List (Fin B)), ys.Nodup → f a ∈ ys →
          (ys.map fun y => if f a = y then 1 else 0).sum = 1 := by
        intro ys hnd hmem; induction ys with
        | nil => cases hmem
        | cons y yr ihy =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          by_cases hfa : f a = y
          · subst hfa; simp only [↓reduceIte]
            have hz : (yr.map fun z => if f a = z then 1 else 0).sum = 0 := by
              have hnot : f a ∉ yr := hnd.1
              clear ihy hmem hnd
              induction yr with
              | nil => rfl
              | cons z zr ihz =>
                simp only [List.mem_cons, not_or] at hnot
                simp only [List.map_cons, List.sum_cons, show f a ≠ z from hnot.1, ↓reduceIte, ihz hnot.2]
            omega
          · simp only [hfa, ↓reduceIte, Nat.zero_add]
            rcases List.mem_cons.mp hmem with rfl | htail
            · exact absurd rfl hfa
            · exact ihy hnd.2 htail
      rw [splitSum, ih, oneHit _ (List.nodup_finRange B) (List.mem_finRange _), List.length_cons]
      omega
  simpa only [List.length_finRange] using aux (List.finRange A)

theorem pigeonhole_fiber {A B K : Nat} (hB : 0 < B) (hAK : K * B ≤ A) (f : Fin A → Fin B) :
    ∃ y : Fin B, K ≤ ((List.finRange A).filter fun x => decide (f x = y)).length := by
  by_cases hK : K = 0
  · subst hK; exact ⟨⟨0, hB⟩, Nat.zero_le _⟩
  · apply Classical.byContradiction; intro hno
    have hlt : ∀ y : Fin B, ((List.finRange A).filter fun x => decide (f x = y)).length ≤ K - 1 := by
      intro y; have : ¬ K ≤ ((List.finRange A).filter fun x => decide (f x = y)).length :=
        fun h => hno ⟨y, h⟩
      omega
    have sumLe : ∀ (ys : List (Fin B)) (g : Fin B → Nat), (∀ y, g y ≤ K - 1) →
        (ys.map g).sum ≤ ys.length * (K - 1) := by
      intro ys g hg; induction ys with
      | nil => simp
      | cons y yr ihy =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hg y; rw [Nat.succ_mul]; omega
    have hs := sumLe (List.finRange B) (fun y => ((List.finRange A).filter fun x => decide (f x = y)).length) hlt
    rw [sum_filter_eq, List.length_finRange] at hs
    have hmul : B * (K - 1) < K * B := by
      rw [Nat.mul_comm B (K - 1)]
      have h1 : (K - 1) * B + B = K * B := by
        rw [← Nat.succ_mul, show (K - 1).succ = K by omega]
      omega
    omega

end SlincsVNext.ParityLock
open SlincsVNext.ParityLock
#print axioms fullBlock_injective
#print axioms single_child_activates_lead
#print axioms min_slot_distance_two
#print axioms coupled_bypass_exact
#print axioms coupled_bypass_injective
#print axioms pigeonhole_fiber
