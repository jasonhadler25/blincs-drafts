import ParityLock

/-!
Exact algebraic coding & front-activation theory for SLINCS vNext single-block
folding (`B_max = 64 B`, 4 × 16-byte quarters, leading 32 B window `m[0..7]`):

  1. **Cyclic-Rotation MDS Impossibility:** Over `BitVec 32`, EVERY cyclic
     rotation `rotl32(·, r)` fixes `0xFFFFFFFF`. Consequently, for EVERY
     rotation-XOR polynomial `T(w) = ⨁_{r ∈ rs} rotl32(w, r)`:
       • either `T(0xFFFFFFFF) = 0` (`T` not injective), or
       • `(I ⊕ T)(0xFFFFFFFF) = 0` (`I ⊕ T` not injective).
     Hence NO pure-cyclic-rotation `[4,2]` binary fold `(c0, c1, c0 ⊕ c1, c0 ⊕ T(c1))`
     can achieve MDS branch number 3. Moreover, in Parity-Locked TriFold
     `p = c0 ⊕ rotl1(c1) ⊕ rotl2(c2)`, EVERY equal-`0xFFFFFFFF` 2-child edit
     `(0, allOnes, allOnes)` cancels the entire leading 32 B half-block `p || c0`.

  2. **True Branch-Number-3 `[4,2]` Binary Fold via `GF(2^8)` `xtime`:**
     With bytewise AES `xtime(b) = (b <<< 1) ⊕ (if b.msb then 0x1B else 0)`,
     both `xtime` and `I ⊕ xtime` are bijective on `BitVec 8`. Thus
       `mds42(c0, c1) = (c0, c1, c0 ⊕ c1, c0 ⊕ xtime(c1))`
     has ZERO leading-window bypasses AND exact Singleton-optimal branch number 3
     across all four 16-byte quarters for every `(a0, a1) ≠ (b0, b1)`.

  3. **Equal-Edit-Free `GF(2^8)` TriFold (`{1, x, x^3}`):**
     Because `x^3 + x + 1` is irreducible of degree 3 and `3 ∤ 8`, all seven
     nonempty subset sums `{1, x, x^3, 1+x, 1+x^3, x+x^3, 1+x+x^3}` are
     bijective on `BitVec 8`. Thus `p = c0 ⊕ xtime(c1) ⊕ xtime^3(c2)` activates
     `p` on every single-child edit AND every equal 2-child or 3-child edit
     (closing the `0xFFFFFFFF` symmetric cancellation), while still obeying the
     universal `3n -> 2n` pigeonhole bound via the explicit unequal coupled
     family `(c0, c1 ⊕ xtime^2(δ), c2 ⊕ δ)`.
-/
namespace SlincsVNext.FoldOptimality
open SlincsVNext.ParityLock

/-! ### Part 1: Cyclic-Rotation MDS Impossibility -/

def allOnes32 : BitVec 32 := BitVec.allOnes 32
def allOnesNode : Node128 := fun _ => allOnes32

def rotPoly (rs : List Nat) (w : BitVec 32) : BitVec 32 :=
  rs.foldl (fun acc r => acc ^^^ BitVec.rotateLeft w r) 0#32

private theorem rotateLeft_allOnes (r : Nat) : BitVec.rotateLeft allOnes32 r = allOnes32 := by
  ext i hi
  simp only [allOnes32, BitVec.getElem_rotateLeft, BitVec.getElem_allOnes]
  split <;> rfl

private theorem xor_allOnes_allOnes : allOnes32 ^^^ allOnes32 = 0#32 := by decide
private theorem zero_xor_allOnes : 0#32 ^^^ allOnes32 = allOnes32 := by decide
private theorem allOnes_ne_zero : allOnes32 ≠ 0#32 := by decide

private theorem rotPoly_foldl_allOnes :
    ∀ (rs : List Nat) (acc : BitVec 32),
      rs.foldl (fun a r => a ^^^ BitVec.rotateLeft allOnes32 r) acc =
        if rs.length % 2 = 0 then acc else acc ^^^ allOnes32
  | [], acc => by simp
  | r :: rest, acc => by
      simp only [List.foldl_cons, List.length_cons]
      rw [rotateLeft_allOnes r, rotPoly_foldl_allOnes rest (acc ^^^ allOnes32)]
      have hinv : (acc ^^^ allOnes32) ^^^ allOnes32 = acc := by
        ext i hi; simp only [BitVec.getElem_xor]
        cases acc[i] <;> cases allOnes32[i] <;> rfl
      by_cases h : rest.length % 2 = 0
      · have h1 : (rest.length + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (rest.length + 1) % 2 = 0 := by omega
        simp [h, h1, hinv]

theorem rotPoly_allOnes (rs : List Nat) :
    rotPoly rs allOnes32 = if rs.length % 2 = 0 then 0#32 else allOnes32 := by
  unfold rotPoly
  rw [rotPoly_foldl_allOnes rs 0#32]
  split
  · rfl
  · exact zero_xor_allOnes

theorem rotPoly_zero (rs : List Nat) : rotPoly rs 0#32 = 0#32 := by
  unfold rotPoly
  suffices ∀ (l : List Nat), l.foldl (fun acc r => acc ^^^ BitVec.rotateLeft 0#32 r) 0#32 = 0#32 from this rs
  intro l; induction l with
  | nil => rfl
  | cons r rest ih =>
      have hz : 0#32 ^^^ BitVec.rotateLeft 0#32 r = 0#32 := by
        ext i hi; simp only [BitVec.getElem_xor, BitVec.getElem_rotateLeft, BitVec.getElem_zero]
        split <;> rfl
      simpa [List.foldl_cons, hz] using ih

/-- **Cyclic-Rotation MDS Impossibility:** No polynomial `T = rotPoly rs` in 32-bit
cyclic rotations can have BOTH `T` and `I ⊕ T` injective on `BitVec 32`. -/
theorem cyclic_poly_mds_impossible (rs : List Nat) :
    ¬ ((∀ x y : BitVec 32, rotPoly rs x = rotPoly rs y → x = y) ∧
       (∀ x y : BitVec 32, x ^^^ rotPoly rs x = y ^^^ rotPoly rs y → x = y)) := by
  rintro ⟨hT, hIT⟩
  have h1 := rotPoly_allOnes rs
  have h0 := rotPoly_zero rs
  by_cases hp : rs.length % 2 = 0
  · simp only [hp, ↓reduceIte] at h1
    exact allOnes_ne_zero (hT allOnes32 0#32 (h1.trans h0.symm))
  · simp only [hp, ↓reduceIte] at h1
    have heq : allOnes32 ^^^ rotPoly rs allOnes32 = 0#32 ^^^ rotPoly rs 0#32 := by
      rw [h1, h0, xor_allOnes_allOnes]; rfl
    exact allOnes_ne_zero (hIT allOnes32 0#32 heq)

/-- Concrete symmetric failure in Parity-Locked TriFold: equal `0xFFFFFFFF`
differences on `(c1, c2)` leave the entire leading 32 B half-block `p || c0` unchanged. -/
theorem parityLock_equal_allOnes_cancel (c0 c1 c2 : Node128) :
    xorNode c1 allOnesNode ≠ c1 ∧
    xorNode c2 allOnesNode ≠ c2 ∧
    leadHalf c0 (xorNode c1 allOnesNode) (xorNode c2 allOnesNode) = leadHalf c0 c1 c2 := by
  have hrot : rotl1 allOnesNode = allOnesNode := by
    funext j; exact rotateLeft_allOnes 1
  have hne : allOnesNode ≠ zeroNode := by
    intro h; exact allOnes_ne_zero (congrFun h ⟨0, by decide⟩)
  have hby := coupled_bypass_exact c0 c1 c2 allOnesNode hne
  rw [hrot] at hby
  have hxor_ne : ∀ c : Node128, xorNode c allOnesNode ≠ c := by
    intro c heq
    have h0 := congrFun heq ⟨0, by decide⟩
    unfold xorNode allOnesNode at h0
    have hz : allOnes32 = 0#32 := by
      ext i hi; have hi' := congrArg (fun v : BitVec 32 => v[i]) h0
      simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hi' ⊢
      generalize (c ⟨0, by decide⟩)[i] = bc at hi'
      generalize allOnes32[i] = ba at hi' ⊢
      cases bc <;> cases ba <;> simp_all
    exact allOnes_ne_zero hz
  exact ⟨hxor_ne c1, hxor_ne c2, hby.2⟩

/-! ### Part 2: Bytewise `GF(2^8)` `xtime` (`0x1B`), Exact MDS `[4,2]`, & Equal-Edit-Free TriFold -/

/-- AES `GF(2^8)` multiplication by `x` mod `x^8 + x^4 + x^3 + x + 1` (`0x1B`). -/
def xtime8 (b : BitVec 8) : BitVec 8 :=
  (b <<< 1) ^^^ (if b.msb then 0x1B#8 else 0#8)

def xtime2_8 (b : BitVec 8) : BitVec 8 := xtime8 (xtime8 b)
def xtime3_8 (b : BitVec 8) : BitVec 8 := xtime8 (xtime2_8 b)

theorem xtime8_xor (a b : BitVec 8) : xtime8 (a ^^^ b) = xtime8 a ^^^ xtime8 b := by
  unfold xtime8
  have hmsb : (a ^^^ b).msb = xor a.msb b.msb := by
    simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_xor]
  rw [hmsb]
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_shiftLeft]
  cases a.msb <;> cases b.msb <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte, BitVec.getElem_zero] <;>
    (cases (!decide (i < 1)) <;> cases a[i - 1] <;> cases b[i - 1] <;> cases (27#8)[i] <;> rfl)

/-- All 7 nonempty subset sums of `{1, x, x^3}` in `GF(2^8)` are nonzero on every `δ ≠ 0`. -/
theorem gf_subset_sums_nonzero :
    (∀ δ : BitVec 8, δ ≠ 0#8 → xtime8 δ ≠ 0#8) ∧
    (∀ δ : BitVec 8, δ ≠ 0#8 → xtime3_8 δ ≠ 0#8) ∧
    (∀ δ : BitVec 8, δ ≠ 0#8 → (δ ^^^ xtime8 δ) ≠ 0#8) ∧
    (∀ δ : BitVec 8, δ ≠ 0#8 → (δ ^^^ xtime3_8 δ) ≠ 0#8) ∧
    (∀ δ : BitVec 8, δ ≠ 0#8 → (xtime8 δ ^^^ xtime3_8 δ) ≠ 0#8) ∧
    (∀ δ : BitVec 8, δ ≠ 0#8 → ((δ ^^^ xtime8 δ) ^^^ xtime3_8 δ) ≠ 0#8) := by decide

private theorem bv8_eq_of_xor_zero {a b : BitVec 8} (h : a ^^^ b = 0#8) : a = b := by
  ext i hi; have h1 := congrArg (fun v : BitVec 8 => v[i]) h
  simp only [BitVec.getElem_xor, BitVec.getElem_zero] at h1
  generalize a[i] = ba at h1 ⊢; generalize b[i] = bb at h1 ⊢
  cases ba <;> cases bb <;> simp_all

theorem xtime8_inj (a b : BitVec 8) (h : xtime8 a = xtime8 b) : a = b := by
  apply bv8_eq_of_xor_zero
  apply Classical.byContradiction
  intro hne
  have hz : xtime8 (a ^^^ b) = 0#8 := by
    rw [xtime8_xor, h]
    ext i hi; simp
  exact gf_subset_sums_nonzero.1 (a ^^^ b) hne hz

theorem mul3_8_inj (a b : BitVec 8) (h : (a ^^^ xtime8 a) = (b ^^^ xtime8 b)) : a = b := by
  apply bv8_eq_of_xor_zero
  apply Classical.byContradiction
  intro hne
  have hz : (a ^^^ b) ^^^ xtime8 (a ^^^ b) = 0#8 := by
    rw [xtime8_xor]
    ext i hi
    have hi' := congrArg (fun v : BitVec 8 => v[i]) h
    simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hi' ⊢
    generalize a[i] = ba at hi' ⊢; generalize b[i] = bb at hi' ⊢
    generalize (xtime8 a)[i] = bxa at hi' ⊢; generalize (xtime8 b)[i] = bxb at hi' ⊢
    cases ba <;> cases bb <;> cases bxa <;> cases bxb <;> simp_all
  exact gf_subset_sums_nonzero.2.2.1 (a ^^^ b) hne hz

/-- 128-bit node viewed as 16 bytes for bytewise `GF(2^8)` mixing. -/
abbrev Node128B := Fin 16 → BitVec 8

def xorB (a b : Node128B) : Node128B := fun j => a j ^^^ b j
def zeroB : Node128B := fun _ => 0#8
def xtimeB (a : Node128B) : Node128B := fun j => xtime8 (a j)
def xtime2B (a : Node128B) : Node128B := fun j => xtime2_8 (a j)
def xtime3B (a : Node128B) : Node128B := fun j => xtime3_8 (a j)

private theorem bv8_xor_cancel_left {x y z : BitVec 8} (h : x ^^^ y = x ^^^ z) : y = z := by
  ext i hi; have h1 := congrArg (fun v : BitVec 8 => v[i]) h
  simp only [BitVec.getElem_xor] at h1
  generalize x[i] = bx at h1; generalize y[i] = by_ at h1 ⊢; generalize z[i] = bz at h1 ⊢
  cases bx <;> cases by_ <;> cases bz <;> simp_all

private theorem bv8_xor_cancel_right {x y z : BitVec 8} (h : x ^^^ z = y ^^^ z) : x = y := by
  ext i hi; have h1 := congrArg (fun v : BitVec 8 => v[i]) h
  simp only [BitVec.getElem_xor] at h1
  generalize x[i] = bx at h1 ⊢; generalize y[i] = by_ at h1 ⊢; generalize z[i] = bz at h1
  cases bx <;> cases by_ <;> cases bz <;> simp_all

private theorem xorB_cancel_left {a b c : Node128B} (h : xorB a b = xorB a c) : b = c :=
  funext fun j => bv8_xor_cancel_left (congrFun h j)

private theorem xorB_cancel_right {a b c : Node128B} (h : xorB a c = xorB b c) : a = b :=
  funext fun j => bv8_xor_cancel_right (congrFun h j)

/-- True MDS `[4,2]` binary fold: `(c0, c1, c0 ⊕ c1, c0 ⊕ xtime(c1))`. -/
def mds42 (c0 c1 : Node128B) : Node128B × Node128B × Node128B × Node128B :=
  (c0, c1, xorB c0 c1, xorB c0 (xtimeB c1))

/-- Leading 32 bytes (first two 16-byte quarters) of a 4-quarter block. -/
def leadQuarters (blk : Node128B × Node128B × Node128B × Node128B) : Node128B × Node128B :=
  (blk.1, blk.2.1)

open Classical in
/-- Exact 16-byte quarter Hamming distance evaluated directly on 4-quarter blocks. -/
noncomputable def blockDiffs (u v : Node128B × Node128B × Node128B × Node128B) : Nat :=
  (if u.1 = v.1 then 0 else 1) +
  (if u.2.1 = v.2.1 then 0 else 1) +
  (if u.2.2.1 = v.2.2.1 then 0 else 1) +
  (if u.2.2.2 = v.2.2.2 then 0 else 1)

/-- Leading 32-byte projection of `mds42` is injective (zero leading-window collisions). -/
theorem mds42_lead_injective {a0 a1 b0 b1 : Node128B}
    (h : leadQuarters (mds42 a0 a1) = leadQuarters (mds42 b0 b1)) :
    a0 = b0 ∧ a1 = b1 := by
  unfold leadQuarters mds42 at h
  exact Prod.mk.inj h

/-- **MDS `[4,2]` Binary Fold Lower Bound:**
For every distinct `(a0, a1) ≠ (b0, b1)`, at least 3 of the 4 16-byte quarters of
`mds42 a0 a1` and `mds42 b0 b1` differ. -/
theorem mds42_branch_number_three {a0 a1 b0 b1 : Node128B}
    (hne : (a0, a1) ≠ (b0, b1)) :
    3 ≤ blockDiffs (mds42 a0 a1) (mds42 b0 b1) := by
  unfold blockDiffs mds42
  dsimp only
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1
  · subst h0 h1; exact absurd rfl hne
  · subst h0
    have hp0 : xorB a0 a1 ≠ xorB a0 b1 := fun h => h1 (xorB_cancel_left h)
    have hp1 : xorB a0 (xtimeB a1) ≠ xorB a0 (xtimeB b1) := fun h => by
      have hx := xorB_cancel_left h
      exact h1 (funext fun j => xtime8_inj _ _ (congrFun hx j))
    simp only [h1, hp0, hp1, ↓reduceIte]; omega
  · subst h1
    have hp0 : xorB a0 a1 ≠ xorB b0 a1 := fun h => h0 (xorB_cancel_right h)
    have hp1 : xorB a0 (xtimeB a1) ≠ xorB b0 (xtimeB a1) := fun h => h0 (xorB_cancel_right h)
    simp only [h0, hp0, hp1, ↓reduceIte]; omega
  · by_cases hp0 : xorB a0 a1 = xorB b0 b1
    · have hp1 : xorB a0 (xtimeB a1) ≠ xorB b0 (xtimeB b1) := by
        intro h
        apply h1; funext j
        have e0 := congrFun hp0 j
        have e1 := congrFun h j
        unfold xorB at e0
        unfold xorB xtimeB at e1
        have hstep : a1 j ^^^ xtime8 (a1 j) = b1 j ^^^ xtime8 (b1 j) := by
          ext i hi
          have b0' := congrArg (fun v : BitVec 8 => v[i]) e0
          have b1' := congrArg (fun v : BitVec 8 => v[i]) e1
          simp only [BitVec.getElem_xor] at b0' b1' ⊢
          generalize (a0 j)[i] = ba0 at b0' b1'
          generalize (a1 j)[i] = ba1 at b0' ⊢
          generalize (b0 j)[i] = bb0 at b0' b1'
          generalize (b1 j)[i] = bb1 at b0' ⊢
          generalize (xtime8 (a1 j))[i] = bu1 at b1' ⊢
          generalize (xtime8 (b1 j))[i] = bv1 at b1' ⊢
          cases ba0 <;> cases ba1 <;> cases bb0 <;> cases bb1 <;> cases bu1 <;> cases bv1 <;> simp_all
        exact mul3_8_inj _ _ hstep
      simp only [h0, h1, hp0, hp1, ↓reduceIte]; omega
    · simp only [h0, h1, hp0, ↓reduceIte]; omega

/-- **MDS `[4,2]` Exactness Attainment:** the minimum branch number 3 is attained
(e.g., `(0, 0)` vs. `(oneB, 0)` differs in exactly 3 of the 4 16-byte quarters). -/
theorem mds42_branch_number_attained :
    ∃ a0 a1 b0 b1 : Node128B, (a0, a1) ≠ (b0, b1) ∧
      blockDiffs (mds42 a0 a1) (mds42 b0 b1) = 3 := by
  let oneB : Node128B := fun _ => 1#8
  refine ⟨zeroB, zeroB, oneB, zeroB, ?_, ?_⟩
  · intro h
    have h0 := congrFun (Prod.mk.inj h).1 ⟨0, by decide⟩
    have : (0#8 : BitVec 8) ≠ 1#8 := by decide
    exact this h0
  · unfold blockDiffs mds42
    dsimp only
    have hne0 : zeroB ≠ oneB := by
      intro h; have h0 := congrFun h ⟨0, by decide⟩
      have : (0#8 : BitVec 8) ≠ 1#8 := by decide
      exact this h0
    have hne_p0 : xorB zeroB zeroB ≠ xorB oneB zeroB := by
      intro h; have h0 := congrFun h ⟨0, by decide⟩
      unfold xorB zeroB oneB at h0
      have : (0#8 ^^^ 0#8 : BitVec 8) ≠ (1#8 ^^^ 0#8 : BitVec 8) := by decide
      exact this h0
    have hne_p1 : xorB zeroB (xtimeB zeroB) ≠ xorB oneB (xtimeB zeroB) := by
      intro h; have h0 := congrFun h ⟨0, by decide⟩
      unfold xorB xtimeB zeroB oneB xtime8 at h0
      have : (0#8 ^^^ ((0#8 <<< 1) ^^^ if (0#8).msb then 0x1B#8 else 0#8)) ≠
             (1#8 ^^^ ((0#8 <<< 1) ^^^ if (0#8).msb then 0x1B#8 else 0#8)) := by decide
      exact this h0
    simp only [hne0, hne_p0, hne_p1, ↓reduceIte]

/-- `GF(2^8)` TriFold parity `p = c0 ⊕ xtime(c1) ⊕ xtime^3(c2)`. -/
def gfParity (c0 c1 c2 : Node128B) : Node128B :=
  xorB (xorB c0 (xtimeB c1)) (xtime3B c2)

/-- **Equal-Edit-Free `GF(2^8)` TriFold Theorem:**
For EVERY `(c0, c1, c2)` and EVERY nonzero difference `δ ≠ 0`:
  • single-child edits `(δ,0,0)`, `(0,δ,0)`, `(0,0,δ)`,
  • ALL equal 2-child edits `(δ,δ,0)`, `(δ,0,δ)`, `(0,δ,δ)`, and
  • ALL equal 3-child edits `(δ,δ,δ)`
STRICTLY change `gfParity` (closing Parity-Locked TriFold's symmetric `0xFFFFFFFF` cancellation)! -/
theorem gf_trifold_no_equal_cancel (c0 c1 c2 δ : Node128B) (hδ : δ ≠ zeroB) :
    gfParity (xorB c0 δ) c1 c2 ≠ gfParity c0 c1 c2 ∧
    gfParity c0 (xorB c1 δ) c2 ≠ gfParity c0 c1 c2 ∧
    gfParity c0 c1 (xorB c2 δ) ≠ gfParity c0 c1 c2 ∧
    gfParity (xorB c0 δ) (xorB c1 δ) c2 ≠ gfParity c0 c1 c2 ∧
    gfParity (xorB c0 δ) c1 (xorB c2 δ) ≠ gfParity c0 c1 c2 ∧
    gfParity c0 (xorB c1 δ) (xorB c2 δ) ≠ gfParity c0 c1 c2 ∧
    gfParity (xorB c0 δ) (xorB c1 δ) (xorB c2 δ) ≠ gfParity c0 c1 c2 := by
  have hex : ∃ j : Fin 16, δ j ≠ 0#8 :=
    Classical.byContradiction fun hall =>
      hδ (funext fun j => Classical.byContradiction fun hne => hall ⟨j, hne⟩)
  obtain ⟨j, hj⟩ := hex
  have hlin2 : ∀ x y : BitVec 8, xtime3_8 (x ^^^ y) = xtime3_8 x ^^^ xtime3_8 y := by
    intro x y; unfold xtime3_8 xtime2_8; simp [xtime8_xor]
  have hshift : ∀ (a0 a1 a2 e0 e1 e2 : BitVec 8),
      ((a0 ^^^ e0) ^^^ (a1 ^^^ e1)) ^^^ (a2 ^^^ e2) = ((a0 ^^^ a1) ^^^ a2) →
      (e0 ^^^ e1) ^^^ e2 = 0#8 := by
    intro a0 a1 a2 e0 e1 e2 h
    ext i hi
    have hi' := congrArg (fun v : BitVec 8 => v[i]) h
    simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hi' ⊢
    generalize a0[i] = ba0 at hi'; generalize a1[i] = ba1 at hi'; generalize a2[i] = ba2 at hi'
    generalize e0[i] = be0 at hi' ⊢; generalize e1[i] = be1 at hi' ⊢; generalize e2[i] = be2 at hi' ⊢
    cases ba0 <;> cases ba1 <;> cases ba2 <;> cases be0 <;> cases be1 <;> cases be2 <;> simp_all
  have hzx : ∀ u : BitVec 8, u ^^^ 0#8 = u := fun u => by ext i hi; simp
  have hxz : ∀ u : BitVec 8, 0#8 ^^^ u = u := fun u => by ext i hi; simp
  have ⟨s1, s2, s3, s4, s5, s6⟩ := gf_subset_sums_nonzero
  have h1 := s1 (δ j) hj; have h2 := s2 (δ j) hj; have h3 := s3 (δ j) hj
  have h4 := s4 (δ j) hj; have h5 := s5 (δ j) hj; have h6 := s6 (δ j) hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hj' := congrFun h j; unfold gfParity xorB xtimeB xtime3B at hj'
    have h0 := hshift (c0 j) (xtime8 (c1 j)) (xtime3_8 (c2 j)) (δ j) 0#8 0#8 (by simpa [hzx] using hj')
    simp only [hzx] at h0; exact hj h0
  · intro h; have hj' := congrFun h j; unfold gfParity xorB xtimeB xtime3B at hj'
    rw [xtime8_xor] at hj'
    have h0 := hshift (c0 j) (xtime8 (c1 j)) (xtime3_8 (c2 j)) 0#8 (xtime8 (δ j)) 0#8 (by simpa [hzx] using hj')
    simp only [hxz, hzx] at h0; exact h1 h0
  · intro h; have hj' := congrFun h j; unfold gfParity xorB xtimeB xtime3B at hj'
    rw [hlin2] at hj'
    have h0 := hshift (c0 j) (xtime8 (c1 j)) (xtime3_8 (c2 j)) 0#8 0#8 (xtime3_8 (δ j)) (by simpa [hzx] using hj')
    simp only [hxz] at h0; exact h2 h0
  · intro h; have hj' := congrFun h j; unfold gfParity xorB xtimeB xtime3B at hj'
    rw [xtime8_xor] at hj'
    have h0 := hshift (c0 j) (xtime8 (c1 j)) (xtime3_8 (c2 j)) (δ j) (xtime8 (δ j)) 0#8 (by simpa [hzx] using hj')
    simp only [hzx] at h0; exact h3 h0
  · intro h; have hj' := congrFun h j; unfold gfParity xorB xtimeB xtime3B at hj'
    rw [hlin2] at hj'
    have h0 := hshift (c0 j) (xtime8 (c1 j)) (xtime3_8 (c2 j)) (δ j) 0#8 (xtime3_8 (δ j)) (by simpa [hzx] using hj')
    simp only [hzx] at h0; exact h4 h0
  · intro h; have hj' := congrFun h j; unfold gfParity xorB xtimeB xtime3B at hj'
    rw [xtime8_xor, hlin2] at hj'
    have h0 := hshift (c0 j) (xtime8 (c1 j)) (xtime3_8 (c2 j)) 0#8 (xtime8 (δ j)) (xtime3_8 (δ j)) (by simpa [hzx] using hj')
    simp only [hxz] at h0; exact h5 h0
  · intro h; have hj' := congrFun h j; unfold gfParity xorB xtimeB xtime3B at hj'
    rw [xtime8_xor, hlin2] at hj'
    exact h6 (hshift _ _ _ _ _ _ hj')

/-- Leading 32-byte half-block `(gfParity c0 c1 c2, c0)` of `GF(2^8)` TriFold. -/
def gfLeadHalf (c0 c1 c2 : Node128B) : Node128B × Node128B := (gfParity c0 c1 c2, c0)

/-- **Exact Two-Way Kernel Characterization of `gfLeadHalf`:**
A triple `(c0', c1', c2')` has the same leading 32-byte half-block as `(c0, c1, c2)`
IF AND ONLY IF `c0' = c0` and `c1' = c1 ⊕ x^2 (c2 ⊕ c2')`. Moreover, the parametrization
`δ ↦ (c0, c1 ⊕ x^2 δ, c2 ⊕ δ)` is injective on `Node128B` (exact bijection onto the fiber),
and for every `δ ≠ 0`, `x^2 δ ≠ δ` (so every nontrivial fiber element has UNEQUAL edits on `c1, c2`). -/
theorem gf_trifold_lead_kernel_iff (c0 c1 c2 c0' c1' c2' : Node128B) :
    gfLeadHalf c0' c1' c2' = gfLeadHalf c0 c1 c2 ↔
    (c0' = c0 ∧ c1' = xorB c1 (xtime2B (xorB c2 c2'))) := by
  have hlin2 : ∀ x y : BitVec 8, xtime3_8 (x ^^^ y) = xtime3_8 x ^^^ xtime3_8 y := by
    intro x y; unfold xtime3_8 xtime2_8; simp [xtime8_xor]
  constructor
  · intro h
    obtain ⟨hp, hc0⟩ := Prod.mk.inj h
    subst hc0
    refine ⟨rfl, ?_⟩
    funext i
    have hi := congrFun hp i
    unfold gfParity xorB xtimeB xtime3B at hi
    have hmid : xtime8 (c1' i) ^^^ xtime3_8 (c2' i) = xtime8 (c1 i) ^^^ xtime3_8 (c2 i) := by
      ext k hk
      have hk' := congrArg (fun v : BitVec 8 => v[k]) hi
      simp only [BitVec.getElem_xor] at hk' ⊢
      generalize (c0' i)[k] = b0 at hk'
      generalize (xtime8 (c1' i))[k] = b1' at hk' ⊢
      generalize (xtime3_8 (c2' i))[k] = b2' at hk' ⊢
      generalize (xtime8 (c1 i))[k] = b1 at hk' ⊢
      generalize (xtime3_8 (c2 i))[k] = b2 at hk' ⊢
      cases b0 <;> cases b1' <;> cases b2' <;> cases b1 <;> cases b2 <;> simp_all
    have hx : xtime8 (c1' i) = xtime8 (c1 i ^^^ xtime2_8 (c2 i ^^^ c2' i)) := by
      rw [xtime8_xor]
      change xtime8 (c1' i) = xtime8 (c1 i) ^^^ xtime3_8 (c2 i ^^^ c2' i)
      rw [hlin2]
      ext k hk
      have hk' := congrArg (fun v : BitVec 8 => v[k]) hmid
      simp only [BitVec.getElem_xor] at hk' ⊢
      generalize (xtime8 (c1' i))[k] = b1' at hk' ⊢
      generalize (xtime3_8 (c2' i))[k] = b2' at hk' ⊢
      generalize (xtime8 (c1 i))[k] = b1 at hk' ⊢
      generalize (xtime3_8 (c2 i))[k] = b2 at hk' ⊢
      cases b1' <;> cases b2' <;> cases b1 <;> cases b2 <;> simp_all
    exact xtime8_inj _ _ hx
  · rintro ⟨rfl, rfl⟩
    unfold gfLeadHalf
    refine Prod.ext ?_ rfl
    funext i
    unfold gfParity xorB xtimeB xtime2B xtime3B
    dsimp only
    rw [xtime8_xor]
    change (c0' i ^^^ (xtime8 (c1 i) ^^^ xtime3_8 (c2 i ^^^ c2' i))) ^^^ xtime3_8 (c2' i) =
           (c0' i ^^^ xtime8 (c1 i)) ^^^ xtime3_8 (c2 i)
    rw [hlin2]
    ext k hk; simp only [BitVec.getElem_xor]
    cases (c0' i)[k] <;> cases (xtime8 (c1 i))[k] <;> cases (xtime3_8 (c2 i))[k] <;> cases (xtime3_8 (c2' i))[k] <;> rfl

/-- Exact bijection & explicit unequal-edit witness on the `gfLeadHalf` fiber:
`δ ↦ (c0, c1 ⊕ x^2 δ, c2 ⊕ δ)` is injective on all `2^128` elements of `Node128B`,
hits every element of the fiber (by `gf_trifold_lead_kernel_iff`), and has `x^2 δ ≠ δ` for every `δ ≠ 0`. -/
theorem gf_trifold_fiber_bijection (c0 c1 c2 : Node128B) :
    (∀ δ1 δ2 : Node128B,
      (c0, xorB c1 (xtime2B δ1), xorB c2 δ1) = (c0, xorB c1 (xtime2B δ2), xorB c2 δ2) → δ1 = δ2) ∧
    (∀ δ : Node128B, δ ≠ zeroB →
      xorB c1 (xtime2B δ) ≠ c1 ∧ xorB c2 δ ≠ c2 ∧ xtime2B δ ≠ δ ∧
      gfLeadHalf c0 (xorB c1 (xtime2B δ)) (xorB c2 δ) = gfLeadHalf c0 c1 c2) := by
  refine ⟨?_, ?_⟩
  · intro δ1 δ2 h
    exact xorB_cancel_left (Prod.mk.inj (Prod.mk.inj h).2).2
  · intro δ hδ
    have hex : ∃ j : Fin 16, δ j ≠ 0#8 :=
      Classical.byContradiction fun hall =>
        hδ (funext fun j => Classical.byContradiction fun hne => hall ⟨j, hne⟩)
    obtain ⟨j, hj⟩ := hex
    have h2nz : ∀ d : BitVec 8, d ≠ 0#8 → xtime2_8 d ≠ 0#8 := by decide
    have h2ne : ∀ d : BitVec 8, d ≠ 0#8 → xtime2_8 d ≠ d := by decide
    have hxor_self : ∀ x d : BitVec 8, x ^^^ d = x → d = 0#8 := by
      intro x d h; ext i hi
      have hi' := congrArg (fun v : BitVec 8 => v[i]) h
      simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hi' ⊢
      generalize x[i] = bx at hi'; generalize d[i] = bd at hi' ⊢
      cases bx <;> cases bd <;> simp_all
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact h2nz (δ j) hj (hxor_self (c1 j) (xtime2_8 (δ j)) (congrFun h j))
    · intro h; exact hj (hxor_self (c2 j) (δ j) (congrFun h j))
    · intro h; exact h2ne (δ j) hj (congrFun h j)
    · refine (gf_trifold_lead_kernel_iff c0 c1 c2 c0 (xorB c1 (xtime2B δ)) (xorB c2 δ)).mpr ⟨rfl, ?_⟩
      congr 1; congr 1; funext i; unfold xorB
      ext k hk; simp only [BitVec.getElem_xor]
      cases (c2 i)[k] <;> cases (δ i)[k] <;> rfl

end SlincsVNext.FoldOptimality

open SlincsVNext.FoldOptimality
#print axioms rotPoly_allOnes
#print axioms cyclic_poly_mds_impossible
#print axioms parityLock_equal_allOnes_cancel
#print axioms mds42_lead_injective
#print axioms mds42_branch_number_three
#print axioms mds42_branch_number_attained
#print axioms gf_trifold_no_equal_cancel
#print axioms gf_trifold_lead_kernel_iff
#print axioms gf_trifold_fiber_bijection
