/-!
Mix64Prime: Byte-aligned reversed-Feistel 64-byte bijection (`#150`, P1 candidate)

Formalizes the exact 4-line `Mix64'` bijection over `4 × BitVec 128`:
  a2 = c2 ^ c0              ^ rotl128(c1, 32) ^ rotl128(c1,  8)
  a3 = c3 ^ rotl128(c0, 64) ^ c1
  a0 = c0 ^ rotl128(a2, 32) ^ rotl128(a3,  8)
  a1 = c1 ^ rotl128(a2,  8) ^ rotl128(a2, 40) ^ rotl128(a3, 32)

All proofs are Mathlib-free, depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound` — in fact mostly zero axioms!), and establish:
  1. Unconditional two-sided bijection `mix64Prime_bijective` & `GF(2)` linearity.
  2. Whole-byte rotation shifts (`8, 32, 40, 64` bits are all multiples of 8).
  3. General Freshman's-Dream invertibility lemma over `F_2[x]/(x^128 + 1)`:
     any odd-weight rotation polynomial has trivial kernel on `BitVec 128`.
  4. Exact zero-kernel theorems for `Mix64'`:
       • `1-child` (`N = 128`): each individual lane `a0, a1, a2, a3` has trivial kernel.
       • `2-child` (`N = 128`): both `R0_Col = (a0, a1)` and `R0_Diag = (a2, a3)`
         have trivial kernel (immediately subsuming `1-child` at `N = 144, 160`).
  5. Fundamental `k = 4` bijection-invariance theorem (`bijection_4child_r0col_cancel`),
     explaining the exact Pareto frontier between `P1` and pure binary folding.
  6. Exact witnesses for the two algebraic flaws in the earlier `Mix64` proposal:
     silent lane `a1 = 0` on all 1-child inputs and a 3-child `ker(R0_Col)` vector.
-/

namespace SlincsVNext.Mix64Prime

abbrev Lane := BitVec 128
abbrev Block64 := Lane × Lane × Lane × Lane

/-- Cyclic left rotation on a 128-bit lane. -/
def rotl128 (x : Lane) (r : Nat) : Lane :=
  x.rotateLeft r

@[simp] theorem rotl128_zero (r : Nat) : rotl128 0#128 r = 0#128 := by
  ext i hi
  simp only [rotl128, BitVec.getElem_rotateLeft]
  split <;> simp

@[simp] theorem rotl128_zero' (r : Nat) : rotl128 (0 : Lane) r = 0 :=
  rotl128_zero r

@[simp] theorem rotl128_r0 (x : Lane) : rotl128 x 0 = x := by
  ext i hi
  simp [rotl128, BitVec.getElem_rotateLeft]

theorem rotl128_mod (x : Lane) (r : Nat) : rotl128 x r = rotl128 x (r % 128) := by
  ext i hi
  simp [rotl128, BitVec.getElem_rotateLeft]

theorem rotl128_xor (x y : Lane) (r : Nat) :
    rotl128 (x ^^^ y) r = rotl128 x r ^^^ rotl128 y r := by
  ext i hi
  simp only [rotl128, BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  split <;> rfl

theorem rotl128_rotl128 (x : Lane) (r s : Nat) :
    rotl128 (rotl128 x r) s = rotl128 x (r + s) := by
  ext i hi
  simp only [rotl128, BitVec.getElem_rotateLeft]
  split <;> split <;> split <;> (try rfl) <;> (congr 1; omega)

theorem rotl128_comm (x : Lane) (r s : Nat) :
    rotl128 (rotl128 x r) s = rotl128 (rotl128 x s) r := by
  rw [rotl128_rotl128, rotl128_rotl128, Nat.add_comm]

theorem lane_xor_cancel_left (a b : Lane) : a ^^^ b ^^^ a = b := by
  rw [BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem lane_xor_cancel_right (a b : Lane) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem lane_xor_eq_zero_iff (a b : Lane) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simp [BitVec.xor_assoc] at this
    exact this
  · intro h; subst h; simp

/-! ### Part 1: Freshman's-Dream Invertibility Over `F_2[x] / (x^128 + 1)` -/

/-- Evaluate a polynomial `∑_{r ∈ p} x^r` in `F_2[x]/(x^128 + 1)` on a 128-bit lane. -/
def evalPoly : List Nat → Lane → Lane
  | [], _ => 0
  | r :: rs, x => rotl128 x r ^^^ evalPoly rs x

@[simp] theorem evalPoly_nil (x : Lane) : evalPoly [] x = 0 := rfl

@[simp] theorem evalPoly_cons (r : Nat) (rs : List Nat) (x : Lane) :
    evalPoly (r :: rs) x = rotl128 x r ^^^ evalPoly rs x := rfl

private theorem lane_xor_zero_l (x : Lane) : (0 : Lane) ^^^ x = x := BitVec.zero_xor
private theorem lane_xor_zero_r (x : Lane) : x ^^^ (0 : Lane) = x := BitVec.xor_zero
private theorem lane_xor_self (x : Lane) : x ^^^ x = (0 : Lane) := BitVec.xor_self

@[simp] theorem evalPoly_zero (p : List Nat) : evalPoly p 0 = 0 := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    rw [evalPoly_cons, rotl128_zero', ih, lane_xor_zero_r]

theorem evalPoly_xor (p : List Nat) (x y : Lane) :
    evalPoly p (x ^^^ y) = evalPoly p x ^^^ evalPoly p y := by
  induction p with
  | nil => simp
  | cons r rs ih =>
    simp only [evalPoly_cons, rotl128_xor, ih]
    rw [BitVec.xor_assoc, BitVec.xor_assoc]
    congr 1
    rw [← BitVec.xor_assoc (rotl128 y r), ← BitVec.xor_assoc (evalPoly rs x),
        BitVec.xor_comm (rotl128 y r) (evalPoly rs x)]

theorem evalPoly_rotl_comm (p : List Nat) (x : Lane) (s : Nat) :
    evalPoly p (rotl128 x s) = rotl128 (evalPoly p x) s := by
  induction p with
  | nil => exact (rotl128_zero' s).symm
  | cons r rs ih =>
    simp only [evalPoly_cons, rotl128_xor, ih, rotl128_comm]

theorem evalPoly_comm (p q : List Nat) (x : Lane) :
    evalPoly p (evalPoly q x) = evalPoly q (evalPoly p x) := by
  induction p with
  | nil => exact (evalPoly_zero q).symm
  | cons r rs ih =>
    simp only [evalPoly_cons, evalPoly_xor, ih, evalPoly_rotl_comm]

/-- Freshman's Dream in characteristic 2: applying `p` twice doubles every exponent. -/
theorem evalPoly_self_comp (p : List Nat) (x : Lane) :
    evalPoly p (evalPoly p x) = evalPoly (p.map (fun r => (2 * r) % 128)) x := by
  induction p with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, evalPoly_cons, evalPoly_xor, evalPoly_rotl_comm, ih,
      rotl128_xor, rotl128_rotl128]
    have h2 : rotl128 x (r + r) = rotl128 x ((2 * r) % 128) := by
      rw [rotl128_mod x (r + r), show (r + r) % 128 = (2 * r) % 128 by omega]
    rw [h2, BitVec.xor_assoc]
    congr 1
    rw [← BitVec.xor_assoc (rotl128 (evalPoly rs x) r),
        BitVec.xor_self, BitVec.zero_xor]

theorem evalPoly_zero_pow (p : List Nat) (x : Lane) :
    ∀ k : Nat, evalPoly p x = 0 →
      evalPoly (p.map (fun r => (2 ^ k * r) % 128)) x = 0 := by
  intro k h0
  induction k with
  | zero =>
    have heq : ∀ l : List Nat, evalPoly (l.map (fun r => (2 ^ 0 * r) % 128)) x = evalPoly l x := by
      intro l
      induction l with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.map_cons, evalPoly_cons, Nat.pow_zero, Nat.one_mul]
        rw [← rotl128_mod x r]
        congr 1
        simpa only [Nat.pow_zero, Nat.one_mul] using ih
    rw [heq p, h0]
  | succ k ih =>
    have hstep := evalPoly_self_comp (p.map (fun r => (2 ^ k * r) % 128)) x
    rw [ih, evalPoly_zero] at hstep
    have hmap : (p.map (fun r => (2 ^ k * r) % 128)).map (fun r => (2 * r) % 128) =
        p.map (fun r => (2 ^ (k + 1) * r) % 128) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro r _
      change (2 * ((2 ^ k * r) % 128)) % 128 = (2 ^ (k + 1) * r) % 128
      rw [Nat.pow_succ, show 2 ^ k * 2 * r = 2 * (2 ^ k * r) by
        rw [Nat.mul_right_comm, Nat.mul_comm]]
      omega
    rw [hmap] at hstep
    exact hstep.symm

theorem evalPoly_all_zero_eq_parity (n : Nat) (x : Lane) :
    evalPoly (List.replicate n 0) x = if n % 2 = 1 then x else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, evalPoly_cons, rotl128_r0, ih]
    by_cases h : n % 2 = 1
    · simp [h, show (n + 1) % 2 ≠ 1 by omega]
    · simp [h, show (n + 1) % 2 = 1 by omega]

/-- **Odd-weight invertibility theorem:** any polynomial in `F_2[x]/(x^128 + 1)` with an
odd number of terms (counting multiplicity) has trivial kernel on all of `BitVec 128`. -/
theorem evalPoly_odd_eq_zero (p : List Nat) (hodd : p.length % 2 = 1) (x : Lane)
    (h0 : evalPoly p x = 0) : x = 0 := by
  have h7 := evalPoly_zero_pow p x 7 h0
  have hmap : ∀ l : List Nat, l.map (fun r => (2 ^ 7 * r) % 128) = List.replicate l.length 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
      have : (2 ^ 7 * r) % 128 = 0 := by
        change (128 * r) % 128 = 0
        exact Nat.mul_mod_right 128 r
      rw [this]
  rw [hmap p, evalPoly_all_zero_eq_parity, hodd] at h7
  simpa using h7

/-- General 2×2 Cramer's rule over `evalPoly`: if `det = p00*p11 + p01*p10` has odd weight,
then the linear system `p00 x + p01 y = 0, p10 x + p11 y = 0` forces `x = 0 ∧ y = 0`. -/
theorem evalPoly_2x2_zero_kernel (p00 p01 p10 p11 : List Nat)
    (hdet : ((p00.flatMap fun a => p11.map (· + a)) ++
             (p01.flatMap fun a => p10.map (· + a))).length % 2 = 1)
    (x y : Lane)
    (he0 : evalPoly p00 x ^^^ evalPoly p01 y = 0)
    (he1 : evalPoly p10 x ^^^ evalPoly p11 y = 0) :
    x = 0 ∧ y = 0 := by
  have happ : ∀ (l1 l2 : List Nat) (z : Lane),
      evalPoly (l1 ++ l2) z = evalPoly l1 z ^^^ evalPoly l2 z := by
    intro l1 l2 z
    induction l1 with
    | nil => simp
    | cons u us ihu => simp [ihu, BitVec.xor_assoc]
  have hmul : ∀ (p q : List Nat) (z : Lane),
      evalPoly p (evalPoly q z) = evalPoly (q.flatMap fun a => p.map (· + a)) z := by
    intro p q z
    induction q with
    | nil => exact evalPoly_zero p
    | cons a as ih =>
      have hshift : ∀ (l : List Nat),
          evalPoly (l.map (· + a)) z = evalPoly l (rotl128 z a) := by
        intro l
        induction l with
        | nil => simp
        | cons u us ihu =>
          simp only [List.map_cons, evalPoly_cons, ihu, rotl128_rotl128, Nat.add_comm a u]
      simp only [evalPoly_cons, evalPoly_xor, ih, List.flatMap_cons, happ, hshift]
  have hmul_comm : ∀ (p q : List Nat) (z : Lane),
      evalPoly (q.flatMap fun a => p.map (· + a)) z =
      evalPoly (p.flatMap fun a => q.map (· + a)) z := by
    intro p q z
    rw [← hmul, ← hmul, evalPoly_comm]
  have hx0 : evalPoly ((p00.flatMap fun a => p11.map (· + a)) ++
                       (p01.flatMap fun a => p10.map (· + a))) x = 0 := by
    have h1 := congrArg (evalPoly p11) he0
    have h2 := congrArg (evalPoly p01) he1
    simp only [evalPoly_xor, evalPoly_zero] at h1 h2
    have hsum : (evalPoly p11 (evalPoly p00 x) ^^^ evalPoly p11 (evalPoly p01 y)) ^^^
                (evalPoly p01 (evalPoly p10 x) ^^^ evalPoly p01 (evalPoly p11 y)) = 0 := by
      rw [h1, h2]; exact lane_xor_self 0
    have hyc : evalPoly p11 (evalPoly p01 y) = evalPoly p01 (evalPoly p11 y) :=
      evalPoly_comm p11 p01 y
    have hsimp :
        (evalPoly p11 (evalPoly p00 x) ^^^ evalPoly p11 (evalPoly p01 y)) ^^^
        (evalPoly p01 (evalPoly p10 x) ^^^ evalPoly p01 (evalPoly p11 y)) =
        evalPoly p11 (evalPoly p00 x) ^^^ evalPoly p01 (evalPoly p10 x) := by
      rw [hyc]
      rw [BitVec.xor_assoc, ← BitVec.xor_assoc (evalPoly p01 (evalPoly p11 y)),
          BitVec.xor_comm (evalPoly p01 (evalPoly p11 y)) (evalPoly p01 (evalPoly p10 x)),
          BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hsimp, hmul p11 p00 x, hmul p01 p10 x, hmul_comm p01 p10 x, ← happ] at hsum
    exact hsum
  have hx : x = 0 := evalPoly_odd_eq_zero _ hdet x hx0
  subst hx
  have hy0 : evalPoly ((p00.flatMap fun a => p11.map (· + a)) ++
                       (p01.flatMap fun a => p10.map (· + a))) y = 0 := by
    have he0' : evalPoly p01 y = 0 := by
      rw [evalPoly_zero, lane_xor_zero_l] at he0; exact he0
    have he1' : evalPoly p11 y = 0 := by
      rw [evalPoly_zero, lane_xor_zero_l] at he1; exact he1
    have h1 : evalPoly p10 (evalPoly p01 y) = 0 := by rw [he0', evalPoly_zero]
    have h2 : evalPoly p00 (evalPoly p11 y) = 0 := by rw [he1', evalPoly_zero]
    rw [hmul p10 p01 y] at h1
    rw [hmul p00 p11 y, hmul_comm p00 p11 y] at h2
    rw [happ, h2, h1]; exact lane_xor_self 0
  exact ⟨rfl, evalPoly_odd_eq_zero _ hdet y hy0⟩

/-! ### Part 2: `Mix64'` Definition, Exact Inverse, Linearity, and Whole-Byte Property -/

/-- Byte-aligned reversed-Feistel 64-byte bijection `Mix64'` (`#150` P1 candidate). -/
def mix64Prime (s : Block64) : Block64 :=
  let (c0, c1, c2, c3) := s
  let a2 := c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8
  let a3 := c3 ^^^ rotl128 c0 64 ^^^ c1
  let a0 := c0 ^^^ rotl128 a2 32 ^^^ rotl128 a3 8
  let a1 := c1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a3 32
  (a0, a1, a2, a3)

/-- Exact 4-line Feistel inverse of `mix64Prime`. -/
def invMix64Prime (s : Block64) : Block64 :=
  let (a0, a1, a2, a3) := s
  let c0 := a0 ^^^ rotl128 a2 32 ^^^ rotl128 a3 8
  let c1 := a1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a3 32
  let c2 := a2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8
  let c3 := a3 ^^^ rotl128 c0 64 ^^^ c1
  (c0, c1, c2, c3)

def xorBlock (x y : Block64) : Block64 :=
  (x.1 ^^^ y.1, x.2.1 ^^^ y.2.1, x.2.2.1 ^^^ y.2.2.1, x.2.2.2 ^^^ y.2.2.2)

/-- Every rotation constant in `mix64Prime` is a whole-byte shift (multiple of 8 bits). -/
theorem mix64Prime_rotations_byte_aligned :
    8 % 8 = 0 ∧ 32 % 8 = 0 ∧ 40 % 8 = 0 ∧ 64 % 8 = 0 := by decide

private theorem xor_cancel2 (x a b : Lane) : (x ^^^ a ^^^ b) ^^^ a ^^^ b = x := by
  rw [BitVec.xor_assoc (x ^^^ a) b a, BitVec.xor_comm b a,
      ← BitVec.xor_assoc (x ^^^ a) a b, BitVec.xor_assoc x a a, BitVec.xor_self, BitVec.xor_zero,
      BitVec.xor_assoc x b b, BitVec.xor_self, BitVec.xor_zero]

private theorem xor_cancel3 (x a b c : Lane) :
    (x ^^^ a ^^^ b ^^^ c) ^^^ a ^^^ b ^^^ c = x := by
  have h : x ^^^ a ^^^ b ^^^ c = (x ^^^ a) ^^^ b ^^^ c := rfl
  rw [BitVec.xor_assoc (x ^^^ a ^^^ b) c a]
  rw [BitVec.xor_comm c a, ← BitVec.xor_assoc (x ^^^ a ^^^ b) a c]
  rw [BitVec.xor_assoc (x ^^^ a) b a, BitVec.xor_comm b a, ← BitVec.xor_assoc (x ^^^ a) a b]
  rw [BitVec.xor_assoc x a a, BitVec.xor_self, BitVec.xor_zero]
  rw [BitVec.xor_assoc x b c, BitVec.xor_assoc x (b ^^^ c) b,
      BitVec.xor_comm b c, BitVec.xor_assoc c b b, BitVec.xor_self, BitVec.xor_zero]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem xor_pair_cancel (x y a b : Lane) :
    (x ^^^ a) ^^^ (y ^^^ b) = (x ^^^ y) ^^^ (a ^^^ b) := by
  rw [BitVec.xor_assoc x a (y ^^^ b), ← BitVec.xor_assoc a y b,
      BitVec.xor_comm a y, BitVec.xor_assoc y a b, ← BitVec.xor_assoc x y (a ^^^ b)]

theorem invMix64Prime_mix64Prime (s : Block64) : invMix64Prime (mix64Prime s) = s := by
  rcases s with ⟨c0, c1, c2, c3⟩
  dsimp only [mix64Prime, invMix64Prime]
  have h0 :
      (c0 ^^^ rotl128 (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) 32 ^^^
       rotl128 (c3 ^^^ rotl128 c0 64 ^^^ c1) 8) ^^^
      rotl128 (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) 32 ^^^
      rotl128 (c3 ^^^ rotl128 c0 64 ^^^ c1) 8 = c0 := xor_cancel2 _ _ _
  have h1 :
      (c1 ^^^ rotl128 (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) 8 ^^^
       rotl128 (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) 40 ^^^
       rotl128 (c3 ^^^ rotl128 c0 64 ^^^ c1) 32) ^^^
      rotl128 (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) 8 ^^^
      rotl128 (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) 40 ^^^
      rotl128 (c3 ^^^ rotl128 c0 64 ^^^ c1) 32 = c1 := xor_cancel3 _ _ _ _
  rw [h0, h1]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact xor_cancel3 _ _ _ _
  · exact xor_cancel2 _ _ _

theorem mix64Prime_invMix64Prime (s : Block64) : mix64Prime (invMix64Prime s) = s := by
  rcases s with ⟨a0, a1, a2, a3⟩
  dsimp only [mix64Prime, invMix64Prime]
  have h2 :
      (a2 ^^^ (a0 ^^^ rotl128 a2 32 ^^^ rotl128 a3 8) ^^^
       rotl128 (a1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a3 32) 32 ^^^
       rotl128 (a1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a3 32) 8) ^^^
      (a0 ^^^ rotl128 a2 32 ^^^ rotl128 a3 8) ^^^
      rotl128 (a1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a3 32) 32 ^^^
      rotl128 (a1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a3 32) 8 = a2 :=
    xor_cancel3 _ _ _ _
  have h3 :
      (a3 ^^^ rotl128 (a0 ^^^ rotl128 a2 32 ^^^ rotl128 a3 8) 64 ^^^
       (a1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a3 32)) ^^^
      rotl128 (a0 ^^^ rotl128 a2 32 ^^^ rotl128 a3 8) 64 ^^^
      (a1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a3 32) = a3 :=
    xor_cancel2 _ _ _
  rw [h2, h3]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl))
  · exact xor_cancel2 _ _ _
  · exact xor_cancel3 _ _ _ _

/-- Bijectivity (injective ∧ surjective) without Mathlib. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

theorem mix64Prime_bijective : IsBijective mix64Prime := by
  refine ⟨fun x y h => ?_, fun y => ⟨invMix64Prime y, mix64Prime_invMix64Prime y⟩⟩
  have := congrArg invMix64Prime h
  rwa [invMix64Prime_mix64Prime, invMix64Prime_mix64Prime] at this

theorem mix64Prime_xor (x y : Block64) :
    mix64Prime (xorBlock x y) = xorBlock (mix64Prime x) (mix64Prime y) := by
  haveI : Std.Associative (α := Lane) (· ^^^ ·) := ⟨BitVec.xor_assoc⟩
  haveI : Std.Commutative (α := Lane) (· ^^^ ·) := ⟨BitVec.xor_comm⟩
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  dsimp only [mix64Prime, xorBlock]
  simp only [rotl128_xor]
  refine Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl)))

/-! ### Part 3: Exact Zero-Kernel Theorems for `1-child` and `2-child` Inputs -/

/-- For any `1-child` (`N = 128`) input `(c0, 0, 0, 0)`, **every single output lane**
`a0, a1, a2, a3` individually has trivial kernel (`a_j = 0 → c0 = 0`). -/
theorem mix64Prime_1child_each_lane_zero_kernel (c0 : Lane) :
    let (a0, a1, a2, a3) := mix64Prime (c0, 0, 0, 0)
    (a0 = 0 → c0 = 0) ∧ (a1 = 0 → c0 = 0) ∧ (a2 = 0 → c0 = 0) ∧ (a3 = 0 → c0 = 0) := by
  haveI : Std.Associative (α := Lane) (· ^^^ ·) := ⟨BitVec.xor_assoc⟩
  haveI : Std.Commutative (α := Lane) (· ^^^ ·) := ⟨BitVec.xor_comm⟩
  dsimp only [mix64Prime]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ha0
    simp only [rotl128_zero', lane_xor_zero_l, lane_xor_zero_r,
               rotl128_rotl128, Nat.reduceAdd] at ha0
    have hp : evalPoly [0, 32, 72] c0 = 0 := by
      simp only [evalPoly, rotl128_r0, lane_xor_zero_r]
      rw [← ha0]; ac_rfl
    exact evalPoly_odd_eq_zero [0, 32, 72] (by decide) c0 hp
  · intro ha1
    simp only [rotl128_zero', lane_xor_zero_l, lane_xor_zero_r,
               rotl128_rotl128, Nat.reduceAdd] at ha1
    have hp : evalPoly [8, 40, 96] c0 = 0 := by
      simp only [evalPoly, lane_xor_zero_r]
      rw [← ha1]; ac_rfl
    exact evalPoly_odd_eq_zero [8, 40, 96] (by decide) c0 hp
  · intro ha2
    simpa only [rotl128_zero', lane_xor_zero_l, lane_xor_zero_r] using ha2
  · intro ha3
    simp only [lane_xor_zero_l, lane_xor_zero_r] at ha3
    have hp : evalPoly [64] c0 = 0 := by
      simp only [evalPoly, lane_xor_zero_r]; exact ha3
    exact evalPoly_odd_eq_zero [64] (by decide) c0 hp

/-- For any `2-child` (`N = 128`) input `(c0, c1, 0, 0)`, Round-0 diagonals `R0_Diag = (a2, a3)`
have trivial kernel (`a2 = 0 ∧ a3 = 0 → c0 = 0 ∧ c1 = 0`). -/
theorem mix64Prime_2child_r0diag_zero_kernel (c0 c1 : Lane)
    (ha2 : (mix64Prime (c0, c1, 0, 0)).2.2.1 = 0)
    (ha3 : (mix64Prime (c0, c1, 0, 0)).2.2.2 = 0) :
    c0 = 0 ∧ c1 = 0 := by
  haveI : Std.Associative (α := Lane) (· ^^^ ·) := ⟨BitVec.xor_assoc⟩
  haveI : Std.Commutative (α := Lane) (· ^^^ ·) := ⟨BitVec.xor_comm⟩
  dsimp only [mix64Prime] at ha2 ha3
  have he0 : evalPoly [0] c0 ^^^ evalPoly [32, 8] c1 = 0 := by
    simp only [evalPoly, rotl128_r0, lane_xor_zero_r]
    rw [lane_xor_zero_l] at ha2
    rw [← ha2]; ac_rfl
  have he1 : evalPoly [64] c0 ^^^ evalPoly [0] c1 = 0 := by
    simp only [evalPoly, rotl128_r0, lane_xor_zero_r]
    rw [lane_xor_zero_l] at ha3
    exact ha3
  exact evalPoly_2x2_zero_kernel [0] [32, 8] [64] [0] (by decide) c0 c1 he0 he1

/-- For any `2-child` (`N = 128`) input `(c0, c1, 0, 0)`, Round-0 columns `R0_Col = (a0, a1)`
have trivial kernel (`a0 = 0 ∧ a1 = 0 → c0 = 0 ∧ c1 = 0`). -/
theorem mix64Prime_2child_r0col_zero_kernel (c0 c1 : Lane)
    (ha0 : (mix64Prime (c0, c1, 0, 0)).1 = 0)
    (ha1 : (mix64Prime (c0, c1, 0, 0)).2.1 = 0) :
    c0 = 0 ∧ c1 = 0 := by
  haveI : Std.Associative (α := Lane) (· ^^^ ·) := ⟨BitVec.xor_assoc⟩
  haveI : Std.Commutative (α := Lane) (· ^^^ ·) := ⟨BitVec.xor_comm⟩
  dsimp only [mix64Prime] at ha0 ha1
  simp only [rotl128_xor, lane_xor_zero_l,
             rotl128_rotl128, Nat.reduceAdd] at ha0 ha1
  have he0 : evalPoly [0, 32, 72] c0 ^^^ evalPoly [64, 40, 8] c1 = 0 := by
    simp only [evalPoly, rotl128_r0, lane_xor_zero_r]
    rw [← ha0]; ac_rfl
  have he1 : evalPoly [8, 40, 96] c0 ^^^ evalPoly [0, 40, 16, 72, 48, 32] c1 = 0 := by
    simp only [evalPoly, lane_xor_zero_r, rotl128_r0]
    rw [← ha1]; ac_rfl
  exact evalPoly_2x2_zero_kernel
    [0, 32, 72] [64, 40, 8] [8, 40, 96] [0, 40, 16, 72, 48, 32]
    (by decide) c0 c1 he0 he1

/-- Direct specialization: any `1-child` input at `N = 144` (144 bits) or `N = 160` (160 bits),
packed into `(c0, c1, 0, 0)` with upper bits of `c1` zeroed, has trivial kernel on both
`R0_Col` and `R0_Diag`. -/
theorem mix64Prime_1child_144_160_zero_kernel (c0 c1 : Lane)
    (h : ((mix64Prime (c0, c1, 0, 0)).1 = 0 ∧ (mix64Prime (c0, c1, 0, 0)).2.1 = 0) ∨
         ((mix64Prime (c0, c1, 0, 0)).2.2.1 = 0 ∧ (mix64Prime (c0, c1, 0, 0)).2.2.2 = 0)) :
    c0 = 0 ∧ c1 = 0 := by
  rcases h with ⟨h0, h1⟩ | ⟨h2, h3⟩
  · exact mix64Prime_2child_r0col_zero_kernel c0 c1 h0 h1
  · exact mix64Prime_2child_r0diag_zero_kernel c0 c1 h2 h3

/-! ### Part 4: Fundamental `k = 4` Bijection-Invariance Ceiling & Earlier `Mix64` Witnesses -/

/-- For *any* 64-byte bijection `P` (full 4-child block at `N = 128`) and any nonzero diagonal
difference `(δ2, δ3)`, there exists a nonzero block difference `Δx` whose Round-0 column half
`R0_Col(P Δx) = (0, 0)` vanishes identically. -/
theorem bijection_4child_r0col_cancel (P : Block64 → Block64) (hbij : IsBijective P)
    (h0 : P (0, 0, 0, 0) = (0, 0, 0, 0))
    (δ2 δ3 : Lane) (hne : δ2 ≠ 0 ∨ δ3 ≠ 0) :
    ∃ Δx : Block64, Δx ≠ (0, 0, 0, 0) ∧ (P Δx).1 = 0 ∧ (P Δx).2.1 = 0 := by
  obtain ⟨Δx, hP⟩ := hbij.2 (0, 0, δ2, δ3)
  refine ⟨Δx, ?_, ?_, ?_⟩
  · intro hz; rw [hz, h0] at hP
    rcases hne with h2 | h3
    · exact h2 (congrArg (fun b => b.2.2.1) hP).symm
    · exact h3 (congrArg (fun b => b.2.2.2) hP).symm
  · exact congrArg Prod.fst hP
  · exact congrArg (fun b => b.2.1) hP

/-- Concrete `Mix64'` instantiation of the `k = 4` bijection-invariance ceiling. -/
theorem mix64Prime_4child_r0col_cancel :
    ∃ Δx : Block64, Δx ≠ (0, 0, 0, 0) ∧
      (mix64Prime Δx).1 = 0 ∧ (mix64Prime Δx).2.1 = 0 :=
  bijection_4child_r0col_cancel mix64Prime mix64Prime_bijective
    (by simp [mix64Prime, rotl128_zero]) 1 0 (Or.inl (by decide))

/-- The earlier `Mix64` proposal from `#150` (for comparison witnesses). -/
def origMix64 (s : Block64) : Block64 :=
  let (c0, c1, c2, c3) := s
  let a0 := c0 ^^^ rotl128 c2 32 ^^^ rotl128 c3 65
  let a1 := c1 ^^^ rotl128 c2 65 ^^^ rotl128 c3 32
  let a2 := c2 ^^^ rotl128 a0 1 ^^^ a1
  let a3 := c3 ^^^ a0 ^^^ rotl128 a1 1
  (a0, a1, a2, a3)

/-- Flaw 1 in earlier `Mix64`: every `1-child` input `(c0, 0, 0, 0)` leaves lane `a1 = 0`
(Round-0 columns 2–3 silent). -/
theorem origMix64_1child_lane1_silent (c0 : Lane) :
    (origMix64 (c0, 0, 0, 0)).2.1 = 0 := by
  simp [origMix64, rotl128_zero]

/-- Flaw 2 in earlier `Mix64`: for any `δ ≠ 0`, `(rotl128 δ 32, rotl128 δ 65, δ, 0)` is a
nonzero `3-child` input (`c3 = 0`) that zeroes `a0`, `a1`, and `a3` simultaneously. -/
theorem origMix64_3child_r0col_kernel (δ : Lane) (hδ : δ ≠ 0) :
    let x := (rotl128 δ 32, rotl128 δ 65, δ, (0 : Lane))
    x ≠ (0, 0, 0, 0) ∧
    (origMix64 x).1 = 0 ∧ (origMix64 x).2.1 = 0 ∧ (origMix64 x).2.2.2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact hδ (congrArg (fun b => b.2.2.1) h)
  · simp [origMix64, rotl128_zero]
  · simp [origMix64, rotl128_zero]
  · simp [origMix64, rotl128_zero]

end SlincsVNext.Mix64Prime

open SlincsVNext.Mix64Prime
#print axioms mix64Prime_rotations_byte_aligned
#print axioms invMix64Prime_mix64Prime
#print axioms mix64Prime_invMix64Prime
#print axioms mix64Prime_bijective
#print axioms mix64Prime_xor
#print axioms evalPoly_odd_eq_zero
#print axioms mix64Prime_1child_each_lane_zero_kernel
#print axioms mix64Prime_2child_r0col_zero_kernel
#print axioms mix64Prime_2child_r0diag_zero_kernel
#print axioms mix64Prime_1child_144_160_zero_kernel
#print axioms bijection_4child_r0col_cancel
#print axioms mix64Prime_4child_r0col_cancel
#print axioms origMix64_1child_lane1_silent
#print axioms origMix64_3child_r0col_kernel
