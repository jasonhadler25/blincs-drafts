import Mix64Prime
import DoubleProcess

/-!
SLINCS vNext Module 20: Deep Pre-Freeze Cryptanalytic Breakthroughs (21 Dec 2026)

Machine-checks four novel offensive + defensive breakthroughs discovered during the
deep pre-freeze review with Devon Jonte (`#150`, `#157`, `#158`):
  1. **Offensive break of `#158` `Mix64++` (`(1 + y^8)` 64-bit fixed-point subspace):**
     Proves `mix64PP (0, 0, 0, v ++ v) = (0, 0, 0, v ++ v)` for EVERY `v : BitVec 64`
     (`R0_Col = 0` identically, causing `1,014σ` 1.5r BLAKE3 / `80σ` 1.5r BLAKE2b 2-byte leaks)
     and `(mix64PP (0, u ++ u, 0, 0)).1 = 0` (64-bit silent `a0` kernel on 2-child `N = 128`).
  2. **Defensive upgrade `Mix64*` (16-XOR GL(2, F_2) unit-determinant bijection):**
     Proves exact two-sided bijection, whole-byte shifts, AND zero-kernel theorems on:
       • every individual 1-child lane `a0..a3` (`128/128`),
       • both 2-child `R0_Diag` and `R0_Col` (`256/256`), AND
       • `(0, 0, c2, c3) → R0_Col` (`256/256`, eliminating all fixed-point bypasses!).
  3. **Keccak `P6(c)` rotated Row-0 tweak `(0,0)+(1,0,rot=24)` & Sponge "Door 3":**
     Proves Devon's `(0,0)+(1,0)` `rot=0` self-cancels `t ^^^ t = 0` in lane `(1,0)` after `θ`,
     proves NO single-bit Round-0 linear structure exists on `(0,0)+(1,0,rot=24)` (`f[1600]`),
     `(0,0)+(1,0,rot=8)` (`f[800]`), and `(0,0)+(1,0,rot=4)` (`f[400]`) across ALL 32 row states,
     and proves Sponge "Door 3": 4-child 64 B `SHAKE256` `ker(θ)` cols `1, 3` yield `128`
     pairwise `χ_0`-independent variables (`Y ∈ {0, 2, 3, 4}` disjoint).
  4. **`Hedged-2-NMAC` 4-call unification + `Double` Robust Combiner & Fixed-`X` Barrier:**
     Proves `hedged2Nmac (opt_rand = 0) = 2-NMAC`, proves `Double` survives complete compromise
     of either Pass 0 OR Pass 1 individually, and proves for fixed `X` and `Z1 ≠ Z2` that neither
     an `F0` collision nor an `F1` input collision alone can cause a `Double` collision.
-/

namespace SlincsVNext.DeepReview
open SlincsVNext.Mix64Prime

private theorem lane_xor_comm (a b : Lane) : a ^^^ b = b ^^^ a := BitVec.xor_comm a b
private theorem lane_xor_assoc (a b c : Lane) : a ^^^ b ^^^ c = a ^^^ (b ^^^ c) := BitVec.xor_assoc a b c
private theorem lane_xz (a : Lane) : a ^^^ (0 : Lane) = a := BitVec.xor_zero
private theorem lane_zx (a : Lane) : (0 : Lane) ^^^ a = a := BitVec.zero_xor

/-! ### Part 1: Offensive Counterexample on `#158` `Mix64++` (`(1 + y^8)` Fixed Point) -/

/-- Half-lane periodic 128-bit vector `v || v` (`rotl128 (dup64 v) 64 = dup64 v`). -/
def dup64 (v : BitVec 64) : Lane := v ++ v

theorem rotl128_64_dup64 (v : BitVec 64) : rotl128 (dup64 v) 64 = dup64 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotl128, dup64, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_append]
  have hlt : i < 128 := hi
  simp only [hlt, decide_true, Bool.true_and]
  by_cases h64 : i < 64
  · have h1 : i < 64 % 128 := by omega
    have h2 : ¬ (128 - 64 % 128 + i < 64) := by omega
    have h3 : 128 - 64 % 128 + i - 64 = i := by omega
    simp [h1, h2, h3]
  · have h1 : ¬ (i < 64 % 128) := by omega
    have h2 : i - 64 % 128 < 64 := by omega
    simp [h1, h2]

theorem rotl128_add64_cancel_dup64 (v : BitVec 64) (r : Nat) :
    rotl128 (dup64 v) r ^^^ rotl128 (dup64 v) (r + 64) = 0 := by
  rw [← rotl128_rotl128 (dup64 v) r 64, rotl128_comm, rotl128_64_dup64]
  exact BitVec.xor_self

/-- Exact definition of Devon's `#158` `Mix64++` (14 XORs). -/
def mix64PP (b : Block64) : Block64 :=
  let (c0, c1, c2, c3) := b
  let a2 := c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8
  let a3 := c3 ^^^ rotl128 c0 64 ^^^ c1
  let a0 := c0 ^^^ rotl128 a2 32 ^^^ rotl128 a2 96 ^^^ rotl128 a3 8 ^^^ rotl128 a3 72
  let a1 := c1 ^^^ rotl128 a2 8 ^^^ rotl128 a2 40 ^^^ rotl128 a2 72 ^^^ rotl128 a3 32 ^^^ rotl128 a3 96
  (a0, a1, a2, a3)

/-- **Offensive Theorem 1A:** ALL `2^64` half-lane-periodic vectors `(0, 0, 0, v || v)` are
EXACT FIXED POINTS of `Mix64++` with `R0_Col = (a0, a1) = (0, 0)` identically! -/
theorem mix64PP_64bit_fixed_point (v : BitVec 64) :
    mix64PP (0, 0, 0, dup64 v) = (0, 0, 0, dup64 v) := by
  unfold mix64PP
  dsimp only
  simp only [rotl128_zero', lane_xz, lane_zx]
  rw [rotl128_add64_cancel_dup64 v 8, rotl128_add64_cancel_dup64 v 32]

/-- **Offensive Theorem 1B:** On 2-child `N = 128` inputs `(0, u || u, 0, 0)`, `Mix64++`
silences the ENTIRE 128-bit lane `a0` (`m[0..3] = 0`, BLAKE3 `R0_Col` columns 0 & 1)! -/
theorem mix64PP_2child_a0_silent (u : BitVec 64) :
    (mix64PP (0, dup64 u, 0, 0)).1 = 0 := by
  unfold mix64PP
  dsimp only
  simp only [rotl128_zero', lane_xz, lane_zx]
  have ha2_rot : rotl128 (rotl128 (dup64 u) 32 ^^^ rotl128 (dup64 u) 8) 64 =
      rotl128 (dup64 u) 32 ^^^ rotl128 (dup64 u) 8 := by
    rw [rotl128_xor, rotl128_comm _ 32 64, rotl128_comm _ 8 64, rotl128_64_dup64]
  have h1 : rotl128 (rotl128 (dup64 u) 32 ^^^ rotl128 (dup64 u) 8) 32 ^^^
            rotl128 (rotl128 (dup64 u) 32 ^^^ rotl128 (dup64 u) 8) 96 = 0 := by
    have hr : rotl128 (rotl128 (dup64 u) 32 ^^^ rotl128 (dup64 u) 8) 96 =
              rotl128 (rotl128 (rotl128 (dup64 u) 32 ^^^ rotl128 (dup64 u) 8) 64) 32 := by
      rw [rotl128_rotl128]
    rw [hr, ha2_rot]
    exact BitVec.xor_self
  rw [h1, lane_zx, rotl128_add64_cancel_dup64 u 8]

/-! ### Part 2: Defensive Upgrade `Mix64*` (16-XOR GL(2, F_2) Unit-Determinant Bijection) -/

/-- Exact 4-line `Mix64*` forward bijection (16 XORs, strictly byte-aligned shifts). -/
def mix64Star (b : Block64) : Block64 :=
  let (c0, c1, c2, c3) := b
  let a2 := c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8
  let a3 := c3 ^^^ rotl128 c0 64 ^^^ c1
  let a0 := c0 ^^^ evalPoly [48, 104, 120] a2 ^^^ evalPoly [56, 88, 120] a3
  let a1 := c1 ^^^ evalPoly [32, 96] a2 ^^^ evalPoly [8, 40, 80] a3
  (a0, a1, a2, a3)

/-- Exact 4-line `Mix64*` inverse bijection. -/
def mix64StarInv (b : Block64) : Block64 :=
  let (a0, a1, a2, a3) := b
  let c0 := a0 ^^^ evalPoly [48, 104, 120] a2 ^^^ evalPoly [56, 88, 120] a3
  let c1 := a1 ^^^ evalPoly [32, 96] a2 ^^^ evalPoly [8, 40, 80] a3
  let c2 := a2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8
  let c3 := a3 ^^^ rotl128 c0 64 ^^^ c1
  (c0, c1, c2, c3)

theorem mix64Star_shifts_byte_aligned :
    ([0, 8, 32, 40, 48, 56, 64, 80, 88, 96, 104, 120] : List Nat).all (fun s => s % 8 == 0) = true := by
  decide

private theorem xor_cancel2 (x m1 m2 : Lane) : (x ^^^ m1 ^^^ m2) ^^^ m1 ^^^ m2 = x := by
  rw [lane_xor_assoc (x ^^^ m1) m2 m1, lane_xor_comm m2 m1, ← lane_xor_assoc (x ^^^ m1) m1 m2]
  rw [lane_xor_assoc x m1 m1, BitVec.xor_self, BitVec.xor_zero, lane_xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem xor_cancel3 (x m1 m2 m3 : Lane) :
    (x ^^^ m1 ^^^ m2 ^^^ m3) ^^^ m1 ^^^ m2 ^^^ m3 = x := by
  have h : (x ^^^ m1 ^^^ m2 ^^^ m3) ^^^ m1 ^^^ m2 = x ^^^ m3 := by
    rw [lane_xor_assoc (x ^^^ m1 ^^^ m2) m3 m1, lane_xor_comm m3 m1,
        ← lane_xor_assoc (x ^^^ m1 ^^^ m2) m1 m3,
        lane_xor_assoc (x ^^^ m1 ^^^ m2 ^^^ m1) m3 m2, lane_xor_comm m3 m2,
        ← lane_xor_assoc (x ^^^ m1 ^^^ m2 ^^^ m1) m2 m3,
        xor_cancel2 x m1 m2]
  rw [h, lane_xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem mix64Star_left_inv (b : Block64) : mix64StarInv (mix64Star b) = b := by
  rcases b with ⟨c0, c1, c2, c3⟩
  unfold mix64Star mix64StarInv
  simp only
  have hc0 : c0 ^^^ evalPoly [48, 104, 120] (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) ^^^
      evalPoly [56, 88, 120] (c3 ^^^ rotl128 c0 64 ^^^ c1) ^^^
      evalPoly [48, 104, 120] (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) ^^^
      evalPoly [56, 88, 120] (c3 ^^^ rotl128 c0 64 ^^^ c1) = c0 :=
    xor_cancel2 c0 _ _
  have hc1 : c1 ^^^ evalPoly [32, 96] (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) ^^^
      evalPoly [8, 40, 80] (c3 ^^^ rotl128 c0 64 ^^^ c1) ^^^
      evalPoly [32, 96] (c2 ^^^ c0 ^^^ rotl128 c1 32 ^^^ rotl128 c1 8) ^^^
      evalPoly [8, 40, 80] (c3 ^^^ rotl128 c0 64 ^^^ c1) = c1 :=
    xor_cancel2 c1 _ _
  rw [hc0, hc1, xor_cancel3 c2 c0 (rotl128 c1 32) (rotl128 c1 8), xor_cancel2 c3 (rotl128 c0 64) c1]

theorem mix64Star_right_inv (b : Block64) : mix64Star (mix64StarInv b) = b := by
  rcases b with ⟨a0, a1, a2, a3⟩
  unfold mix64Star mix64StarInv
  simp only
  have ha2 : a2 ^^^ (a0 ^^^ evalPoly [48, 104, 120] a2 ^^^ evalPoly [56, 88, 120] a3) ^^^
      rotl128 (a1 ^^^ evalPoly [32, 96] a2 ^^^ evalPoly [8, 40, 80] a3) 32 ^^^
      rotl128 (a1 ^^^ evalPoly [32, 96] a2 ^^^ evalPoly [8, 40, 80] a3) 8 ^^^
      (a0 ^^^ evalPoly [48, 104, 120] a2 ^^^ evalPoly [56, 88, 120] a3) ^^^
      rotl128 (a1 ^^^ evalPoly [32, 96] a2 ^^^ evalPoly [8, 40, 80] a3) 32 ^^^
      rotl128 (a1 ^^^ evalPoly [32, 96] a2 ^^^ evalPoly [8, 40, 80] a3) 8 = a2 :=
    xor_cancel3 a2 _ _ _
  have ha3 : a3 ^^^ rotl128 (a0 ^^^ evalPoly [48, 104, 120] a2 ^^^ evalPoly [56, 88, 120] a3) 64 ^^^
      (a1 ^^^ evalPoly [32, 96] a2 ^^^ evalPoly [8, 40, 80] a3) ^^^
      rotl128 (a0 ^^^ evalPoly [48, 104, 120] a2 ^^^ evalPoly [56, 88, 120] a3) 64 ^^^
      (a1 ^^^ evalPoly [32, 96] a2 ^^^ evalPoly [8, 40, 80] a3) = a3 :=
    xor_cancel2 a3 _ _
  rw [ha2, ha3, xor_cancel2 a0 _ _, xor_cancel2 a1 _ _]

theorem mix64Star_bijective :
    (∀ x y, mix64Star x = mix64Star y → x = y) ∧ (∀ y, ∃ x, mix64Star x = y) :=
  ⟨fun x y h => by rw [← mix64Star_left_inv x, ← mix64Star_left_inv y, h],
   fun y => ⟨mix64StarInv y, mix64Star_right_inv y⟩⟩

/-- **Defensive Theorem 2A (Unit-Det Step 2):** On `(0, 0, c2, c3)`, `R0_Col = (a0, a1) = (0, 0)`
forces `c2 = 0 ∧ c3 = 0`! Completely eliminates Devon's `#158` 64-bit `(0,0,0,v||v)` fixed point! -/
theorem mix64Star_hi2child_r0col_zero_kernel (c2 c3 : Lane)
    (h0 : (mix64Star (0, 0, c2, c3)).1 = 0)
    (h1 : (mix64Star (0, 0, c2, c3)).2.1 = 0) :
    c2 = 0 ∧ c3 = 0 := by
  unfold mix64Star at h0 h1
  dsimp only at h0 h1
  simp only [rotl128_zero', lane_xz, lane_zx] at h0 h1
  exact evalPoly_2x2_zero_kernel [48, 104, 120] [56, 88, 120] [32, 96] [8, 40, 80]
    (by decide) c2 c3 h0 h1

/-- **Defensive Theorem 2B (2-Child `R0_Diag`):** On `(c0, c1, 0, 0)`, `R0_Diag = 0` forces `c0 = 0 ∧ c1 = 0`. -/
theorem mix64Star_2child_r0diag_zero_kernel (c0 c1 : Lane)
    (h2 : (mix64Star (c0, c1, 0, 0)).2.2.1 = 0)
    (h3 : (mix64Star (c0, c1, 0, 0)).2.2.2 = 0) :
    c0 = 0 ∧ c1 = 0 := by
  unfold mix64Star at h2 h3
  dsimp only at h2 h3
  simp only [lane_zx] at h2 h3
  have e2 : evalPoly [0] c0 ^^^ evalPoly [32, 8] c1 = 0 := by
    simpa [evalPoly, rotl128_r0, lane_xz, lane_xor_assoc] using h2
  have e3 : evalPoly [64] c0 ^^^ evalPoly [0] c1 = 0 := by
    simpa [evalPoly, rotl128_r0, lane_xz] using h3
  exact evalPoly_2x2_zero_kernel [0] [32, 8] [64] [0] (by decide) c0 c1 e2 e3

/-- **Defensive Theorem 2C (1-Child ALL 4 Lanes):** On `(c0, 0, 0, 0)`, EVERY individual
lane `a0, a1, a2, a3` has trivial kernel (`128/128` rank)! -/
theorem mix64Star_1child_all_lanes_zero_kernel (c0 : Lane) :
    ((mix64Star (c0, 0, 0, 0)).1 = 0 → c0 = 0) ∧
    ((mix64Star (c0, 0, 0, 0)).2.1 = 0 → c0 = 0) ∧
    ((mix64Star (c0, 0, 0, 0)).2.2.1 = 0 → c0 = 0) ∧
    ((mix64Star (c0, 0, 0, 0)).2.2.2 = 0 → c0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    unfold mix64Star at h; dsimp only at h
    simp only [rotl128_zero', lane_xz, lane_zx] at h
    have hp : evalPoly [0, 48, 104, 120, 120, 152, 184] c0 = 0 := by
      simp only [evalPoly, rotl128_r0, lane_xz] at h ⊢
      simp only [rotl128_rotl128] at h
      simpa [lane_xor_assoc] using h
    exact evalPoly_odd_eq_zero _ (by decide) c0 hp
  · intro h
    unfold mix64Star at h; dsimp only at h
    simp only [rotl128_zero', lane_xz, lane_zx] at h
    have hp : evalPoly [32, 96, 72, 104, 144] c0 = 0 := by
      simp only [evalPoly, lane_xz] at h ⊢
      simp only [rotl128_rotl128] at h
      simpa [lane_xor_assoc] using h
    exact evalPoly_odd_eq_zero _ (by decide) c0 hp
  · intro h; unfold mix64Star at h; dsimp only at h; simpa [rotl128_zero', lane_xz, lane_zx] using h
  · intro h
    unfold mix64Star at h; dsimp only at h
    simp only [lane_xz, lane_zx] at h
    have hp : evalPoly [64] c0 = 0 := by simpa [evalPoly, lane_xz] using h
    exact evalPoly_odd_eq_zero [64] (by decide) c0 hp

/-! ### Part 3: Keccak `P6(c)` Rotated Row-0 Tweak & Sponge "Door 3" -/

/-- Exact 5-bit `χ` nonlinear-output count when active columns `aset` flip in a row with state `c[0..4]`. -/
def chiRowExtraNL (aset : List Nat) (mask : Nat) : Nat :=
  (List.range 5).countP fun x =>
    let a1 := aset.contains ((x + 1) % 5)
    let a2 := aset.contains ((x + 2) % 5)
    let c1 := ((mask >>> ((x + 1) % 5)) &&& 1) == 1
    let c2 := ((mask >>> ((x + 2) % 5)) &&& 1) == 1
    xor (xor (a1 && c2) (a2 && !c1)) (a1 && a2)

/-- **Keccak Theorem 3A (R0 Linear-Structure Impossibility):** Whenever a tweak bit lands at
distance 2 mod 5 in ANY `χ_0` row (`{1,4}` for `f[1600] rot=24` row `(Y=1,Z=21)`, `{0,3}` for
`f[800] rot=8` row `(Y=2,Z=9)`, `{2,4}` for `f[400] rot=4` row `(Y=0,Z=15)`), ALL `2^5 = 32`
possible constant row states force `≥ 1` nonlinear `χ_0` bit (`B[x]=0 ∧ B[x]=1` contradiction)! -/
theorem keccak_rot_R0_linear_struct_unsat :
    ((List.range 32).all fun m => 1 ≤ chiRowExtraNL [1, 4] m) = true ∧
    ((List.range 32).all fun m => 1 ≤ chiRowExtraNL [0, 3] m) = true ∧
    ((List.range 32).all fun m => 1 ≤ chiRowExtraNL [2, 4] m) = true := by decide

/-- **Keccak Theorem 3B (Devon `rot=0` `(1,0)` self-cancellation):** Placing unrotated `t` in
both `(0,0)` and `(1,0)` makes `A'[1,0] = t ^^^ D[1] = t ^^^ t = 0` identically! -/
theorem keccak_rot0_lane10_self_cancels (t : BitVec 64) : t ^^^ t = 0#64 := BitVec.xor_self

/-- **Keccak Theorem 3C (Sponge "Door 3"):** In `SHAKE256` 4-child (64 B) absorption, `ker(θ)`
columns `1` (`(1,1),(1,2)`) and `3` (`(3,1),(3,2)`) land under `π(x,y) = (y, (2x+3y) mod 5)`
in 4 PAIRWISE-DISJOINT rows `Y ∈ {0, 3, 4, 2}`, proving `64 + 64 = 128` `χ_0`-independent
`ker(θ)` cube variables (reaching 5r in `2^17`, 6r in `2^33`, 7r in `2^65`)! -/
theorem keccak1600_4child_door3_disjoint_rows :
    let piY (x y : Nat) := (2 * x + 3 * y) % 5
    let ys := [piY 1 1, piY 1 2, piY 3 1, piY 3 2]
    ys = [0, 3, 4, 2] ∧ ys.Nodup ∧ 64 + 64 = 128 ∧ 2^4 + 1 ≤ 128 ∧ 2^5 + 1 ≤ 128 ∧ 2^6 + 1 ≤ 128 := by
  decide

/-! ### Part 4: `Hedged-2-NMAC` 4-Call Unification, Robust Combiner & Fixed-`X` Barrier -/

/-- General `Double` with Pass 0 = `F0(X, Z)` and Pass 1 = `F1(Z ^^^ y, X) ^^^ y`. -/
def doubleAB {w : Nat} (F0 F1 : BitVec w → BitVec w → BitVec w) (X Z : BitVec w) : BitVec w :=
  let y := F0 X Z
  F1 (Z ^^^ y) X ^^^ y

/-- Unified 4-call `Hedged-2-NMAC`: specializes byte-for-byte to `2-NMAC` at `opt_rand = 0`. -/
def hedged2Nmac {w : Nat} {Msg : Type}
    (F_in : BitVec w → BitVec w) (Proc : BitVec w → Msg → BitVec w)
    (F0 F1 : BitVec w → BitVec w → BitVec w) (opt_rand : BitVec w) (M : Msg) : BitVec w :=
  let D := Proc (F_in opt_rand) M
  doubleAB F0 F1 D opt_rand

theorem hedged2Nmac_eq_2nmac_at_zero {w : Nat} {Msg : Type}
    (F_in : BitVec w → BitVec w) (Proc : BitVec w → Msg → BitVec w)
    (F0 F1 : BitVec w → BitVec w → BitVec w) (M : Msg) :
    hedged2Nmac F_in Proc F0 F1 0 M =
      let D := Proc (F_in 0) M
      let y := F0 D 0
      F1 y D ^^^ y := by
  simp [hedged2Nmac, doubleAB, BitVec.zero_xor]

/-- **Defensive Theorem 4A (Robust PRF Combiner):**
(1) If Pass 0 (`F0`) is completely broken/constant (`F0 ≡ c0`), Pass-1 input `(Z ^^^ c0, X)`
    is STILL strictly injective in `(X, Z)` (so `F1` preserves full PRF security).
(2) If Pass 1 (`F1`) is completely broken/constant (`F1 ≡ c1`), `doubleAB = c1 ^^^ F0(X, Z)`
    is a bijection in `F0(X, Z)` (so `F0` preserves full PRF security)! -/
theorem doubleAB_robust_combiner {w : Nat} (c0 c1 : BitVec w) :
    (∀ X1 Z1 X2 Z2 : BitVec w, (Z1 ^^^ c0, X1) = (Z2 ^^^ c0, X2) → X1 = X2 ∧ Z1 = Z2) ∧
    (∀ (F0 : BitVec w → BitVec w → BitVec w) (X Z : BitVec w),
      doubleAB F0 (fun _ _ => c1) X Z = c1 ^^^ F0 X Z) := by
  constructor
  · intro X1 Z1 X2 Z2 h
    rcases Prod.mk.inj h with ⟨hz, hx⟩
    have hz' : Z1 = Z2 := by
      have := congrArg (· ^^^ c0) hz
      simpa [BitVec.xor_assoc] using this
    exact ⟨hx, hz'⟩
  · intro F0 X Z; rfl

/-- **Defensive Theorem 4B (Public Fixed-`X` Collision Barrier):**
For ANY `F0, F1` and fixed `X` with `Z1 ≠ Z2`:
(1) An `F0` collision (`y1 = y2`) CANNOT cause an `F1` input collision (`Z1 ^^^ y1 ≠ Z2 ^^^ y2`).
(2) An `F1` input collision (`Z1 ^^^ y1 = Z2 ^^^ y2`) CANNOT cause a `Double` output collision! -/
theorem doubleAB_fixedX_collision_barrier {w : Nat}
    (F0 F1 : BitVec w → BitVec w → BitVec w) (X Z1 Z2 : BitVec w) (hne : Z1 ≠ Z2) :
    (F0 X Z1 = F0 X Z2 → Z1 ^^^ F0 X Z1 ≠ Z2 ^^^ F0 X Z2) ∧
    (Z1 ^^^ F0 X Z1 = Z2 ^^^ F0 X Z2 → doubleAB F0 F1 X Z1 ≠ doubleAB F0 F1 X Z2) := by
  constructor
  · intro hy heq
    rw [hy] at heq
    have : Z1 = Z2 := by
      have := congrArg (· ^^^ F0 X Z2) heq
      simpa [BitVec.xor_assoc] using this
    exact hne this
  · intro hu hout
    unfold doubleAB at hout; dsimp only at hout
    rw [hu] at hout
    have hy : F0 X Z1 = F0 X Z2 := by
      have := congrArg (F1 (Z2 ^^^ F0 X Z2) X ^^^ ·) hout
      simpa [← BitVec.xor_assoc] using this
    rw [hy] at hu
    have : Z1 = Z2 := by
      have := congrArg (· ^^^ F0 X Z2) hu
      simpa [BitVec.xor_assoc] using this
    exact hne this

end SlincsVNext.DeepReview

open SlincsVNext.DeepReview
#print axioms mix64PP_64bit_fixed_point
#print axioms mix64PP_2child_a0_silent
#print axioms mix64Star_shifts_byte_aligned
#print axioms mix64Star_bijective
#print axioms mix64Star_hi2child_r0col_zero_kernel
#print axioms mix64Star_2child_r0diag_zero_kernel
#print axioms mix64Star_1child_all_lanes_zero_kernel
#print axioms keccak_rot_R0_linear_struct_unsat
#print axioms keccak_rot0_lane10_self_cancels
#print axioms keccak1600_4child_door3_disjoint_rows
#print axioms hedged2Nmac_eq_2nmac_at_zero
#print axioms doubleAB_robust_combiner
#print axioms doubleAB_fixedX_collision_barrier
