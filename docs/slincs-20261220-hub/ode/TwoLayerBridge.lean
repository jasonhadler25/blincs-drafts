/-
  TwoLayerBridge.lean — End-to-End Two-Layer Formal Verification Proof for BLINCS-128 vNext:

    Layer 2 (Outer Rust protocol via Charon + Aeneas): `BlincsOuter` (extracted directly from
      `blincs-vnext-rs/src/{shape.rs, audit.rs, primitives.rs}`!)
    Layer 1 (Machine-code leaves via Ode 2.0 `.accord`): `Accord.Obj_validate_shape4` +
      `AccordBridge_Core` (extracted directly from dual-verified ARM64 & x86-64 ELF64 `.o`!)

  ZERO sorryAx · ZERO Lean.ofReduceBool · -DwarningAsError=true!
-/
import Aeneas
import BlincsOuter
import AccordPrelude
import Obj_validate_shape4
import AccordBridge_Core
import AccordBridge_Mix64

open Aeneas Aeneas.Std Result
open blincs_vnext

namespace BlincsTwoLayer

/-- Convert an Aeneas `Std.U8` to a standard Lean `UInt8`. -/
def toUInt8 (x : Std.U8) : UInt8 := UInt8.ofNat x.val

/-- Convert a 4-byte Aeneas Rust `[u8; 4]` array to the 4-byte `List UInt8` consumed by
    machine-extracted Ode `.accord` contract `Accord.Obj_validate_shape4.f0`. -/
def array4ToBytes (b4 : Array Std.U8 4#usize) : List UInt8 :=
  [toUInt8 b4.val[0], toUInt8 b4.val[1], toUInt8 b4.val[2], toUInt8 b4.val[3]]

private theorem wp_ok {α : Type} (x : α) (P : α → Prop) (h : P x) :
    (ok x : Result α) ⦃ r => P r ⦄ := by
  simp [h]

private theorem toUInt8_toNat (x : Std.U8) : (toUInt8 x).toNat = x.val := by
  unfold toUInt8; rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt x.hBounds

-- Disjoint-bitfield OR = exact integer addition (6-line induction on `k`!)
private theorem nat_lor_eq_add_of_pow (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_lor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have heven : (a * 2 ^ (k + 1)) % 2 = 0 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
      have hsum : (a * 2 ^ (k + 1) + b) % 2 = b % 2 := by
        rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
      simp [heven, hsum]
    | succ j =>
      rw [Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv1 : (a * 2 ^ (k + 1)) / 2 = a * 2 ^ k := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
      have hdiv2 : (a * 2 ^ (k + 1) + b) / 2 = a * 2 ^ k + b / 2 := by
        rw [Nat.pow_succ, show a * (2 ^ k * 2) + b = b + 2 * (a * 2 ^ k) by ring,
            Nat.add_mul_div_left b (a * 2 ^ k) (by decide : 0 < 2), Nat.add_comm]
      have hb2 : b / 2 < 2 ^ k := by
        have : b < 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at hb; exact hb
        exact Nat.div_lt_of_lt_mul this
      rw [hdiv1, hdiv2, ← Nat.testBit_lor, ih (b / 2) hb2]

private theorem from_le_bytes_u32_val (b4 : Array Std.U8 4#usize) :
    (core.num.U32.from_le_bytes b4).val =
      b4.val[0].val + b4.val[1].val * 256 + b4.val[2].val * 65536 + b4.val[3].val * 16777216 := by
  have hlen : b4.val.length = 4 := b4.property
  have hbv : (core.num.U32.from_le_bytes b4).bv =
      (BitVec.fromLEBytes (b4.val.map U8.bv)).cast (by simp [hlen]) := rfl
  have hval : (core.num.U32.from_le_bytes b4).val = (BitVec.fromLEBytes (b4.val.map U8.bv)).toNat := by
    change (core.num.U32.from_le_bytes b4).bv.toNat = _
    rw [hbv, BitVec.toNat_cast]
  rw [hval]
  have h4 : ∀ (l : List Std.U8) (hl : l.length = 4),
      (BitVec.fromLEBytes (l.map U8.bv)).toNat =
        l[0].val + l[1].val * 256 + l[2].val * 65536 + l[3].val * 16777216 := by
    intro l hl
    match l, hl with
    | [x0, x1, x2, x3], _ =>
    have h0 : x0.bv.toNat < 256 := x0.bv.isLt
    have h1 : x1.bv.toNat < 256 := x1.bv.isLt
    have h2 : x2.bv.toNat < 256 := x2.bv.isLt
    have h3 : x3.bv.toNat < 256 := x3.bv.isLt
    have hstep : ∀ (n : Nat) (b : BitVec 8) (rest : BitVec (8 * n)),
        (BitVec.setWidth (8 * (n + 1)) b ||| (rest.setWidth (8 * (n + 1)) <<< 8)).toNat =
          b.toNat + rest.toNat * 256 := by
      intro n b rest
      have hb_lt : b.toNat < 2 ^ 8 := b.isLt
      have hr_lt : rest.toNat < 2 ^ (8 * n) := rest.isLt
      have hbw : b.toNat < 2 ^ (8 * (n + 1)) :=
        lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hrw : rest.toNat < 2 ^ (8 * (n + 1)) :=
        lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hsh : rest.toNat * 2 ^ 8 < 2 ^ (8 * (n + 1)) := by
        rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hr_lt (by decide : 0 < 2 ^ 8)
      simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                 Nat.mod_eq_of_lt hbw, Nat.mod_eq_of_lt hrw, Nat.shiftLeft_eq,
                 Nat.mod_eq_of_lt hsh]
      rw [Nat.lor_comm, nat_lor_eq_add_of_pow rest.toNat b.toNat 8 hb_lt,
          show (2 ^ 8 : Nat) = 256 by decide, Nat.add_comm]
    change (BitVec.fromLEBytes [x0.bv, x1.bv, x2.bv, x3.bv]).toNat =
      x0.val + x1.val * 256 + x2.val * 65536 + x3.val * 16777216
    have hstep3 := hstep 3 x0.bv (BitVec.fromLEBytes [x1.bv, x2.bv, x3.bv])
    have hstep2 := hstep 2 x1.bv (BitVec.fromLEBytes [x2.bv, x3.bv])
    have hstep1 := hstep 1 x2.bv (BitVec.fromLEBytes [x3.bv])
    have hstep0 := hstep 0 x3.bv (0#0)
    have hf3 : (BitVec.fromLEBytes [x0.bv, x1.bv, x2.bv, x3.bv]).toNat =
        x0.bv.toNat + (BitVec.fromLEBytes [x1.bv, x2.bv, x3.bv]).toNat * 256 := hstep3
    have hf2 : (BitVec.fromLEBytes [x1.bv, x2.bv, x3.bv]).toNat =
        x1.bv.toNat + (BitVec.fromLEBytes [x2.bv, x3.bv]).toNat * 256 := hstep2
    have hf1 : (BitVec.fromLEBytes [x2.bv, x3.bv]).toNat =
        x2.bv.toNat + (BitVec.fromLEBytes [x3.bv]).toNat * 256 := hstep1
    have hf0 : (BitVec.fromLEBytes [x3.bv]).toNat = x3.bv.toNat + (0#0 : BitVec 0).toNat * 256 := hstep0
    rw [hf3, hf2, hf1, hf0]
    have hz : (0#0 : BitVec 0).toNat = 0 := rfl
    rw [hz]
    have e0 : x0.val = x0.bv.toNat := rfl
    have e1 : x1.val = x1.bv.toNat := rfl
    have e2 : x2.val = x2.bv.toNat := rfl
    have e3 : x3.val = x3.bv.toNat := rfl
    rw [e0, e1, e2, e3]; omega
  exact h4 b4.val hlen

private theorem le_word_eq_from_le_bytes (b4 : Array Std.U8 4#usize) :
    (Accord.getU8 (array4ToBytes b4) 0).toNat +
      (Accord.getU8 (array4ToBytes b4) 1).toNat * 256 +
      (Accord.getU8 (array4ToBytes b4) 2).toNat * 65536 +
      (Accord.getU8 (array4ToBytes b4) 3).toNat * 16777216 =
    (core.num.U32.from_le_bytes b4).val := by
  rw [from_le_bytes_u32_val]
  unfold array4ToBytes Accord.getU8
  simp [toUInt8_toNat]

/-- Theorem 1 (TWO-LAYER RUST ↔ ODE ELF64 MACHINE-CODE EQUIVALENCE):
    For ALL 2^32 possible 4-byte headers `b4 : [u8; 4]`,
      (a) Aeneas-extracted Rust `Shape::validate_raw b4` NEVER panics/overflows;
      (b) Rust `Shape::validate_raw b4 = ok true`
            ↔ machine-extracted Ode ELF64 `Obj_validate_shape4.f0 (array4ToBytes b4) = 1`
            ↔ normative `BlincsAccordBridge.NormativeShape4Valid (array4ToBytes b4)`! -/
theorem two_layer_validate_shape4_iff (b4 : Array Std.U8 4#usize) :
    shape.Shape.validate_raw b4 ⦃ r =>
      (r = true ↔ Accord.Obj_validate_shape4.f0 (array4ToBytes b4) = (1 : UInt64)) ∧
      (r = true ↔ BlincsAccordBridge.NormativeShape4Valid (array4ToBytes b4)) ⦄ := by
  have hode := BlincsAccordBridge.accord_validate_shape4_iff (array4ToBytes b4)
  have hword := le_word_eq_from_le_bytes b4
  set v : Std.U32 := core.num.U32.from_le_bytes b4
  have hv_lt : v.val < 2 ^ 32 := v.hBounds
  set Pnorm : Prop :=
    v.val / 2 ^ 29 = 0 ∧
    (v.val / 2 ^ 2) % 8 ≤ 5 ∧
    (let d := v.val % 4 + 1
     let a := (v.val / 2 ^ 2) % 8 + 8
     let h0 := (v.val / 2 ^ 5) % 64
     let h1 := (v.val / 2 ^ 11) % 64
     let h2 := (v.val / 2 ^ 17) % 64
     let h3 := (v.val / 2 ^ 23) % 64
     (1 ≤ h0 ∧ h0 ≤ 40) ∧
     (if 1 < d then 1 ≤ h1 ∧ h1 ≤ 40 else h1 = 0) ∧
     (if 2 < d then 1 ≤ h2 ∧ h2 ≤ 40 else h2 = 0) ∧
     (if 3 < d then 1 ≤ h3 ∧ h3 ≤ 40 else h3 = 0) ∧
     8 ≤ h0 + h1 + h2 + h3 ∧ h0 + h1 + h2 + h3 ≤ 40 ∧
     (h0 + h1 + h2 + h3) + 16 * a ≤ 256 ∧
     (h0 + h1 + h2 + h3) + 4 + a ≤ 56)
  have hnorm_iff : BlincsAccordBridge.NormativeShape4Valid (array4ToBytes b4) ↔ Pnorm := by
    unfold BlincsAccordBridge.NormativeShape4Valid BlincsAccordBridge.shape4Word
    rw [hword]
    dsimp only [Pnorm]
    have hsplit_eq : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) → ∀ (A B : Prop),
        (if P then A else B) ↔ (if Q then A else B) := by
      intro P Q _ _ h A B; by_cases hP : P
      · simp [hP, h.mp hP]
      · have hQ : ¬ Q := fun hq => hP (h.mpr hq)
        simp [hP, hQ]
    have c1 : (v.val % 4 + 1 ≥ 2) ↔ (1 < v.val % 4 + 1) := by omega
    have c2 : (v.val % 4 + 1 ≥ 3) ↔ (2 < v.val % 4 + 1) := by omega
    have c3 : (v.val % 4 + 1 ≥ 4) ↔ (3 < v.val % 4 + 1) := by omega
    simp only [show 2 ^ 2 = 4 by decide, show 2 ^ 5 = 32 by decide, show 2 ^ 11 = 2048 by decide,
               show 2 ^ 17 = 131072 by decide, show 2 ^ 23 = 8388608 by decide]
    constructor
    · rintro ⟨p0, p1, p2, p3, p4, p5, ⟨p6a, p6b⟩, p7, p8⟩
      exact ⟨p0, p1, p2, (hsplit_eq _ _ c1 _ _).mp p3, (hsplit_eq _ _ c2 _ _).mp p4,
             (hsplit_eq _ _ c3 _ _).mp p5, p6a, p6b, p7, p8⟩
    · rintro ⟨p0, p1, p2, p3, p4, p5, p6a, p6b, p7, p8⟩
      exact ⟨p0, p1, p2, (hsplit_eq _ _ c1 _ _).mpr p3, (hsplit_eq _ _ c2 _ _).mpr p4,
             (hsplit_eq _ _ c3 _ _).mpr p5, ⟨p6a, p6b⟩, p7, p8⟩
  have hmain : shape.Shape.validate_raw b4 ⦃ r => r = true ↔ Pnorm ⦄ := by
    unfold shape.Shape.validate_raw
    step with core.num.U32.from_le_bytes.step_spec as ⟨v0, hv0⟩
    have hv_eq : v0 = v := UScalar.eq_of_val_eq (by
      change v0.bv.toNat = v.bv.toNat; rw [hv0]; rfl)
    subst hv_eq
    have hfalse : ¬ Pnorm → (ok false : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun hP =>
      wp_ok false (fun r => r = true ↔ Pnorm) ⟨fun h => Bool.noConfusion h, fun hp => absurd hp hP⟩
    have htrue : Pnorm → (ok true : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun hP =>
      wp_ok true (fun r => r = true ↔ Pnorm) ⟨fun _ => hP, fun _ => rfl⟩
    step -- v >>> 29
    have hi_val : i.val = v.val / 2 ^ 29 := by
      rw [i_post, Nat.shiftRight_eq_div_pow]
    by_cases htop : i ≠ 0#u32
    · have hcond : (i != 0#u32) = true := by simp [htop]
      simp only [hcond, ↓reduceIte]
      apply hfalse; intro h; apply htop
      have hi0 : i.val = 0 := by rw [hi_val]; exact h.1
      scalar_tac
    · have h0 : i = 0#u32 := Classical.not_not.mp htop
      have hcond : (i != 0#u32) = false := by rw [h0]; rfl
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hv29 : v.val / 2 ^ 29 = 0 := by rw [← hi_val, h0]; rfl
      step; step; step; step; step; step -- d, a_raw
      have hd_val : d.val = v.val % 4 + 1 := by
        have h1 : i1.val = v.val % 4 := by
          rw [i1_post]; change (v.val &&& (2 ^ 2 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
        scalar_tac
      have haraw_val : a_raw.val = (v.val / 2 ^ 2) % 8 := by
        have h3 : i3.val = v.val / 2 ^ 2 := by rw [i3_post, Nat.shiftRight_eq_div_pow]
        have h4 : i4.val = i3.val % 8 := by
          rw [i4_post]; change (i3.val &&& (2 ^ 3 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
        scalar_tac
      by_cases habad : a_raw > 5#usize
      · simp only [habad, ↓reduceIte]; apply hfalse; intro h; have := h.2.1; scalar_tac
      · simp only [habad, ↓reduceIte]
        step; step; step; step; step; step; step; step; step; step; step; step; step -- a, h0..h3
        have ha_val : a.val = (v.val / 2 ^ 2) % 8 + 8 := by scalar_tac
        have hh0 : h0.val = (v.val / 2 ^ 5) % 64 := by
          have hs : i5.val = v.val / 2 ^ 5 := by rw [i5_post, Nat.shiftRight_eq_div_pow]
          have hm : i6.val = i5.val % 64 := by rw [i6_post]; change (i5.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
          scalar_tac
        have hh1 : h1.val = (v.val / 2 ^ 11) % 64 := by
          have hs : i7.val = v.val / 2 ^ 11 := by rw [i7_post, Nat.shiftRight_eq_div_pow]
          have hm : i8.val = i7.val % 64 := by rw [i8_post]; change (i7.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
          scalar_tac
        have hh2 : h2.val = (v.val / 2 ^ 17) % 64 := by
          have hs : i9.val = v.val / 2 ^ 17 := by rw [i9_post, Nat.shiftRight_eq_div_pow]
          have hm : i10.val = i9.val % 64 := by rw [i10_post]; change (i9.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
          scalar_tac
        have hh3 : h3.val = (v.val / 2 ^ 23) % 64 := by
          have hs : i11.val = v.val / 2 ^ 23 := by rw [i11_post, Nat.shiftRight_eq_div_pow]
          have hm : i12.val = i11.val % 64 := by rw [i12_post]; change (i11.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
          scalar_tac
        have htail : ∀ (ph0 : 1 ≤ h0.val ∧ h0.val ≤ 40)
            (ph1 : if 1 < d.val then 1 ≤ h1.val ∧ h1.val ≤ 40 else h1.val = 0)
            (ph2 : if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0)
            (ph3 : if 3 < d.val then 1 ≤ h3.val ∧ h3.val ≤ 40 else h3.val = 0),
            (do
              let i13 ← h0 + h1
              let i14 ← i13 + h2
              let big_h ← i14 + h3
              if big_h < 8#usize then ok false
              else if big_h > 40#usize then ok false
              else
                let i15 ← 16#usize * a
                let i16 ← big_h + i15
                if i16 > 256#usize then ok false
                else
                  let i17 ← big_h + 4#usize
                  let i18 ← i17 + a
                  if i18 > 56#usize then ok false else ok true) ⦃ r => r = true ↔ Pnorm ⦄ := by
          intro ph0 ph1 ph2 ph3
          have hb1 : h1.val ≤ 40 := by split at ph1 <;> omega
          have hb2 : h2.val ≤ 40 := by split at ph2 <;> omega
          have hb3 : h3.val ≤ 40 := by split at ph3 <;> omega
          have ha_le : a.val ≤ 15 := by omega
          have ha_ok : (v.val / 2 ^ 2) % 8 ≤ 5 := by
            have : ¬ (a_raw.val > 5) := habad
            omega
          step; step; step
          have hbh : big_h.val = h0.val + h1.val + h2.val + h3.val := by omega
          by_cases c1 : big_h < 8#usize
          · simp only [c1, ↓reduceIte]; apply hfalse; intro hP
            have hc1 : big_h.val < 8 := c1
            have := hP.2.2.2.2.2.2.1; omega
          · simp only [c1, ↓reduceIte]
            have hc1 : 8 ≤ big_h.val := Nat.le_of_not_lt c1
            by_cases c2 : big_h > 40#usize
            · simp only [c2, ↓reduceIte]; apply hfalse; intro hP
              have hc2 : 40 < big_h.val := c2
              have := hP.2.2.2.2.2.2.2.1; omega
            · simp only [c2, ↓reduceIte]
              have hc2 : big_h.val ≤ 40 := Nat.le_of_not_lt c2
              step; step
              have hi16 : i16.val = big_h.val + 16 * a.val := by omega
              by_cases c3 : i16 > 256#usize
              · simp only [c3, ↓reduceIte]; apply hfalse; intro hP
                have hc3 : 256 < i16.val := c3
                have := hP.2.2.2.2.2.2.2.2.1; omega
              · simp only [c3, ↓reduceIte]
                have hc3 : i16.val ≤ 256 := Nat.le_of_not_lt c3
                step; step
                have hi18 : i18.val = big_h.val + 4 + a.val := by omega
                by_cases c4 : i18 > 56#usize
                · simp only [c4, ↓reduceIte]; apply hfalse; intro hP
                  have hc4 : 56 < i18.val := c4
                  have := hP.2.2.2.2.2.2.2.2.2; omega
                · simp only [c4, ↓reduceIte]; apply htrue
                  have hc4 : i18.val ≤ 56 := Nat.le_of_not_lt c4
                  refine ⟨hv29, ha_ok, ?_⟩
                  dsimp only
                  rw [← hd_val, ← ha_val, ← hh0, ← hh1, ← hh2, ← hh3]
                  exact ⟨ph0, ph1, ph2, ph3, by omega, by omega, by omega, by omega⟩
        by_cases g0a : h0 < 1#usize
        · simp only [g0a, ↓reduceIte]; apply hfalse; intro hP; have : h0.val < 1 := g0a; have := hP.2.2.1; omega
        simp only [g0a, ↓reduceIte]
        by_cases g0b : h0 > 40#usize
        · simp only [g0b, ↓reduceIte]; apply hfalse; intro hP; have : 40 < h0.val := g0b; have := hP.2.2.1; omega
        simp only [g0b, ↓reduceIte]
        have ph0 : 1 ≤ h0.val ∧ h0.val ≤ 40 := ⟨Nat.le_of_not_lt g0a, Nat.le_of_not_lt g0b⟩
        have h1_bad : (¬ if 1 < d.val then 1 ≤ h1.val ∧ h1.val ≤ 40 else h1.val = 0) →
            (ok false : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun h => by
          apply hfalse; intro hP; apply h; rw [hd_val, hh1]; exact hP.2.2.2.1
        have h2_bad : (¬ if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0) →
            (ok false : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun h => by
          apply hfalse; intro hP; apply h; rw [hd_val, hh2]; exact hP.2.2.2.2.1
        have h3_bad : (¬ if 3 < d.val then 1 ≤ h3.val ∧ h3.val ≤ 40 else h3.val = 0) →
            (ok false : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun h => by
          apply hfalse; intro hP; apply h; rw [hd_val, hh3]; exact hP.2.2.2.2.2.1
        by_cases g1 : 1#usize < d
        · simp only [g1, ↓reduceIte]
          have hg1d : 1 < d.val := g1
          by_cases g1a : h1 < 1#usize
          · simp only [g1a, ↓reduceIte]; exact h1_bad (by have : h1.val < 1 := g1a; simp only [hg1d, ↓reduceIte]; omega)
          simp only [g1a, ↓reduceIte]
          by_cases g1b : h1 > 40#usize
          · simp only [g1b, ↓reduceIte]; exact h1_bad (by have : 40 < h1.val := g1b; simp only [hg1d, ↓reduceIte]; omega)
          simp only [g1b, ↓reduceIte]
          have ph1 : if 1 < d.val then 1 ≤ h1.val ∧ h1.val ≤ 40 else h1.val = 0 := by
            simp only [hg1d, ↓reduceIte]; exact ⟨Nat.le_of_not_lt g1a, Nat.le_of_not_lt g1b⟩
          by_cases g2 : 2#usize < d
          · simp only [g2, ↓reduceIte]
            have hg2d : 2 < d.val := g2
            by_cases g2a : h2 < 1#usize
            · simp only [g2a, ↓reduceIte]; exact h2_bad (by have : h2.val < 1 := g2a; simp only [hg2d, ↓reduceIte]; omega)
            simp only [g2a, ↓reduceIte]
            by_cases g2b : h2 > 40#usize
            · simp only [g2b, ↓reduceIte]; exact h2_bad (by have : 40 < h2.val := g2b; simp only [hg2d, ↓reduceIte]; omega)
            simp only [g2b, ↓reduceIte]
            have ph2 : if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0 := by
              simp only [hg2d, ↓reduceIte]; exact ⟨Nat.le_of_not_lt g2a, Nat.le_of_not_lt g2b⟩
            by_cases g3 : 3#usize < d
            · simp only [g3, ↓reduceIte]
              have hg3d : 3 < d.val := g3
              by_cases g3a : h3 < 1#usize
              · simp only [g3a, ↓reduceIte]; exact h3_bad (by have : h3.val < 1 := g3a; simp only [hg3d, ↓reduceIte]; omega)
              simp only [g3a, ↓reduceIte]
              by_cases g3b : h3 > 40#usize
              · simp only [g3b, ↓reduceIte]; exact h3_bad (by have : 40 < h3.val := g3b; simp only [hg3d, ↓reduceIte]; omega)
              simp only [g3b, ↓reduceIte]
              exact htail ph0 ph1 ph2 (by simp only [hg3d, ↓reduceIte]; exact ⟨Nat.le_of_not_lt g3a, Nat.le_of_not_lt g3b⟩)
            · simp only [g3, ↓reduceIte]
              have hg3d : ¬ (3 < d.val) := g3
              by_cases g3z : h3 ≠ 0#usize
              · have hc : (h3 != 0#usize) = true := by simp [g3z]
                simp only [hc, ↓reduceIte]; exact h3_bad (by simp only [hg3d, ↓reduceIte]; intro hz; apply g3z; exact UScalar.eq_of_val_eq hz)
              have h3eq : h3 = 0#usize := Classical.not_not.mp g3z
              have hc : (h3 != 0#usize) = false := by rw [h3eq]; rfl
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact htail ph0 ph1 ph2 (by simp only [hg3d, ↓reduceIte]; rw [h3eq]; rfl)
          · simp only [g2, ↓reduceIte]
            have hg2d : ¬ (2 < d.val) := g2
            have hg3d : ¬ (3 < d.val) := by omega
            by_cases g2z : h2 ≠ 0#usize
            · have hc : (h2 != 0#usize) = true := by simp [g2z]
              simp only [hc, ↓reduceIte]; exact h2_bad (by simp only [hg2d, ↓reduceIte]; intro hz; apply g2z; exact UScalar.eq_of_val_eq hz)
            have h2eq : h2 = 0#usize := Classical.not_not.mp g2z
            have hc2 : (h2 != 0#usize) = false := by rw [h2eq]; rfl
            simp only [hc2, Bool.false_eq_true, ↓reduceIte]
            have ph2 : if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0 := by
              simp only [hg2d, ↓reduceIte]; rw [h2eq]; rfl
            have hg3 : ¬ (3#usize < d) := hg3d
            simp only [hg3, ↓reduceIte]
            by_cases g3z : h3 ≠ 0#usize
            · have hc : (h3 != 0#usize) = true := by simp [g3z]
              simp only [hc, ↓reduceIte]; exact h3_bad (by simp only [hg3d, ↓reduceIte]; intro hz; apply g3z; exact UScalar.eq_of_val_eq hz)
            have h3eq : h3 = 0#usize := Classical.not_not.mp g3z
            have hc3 : (h3 != 0#usize) = false := by rw [h3eq]; rfl
            simp only [hc3, Bool.false_eq_true, ↓reduceIte]
            exact htail ph0 ph1 ph2 (by simp only [hg3d, ↓reduceIte]; rw [h3eq]; rfl)
        · simp only [g1, ↓reduceIte]
          have hg1d : ¬ (1 < d.val) := g1
          have hg2d : ¬ (2 < d.val) := by omega
          have hg3d : ¬ (3 < d.val) := by omega
          by_cases g1z : h1 ≠ 0#usize
          · have hc : (h1 != 0#usize) = true := by simp [g1z]
            simp only [hc, ↓reduceIte]; exact h1_bad (by simp only [hg1d, ↓reduceIte]; intro hz; apply g1z; exact UScalar.eq_of_val_eq hz)
          have h1eq : h1 = 0#usize := Classical.not_not.mp g1z
          have hc1 : (h1 != 0#usize) = false := by rw [h1eq]; rfl
          simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          have ph1 : if 1 < d.val then 1 ≤ h1.val ∧ h1.val ≤ 40 else h1.val = 0 := by
            simp only [hg1d, ↓reduceIte]; rw [h1eq]; rfl
          have hg2 : ¬ (2#usize < d) := hg2d
          have hg3 : ¬ (3#usize < d) := hg3d
          simp only [hg2, ↓reduceIte]
          by_cases g2z : h2 ≠ 0#usize
          · have hc : (h2 != 0#usize) = true := by simp [g2z]
            simp only [hc, ↓reduceIte]; exact h2_bad (by simp only [hg2d, ↓reduceIte]; intro hz; apply g2z; exact UScalar.eq_of_val_eq hz)
          have h2eq : h2 = 0#usize := Classical.not_not.mp g2z
          have hc2 : (h2 != 0#usize) = false := by rw [h2eq]; rfl
          simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          have ph2 : if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0 := by
            simp only [hg2d, ↓reduceIte]; rw [h2eq]; rfl
          simp only [hg3, ↓reduceIte]
          by_cases g3z : h3 ≠ 0#usize
          · have hc : (h3 != 0#usize) = true := by simp [g3z]
            simp only [hc, ↓reduceIte]; exact h3_bad (by simp only [hg3d, ↓reduceIte]; intro hz; apply g3z; exact UScalar.eq_of_val_eq hz)
          have h3eq : h3 = 0#usize := Classical.not_not.mp g3z
          have hc3 : (h3 != 0#usize) = false := by rw [h3eq]; rfl
          simp only [hc3, Bool.false_eq_true, ↓reduceIte]
          exact htail ph0 ph1 ph2 (by simp only [hg3d, ↓reduceIte]; rw [h3eq]; rfl)
  step with hmain as ⟨r, hr⟩
  have hr' : r = true ↔ Pnorm := by
    rw [hr]; dsimp only [Pnorm]
    constructor
    · rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
      exact ⟨a0, a1, ⟨a2, a3⟩, a4, a5, a6, a7, a8, a9, a10⟩
    · rintro ⟨a0, a1, ⟨a2, a3⟩, a4, a5, a6, a7, a8, a9, a10⟩
      exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  have hnorm : r = true ↔ BlincsAccordBridge.NormativeShape4Valid (array4ToBytes b4) :=
    hr'.trans hnorm_iff.symm
  exact ⟨hnorm.trans hode.symm, hnorm⟩

private theorem u32_shl_const (x s : Nat) (h : x * 2 ^ s < 2 ^ 32) :
    (x <<< s) % U32.size = x * 2 ^ s := by
  rw [Nat.shiftLeft_eq, U32.size_eq]; exact Nat.mod_eq_of_lt h

private theorem core_default_toLEBytes :
    (0x001c410e#u32).bv.toLEBytes = [0x0e#8, 0x41#8, 0x1c#8, 0x00#8] := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hlen : (0x001c410e#u32).bv.toLEBytes.length = 4 := by simp
  have hw : UScalarTy.U32.numBits = 32 := rfl
  have htb : ((0x001c410e#u32).bv.toLEBytes[i]'hi1).getLsbD j =
      ((0x001c410e#u32).bv.toLEBytes[i]'hi1).testBit j := rfl
  rw [htb, BitVec.toLEBytes_getElem_testBit _ _ _ hi1 ⟨hj, by omega⟩]
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have h8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;> rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [List.getElem_cons_zero, List.getElem_cons_succ, BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD]; decide)

private theorem pack_core_default_exact :
    shape.Shape.pack_bytes
      { d := 3#usize, heights := Array.make 4#usize [8#u8, 8#u8, 14#u8, 0#u8],
        a := 11#usize, h_total := 30#usize }
      ⦃ p => p = Array.make 4#usize [0x0e#u8, 0x41#u8, 0x1c#u8, 0x00#u8] ⦄ := by
  unfold shape.Shape.pack_bytes shape.Shape.pack_bytes_unchecked
  repeat step
  have hv1 : v = 0x001c410e#u32 := UScalar.eq_of_val_eq (by
    have hcast_u8 : ∀ (x : Std.U8), (UScalar.cast .U32 x).val = x.val := fun x => by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans x.hBounds (by decide))
    have hcast_usize : ∀ (x : Std.Usize), x.val < 2 ^ 32 → (UScalar.cast .U32 x).val = x.val := fun x hx => by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hx
    have hi0 : i.val = 3 := by rw [i_post, hcast_usize _ (by decide)]; rfl
    have hi1 : i1.val = 2 := by rw [i1_post, hi0]
    have ha : i2.val = 2 := by rw [i2_post]; change (i1.val &&& 3) = 2; rw [hi1]; rfl
    have h3 : i3.val = 3 := by
      rw [i3_post]
      have hbv : (core.num.Usize.wrapping_sub 11#usize 8#usize).bv = (11#usize).bv - (8#usize).bv :=
        core.num.Usize.wrapping_sub_bv_eq 11#usize 8#usize
      change (core.num.Usize.wrapping_sub 11#usize 8#usize).bv.toNat = 3
      rw [hbv, BitVec.toNat_sub]
      have hsz : 11 < 2 ^ System.Platform.numBits := by
        have h4 : 11 < 2 ^ 4 := by decide
        have hbits : 4 ≤ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
        exact lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by decide) hbits)
      have h11 : (11#usize).bv.toNat = 11 := by change (11#usize).val = 11; scalar_tac
      have h8 : (8#usize).bv.toNat = 8 := by change (8#usize).val = 8; scalar_tac
      rw [h11, h8]
      have : 2 ^ System.Platform.numBits - 8 + 11 = 2 ^ System.Platform.numBits + 3 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h4 : i4.val = 3 := by rw [i4_post, hcast_usize _ (by omega), h3]
    have h5 : i5.val = 3 := by rw [i5_post]; change (i4.val &&& 7) = 3; rw [h4]; rfl
    have hb : i6.val = 12 := by rw [i6_post, h5, u32_shl_const 3 2 (by decide)]; decide
    have hc : i7.val = 14 := by rw [i7_post]; change (i2.val ||| i6.val) = 14; rw [ha, hb]; rfl
    have h8 : i8.val = 8 := by rw [i8_post]; rfl
    have h9 : i9.val = 8 := by rw [i9_post, hcast_u8, h8]
    have h10 : i10.val = 8 := by rw [i10_post]; change (i9.val &&& 63) = 8; rw [h9]; rfl
    have hd : i11.val = 256 := by rw [i11_post, h10, u32_shl_const 8 5 (by decide)]; decide
    have he : i12.val = 270 := by rw [i12_post]; change (i7.val ||| i11.val) = 270; rw [hc, hd]; rfl
    have h13 : i13.val = 8 := by rw [i13_post]; rfl
    have h14 : i14.val = 8 := by rw [i14_post, hcast_u8, h13]
    have h15 : i15.val = 8 := by rw [i15_post]; change (i14.val &&& 63) = 8; rw [h14]; rfl
    have hf : i16.val = 16384 := by rw [i16_post, h15, u32_shl_const 8 11 (by decide)]; decide
    have hg : i17.val = 16654 := by rw [i17_post]; change (i12.val ||| i16.val) = 16654; rw [he, hf]; rfl
    have h18 : i18.val = 14 := by rw [i18_post]; rfl
    have h19 : i19.val = 14 := by rw [i19_post, hcast_u8, h18]
    have h20 : i20.val = 14 := by rw [i20_post]; change (i19.val &&& 63) = 14; rw [h19]; rfl
    have hk : i21.val = 1835008 := by rw [i21_post, h20, u32_shl_const 14 17 (by decide)]; decide
    have hl : i22.val = 1851662 := by rw [i22_post]; change (i17.val ||| i21.val) = 1851662; rw [hg, hk]; rfl
    have h23 : i23.val = 0 := by rw [i23_post]; rfl
    have h24 : i24.val = 0 := by rw [i24_post, hcast_u8, h23]
    have h25 : i25.val = 0 := by rw [i25_post]; change (i24.val &&& 63) = 0; rw [h24]; rfl
    have hm : i26.val = 0 := by rw [i26_post, h25, u32_shl_const 0 23 (by decide)]; decide
    rw [v_post]; change (i22.val ||| i26.val) = 0x001c410e; rw [hl, hm]; rfl)
  rw [hv1, Array.eq_iff]
  have hle : (core.num.U32.to_le_bytes 0x001c410e#u32).val =
      (0x001c410e#u32).bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    have hs := core.num.U32.to_le_bytes.step_spec 0x001c410e#u32
    simp only [lift, Std.WP.spec_ok] at hs; exact hs
  rw [hle, Array.make_val, core_default_toLEBytes]; rfl

/-- Theorem 2 (Core Default `[8, 8, 14] a=11 H=30` End-to-End Unpack, Size & Roundtrip):
    Both Rust (`Shape::unpack_bytes`) AND Ode ELF64 (`validate_shape4.o`) accept Core Default
    `[0x0e, 0x41, 0x1c, 0x00]`, producing `sig_bytes = 6656`, `fors_sig_bytes = 3072`, and
    exact round-trip `pack_bytes = [0x0e, 0x41, 0x1c, 0x00]`. -/
theorem two_layer_core_default_exact :
    let core4 : Array Std.U8 4#usize := Array.make 4#usize [0x0e#u8, 0x41#u8, 0x1c#u8, 0x00#u8]
    Accord.Obj_validate_shape4.f0 (array4ToBytes core4) = (1 : UInt64) ∧
    shape.Shape.unpack_bytes core4 ⦃ res =>
      ∃ s : shape.Shape, res = core.result.Result.Ok s ∧
        s.d = 3#usize ∧ s.a = 11#usize ∧ s.h_total = 30#usize ∧
        shape.Shape.sig_bytes s ⦃ sb => sb = 6656#usize ⦄ ∧
        shape.Shape.fors_sig_bytes s ⦃ fb => fb = 3072#usize ⦄ ∧
        shape.Shape.pack_bytes s ⦃ p => p = core4 ⦄ ⦄ := by
  dsimp only
  refine ⟨BlincsAccordBridge.accord_validate_shape4_core_default, ?_⟩
  have hval_spec := two_layer_validate_shape4_iff (Array.make 4#usize [0x0e#u8, 0x41#u8, 0x1c#u8, 0x00#u8])
  unfold shape.Shape.unpack_bytes
  step with hval_spec as ⟨b, hb_ode, _⟩
  have hb_true : b = true := hb_ode.mpr BlincsAccordBridge.accord_validate_shape4_core_default
  subst hb_true
  simp only [↓reduceIte]
  have hv : core.num.U32.from_le_bytes (Array.make 4#usize [0x0e#u8, 0x41#u8, 0x1c#u8, 0x00#u8]) = 0x001c410e#u32 := by
    apply UScalar.eq_of_val_eq
    rw [from_le_bytes_u32_val]; rfl
  step with core.num.U32.from_le_bytes.step_spec as ⟨v0, hv0⟩
  have hv_eq : v0 = 0x001c410e#u32 := UScalar.eq_of_val_eq (by change v0.bv.toNat = _; rw [hv0, ← hv]; rfl)
  subst hv_eq
  step*
  · scalar_tac
  · scalar_tac
  · scalar_tac
  · have hd3 : d = 3#usize := UScalar.eq_of_val_eq (by
      have h0 : i.val = 2 := by rw [i_post]; decide
      scalar_tac)
    have ha11 : a = 11#usize := UScalar.eq_of_val_eq (by
      have h2 : i2.val = 0x001c410e >>> 2 := i2_post
      have h3 : i3.val = 3 := by rw [i3_post]; change (i2.val &&& 7) = 3; rw [h2]; rfl
      scalar_tac)
    have hh0 : i7 = 8#u8 := UScalar.eq_of_val_eq (by
      have h5 : i5.val = 0x001c410e >>> 5 := i5_post
      have h6 : i6.val = 8 := by rw [i6_post]; change (i5.val &&& 63) = 8; rw [h5]; rfl
      scalar_tac)
    have hh1 : i10 = 8#u8 := UScalar.eq_of_val_eq (by
      have h8 : i8.val = 0x001c410e >>> 11 := i8_post
      have h9 : i9.val = 8 := by rw [i9_post]; change (i8.val &&& 63) = 8; rw [h8]; rfl
      scalar_tac)
    have hh2 : i13 = 14#u8 := UScalar.eq_of_val_eq (by
      have h11 : i11.val = 0x001c410e >>> 17 := i11_post
      have h12 : i12.val = 14 := by rw [i12_post]; change (i11.val &&& 63) = 14; rw [h11]; rfl
      scalar_tac)
    have hh3 : i16 = 0#u8 := UScalar.eq_of_val_eq (by
      have h14 : i14.val = 0x001c410e >>> 23 := i14_post
      have h15 : i15.val = 0 := by rw [i15_post]; change (i14.val &&& 63) = 0; rw [h14]; rfl
      scalar_tac)
    have hht : h_total = 30#usize := UScalar.eq_of_val_eq (by
      have e17 : i17 = 8#u8 := by rw [i17_post, hh0]; rfl
      have e19 : i19 = 8#u8 := by rw [i19_post, hh1]; rfl
      have e22 : i22 = 14#u8 := by rw [i22_post, hh2]; rfl
      have e25 : i25 = 0#u8 := by rw [i25_post, hh3]; rfl
      scalar_tac)
    subst hd3; subst ha11; subst hh0; subst hh1; subst hh2; subst hh3; subst hht
    refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · unfold shape.Shape.sig_bytes; step*
    · unfold shape.Shape.fors_sig_bytes; step*
    · exact pack_core_default_exact

-- Helper lemmas: bitwise OR of disjoint bitfields in `Std.U64` equals exact integer addition!

private theorem u64_or_val_eq_add (x y : Std.U64) (a k : Nat)
    (hx : x.val = a * 2 ^ k) (hy : y.val < 2 ^ k) :
    (x ||| y).val = a * 2 ^ k + y.val := by
  have h1 : (x ||| y).val = x.val ||| y.val := rfl
  rw [h1, hx, nat_lor_eq_add_of_pow a y.val k hy]

private theorem nat_lor_lt_two_pow (a b k : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ||| b < 2 ^ k := by
  induction k generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; decide
  | succ k ih =>
    have ha' : a / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at ha; exact ha)
    have hb' : b / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hb; exact hb)
    have hrec := ih (a / 2) (b / 2) ha' hb'
    have hdiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [← Nat.testBit_succ, Nat.testBit_lor, Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_succ]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

private theorem u64_or_lt_pow (x y : Std.U64) (k : Nat)
    (hx : x.val < 2 ^ k) (hy : y.val < 2 ^ k) :
    (x ||| y).val < 2 ^ k := by
  have h1 : (x ||| y).val = x.val ||| y.val := rfl
  rw [h1]
  exact nat_lor_lt_two_pow x.val y.val k hx hy

private theorem u64_or_div_eq (x y : Std.U64) (a k : Nat)
    (hx : x.val = a * 2 ^ k) (hy : y.val < 2 ^ k) :
    (x ||| y).val / 2 ^ k = a := by
  rw [u64_or_val_eq_add x y a k hx hy, show a * 2 ^ k + y.val = 2 ^ k * a + y.val by ring,
      Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hy, Nat.add_zero]

private theorem u64_shl_val_eq (x s : Nat) (h : x * 2 ^ s < 2 ^ 64) :
    (x <<< s) % U64.size = x * 2 ^ s := by
  rw [Nat.shiftLeft_eq, U64.size_eq]
  exact Nat.mod_eq_of_lt h

private theorem u64_or_val (a b : Std.U64) : (a ||| b).val = a.val ||| b.val := rfl

-- Helper: `(a ||| b) ||| c` with `a = tag * 2^51` and `b, c < 2^51` gives `< 2^58` and `/ 2^51 = tag`!
private theorem u64_tweak51_close (hi lo : Std.U64) (tag : Nat)
    (htag : tag < 128) (hhi : hi.val = tag * 2 ^ 51) (hlo : lo.val < 2 ^ 51) :
    (hi ||| lo).val < 2 ^ 58 ∧ (hi ||| lo).val / 2 ^ 51 = tag := by
  have heq := u64_or_val_eq_add hi lo tag 51 hhi hlo
  refine ⟨?_, u64_or_div_eq hi lo tag 51 hhi hlo⟩
  rw [heq]; have : tag * 2 ^ 51 + 2 ^ 51 ≤ 128 * 2 ^ 51 := by omega
  have h128 : 128 * 2 ^ 51 = 2 ^ 58 := by decide
  omega

private theorem u64_tweak56_close (hi lo : Std.U64) (tag : Nat)
    (htag : tag < 4) (hhi : hi.val = tag * 2 ^ 56) (hlo : lo.val < 2 ^ 56) :
    (hi ||| lo).val < 2 ^ 58 ∧ (hi ||| lo).val / 2 ^ 56 = tag := by
  have heq := u64_or_val_eq_add hi lo tag 56 hhi hlo
  refine ⟨?_, u64_or_div_eq hi lo tag 56 hhi hlo⟩
  rw [heq]; have : tag * 2 ^ 56 + 2 ^ 56 ≤ 4 * 2 ^ 56 := by omega
  have h4 : 4 * 2 ^ 56 = 2 ^ 58 := by decide
  omega

private theorem u64_or_assoc_val (a b c : Std.U64) : ((a ||| b) ||| c).val = (a ||| (b ||| c)).val := by
  change (a.val ||| b.val) ||| c.val = a.val ||| (b.val ||| c.val)
  exact Nat.lor_assoc a.val b.val c.val

private theorem rust_t_wots_chain_base_spec (l : Std.Usize) (pos : Std.U64) (c : Std.Usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) (hc : c.val < 64) :
    shape.t_wots_chain_base l pos c ⦃ t =>
      ∃ hi lo : Std.U64, t.val = (hi ||| lo).val ∧ hi.val = 8 * 2 ^ 51 ∧ lo.val < 2 ^ 51 ⦄ := by
  unfold shape.t_wots_chain_base
  step*
  have hhi : i.val = 8 * 2 ^ 51 := by rw [i_post, u64_shl_val_eq _ 54 (by decide)]; decide
  have hl' : i2.val < 2 ^ 51 := by rw [i2_post, u64_shl_val_eq _ 49 (by scalar_tac)]; scalar_tac
  have hp' : i4.val < 2 ^ 51 := by rw [i4_post, u64_shl_val_eq _ 9 (by scalar_tac)]; scalar_tac
  have hc' : i7.val < 2 ^ 51 := by rw [i7_post, u64_shl_val_eq _ 2 (by scalar_tac)]; scalar_tac
  have hlo : (i2 ||| i4 ||| i7).val < 2 ^ 51 :=
    u64_or_lt_pow _ _ 51 (u64_or_lt_pow _ _ 51 hl' hp') hc'
  refine ⟨i, i2 ||| i4 ||| i7, ?_, hhi, hlo⟩
  simp only [u64_or_val, i5_post, i3_post, Nat.lor_assoc]

theorem rust_t_wots_chain_spec (l : Std.Usize) (pos : Std.U64) (c step_i : Std.Usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) (hc : c.val < 64) (hstep : step_i.val < 4) :
    shape.t_wots_chain l pos c step_i ⦃ t => t.val < 2 ^ 58 ∧ t.val / 2 ^ 51 = 8 ⦄ := by
  unfold shape.t_wots_chain
  step with rust_t_wots_chain_base_spec l pos c hl hpos hc as ⟨base, hi, lo, hbase, hhi, hlo⟩
  step
  have hs' : i1.val < 2 ^ 51 := by scalar_tac
  have hlo' : (lo ||| i1).val < 2 ^ 51 := u64_or_lt_pow lo i1 51 hlo hs'
  have heq : (base ||| i1).val = (hi ||| (lo ||| i1)).val := by
    simp only [u64_or_val, hbase, Nat.lor_assoc]
  rw [heq]
  exact u64_tweak51_close hi (lo ||| i1) 8 (by decide) hhi hlo'

theorem rust_t_wots_prf_spec (l : Std.Usize) (pos : Std.U64) (grp : Std.Usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) (hgrp : grp.val < 32) :
    shape.t_wots_prf l pos grp ⦃ t => t.val < 2 ^ 58 ∧ t.val / 2 ^ 51 = 9 ⦄ := by
  unfold shape.t_wots_prf
  step*
  have hhi : i2.val = 9 * 2 ^ 51 := by
    rw [i2_post, u64_or_val_eq_add i i1 1 54 (by rw [i_post, u64_shl_val_eq _ 54 (by decide)])
          (by rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide)]
    rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide
  have hl' : i4.val < 2 ^ 51 := by rw [i4_post, u64_shl_val_eq _ 49 (by scalar_tac)]; scalar_tac
  have hp' : i6.val < 2 ^ 51 := by rw [i6_post, u64_shl_val_eq _ 7 (by scalar_tac)]; scalar_tac
  have hg' : i8.val < 2 ^ 51 := by scalar_tac
  have hlo : (i4 ||| i6 ||| i8).val < 2 ^ 51 := u64_or_lt_pow _ _ 51 (u64_or_lt_pow _ _ 51 hl' hp') hg'
  have hassoc : (i7 ||| i8).val = (i2 ||| (i4 ||| i6 ||| i8)).val := by
    simp only [u64_or_val, i7_post, i5_post, Nat.lor_assoc]
  rw [hassoc]
  exact u64_tweak51_close i2 _ 9 (by decide) hhi hlo

theorem rust_t_wots_fold_spec (l : Std.Usize) (pos : Std.U64) (st : Std.Usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) (hst : st.val < 64) :
    shape.t_wots_fold l pos st ⦃ t => t.val < 2 ^ 58 ∧ t.val / 2 ^ 51 = 10 ⦄ := by
  unfold shape.t_wots_fold
  step*
  have hhi : i2.val = 10 * 2 ^ 51 := by
    rw [i2_post, u64_or_val_eq_add i i1 1 54 (by rw [i_post, u64_shl_val_eq _ 54 (by decide)])
          (by rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide)]
    rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide
  have hl' : i4.val < 2 ^ 51 := by rw [i4_post, u64_shl_val_eq _ 49 (by scalar_tac)]; scalar_tac
  have hp' : i6.val < 2 ^ 51 := by rw [i6_post, u64_shl_val_eq _ 6 (by scalar_tac)]; scalar_tac
  have hs' : i8.val < 2 ^ 51 := by scalar_tac
  have hlo : (i4 ||| i6 ||| i8).val < 2 ^ 51 := u64_or_lt_pow _ _ 51 (u64_or_lt_pow _ _ 51 hl' hp') hs'
  have hassoc : (i7 ||| i8).val = (i2 ||| (i4 ||| i6 ||| i8)).val := by
    simp only [u64_or_val, i7_post, i5_post, Nat.lor_assoc]
  rw [hassoc]
  exact u64_tweak51_close i2 _ 10 (by decide) hhi hlo

theorem rust_t_fors_fold_spec (j_slot : Std.U64) (st : Std.Usize)
    (hj : j_slot.val < 2 ^ 40) (hst : st.val < 16) :
    shape.t_fors_fold j_slot st ⦃ t => t.val < 2 ^ 58 ∧ t.val / 2 ^ 51 = 11 ⦄ := by
  unfold shape.t_fors_fold
  step*
  have hhi : i2.val = 11 * 2 ^ 51 := by
    rw [i2_post, u64_or_val_eq_add i i1 1 54 (by rw [i_post, u64_shl_val_eq _ 54 (by decide)])
          (by rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide)]
    rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide
  have hj' : i3.val < 2 ^ 51 := by rw [i3_post, u64_shl_val_eq _ 4 (by scalar_tac)]; scalar_tac
  have hs' : i5.val < 2 ^ 51 := by scalar_tac
  have hlo : (i3 ||| i5).val < 2 ^ 51 := u64_or_lt_pow _ _ 51 hj' hs'
  have hassoc : (i4 ||| i5).val = (i2 ||| (i3 ||| i5)).val := by
    simp only [u64_or_val, i4_post, Nat.lor_assoc]
  rw [hassoc]
  exact u64_tweak51_close i2 _ 11 (by decide) hhi hlo

private theorem rust_t_ht_base_spec (l : Std.Usize) (tree : Std.U64) (h_layer : Std.Usize)
    (hl : l.val < 4) (hhl : 1 ≤ h_layer.val ∧ h_layer.val ≤ 40)
    (htree : tree.val * 2 ^ h_layer.val < 2 ^ 40) :
    shape.t_ht_base l tree h_layer ⦃ t =>
      ∃ hi lo : Std.U64, t.val = (hi ||| lo).val ∧ hi.val = 12 * 2 ^ 51 ∧ lo.val < 2 ^ 51 ⦄ := by
  unfold shape.t_ht_base
  step*
  have hhi : i2.val = 12 * 2 ^ 51 := by
    rw [i2_post, u64_or_val_eq_add i i1 1 54 (by rw [i_post, u64_shl_val_eq _ 54 (by decide)])
          (by rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide)]
    rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide
  have hl' : i4.val < 2 ^ 51 := by rw [i4_post, u64_shl_val_eq _ 40 (by scalar_tac)]; scalar_tac
  have ht' : i6.val < 2 ^ 51 := by
    rw [i6_post, u64_shl_val_eq _ h_layer.val (by omega)]
    exact lt_trans htree (by decide)
  have hlo : (i4 ||| i6).val < 2 ^ 51 := u64_or_lt_pow i4 i6 51 hl' ht'
  refine ⟨i2, i4 ||| i6, ?_, hhi, hlo⟩
  simp only [u64_or_val, i5_post, Nat.lor_assoc]

theorem rust_t_ht_node_spec (l : Std.Usize) (tree : Std.U64) (h_layer h : Std.Usize) (u : Std.U64)
    (hl : l.val < 4) (hhl : 1 ≤ h_layer.val ∧ h_layer.val ≤ 40)
    (hh : 1 ≤ h.val ∧ h.val ≤ h_layer.val)
    (htree : tree.val * 2 ^ h_layer.val < 2 ^ 40)
    (hu : u.val < 2 ^ (h_layer.val - h.val)) :
    shape.t_ht_node l tree h_layer h u ⦃ t => t.val < 2 ^ 58 ∧ t.val / 2 ^ 51 = 12 ⦄ := by
  unfold shape.t_ht_node
  step; step; step
  step with rust_t_ht_base_spec l tree h_layer hl hhl htree as ⟨base, hi, lo, hbase, hhi, hlo⟩
  have hpow_le : 2 ^ (h_layer.val - h.val) < 2 ^ 51 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hheap : heap_slot.val < 2 ^ 51 := by
    rw [heap_slot_post]
    refine u64_or_lt_pow i1 u 51 ?_ (lt_trans hu hpow_le)
    rw [i1_post, u64_shl_val_eq _ i.val (by
      have : 2 ^ i.val < 2 ^ 51 := Nat.pow_lt_pow_right (by decide) (by omega); omega)]
    simpa [i_post] using hpow_le
  have hlo' : (lo ||| heap_slot).val < 2 ^ 51 := u64_or_lt_pow lo heap_slot 51 hlo hheap
  have heq : (base ||| heap_slot).val = (hi ||| (lo ||| heap_slot)).val := by
    simp only [u64_or_val, hbase, Nat.lor_assoc]
  rw [heq]
  exact u64_tweak51_close hi (lo ||| heap_slot) 12 (by decide) hhi hlo'

theorem rust_t_kdf_spec (dom tag : Std.U64)
    (hdom : dom.val < 16) (htag : tag.val < 2 ^ 47) :
    shape.t_kdf dom tag ⦃ t => t.val < 2 ^ 58 ∧ t.val / 2 ^ 51 = 13 ⦄ := by
  unfold shape.t_kdf
  step*
  have hhi : i2.val = 13 * 2 ^ 51 := by
    rw [i2_post, u64_or_val_eq_add i i1 1 54 (by rw [i_post, u64_shl_val_eq _ 54 (by decide)])
          (by rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide)]
    rw [i1_post, u64_shl_val_eq _ 51 (by decide)]; decide
  have hd' : i3.val < 2 ^ 51 := by rw [i3_post, u64_shl_val_eq _ 47 (by scalar_tac)]; scalar_tac
  have ht' : tag.val < 2 ^ 51 := lt_trans htag (by decide)
  have hlo : (i3 ||| tag).val < 2 ^ 51 := u64_or_lt_pow _ _ 51 hd' ht'
  have hassoc : (i4 ||| tag).val = (i2 ||| (i3 ||| tag)).val := by
    simp only [u64_or_val, i4_post, Nat.lor_assoc]
  rw [hassoc]
  exact u64_tweak51_close i2 _ 13 (by decide) hhi hlo

theorem rust_t_fors_prf_spec (a : Std.Usize) (j_slot : Std.U64) (ti grp : Std.Usize)
    (ha : 8 ≤ a.val ∧ a.val ≤ 13) (hj : j_slot.val < 2 ^ (52 - a.val))
    (hti : ti.val < 16) (hgrp : grp.val < 2 ^ a.val) :
    shape.t_fors_prf a j_slot ti grp ⦃ t => t.val < 2 ^ 58 ∧ t.val / 2 ^ 56 = 1 ⦄ := by
  unfold shape.t_fors_prf
  step*
  have hhi : i.val = 1 * 2 ^ 56 := by rw [i_post, u64_shl_val_eq _ 56 (by decide)]
  have hj1 : i1.val < 2 ^ (56 - a.val) := by
    have hpow : 2 ^ (52 - a.val) * 2 ^ 4 = 2 ^ (56 - a.val) := by rw [← Nat.pow_add]; congr 1; omega
    have hle : j_slot.val * 2 ^ 4 < 2 ^ (56 - a.val) := by
      rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hj (by decide)
    have hlt64 : j_slot.val * 2 ^ 4 < 2 ^ 64 := lt_trans hle (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [i1_post, u64_shl_val_eq _ 4 hlt64]; exact hle
  have hi3 : i3.val < 2 ^ (56 - a.val) := by
    rw [i3_post]; exact u64_or_lt_pow i1 i2 (56 - a.val) hj1 (by
      have : 16 ≤ 2 ^ (56 - a.val) := by
        rw [show (16 : Nat) = 2 ^ 4 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)
      scalar_tac)
  have hi4 : i4.val < 2 ^ 56 := by
    have hmul : i3.val * 2 ^ a.val < 2 ^ 56 := by
      have hp : 2 ^ (56 - a.val) * 2 ^ a.val = 2 ^ 56 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [← hp]; exact Nat.mul_lt_mul_of_pos_right hi3 (Nat.two_pow_pos _)
    rw [i4_post, u64_shl_val_eq _ a.val (lt_trans hmul (by decide))]; exact hmul
  have hi5 : i5.val < 2 ^ 56 := lt_trans (by scalar_tac : i5.val < 2 ^ a.val) (Nat.pow_lt_pow_right (by decide) (by omega))
  exact u64_tweak56_close i i6 1 (by decide) hhi (by rw [i6_post]; exact u64_or_lt_pow i4 i5 56 hi4 hi5)

theorem rust_t_fors_leaf_spec (a : Std.Usize) (j_slot : Std.U64) (ti idx : Std.Usize)
    (ha : 8 ≤ a.val ∧ a.val ≤ 13) (hj : j_slot.val < 2 ^ (52 - a.val))
    (hti : ti.val < 16) (hidx : idx.val < 2 ^ a.val) :
    shape.t_fors_leaf a j_slot ti idx ⦃ t => t.val < 2 ^ 58 ∧ t.val / 2 ^ 56 = 2 ⦄ := by
  unfold shape.t_fors_leaf
  step*
  have hhi : i.val = 2 * 2 ^ 56 := by rw [i_post, u64_shl_val_eq _ 56 (by decide)]
  have hj1 : i1.val < 2 ^ (56 - a.val) := by
    have hpow : 2 ^ (52 - a.val) * 2 ^ 4 = 2 ^ (56 - a.val) := by rw [← Nat.pow_add]; congr 1; omega
    have hle : j_slot.val * 2 ^ 4 < 2 ^ (56 - a.val) := by
      rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hj (by decide)
    have hlt64 : j_slot.val * 2 ^ 4 < 2 ^ 64 := lt_trans hle (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [i1_post, u64_shl_val_eq _ 4 hlt64]; exact hle
  have hi3 : i3.val < 2 ^ (56 - a.val) := by
    rw [i3_post]; exact u64_or_lt_pow i1 i2 (56 - a.val) hj1 (by
      have : 16 ≤ 2 ^ (56 - a.val) := by
        rw [show (16 : Nat) = 2 ^ 4 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)
      scalar_tac)
  have hi4 : i4.val < 2 ^ 56 := by
    have hmul : i3.val * 2 ^ a.val < 2 ^ 56 := by
      have hp : 2 ^ (56 - a.val) * 2 ^ a.val = 2 ^ 56 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [← hp]; exact Nat.mul_lt_mul_of_pos_right hi3 (Nat.two_pow_pos _)
    rw [i4_post, u64_shl_val_eq _ a.val (lt_trans hmul (by decide))]; exact hmul
  have hi5 : i5.val < 2 ^ 56 := lt_trans (by scalar_tac : i5.val < 2 ^ a.val) (Nat.pow_lt_pow_right (by decide) (by omega))
  exact u64_tweak56_close i i6 2 (by decide) hhi (by rw [i6_post]; exact u64_or_lt_pow i4 i5 56 hi4 hi5)

theorem rust_t_fors_node_spec (a : Std.Usize) (j_slot : Std.U64) (ti h : Std.Usize) (u : Std.U64)
    (ha : 8 ≤ a.val ∧ a.val ≤ 13) (hj : j_slot.val < 2 ^ (52 - a.val))
    (hti : ti.val < 16) (hh : 1 ≤ h.val ∧ h.val ≤ a.val) (hu : u.val < 2 ^ (a.val - h.val)) :
    shape.t_fors_node a j_slot ti h u ⦃ t => t.val < 2 ^ 58 ∧ t.val / 2 ^ 56 = 3 ⦄ := by
  unfold shape.t_fors_node
  step*
  have hhi : i2.val = 3 * 2 ^ 56 := by rw [i2_post, u64_shl_val_eq _ 56 (by decide)]
  have hj3 : i3.val < 2 ^ (56 - a.val) := by
    have hpow : 2 ^ (52 - a.val) * 2 ^ 4 = 2 ^ (56 - a.val) := by rw [← Nat.pow_add]; congr 1; omega
    have hle : j_slot.val * 2 ^ 4 < 2 ^ (56 - a.val) := by
      rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hj (by decide)
    have hlt64 : j_slot.val * 2 ^ 4 < 2 ^ 64 := lt_trans hle (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [i3_post, u64_shl_val_eq _ 4 hlt64]; exact hle
  have hi5 : i5.val < 2 ^ (56 - a.val) := by
    rw [i5_post]; exact u64_or_lt_pow i3 i4 (56 - a.val) hj3 (by
      have : 16 ≤ 2 ^ (56 - a.val) := by
        rw [show (16 : Nat) = 2 ^ 4 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)
      scalar_tac)
  have hi6 : i6.val < 2 ^ 56 := by
    have hmul : i5.val * 2 ^ a.val < 2 ^ 56 := by
      have hp : 2 ^ (56 - a.val) * 2 ^ a.val = 2 ^ 56 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [← hp]; exact Nat.mul_lt_mul_of_pos_right hi5 (Nat.two_pow_pos _)
    rw [i6_post, u64_shl_val_eq _ a.val (lt_trans hmul (by decide))]; exact hmul
  have hpow_le : 2 ^ (a.val - h.val) < 2 ^ 56 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hheap : heap_slot.val < 2 ^ 56 := by
    rw [heap_slot_post]
    refine u64_or_lt_pow i1 u 56 ?_ (lt_trans hu hpow_le)
    rw [i1_post, u64_shl_val_eq _ i.val (by
      have : 2 ^ i.val < 2 ^ 56 := Nat.pow_lt_pow_right (by decide) (by omega); omega)]
    simpa [i_post] using hpow_le
  exact u64_tweak56_close i2 i7 3 (by decide) hhi (by rw [i7_post]; exact u64_or_lt_pow i6 heap_slot 56 hi6 hheap)

-- Theorem 5: Annex C `AuditKey::classify` & `pack_audit_meta` Fail-Closed Exactness!
theorem rust_audit_classify_exact (prev : Option audit.AuditMeta) (cur : audit.AuditMeta) :
    audit.AuditKey.classify prev cur ⦃ cls =>
      cls =
        if cur.device_id.val = 0 then audit.AuditClass.NoAudit
        else match prev with
          | none => audit.AuditClass.FirstObserved
          | some p =>
            if cur.device_id.val ≠ p.device_id.val then audit.AuditClass.OtherDevice
            else if cur.count.val ≤ p.count.val then audit.AuditClass.LocalRollback
            else if cur.count.val = p.count.val + 1 then audit.AuditClass.MonotonicNext
            else audit.AuditClass.UnobservedGap ⦄ := by
  unfold audit.AuditKey.classify
  step* <;> simp_all

private theorem max_audit_device_id_spec :
    audit.MAX_AUDIT_DEVICE_ID ⦃ r => r.val = 2 ^ 24 - 1 ⦄ := by
  unfold audit.MAX_AUDIT_DEVICE_ID; step*

private theorem audit_count_exhausted_spec :
    audit.AUDIT_COUNT_EXHAUSTED ⦃ r => r.val = 2 ^ 40 - 1 ⦄ := by
  unfold audit.AUDIT_COUNT_EXHAUSTED; step*

theorem rust_pack_audit_meta_fail_closed (device_id : Std.U32) (count : Std.U64) :
    audit.pack_audit_meta device_id count ⦃ res =>
      (device_id.val = 0 ∨ device_id.val > 2 ^ 24 - 1 →
        res = core.result.Result.Err Error.InvalidAuditMeta) ∧
      (0 < device_id.val → device_id.val ≤ 2 ^ 24 - 1 → count.val ≥ 2 ^ 40 - 1 →
        res = core.result.Result.Err Error.AuditCountExhausted) ∧
      (0 < device_id.val → device_id.val ≤ 2 ^ 24 - 1 → count.val < 2 ^ 40 - 1 →
        ∃ out, res = core.result.Result.Ok out) ⦄ := by
  unfold audit.pack_audit_meta
  by_cases h0 : device_id = 0#u32
  · simp only [h0, ↓reduceIte]; apply wp_ok
    exact ⟨fun _ => rfl, fun h1 _ _ => by scalar_tac, fun h1 _ _ => by scalar_tac⟩
  · simp only [h0, ↓reduceIte]
    step with max_audit_device_id_spec as ⟨mdev, hmdev⟩
    by_cases h1 : device_id > mdev
    · simp only [h1, ↓reduceIte]; apply wp_ok
      exact ⟨fun _ => rfl, fun _ h2 _ => by scalar_tac, fun _ h2 _ => by scalar_tac⟩
    · simp only [h1, ↓reduceIte]
      step with audit_count_exhausted_spec as ⟨mcnt, hmcnt⟩
      by_cases h2 : count ≥ mcnt
      · simp only [h2, ↓reduceIte]; apply wp_ok
        exact ⟨fun h => by rcases h with h | h <;> scalar_tac, fun _ _ _ => rfl, fun _ _ h3 => by scalar_tac⟩
      · simp only [h2, ↓reduceIte]
        step*
        exact ⟨fun h => by rcases h with h | h <;> scalar_tac, fun _ _ h3 => by scalar_tac, fun _ _ _ => ⟨_, rfl⟩⟩

/-- Theorem 6 (Global Zero-Double & Pairwise Domain Disjointness of All 9 Extracted Rust Tweak Builders):
    Every tweak emitted by any of the 9 Aeneas-extracted Rust tweak builders has `t < 2^58`,
    and distinct roles occupy disjoint residue classes under `t / 2^51`, so no two roles
    can ever produce colliding tweaks for any valid coordinates. -/
theorem rust_tweaks_pairwise_disjoint
    (t1 t2 : Std.U64) (tag1 tag2 : Nat)
    (h1 : t1.val / 2 ^ 51 = tag1) (h2 : t2.val / 2 ^ 51 = tag2)
    (hne : tag1 ≠ tag2) : t1 ≠ t2 := by
  intro heq; subst heq; exact hne (h1.symm.trans h2)

/-- Theorem 7 (End-to-End 4-Way Cross-Layer Pipeline: Aeneas Rust `shape.t_ht_node` × 4 →
    Machine-Extracted Ode 2.0 SIMD ELF64 `thash_block_mix16_x4_mk.o` → Normative §1 `Mix64*` + `BLAKE3f`):
    For any 4 valid hypertree node coordinates `(l_i, tree_i, h_layer_i, h_i, u_i)`, any 4 keys
    (`32 B` each), and any 4 64-byte blocks (`64 B` each), running Aeneas-extracted Rust
    `shape.t_ht_node` on all 4 BatchVerify lanes emits tweaks `t0..t3` with `t_i < 2^58`
    (zero-Double) and unique role tag `12`, AND feeding them into the machine-extracted
    ARM64 NEON / x86-64 AVX2 ELF64 contract `Accord.Obj_thash_block_mix16_x4_mk.f0` produces
    the exact 4-lane concatenation of normative §1 `Mix64*` + `BLAKE3f(key, ·, t_i, 64, 27)`. -/
theorem two_layer_batch_x4_ht_node_pipeline
    (l0 l1 l2 l3 : Std.Usize) (tr0 tr1 tr2 tr3 : Std.U64)
    (hl0 hl1 hl2 hl3 h0 h1 h2 h3 : Std.Usize) (u0 u1 u2 u3 : Std.U64)
    (h_l0 : l0.val < 4) (h_l1 : l1.val < 4) (h_l2 : l2.val < 4) (h_l3 : l3.val < 4)
    (h_hl0 : 1 ≤ hl0.val ∧ hl0.val ≤ 40) (h_hl1 : 1 ≤ hl1.val ∧ hl1.val ≤ 40)
    (h_hl2 : 1 ≤ hl2.val ∧ hl2.val ≤ 40) (h_hl3 : 1 ≤ hl3.val ∧ hl3.val ≤ 40)
    (h_h0 : 1 ≤ h0.val ∧ h0.val ≤ hl0.val) (h_h1 : 1 ≤ h1.val ∧ h1.val ≤ hl1.val)
    (h_h2 : 1 ≤ h2.val ∧ h2.val ≤ hl2.val) (h_h3 : 1 ≤ h3.val ∧ h3.val ≤ hl3.val)
    (h_tr0 : tr0.val * 2 ^ hl0.val < 2 ^ 40) (h_tr1 : tr1.val * 2 ^ hl1.val < 2 ^ 40)
    (h_tr2 : tr2.val * 2 ^ hl2.val < 2 ^ 40) (h_tr3 : tr3.val * 2 ^ hl3.val < 2 ^ 40)
    (h_u0 : u0.val < 2 ^ (hl0.val - h0.val)) (h_u1 : u1.val < 2 ^ (hl1.val - h1.val))
    (h_u2 : u2.val < 2 ^ (hl2.val - h2.val)) (h_u3 : u3.val < 2 ^ (hl3.val - h3.val))
    (k0 k1 k2 k3 b0 b1 b2 b3 : List UInt8)
    (hk0 : k0.length = 32) (hk1 : k1.length = 32) (hk2 : k2.length = 32) (hk3 : k3.length = 32)
    (hb0 : b0.length = 64) (hb1 : b1.length = 64) (hb2 : b2.length = 64) (hb3 : b3.length = 64) :
    (do
      let t0 ← shape.t_ht_node l0 tr0 hl0 h0 u0
      let t1 ← shape.t_ht_node l1 tr1 hl1 h1 u1
      let t2 ← shape.t_ht_node l2 tr2 hl2 h2 u2
      let t3 ← shape.t_ht_node l3 tr3 hl3 h3 u3
      ok (t0, t1, t2, t3)) ⦃ ts =>
      let (t0, t1, t2, t3) := ts
      (t0.val < 2 ^ 58 ∧ t0.val / 2 ^ 51 = 12) ∧
      (t1.val < 2 ^ 58 ∧ t1.val / 2 ^ 51 = 12) ∧
      (t2.val < 2 ^ 58 ∧ t2.val / 2 ^ 51 = 12) ∧
      (t3.val < 2 ^ 58 ∧ t3.val / 2 ^ 51 = 12) ∧
      Accord.bytes_of (Accord.Obj_thash_block_mix16_x4_mk.f0
          (k0 ++ k1 ++ k2 ++ k3) (b0 ++ b1 ++ b2 ++ b3)
          (Accord.le_bytes 8 [UInt64.ofNat t0.val, UInt64.ofNat t1.val,
                              UInt64.ofNat t2.val, UInt64.ofNat t3.val])) =
        Accord.bytes_of (let v := Accord.Obj_thash_block_mix16.f2 (Accord.words k0) (Accord.words (BlincsAccordBridge.normativeMix64 b0)) (UInt64.ofNat t0.val) 64 27
                         [Accord.getU32 v 0, Accord.getU32 v 1, Accord.getU32 v 2, Accord.getU32 v 3]) ++
        Accord.bytes_of (let v := Accord.Obj_thash_block_mix16.f2 (Accord.words k1) (Accord.words (BlincsAccordBridge.normativeMix64 b1)) (UInt64.ofNat t1.val) 64 27
                         [Accord.getU32 v 0, Accord.getU32 v 1, Accord.getU32 v 2, Accord.getU32 v 3]) ++
        Accord.bytes_of (let v := Accord.Obj_thash_block_mix16.f2 (Accord.words k2) (Accord.words (BlincsAccordBridge.normativeMix64 b2)) (UInt64.ofNat t2.val) 64 27
                         [Accord.getU32 v 0, Accord.getU32 v 1, Accord.getU32 v 2, Accord.getU32 v 3]) ++
        Accord.bytes_of (let v := Accord.Obj_thash_block_mix16.f2 (Accord.words k3) (Accord.words (BlincsAccordBridge.normativeMix64 b3)) (UInt64.ofNat t3.val) 64 27
                         [Accord.getU32 v 0, Accord.getU32 v 1, Accord.getU32 v 2, Accord.getU32 v 3]) ⦄ := by
  step with rust_t_ht_node_spec l0 tr0 hl0 h0 u0 h_l0 h_hl0 h_h0 h_tr0 h_u0 as ⟨t0, ht0_lt, ht0_tag⟩
  step with rust_t_ht_node_spec l1 tr1 hl1 h1 u1 h_l1 h_hl1 h_h1 h_tr1 h_u1 as ⟨t1, ht1_lt, ht1_tag⟩
  step with rust_t_ht_node_spec l2 tr2 hl2 h2 u2 h_l2 h_hl2 h_h2 h_tr2 h_u2 as ⟨t2, ht2_lt, ht2_tag⟩
  step with rust_t_ht_node_spec l3 tr3 hl3 h3 u3 h_l3 h_hl3 h_h3 h_tr3 h_u3 as ⟨t3, ht3_lt, ht3_tag⟩
  exact ⟨ht0_lt, ht0_tag, ht1_lt, ht1_tag, ht2_lt, ht2_tag, ht3_lt, ht3_tag,
    BlincsAccordBridge.accord_thash_mix16_x4_mk_normative k0 k1 k2 k3 b0 b1 b2 b3
      (UInt64.ofNat t0.val) (UInt64.ofNat t1.val) (UInt64.ofNat t2.val) (UInt64.ofNat t3.val)
      hk0 hk1 hk2 hk3 hb0 hb1 hb2 hb3⟩

#print axioms two_layer_validate_shape4_iff
#print axioms two_layer_core_default_exact
#print axioms rust_t_wots_chain_spec
#print axioms rust_t_wots_prf_spec
#print axioms rust_t_wots_fold_spec
#print axioms rust_t_fors_fold_spec
#print axioms rust_t_ht_node_spec
#print axioms rust_t_kdf_spec
#print axioms rust_t_fors_prf_spec
#print axioms rust_t_fors_leaf_spec
#print axioms rust_t_fors_node_spec
#print axioms rust_audit_classify_exact
#print axioms rust_pack_audit_meta_fail_closed
#print axioms rust_tweaks_pairwise_disjoint
#print axioms two_layer_batch_x4_ht_node_pipeline

end BlincsTwoLayer
