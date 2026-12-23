/-
  AccordBridge_Core.lean — Pure-kernel Mathlib-free Lean 4.36.0 bridge proofs
  directly over the MACHINE-EXTRACTED `.accord` contracts of:
    - ct_eq16.o         (akdkrxwfctqbbxtbeqvo4z3ksrqgeohmu7mnsvomzn452apg4ywq)
    - validate_shape4.o (zvdiqd3j4yotnoivnuacwiesnyyzh2itmlj2m5i4ykdz32jimxlq)
    - parse_x32.o       (s5sbionhb4nrvgqx3wvb5534mraboazxaeezuxlii5sc4vda6tda)
  Zero hand-transcription, zero Mathlib, zero sorryAx, zero Lean.ofReduceBool!
-/
import Obj_ct_eq16
import Obj_validate_shape4
import Obj_parse_x32

namespace BlincsAccordBridge

/-! ### 1. `ct_eq16.o` — Exact 16-Byte Equality over All 2^256 Inputs -/

private theorem u64_or_eq_zero (x y : UInt64) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hbv : (x.toBitVec ||| y.toBitVec) = 0#64 := congrArg UInt64.toBitVec h
    have hx : x.toBitVec = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbi := congrArg (fun v => v.getLsbD i) hbv
      simp at hbi; simp [hbi.1]
    have hy : y.toBitVec = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbi := congrArg (fun v => v.getLsbD i) hbv
      simp at hbi; simp [hbi.2]
    exact ⟨UInt64.eq_of_toBitVec_eq hx, UInt64.eq_of_toBitVec_eq hy⟩
  · rintro ⟨rfl, rfl⟩; decide

private theorem u8_toU64_xor_eq_zero (x y : UInt8) :
    (x.toUInt64 ^^^ y.toUInt64) = 0 ↔ x = y := by
  constructor
  · intro h
    have hbv : (x.toUInt64.toBitVec ^^^ y.toUInt64.toBitVec) = 0#64 := congrArg UInt64.toBitVec h
    have heq : x.toUInt64.toBitVec = y.toUInt64.toBitVec := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbi := congrArg (fun v => v.getLsbD i) hbv
      simp at hbi
      cases h1 : x.toUInt64.toBitVec.getLsbD i <;> cases h2 : y.toUInt64.toBitVec.getLsbD i <;> simp_all
    have hnat : x.toNat = y.toNat := by
      have := congrArg BitVec.toNat heq
      simpa [UInt64.toNat_toBitVec] using this
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)
  · rintro rfl; simp

private theorem ct_eq16_f1_eq_zero_iff (a b : List UInt8) (n : Nat) (hn : n ≤ 16) :
    Accord.Obj_ct_eq16.f1 a b n = 0 ↔ ∀ i < n, Accord.getU8 a i = Accord.getU8 b i := by
  induction n with
  | zero =>
    unfold Accord.Obj_ct_eq16.f1
    simp
  | succ k ih =>
    unfold Accord.Obj_ct_eq16.f1
    have hle : k + 1 ≤ 16 := hn
    have ih' := ih (by omega)
    simp only [hle, decide_true, ↓reduceIte, Nat.add_one_ne_zero, decide_false,
      Bool.false_eq_true, Nat.add_sub_cancel, u64_or_eq_zero, u8_toU64_xor_eq_zero, ih']
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hk : i < k
      · exact h1 i hk
      · have : i = k := by omega
        subst this; exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

private theorem list_eq_of_getU8_eq {a b : List UInt8} (ha : a.length = 16) (hb : b.length = 16)
    (h : ∀ i < 16, Accord.getU8 a i = Accord.getU8 b i) : a = b := by
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi := h i (by omega)
  unfold Accord.getU8 at hi
  simpa [List.getD_eq_getElem?_getD, hi1, hi2] using hi

/-- Machine-extracted `ct_eq16.o` `.accord` contract equals exact 16-byte equality on all 2^256 pairs! -/
theorem accord_ct_eq16_iff (a b : List UInt8) (ha : a.length = 16) (hb : b.length = 16) :
    Accord.Obj_ct_eq16.f0 a b = 1 ↔ a = b := by
  unfold Accord.Obj_ct_eq16.f0
  constructor
  · intro h
    by_cases h0 : Accord.Obj_ct_eq16.f1 a b 16 = 0
    · exact list_eq_of_getU8_eq ha hb ((ct_eq16_f1_eq_zero_iff a b 16 (by omega)).mp h0)
    · simp [h0] at h
  · rintro rfl
    have h0 : Accord.Obj_ct_eq16.f1 a a 16 = 0 :=
      (ct_eq16_f1_eq_zero_iff a a 16 (by omega)).mpr (fun _ _ => rfl)
    simp [h0]

theorem accord_ct_eq16_binary_output (a b : List UInt8) :
    Accord.Obj_ct_eq16.f0 a b = 0 ∨ Accord.Obj_ct_eq16.f0 a b = 1 := by
  unfold Accord.Obj_ct_eq16.f0
  by_cases h0 : Accord.Obj_ct_eq16.f1 a b 16 = 0 <;> simp [h0]

/-! ### 2. `validate_shape4.o` — Normative `shape4` Codec Equivalence over All 2^32 Headers -/

def shape4Word (b : List UInt8) : Nat :=
  (Accord.getU8 b 0).toNat +
  (Accord.getU8 b 1).toNat * 256 +
  (Accord.getU8 b 2).toNat * 65536 +
  (Accord.getU8 b 3).toNat * 16777216

def NormativeShape4Valid (b : List UInt8) : Prop :=
  let w  := shape4Word b
  let rsv := w / (2 ^ 26)
  let d   := (w % 4) + 1
  let h0  := (w / 4) % 64
  let h1  := (w / 256) % 64
  let h2  := (w / 16384) % 64
  let h3  := (w / 1048576) % 64
  let H   := h0 + h1 + h2 + h3
  rsv = 0 ∧
  (1 ≤ h0 ∧ h0 ≤ 40) ∧
  (if d ≥ 2 then 1 ≤ h1 ∧ h1 ≤ 40 else h1 = 0) ∧
  (if d ≥ 3 then 1 ≤ h2 ∧ h2 ≤ 40 else h2 = 0) ∧
  (if d ≥ 4 then 1 ≤ h3 ∧ h3 ≤ 40 else h3 = 0) ∧
  (8 ≤ H ∧ H ≤ 40)

private theorem u64_ofNat_toNat (k : Nat) (hk : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  Nat.mod_eq_of_lt hk

private theorem u8_shl_toNat (b : UInt8) (s : Nat) (hs : s ≤ 56) :
    (b.toUInt64 <<< UInt64.ofNat s).toNat = b.toNat * 2 ^ s := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hpow : 2 ^ s ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hs
  have hlt : b.toNat * 2 ^ s < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b.toNat hpow) (by omega)
  rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat s (by omega),
    Nat.mod_eq_of_lt (by omega : s < 64), UInt8.toNat_toUInt64,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

private theorem f1_toNat (b : List UInt8) :
    (Accord.Obj_validate_shape4.f1 b).toNat = shape4Word b := by
  unfold Accord.Obj_validate_shape4.f1 shape4Word
  have h0 : (Accord.getU8 b 0).toNat < 256 := (Accord.getU8 b 0).toNat_lt
  have h1 : (Accord.getU8 b 1).toNat < 256 := (Accord.getU8 b 1).toNat_lt
  have h2 : (Accord.getU8 b 2).toNat < 256 := (Accord.getU8 b 2).toNat_lt
  have h3 : (Accord.getU8 b 3).toNat < 256 := (Accord.getU8 b 3).toNat_lt
  simp only [UInt64.toNat_add, UInt8.toNat_toUInt64,
    u8_shl_toNat _ 8 (by omega), u8_shl_toNat _ 16 (by omega), u8_shl_toNat _ 24 (by omega)]
  omega

private theorem u64_and_mask_toNat (x : UInt64) (k : Nat) (hk : k < 64) :
    (x &&& UInt64.ofNat (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hlt : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [UInt64.toNat_and, u64_ofNat_toNat _ hlt, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr_toNat (x : UInt64) (s : Nat) (hs : s < 64) :
    (x >>> UInt64.ofNat s).toNat = x.toNat / 2 ^ s := by
  rw [UInt64.toNat_shiftRight, u64_ofNat_toNat s (by omega), Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]

private theorem ite_zero_eq_one_iff {c : Bool} {rest : UInt64} :
    (if c = true then (0 : UInt64) else rest) = 1 ↔ c = false ∧ rest = 1 := by
  cases c <;> simp

private theorem shape4_chain_iff (rsv d h0 h1 h2 h3 : Nat) :
    (rsv = 0 ∧ (¬(h0 < 1) ∧ ¬(40 < h0)) ∧
     (¬(2 ≤ d) ∨ ¬(h1 < 1) ∧ ¬(40 < h1)) ∧ (¬(d < 2) ∨ h1 = 0) ∧
     (¬(3 ≤ d) ∨ ¬(h2 < 1) ∧ ¬(40 < h2)) ∧ (¬(d < 3) ∨ h2 = 0) ∧
     (¬(4 ≤ d) ∨ ¬(h3 < 1) ∧ ¬(40 < h3)) ∧ (¬(d < 4) ∨ h3 = 0) ∧
     (¬(h0 + h1 + h2 + h3 < 8) ∧ ¬(40 < h0 + h1 + h2 + h3))) ↔
    (rsv = 0 ∧ (1 ≤ h0 ∧ h0 ≤ 40) ∧
     (if d ≥ 2 then 1 ≤ h1 ∧ h1 ≤ 40 else h1 = 0) ∧
     (if d ≥ 3 then 1 ≤ h2 ∧ h2 ≤ 40 else h2 = 0) ∧
     (if d ≥ 4 then 1 ≤ h3 ∧ h3 ≤ 40 else h3 = 0) ∧
     (8 ≤ h0 + h1 + h2 + h3 ∧ h0 + h1 + h2 + h3 ≤ 40)) := by
  constructor
  · rintro ⟨c1, ⟨c3a, c3b⟩, c4, c5, c6, c7, c8, c9, ⟨c10a, c10b⟩⟩
    refine ⟨c1, ⟨by omega, by omega⟩, ?_, ?_, ?_, ⟨by omega, by omega⟩⟩
    · split
      · rcases c4 with h | ⟨h1a, h1b⟩ <;> omega
      · rcases c5 with h | h <;> omega
    · split
      · rcases c6 with h | ⟨h2a, h2b⟩ <;> omega
      · rcases c7 with h | h <;> omega
    · split
      · rcases c8 with h | ⟨h3a, h3b⟩ <;> omega
      · rcases c9 with h | h <;> omega
  · rintro ⟨r1, ⟨r3a, r3b⟩, r4, r5, r6, ⟨r7a, r7b⟩⟩
    refine ⟨r1, ⟨by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨by omega, by omega⟩⟩
    · by_cases hd : d ≥ 2
      · simp only [hd, ↓reduceIte] at r4; right; exact ⟨by omega, by omega⟩
      · left; omega
    · by_cases hd : d ≥ 2
      · left; omega
      · simp only [hd, ↓reduceIte] at r4; right; exact r4
    · by_cases hd : d ≥ 3
      · simp only [hd, ↓reduceIte] at r5; right; exact ⟨by omega, by omega⟩
      · left; omega
    · by_cases hd : d ≥ 3
      · left; omega
      · simp only [hd, ↓reduceIte] at r5; right; exact r5
    · by_cases hd : d ≥ 4
      · simp only [hd, ↓reduceIte] at r6; right; exact ⟨by omega, by omega⟩
      · left; omega
    · by_cases hd : d ≥ 4
      · left; omega
      · simp only [hd, ↓reduceIte] at r6; right; exact r6

/-- Machine-extracted `validate_shape4.o` `.accord` contract ≡ normative BLINCS (`rev 2026-12-23`) 26-bit `shape4` validity on all 2^32 4-byte headers! -/
theorem accord_validate_shape4_iff (b : List UInt8) :
    Accord.Obj_validate_shape4.f0 b = 1 ↔ NormativeShape4Valid b := by
  unfold Accord.Obj_validate_shape4.f0 NormativeShape4Valid
  have hv0 : (Accord.Obj_validate_shape4.f1 b).toNat = shape4Word b := f1_toNat b
  generalize Accord.Obj_validate_shape4.f1 b = v0 at hv0 ⊢
  rw [← hv0]
  have hv1 : (v0 >>> UInt64.ofNat 26).toNat = v0.toNat / 2 ^ 26 := u64_shr_toNat v0 26 (by omega)
  have hv2 : ((v0 &&& (3 : UInt64)) + (1 : UInt64)).toNat = v0.toNat % 4 + 1 := by
    have h3 : (v0 &&& (3 : UInt64)).toNat = v0.toNat % 4 := by
      rw [show (3 : UInt64) = UInt64.ofNat (2 ^ 2 - 1) by decide]
      exact u64_and_mask_toNat v0 2 (by omega)
    rw [UInt64.toNat_add, h3]; change (v0.toNat % 4 + 1) % 2 ^ 64 = _; omega
  have hv5 : ((v0 >>> UInt64.ofNat 2) &&& (63 : UInt64)).toNat = (v0.toNat / 4) % 64 := by
    rw [show (63 : UInt64) = UInt64.ofNat (2 ^ 6 - 1) by decide,
      u64_and_mask_toNat _ 6 (by omega), u64_shr_toNat v0 2 (by omega)]
  have hv6 : ((v0 >>> UInt64.ofNat 8) &&& (63 : UInt64)).toNat = (v0.toNat / 256) % 64 := by
    rw [show (63 : UInt64) = UInt64.ofNat (2 ^ 6 - 1) by decide,
      u64_and_mask_toNat _ 6 (by omega), u64_shr_toNat v0 8 (by omega)]
  have hv7 : ((v0 >>> UInt64.ofNat 14) &&& (63 : UInt64)).toNat = (v0.toNat / 16384) % 64 := by
    rw [show (63 : UInt64) = UInt64.ofNat (2 ^ 6 - 1) by decide,
      u64_and_mask_toNat _ 6 (by omega), u64_shr_toNat v0 14 (by omega)]
  have hv8 : ((v0 >>> UInt64.ofNat 20) &&& (63 : UInt64)).toNat = (v0.toNat / 1048576) % 64 := by
    rw [show (63 : UInt64) = UInt64.ofNat (2 ^ 6 - 1) by decide,
      u64_and_mask_toNat _ 6 (by omega), u64_shr_toNat v0 20 (by omega)]
  have hv9 : (((((v0 >>> UInt64.ofNat 2) &&& (63 : UInt64)) +
      ((v0 >>> UInt64.ofNat 8) &&& (63 : UInt64))) +
      ((v0 >>> UInt64.ofNat 14) &&& (63 : UInt64))) +
      ((v0 >>> UInt64.ofNat 20) &&& (63 : UInt64))).toNat =
      (v0.toNat / 4) % 64 + (v0.toNat / 256) % 64 +
      (v0.toNat / 16384) % 64 + (v0.toNat / 1048576) % 64 := by
    simp only [UInt64.toNat_add, hv5, hv6, hv7, hv8]; omega
  dsimp only
  simp only [ite_zero_eq_one_iff, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, ne_eq, Decidable.not_not]
  simp only [gt_iff_lt, ge_iff_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    ← UInt64.toNat_inj, hv1, hv2, hv5, hv6, hv7, hv8, hv9]
  have h0n : (0 : UInt64).toNat = 0 := rfl
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have h2n : (2 : UInt64).toNat = 2 := rfl
  have h3n : (3 : UInt64).toNat = 3 := rfl
  have h4n : (4 : UInt64).toNat = 4 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  simp only [h0n, h1n, h2n, h3n, h4n, h8n, h40n, and_true]
  exact shape4_chain_iff (v0.toNat / 2 ^ 26) (v0.toNat % 4 + 1)
    ((v0.toNat / 4) % 64) ((v0.toNat / 256) % 64) ((v0.toNat / 16384) % 64) ((v0.toNat / 1048576) % 64)

/-- Core Default `shape4 = 0x00038a26` (`[9, 10, 14]`) is accepted by `validate_shape4.o`. -/
theorem accord_validate_shape4_core_default :
    Accord.Obj_validate_shape4.f0 [0x26, 0x8a, 0x03, 0x00] = 1 := by
  decide

/-! ### 3. `parse_x32.o` — Exact Byte-Indexed FORS Indices & 40-Bit `J_slot` -/

theorem accord_parse_x32_exact (x : List UInt8) (i : Nat) (hi : i < 16) :
    Accord.getU8 (Accord.Obj_parse_x32.f0 x) (2 * i) = Accord.getU8 x i ∧
    Accord.getU8 (Accord.Obj_parse_x32.f0 x) (2 * i + 1) = 0 := by
  unfold Accord.Obj_parse_x32.f0 Accord.Obj_parse_x32.f1 Accord.getU8
  constructor
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp

theorem accord_parse_x32_j_exact (x : List UInt8) :
    (Accord.Obj_parse_x32.f2 x).toNat =
      (Accord.getU8 x 16).toNat +
      (Accord.getU8 x 17).toNat * 2 ^ 8 +
      (Accord.getU8 x 18).toNat * 2 ^ 16 +
      (Accord.getU8 x 19).toNat * 2 ^ 24 +
      (Accord.getU8 x 20).toNat * 2 ^ 32 := by
  unfold Accord.Obj_parse_x32.f2
  have h16 : (Accord.getU8 x 16).toNat < 256 := (Accord.getU8 x 16).toNat_lt
  have h17 : (Accord.getU8 x 17).toNat < 256 := (Accord.getU8 x 17).toNat_lt
  have h18 : (Accord.getU8 x 18).toNat < 256 := (Accord.getU8 x 18).toNat_lt
  have h19 : (Accord.getU8 x 19).toNat < 256 := (Accord.getU8 x 19).toNat_lt
  have h20 : (Accord.getU8 x 20).toNat < 256 := (Accord.getU8 x 20).toNat_lt
  simp only [UInt64.toNat_add, UInt8.toNat_toUInt64,
    u8_shl_toNat _ 8 (by omega), u8_shl_toNat _ 16 (by omega),
    u8_shl_toNat _ 24 (by omega), u8_shl_toNat _ 32 (by omega)]
  omega

#print axioms accord_ct_eq16_iff
#print axioms accord_validate_shape4_iff
#print axioms accord_parse_x32_exact
#print axioms accord_parse_x32_j_exact

end BlincsAccordBridge
