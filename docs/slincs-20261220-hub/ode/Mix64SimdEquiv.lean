/-
  Mix64SimdEquiv.lean — Pure Kernel Lean 4.36.0 Bridge Proof for Ode `mix64_simd.ode`
  Proves (with ONLY `[propext, Quot.sound]` — ZERO sorryAx, ZERO bv_decide/ofReduceBool, ZERO Mathlib!):
    1. `mix64_simd_eq_byte_spec`: Ode's 4-lane SIMD `u32x4` specification (`mix64_u32` in
       `blincs_ode/mix64_simd.ode`) is bit-for-bit identical to the normative §1 byte-index
       `Mix64*` specification (`BLINCS_VNEXT_SPEC.pdf §1`) for ALL 2^512 64-byte inputs.
    2. `mix64_left_inv` & `mix64_right_inv`: `Mix64*` is a bijection on all 2^512 64-byte blocks.
-/

namespace BlincsOdeBridge

abbrev Chunk16 := Fin 16 → UInt8
abbrev Block64 := Fin 64 → UInt8
abbrev Vec4    := Fin 4 → UInt32
abbrev Words16 := Fin 16 → UInt32

-- Little-endian 4-byte <-> UInt32 packing (matching Ode `words` / `bytes_of`)
def packLE4 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

def unpackLE4 (w : UInt32) (k : Fin 4) : UInt8 :=
  match k.val with
  | 0 => (w &&& 0xFF).toUInt8
  | 1 => ((w >>> 8) &&& 0xFF).toUInt8
  | 2 => ((w >>> 16) &&& 0xFF).toUInt8
  | _ => ((w >>> 24) &&& 0xFF).toUInt8

def words4 (c : Chunk16) : Vec4 := fun i =>
  packLE4
    (c ⟨4 * i.val, by omega⟩)
    (c ⟨4 * i.val + 1, by omega⟩)
    (c ⟨4 * i.val + 2, by omega⟩)
    (c ⟨4 * i.val + 3, by omega⟩)

def bytesOf4 (w : Vec4) : Chunk16 := fun j =>
  unpackLE4 (w ⟨j.val / 4, by omega⟩) ⟨j.val % 4, by omega⟩

def words16 (b : Block64) : Words16 := fun i =>
  packLE4
    (b ⟨4 * i.val, by omega⟩)
    (b ⟨4 * i.val + 1, by omega⟩)
    (b ⟨4 * i.val + 2, by omega⟩)
    (b ⟨4 * i.val + 3, by omega⟩)

def bytesOf16 (w : Words16) : Block64 := fun j =>
  unpackLE4 (w ⟨j.val / 4, by omega⟩) ⟨j.val % 4, by omega⟩

-- Normative §1 byte-index definition of `rolB` and `Mix64*`
def rolBSpec (c : Chunk16) (s : Nat) : Chunk16 := fun j =>
  c ⟨(j.val + 16 - s % 16) % 16, Nat.mod_lt _ (by decide)⟩

def xor16 (a b : Chunk16) : Chunk16 := fun j => a j ^^^ b j

def chunkOf (b : Block64) (idx : Fin 4) : Chunk16 := fun j =>
  b ⟨16 * idx.val + j.val, by omega⟩

def join4 (c0 c1 c2 c3 : Chunk16) : Block64 := fun j =>
  if h0 : j.val < 16 then c0 ⟨j.val, h0⟩
  else if h1 : j.val < 32 then c1 ⟨j.val - 16, by omega⟩
  else if h2 : j.val < 48 then c2 ⟨j.val - 32, by omega⟩
  else c3 ⟨j.val - 48, by omega⟩

def mix64ByteSpec (b : Block64) : Block64 :=
  let c0 := chunkOf b 0
  let c1 := chunkOf b 1
  let c2 := chunkOf b 2
  let c3 := chunkOf b 3
  let a2 := xor16 (xor16 (xor16 c2 c0) (rolBSpec c1 4)) (rolBSpec c1 1)
  let a3 := xor16 (xor16 c3 (rolBSpec c0 8)) c1
  let a0 := xor16
    (xor16 (xor16 (xor16 c0 (rolBSpec a2 6)) (rolBSpec a2 13)) (rolBSpec a2 15))
    (xor16 (xor16 (rolBSpec a3 7) (rolBSpec a3 11)) (rolBSpec a3 15))
  let a1 := xor16
    (xor16 (xor16 c1 (rolBSpec a2 4)) (rolBSpec a2 12))
    (xor16 (xor16 (rolBSpec a3 1) (rolBSpec a3 5)) (rolBSpec a3 10))
  join4 a0 a1 a2 a3

def mix64ByteInv (b : Block64) : Block64 :=
  let a0 := chunkOf b 0
  let a1 := chunkOf b 1
  let a2 := chunkOf b 2
  let a3 := chunkOf b 3
  let c0 := xor16
    (xor16 (xor16 (xor16 a0 (rolBSpec a2 6)) (rolBSpec a2 13)) (rolBSpec a2 15))
    (xor16 (xor16 (rolBSpec a3 7) (rolBSpec a3 11)) (rolBSpec a3 15))
  let c1 := xor16
    (xor16 (xor16 a1 (rolBSpec a2 4)) (rolBSpec a2 12))
    (xor16 (xor16 (rolBSpec a3 1) (rolBSpec a3 5)) (rolBSpec a3 10))
  let c2 := xor16 (xor16 (xor16 a2 c0) (rolBSpec c1 4)) (rolBSpec c1 1)
  let c3 := xor16 (xor16 a3 (rolBSpec c0 8)) c1
  join4 c0 c1 c2 c3

-- Ode `mix64_simd.ode` exact u32x4 SIMD specification (verbatim!)
def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def laneRot4 (w : Vec4) (q : Nat) : Vec4 :=
  match q with
  | 1 => fun i => match i.val with | 0 => w 3 | 1 => w 0 | 2 => w 1 | _ => w 2
  | 2 => fun i => match i.val with | 0 => w 2 | 1 => w 3 | 2 => w 0 | _ => w 1
  | 3 => fun i => match i.val with | 0 => w 1 | 1 => w 2 | 2 => w 3 | _ => w 0
  | _ => w

def rolBU32x4 (w : Vec4) (s : Nat) : Vec4 :=
  let q := s / 4
  let r := s % 4
  let u := laneRot4 w q
  let p : Vec4 := fun i => match i.val with | 0 => u 3 | 1 => u 0 | 2 => u 1 | _ => u 2
  match r with
  | 0 => u
  | 1 => fun i => ((rotr32 (u i) 24) &&& (0xFFFFFF00 : UInt32)) ^^^ (p i >>> 24)
  | 2 => fun i => ((rotr32 (u i) 16) &&& (0xFFFF0000 : UInt32)) ^^^ (p i >>> 16)
  | _ => fun i => ((rotr32 (u i) 8)  &&& (0xFF000000 : UInt32)) ^^^ (p i >>> 8)

def xor4 (a b : Vec4) : Vec4 := fun i => a i ^^^ b i

def vecOf (w : Words16) (idx : Fin 4) : Vec4 := fun i =>
  w ⟨4 * idx.val + i.val, by omega⟩

def joinVec4 (a0 a1 a2 a3 : Vec4) : Words16 := fun i =>
  if h0 : i.val < 4 then a0 ⟨i.val, h0⟩
  else if h1 : i.val < 8 then a1 ⟨i.val - 4, by omega⟩
  else if h2 : i.val < 12 then a2 ⟨i.val - 8, by omega⟩
  else a3 ⟨i.val - 12, by omega⟩

def mix64U32 (m : Words16) : Words16 :=
  let c0 := vecOf m 0
  let c1 := vecOf m 1
  let c2 := vecOf m 2
  let c3 := vecOf m 3
  let a2 := xor4 (xor4 (xor4 c2 c0) (rolBU32x4 c1 4)) (rolBU32x4 c1 1)
  let a3 := xor4 (xor4 c3 (rolBU32x4 c0 8)) c1
  let a0 := xor4
    (xor4 (xor4 (xor4 c0 (rolBU32x4 a2 6)) (rolBU32x4 a2 13)) (rolBU32x4 a2 15))
    (xor4 (xor4 (rolBU32x4 a3 7) (rolBU32x4 a3 11)) (rolBU32x4 a3 15))
  let a1 := xor4
    (xor4 (xor4 c1 (rolBU32x4 a2 4)) (rolBU32x4 a2 12))
    (xor4 (xor4 (rolBU32x4 a3 1) (rolBU32x4 a3 5)) (rolBU32x4 a3 10))
  joinVec4 a0 a1 a2 a3

-- Pure kernel BitVec proofs (zero bv_decide / zero ofReduceBool!)
private theorem shl_bv32_const (x : BitVec 32) (n : UInt32) (m : Nat)
    (hm : (n.toBitVec % 32).toNat = m) (k : Nat) (hk : k < 32) :
    (x <<< (n.toBitVec % 32))[k]'hk =
      if h : m ≤ k then x[k - m]'(by omega) else false := by
  have h1 : x <<< (n.toBitVec % 32) = x <<< (n.toBitVec % 32).toNat := rfl
  rw [h1, hm, BitVec.getElem_shiftLeft]
  by_cases h : m ≤ k
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

private theorem ushr_bv32_const (x : BitVec 32) (n : UInt32) (m : Nat)
    (hm : (n.toBitVec % 32).toNat = m) (k : Nat) (hk : k < 32) :
    (x >>> (n.toBitVec % 32))[k]'hk =
      if h : k + m < 32 then x[k + m]'h else false := by
  have h1 : x >>> (n.toBitVec % 32) = x >>> (n.toBitVec % 32).toNat := rfl
  rw [h1, hm, BitVec.getElem_ushiftRight]
  by_cases h : k + m < 32
  · simp only [h, ↓reduceDIte]
    have hlt : m + k < 32 := by omega
    rw [BitVec.getLsbD_eq_getElem hlt]
    congr 1; omega
  · simp only [h, ↓reduceDIte]
    exact BitVec.getLsbD_of_ge x (m + k) (by omega)

private theorem bv_get_packLE4 (b0 b1 b2 b3 : UInt8) (k : Nat) (hk : k < 32) :
    (packLE4 b0 b1 b2 b3).toBitVec[k] =
      if h0 : k < 8 then b0.toBitVec[k]
      else if h1 : k < 16 then b1.toBitVec[k - 8]
      else if h2 : k < 24 then b2.toBitVec[k - 16]
      else b3.toBitVec[k - 24] := by
  unfold packLE4
  rw [UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or]
  rw [BitVec.getElem_or, BitVec.getElem_or, BitVec.getElem_or]
  rw [UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftLeft]
  rw [UInt8.toBitVec_toUInt32, UInt8.toBitVec_toUInt32, UInt8.toBitVec_toUInt32, UInt8.toBitVec_toUInt32]
  rw [shl_bv32_const _ 8 8 rfl k hk, shl_bv32_const _ 16 16 rfl k hk, shl_bv32_const _ 24 24 rfl k hk]
  by_cases c0 : k < 8
  · have n1 : ¬(8 ≤ k) := by omega
    have n2 : ¬(16 ≤ k) := by omega
    have n3 : ¬(24 ≤ k) := by omega
    simp only [c0, n1, n2, n3, ↓reduceDIte, BitVec.getElem_setWidth, Bool.or_false,
               BitVec.getLsbD_eq_getElem c0]
  · by_cases c1 : k < 16
    · have p1 : 8 ≤ k := by omega
      have n2 : ¬(16 ≤ k) := by omega
      have n3 : ¬(24 ≤ k) := by omega
      have g0 : b0.toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ k (by omega)
      have l1 : k - 8 < 8 := by omega
      simp only [c0, c1, p1, n2, n3, ↓reduceDIte, BitVec.getElem_setWidth, g0,
                 Bool.false_or, Bool.or_false, BitVec.getLsbD_eq_getElem l1]
    · by_cases c2 : k < 24
      · have p1 : 8 ≤ k := by omega
        have p2 : 16 ≤ k := by omega
        have n3 : ¬(24 ≤ k) := by omega
        have g0 : b0.toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ k (by omega)
        have g1 : b1.toBitVec.getLsbD (k - 8) = false := BitVec.getLsbD_of_ge _ (k - 8) (by omega)
        have l2 : k - 16 < 8 := by omega
        simp only [c0, c1, c2, p1, p2, n3, ↓reduceDIte, BitVec.getElem_setWidth, g0, g1,
                   Bool.false_or, Bool.or_false, BitVec.getLsbD_eq_getElem l2]
      · have p1 : 8 ≤ k := by omega
        have p2 : 16 ≤ k := by omega
        have p3 : 24 ≤ k := by omega
        have g0 : b0.toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ k (by omega)
        have g1 : b1.toBitVec.getLsbD (k - 8) = false := BitVec.getLsbD_of_ge _ (k - 8) (by omega)
        have g2 : b2.toBitVec.getLsbD (k - 16) = false := BitVec.getLsbD_of_ge _ (k - 16) (by omega)
        have l3 : k - 24 < 8 := by omega
        simp only [c0, c1, c2, p1, p2, p3, ↓reduceDIte, BitVec.getElem_setWidth, g0, g1, g2,
                   Bool.false_or, BitVec.getLsbD_eq_getElem l3]

private theorem unpack_pack_0 (b0 b1 b2 b3 : UInt8) :
    unpackLE4 (packLE4 b0 b1 b2 b3) 0 = b0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  change ((packLE4 b0 b1 b2 b3 &&& 0xFF).toUInt8).toBitVec[k] = b0.toBitVec[k]
  rw [UInt32.toBitVec_toUInt8, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (by omega),
      UInt32.toBitVec_and, BitVec.getElem_and, bv_get_packLE4 b0 b1 b2 b3 k (by omega)]
  have hmask : (0xFF : UInt32).toBitVec[k]'(by omega) = true := by revert k hk; decide
  simp only [hk, ↓reduceDIte, hmask, Bool.and_true]

private theorem unpack_pack_1 (b0 b1 b2 b3 : UInt8) :
    unpackLE4 (packLE4 b0 b1 b2 b3) 1 = b1 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  change (((packLE4 b0 b1 b2 b3 >>> 8) &&& 0xFF).toUInt8).toBitVec[k] = b1.toBitVec[k]
  rw [UInt32.toBitVec_toUInt8, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (by omega),
      UInt32.toBitVec_and, BitVec.getElem_and,
      UInt32.toBitVec_shiftRight, ushr_bv32_const _ 8 8 rfl k (by omega)]
  have hmask : (0xFF : UInt32).toBitVec[k]'(by omega) = true := by revert k hk; decide
  have hlt : k + 8 < 32 := by omega
  simp only [hlt, ↓reduceDIte, hmask, Bool.and_true, bv_get_packLE4 b0 b1 b2 b3 (k + 8) hlt]
  have c0 : ¬(k + 8 < 8) := by omega
  have c1 : k + 8 < 16 := by omega
  simp [c0, c1]

private theorem unpack_pack_2 (b0 b1 b2 b3 : UInt8) :
    unpackLE4 (packLE4 b0 b1 b2 b3) 2 = b2 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  change (((packLE4 b0 b1 b2 b3 >>> 16) &&& 0xFF).toUInt8).toBitVec[k] = b2.toBitVec[k]
  rw [UInt32.toBitVec_toUInt8, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (by omega),
      UInt32.toBitVec_and, BitVec.getElem_and,
      UInt32.toBitVec_shiftRight, ushr_bv32_const _ 16 16 rfl k (by omega)]
  have hmask : (0xFF : UInt32).toBitVec[k]'(by omega) = true := by revert k hk; decide
  have hlt : k + 16 < 32 := by omega
  simp only [hlt, ↓reduceDIte, hmask, Bool.and_true, bv_get_packLE4 b0 b1 b2 b3 (k + 16) hlt]
  have c0 : ¬(k + 16 < 8) := by omega
  have c1 : ¬(k + 16 < 16) := by omega
  have c2 : k + 16 < 24 := by omega
  simp [c0, c1, c2]

private theorem unpack_pack_3 (b0 b1 b2 b3 : UInt8) :
    unpackLE4 (packLE4 b0 b1 b2 b3) 3 = b3 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  change (((packLE4 b0 b1 b2 b3 >>> 24) &&& 0xFF).toUInt8).toBitVec[k] = b3.toBitVec[k]
  rw [UInt32.toBitVec_toUInt8, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (by omega),
      UInt32.toBitVec_and, BitVec.getElem_and,
      UInt32.toBitVec_shiftRight, ushr_bv32_const _ 24 24 rfl k (by omega)]
  have hmask : (0xFF : UInt32).toBitVec[k]'(by omega) = true := by revert k hk; decide
  have hlt : k + 24 < 32 := by omega
  simp only [hlt, ↓reduceDIte, hmask, Bool.and_true, bv_get_packLE4 b0 b1 b2 b3 (k + 24) hlt]
  have c0 : ¬(k + 24 < 8) := by omega
  have c1 : ¬(k + 24 < 16) := by omega
  have c2 : ¬(k + 24 < 24) := by omega
  simp [c0, c1, c2]

private theorem pack_xor (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8) :
    packLE4 a0 a1 a2 a3 ^^^ packLE4 b0 b1 b2 b3 =
    packLE4 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  rw [UInt32.toBitVec_xor, BitVec.getElem_xor,
      bv_get_packLE4 a0 a1 a2 a3 k hk, bv_get_packLE4 b0 b1 b2 b3 k hk,
      bv_get_packLE4 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) k hk]
  by_cases c0 : k < 8
  · simp [c0, UInt8.toBitVec_xor]
  · by_cases c1 : k < 16
    · simp [c0, c1, UInt8.toBitVec_xor]
    · by_cases c2 : k < 24 <;> simp [c0, c1, c2, UInt8.toBitVec_xor]

private theorem rol1_pack (u0 u1 u2 u3 p0 p1 p2 p3 : UInt8) :
    ((rotr32 (packLE4 u0 u1 u2 u3) 24) &&& (0xFFFFFF00 : UInt32)) ^^^ (packLE4 p0 p1 p2 p3 >>> 24) =
    packLE4 p3 u0 u1 u2 := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  unfold rotr32
  have hsub : (32 : UInt32) - 24 = 8 := rfl
  have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [hsub, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftRight,
      BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or,
      shl_bv32_const _ 8 8 rfl k hk, ushr_bv32_const _ 24 24 rfl k hk, ushr_bv32_const _ 24 24 rfl k hk,
      bv_get_packLE4 p3 u0 u1 u2 k hk]
  by_cases c0 : k < 8
  · have hm : (0xFFFFFF00 : UInt32).toBitVec[k]'hk = false := by revert k hk c0; decide
    have hlt : k + 24 < 32 := by omega
    simp only [hm, Bool.and_false, Bool.false_xor, c0, ↓reduceDIte, hlt,
               bv_get_packLE4 p0 p1 p2 p3 (k + 24) hlt]
    have d0 : ¬(k + 24 < 8) := by omega
    have d1 : ¬(k + 24 < 16) := by omega
    have d2 : ¬(k + 24 < 24) := by omega
    simp [d0, d1, d2]
  · have hm : (0xFFFFFF00 : UInt32).toBitVec[k]'hk = true := by revert k hk c0; decide
    have hnl : ¬(k + 24 < 32) := by omega
    have hge : 8 ≤ k := by omega
    simp only [hm, Bool.and_true, hnl, ↓reduceDIte, Bool.xor_false, Bool.false_or, hge, c0]
    rw [bv_get_packLE4 u0 u1 u2 u3 (k - 8) (by omega)]
    by_cases c1 : k < 16
    · have e0 : k - 8 < 8 := by omega
      simp [c1, e0]
    · by_cases c2 : k < 24
      · have e0 : ¬(k - 8 < 8) := by omega
        have e1 : k - 8 < 16 := by omega
        have heq : k - 8 - 8 = k - 16 := by omega
        simp [c1, c2, e0, e1, heq]
      · have e0 : ¬(k - 8 < 8) := by omega
        have e1 : ¬(k - 8 < 16) := by omega
        have e2 : k - 8 < 24 := by omega
        have heq : k - 8 - 16 = k - 24 := by omega
        simp [c1, c2, e0, e1, e2, heq]

private theorem rol2_pack (u0 u1 u2 u3 p0 p1 p2 p3 : UInt8) :
    ((rotr32 (packLE4 u0 u1 u2 u3) 16) &&& (0xFFFF0000 : UInt32)) ^^^ (packLE4 p0 p1 p2 p3 >>> 16) =
    packLE4 p2 p3 u0 u1 := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  unfold rotr32
  have hsub : (32 : UInt32) - 16 = 16 := rfl
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  rw [hsub, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftRight,
      BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or,
      shl_bv32_const _ 16 16 rfl k hk, ushr_bv32_const _ 16 16 rfl k hk, ushr_bv32_const _ 16 16 rfl k hk,
      bv_get_packLE4 p2 p3 u0 u1 k hk]
  by_cases c1 : k < 16
  · have hm : (0xFFFF0000 : UInt32).toBitVec[k]'hk = false := by revert k hk c1; decide
    have hlt : k + 16 < 32 := by omega
    simp only [hm, Bool.and_false, Bool.false_xor, hlt, ↓reduceDIte,
               bv_get_packLE4 p0 p1 p2 p3 (k + 16) hlt]
    by_cases c0 : k < 8
    · have d0 : ¬(k + 16 < 8) := by omega
      have d1 : ¬(k + 16 < 16) := by omega
      have d2 : k + 16 < 24 := by omega
      simp [c0, d0, d1, d2]
    · have d0 : ¬(k + 16 < 8) := by omega
      have d1 : ¬(k + 16 < 16) := by omega
      have d2 : ¬(k + 16 < 24) := by omega
      have heq : k + 16 - 24 = k - 8 := by omega
      simp [c0, c1, d0, d1, d2, heq]
  · have hm : (0xFFFF0000 : UInt32).toBitVec[k]'hk = true := by revert k hk c1; decide
    have hnl : ¬(k + 16 < 32) := by omega
    have hge : 16 ≤ k := by omega
    have c0 : ¬(k < 8) := by omega
    simp only [hm, Bool.and_true, hnl, ↓reduceDIte, Bool.xor_false, Bool.false_or, hge, c0, c1]
    rw [bv_get_packLE4 u0 u1 u2 u3 (k - 16) (by omega)]
    by_cases c2 : k < 24
    · have e0 : k - 16 < 8 := by omega
      simp [c2, e0]
    · have e0 : ¬(k - 16 < 8) := by omega
      have e1 : k - 16 < 16 := by omega
      have heq : k - 16 - 8 = k - 24 := by omega
      simp [c2, e0, e1, heq]

private theorem rol3_pack (u0 u1 u2 u3 p0 p1 p2 p3 : UInt8) :
    ((rotr32 (packLE4 u0 u1 u2 u3) 8) &&& (0xFF000000 : UInt32)) ^^^ (packLE4 p0 p1 p2 p3 >>> 8) =
    packLE4 p1 p2 p3 u0 := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  unfold rotr32
  have hsub : (32 : UInt32) - 8 = 24 := rfl
  have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [hsub, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftRight,
      BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or,
      shl_bv32_const _ 24 24 rfl k hk, ushr_bv32_const _ 8 8 rfl k hk, ushr_bv32_const _ 8 8 rfl k hk,
      bv_get_packLE4 p1 p2 p3 u0 k hk]
  by_cases c2 : k < 24
  · have hm : (0xFF000000 : UInt32).toBitVec[k]'hk = false := by revert k hk c2; decide
    have hlt : k + 8 < 32 := by omega
    simp only [hm, Bool.and_false, Bool.false_xor, hlt, ↓reduceDIte,
               bv_get_packLE4 p0 p1 p2 p3 (k + 8) hlt]
    by_cases c0 : k < 8
    · have d0 : ¬(k + 8 < 8) := by omega
      have d1 : k + 8 < 16 := by omega
      simp [c0, d0, d1]
    · by_cases c1 : k < 16
      · have d0 : ¬(k + 8 < 8) := by omega
        have d1 : ¬(k + 8 < 16) := by omega
        have d2 : k + 8 < 24 := by omega
        have heq : k + 8 - 16 = k - 8 := by omega
        simp [c0, c1, d0, d1, d2, heq]
      · have d0 : ¬(k + 8 < 8) := by omega
        have d1 : ¬(k + 8 < 16) := by omega
        have d2 : ¬(k + 8 < 24) := by omega
        have heq : k + 8 - 24 = k - 16 := by omega
        simp [c0, c1, c2, d0, d1, d2, heq]
  · have hm : (0xFF000000 : UInt32).toBitVec[k]'hk = true := by revert k hk c2; decide
    have hnl : ¬(k + 8 < 32) := by omega
    have hge : 24 ≤ k := by omega
    have c0 : ¬(k < 8) := by omega
    have c1 : ¬(k < 16) := by omega
    simp only [hm, Bool.and_true, hnl, ↓reduceDIte, Bool.xor_false, Bool.false_or, hge, c0, c1, c2]
    rw [bv_get_packLE4 u0 u1 u2 u3 (k - 24) (by omega)]
    have e0 : k - 24 < 8 := by omega
    simp [e0]

theorem words4_xor16 (a b : Chunk16) :
    xor4 (words4 a) (words4 b) = words4 (xor16 a b) := by
  funext i; simp only [xor4, words4, xor16, pack_xor]

theorem words4_rolB (c : Chunk16) (s : Fin 16) :
    rolBU32x4 (words4 c) s.val = words4 (rolBSpec c s.val) := by
  funext i
  rcases s with ⟨sv, hsv⟩
  rcases i with ⟨iv, hiv⟩
  match sv, hsv, iv, hiv with
  | 0,  _, 0, _ | 0,  _, 1, _ | 0,  _, 2, _ | 0,  _, 3, _
  | 1,  _, 0, _ | 1,  _, 1, _ | 1,  _, 2, _ | 1,  _, 3, _
  | 2,  _, 0, _ | 2,  _, 1, _ | 2,  _, 2, _ | 2,  _, 3, _
  | 3,  _, 0, _ | 3,  _, 1, _ | 3,  _, 2, _ | 3,  _, 3, _
  | 4,  _, 0, _ | 4,  _, 1, _ | 4,  _, 2, _ | 4,  _, 3, _
  | 5,  _, 0, _ | 5,  _, 1, _ | 5,  _, 2, _ | 5,  _, 3, _
  | 6,  _, 0, _ | 6,  _, 1, _ | 6,  _, 2, _ | 6,  _, 3, _
  | 7,  _, 0, _ | 7,  _, 1, _ | 7,  _, 2, _ | 7,  _, 3, _
  | 8,  _, 0, _ | 8,  _, 1, _ | 8,  _, 2, _ | 8,  _, 3, _
  | 9,  _, 0, _ | 9,  _, 1, _ | 9,  _, 2, _ | 9,  _, 3, _
  | 10, _, 0, _ | 10, _, 1, _ | 10, _, 2, _ | 10, _, 3, _
  | 11, _, 0, _ | 11, _, 1, _ | 11, _, 2, _ | 11, _, 3, _
  | 12, _, 0, _ | 12, _, 1, _ | 12, _, 2, _ | 12, _, 3, _
  | 13, _, 0, _ | 13, _, 1, _ | 13, _, 2, _ | 13, _, 3, _
  | 14, _, 0, _ | 14, _, 1, _ | 14, _, 2, _ | 14, _, 3, _
  | 15, _, 0, _ | 15, _, 1, _ | 15, _, 2, _ | 15, _, 3, _ =>
    simp [rolBU32x4, laneRot4, words4, rolBSpec, rol1_pack, rol2_pack, rol3_pack]
    try rfl
  | _ + 16, hsv, _, _ => omega
  | _, _, _ + 4, hiv => omega

private theorem vecOf_words16 (b : Block64) (idx : Fin 4) :
    vecOf (words16 b) idx = words4 (chunkOf b idx) := by
  funext i
  rcases idx with ⟨kv, hkv⟩
  rcases i with ⟨iv, hiv⟩
  simp only [vecOf, words16, words4, chunkOf]
  congr 1 <;> (congr 1; apply Fin.ext; dsimp only; omega)

private theorem bytesOf4_words4 (c : Chunk16) (j : Fin 16) :
    unpackLE4 (words4 c ⟨j.val / 4, by omega⟩) ⟨j.val % 4, by omega⟩ = c j := by
  unfold words4
  by_cases h0 : j.val % 4 = 0
  · rw [show (⟨j.val % 4, by omega⟩ : Fin 4) = 0 from Fin.ext h0, unpack_pack_0]
    congr 1; apply Fin.ext; dsimp only; omega
  · by_cases h1 : j.val % 4 = 1
    · rw [show (⟨j.val % 4, by omega⟩ : Fin 4) = 1 from Fin.ext h1, unpack_pack_1]
      congr 1; apply Fin.ext; dsimp only; omega
    · by_cases h2 : j.val % 4 = 2
      · rw [show (⟨j.val % 4, by omega⟩ : Fin 4) = 2 from Fin.ext h2, unpack_pack_2]
        congr 1; apply Fin.ext; dsimp only; omega
      · have h3 : j.val % 4 = 3 := by omega
        rw [show (⟨j.val % 4, by omega⟩ : Fin 4) = 3 from Fin.ext h3, unpack_pack_3]
        congr 1; apply Fin.ext; dsimp only; omega

private theorem bytesOf16_joinVec4 (c0 c1 c2 c3 : Chunk16) :
    bytesOf16 (joinVec4 (words4 c0) (words4 c1) (words4 c2) (words4 c3)) =
    join4 c0 c1 c2 c3 := by
  funext j
  unfold bytesOf16 joinVec4 join4
  by_cases h0 : j.val < 16
  · have q0 : j.val / 4 < 4 := by omega
    simp only [h0, q0, ↓reduceDIte]
    exact bytesOf4_words4 c0 ⟨j.val, h0⟩
  · by_cases h1 : j.val < 32
    · have q0 : ¬(j.val / 4 < 4) := by omega
      have q1 : j.val / 4 < 8 := by omega
      simp only [h0, h1, q0, q1, ↓reduceDIte]
      have hsub : (⟨j.val / 4 - 4, by omega⟩ : Fin 4) = ⟨(j.val - 16) / 4, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      have hmod : (⟨j.val % 4, by omega⟩ : Fin 4) = ⟨(j.val - 16) % 4, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hsub, hmod]
      exact bytesOf4_words4 c1 ⟨j.val - 16, by omega⟩
    · by_cases h2 : j.val < 48
      · have q0 : ¬(j.val / 4 < 4) := by omega
        have q1 : ¬(j.val / 4 < 8) := by omega
        have q2 : j.val / 4 < 12 := by omega
        simp only [h0, h1, h2, q0, q1, q2, ↓reduceDIte]
        have hsub : (⟨j.val / 4 - 8, by omega⟩ : Fin 4) = ⟨(j.val - 32) / 4, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        have hmod : (⟨j.val % 4, by omega⟩ : Fin 4) = ⟨(j.val - 32) % 4, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hsub, hmod]
        exact bytesOf4_words4 c2 ⟨j.val - 32, by omega⟩
      · have q0 : ¬(j.val / 4 < 4) := by omega
        have q1 : ¬(j.val / 4 < 8) := by omega
        have q2 : ¬(j.val / 4 < 12) := by omega
        simp only [h0, h1, h2, q0, q1, q2, ↓reduceDIte]
        have hsub : (⟨j.val / 4 - 12, by omega⟩ : Fin 4) = ⟨(j.val - 48) / 4, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        have hmod : (⟨j.val % 4, by omega⟩ : Fin 4) = ⟨(j.val - 48) % 4, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hsub, hmod]
        exact bytesOf4_words4 c3 ⟨j.val - 48, by omega⟩

/-- Main Bridge Theorem 1:
    For EVERY 64-byte block `b`, Ode's SIMD `u32x4` specification `bytes_of(mix64_u32(words(b)))`
    equals the normative §1 byte-index `Mix64*` specification `mix64ByteSpec b`. -/
theorem mix64_simd_eq_byte_spec (b : Block64) :
    bytesOf16 (mix64U32 (words16 b)) = mix64ByteSpec b := by
  unfold mix64U32 mix64ByteSpec
  simp only [vecOf_words16]
  have h1  := fun c => words4_rolB c ⟨1,  by decide⟩
  have h4  := fun c => words4_rolB c ⟨4,  by decide⟩
  have h5  := fun c => words4_rolB c ⟨5,  by decide⟩
  have h6  := fun c => words4_rolB c ⟨6,  by decide⟩
  have h7  := fun c => words4_rolB c ⟨7,  by decide⟩
  have h8  := fun c => words4_rolB c ⟨8,  by decide⟩
  have h10 := fun c => words4_rolB c ⟨10, by decide⟩
  have h11 := fun c => words4_rolB c ⟨11, by decide⟩
  have h12 := fun c => words4_rolB c ⟨12, by decide⟩
  have h13 := fun c => words4_rolB c ⟨13, by decide⟩
  have h15 := fun c => words4_rolB c ⟨15, by decide⟩
  simp only [h1, h4, h5, h6, h7, h8, h10, h11, h12, h13, h15, words4_xor16]
  exact bytesOf16_joinVec4 _ _ _ _

private theorem u8_xor_comm (x y : UInt8) : x ^^^ y = y ^^^ x := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  simp [UInt8.toBitVec_xor, Bool.xor_comm]

private theorem u8_xor_assoc (x y z : UInt8) : (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z) := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  simp [UInt8.toBitVec_xor]

private theorem u8_xor_self (x : UInt8) : x ^^^ x = 0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  simp

private theorem u8_xor_zero (x : UInt8) : x ^^^ 0 = x := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getElem_eq; intro k hk
  simp

private theorem xor16_comm (a b : Chunk16) : xor16 a b = xor16 b a := by
  funext j; exact u8_xor_comm (a j) (b j)

private theorem xor16_assoc (a b c : Chunk16) : xor16 (xor16 a b) c = xor16 a (xor16 b c) := by
  funext j; exact u8_xor_assoc (a j) (b j) (c j)

private theorem xor16_cancel (a b : Chunk16) : xor16 (xor16 a b) b = a := by
  funext j; simp only [xor16, u8_xor_assoc, u8_xor_self, u8_xor_zero]

private theorem chunkOf_join4_0 (c0 c1 c2 c3 : Chunk16) : chunkOf (join4 c0 c1 c2 c3) 0 = c0 := by
  funext j; simp [chunkOf, join4, j.isLt]

private theorem chunkOf_join4_1 (c0 c1 c2 c3 : Chunk16) : chunkOf (join4 c0 c1 c2 c3) 1 = c1 := by
  funext j; unfold chunkOf join4
  have h0 : ¬(16 * 1 + j.val < 16) := by omega
  have h1 : 16 * 1 + j.val < 32 := by omega
  simp only [Fin.val_one, h0, h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega

private theorem chunkOf_join4_2 (c0 c1 c2 c3 : Chunk16) : chunkOf (join4 c0 c1 c2 c3) 2 = c2 := by
  funext j; unfold chunkOf join4
  have hv : (2 : Fin 4).val = 2 := rfl
  have h0 : ¬(16 * 2 + j.val < 16) := by omega
  have h1 : ¬(16 * 2 + j.val < 32) := by omega
  have h2 : 16 * 2 + j.val < 48 := by omega
  simp only [hv, h0, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega

private theorem chunkOf_join4_3 (c0 c1 c2 c3 : Chunk16) : chunkOf (join4 c0 c1 c2 c3) 3 = c3 := by
  funext j; unfold chunkOf join4
  have hv : (3 : Fin 4).val = 3 := rfl
  have h0 : ¬(16 * 3 + j.val < 16) := by omega
  have h1 : ¬(16 * 3 + j.val < 32) := by omega
  have h2 : ¬(16 * 3 + j.val < 48) := by omega
  simp only [hv, h0, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega

private theorem join4_chunks (b : Block64) :
    join4 (chunkOf b 0) (chunkOf b 1) (chunkOf b 2) (chunkOf b 3) = b := by
  funext j; unfold join4 chunkOf
  by_cases h0 : j.val < 16
  · simp [h0]
  · by_cases h1 : j.val < 32
    · simp only [h0, h1, ↓reduceDIte]; congr 1; apply Fin.ext; change 16 * 1 + (j.val - 16) = j.val; omega
    · by_cases h2 : j.val < 48
      · simp only [h0, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; change 16 * 2 + (j.val - 32) = j.val; omega
      · simp only [h0, h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; change 16 * 3 + (j.val - 48) = j.val; omega

private theorem cancel2 (x y1 y2 : Chunk16) :
    xor16 (xor16 (xor16 (xor16 x y1) y2) y1) y2 = x := by
  rw [xor16_assoc (xor16 x y1) y2 y1, xor16_comm y2 y1, ← xor16_assoc (xor16 x y1) y1 y2,
      xor16_cancel, xor16_cancel]

private theorem cancel3 (x y1 y2 y3 : Chunk16) :
    xor16 (xor16 (xor16 (xor16 (xor16 (xor16 x y1) y2) y3) y1) y2) y3 = x := by
  funext j; simp only [xor16]
  rw [u8_xor_assoc (x j ^^^ y1 j ^^^ y2 j) (y3 j) (y1 j),
      u8_xor_comm (y3 j) (y1 j), ← u8_xor_assoc]
  rw [u8_xor_assoc (x j ^^^ y1 j) (y2 j) (y1 j),
      u8_xor_comm (y2 j) (y1 j), ← u8_xor_assoc]
  rw [u8_xor_assoc (x j) (y1 j) (y1 j), u8_xor_self, u8_xor_zero]
  rw [u8_xor_assoc (x j ^^^ y2 j) (y3 j) (y2 j),
      u8_xor_comm (y3 j) (y2 j), ← u8_xor_assoc]
  rw [u8_xor_assoc (x j) (y2 j) (y2 j), u8_xor_self, u8_xor_zero]
  rw [u8_xor_assoc (x j) (y3 j) (y3 j), u8_xor_self, u8_xor_zero]

private theorem cancel4 (x y1 y2 y3 y4 : Chunk16) :
    xor16 (xor16 (xor16 (xor16 (xor16 (xor16 (xor16 (xor16 x y1) y2) y3) y4) y1) y2) y3) y4 = x := by
  funext j; simp only [xor16]
  rw [u8_xor_assoc (x j ^^^ y1 j ^^^ y2 j ^^^ y3 j) (y4 j) (y1 j),
      u8_xor_comm (y4 j) (y1 j), ← u8_xor_assoc]
  rw [u8_xor_assoc (x j ^^^ y1 j ^^^ y2 j) (y3 j) (y1 j),
      u8_xor_comm (y3 j) (y1 j), ← u8_xor_assoc]
  rw [u8_xor_assoc (x j ^^^ y1 j) (y2 j) (y1 j),
      u8_xor_comm (y2 j) (y1 j), ← u8_xor_assoc]
  rw [u8_xor_assoc (x j) (y1 j) (y1 j), u8_xor_self, u8_xor_zero]
  rw [u8_xor_assoc (x j ^^^ y2 j ^^^ y3 j) (y4 j) (y2 j),
      u8_xor_comm (y4 j) (y2 j), ← u8_xor_assoc]
  rw [u8_xor_assoc (x j ^^^ y2 j) (y3 j) (y2 j),
      u8_xor_comm (y3 j) (y2 j), ← u8_xor_assoc]
  rw [u8_xor_assoc (x j) (y2 j) (y2 j), u8_xor_self, u8_xor_zero]
  rw [u8_xor_assoc (x j ^^^ y3 j) (y4 j) (y3 j),
      u8_xor_comm (y4 j) (y3 j), ← u8_xor_assoc]
  rw [u8_xor_assoc (x j) (y3 j) (y3 j), u8_xor_self, u8_xor_zero]
  rw [u8_xor_assoc (x j) (y4 j) (y4 j), u8_xor_self, u8_xor_zero]

/-- Main Bridge Theorem 2:
    `Mix64*` is a true bijection on all 2^512 64-byte blocks (left & right inverse proved). -/
theorem mix64_left_inv (b : Block64) : mix64ByteInv (mix64ByteSpec b) = b := by
  unfold mix64ByteInv mix64ByteSpec
  simp only [chunkOf_join4_0, chunkOf_join4_1, chunkOf_join4_2, chunkOf_join4_3,
             cancel4, cancel3, cancel2]
  exact join4_chunks b

theorem mix64_right_inv (b : Block64) : mix64ByteSpec (mix64ByteInv b) = b := by
  unfold mix64ByteSpec mix64ByteInv
  simp only [chunkOf_join4_0, chunkOf_join4_1, chunkOf_join4_2, chunkOf_join4_3,
             cancel4, cancel3, cancel2]
  exact join4_chunks b

#print axioms mix64_simd_eq_byte_spec
#print axioms mix64_left_inv
#print axioms mix64_right_inv

end BlincsOdeBridge
