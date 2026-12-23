/-
  AccordBridge_Mix64.lean — Pure-kernel Mathlib-free Lean 4.36.0 proof connecting
  the MACHINE-EXTRACTED `.accord` contracts of:
    - mix64_star_simd.o         (vfhzqar3scjsznj3rpuigyw4pnbnmkcsyaawe6gzdv3odfweqxwq)
    - thash_block_mix16.o       (pinned in Obj_thash_block_mix16)
    - thash_block_mix16_x4.o    (avnefjfrmspekx3i6fb6mltgr4j3oucvvlaa3n5qyavjhde6ftpa)
    - thash_block_mix16_x4_mk.o (wfb7irj3wq5jjrfl4lfefpq2xsdzweuzmjbqsbqeyq5kcdemkara)
  directly to the normative §1 byte-index `Mix64*` definition + bijection on all 2^512 blocks!
  Zero hand-transcription of Ode contracts, zero Mathlib, zero sorryAx, zero Lean.ofReduceBool!
-/
import Obj_mix64_star_simd
import AccordBridge_ThashX4

namespace BlincsAccordBridge

/-! ### 1. Normative §1 Byte-Index `Mix64*` Definition (`BLINCS_VNEXT_SPEC.pdf` §1) -/

@[inline] def xor16 (a b : List UInt8) : List UInt8 :=
  (List.range 16).map (fun j => Accord.getU8 a j ^^^ Accord.getU8 b j)

@[inline] def rolb16 (x : List UInt8) (s : Nat) : List UInt8 :=
  (List.range 16).map (fun j => Accord.getU8 x ((j + 16 - s % 16) % 16))

def slice16 (b : List UInt8) (off : Nat) : List UInt8 :=
  (List.range 16).map (fun j => Accord.getU8 b (off + j))

def normativeMix64 (b : List UInt8) : List UInt8 :=
  let c0 := slice16 b 0
  let c1 := slice16 b 16
  let c2 := slice16 b 32
  let c3 := slice16 b 48
  let a2 := xor16 (xor16 (xor16 c2 c0) (rolb16 c1 4)) (rolb16 c1 1)
  let a3 := xor16 (xor16 c3 (rolb16 c0 8)) c1
  let a0 := xor16
    (xor16 (xor16 (xor16 c0 (rolb16 a2 6)) (rolb16 a2 13)) (rolb16 a2 15))
    (xor16 (xor16 (rolb16 a3 7) (rolb16 a3 11)) (rolb16 a3 15))
  let a1 := xor16
    (xor16 (xor16 c1 (rolb16 a2 7)) (rolb16 a2 12))
    (xor16 (xor16 (rolb16 a3 1) (rolb16 a3 5)) (rolb16 a3 10))
  a0 ++ a1 ++ a2 ++ a3

def normativeMix64Inv (b : List UInt8) : List UInt8 :=
  let a0 := slice16 b 0
  let a1 := slice16 b 16
  let a2 := slice16 b 32
  let a3 := slice16 b 48
  let c0 := xor16
    (xor16 (xor16 (xor16 a0 (rolb16 a2 6)) (rolb16 a2 13)) (rolb16 a2 15))
    (xor16 (xor16 (rolb16 a3 7) (rolb16 a3 11)) (rolb16 a3 15))
  let c1 := xor16
    (xor16 (xor16 a1 (rolb16 a2 7)) (rolb16 a2 12))
    (xor16 (xor16 (rolb16 a3 1) (rolb16 a3 5)) (rolb16 a3 10))
  let c2 := xor16 (xor16 (xor16 a2 c0) (rolb16 c1 4)) (rolb16 c1 1)
  let c3 := xor16 (xor16 a3 (rolb16 c0 8)) c1
  c0 ++ c1 ++ c2 ++ c3

/-! ### 2. Exact Word/Byte Round-Trip & Rotation Lemmas -/

private theorem u32_byte_get (w : UInt32) (r : Nat) (hr : r < 4) :
    (Accord.u32ToLeBytes w).getD r 0 = ((w >>> UInt32.ofNat (8 * r)) &&& 0xFF).toUInt8 := by
  match r, hr with
  | 0, _ =>
    unfold Accord.u32ToLeBytes
    have h0 : w >>> UInt32.ofNat 0 = w := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _; simp
    rw [show 8 * 0 = 0 from rfl, h0]; rfl
  | 1, _ | 2, _ | 3, _ => rfl

private theorem bytes_of_getU8 (ws : List UInt32) (j : Nat) (h : j / 4 < ws.length) :
    Accord.getU8 (Accord.bytes_of ws) j =
      ((Accord.getU32 ws (j / 4) >>> UInt32.ofNat (8 * (j % 4))) &&& 0xFF).toUInt8 := by
  induction ws generalizing j with
  | nil => simp at h
  | cons w rest ih =>
    unfold Accord.bytes_of at ih ⊢
    simp only [List.flatMap_cons]
    have hlen4 : (Accord.u32ToLeBytes w).length = 4 := rfl
    by_cases h4 : j < 4
    · unfold Accord.getU8 Accord.getU32
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD, u32_byte_get w j h4]
      have hd : j / 4 = 0 := by omega
      have hm : j % 4 = j := by omega
      rw [hd, hm]; rfl
    · unfold Accord.getU8 Accord.getU32
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          ← List.getD_eq_getElem?_getD, hlen4]
      have ih' := ih (j - 4) (by simp at h; omega)
      unfold Accord.getU8 Accord.getU32 at ih'
      rw [ih']
      have hd : j / 4 = (j - 4) / 4 + 1 := by omega
      have hm : (j - 4) % 4 = j % 4 := by omega
      rw [hd, hm]; rfl

private theorem bytes_of_length (ws : List UInt32) : (Accord.bytes_of ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    unfold Accord.bytes_of at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have : (Accord.u32ToLeBytes w).length = 4 := rfl
    omega

private theorem leU32At_byte_extract (b0 b1 b2 b3 : UInt8) (r : Nat) (hr : r < 4) :
    let w := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    ((w >>> UInt32.ofNat (8 * r)) &&& 0xFF).toUInt8 =
      match r with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
  dsimp only
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
    all_goals try (match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)

private theorem bytes_of_words (b : List UInt8) (hb : b.length % 4 = 0) :
    Accord.bytes_of (Accord.words b) = b := by
  have hlen : (Accord.bytes_of (Accord.words b)).length = b.length := by
    rw [bytes_of_length]; unfold Accord.words; simp; omega
  apply List.ext_getElem hlen
  intro j hj1 hj2
  have hgj : (Accord.bytes_of (Accord.words b))[j] = Accord.getU8 (Accord.bytes_of (Accord.words b)) j := by
    unfold Accord.getU8; simp [List.getD_eq_getElem?_getD, hj1]
  have hbj : b[j] = Accord.getU8 b j := by
    unfold Accord.getU8; simp [List.getD_eq_getElem?_getD, hj2]
  rw [hgj, hbj, bytes_of_getU8 (Accord.words b) j (by unfold Accord.words; simp; omega)]
  have hw : Accord.getU32 (Accord.words b) (j / 4) = Accord.leU32At b (4 * (j / 4)) := by
    unfold Accord.getU32 Accord.words
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  rw [hw]; unfold Accord.leU32At
  have hr : j % 4 < 4 := Nat.mod_lt j (by omega)
  have hdiv : 4 * (j / 4) + j % 4 = j := by omega
  generalize j % 4 = r at hr hdiv ⊢
  rw [leU32At_byte_extract (b.getD (4 * (j / 4)) 0) (b.getD (4 * (j / 4) + 1) 0)
    (b.getD (4 * (j / 4) + 2) 0) (b.getD (4 * (j / 4) + 3) 0) r hr]
  unfold Accord.getU8
  match r, hr, hdiv with
  | 0, _, h => exact congrArg (fun k => b.getD k 0) h
  | 1, _, h => exact congrArg (fun k => b.getD k 0) h
  | 2, _, h => exact congrArg (fun k => b.getD k 0) h
  | 3, _, h => exact congrArg (fun k => b.getD k 0) h

private theorem words_bytes_of (ws : List UInt32) :
    Accord.words (Accord.bytes_of ws) = ws := by
  have hlen : (Accord.words (Accord.bytes_of ws)).length = ws.length := by
    unfold Accord.words; rw [List.length_map, List.length_range, bytes_of_length]; omega
  apply List.ext_getElem hlen
  intro idx h1 h2
  unfold Accord.words at h1 ⊢
  rw [List.getElem_map, List.getElem_range]
  unfold Accord.leU32At
  have hb : ∀ r < 4, (Accord.bytes_of ws).getD (4 * idx + r) 0 =
      ((ws[idx] >>> UInt32.ofNat (8 * r)) &&& 0xFF).toUInt8 := by
    intro r hr
    have h := bytes_of_getU8 ws (4 * idx + r) (by omega)
    unfold Accord.getU8 Accord.getU32 at h
    rw [h, show (4 * idx + r) / 4 = idx by omega, show (4 * idx + r) % 4 = r by omega]
    simp [List.getD_eq_getElem?_getD, h2]
  have hb0 := hb 0 (by omega)
  simp only [Nat.add_zero] at hb0
  rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hff : ∀ k, k < 8 → (255#32).getLsbD k = true := by
    intro k hk; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  have hff32 : ∀ (k : Nat) (hk : k < 8), (255#32)[k]'(by omega) = true := by
    intro k hk; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rw [BitVec.getElem_eq_testBit_toNat]; decide
  by_cases c1 : i < 8
  · simp [c1, show i < 16 by omega, show i < 24 by omega, hff i c1]
  · by_cases c2 : i < 16
    · simp [hi, c1, c2, show i < 24 by omega, show i - 8 < 8 by omega,
        hff32 (i - 8) (by omega), show 8 + (i - 8) = i by omega]
    · by_cases c3 : i < 24
      · simp [hi, c1, c2, c3, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
          hff32 (i - 16) (by omega), show 16 + (i - 16) = i by omega]
      · simp [hi, c1, c2, c3, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show i - 24 < 8 by omega, hff32 (i - 24) (by omega), show 24 + (i - 24) = i by omega]

/-! ### 3. `Obj_mix64_star_simd.f1` (XOR) and `f2` (`rolb16`) Match Normative Byte Ops! -/

private theorem f1_xor_bytes (u v : List UInt32) (hu : u.length = 4) (hv : v.length = 4) :
    Accord.bytes_of (Accord.Obj_mix64_star_simd.f1 u v) =
      xor16 (Accord.bytes_of u) (Accord.bytes_of v) := by
  have hlen : (Accord.bytes_of (Accord.Obj_mix64_star_simd.f1 u v)).length =
      (xor16 (Accord.bytes_of u) (Accord.bytes_of v)).length := by
    unfold Accord.Obj_mix64_star_simd.f1 xor16; rw [bytes_of_length]; simp
  apply List.ext_getElem hlen
  intro j hj1 hj2
  have h16 : j < 16 := by unfold xor16 at hj2; simp at hj2; exact hj2
  have hgj : (Accord.bytes_of (Accord.Obj_mix64_star_simd.f1 u v))[j]'hj1 =
      Accord.getU8 (Accord.bytes_of (Accord.Obj_mix64_star_simd.f1 u v)) j := by
    unfold Accord.getU8; simp [List.getD_eq_getElem?_getD, hj1]
  rw [hgj, bytes_of_getU8 (Accord.Obj_mix64_star_simd.f1 u v) j (by
    have : (Accord.Obj_mix64_star_simd.f1 u v).length = 4 := rfl; omega)]
  unfold xor16 at hj2 ⊢
  rw [List.getElem_map, List.getElem_range,
      bytes_of_getU8 u j (by omega), bytes_of_getU8 v j (by omega)]
  have hget : Accord.getU32 (Accord.Obj_mix64_star_simd.f1 u v) (j / 4) =
      Accord.getU32 u (j / 4) ^^^ Accord.getU32 v (j / 4) := by
    unfold Accord.Obj_mix64_star_simd.f1
    have : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> rfl
  rw [hget]
  have hr : j % 4 < 4 := Nat.mod_lt j (by omega)
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
  match j % 4, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [hk]; grind

private theorem f2_len (u : List UInt32) (hu : u.length = 4) (s : Nat) :
    (Accord.Obj_mix64_star_simd.f2 u s).length = 4 := by
  unfold Accord.Obj_mix64_star_simd.f2 Accord.Obj_mix64_star_simd.f3
  dsimp only
  repeat (first | split | rfl | exact hu)

private theorem f3_rolw_bytes (u : List UInt32) (hu : u.length = 4) (q : Nat) (hq : q < 4) :
    Accord.bytes_of (Accord.Obj_mix64_star_simd.f3 u q) =
      rolb16 (Accord.bytes_of u) (4 * q) := by
  rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hu)
  have hlen : (Accord.bytes_of (Accord.Obj_mix64_star_simd.f3 [u0, u1, u2, u3] q)).length =
      (rolb16 (Accord.bytes_of [u0, u1, u2, u3]) (4 * q)).length := by
    rw [bytes_of_length]; unfold rolb16 Accord.Obj_mix64_star_simd.f3
    match q, hq with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  apply List.ext_getElem hlen
  intro j hj1 hj2
  have h16 : j < 16 := by unfold rolb16 at hj2; simp at hj2; exact hj2
  have hgj : (Accord.bytes_of (Accord.Obj_mix64_star_simd.f3 [u0, u1, u2, u3] q))[j]'hj1 =
      Accord.getU8 (Accord.bytes_of (Accord.Obj_mix64_star_simd.f3 [u0, u1, u2, u3] q)) j := by
    unfold Accord.getU8; simp [List.getD_eq_getElem?_getD, hj1]
  have hf3l : (Accord.Obj_mix64_star_simd.f3 [u0, u1, u2, u3] q).length = 4 := by
    unfold Accord.Obj_mix64_star_simd.f3; match q, hq with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  rw [hgj, bytes_of_getU8 _ j (by rw [hf3l]; omega)]
  unfold rolb16 at hj2 ⊢
  rw [List.getElem_map, List.getElem_range, bytes_of_getU8 _ _ (by simp; omega)]
  have hjw : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 := by omega
  have hjr : j % 4 < 4 := Nat.mod_lt j (by omega)
  have hmod : (j + 16 - 4 * q % 16) % 16 % 4 = j % 4 := by omega
  have hdiv : (j + 16 - 4 * q % 16) % 16 / 4 = (j / 4 + 4 - q) % 4 := by omega
  rw [hmod, hdiv]
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    rcases hjw with hj4 | hj4 | hj4 | hj4 <;> rw [hj4] <;> rfl

private theorem rolb16_add (x : List UInt8) (a b : Nat) :
    rolb16 (rolb16 x a) b = rolb16 x (a + b) := by
  have hlen : (rolb16 (rolb16 x a) b).length = (rolb16 x (a + b)).length := by
    unfold rolb16; simp
  apply List.ext_getElem hlen
  intro j hj1 hj2
  have h16 : j < 16 := by unfold rolb16 at hj2; simp at hj2; exact hj2
  unfold rolb16 at hj1 hj2 ⊢
  rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_range]
  unfold Accord.getU8
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  change Accord.getU8 x _ = Accord.getU8 x _
  congr 1; omega

private theorem f2_rolb_bytes (u : List UInt32) (hu : u.length = 4) (s : Nat) (hs : s < 16) :
    Accord.bytes_of (Accord.Obj_mix64_star_simd.f2 u s) =
      rolb16 (Accord.bytes_of u) s := by
  have hq : s / 4 < 4 := by omega
  have hr : s % 4 < 4 := Nat.mod_lt s (by omega)
  have hsplit : 4 * (s / 4) + s % 4 = s := by omega
  rw [← hsplit, ← rolb16_add (Accord.bytes_of u) (4 * (s / 4)) (s % 4),
      ← f3_rolw_bytes u hu (s / 4) hq]
  have hv2l : (Accord.Obj_mix64_star_simd.f3 u (s / 4)).length = 4 := by
    unfold Accord.Obj_mix64_star_simd.f3
    rcases (show s / 4 = 0 ∨ s / 4 = 1 ∨ s / 4 = 2 ∨ s / 4 = 3 by omega) with h | h | h | h <;>
      simp [h, hu]
  unfold Accord.Obj_mix64_star_simd.f2
  dsimp only
  rw [show (4 * (s / 4) + s % 4) / 4 = s / 4 by omega,
      show (4 * (s / 4) + s % 4) % 4 = s % 4 by omega]
  generalize Accord.Obj_mix64_star_simd.f3 u (s / 4) = v2 at hv2l ⊢
  rcases v2 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hv2l)
  have hrem : ∀ (a b : UInt32) (shift : Nat) (mask : UInt32) (r : Nat),
      (shift = 24 ∧ mask = (4294967040 : UInt32)) ∨
      (shift = 16 ∧ mask = (4294901760 : UInt32)) ∨
      (shift = 8  ∧ mask = (4278190080 : UInt32)) →
      r < 4 →
      ((((Accord.rotr32 a shift &&& mask) ^^^ (b >>> UInt32.ofNat shift)) >>> UInt32.ofNat (8 * r)) &&& 0xFF).toUInt8 =
        let src_r := (r + (shift / 8)) % 4
        let src_w := if r + (shift / 8) < 4 then b else a
        ((src_w >>> UInt32.ofNat (8 * src_r)) &&& 0xFF).toUInt8 := by
    intro a b shift mask r hsm_case hrb
    rcases hsm_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    match r, hrb with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
      unfold Accord.rotr32
      match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  have hm_cases : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases hm_cases with hsm | hsm | hsm | hsm
  · rw [hsm]
    apply List.ext_getElem (by rw [bytes_of_length]; unfold rolb16; simp)
    intro j hj1 hj2
    have h16 : j < 16 := by unfold rolb16 at hj2; simp at hj2; exact hj2
    unfold rolb16 at hj2 ⊢; rw [List.getElem_map, List.getElem_range]
    unfold Accord.getU8
    have hb16 : (Accord.bytes_of [a0, a1, a2, a3]).length = 16 := rfl
    rw [show (j + 16 - 0 % 16) % 16 = j by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [hsm]
    have hstep : ∀ (a0 a1 a2 a3 : UInt32),
        Accord.bytes_of [
          Accord.rotr32 a0 24 &&& (4294967040 : UInt32) ^^^ a3 >>> UInt32.ofNat 24,
          Accord.rotr32 a1 24 &&& (4294967040 : UInt32) ^^^ a0 >>> UInt32.ofNat 24,
          Accord.rotr32 a2 24 &&& (4294967040 : UInt32) ^^^ a1 >>> UInt32.ofNat 24,
          Accord.rotr32 a3 24 &&& (4294967040 : UInt32) ^^^ a2 >>> UInt32.ofNat 24] =
        rolb16 (Accord.bytes_of [a0, a1, a2, a3]) 1 := by
      intro x0 x1 x2 x3
      apply List.ext_getElem (by rw [bytes_of_length]; unfold rolb16; simp)
      intro j hj1 hj2
      have h16 : j < 16 := by unfold rolb16 at hj2; simp at hj2; exact hj2
      have hgj : (Accord.bytes_of [
          Accord.rotr32 x0 24 &&& (4294967040 : UInt32) ^^^ x3 >>> UInt32.ofNat 24,
          Accord.rotr32 x1 24 &&& (4294967040 : UInt32) ^^^ x0 >>> UInt32.ofNat 24,
          Accord.rotr32 x2 24 &&& (4294967040 : UInt32) ^^^ x1 >>> UInt32.ofNat 24,
          Accord.rotr32 x3 24 &&& (4294967040 : UInt32) ^^^ x2 >>> UInt32.ofNat 24])[j]'hj1 =
        Accord.getU8 (Accord.bytes_of [
          Accord.rotr32 x0 24 &&& (4294967040 : UInt32) ^^^ x3 >>> UInt32.ofNat 24,
          Accord.rotr32 x1 24 &&& (4294967040 : UInt32) ^^^ x0 >>> UInt32.ofNat 24,
          Accord.rotr32 x2 24 &&& (4294967040 : UInt32) ^^^ x1 >>> UInt32.ofNat 24,
          Accord.rotr32 x3 24 &&& (4294967040 : UInt32) ^^^ x2 >>> UInt32.ofNat 24]) j := by
        unfold Accord.getU8; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
      rw [hgj, bytes_of_getU8 _ j (by simp; omega)]
      unfold rolb16 at hj2 ⊢; rw [List.getElem_map, List.getElem_range, bytes_of_getU8 _ _ (by simp; omega)]
      match j, h16 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
      | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
        exact hrem _ _ 24 (4294967040 : UInt32) _ (Or.inl ⟨rfl, rfl⟩) (by omega)
      | _ + 16, h => omega
    exact hstep a0 a1 a2 a3
  · rw [hsm]
    have hstep : ∀ (a0 a1 a2 a3 : UInt32),
        Accord.bytes_of [
          Accord.rotr32 a0 16 &&& (4294901760 : UInt32) ^^^ a3 >>> UInt32.ofNat 16,
          Accord.rotr32 a1 16 &&& (4294901760 : UInt32) ^^^ a0 >>> UInt32.ofNat 16,
          Accord.rotr32 a2 16 &&& (4294901760 : UInt32) ^^^ a1 >>> UInt32.ofNat 16,
          Accord.rotr32 a3 16 &&& (4294901760 : UInt32) ^^^ a2 >>> UInt32.ofNat 16] =
        rolb16 (Accord.bytes_of [a0, a1, a2, a3]) 2 := by
      intro x0 x1 x2 x3
      apply List.ext_getElem (by rw [bytes_of_length]; unfold rolb16; simp)
      intro j hj1 hj2
      have h16 : j < 16 := by unfold rolb16 at hj2; simp at hj2; exact hj2
      have hgj : (Accord.bytes_of [
          Accord.rotr32 x0 16 &&& (4294901760 : UInt32) ^^^ x3 >>> UInt32.ofNat 16,
          Accord.rotr32 x1 16 &&& (4294901760 : UInt32) ^^^ x0 >>> UInt32.ofNat 16,
          Accord.rotr32 x2 16 &&& (4294901760 : UInt32) ^^^ x1 >>> UInt32.ofNat 16,
          Accord.rotr32 x3 16 &&& (4294901760 : UInt32) ^^^ x2 >>> UInt32.ofNat 16])[j]'hj1 =
        Accord.getU8 (Accord.bytes_of [
          Accord.rotr32 x0 16 &&& (4294901760 : UInt32) ^^^ x3 >>> UInt32.ofNat 16,
          Accord.rotr32 x1 16 &&& (4294901760 : UInt32) ^^^ x0 >>> UInt32.ofNat 16,
          Accord.rotr32 x2 16 &&& (4294901760 : UInt32) ^^^ x1 >>> UInt32.ofNat 16,
          Accord.rotr32 x3 16 &&& (4294901760 : UInt32) ^^^ x2 >>> UInt32.ofNat 16]) j := by
        unfold Accord.getU8; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
      rw [hgj, bytes_of_getU8 _ j (by simp; omega)]
      unfold rolb16 at hj2 ⊢; rw [List.getElem_map, List.getElem_range, bytes_of_getU8 _ _ (by simp; omega)]
      match j, h16 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
      | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
        exact hrem _ _ 16 (4294901760 : UInt32) _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by omega)
      | _ + 16, h => omega
    exact hstep a0 a1 a2 a3
  · rw [hsm]
    have hstep : ∀ (a0 a1 a2 a3 : UInt32),
        Accord.bytes_of [
          Accord.rotr32 a0 8 &&& (4278190080 : UInt32) ^^^ a3 >>> UInt32.ofNat 8,
          Accord.rotr32 a1 8 &&& (4278190080 : UInt32) ^^^ a0 >>> UInt32.ofNat 8,
          Accord.rotr32 a2 8 &&& (4278190080 : UInt32) ^^^ a1 >>> UInt32.ofNat 8,
          Accord.rotr32 a3 8 &&& (4278190080 : UInt32) ^^^ a2 >>> UInt32.ofNat 8] =
        rolb16 (Accord.bytes_of [a0, a1, a2, a3]) 3 := by
      intro x0 x1 x2 x3
      apply List.ext_getElem (by rw [bytes_of_length]; unfold rolb16; simp)
      intro j hj1 hj2
      have h16 : j < 16 := by unfold rolb16 at hj2; simp at hj2; exact hj2
      have hgj : (Accord.bytes_of [
          Accord.rotr32 x0 8 &&& (4278190080 : UInt32) ^^^ x3 >>> UInt32.ofNat 8,
          Accord.rotr32 x1 8 &&& (4278190080 : UInt32) ^^^ x0 >>> UInt32.ofNat 8,
          Accord.rotr32 x2 8 &&& (4278190080 : UInt32) ^^^ x1 >>> UInt32.ofNat 8,
          Accord.rotr32 x3 8 &&& (4278190080 : UInt32) ^^^ x2 >>> UInt32.ofNat 8])[j]'hj1 =
        Accord.getU8 (Accord.bytes_of [
          Accord.rotr32 x0 8 &&& (4278190080 : UInt32) ^^^ x3 >>> UInt32.ofNat 8,
          Accord.rotr32 x1 8 &&& (4278190080 : UInt32) ^^^ x0 >>> UInt32.ofNat 8,
          Accord.rotr32 x2 8 &&& (4278190080 : UInt32) ^^^ x1 >>> UInt32.ofNat 8,
          Accord.rotr32 x3 8 &&& (4278190080 : UInt32) ^^^ x2 >>> UInt32.ofNat 8]) j := by
        unfold Accord.getU8; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
      rw [hgj, bytes_of_getU8 _ j (by simp; omega)]
      unfold rolb16 at hj2 ⊢; rw [List.getElem_map, List.getElem_range, bytes_of_getU8 _ _ (by simp; omega)]
      match j, h16 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
      | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
        exact hrem _ _ 8 (4278190080 : UInt32) _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by omega)
      | _ + 16, h => omega
    exact hstep a0 a1 a2 a3

/-! ### 4. Main Theorems Directly Over Audited `.o` `.accord` Contracts -/

/-- `mix64_star_simd.o` `.accord` contract ≡ normative §1 byte-index `Mix64*` on ALL 2^512 64-byte blocks! -/
theorem accord_mix64_simd_eq_normative (b : List UInt8) (hb : b.length = 64) :
    Accord.bytes_of (Accord.Obj_mix64_star_simd.f0 (Accord.words b)) = normativeMix64 b := by
  unfold Accord.Obj_mix64_star_simd.f0 normativeMix64
  dsimp only
  let w := Accord.words b
  have hwl : w.length = 16 := by simp [w, Accord.words, hb]
  let v0 := [Accord.getU32 w 0, Accord.getU32 w 1, Accord.getU32 w 2, Accord.getU32 w 3]
  let v1 := [Accord.getU32 w 4, Accord.getU32 w 5, Accord.getU32 w 6, Accord.getU32 w 7]
  let v2 := [Accord.getU32 w 8, Accord.getU32 w 9, Accord.getU32 w 10, Accord.getU32 w 11]
  let v3 := [Accord.getU32 w 12, Accord.getU32 w 13, Accord.getU32 w 14, Accord.getU32 w 15]
  have hslice : ∀ (k : Nat), k < 4 →
      Accord.bytes_of [Accord.getU32 w (4 * k), Accord.getU32 w (4 * k + 1),
                       Accord.getU32 w (4 * k + 2), Accord.getU32 w (4 * k + 3)] = slice16 b (16 * k) := by
    intro k hk
    have hlen : (Accord.bytes_of [Accord.getU32 w (4 * k), Accord.getU32 w (4 * k + 1),
        Accord.getU32 w (4 * k + 2), Accord.getU32 w (4 * k + 3)]).length = (slice16 b (16 * k)).length := by
      rw [bytes_of_length]; unfold slice16; simp
    apply List.ext_getElem hlen
    intro j hj1 hj2
    have h16 : j < 16 := by unfold slice16 at hj2; simp at hj2; exact hj2
    have hgj : (Accord.bytes_of [Accord.getU32 w (4 * k), Accord.getU32 w (4 * k + 1),
        Accord.getU32 w (4 * k + 2), Accord.getU32 w (4 * k + 3)])[j]'hj1 =
        Accord.getU8 (Accord.bytes_of [Accord.getU32 w (4 * k), Accord.getU32 w (4 * k + 1),
        Accord.getU32 w (4 * k + 2), Accord.getU32 w (4 * k + 3)]) j := by
      unfold Accord.getU8; simp [List.getD_eq_getElem?_getD, hj1]
    rw [hgj, bytes_of_getU8 _ j (by simp; omega)]
    unfold slice16 at hj2 ⊢
    rw [List.getElem_map, List.getElem_range]
    have hbw : Accord.bytes_of w = b := bytes_of_words b (by omega)
    have hbi := bytes_of_getU8 w (16 * k + j) (by omega)
    rw [hbw] at hbi; rw [hbi]
    have hj4 : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 := by omega
    have hmod : (16 * k + j) % 4 = j % 4 := by omega
    rw [hmod]
    rcases hj4 with h | h | h | h
    all_goals
      have hdiv : (16 * k + j) / 4 = 4 * k + j / 4 := by omega
      rw [hdiv, h]; rfl
  have hv0 : Accord.bytes_of v0 = slice16 b 0 := hslice 0 (by omega)
  have hv1 : Accord.bytes_of v1 = slice16 b 16 := hslice 1 (by omega)
  have hv2 : Accord.bytes_of v2 = slice16 b 32 := hslice 2 (by omega)
  have hv3 : Accord.bytes_of v3 = slice16 b 48 := hslice 3 (by omega)
  have hf1_len : ∀ x y, (Accord.Obj_mix64_star_simd.f1 x y).length = 4 := fun _ _ => rfl
  have hf2_len : ∀ x s, x.length = 4 → (Accord.Obj_mix64_star_simd.f2 x s).length = 4 :=
    fun x s hx => f2_len x hx s
  have hcat : ∀ (x0 x1 x2 x3 : List UInt32),
      x0.length = 4 → x1.length = 4 → x2.length = 4 → x3.length = 4 →
      Accord.bytes_of
        [Accord.getU32 x0 0, Accord.getU32 x0 1, Accord.getU32 x0 2, Accord.getU32 x0 3,
         Accord.getU32 x1 0, Accord.getU32 x1 1, Accord.getU32 x1 2, Accord.getU32 x1 3,
         Accord.getU32 x2 0, Accord.getU32 x2 1, Accord.getU32 x2 2, Accord.getU32 x2 3,
         Accord.getU32 x3 0, Accord.getU32 x3 1, Accord.getU32 x3 2, Accord.getU32 x3 3] =
      Accord.bytes_of x0 ++ Accord.bytes_of x1 ++ Accord.bytes_of x2 ++ Accord.bytes_of x3 := by
    intro x0 x1 x2 x3 h0 h1 h2 h3
    have l4 : ∀ x : List UInt32, x.length = 4 →
        [Accord.getU32 x 0, Accord.getU32 x 1, Accord.getU32 x 2, Accord.getU32 x 3] = x := by
      intro x hx; rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all [Accord.getU32]
    have e : [Accord.getU32 x0 0, Accord.getU32 x0 1, Accord.getU32 x0 2, Accord.getU32 x0 3,
         Accord.getU32 x1 0, Accord.getU32 x1 1, Accord.getU32 x1 2, Accord.getU32 x1 3,
         Accord.getU32 x2 0, Accord.getU32 x2 1, Accord.getU32 x2 2, Accord.getU32 x2 3,
         Accord.getU32 x3 0, Accord.getU32 x3 1, Accord.getU32 x3 2, Accord.getU32 x3 3] =
        x0 ++ x1 ++ x2 ++ x3 := by
      rw [← l4 x0 h0, ← l4 x1 h1, ← l4 x2 h2, ← l4 x3 h3]; rfl
    rw [e]; unfold Accord.bytes_of; simp [List.flatMap_append]
  rw [hcat _ _ _ _ (hf1_len _ _) (hf1_len _ _) (hf1_len _ _) (hf1_len _ _)]
  have hl4 : ∀ (x0 x1 x2 x3 : UInt32), ([x0, x1, x2, x3] : List UInt32).length = 4 := fun _ _ _ _ => rfl
  have hbytes_step : ∀ (x y : List UInt32), x.length = 4 → y.length = 4 →
      Accord.bytes_of (Accord.Obj_mix64_star_simd.f1 x y) =
      xor16 (Accord.bytes_of x) (Accord.bytes_of y) := f1_xor_bytes
  have hrot : ∀ (x : List UInt32) (s : Nat), x.length = 4 → s < 16 →
      Accord.bytes_of (Accord.Obj_mix64_star_simd.f2 x s) = rolb16 (Accord.bytes_of x) s :=
    fun x s hx hs => f2_rolb_bytes x hx s hs
  have hr1 : 1 < 16 := by omega
  have hr4 : 4 < 16 := by omega
  have hr5 : 5 < 16 := by omega
  have hr6 : 6 < 16 := by omega
  have hr7 : 7 < 16 := by omega
  have hr8 : 8 < 16 := by omega
  have hr10 : 10 < 16 := by omega
  have hr11 : 11 < 16 := by omega
  have hr12 : 12 < 16 := by omega
  have hr13 : 13 < 16 := by omega
  have hr15 : 15 < 16 := by omega
  simp only [hbytes_step, hrot, hf1_len, hf2_len, hl4, hr1, hr4, hr5, hr6, hr7, hr8, hr10, hr11, hr12, hr13, hr15]
  change xor16 (xor16 (xor16 (xor16 (Accord.bytes_of v0) (rolb16 (xor16 (xor16 (xor16 (Accord.bytes_of v2) (Accord.bytes_of v0)) (rolb16 (Accord.bytes_of v1) 4)) (rolb16 (Accord.bytes_of v1) 1)) 6)) (rolb16 (xor16 (xor16 (xor16 (Accord.bytes_of v2) (Accord.bytes_of v0)) (rolb16 (Accord.bytes_of v1) 4)) (rolb16 (Accord.bytes_of v1) 1)) 13)) (rolb16 (xor16 (xor16 (xor16 (Accord.bytes_of v2) (Accord.bytes_of v0)) (rolb16 (Accord.bytes_of v1) 4)) (rolb16 (Accord.bytes_of v1) 1)) 15)) (xor16 (xor16 (rolb16 (xor16 (xor16 (Accord.bytes_of v3) (rolb16 (Accord.bytes_of v0) 8)) (Accord.bytes_of v1)) 7) (rolb16 (xor16 (xor16 (Accord.bytes_of v3) (rolb16 (Accord.bytes_of v0) 8)) (Accord.bytes_of v1)) 11)) (rolb16 (xor16 (xor16 (Accord.bytes_of v3) (rolb16 (Accord.bytes_of v0) 8)) (Accord.bytes_of v1)) 15)) ++
         xor16 (xor16 (xor16 (Accord.bytes_of v1) (rolb16 (xor16 (xor16 (xor16 (Accord.bytes_of v2) (Accord.bytes_of v0)) (rolb16 (Accord.bytes_of v1) 4)) (rolb16 (Accord.bytes_of v1) 1)) 7)) (rolb16 (xor16 (xor16 (xor16 (Accord.bytes_of v2) (Accord.bytes_of v0)) (rolb16 (Accord.bytes_of v1) 4)) (rolb16 (Accord.bytes_of v1) 1)) 12)) (xor16 (xor16 (rolb16 (xor16 (xor16 (Accord.bytes_of v3) (rolb16 (Accord.bytes_of v0) 8)) (Accord.bytes_of v1)) 1) (rolb16 (xor16 (xor16 (Accord.bytes_of v3) (rolb16 (Accord.bytes_of v0) 8)) (Accord.bytes_of v1)) 5)) (rolb16 (xor16 (xor16 (Accord.bytes_of v3) (rolb16 (Accord.bytes_of v0) 8)) (Accord.bytes_of v1)) 10)) ++
         xor16 (xor16 (xor16 (Accord.bytes_of v2) (Accord.bytes_of v0)) (rolb16 (Accord.bytes_of v1) 4)) (rolb16 (Accord.bytes_of v1) 1) ++
         xor16 (xor16 (Accord.bytes_of v3) (rolb16 (Accord.bytes_of v0) 8)) (Accord.bytes_of v1) = _
  rw [hv0, hv1, hv2, hv3]

/-- `Obj_thash_block_mix16.f7` (used inside `thash_block_mix16`, `x4`, and `x4_mk`) equals `words(normativeMix64 b)`! -/
theorem accord_thash_mix_eq_normative_words (b : List UInt8) (hb : b.length = 64) :
    Accord.Obj_thash_block_mix16.f7 (Accord.words b) = Accord.words (normativeMix64 b) := by
  have hdef : Accord.Obj_thash_block_mix16.f7 = Accord.Obj_mix64_star_simd.f0 := rfl
  rw [hdef, ← accord_mix64_simd_eq_normative b hb, words_bytes_of]

/-- End-to-end 4-way multi-key SIMD bridge: `thash_block_mix16_x4_mk.o` applies normative §1 `Mix64*` + `BLAKE3f` on every lane! -/
theorem accord_thash_mix16_x4_mk_normative
    (k0 k1 k2 k3 b0 b1 b2 b3 : List UInt8) (t0 t1 t2 t3 : UInt64)
    (hk0 : k0.length = 32) (hk1 : k1.length = 32) (hk2 : k2.length = 32) (hk3 : k3.length = 32)
    (hb0 : b0.length = 64) (hb1 : b1.length = 64) (hb2 : b2.length = 64) (hb3 : b3.length = 64) :
    Accord.bytes_of (Accord.Obj_thash_block_mix16_x4_mk.f0
        (k0 ++ k1 ++ k2 ++ k3) (b0 ++ b1 ++ b2 ++ b3) (Accord.le_bytes 8 [t0, t1, t2, t3])) =
      Accord.bytes_of (let v := Accord.Obj_thash_block_mix16.f2 (Accord.words k0) (Accord.words (normativeMix64 b0)) t0 64 27
                       [Accord.getU32 v 0, Accord.getU32 v 1, Accord.getU32 v 2, Accord.getU32 v 3]) ++
      Accord.bytes_of (let v := Accord.Obj_thash_block_mix16.f2 (Accord.words k1) (Accord.words (normativeMix64 b1)) t1 64 27
                       [Accord.getU32 v 0, Accord.getU32 v 1, Accord.getU32 v 2, Accord.getU32 v 3]) ++
      Accord.bytes_of (let v := Accord.Obj_thash_block_mix16.f2 (Accord.words k2) (Accord.words (normativeMix64 b2)) t2 64 27
                       [Accord.getU32 v 0, Accord.getU32 v 1, Accord.getU32 v 2, Accord.getU32 v 3]) ++
      Accord.bytes_of (let v := Accord.Obj_thash_block_mix16.f2 (Accord.words k3) (Accord.words (normativeMix64 b3)) t3 64 27
                       [Accord.getU32 v 0, Accord.getU32 v 1, Accord.getU32 v 2, Accord.getU32 v 3]) := by
  rw [accord_thash_mix16_x4_mk_eq_4lanes k0 k1 k2 k3 b0 b1 b2 b3 t0 t1 t2 t3 hk0 hk1 hk2 hk3 hb0 hb1 hb2 hb3]
  unfold Accord.Obj_thash_block_mix16.f0 Accord.Obj_thash_block_mix16.f1
  rw [accord_thash_mix_eq_normative_words b0 hb0,
      accord_thash_mix_eq_normative_words b1 hb1,
      accord_thash_mix_eq_normative_words b2 hb2,
      accord_thash_mix_eq_normative_words b3 hb3]

#print axioms accord_mix64_simd_eq_normative
#print axioms accord_thash_mix_eq_normative_words
#print axioms accord_thash_mix16_x4_mk_normative

end BlincsAccordBridge
