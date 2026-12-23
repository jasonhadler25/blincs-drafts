/-
  PrimitivesProof.lean — Zero-Oracle Lean 4.36.0 Proofs Connecting Charon+Aeneas-Extracted
  Pure-Rust BLINCS Primitives (`BlincsVerified.lean`) Directly to Pure Math (`BlincsSpec.lean`).

  Proves UNCONDITIONALLY (ZERO opaque crypto oracle · ZERO sorryAx · ZERO ofReduceBool):
    1. `pure_crypto.blake3_compress` ≡ normative 7-round stock `BlincsSpec.blake3Compress`
    2. `pure_crypto.thash_16`, `thash_32`, `thash_block_raw32` ≡ `BlincsSpec.thash16/32/Raw32`
    3. `pure_crypto.ct_eq16` and `verify.glitch_compare_sig` (`ct_eq_bytes`) exact byte-equality iff
    4. `shape.validate_shape4_u32` ≡ `BlincsSpec.validShape4` across all 2^32 headers
    5. All 9 `primitives.t_*` tweaks ≡ `BlincsSpec.t*` (< 2^58 and pairwise disjoint)
    6. `audit.pack_audit_meta` / `unpack_audit_meta` roundtrip & 6-way `classify_audit`
-/
import Aeneas
import BlincsVerified
import BlincsSpec

open Aeneas Aeneas.Std Result
open blincs_verified

namespace BlincsPrimitivesProof

-- ========================================================================== --
-- 0. Basic Scalar & Array Bridge Helpers                                     --
-- ========================================================================== --

def u8ToUInt8 (b : Std.U8) : UInt8 := ⟨b.bv⟩
def u32ToUInt32 (w : Std.U32) : UInt32 := ⟨w.bv⟩
def u64ToUInt64 (w : Std.U64) : UInt64 := ⟨w.bv⟩

def bytesToList {n : Std.Usize} (a : Array Std.U8 n) : List UInt8 :=
  a.val.map u8ToUInt8

def sliceBytesToList (s : Slice Std.U8) : List UInt8 :=
  s.val.map u8ToUInt8

def wordsToList {n : Std.Usize} (a : Array Std.U32 n) : List UInt32 :=
  a.val.map u32ToUInt32

theorem usize_ge_32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  have h := Usize.cMax_bound.2
  rcases System.Platform.numBits_eq with hbits | hbits <;> rw [hbits] at h <;> omega

theorem lt_usize_pow {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ UScalarTy.Usize.numBits :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) usize_ge_32)

private theorem wp_ok {α : Type} (x : α) (P : α → Prop) (h : P x) : ok x ⦃ P ⦄ := by
  simp only [Std.WP.spec_ok]; exact h

private theorem wordsToList_get {n : Std.Usize} (a : Array Std.U32 n) (i : Nat) (hi : i < a.val.length) :
    u32ToUInt32 a.val[i] = BlincsSpec.getW (wordsToList a) i := by
  unfold BlincsSpec.getW wordsToList
  have hlt : i < (a.val.map u32ToUInt32).length := by rw [List.length_map]; exact hi
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]

private theorem u32_add_bridge (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_add x y) = u32ToUInt32 x + u32ToUInt32 y := by
  cases x; cases y; rfl

private theorem u32_rotr_bridge (x : Std.U32) (n : Std.U32) :
    u32ToUInt32 (core.num.U32.rotate_right x n) = BlincsSpec.rotr32 (u32ToUInt32 x) n.val := by
  cases x; cases n; rfl

private theorem u32_of_bv_eq {x : Std.U32} {y : UInt32} (h : x.bv = y.toBitVec) :
    u32ToUInt32 x = y := by
  apply UInt32.eq_of_toBitVec_eq; exact h

private theorem wordsToList_make {n : Std.Usize} (l : List Std.U32) (hl : l.length = n.val) :
    wordsToList (Array.make n l hl) = l.map u32ToUInt32 := by
  unfold wordsToList; simp [Array.make]

-- ========================================================================== --
-- 1. Pure-Rust 7-Round Stock BLAKE3 Compression ≡ BlincsSpec.blake3Compress  --
-- ========================================================================== --

@[step]
theorem rust_rotr32_spec (x n : Std.U32) :
    pure_crypto.rotr32 x n ⦃ out =>
      u32ToUInt32 out = BlincsSpec.rotr32 (u32ToUInt32 x) n.val ⦄ := by
  unfold pure_crypto.rotr32
  exact wp_ok _ _ (u32_rotr_bridge x n)

@[step]
theorem rust_permute_msg_spec (m : Array Std.U32 16#usize) :
    pure_crypto.permute_msg m ⦃ out =>
      wordsToList out = BlincsSpec.permuteMsg (wordsToList m) ⦄ := by
  unfold pure_crypto.permute_msg
  step*
  rw [wordsToList_make]
  unfold BlincsSpec.permuteMsg
  simp only [List.map_cons, List.map_nil, i_post, i1_post, i2_post, i3_post, i4_post, i5_post,
    i6_post, i7_post, i8_post, i9_post, i10_post, i11_post, i12_post, i13_post, i14_post, i15_post,
    wordsToList_get]

@[step]
theorem rust_g_func_spec (s : Array Std.U32 16#usize) (a b c d : Std.Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16)
    (mx my : Std.U32) :
    pure_crypto.g_func s a b c d mx my ⦃ out =>
      wordsToList out =
        BlincsSpec.gStep (wordsToList s) a.val b.val c.val d.val
          (u32ToUInt32 mx) (u32ToUInt32 my) ⦄ := by
  unfold pure_crypto.g_func
  step*
  have hu32_add : ∀ {r x y : Std.U32}, r = core.num.U32.wrapping_add x y →
      u32ToUInt32 r = u32ToUInt32 x + u32ToUInt32 y := fun {r x y} h => h ▸ u32_add_bridge x y
  have hu32_xor : ∀ {r x y : Std.U32}, r.bv = x.bv ^^^ y.bv →
      u32ToUInt32 r = u32ToUInt32 x ^^^ u32ToUInt32 y := fun h => u32_of_bv_eq h
  have hset : ∀ {xs ys : Array Std.U32 16#usize} {k : Std.Usize} {v : Std.U32},
      ys = xs.set k v →
      wordsToList ys = BlincsSpec.setW (wordsToList xs) k.val (u32ToUInt32 v) := fun h => by
    subst h; unfold wordsToList BlincsSpec.setW; simp [List.map_set]
  have hidx : ∀ {xs : Array Std.U32 16#usize} {k : Std.Usize} {r : Std.U32} (hk : k.val < xs.val.length),
      r = xs.val[k.val] → u32ToUInt32 r = BlincsSpec.getW (wordsToList xs) k.val := fun {xs k _} hk h => by
    rw [h]; exact wordsToList_get xs k.val hk
  have hlen : ∀ (xs : Array Std.U32 16#usize), xs.val.length = 16 := fun xs => xs.property
  unfold BlincsSpec.gStep
  rw [hset out_post, i29_post, hu32_xor i28_post1,
      hidx (by rw [hlen]; exact hb) i26_post, hidx (by rw [hlen]; exact hc) i27_post,
      hset s7_post, hu32_add i25_post,
      hidx (by rw [hlen]; exact hc) i23_post, hidx (by rw [hlen]; exact hd) i24_post,
      hset s6_post, i22_post, hu32_xor i21_post1,
      hidx (by rw [hlen]; exact hd) i19_post, hidx (by rw [hlen]; exact ha) i20_post,
      hset s5_post, hu32_add i18_post, hu32_add i17_post,
      hidx (by rw [hlen]; exact ha) i15_post, hidx (by rw [hlen]; exact hb) i16_post,
      hset s4_post, i14_post, hu32_xor i13_post1,
      hidx (by rw [hlen]; exact hb) i11_post, hidx (by rw [hlen]; exact hc) i12_post,
      hset s3_post, hu32_add i10_post,
      hidx (by rw [hlen]; exact hc) i8_post, hidx (by rw [hlen]; exact hd) i9_post,
      hset s2_post, i7_post, hu32_xor i6_post1,
      hidx (by rw [hlen]; exact hd) i4_post, hidx (by rw [hlen]; exact ha) i5_post,
      hset s1_post, hu32_add i3_post, hu32_add i2_post,
      hidx (by rw [hlen]; exact ha) i_post, hidx (by rw [hlen]; exact hb) i1_post]

@[step]
theorem rust_blake3_round_spec (s m : Array Std.U32 16#usize) :
    pure_crypto.blake3_round s m ⦃ out =>
      wordsToList out = BlincsSpec.blake3Round (wordsToList s) (wordsToList m) ⦄ := by
  unfold pure_crypto.blake3_round
  step*
  unfold BlincsSpec.blake3Round
  rw [out_post, s7_post, s6_post, s5_post, s4_post, s3_post, s2_post, s1_post]
  simp only [i_post, i1_post, i2_post, i3_post, i4_post, i5_post, i6_post, i7_post,
    i8_post, i9_post, i10_post, i11_post, i12_post, i13_post, i14_post, i15_post,
    wordsToList_get]

/-- UNCONDITIONAL 7-round stock BLAKE3 compression equivalence (ZERO crypto oracle!). -/
@[step]
theorem rust_blake3_compress_spec
    (cv : Array Std.U32 8#usize) (block : Array Std.U32 16#usize)
    (counter : Std.U64) (block_len flags : Std.U32) :
    pure_crypto.blake3_compress cv block counter block_len flags ⦃ out =>
      wordsToList out =
        BlincsSpec.blake3Compress (wordsToList cv) (wordsToList block)
          (u64ToUInt64 counter) (u32ToUInt32 block_len) (u32ToUInt32 flags) ⦄ := by
  unfold pure_crypto.blake3_compress
  step*
  have hlo : u32ToUInt32 i13 = (u64ToUInt64 counter).toUInt32 := by
    rw [i13_post]; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UScalar.cast .U32 i12).val = ((u64ToUInt64 counter).toUInt32).toNat
    rw [UScalar.cast_val_eq]
    have h12 : i12.val = counter.val % 2 ^ 32 := by
      have hbv : i12.bv = counter.bv &&& 4294967295#64 := i12_post1
      have hnat : i12.bv.toNat = (counter.bv &&& 4294967295#64).toNat := congrArg BitVec.toNat hbv
      change i12.bv.toNat = counter.bv.toNat % 2 ^ 32
      rw [hnat, BitVec.toNat_and]
      have hmask : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
      rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    rw [h12]
    change counter.val % 2 ^ 32 % 2 ^ 32 = counter.val % 2 ^ 32
    exact Nat.mod_mod _ _
  have hhi : u32ToUInt32 i15 = (u64ToUInt64 counter >>> 32).toUInt32 := by
    rw [i15_post]; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UScalar.cast .U32 i14).val = ((u64ToUInt64 counter >>> 32).toUInt32).toNat
    rw [UScalar.cast_val_eq]
    have h14 : i14.val = counter.val / 2 ^ 32 := by
      have hnat : i14.bv.toNat = (counter.bv >>> 32).toNat := congrArg BitVec.toNat i14_post1
      change i14.bv.toNat = counter.bv.toNat / 2 ^ 32
      rw [hnat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h14]
    change (counter.val / 2 ^ 32) % 2 ^ 32 = ((counter.bv >>> 32).toNat) % 2 ^ 32
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hiv0 : u32ToUInt32 i8 = 0x6A09E667 := by rw [i8_post]; unfold pure_crypto.IV; decide
  have hiv1 : u32ToUInt32 i9 = 0xBB67AE85 := by rw [i9_post]; unfold pure_crypto.IV; decide
  have hiv2 : u32ToUInt32 i10 = 0x3C6EF372 := by rw [i10_post]; unfold pure_crypto.IV; decide
  have hiv3 : u32ToUInt32 i11 = 0xA54FF53A := by rw [i11_post]; unfold pure_crypto.IV; decide
  have hinit : wordsToList (Array.make 16#usize [
      i, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i13, i15, block_len, flags]) =
      [BlincsSpec.getW (wordsToList cv) 0, BlincsSpec.getW (wordsToList cv) 1,
       BlincsSpec.getW (wordsToList cv) 2, BlincsSpec.getW (wordsToList cv) 3,
       BlincsSpec.getW (wordsToList cv) 4, BlincsSpec.getW (wordsToList cv) 5,
       BlincsSpec.getW (wordsToList cv) 6, BlincsSpec.getW (wordsToList cv) 7,
       0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
       (u64ToUInt64 counter).toUInt32, (u64ToUInt64 counter >>> 32).toUInt32,
       u32ToUInt32 block_len, u32ToUInt32 flags] := by
    rw [wordsToList_make]
    simp only [List.map_cons, List.map_nil, hiv0, hiv1, hiv2, hiv3, hlo, hhi,
      i_post, i1_post, i2_post, i3_post, i4_post, i5_post, i6_post, i7_post, wordsToList_get]
  have hxor : ∀ {r x y : Std.U32}, r.bv = x.bv ^^^ y.bv →
      u32ToUInt32 r = u32ToUInt32 x ^^^ u32ToUInt32 y := fun h => u32_of_bv_eq h
  rw [wordsToList_make]
  unfold BlincsSpec.blake3Compress
  simp only [List.map_cons, List.map_nil,
    hxor i18_post1, hxor i21_post1, hxor i24_post1, hxor i27_post1,
    hxor i30_post1, hxor i33_post1, hxor i36_post1, hxor i39_post1,
    i16_post, i17_post, i19_post, i20_post, i22_post, i23_post, i25_post, i26_post,
    i28_post, i29_post, i31_post, i32_post, i34_post, i35_post, i37_post, i38_post,
    wordsToList_get, s6_post, s5_post, s4_post, s3_post, s2_post, s1_post,
    s_post, m5_post, m4_post, m3_post, m2_post, m1_post, m_post, hinit]

-- ========================================================================== --
-- 2. Endian Codecs + Pure Stock BLAKE3 `thash_16` / `thash_32` / `thash_raw` --
-- ========================================================================== --

private theorem u8_cast_u32_bridge (b : Std.U8) :
    u32ToUInt32 (UScalar.cast .U32 b) = (u8ToUInt8 b).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UScalar.cast .U32 b).val = b.val
  rw [UScalar.cast_val_eq]
  change b.val % 2 ^ 32 = b.val
  exact Nat.mod_eq_of_lt (Nat.lt_trans b.hBounds (by decide))

private theorem u32_cast_u8_bridge (x r : Std.U32) (hr : r.bv = x.bv &&& 255#32) :
    u8ToUInt8 (UScalar.cast .U8 r) = (u32ToUInt32 x).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UScalar.cast .U8 r).val = x.val % 2 ^ 8
  rw [UScalar.cast_val_eq]
  have hmask : r.val = x.val % 2 ^ 8 := by
    have hnat : r.bv.toNat = (x.bv &&& 255#32).toNat := congrArg BitVec.toNat hr
    change r.bv.toNat = x.bv.toNat % 2 ^ 8
    rw [hnat, BitVec.toNat_and]
    have h255 : (255#32).toNat = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod]
  rw [hmask]
  change x.val % 2 ^ 8 % 2 ^ 8 = x.val % 2 ^ 8
  exact Nat.mod_mod _ _

private theorem u32_shr_bridge (x : Std.U32) (n : Nat) (r : Std.U32)
    (hr : r.bv = x.bv >>> n) (hn : n < 32) :
    u32ToUInt32 r = u32ToUInt32 x >>> UInt32.ofNat n := by
  apply UInt32.eq_of_toBitVec_eq
  change r.bv = x.bv >>> (n % 2 ^ 32 % 32)
  rw [hr, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide)), Nat.mod_eq_of_lt hn]

private theorem u32_shl_bridge (x : Std.U32) (n : Nat) (r : Std.U32)
    (hr : r.bv = x.bv <<< n) (hn : n < 32) :
    u32ToUInt32 r = u32ToUInt32 x <<< UInt32.ofNat n := by
  apply UInt32.eq_of_toBitVec_eq
  change r.bv = x.bv <<< (n % 2 ^ 32 % 32)
  rw [hr, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide)), Nat.mod_eq_of_lt hn]

private theorem u32_or_bridge {r x y : Std.U32} (h : r.bv = x.bv ||| y.bv) :
    u32ToUInt32 r = u32ToUInt32 x ||| u32ToUInt32 y :=
  u32_of_bv_eq h

private theorem sliceBytes_getD (b : Slice Std.U8) (k : Nat) (hk : k < b.val.length) :
    u8ToUInt8 b.val[k] = (sliceBytesToList b).getD k 0 := by
  unfold sliceBytesToList
  have hlt : k < (b.val.map u8ToUInt8).length := by rw [List.length_map]; exact hk
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]

@[step]
theorem rust_load_le32_spec (b : Slice Std.U8) (off : Std.Usize) (hoff : off.val + 4 ≤ b.val.length) :
    pure_crypto.load_le32 b off ⦃ out =>
      u32ToUInt32 out = BlincsSpec.loadLe32 (sliceBytesToList b) off.val ⦄ := by
  unfold pure_crypto.load_le32
  have h0 : off.val < b.val.length := by omega
  have h1 : off.val + 1 < b.val.length := by omega
  have h2 : off.val + 2 < b.val.length := by omega
  have h3 : off.val + 3 < b.val.length := by omega
  have hsz : b.val.length ≤ Usize.max := b.property
  step*
  have hc0 : u32ToUInt32 i1 = ((sliceBytesToList b).getD off.val 0).toUInt32 := by
    rw [i1_post, u8_cast_u32_bridge, i_post, sliceBytes_getD b off.val h0]
  have hc1 : u32ToUInt32 i5 = ((sliceBytesToList b).getD (off.val + 1) 0).toUInt32 <<< 8 := by
    rw [u32_shl_bridge i4 8 i5 i5_post1 (by decide), i4_post, u8_cast_u32_bridge, i3_post]
    have hidx : i2.val = off.val + 1 := i2_post
    simp only [hidx, sliceBytes_getD b (off.val + 1) h1]; rfl
  have hc2 : u32ToUInt32 i10 = ((sliceBytesToList b).getD (off.val + 2) 0).toUInt32 <<< 16 := by
    rw [u32_shl_bridge i9 16 i10 i10_post1 (by decide), i9_post, u8_cast_u32_bridge, i8_post]
    have hidx : i7.val = off.val + 2 := i7_post
    simp only [hidx, sliceBytes_getD b (off.val + 2) h2]; rfl
  have hc3 : u32ToUInt32 i15 = ((sliceBytesToList b).getD (off.val + 3) 0).toUInt32 <<< 24 := by
    rw [u32_shl_bridge i14 24 i15 i15_post1 (by decide), i14_post, u8_cast_u32_bridge, i13_post]
    have hidx : i12.val = off.val + 3 := i12_post
    simp only [hidx, sliceBytes_getD b (off.val + 3) h3]; rfl
  unfold BlincsSpec.loadLe32
  have hor3 : u32ToUInt32 (i11 ||| i15) = u32ToUInt32 i11 ||| u32ToUInt32 i15 :=
    u32_or_bridge rfl
  rw [hor3, u32_or_bridge i11_post1, u32_or_bridge i6_post1, hc0, hc1, hc2, hc3]

private theorem loadWords_getElem {n : Nat} {bs : List UInt8} (k : Nat) (hk : k < n) :
    (BlincsSpec.loadWords bs n)[k]'(by unfold BlincsSpec.loadWords; simp [hk]) =
      BlincsSpec.loadLe32 bs (4 * k) := by
  unfold BlincsSpec.loadWords; simp

private theorem sliceBytes_to_slice {n : Std.Usize} (a : Array Std.U8 n) :
    sliceBytesToList (Array.to_slice a) = bytesToList a := by
  unfold sliceBytesToList bytesToList; simp [Array.to_slice]

private theorem array_set_get_self {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (hi : i.val < (a.set i v).val.length) :
    (a.set i v).val[i.val]'hi = v := by
  have hval : (a.set i v).val = a.val.set i.val v := by simp
  simp only [hval, List.getElem_set_self]

private theorem array_set_get_ne {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (k : Nat) (hk : k < (a.set i v).val.length) (hne : i.val ≠ k) :
    (a.set i v).val[k]'hk = a.val[k]'(by simpa [Array.property] using hk) := by
  have hval : (a.set i v).val = a.val.set i.val v := by simp
  simp only [hval, List.getElem_set_ne hne]

private theorem slice_set_get_self {α : Type} (s : Slice α) (i : Std.Usize) (v : α)
    (hi : i.val < (s.set i v).val.length) :
    (s.set i v).val[i.val]'hi = v := by
  have hval : (s.set i v).val = s.val.set i.val v := by simp
  simp only [hval, List.getElem_set_self]

private theorem slice_set_get_ne {α : Type} (s : Slice α) (i : Std.Usize) (v : α)
    (k : Nat) (hk : k < (s.set i v).val.length) (hne : i.val ≠ k) :
    (s.set i v).val[k]'hk = s.val[k]'(by
      have hlen : (s.set i v).val.length = s.val.length := by simp
      omega) := by
  have hval : (s.set i v).val = s.val.set i.val v := by simp
  simp only [hval, List.getElem_set_ne hne]

@[step]
theorem rust_load_words8_spec (key : Array Std.U8 32#usize) :
    pure_crypto.load_words8 key ⦃ out =>
      wordsToList out = BlincsSpec.loadWords (bytesToList key) 8 ⦄ := by
  unfold pure_crypto.load_words8 pure_crypto.load_words8_loop
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 8), ∀ k (hk : k < p.2.val),
      u32ToUInt32 (p.1.val[k]'(by rw [p.1.property]; exact Nat.lt_of_lt_of_le hk hi)) =
        BlincsSpec.loadLe32 (bytesToList key) (4 * k))
    (measure := fun p => 8 - p.2.val)
  · intro ⟨w, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold pure_crypto.load_words8_loop.body
    by_cases hlt : i < 8#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 8 := hlt
      have hmul_lt : 4 * i.val < 2 ^ UScalarTy.Usize.numBits := lt_usize_pow (by omega)
      have hadd_lt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := lt_usize_pow (by omega)
      step*
      have hs_eq : sliceBytesToList s = bytesToList key := by rw [s_post]; exact sliceBytes_to_slice key
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      simp only [a_post]
      by_cases hki : k = i.val
      · subst hki
        rw [array_set_get_self, i2_post, hs_eq, i1_post]
      · have hklt : k < i.val := by omega
        rw [array_set_get_ne _ _ _ _ _ (Ne.symm hki)]
        exact hinv k hklt
    · simp only [hlt, ↓reduceIte]
      apply wp_ok
      have hi8 : i.val = 8 := by
        have : ¬ (i.val < 8) := hlt
        omega
      apply List.ext_getElem
      · unfold wordsToList BlincsSpec.loadWords; simp [w.property]
      · intro k h1 h2
        have hk8 : k < 8 := by unfold BlincsSpec.loadWords at h2; simp at h2; exact h2
        unfold wordsToList at h1 ⊢
        rw [List.getElem_map, loadWords_getElem k hk8]
        exact hinv k (by omega)
  · exact ⟨by decide, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_load_words16_spec (blk : Array Std.U8 64#usize) :
    pure_crypto.load_words16 blk ⦃ out =>
      wordsToList out = BlincsSpec.loadWords (bytesToList blk) 16 ⦄ := by
  unfold pure_crypto.load_words16 pure_crypto.load_words16_loop
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 16), ∀ k (hk : k < p.2.val),
      u32ToUInt32 (p.1.val[k]'(by rw [p.1.property]; exact Nat.lt_of_lt_of_le hk hi)) =
        BlincsSpec.loadLe32 (bytesToList blk) (4 * k))
    (measure := fun p => 16 - p.2.val)
  · intro ⟨m, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold pure_crypto.load_words16_loop.body
    by_cases hlt : i < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 16 := hlt
      have hmul_lt : 4 * i.val < 2 ^ UScalarTy.Usize.numBits := lt_usize_pow (by omega)
      have hadd_lt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := lt_usize_pow (by omega)
      step*
      have hs_eq : sliceBytesToList s = bytesToList blk := by rw [s_post]; exact sliceBytes_to_slice blk
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      simp only [a_post]
      by_cases hki : k = i.val
      · subst hki
        rw [array_set_get_self, i2_post, hs_eq, i1_post]
      · have hklt : k < i.val := by omega
        rw [array_set_get_ne _ _ _ _ _ (Ne.symm hki)]
        exact hinv k hklt
    · simp only [hlt, ↓reduceIte]
      apply wp_ok
      have hi16 : i.val = 16 := by
        have : ¬ (i.val < 16) := hlt
        omega
      apply List.ext_getElem
      · unfold wordsToList BlincsSpec.loadWords; simp [m.property]
      · intro k h1 h2
        have hk16 : k < 16 := by unfold BlincsSpec.loadWords at h2; simp at h2; exact h2
        unfold wordsToList at h1 ⊢
        rw [List.getElem_map, loadWords_getElem k hk16]
        exact hinv k (by omega)
  · exact ⟨by decide, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_store_le32_spec (out : Slice Std.U8) (off : Std.Usize) (v : Std.U32)
    (hoff : off.val + 4 ≤ out.val.length) :
    pure_crypto.store_le32 out off v ⦃ res =>
      ∃ (hlen : res.val.length = out.val.length),
      u8ToUInt8 (res.val[off.val]'(by omega)) = (u32ToUInt32 v).toUInt8 ∧
      u8ToUInt8 (res.val[off.val + 1]'(by omega)) = ((u32ToUInt32 v) >>> 8).toUInt8 ∧
      u8ToUInt8 (res.val[off.val + 2]'(by omega)) = ((u32ToUInt32 v) >>> 16).toUInt8 ∧
      u8ToUInt8 (res.val[off.val + 3]'(by omega)) = ((u32ToUInt32 v) >>> 24).toUInt8 ∧
      ∀ k (hk : k < res.val.length),
        (k < off.val ∨ off.val + 4 ≤ k) → res.val[k]'hk = out.val[k]'(by omega) ⦄ := by
  unfold pure_crypto.store_le32
  have hsz : out.val.length ≤ Usize.max := out.property
  step*
  · rw [out3_post, out2_post, out1_post]; simp; omega
  · have hlen1 : out1.val.length = out.val.length := by rw [out1_post]; simp
    have hlen2 : out2.val.length = out.val.length := by rw [out2_post]; simp [hlen1]
    have hlen3 : out3.val.length = out.val.length := by rw [out3_post]; simp [hlen2]
    have hlen4 : res.val.length = out.val.length := by rw [res_post]; simp [hlen3]
    have hb0 : u8ToUInt8 i1 = (u32ToUInt32 v).toUInt8 := by
      rw [i1_post]; exact u32_cast_u8_bridge v i i_post1
    have hb1 : u8ToUInt8 i5 = ((u32ToUInt32 v) >>> 8).toUInt8 := by
      rw [i5_post, u32_cast_u8_bridge i2 i3 i3_post1, u32_shr_bridge v 8 i2 i2_post1 (by decide)]; rfl
    have hb2 : u8ToUInt8 i9 = ((u32ToUInt32 v) >>> 16).toUInt8 := by
      rw [i9_post, u32_cast_u8_bridge i6 i7 i7_post1, u32_shr_bridge v 16 i6 i6_post1 (by decide)]; rfl
    have hb3 : u8ToUInt8 i13 = ((u32ToUInt32 v) >>> 24).toUInt8 := by
      rw [i13_post, u32_cast_u8_bridge i10 i11 i11_post1, u32_shr_bridge v 24 i10 i10_post1 (by decide)]; rfl
    refine ⟨hlen4, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [res_post, out3_post, out2_post, out1_post]
      rw [slice_set_get_ne _ _ _ _ _ (by omega), slice_set_get_ne _ _ _ _ _ (by omega),
          slice_set_get_ne _ _ _ _ _ (by omega), slice_set_get_self]; exact hb0
    · simp only [res_post, out3_post, out2_post]
      rw [slice_set_get_ne _ _ _ _ _ (by omega), slice_set_get_ne _ _ _ _ _ (by omega)]
      have h4 : off.val + 1 = i4.val := i4_post.symm
      simp only [h4]; rw [slice_set_get_self]; exact hb1
    · simp only [res_post, out3_post]
      rw [slice_set_get_ne _ _ _ _ _ (by omega)]
      have h8 : off.val + 2 = i8.val := i8_post.symm
      simp only [h8]; rw [slice_set_get_self]; exact hb2
    · simp only [res_post]
      have h12 : off.val + 3 = i12.val := i12_post.symm
      simp only [h12]; rw [slice_set_get_self]; exact hb3
    · intro k hk hko
      simp only [res_post, out3_post, out2_post, out1_post]
      rw [slice_set_get_ne _ _ _ _ _ (by omega), slice_set_get_ne _ _ _ _ _ (by omega),
          slice_set_get_ne _ _ _ _ _ (by omega), slice_set_get_ne _ _ _ _ _ (by omega)]

private theorem storeWords_succ (ws : List UInt32) (m : Nat) :
    BlincsSpec.storeWords ws (m + 1) =
      BlincsSpec.storeWords ws m ++ BlincsSpec.storeLe32Bytes (BlincsSpec.getW ws m) := by
  unfold BlincsSpec.storeWords
  rw [List.range_succ, List.map_append, List.flatten_append]; simp

private theorem storeWords_length (ws : List UInt32) (n : Nat) :
    (BlincsSpec.storeWords ws n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [storeWords_succ, List.length_append, ih]
    simp [BlincsSpec.storeLe32Bytes]; omega

private theorem storeWords_getElem (ws : List UInt32) (n k : Nat) (hk : k < 4 * n) :
    (BlincsSpec.storeWords ws n)[k]'(by rw [storeWords_length]; exact hk) =
      (BlincsSpec.storeLe32Bytes (BlincsSpec.getW ws (k / 4)))[k % 4]'(by
        unfold BlincsSpec.storeLe32Bytes; simp; omega) := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hlen_l : (BlincsSpec.storeWords ws m).length = 4 * m := storeWords_length ws m
    simp only [storeWords_succ]
    by_cases hkm : k < 4 * m
    · rw [List.getElem_append_left (by omega)]
      exact ih hkm
    · rw [List.getElem_append_right (by omega)]
      have hdiv : k / 4 = m := by omega
      have hmod : k - 4 * m = k % 4 := by omega
      simp only [hlen_l, hdiv, hmod]

@[step]
theorem rust_store_words4_spec (w : Array Std.U32 8#usize) :
    pure_crypto.store_words4 w ⦃ out =>
      bytesToList out = BlincsSpec.storeWords (wordsToList w) 4 ⦄ := by
  unfold pure_crypto.store_words4 pure_crypto.store_words4_loop
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 4), ∀ k (hk : k < 4 * p.2.val),
      u8ToUInt8 (p.1.val[k]'(by have hp : p.1.val.length = 16 := p.1.property; omega)) =
        (BlincsSpec.storeLe32Bytes (BlincsSpec.getW (wordsToList w) (k / 4)))[k % 4]'(by
          unfold BlincsSpec.storeLe32Bytes; simp; omega))
    (measure := fun p => 4 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold pure_crypto.store_words4_loop.body
    by_cases hlt : i < 4#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 4 := hlt
      have hmul_lt : 4 * i.val < 2 ^ UScalarTy.Usize.numBits := lt_usize_pow (by omega)
      have hadd_lt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := lt_usize_pow (by omega)
      step*
      have hs_len : s.val.length = 16 := by rw [s_post]; exact out.property
      have hs1_len : s1.val.length = 16 := by rw [s1_post, hs_len]
      have hout1_val : (to_slice_mut_back s1).val = s1.val := by
        rw [to_slice_mut_back_post]; simp [Array.from_slice, hs1_len]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      simp only [hout1_val]
      by_cases hlt_old : k < 4 * i.val
      · have hpres := s1_post5 k (by omega) (Or.inl (by omega))
        rw [hpres]; simp only [s_post]; exact hinv k hlt_old
      · have hw_len : w.val.length = 8 := w.property
        have hw : u32ToUInt32 i2 = BlincsSpec.getW (wordsToList w) i.val := by
          rw [i2_post]; exact wordsToList_get w i.val (by omega)
        have hrem : k = 4 * i.val ∨ k = 4 * i.val + 1 ∨ k = 4 * i.val + 2 ∨ k = 4 * i.val + 3 := by omega
        rcases hrem with rfl | rfl | rfl | rfl
        · have h0 : 4 * i.val = i1.val := i1_post.symm
          have hdiv : i1.val / 4 = i.val := by omega
          have hmod : i1.val % 4 = 0 := by omega
          simp only [h0, hdiv, hmod, s1_post1, hw, BlincsSpec.storeLe32Bytes]; rfl
        · have h0 : 4 * i.val + 1 = i1.val + 1 := by omega
          have hdiv : (i1.val + 1) / 4 = i.val := by omega
          have hmod : (i1.val + 1) % 4 = 1 := by omega
          simp only [h0, hdiv, hmod, s1_post2, hw, BlincsSpec.storeLe32Bytes]; rfl
        · have h0 : 4 * i.val + 2 = i1.val + 2 := by omega
          have hdiv : (i1.val + 2) / 4 = i.val := by omega
          have hmod : (i1.val + 2) % 4 = 2 := by omega
          simp only [h0, hdiv, hmod, s1_post3, hw, BlincsSpec.storeLe32Bytes]; rfl
        · have h0 : 4 * i.val + 3 = i1.val + 3 := by omega
          have hdiv : (i1.val + 3) / 4 = i.val := by omega
          have hmod : (i1.val + 3) % 4 = 3 := by omega
          simp only [h0, hdiv, hmod, s1_post4, hw, BlincsSpec.storeLe32Bytes]; rfl
    · simp only [hlt, ↓reduceIte]
      apply wp_ok
      have hi4 : i.val = 4 := by have : ¬ (i.val < 4) := hlt; omega
      apply List.ext_getElem
      · unfold bytesToList; rw [List.length_map, out.property, storeWords_length]; rfl
      · intro k h1 h2
        have hk16 : k < 16 := by rw [storeWords_length] at h2; exact h2
        unfold bytesToList at h1 ⊢
        rw [List.getElem_map, storeWords_getElem _ 4 k hk16]
        exact hinv k (by omega)
  · exact ⟨by decide, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_store_words8_spec (w : Array Std.U32 8#usize) :
    pure_crypto.store_words8 w ⦃ out =>
      bytesToList out = BlincsSpec.storeWords (wordsToList w) 8 ⦄ := by
  unfold pure_crypto.store_words8 pure_crypto.store_words8_loop
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 8), ∀ k (hk : k < 4 * p.2.val),
      u8ToUInt8 (p.1.val[k]'(by have hp : p.1.val.length = 32 := p.1.property; omega)) =
        (BlincsSpec.storeLe32Bytes (BlincsSpec.getW (wordsToList w) (k / 4)))[k % 4]'(by
          unfold BlincsSpec.storeLe32Bytes; simp; omega))
    (measure := fun p => 8 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold pure_crypto.store_words8_loop.body
    by_cases hlt : i < 8#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 8 := hlt
      have hmul_lt : 4 * i.val < 2 ^ UScalarTy.Usize.numBits := lt_usize_pow (by omega)
      have hadd_lt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := lt_usize_pow (by omega)
      step*
      have hs_len : s.val.length = 32 := by rw [s_post]; exact out.property
      have hs1_len : s1.val.length = 32 := by rw [s1_post, hs_len]
      have hout1_val : (to_slice_mut_back s1).val = s1.val := by
        rw [to_slice_mut_back_post]; simp [Array.from_slice, hs1_len]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      simp only [hout1_val]
      by_cases hlt_old : k < 4 * i.val
      · have hpres := s1_post5 k (by omega) (Or.inl (by omega))
        rw [hpres]; simp only [s_post]; exact hinv k hlt_old
      · have hw_len : w.val.length = 8 := w.property
        have hw : u32ToUInt32 i2 = BlincsSpec.getW (wordsToList w) i.val := by
          rw [i2_post]; exact wordsToList_get w i.val (by omega)
        have hrem : k = 4 * i.val ∨ k = 4 * i.val + 1 ∨ k = 4 * i.val + 2 ∨ k = 4 * i.val + 3 := by omega
        rcases hrem with rfl | rfl | rfl | rfl
        · have h0 : 4 * i.val = i1.val := i1_post.symm
          have hdiv : i1.val / 4 = i.val := by omega
          have hmod : i1.val % 4 = 0 := by omega
          simp only [h0, hdiv, hmod, s1_post1, hw, BlincsSpec.storeLe32Bytes]; rfl
        · have h0 : 4 * i.val + 1 = i1.val + 1 := by omega
          have hdiv : (i1.val + 1) / 4 = i.val := by omega
          have hmod : (i1.val + 1) % 4 = 1 := by omega
          simp only [h0, hdiv, hmod, s1_post2, hw, BlincsSpec.storeLe32Bytes]; rfl
        · have h0 : 4 * i.val + 2 = i1.val + 2 := by omega
          have hdiv : (i1.val + 2) / 4 = i.val := by omega
          have hmod : (i1.val + 2) % 4 = 2 := by omega
          simp only [h0, hdiv, hmod, s1_post3, hw, BlincsSpec.storeLe32Bytes]; rfl
        · have h0 : 4 * i.val + 3 = i1.val + 3 := by omega
          have hdiv : (i1.val + 3) / 4 = i.val := by omega
          have hmod : (i1.val + 3) % 4 = 3 := by omega
          simp only [h0, hdiv, hmod, s1_post4, hw, BlincsSpec.storeLe32Bytes]; rfl
    · simp only [hlt, ↓reduceIte]
      apply wp_ok
      have hi8 : i.val = 8 := by have : ¬ (i.val < 8) := hlt; omega
      apply List.ext_getElem
      · unfold bytesToList; rw [List.length_map, out.property, storeWords_length]; rfl
      · intro k h1 h2
        have hk32 : k < 32 := by rw [storeWords_length] at h2; exact h2
        unfold bytesToList at h1 ⊢
        rw [List.getElem_map, storeWords_getElem _ 8 k hk32]
        exact hinv k (by omega)
  · exact ⟨by decide, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_flags_thash_spec :
    pure_crypto.FLAGS_THASH ⦃ f => u32ToUInt32 f = BlincsSpec.FLAGS_THASH ⦄ := by
  unfold pure_crypto.FLAGS_THASH pure_crypto.CHUNK_START pure_crypto.CHUNK_END
    pure_crypto.ROOT pure_crypto.KEYED_HASH
  step*
  have hi0 : i.bv = 1#32 := BitVec.eq_of_toNat_eq (by change i.val = 1; rw [i_post]; simp [U32.size, U32.numBits])
  have hi1 : i1.bv = 2#32 := BitVec.eq_of_toNat_eq (by change i1.val = 2; rw [i1_post]; simp [U32.size, U32.numBits])
  have hi2 : i2.bv = 3#32 := by
    have h : i2.bv = i.bv ||| i1.bv := i2_post1
    rw [h, hi0, hi1]; decide
  have hi3 : i3.bv = 8#32 := BitVec.eq_of_toNat_eq (by change i3.val = 8; rw [i3_post]; simp [U32.size, U32.numBits])
  have hi4 : i4.bv = 11#32 := by
    have h : i4.bv = i2.bv ||| i3.bv := i4_post1
    rw [h, hi2, hi3]; decide
  have hi5 : i5.bv = 16#32 := BitVec.eq_of_toNat_eq (by change i5.val = 16; rw [i5_post]; simp [U32.size, U32.numBits])
  apply UInt32.eq_of_toBitVec_eq
  change i4.bv ||| i5.bv = 27#32
  rw [hi4, hi5]; decide

/-- UNCONDITIONAL stock BLAKE3 `thash_16` equivalence (ZERO crypto oracle!). -/
@[step]
theorem rust_thash_16_spec (key : Array Std.U8 32#usize) (blk : Array Std.U8 64#usize)
    (block_len : Std.U32) (tweak : Std.U64) :
    pure_crypto.thash_16 key blk block_len tweak ⦃ out =>
      bytesToList out =
        BlincsSpec.thash16 (bytesToList key) (bytesToList blk)
          (u32ToUInt32 block_len) (u64ToUInt64 tweak) ⦄ := by
  unfold pure_crypto.thash_16
  step*
  simp_all [BlincsSpec.thash16]

/-- UNCONDITIONAL stock BLAKE3 `thash_32` equivalence (ZERO crypto oracle!). -/
@[step]
theorem rust_thash_32_spec (key : Array Std.U8 32#usize) (blk : Array Std.U8 64#usize)
    (block_len : Std.U32) (tweak : Std.U64) :
    pure_crypto.thash_32 key blk block_len tweak ⦃ out =>
      bytesToList out =
        BlincsSpec.thash32 (bytesToList key) (bytesToList blk)
          (u32ToUInt32 block_len) (u64ToUInt64 tweak) ⦄ := by
  unfold pure_crypto.thash_32
  step*
  simp_all [BlincsSpec.thash32]

/-- UNCONDITIONAL stock BLAKE3 `thash_block_raw32` equivalence (ZERO crypto oracle!). -/
@[step]
theorem rust_thash_block_raw32_spec (key : Array Std.U8 32#usize) (tweak : Std.U64) :
    pure_crypto.thash_block_raw32 key tweak ⦃ out =>
      bytesToList out =
        BlincsSpec.thashRaw32 (bytesToList key) (u64ToUInt64 tweak) ⦄ := by
  unfold pure_crypto.thash_block_raw32
  step*
  have hzero : wordsToList (Array.repeat 16#usize 0#u32) = List.replicate 16 0 := by decide
  simp_all [BlincsSpec.thashRaw32]
  rfl

-- ========================================================================== --
-- 3. Constant-Time Equality (`ct_eq16`, `ct_eq_bytes`, `glitch_compare_sig`) --
-- ========================================================================== --

private theorem bv8_or_xor_zero_iff (a x y : BitVec 8) :
    (a ||| (x ^^^ y) = 0#8) ↔ (a = 0#8 ∧ x = y) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
      simpa [BitVec.getLsbD_zero] using h1.1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
        Bool.or_eq_false_iff] at h1
      cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp

private theorem u8_eq_zero_iff_bv (x : Std.U8) : (x = 0#u8) ↔ (x.bv = 0#8) := by
  cases x; constructor
  · intro h; injection h
  · intro h; subst h; rfl

private theorem u8_eq_iff_bv (x y : Std.U8) : (x = y) ↔ (x.bv = y.bv) := by
  cases x; cases y; constructor
  · intro h; injection h
  · intro h; subst h; rfl

private theorem u8_or_xor_zero_bridge (acc1 acc x y z : Std.U8)
    (hz : z.bv = x.bv ^^^ y.bv) (ha : acc1.bv = acc.bv ||| z.bv) :
    (acc1 = 0#u8) ↔ (acc = 0#u8 ∧ x = y) := by
  rw [u8_eq_zero_iff_bv, u8_eq_zero_iff_bv, u8_eq_iff_bv]
  have h1 : acc1.bv = acc.bv ||| (x.bv ^^^ y.bv) := by rw [ha, hz]
  rw [h1]; exact bv8_or_xor_zero_iff acc.bv x.bv y.bv

@[step]
theorem rust_ct_eq16_spec (a b : Array Std.U8 16#usize) :
    pure_crypto.ct_eq16 a b ⦃ res => res = decide (a = b) ⦄ := by
  unfold pure_crypto.ct_eq16 pure_crypto.ct_eq16_loop
  have ha16 : a.val.length = 16 := a.property
  have hb16 : b.val.length = 16 := b.property
  have hloop :
      loop (fun (acc1, i1) => pure_crypto.ct_eq16_loop.body a b acc1 i1) (0#u8, 0#usize)
      ⦃ acc => (acc = 0#u8) ↔ a = b ⦄ := by
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ 16),
        (p.1 = 0#u8) ↔ ∀ k (hk : k < p.2.val),
          a.val[k]'(by omega) = b.val[k]'(by omega))
      (measure := fun p => 16 - p.2.val)
    · intro ⟨acc, i⟩ ⟨hi, hinv⟩
      dsimp only at hi hinv
      unfold pure_crypto.ct_eq16_loop.body
      by_cases hlt : i < 16#usize
      · simp only [hlt, ↓reduceIte]
        have hiv : i.val < 16 := hlt
        have hadd_lt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := lt_usize_pow (by omega)
        step*
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        have hacc_iff : (acc1 = 0#u8) ↔ (acc = 0#u8 ∧ i1 = i2) :=
          u8_or_xor_zero_bridge acc1 acc i1 i2 i3 i3_post1 acc1_post1
        rw [hacc_iff, hinv, i1_post, i2_post]
        constructor
        · rintro ⟨hall, hcur⟩ k hk
          by_cases hki : k = i.val
          · subst hki; exact hcur
          · exact hall k (by omega)
        · intro hall
          exact ⟨fun k hk => hall k (by omega), hall i.val (by omega)⟩
      · simp only [hlt, ↓reduceIte]
        apply wp_ok
        dsimp only
        have hi16 : i.val = 16 := by have : ¬ (i.val < 16) := hlt; omega
        rw [hinv]
        constructor
        · intro hall
          apply Aeneas.Std.Array.ext
          apply List.ext_getElem (by omega)
          intro k h1 _; exact hall k (by omega)
        · intro heq k hk; subst heq; rfl
    · exact ⟨by decide, ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩⟩
  step*

@[step]
theorem rust_ct_eq_bytes_spec (a b : Slice Std.U8) :
    pure_crypto.ct_eq_bytes a b ⦃ res => res = decide (a = b) ⦄ := by
  unfold pure_crypto.ct_eq_bytes pure_crypto.ct_eq_bytes_loop
  by_cases hlen : a.val.length ≠ b.val.length
  · have hcond : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hlen
      have := congrArg UScalar.val h
      simpa [Slice.len_val] using this
    simp only [hcond, ↓reduceIte]
    apply wp_ok
    have hab : a ≠ b := fun h => hlen (by rw [h])
    simp [hab]
  · push Not at hlen
    have hcond : (Slice.len a != Slice.len b) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len_val] using hlen
    simp only [hcond]
    have hloop :
        loop (fun (acc1, i1) => pure_crypto.ct_eq_bytes_loop.body a b acc1 i1) (0#u8, 0#usize)
        ⦃ acc => (acc = 0#u8) ↔ a = b ⦄ := by
      apply loop.spec_decr_nat
        (inv := fun p => ∃ (hi : p.2.val ≤ a.val.length),
          (p.1 = 0#u8) ↔ ∀ k (hk : k < p.2.val),
            a.val[k]'(by omega) = b.val[k]'(by omega))
        (measure := fun p => a.val.length - p.2.val)
      · intro ⟨acc, i⟩ ⟨hi, hinv⟩
        dsimp only at hi hinv
        unfold pure_crypto.ct_eq_bytes_loop.body
        by_cases hlt : i < Slice.len a
        · simp only [hlt, ↓reduceIte]
          have hiv : i.val < a.val.length := by
            have : i.val < (Slice.len a).val := hlt
            rw [Slice.len_val] at this; exact this
          have hsz : a.val.length ≤ Usize.max := a.property
          step*
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          have hacc_iff : (acc1 = 0#u8) ↔ (acc = 0#u8 ∧ i2 = i3) :=
            u8_or_xor_zero_bridge acc1 acc i2 i3 i4 i4_post1 acc1_post1
          rw [hacc_iff, hinv, i2_post, i3_post]
          constructor
          · rintro ⟨hall, hcur⟩ k hk
            by_cases hki : k = i.val
            · subst hki; exact hcur
            · exact hall k (by omega)
          · intro hall
            exact ⟨fun k hk => hall k (by omega), hall i.val (by omega)⟩
        · simp only [hlt, ↓reduceIte]
          apply wp_ok
          dsimp only
          have hieq : i.val = a.val.length := by
            have h1 : ¬ (i.val < (Slice.len a).val) := hlt
            have h2 : (Slice.len a).val = a.val.length := Slice.len_val a
            omega
          rw [hinv]
          constructor
          · intro hall
            apply Slice.ext
            apply List.ext_getElem hlen
            intro k h1 _; exact hall k (by omega)
          · intro heq k hk; subst heq; rfl
      · exact ⟨Nat.zero_le _, ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩⟩
    step*

@[step]
theorem rust_glitch_compare_sig_spec (sig_a sig_b : Slice Std.U8) :
    verify.glitch_compare_sig sig_a sig_b ⦃ res => res = decide (sig_a = sig_b) ⦄ := by
  unfold verify.glitch_compare_sig
  exact rust_ct_eq_bytes_spec sig_a sig_b

-- ========================================================================== --
-- 4. 26-bit `shape4` Validator ≡ `BlincsSpec.validShape4` (All 2^32 Headers) --
-- ========================================================================== --

@[step]
theorem rust_validate_shape4_u32_spec (v : Std.U32) :
    shape.validate_shape4_u32 v ⦃ res => res = BlincsSpec.validShape4 (u32ToUInt32 v) ⦄ := by
  unfold shape.validate_shape4_u32 shape.validate_shape4_u32_loop
  step*
  · -- Branch 1: i != 0
    have hs : ((u32ToUInt32 v >>> 26) != 0) = true := by
      have hshr : u32ToUInt32 i = u32ToUInt32 v >>> 26 := u32_shr_bridge v 26 i i_post1 (by decide)
      simp only [bne_iff_ne, ne_eq, ← hshr]
      intro heq
      have hi0 : i = 0#u32 := UScalar.eq_of_val_eq (congrArg UInt32.toNat heq)
      simp_all
    unfold BlincsSpec.validShape4; simp [hs]
  · -- Branch 2: i == 0 (all fields already unpacked by step*!)
    have hs : ((u32ToUInt32 v >>> 26) != 0) = false := by
      have hshr : u32ToUInt32 i = u32ToUInt32 v >>> 26 := u32_shr_bridge v 26 i i_post1 (by decide)
      have hi0 : i = 0#u32 := by
        by_contra hne
        have : (i != 0#u32) = true := by simp [hne]
        contradiction
      simp [← hshr, hi0]; rfl
    have hlt3 : i1.val ≤ 3 := by
      have hn : i1.bv.toNat = (v.bv &&& 3#32).toNat := congrArg BitVec.toNat i1_post1
      change i1.bv.toNat ≤ 3; rw [hn, BitVec.toNat_and]
      have h3 : (3#32).toNat = 2 ^ 2 - 1 := by decide
      rw [h3, Nat.and_two_pow_sub_one_eq_mod]; omega
    have hd_val : d.val = (u32ToUInt32 v &&& 3).toNat + 1 := by
      rw [d_post, UScalar.cast_val_eq, i2_post]
      have h1 : i1.val = (u32ToUInt32 v &&& 3).toNat := by
        change i1.bv.toNat = (v.bv &&& 3#32).toNat; exact congrArg BitVec.toNat i1_post1
      rw [h1, Nat.mod_eq_of_lt (lt_usize_pow (by omega))]
    have hmask63 : ∀ (r x : Std.U32) (n : Nat), r.bv = x.bv &&& 63#32 → x.bv = v.bv >>> n → n < 32 →
        (UScalar.cast .Usize r).val = ((u32ToUInt32 v >>> UInt32.ofNat n) &&& 63).toNat ∧
        (UScalar.cast .Usize r).val ≤ 63 := by
      intro r x n hr hx hn
      have hrv : r.val = ((u32ToUInt32 v >>> UInt32.ofNat n) &&& 63).toNat := by
        have hshr := u32_shr_bridge v n x hx hn
        rw [← hshr]
        exact congrArg BitVec.toNat hr
      have hle63 : r.val ≤ 63 := by
        change r.bv.toNat ≤ 63
        rw [congrArg BitVec.toNat hr, BitVec.toNat_and]
        have h63 : (63#32).toNat = 2 ^ 6 - 1 := by decide
        rw [h63, Nat.and_two_pow_sub_one_eq_mod]; omega
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_usize_pow (by omega))]
      exact ⟨hrv, hle63⟩
    have ⟨hh0, hh0_le⟩ := hmask63 i4 i3 2 i4_post1 i3_post1 (by decide)
    have ⟨hh1, hh1_le⟩ := hmask63 i6 i5 8 i6_post1 i5_post1 (by decide)
    have ⟨hh2, hh2_le⟩ := hmask63 i8 i7 14 i8_post1 i7_post1 (by decide)
    have ⟨hh3, hh3_le⟩ := hmask63 i10 i9 20 i10_post1 i9_post1 (by decide)
    rw [← h0_post] at hh0 hh0_le; rw [← h1_post] at hh1 hh1_le
    rw [← h2_post] at hh2 hh2_le; rw [← h3_post] at hh3 hh3_le
    let hsArr : Array Std.Usize 4#usize := Array.make 4#usize [h0, h1, h2, h3]
    have hhs_len : hsArr.val.length = 4 := hsArr.property
    let laneVal : Nat → Nat := fun k => match k with | 0 => h0.val | 1 => h1.val | 2 => h2.val | _ => h3.val
    let laneOk : Nat → Prop := fun k => if k < d.val then 1 ≤ laneVal k ∧ laneVal k ≤ 40 else laneVal k = 0
    have hhs_get : ∀ (idx : Std.Usize) (hidx : idx.val < 4),
        (hsArr.val[idx.val]'(by omega)).val = laneVal idx.val := by
      intro idx hidx
      have hcases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
      rcases hcases with h | h | h | h <;> simp [hsArr, Array.make, laneVal, h]
    have hspec_iff : (BlincsSpec.validShape4 (u32ToUInt32 v) = true) ↔
        ((∀ k < 4, laneOk k) ∧ 8 ≤ h0.val + h1.val + h2.val + h3.val ∧
         h0.val + h1.val + h2.val + h3.val ≤ 40) := by
      unfold BlincsSpec.validShape4
      have h2' : UInt32.ofNat 2 = 2 := rfl
      have h8' : UInt32.ofNat 8 = 8 := rfl
      have h14' : UInt32.ofNat 14 = 14 := rfl
      have h20' : UInt32.ofNat 20 = 20 := rfl
      rw [h2'] at hh0; rw [h8'] at hh1; rw [h14'] at hh2; rw [h20'] at hh3
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ← hh0, ← hh1, ← hh2, ← hh3, ← hd_val,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨⟨ok0, ok1⟩, ok2⟩, ok3⟩, hsum⟩
        refine ⟨?_, hsum⟩
        intro k hk
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · simpa [laneOk, laneVal, show 0 < d.val by omega] using ok0
        · by_cases h : 1 < d.val <;> simpa [laneOk, laneVal, h] using ok1
        · by_cases h : 2 < d.val <;> simpa [laneOk, laneVal, h] using ok2
        · by_cases h : 3 < d.val <;> simpa [laneOk, laneVal, h] using ok3
      · rintro ⟨hall, hsum⟩
        have h0' := hall 0 (by decide)
        have h1' := hall 1 (by decide)
        have h2'' := hall 2 (by decide)
        have h3' := hall 3 (by decide)
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hsum⟩
        · simpa [laneOk, laneVal, show 0 < d.val by omega] using h0'
        · by_cases h : 1 < d.val <;> simpa [laneOk, laneVal, h] using h1'
        · by_cases h : 2 < d.val <;> simpa [laneOk, laneVal, h] using h2''
        · by_cases h : 3 < d.val <;> simpa [laneOk, laneVal, h] using h3'
    let prefixSum : Nat → Nat := fun k => match k with
      | 0 => 0 | 1 => h0.val | 2 => h0.val + h1.val | 3 => h0.val + h1.val + h2.val | _ => h0.val + h1.val + h2.val + h3.val
    have hmax := usize_max_ge
    apply loop.spec_decr_nat
      (inv := fun p => p.2.val ≤ 4 ∧ p.1.val = prefixSum p.2.val ∧ ∀ k < p.2.val, laneOk k)
      (measure := fun p => 4 - p.2.val)
    · intro ⟨sum, idx⟩ ⟨hidx_le, hsum_eq, hok_prev⟩
      dsimp only at hidx_le hsum_eq hok_prev
      unfold shape.validate_shape4_u32_loop.body
      by_cases hlt4 : idx < 4#usize
      · simp only [hlt4, ↓reduceIte]
        have hidx_lt : idx.val < 4 := hlt4
        have hsum_le : sum.val ≤ 189 := by
          have : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
          rcases this with h | h | h | h <;> simp [hsum_eq, prefixSum, h] <;> omega
        by_cases hltd : idx < d
        · simp only [hltd, ↓reduceIte]
          have hltd' : idx.val < d.val := hltd
          step*
          · -- i1 < 1
            have hi1_val : i1.val = laneVal idx.val := by rw [i1_post]; exact hhs_get idx hidx_lt
            have hnot : ¬ laneOk idx.val := by
              have : i1.val < 1 := ‹_›; simp [laneOk, hltd', ← hi1_val]; omega
            exact (Bool.eq_false_iff.mpr fun h => hnot ((hspec_iff.mp h).1 idx.val hidx_lt)).symm
          · -- i1 > 40
            have hi1_val : i1.val = laneVal idx.val := by rw [i1_post]; exact hhs_get idx hidx_lt
            have hnot : ¬ laneOk idx.val := by
              have : i1.val > 40 := ‹_›; simp [laneOk, hltd', ← hi1_val]; omega
            exact (Bool.eq_false_iff.mpr fun h => hnot ((hspec_iff.mp h).1 idx.val hidx_lt)).symm
          · -- cont invariant + measure
            have hi1_val : i1.val = laneVal idx.val := by rw [i1_post]; exact hhs_get idx hidx_lt
            have hok_cur : laneOk idx.val := by
              have a : ¬ (i1.val < 1) := ‹_›; have b : ¬ (i1.val > 40) := ‹_›
              simp [laneOk, hltd', ← hi1_val]; omega
            refine ⟨by omega, ?_, ?_, by omega⟩
            · have hcases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
              rcases hcases with h | h | h | h <;>
                simp [sum1_post, i2_post, hsum_eq, hi1_val, h, prefixSum, laneVal]
            · intro k hk
              by_cases hki : k = idx.val
              · subst hki; exact hok_cur
              · exact hok_prev k (by omega)
        · simp only [hltd, ↓reduceIte]
          have hltd' : ¬ (idx.val < d.val) := hltd
          step*
          · -- i1 != 0
            have hi1_val : i1.val = laneVal idx.val := by rw [i1_post]; exact hhs_get idx hidx_lt
            have hnz : i1.val ≠ 0 := by
              have hne : (i1 != 0#usize) = true := ‹_›
              intro h0v; have : i1 = 0#usize := UScalar.eq_of_val_eq h0v; simp [this] at hne
            have hnot : ¬ laneOk idx.val := by simp [laneOk, hltd', ← hi1_val, hnz]
            exact (Bool.eq_false_iff.mpr fun h => hnot ((hspec_iff.mp h).1 idx.val hidx_lt)).symm
          · -- cont invariant + measure
            have hi1_val : i1.val = laneVal idx.val := by rw [i1_post]; exact hhs_get idx hidx_lt
            have hi1_z : laneVal idx.val = 0 := by
              have hne : ¬ (i1 != 0#usize) = true := ‹_›
              have : i1 = 0#usize := by
                by_contra h; exact hne (by simp [h])
              rw [← hi1_val, this]; rfl
            have hok_cur : laneOk idx.val := by simp [laneOk, hltd', hi1_z]
            refine ⟨by omega, ?_, ?_, by omega⟩
            · have hcases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
              rcases hcases with h | h | h | h <;>
                simp [i2_post, hsum_eq, h, prefixSum] <;> simp [laneVal, h] at hi1_z <;> omega
            · intro k hk
              by_cases hki : k = idx.val
              · subst hki; exact hok_cur
              · exact hok_prev k (by omega)
      · simp only [hlt4, ↓reduceIte]
        have hidx4 : idx.val = 4 := by have : ¬ (idx.val < 4) := hlt4; omega
        have hsum4 : sum.val = h0.val + h1.val + h2.val + h3.val := by rw [hsum_eq, hidx4]; rfl
        have hall4 : ∀ k < 4, laneOk k := fun k hk => hok_prev k (by omega)
        by_cases hge : sum ≥ 8#usize
        · simp only [hge, ↓reduceIte]; apply wp_ok
          have hge' : 8 ≤ sum.val := hge
          by_cases hle : sum ≤ 40#usize
          · have hle' : sum.val ≤ 40 := hle
            simp only [hle, decide_true]
            exact (hspec_iff.mpr ⟨hall4, by omega, by omega⟩).symm
          · have hle' : ¬ (sum.val ≤ 40) := hle
            simp only [hle, decide_false]
            exact (Bool.eq_false_iff.mpr fun h => hle' (by have := (hspec_iff.mp h).2.2; omega)).symm
        · simp only [hge, ↓reduceIte]; apply wp_ok
          have hge' : ¬ (8 ≤ sum.val) := hge
          exact (Bool.eq_false_iff.mpr fun h => hge' (by have := (hspec_iff.mp h).2.1; omega)).symm
    · exact ⟨by decide, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

-- ========================================================================== --
-- 5. All 9 Rust Tweak Encoders ≡ `BlincsSpec.t*` (< 2^58, Pairwise Disjoint) --
-- ========================================================================== --

private theorem u64_or_val (x y : Std.U64) : (x ||| y).val = x.val ||| y.val := by
  change (x.bv ||| y.bv).toNat = x.bv.toNat ||| y.bv.toNat
  exact BitVec.toNat_or x.bv y.bv

private theorem u64_shl_val {x r : Std.U64} {s : Nat}
    (hr : r.bv = x.bv <<< s) (hs : s < 64) (hx : x.val < 2 ^ (64 - s)) :
    r.val = x.val <<< s := by
  have h1 : r.bv.toNat = (x.bv <<< s).toNat := congrArg BitVec.toNat hr
  change r.bv.toNat = x.bv.toNat <<< s
  rw [h1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hlt : x.bv.toNat * 2 ^ s < 2 ^ 64 := by
    calc x.bv.toNat * 2 ^ s < 2 ^ (64 - s) * 2 ^ s :=
          Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos s)
      _ = 2 ^ ((64 - s) + s) := (Nat.pow_add 2 (64 - s) s).symm
      _ = 2 ^ 64 := by rw [Nat.sub_add_cancel (Nat.le_of_lt hs)]
  exact Nat.mod_eq_of_lt hlt

private theorem u64_or_post_val {r x y : Std.U64} (hr : r.bv = x.bv ||| y.bv) :
    r.val = x.val ||| y.val := by
  have h1 : r.bv.toNat = (x.bv ||| y.bv).toNat := congrArg BitVec.toNat hr
  change r.bv.toNat = x.bv.toNat ||| y.bv.toNat
  rw [h1, BitVec.toNat_or]

@[step]
theorem rust_t_wots_chain_spec (l pos c step : Std.U64)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) (hc : c.val < 64) :
    primitives.t_wots_chain l pos c step ⦃ out =>
      out.val = BlincsSpec.tWotsChain l.val pos.val c.val step.val ⦄ := by
  unfold primitives.t_wots_chain
  step*
  have h0 : i.val = 1 <<< 54 := u64_shl_val i_post1 (by decide) (by decide)
  have h1 : i1.val = l.val <<< 49 := u64_shl_val i1_post1 (by decide) (by omega)
  have h2 : i2.val = i.val ||| i1.val := u64_or_post_val i2_post1
  have h3 : i3.val = pos.val <<< 9 := u64_shl_val i3_post1 (by decide) (by omega)
  have h4 : i4.val = i2.val ||| i3.val := u64_or_post_val i4_post1
  have h5 : i5.val = c.val <<< 2 := u64_shl_val i5_post1 (by decide) (by omega)
  have h6 : i6.val = i4.val ||| i5.val := u64_or_post_val i6_post1
  unfold BlincsSpec.tWotsChain
  rw [u64_or_val, h6, h5, h4, h3, h2, h1, h0]

@[step]
theorem rust_t_wots_prf_spec (l pos pair : Std.U64)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    primitives.t_wots_prf l pos pair ⦃ out =>
      out.val = BlincsSpec.tWotsPrf l.val pos.val pair.val ⦄ := by
  unfold primitives.t_wots_prf
  step*
  have h0 : i.val = 1 <<< 54 := u64_shl_val i_post1 (by decide) (by decide)
  have h1 : i1.val = 1 <<< 51 := u64_shl_val i1_post1 (by decide) (by decide)
  have h2 : i2.val = i.val ||| i1.val := u64_or_post_val i2_post1
  have h3 : i3.val = l.val <<< 49 := u64_shl_val i3_post1 (by decide) (by omega)
  have h4 : i4.val = i2.val ||| i3.val := u64_or_post_val i4_post1
  have h5 : i5.val = pos.val <<< 7 := u64_shl_val i5_post1 (by decide) (by omega)
  have h6 : i6.val = i4.val ||| i5.val := u64_or_post_val i6_post1
  unfold BlincsSpec.tWotsPrf
  rw [u64_or_val, h6, h5, h4, h3, h2, h1, h0]

@[step]
theorem rust_t_wots_fold_spec (l pos st : Std.U64)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    primitives.t_wots_fold l pos st ⦃ out =>
      out.val = BlincsSpec.tWotsFold l.val pos.val st.val ⦄ := by
  unfold primitives.t_wots_fold
  step*
  have h0 : i.val = 1 <<< 54 := u64_shl_val i_post1 (by decide) (by decide)
  have h1 : i1.val = 2 <<< 51 := u64_shl_val i1_post1 (by decide) (by decide)
  have h2 : i2.val = i.val ||| i1.val := u64_or_post_val i2_post1
  have h3 : i3.val = l.val <<< 49 := u64_shl_val i3_post1 (by decide) (by omega)
  have h4 : i4.val = i2.val ||| i3.val := u64_or_post_val i4_post1
  have h5 : i5.val = pos.val <<< 6 := u64_shl_val i5_post1 (by decide) (by omega)
  have h6 : i6.val = i4.val ||| i5.val := u64_or_post_val i6_post1
  unfold BlincsSpec.tWotsFold
  rw [u64_or_val, h6, h5, h4, h3, h2, h1, h0]

@[step]
theorem rust_t_fors_fold_spec (j st : Std.U64) (hj : j.val < 2 ^ 40) :
    primitives.t_fors_fold j st ⦃ out =>
      out.val = BlincsSpec.tForsFold j.val st.val ⦄ := by
  unfold primitives.t_fors_fold
  step*
  have h0 : i.val = 1 <<< 54 := u64_shl_val i_post1 (by decide) (by decide)
  have h1 : i1.val = 3 <<< 51 := u64_shl_val i1_post1 (by decide) (by decide)
  have h2 : i2.val = i.val ||| i1.val := u64_or_post_val i2_post1
  have h3 : i3.val = j.val <<< 4 := u64_shl_val i3_post1 (by decide) (by omega)
  have h4 : i4.val = i2.val ||| i3.val := u64_or_post_val i4_post1
  unfold BlincsSpec.tForsFold
  rw [u64_or_val, h4, h3, h2, h1, h0]

@[step]
theorem rust_t_ht_node_spec (l tree : Std.U64) (hl h : Std.U32) (u : Std.U64)
    (hl_r : l.val < 4) (hhl : hl.val ≤ 40) (hh : h.val ≤ hl.val)
    (htree : tree.val < 2 ^ (40 - hl.val)) :
    primitives.t_ht_node l tree hl h u ⦃ out =>
      out.val = BlincsSpec.tHtNode l.val tree.val hl.val h.val u.val ⦄ := by
  unfold primitives.t_ht_node
  step*
  have hdiff : i.val = hl.val - h.val := i_post
  have h1 : i1.val = 1 <<< (hl.val - h.val) := by
    have := u64_shl_val i1_post1 (by omega) (by
      have : 2 ≤ 2 ^ (64 - i.val) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      change 1 < 2 ^ (64 - i.val); omega)
    rw [hdiff] at this; exact this
  have hslot : heap_slot.val = (1 <<< (hl.val - h.val)) ||| u.val := by
    rw [u64_or_post_val heap_slot_post1, h1]
  have h2 : i2.val = 1 <<< 54 := u64_shl_val i2_post1 (by decide) (by decide)
  have h3 : i3.val = 4 <<< 51 := u64_shl_val i3_post1 (by decide) (by decide)
  have h4 : i4.val = i2.val ||| i3.val := u64_or_post_val i4_post1
  have h5 : i5.val = l.val <<< 40 := u64_shl_val i5_post1 (by decide) (by omega)
  have h6 : i6.val = i4.val ||| i5.val := u64_or_post_val i6_post1
  have h7 : i7.val = tree.val <<< hl.val := u64_shl_val i7_post1 (by omega) (by
    exact Nat.lt_of_lt_of_le htree (Nat.pow_le_pow_right (by decide) (by omega)))
  have h8 : i8.val = i7.val ||| heap_slot.val := u64_or_post_val i8_post1
  unfold BlincsSpec.tHtNode
  rw [u64_or_val, h6, h4, h2, h3, h5, h8, h7, hslot]

@[step]
theorem rust_t_kdf_spec (dom tag : Std.U64) (hd : dom.val < 16) :
    primitives.t_kdf dom tag ⦃ out =>
      out.val = BlincsSpec.tKdf dom.val tag.val ⦄ := by
  unfold primitives.t_kdf
  step*
  have h0 : i.val = 1 <<< 54 := u64_shl_val i_post1 (by decide) (by decide)
  have h1 : i1.val = 5 <<< 51 := u64_shl_val i1_post1 (by decide) (by decide)
  have h2 : i2.val = i.val ||| i1.val := u64_or_post_val i2_post1
  have h3 : i3.val = dom.val <<< 47 := u64_shl_val i3_post1 (by decide) (by omega)
  have h4 : i4.val = i2.val ||| i3.val := u64_or_post_val i4_post1
  unfold BlincsSpec.tKdf
  rw [u64_or_val, h4, h3, h2, h1, h0]

@[step]
theorem rust_t_fors_prf_spec (j idx pair : Std.U64) (hj : j.val < 2 ^ 40) (hi : idx.val < 16) :
    primitives.t_fors_prf j idx pair ⦃ out =>
      out.val = BlincsSpec.tForsPrf j.val idx.val pair.val ⦄ := by
  unfold primitives.t_fors_prf
  step*
  have h1 : i1.val = 1 <<< 56 := u64_shl_val i1_post1 (by decide) (by decide)
  have h2 : i2.val = j.val <<< 15 := u64_shl_val i2_post1 (by decide) (by omega)
  have h3 : i3.val = i1.val ||| i2.val := u64_or_post_val i3_post1
  have h4 : i4.val = idx.val <<< 11 := u64_shl_val i4_post1 (by decide) (by omega)
  have h5 : i5.val = i3.val ||| i4.val := u64_or_post_val i5_post1
  unfold BlincsSpec.tForsPrf
  rw [u64_or_val, h5, h4, h3, h2, h1]

@[step]
theorem rust_t_fors_leaf_spec (j idx g : Std.U64) (hj : j.val < 2 ^ 40) (hi : idx.val < 16) :
    primitives.t_fors_leaf j idx g ⦃ out =>
      out.val = BlincsSpec.tForsLeaf j.val idx.val g.val ⦄ := by
  unfold primitives.t_fors_leaf
  step*
  have h1 : i1.val = 2 <<< 56 := u64_shl_val i1_post1 (by decide) (by decide)
  have h2 : i2.val = j.val <<< 15 := u64_shl_val i2_post1 (by decide) (by omega)
  have h3 : i3.val = i1.val ||| i2.val := u64_or_post_val i3_post1
  have h4 : i4.val = idx.val <<< 11 := u64_shl_val i4_post1 (by decide) (by omega)
  have h5 : i5.val = i3.val ||| i4.val := u64_or_post_val i5_post1
  unfold BlincsSpec.tForsLeaf
  rw [u64_or_val, h5, h4, h3, h2, h1]

@[step]
theorem rust_t_fors_node_spec (j idx : Std.U64) (h : Std.U32) (u : Std.U64)
    (hj : j.val < 2 ^ 40) (hi : idx.val < 16) (hh : h.val < 8) :
    primitives.t_fors_node j idx h u ⦃ out =>
      out.val = BlincsSpec.tForsNode j.val idx.val h.val u.val ⦄ := by
  unfold primitives.t_fors_node
  step*
  have h1 : i1.val = 3 <<< 56 := u64_shl_val i1_post1 (by decide) (by decide)
  have h2 : i2.val = j.val <<< 16 := u64_shl_val i2_post1 (by decide) (by omega)
  have h3 : i3.val = i1.val ||| i2.val := u64_or_post_val i3_post1
  have h4 : i4.val = idx.val <<< 12 := u64_shl_val i4_post1 (by decide) (by omega)
  have h5 : i5.val = i3.val ||| i4.val := u64_or_post_val i5_post1
  have h6 : i6.val = h.val := by
    rw [i6_post, UScalar.cast_val_eq]
    change h.val % 2 ^ 64 = h.val
    exact Nat.mod_eq_of_lt (by omega)
  have h7 : i7.val = h.val <<< 9 := by
    have := u64_shl_val i7_post1 (by decide) (by omega)
    rw [h6] at this; exact this
  have h8 : i8.val = i5.val ||| i7.val := u64_or_post_val i8_post1
  unfold BlincsSpec.tForsNode
  rw [u64_or_val, h8, h7, h5, h4, h3, h2, h1]

-- ========================================================================== --
-- 6. AuditKey Metadata Roundtrip & 6-Way `classify_audit` (Appendix C.3)     --
-- ========================================================================== --

def auditMetaWord (device_id : Std.U32) (count : Std.U64) : BitVec 64 :=
  (count.bv &&& 1099511627775#64) ||| (BitVec.zeroExtend 64 (device_id.bv &&& 16777215#32) <<< 40)

private theorem u64_cast_u8_byte (x y m : Std.U64) (s : Nat)
    (hy : y.bv = x.bv >>> s) (hm : m.bv = y.bv &&& 255#64) :
    (UScalar.cast .U8 m).bv = BitVec.truncate 8 (x.bv >>> s) := by
  apply BitVec.eq_of_toNat_eq
  change (UScalar.cast .U8 m).val = (x.bv >>> s).toNat % 2 ^ 8
  rw [UScalar.cast_val_eq]
  have hmv : m.val = (x.bv >>> s).toNat % 2 ^ 8 := by
    change m.bv.toNat = (x.bv >>> s).toNat % 2 ^ 8
    rw [hm, hy, BitVec.toNat_and]
    have h255 : (255#64).toNat = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod]
  rw [hmv]; exact Nat.mod_mod _ _

@[step]
theorem rust_pack_audit_meta_spec (device_id : Std.U32) (count : Std.U64) :
    audit.pack_audit_meta device_id count ⦃ m =>
      let w := auditMetaWord device_id count
      (m.val[0]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 w ∧
      (m.val[1]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 8) ∧
      (m.val[2]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 16) ∧
      (m.val[3]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 24) ∧
      (m.val[4]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 32) ∧
      (m.val[5]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 40) ∧
      (m.val[6]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 48) ∧
      (m.val[7]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 56) ⦄ := by
  unfold audit.pack_audit_meta
  step*
  have hi2 : i2.bv = BitVec.zeroExtend 64 (device_id.bv &&& 16777215#32) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (BitVec.zeroExtend 64 (device_id.bv &&& 16777215#32)).toNat = (device_id.bv &&& 16777215#32).toNat % 2 ^ 64 from BitVec.toNat_setWidth _ _]
    change i2.val = (device_id.bv &&& 16777215#32).toNat % 2 ^ 64
    rw [i2_post, UScalar.cast_val_eq]
    have h1 : i1.val = (device_id.bv &&& 16777215#32).toNat := congrArg BitVec.toNat i1_post1
    rw [h1]; rfl
  have hlo : lo.bv = auditMetaWord device_id count := by
    unfold auditMetaWord
    have hl : lo.bv = i.bv ||| i3.bv := lo_post1
    have hi : i.bv = count.bv &&& 1099511627775#64 := i_post1
    have h3 : i3.bv = i2.bv <<< 40 := i3_post1
    rw [hl, hi, h3, hi2]
  have h0 : i5.bv = BitVec.truncate 8 lo.bv := by
    rw [i5_post]; exact u64_cast_u8_byte lo lo i4 0 (by simp) i4_post1
  have h1 : i8.bv = BitVec.truncate 8 (lo.bv >>> 8) := by
    rw [i8_post]; exact u64_cast_u8_byte lo i6 i7 8 i6_post1 i7_post1
  have h2 : i11.bv = BitVec.truncate 8 (lo.bv >>> 16) := by
    rw [i11_post]; exact u64_cast_u8_byte lo i9 i10 16 i9_post1 i10_post1
  have h3 : i14.bv = BitVec.truncate 8 (lo.bv >>> 24) := by
    rw [i14_post]; exact u64_cast_u8_byte lo i12 i13 24 i12_post1 i13_post1
  have h4 : i17.bv = BitVec.truncate 8 (lo.bv >>> 32) := by
    rw [i17_post]; exact u64_cast_u8_byte lo i15 i16 32 i15_post1 i16_post1
  have h5 : i20.bv = BitVec.truncate 8 (lo.bv >>> 40) := by
    rw [i20_post]; exact u64_cast_u8_byte lo i18 i19 40 i18_post1 i19_post1
  have h6 : i23.bv = BitVec.truncate 8 (lo.bv >>> 48) := by
    rw [i23_post]; exact u64_cast_u8_byte lo i21 i22 48 i21_post1 i22_post1
  have h7 : i26.bv = BitVec.truncate 8 (lo.bv >>> 56) := by
    rw [i26_post]; exact u64_cast_u8_byte lo i24 i25 56 i24_post1 i25_post1
  simp only [Array.make, hlo] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem u8_cast_u64_bv (b : Std.U8) :
    U64.bv (UScalar.cast .U64 b) = BitVec.zeroExtend 64 b.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.zeroExtend 64 b.bv).toNat = b.bv.toNat % 2 ^ 64 from BitVec.toNat_setWidth _ _]
  change (UScalar.cast .U64 b).val = b.val % 2 ^ 64
  rw [UScalar.cast_val_eq]; rfl

@[step]
theorem rust_unpack_audit_meta_spec (m : Array Std.U8 8#usize) (w : BitVec 64)
    (hb0 : (m.val[0]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 w)
    (hb1 : (m.val[1]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 8))
    (hb2 : (m.val[2]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 16))
    (hb3 : (m.val[3]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 24))
    (hb4 : (m.val[4]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 32))
    (hb5 : (m.val[5]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 40))
    (hb6 : (m.val[6]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 48))
    (hb7 : (m.val[7]'(by have hm : m.val.length = 8 := m.property; omega)).bv = BitVec.truncate 8 (w >>> 56)) :
    audit.unpack_audit_meta m ⦃ p =>
      p.1.bv = BitVec.truncate 32 ((w >>> 40) &&& 16777215#64) ∧
      p.2.bv = w &&& 1099511627775#64 ⦄ := by
  unfold audit.unpack_audit_meta
  step*
  have hc0 : i1.bv = BitVec.zeroExtend 64 (BitVec.truncate 8 w) := by
    rw [i1_post, u8_cast_u64_bv, i_post, hb0]
  have hc1 : i3.bv = BitVec.zeroExtend 64 (BitVec.truncate 8 (w >>> 8)) := by
    rw [i3_post, u8_cast_u64_bv, i2_post, hb1]
  have hc2 : i7.bv = BitVec.zeroExtend 64 (BitVec.truncate 8 (w >>> 16)) := by
    rw [i7_post, u8_cast_u64_bv, i6_post, hb2]
  have hc3 : i11.bv = BitVec.zeroExtend 64 (BitVec.truncate 8 (w >>> 24)) := by
    rw [i11_post, u8_cast_u64_bv, i10_post, hb3]
  have hc4 : i15.bv = BitVec.zeroExtend 64 (BitVec.truncate 8 (w >>> 32)) := by
    rw [i15_post, u8_cast_u64_bv, i14_post, hb4]
  have hc5 : i19.bv = BitVec.zeroExtend 64 (BitVec.truncate 8 (w >>> 40)) := by
    rw [i19_post, u8_cast_u64_bv, i18_post, hb5]
  have hc6 : i23.bv = BitVec.zeroExtend 64 (BitVec.truncate 8 (w >>> 48)) := by
    rw [i23_post, u8_cast_u64_bv, i22_post, hb6]
  have hc7 : i27.bv = BitVec.zeroExtend 64 (BitVec.truncate 8 (w >>> 56)) := by
    rw [i27_post, u8_cast_u64_bv, i26_post, hb7]
  have hv_bv : v.bv =
      i1.bv ||| (i3.bv <<< 8) ||| (i7.bv <<< 16) ||| (i11.bv <<< 24) |||
      (i15.bv <<< 32) ||| (i19.bv <<< 40) ||| (i23.bv <<< 48) ||| (i27.bv <<< 56) := by
    have hv0 : v.bv = i25.bv ||| i28.bv := v_post1
    have h28 : i28.bv = i27.bv <<< 56 := i28_post1
    have h25 : i25.bv = i21.bv ||| i24.bv := i25_post1
    have h24 : i24.bv = i23.bv <<< 48 := i24_post1
    have h21 : i21.bv = i17.bv ||| i20.bv := i21_post1
    have h20 : i20.bv = i19.bv <<< 40 := i20_post1
    have h17 : i17.bv = i13.bv ||| i16.bv := i17_post1
    have h16 : i16.bv = i15.bv <<< 32 := i16_post1
    have h13 : i13.bv = i9.bv ||| i12.bv := i13_post1
    have h12 : i12.bv = i11.bv <<< 24 := i12_post1
    have h9 : i9.bv = i5.bv ||| i8.bv := i9_post1
    have h8 : i8.bv = i7.bv <<< 16 := i8_post1
    have h5 : i5.bv = i1.bv ||| i4.bv := i5_post1
    have h4 : i4.bv = i3.bv <<< 8 := i4_post1
    rw [hv0, h28, h25, h24, h21, h20, h17, h16, h13, h12, h9, h8, h5, h4]
  have hv : v.bv = w := by
    rw [hv_bv, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    apply BitVec.eq_of_getLsbD_eq; intro idx hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    have hcases :
        idx < 8 ∨ (8 ≤ idx ∧ idx < 16) ∨ (16 ≤ idx ∧ idx < 24) ∨
        (24 ≤ idx ∧ idx < 32) ∨ (32 ≤ idx ∧ idx < 40) ∨
        (40 ≤ idx ∧ idx < 48) ∨ (48 ≤ idx ∧ idx < 56) ∨
        (56 ≤ idx ∧ idx < 64) := by omega
    rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h, show idx < 16 by omega, show idx < 24 by omega, show idx < 32 by omega,
        show idx < 40 by omega, show idx < 48 by omega, show idx < 56 by omega]
    · simp [show ¬ (idx < 8) by omega, show idx - 8 < 8 by omega, show idx - 8 < 64 by omega,
        show idx < 16 by omega, show idx < 24 by omega, show idx < 32 by omega,
        show idx < 40 by omega, show idx < 48 by omega, show idx < 56 by omega,
        show 8 + (idx - 8) = idx by omega]
    · simp [show ¬ (idx < 8) by omega, show ¬ (idx - 8 < 8) by omega,
        show ¬ (idx < 16) by omega, show idx - 16 < 8 by omega, show idx - 16 < 64 by omega,
        show idx < 24 by omega, show idx < 32 by omega,
        show idx < 40 by omega, show idx < 48 by omega, show idx < 56 by omega,
        show 16 + (idx - 16) = idx by omega]
    · simp [show ¬ (idx < 8) by omega, show ¬ (idx - 8 < 8) by omega,
        show ¬ (idx - 16 < 8) by omega, show ¬ (idx < 24) by omega,
        show idx - 24 < 8 by omega, show idx - 24 < 64 by omega,
        show idx < 32 by omega, show idx < 40 by omega, show idx < 48 by omega, show idx < 56 by omega,
        show 24 + (idx - 24) = idx by omega]
    · simp [show ¬ (idx < 8) by omega, show ¬ (idx - 8 < 8) by omega,
        show ¬ (idx - 16 < 8) by omega, show ¬ (idx - 24 < 8) by omega,
        show ¬ (idx < 32) by omega, show idx - 32 < 8 by omega, show idx - 32 < 64 by omega,
        show idx < 40 by omega, show idx < 48 by omega, show idx < 56 by omega,
        show 32 + (idx - 32) = idx by omega]
    · simp [show ¬ (idx < 8) by omega, show ¬ (idx - 8 < 8) by omega,
        show ¬ (idx - 16 < 8) by omega, show ¬ (idx - 24 < 8) by omega,
        show ¬ (idx - 32 < 8) by omega, show ¬ (idx < 40) by omega,
        show idx - 40 < 8 by omega, show idx - 40 < 64 by omega,
        show idx < 48 by omega, show idx < 56 by omega,
        show 40 + (idx - 40) = idx by omega]
    · simp [show ¬ (idx < 8) by omega, show ¬ (idx - 8 < 8) by omega,
        show ¬ (idx - 16 < 8) by omega, show ¬ (idx - 24 < 8) by omega,
        show ¬ (idx - 32 < 8) by omega, show ¬ (idx - 40 < 8) by omega,
        show ¬ (idx < 48) by omega, show idx - 48 < 8 by omega, show idx - 48 < 64 by omega,
        show idx < 56 by omega, show 48 + (idx - 48) = idx by omega]
    · simp [show ¬ (idx < 8) by omega, show ¬ (idx - 8 < 8) by omega,
        show ¬ (idx - 16 < 8) by omega, show ¬ (idx - 24 < 8) by omega,
        show ¬ (idx - 32 < 8) by omega, show ¬ (idx - 40 < 8) by omega,
        show ¬ (idx - 48 < 8) by omega, show ¬ (idx < 56) by omega,
        show idx - 56 < 8 by omega, show idx - 56 < 64 by omega,
        show 56 + (idx - 56) = idx by omega]
  constructor
  · apply BitVec.eq_of_toNat_eq
    change device_id.val = ((w >>> 40) &&& 16777215#64).toNat % 2 ^ 32
    rw [device_id_post, UScalar.cast_val_eq]
    have h30a : i30.bv = i29.bv &&& 16777215#64 := i30_post1
    have h29a : i29.bv = v.bv >>> 40 := i29_post1
    have h30 : i30.bv = (w >>> 40) &&& 16777215#64 := by rw [h30a, h29a, hv]
    have hnat : i30.val = ((w >>> 40) &&& 16777215#64).toNat := congrArg BitVec.toNat h30
    rw [hnat]; rfl
  · have hc : count.bv = v.bv &&& 1099511627775#64 := count_post1
    rw [hc, hv]

private theorem bv_getLsbD_lt_pow2 {w : Nat} (x : BitVec w) {k i : Nat}
    (hx : x.toNat < 2 ^ k) (hi : k ≤ i) : x.getLsbD i = false := by
  change x.toNat.testBit i = false
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

/-- Exact pack/unpack roundtrip for ALL `(device_id < 2^24, count < 2^40)` (0 `bv_decide`, 0 `ofReduceBool`!). -/
theorem rust_audit_meta_roundtrip (device_id : Std.U32) (count : Std.U64)
    (hdev : device_id.val < 2 ^ 24) (hcnt : count.val < 2 ^ 40) :
    (do
      let m ← audit.pack_audit_meta device_id count
      audit.unpack_audit_meta m)
    ⦃ p => p = (device_id, count) ⦄ := by
  step*
  have hm24_hi : ∀ i, 24 ≤ i → (16777215#64).getLsbD i = false := fun i hi =>
    bv_getLsbD_lt_pow2 16777215#64 (by decide : (16777215#64).toNat < 2 ^ 24) hi
  have hm24_lo : ∀ i, i < 24 → (16777215#64).getLsbD i = true := by
    intro i hi
    have h24 : (16777215#64).toNat = 2 ^ 24 - 1 := by decide
    change (16777215#64).toNat.testBit i = true
    rw [h24, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have hm24_32_lo : ∀ i, i < 24 → (16777215#32).getLsbD i = true := by
    intro i hi
    have h24 : (16777215#32).toNat = 2 ^ 24 - 1 := by decide
    change (16777215#32).toNat.testBit i = true
    rw [h24, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have hm40_hi : ∀ i, 40 ≤ i → (1099511627775#64).getLsbD i = false := fun i hi =>
    bv_getLsbD_lt_pow2 1099511627775#64 (by decide : (1099511627775#64).toNat < 2 ^ 40) hi
  have hm40_lo : ∀ i, i < 40 → (1099511627775#64).getLsbD i = true := by
    intro i hi
    have h40 : (1099511627775#64).toNat = 2 ^ 40 - 1 := by decide
    change (1099511627775#64).toNat.testBit i = true
    rw [h40, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have h1 : p.1.bv = device_id.bv := by
    rw [p_post]; unfold auditMetaWord
    apply BitVec.eq_of_getLsbD_eq; intro idx hlt32
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hlt32, decide_true, Bool.true_and]
    by_cases h24 : idx < 24
    · simp only [hm24_lo idx h24, Bool.and_true, hm40_hi (40 + idx) (by omega),
        Bool.and_false, Bool.false_or, show 40 + idx < 64 by omega, decide_true,
        show ¬ (40 + idx < 40) by omega, decide_false, Bool.not_false,
        show 40 + idx - 40 = idx by omega, show idx < 64 by omega,
        Bool.true_and, hm24_32_lo idx h24, Bool.and_true]
    · simp only [hm24_hi idx (by omega), Bool.and_false]
      exact (bv_getLsbD_lt_pow2 device_id.bv hdev (by omega)).symm
  have h2 : p.2.bv = count.bv := by
    rw [p_post1]; unfold auditMetaWord
    apply BitVec.eq_of_getLsbD_eq; intro idx hlt64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hlt64,
      decide_true, Bool.true_and]
    by_cases h40 : idx < 40
    · simp only [hm40_lo idx h40, Bool.and_true, h40, decide_true, Bool.not_true,
        Bool.false_and, Bool.or_false]
    · simp only [hm40_hi idx (by omega), Bool.and_false]
      exact (bv_getLsbD_lt_pow2 count.bv hcnt (by omega)).symm
  exact Prod.ext
    (UScalar.eq_of_val_eq (congrArg BitVec.toNat h1))
    (UScalar.eq_of_val_eq (congrArg BitVec.toNat h2))

/-- Exact 6-way operational classification of `audit.classify_audit`. -/
theorem rust_classify_audit_spec
    (prior : Option (Std.U32 × Std.U64)) (device_id : Std.U32) (count : Std.U64)
    (hno_ovf : ∀ p, prior = some p → p.2.val + 1 ≤ U64.max) :
    audit.classify_audit prior device_id count ⦃ cls =>
      (device_id = 0#u32 → cls = .InvalidDevice) ∧
      (device_id ≠ 0#u32 → prior = none → cls = .FirstObserved) ∧
      (∀ pd pc, device_id ≠ 0#u32 → prior = some (pd, pc) → device_id ≠ pd → cls = .OtherDevice) ∧
      (∀ pd pc, device_id ≠ 0#u32 → prior = some (pd, pc) → device_id = pd → count.val = pc.val + 1 → cls = .MonotonicNext) ∧
      (∀ pd pc, device_id ≠ 0#u32 → prior = some (pd, pc) → device_id = pd → count.val > pc.val + 1 → cls = .UnobservedGap) ∧
      (∀ pd pc, device_id ≠ 0#u32 → prior = some (pd, pc) → device_id = pd → count.val ≤ pc.val → cls = .LocalRollback) ⦄ := by
  unfold audit.classify_audit
  cases prior with
  | none =>
    step*
  | some p =>
    rcases p with ⟨pd, pc⟩
    have hovf : pc.val + 1 ≤ U64.max := hno_ovf (pd, pc) rfl
    step*
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
    · have hgt : count.val > pc.val + 1 := by
        have h : count > i := ‹_›; have h' : count.val > i.val := h; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all; omega
    · have hne : count.val ≠ pc.val + 1 := by
        have h : ¬ (count = i) := ‹_›
        intro heq; apply h; apply UScalar.eq_of_val_eq; rw [i_post]; exact heq
      have hle : count.val ≤ pc.val := by
        have h : ¬ (count > i) := ‹_›; have h' : ¬ (count.val > i.val) := h; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all; omega

end BlincsPrimitivesProof
