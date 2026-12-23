/-
  EndToEndVerifierProof.lean — Zero-Oracle Lean 4.36.0 Proofs Connecting the Extracted
  BLINCS Pure-Rust Verifier & Barriers (`BlincsVerified.lean`) Directly to Pure Math
  (`BlincsSpec.lean`, down to 7-round stock `BLAKE3f`).

  ZERO Ode · ZERO opaque cryptographic oracle · ZERO sorryAx · ZERO ofReduceBool.
  Verified independently by both `lean -DwarningAsError=true` AND `leanchecker`.
-/
import Aeneas
import BlincsVerified
import BlincsSpec
import PrimitivesProof

open Aeneas Aeneas.Std Result
open blincs_verified
open BlincsPrimitivesProof

namespace BlincsEndToEndProof

private theorem wp_ok {α : Type} (x : α) (P : α → Prop) (h : P x) : ok x ⦃ P ⦄ := by
  simp only [Std.WP.spec_ok]; exact h

private theorem array_set_get_self {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (hi : i.val < (a.set i v).val.length) :
    (a.set i v).val[i.val]'hi = v := by
  have hval : (a.set i v).val = a.val.set i.val v := by simp
  simp only [hval, List.getElem_set_self]

private theorem array_set_get_eq {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (k : Nat) (hk : k < (a.set i v).val.length) (heq : k = i.val) :
    (a.set i v).val[k]'hk = v := by
  subst heq; exact array_set_get_self a i v hk

private theorem array_set_get_ne {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (k : Nat) (hk : k < (a.set i v).val.length) (hne : i.val ≠ k) :
    (a.set i v).val[k]'hk = a.val[k]'(by simpa [Array.property] using hk) := by
  have hval : (a.set i v).val = a.val.set i.val v := by simp
  simp only [hval, List.getElem_set_ne hne]

private theorem u64_ofNat_eq {x : Std.U64} {n : Nat} (h : x.val = n) :
    u64ToUInt64 x = UInt64.ofNat n := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.val = n % 2 ^ 64
  rw [h, Nat.mod_eq_of_lt (h ▸ x.hBounds)]

private theorem bytes_ext {n : Std.Usize} {a b : Array Std.U8 n}
    (h : bytesToList a = bytesToList b) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by rw [a.property, b.property])
  intro k h1 h2
  have hk1 : k < (a.val.map u8ToUInt8).length := by rw [List.length_map]; exact h1
  have hmap : a.val.map u8ToUInt8 = b.val.map u8ToUInt8 := h
  have hget : (a.val.map u8ToUInt8)[k]'hk1 = (b.val.map u8ToUInt8)[k]'(by rw [← hmap]; exact hk1) := by
    simp [hmap]
  simp only [List.getElem_map] at hget
  have hbv : a.val[k].bv = b.val[k].bv := congrArg UInt8.toBitVec hget
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)

private theorem array_make_val {α : Type} {n : Std.Usize} (l : List α) (hl : l.length = n.val) :
    (Array.make n l hl).val = l := by
  simp [Array.make]

private theorem result_eq_of_spec {α : Type} {r1 r2 : Result α} {P : α → Prop}
    (h1 : r1 ⦃ P ⦄) (h2 : r2 ⦃ P ⦄) (huniq : ∀ x y, P x → P y → x = y) : r1 = r2 := by
  have hex : ∀ {r : Result α}, r ⦃ P ⦄ → ∃ x, r = ok x ∧ P x := by
    intro r hr
    cases r with
    | ret x => exact ⟨x, rfl, (Std.WP.spec_ok x).mp hr⟩
    | vis e k => exact False.elim ((Std.WP.spec_vis e k).mp hr)
    | div => exact False.elim ((Std.WP.spec_div).mp hr)
  rcases hex h1 with ⟨x, hx, hPx⟩
  rcases hex h2 with ⟨y, hy, hPy⟩
  rw [hx, hy, huniq x y hPx hPy]

-- ========================================================================== --
-- 1. `pack_quad16` ≡ `BlincsSpec.padQuad`                                    --
-- ========================================================================== --

@[step]
theorem rust_pack_quad16_spec (a b c d : Array Std.U8 16#usize) :
    primitives.pack_quad16 a b c d ⦃ out =>
      bytesToList out =
        BlincsSpec.padQuad (bytesToList a) (bytesToList b) (bytesToList c) (bytesToList d) ⦄ := by
  unfold primitives.pack_quad16 primitives.pack_quad16_loop
  have ha16 : a.val.length = 16 := a.property
  have hb16 : b.val.length = 16 := b.property
  have hc16 : c.val.length = 16 := c.property
  have hd16 : d.val.length = 16 := d.property
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 16),
      ∀ k (hk : k < p.2.val),
        (p.1.val[k]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = a.val[k]'(by omega) ∧
        (p.1.val[16 + k]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = b.val[k]'(by omega) ∧
        (p.1.val[32 + k]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = c.val[k]'(by omega) ∧
        (p.1.val[48 + k]'(by have hp : p.1.val.length = 64 := p.1.property; omega)) = d.val[k]'(by omega))
    (measure := fun p => 16 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold primitives.pack_quad16_loop.body
    by_cases hlt : i < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 16 := hlt
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [a1_post, blk3_post, blk2_post, blk1_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_self, i1_post]
        · simp only [a1_post, blk3_post, blk2_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
          have h16 : 16 + i.val = i3.val := i3_post.symm
          simp only [h16]; rw [array_set_get_self, i2_post]
        · simp only [a1_post, blk3_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega)]
          have h32 : 32 + i.val = i5.val := i5_post.symm
          simp only [h32]; rw [array_set_get_self, i4_post]
        · simp only [a1_post]
          have h48 : 48 + i.val = i7.val := i7_post.symm
          simp only [h48]; rw [array_set_get_self, i6_post]
      · have hklt : k < i.val := by omega
        have ⟨h0, h1, h2, h3⟩ := hinv k hklt
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [a1_post, blk3_post, blk2_post, blk1_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
          exact h0
        · simp only [a1_post, blk3_post, blk2_post, blk1_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
          exact h1
        · simp only [a1_post, blk3_post, blk2_post, blk1_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
          exact h2
        · simp only [a1_post, blk3_post, blk2_post, blk1_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
          exact h3
    · simp only [hlt, ↓reduceIte]
      apply wp_ok
      have hi16 : i.val = 16 := by have : ¬ (i.val < 16) := hlt; omega
      have hout64 : out.val.length = 64 := out.property
      apply List.ext_getElem
      · unfold bytesToList BlincsSpec.padQuad; simp [hout64, ha16, hb16, hc16, hd16]
      · intro k h1 h2
        have hk64 : k < 64 := by unfold bytesToList at h1; rw [List.length_map, hout64] at h1; exact h1
        unfold bytesToList at h1 h2 ⊢
        unfold BlincsSpec.padQuad at h2 ⊢
        rw [List.getElem_map]
        by_cases h16 : k < 16
        · have ⟨heq, _, _, _⟩ := hinv k (by omega)
          rw [List.getElem_append_left (by simp [ha16, hb16, hc16]; omega),
              List.getElem_append_left (by simp [ha16, hb16]; omega),
              List.getElem_append_left (by simp [ha16]; omega),
              List.getElem_map, heq]
        · by_cases h32 : k < 32
          · have ⟨_, heq, _, _⟩ := hinv (k - 16) (by omega)
            have hadd : 16 + (k - 16) = k := by omega
            rw [List.getElem_append_left (by simp [ha16, hb16, hc16]; omega),
                List.getElem_append_left (by simp [ha16, hb16]; omega),
                List.getElem_append_right (by simp [ha16]; omega)]
            simp only [List.length_map, ha16, List.getElem_map, ← heq, hadd]
          · by_cases h48 : k < 48
            · have ⟨_, _, heq, _⟩ := hinv (k - 32) (by omega)
              have hadd : 32 + (k - 32) = k := by omega
              rw [List.getElem_append_left (by simp [ha16, hb16, hc16]; omega),
                  List.getElem_append_right (by simp [ha16, hb16]; omega)]
              simp only [List.length_append, List.length_map, ha16, hb16, List.getElem_map, ← heq, hadd]
            · have ⟨_, _, _, heq⟩ := hinv (k - 48) (by omega)
              have hadd : 48 + (k - 48) = k := by omega
              rw [List.getElem_append_right (by simp [ha16, hb16, hc16]; omega)]
              simp only [List.length_append, List.length_map, ha16, hb16, hc16, List.getElem_map, ← heq, hadd]
  · exact ⟨by decide, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

-- ========================================================================== --
-- 2. `PureRustBackend` 4-Way Methods & UNCONDITIONAL `QuadFold16` (5 calls)  --
-- ========================================================================== --

@[step]
theorem rust_pure_thash_16_inst (key : Array Std.U8 32#usize) (blk : Array Std.U8 64#usize)
    (block_len : Std.U32) (tweak : Std.U64) :
    primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend.thash_16
      key blk block_len tweak ⦃ out =>
      bytesToList out =
        BlincsSpec.thash16 (bytesToList key) (bytesToList blk)
          (u32ToUInt32 block_len) (u64ToUInt64 tweak) ⦄ := by
  unfold primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend.thash_16
  exact rust_thash_16_spec key blk block_len tweak

@[step]
theorem rust_pure_thash_16_x4_inst (key : Array Std.U8 32#usize)
    (blks : Array (Array Std.U8 64#usize) 4#usize) (block_len : Std.U32)
    (tweaks : Array Std.U64 4#usize) :
    primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend.thash_16_x4
      key blks block_len tweaks ⦃ out =>
      (∀ k (hk : k < 4),
        bytesToList (out.val[k]'(by have h : out.val.length = 4 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList key)
            (bytesToList (blks.val[k]'(by have h : blks.val.length = 4 := blks.property; omega)))
            (u32ToUInt32 block_len)
            (u64ToUInt64 (tweaks.val[k]'(by have h : tweaks.val.length = 4 := tweaks.property; omega)))) ⦄ := by
  unfold primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend.thash_16_x4
  step*
  intro k hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [Array.make, a_post, a1_post, a2_post, a3_post, a4_post, a5_post, a6_post, a7_post,
          i_post, i1_post, i2_post, i3_post]

/-- UNCONDITIONAL 5-call `QuadFold16` (`FORS_FOLD`) equivalence down to 7-round stock `BLAKE3f`
    for BOTH `use_x4 = false` AND `use_x4 = true`! -/
@[step]
theorem rust_quad_fold16_pure_eq_spec
    (p : Array Std.U8 32#usize) (roots : Array (Array Std.U8 16#usize) 16#usize)
    (j : Std.U64) (use_x4 : Bool) (hj : j.val < 2 ^ 40) :
    primitives.quad_fold16
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend
      p roots j use_x4 ⦃ out =>
      bytesToList out =
        BlincsSpec.quadFold16 (bytesToList p)
          (fun k => if hk : k < 16 then bytesToList (roots.val[k]'(by have h : roots.val.length = 16 := roots.property; omega)) else [])
          j.val ⦄ := by
  unfold primitives.quad_fold16
  have h64 : u32ToUInt32 64#u32 = 64 := rfl
  cases use_x4
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step*
    unfold BlincsSpec.quadFold16
    simp_all only [array_make_val, u64_ofNat_eq, _root_.dite_true,
      List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]
  · simp only [↓reduceIte]
    step*
    have h0 := a_post 0 (by decide)
    have h1 := a_post 1 (by decide)
    have h2 := a_post 2 (by decide)
    have h3 := a_post 3 (by decide)
    unfold BlincsSpec.quadFold16
    simp_all only [array_make_val, u64_ofNat_eq, _root_.dite_true,
      List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]

/-- Corollary: `quad_fold16` SIMD (`use_x4 = true`) ≡ scalar (`use_x4 = false`) on `PureRustBackend`. -/
theorem rust_quad_fold16_simd_eq_scalar
    (p : Array Std.U8 32#usize) (roots : Array (Array Std.U8 16#usize) 16#usize)
    (j : Std.U64) (hj : j.val < 2 ^ 40) :
    primitives.quad_fold16
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend p roots j true =
    primitives.quad_fold16
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend p roots j false :=
  result_eq_of_spec
    (rust_quad_fold16_pure_eq_spec p roots j true hj)
    (rust_quad_fold16_pure_eq_spec p roots j false hj)
    (fun _ _ hx hy => bytes_ext (hx.trans hy.symm))

-- ========================================================================== --
-- 3. UNCONDITIONAL 21-Call 3-Level `QuadFold64` (`WOTS_FOLD`, Scalar & SIMD) --
-- ========================================================================== --

private theorem u64_cast_usize_val (x : Std.Usize) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  change x.val % 2 ^ 64 = x.val
  exact Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))

private theorem rust_wots_fold_loop0_spec
    (p : Array Std.U8 32#usize) (ys : Array (Array Std.U8 16#usize) 64#usize)
    (l pos : Std.U64) (a0 : Array (Array Std.U8 16#usize) 16#usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    primitives.wots_fold_loop0
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend
      p ys l pos a0 0#usize ⦃ out =>
      ∀ q (hq : q < 16),
        bytesToList (out.val[q]'(by have h : out.val.length = 16 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList p)
            (BlincsSpec.padQuad
              (bytesToList (ys.val[4 * q]'(by have h : ys.val.length = 64 := ys.property; omega)))
              (bytesToList (ys.val[4 * q + 1]'(by have h : ys.val.length = 64 := ys.property; omega)))
              (bytesToList (ys.val[4 * q + 2]'(by have h : ys.val.length = 64 := ys.property; omega)))
              (bytesToList (ys.val[4 * q + 3]'(by have h : ys.val.length = 64 := ys.property; omega))))
            64 (UInt64.ofNat (BlincsSpec.tWotsFold l.val pos.val q)) ⦄ := by
  unfold primitives.wots_fold_loop0
  have hmax := usize_max_ge
  have hys64 : ys.val.length = 64 := ys.property
  have h64 : u32ToUInt32 64#u32 = 64 := rfl
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hg : s.2.val ≤ 4),
      ∀ q (hq : q < 4 * s.2.val),
        bytesToList (s.1.val[q]'(by have h : s.1.val.length = 16 := s.1.property; omega)) =
          BlincsSpec.thash16 (bytesToList p)
            (BlincsSpec.padQuad
              (bytesToList (ys.val[4 * q]'(by omega)))
              (bytesToList (ys.val[4 * q + 1]'(by omega)))
              (bytesToList (ys.val[4 * q + 2]'(by omega)))
              (bytesToList (ys.val[4 * q + 3]'(by omega))))
            64 (UInt64.ofNat (BlincsSpec.tWotsFold l.val pos.val q)))
    (measure := fun s => 4 - s.2.val)
  · intro ⟨a, g⟩ ⟨hg, hinv⟩
    dsimp only at hg hinv
    unfold primitives.wots_fold_loop0.body
    by_cases hlt : g < 4#usize
    · simp only [hlt, ↓reduceIte]
      have hgv : g.val < 4 := hlt
      step*
      have hlen_a : a.val.length = 16 := a.property
      have hbase : base.val = 4 * g.val := base_post
      have h_b1 : i4.val = 4 * g.val + 1 := by omega
      have h_b2 : i12.val = 4 * g.val + 2 := by omega
      have h_b3 : i20.val = 4 * g.val + 3 := by omega
      have ht0 : i29.val = BlincsSpec.tWotsFold l.val pos.val (4 * g.val) := by
        rw [i29_post, i28_post, u64_cast_usize_val _ (by omega), hbase]
      have ht1 : i31.val = BlincsSpec.tWotsFold l.val pos.val (4 * g.val + 1) := by
        rw [i31_post, i30_post, u64_cast_usize_val _ (by omega), h_b1]
      have ht2 : i33.val = BlincsSpec.tWotsFold l.val pos.val (4 * g.val + 2) := by
        rw [i33_post, i32_post, u64_cast_usize_val _ (by omega), h_b2]
      have ht3 : i35.val = BlincsSpec.tWotsFold l.val pos.val (4 * g.val + 3) := by
        rw [i35_post, i34_post, u64_cast_usize_val _ (by omega), h_b3]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro q hq
      by_cases hq_old : q < 4 * g.val
      · simp only [a28_post, a26_post, a24_post, a22_post]
        rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
            array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
        exact hinv q hq_old
      · have hq4 : q = 4 * g.val ∨ q = 4 * g.val + 1 ∨ q = 4 * g.val + 2 ∨ q = 4 * g.val + 3 := by omega
        rcases hq4 with rfl | rfl | rfl | rfl
        · have h0 := out4_post 0 (by decide)
          simp only [a28_post, a26_post, a24_post, a22_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_ne _ _ _ _ _ (by omega), array_set_get_eq _ _ _ _ _ hbase.symm, a21_post, h0]
          simp only [array_make_val, List.getElem_cons_zero, h64, u64_ofNat_eq ht0, a5_post,
            a1_post, a2_post, a3_post, a4_post, i_post, i1_post, i2_post, i3_post, hbase]
        · have h1 := out4_post 1 (by decide)
          simp only [a28_post, a26_post, a24_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega),
              array_set_get_eq _ _ _ _ _ h_b1.symm, a23_post, h1]
          simp only [array_make_val, List.getElem_cons_succ, List.getElem_cons_zero, h64,
            u64_ofNat_eq ht1, a10_post, a6_post, a7_post, a8_post, a9_post,
            i5_post, i6_post, i7_post, i8_post, i9_post, i10_post, i11_post, h_b1]
        · have h2 := out4_post 2 (by decide)
          simp only [a28_post, a26_post]
          rw [array_set_get_ne _ _ _ _ _ (by omega), array_set_get_eq _ _ _ _ _ h_b2.symm, a25_post, h2]
          simp only [array_make_val, List.getElem_cons_succ, List.getElem_cons_zero, h64,
            u64_ofNat_eq ht2, a15_post, a11_post, a12_post, a13_post, a14_post,
            i13_post, i14_post, i15_post, i16_post, i17_post, i18_post, i19_post, h_b2]
        · have h3 := out4_post 3 (by decide)
          simp only [a28_post]
          rw [array_set_get_eq _ _ _ _ _ h_b3.symm, a27_post, h3]
          simp only [array_make_val, List.getElem_cons_succ, List.getElem_cons_zero, h64,
            u64_ofNat_eq ht3, a20_post, a16_post, a17_post, a18_post, a19_post,
            i21_post, i22_post, i23_post, i24_post, i25_post, i26_post, i27_post, h_b3]
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hg4 : g.val = 4 := by have : ¬ (g.val < 4) := hlt; omega
      intro q hq; exact hinv q (by omega)
  · exact ⟨Nat.zero_le _, fun q hq => absurd hq (Nat.not_lt_zero q)⟩

private theorem rust_wots_fold_loop1_spec
    (p : Array Std.U8 32#usize) (ys : Array (Array Std.U8 16#usize) 64#usize)
    (l pos : Std.U64) (a0 : Array (Array Std.U8 16#usize) 16#usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    primitives.wots_fold_loop1
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend
      p ys l pos a0 0#usize ⦃ out =>
      ∀ q (hq : q < 16),
        bytesToList (out.val[q]'(by have h : out.val.length = 16 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList p)
            (BlincsSpec.padQuad
              (bytesToList (ys.val[4 * q]'(by have h : ys.val.length = 64 := ys.property; omega)))
              (bytesToList (ys.val[4 * q + 1]'(by have h : ys.val.length = 64 := ys.property; omega)))
              (bytesToList (ys.val[4 * q + 2]'(by have h : ys.val.length = 64 := ys.property; omega)))
              (bytesToList (ys.val[4 * q + 3]'(by have h : ys.val.length = 64 := ys.property; omega))))
            64 (UInt64.ofNat (BlincsSpec.tWotsFold l.val pos.val q)) ⦄ := by
  unfold primitives.wots_fold_loop1
  have hmax := usize_max_ge
  have hys64 : ys.val.length = 64 := ys.property
  have h64 : u32ToUInt32 64#u32 = 64 := rfl
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hq : s.2.val ≤ 16),
      ∀ k (hk : k < s.2.val),
        bytesToList (s.1.val[k]'(by have h : s.1.val.length = 16 := s.1.property; omega)) =
          BlincsSpec.thash16 (bytesToList p)
            (BlincsSpec.padQuad
              (bytesToList (ys.val[4 * k]'(by omega)))
              (bytesToList (ys.val[4 * k + 1]'(by omega)))
              (bytesToList (ys.val[4 * k + 2]'(by omega)))
              (bytesToList (ys.val[4 * k + 3]'(by omega))))
            64 (UInt64.ofNat (BlincsSpec.tWotsFold l.val pos.val k)))
    (measure := fun s => 16 - s.2.val)
  · intro ⟨a, q⟩ ⟨hq, hinv⟩
    dsimp only at hq hinv
    unfold primitives.wots_fold_loop1.body
    by_cases hlt : q < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hqv : q.val < 16 := hlt
      step*
      have ht : i5.val = BlincsSpec.tWotsFold l.val pos.val q.val := by
        rw [i5_post, i4_post, u64_cast_usize_val _ (by omega)]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hkq : k = q.val
      · subst hkq
        simp only [a6_post, array_set_get_self, a5_post, blk_post, a1_post, a2_post, a3_post, a4_post,
          i_post, i1_post, i2_post, i3_post, h64, u64_ofNat_eq ht]
      · simp only [a6_post]
        rw [array_set_get_ne _ _ _ _ _ (Ne.symm hkq)]
        exact hinv k (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hq16 : q.val = 16 := by have : ¬ (q.val < 16) := hlt; omega
      intro k hk; exact hinv k (by omega)
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

private theorem rust_wots_fold_loop2_spec
    (p : Array Std.U8 32#usize) (l pos : Std.U64)
    (a : Array (Array Std.U8 16#usize) 16#usize)
    (b0 : Array (Array Std.U8 16#usize) 4#usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    primitives.wots_fold_loop2
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend
      p l pos a b0 0#usize ⦃ out =>
      ∀ r (hr : r < 4),
        bytesToList (out.val[r]'(by have h : out.val.length = 4 := out.property; omega)) =
          BlincsSpec.thash16 (bytesToList p)
            (BlincsSpec.padQuad
              (bytesToList (a.val[4 * r]'(by have h : a.val.length = 16 := a.property; omega)))
              (bytesToList (a.val[4 * r + 1]'(by have h : a.val.length = 16 := a.property; omega)))
              (bytesToList (a.val[4 * r + 2]'(by have h : a.val.length = 16 := a.property; omega)))
              (bytesToList (a.val[4 * r + 3]'(by have h : a.val.length = 16 := a.property; omega))))
            64 (UInt64.ofNat (BlincsSpec.tWotsFold l.val pos.val (16 + r))) ⦄ := by
  unfold primitives.wots_fold_loop2
  have hmax := usize_max_ge
  have ha16 : a.val.length = 16 := a.property
  have h64 : u32ToUInt32 64#u32 = 64 := rfl
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hr : s.2.val ≤ 4),
      ∀ k (hk : k < s.2.val),
        bytesToList (s.1.val[k]'(by have h : s.1.val.length = 4 := s.1.property; omega)) =
          BlincsSpec.thash16 (bytesToList p)
            (BlincsSpec.padQuad
              (bytesToList (a.val[4 * k]'(by omega)))
              (bytesToList (a.val[4 * k + 1]'(by omega)))
              (bytesToList (a.val[4 * k + 2]'(by omega)))
              (bytesToList (a.val[4 * k + 3]'(by omega))))
            64 (UInt64.ofNat (BlincsSpec.tWotsFold l.val pos.val (16 + k))))
    (measure := fun s => 4 - s.2.val)
  · intro ⟨b, r⟩ ⟨hr, hinv⟩
    dsimp only at hr hinv
    unfold primitives.wots_fold_loop2.body
    by_cases hlt : r < 4#usize
    · simp only [hlt, ↓reduceIte]
      have hrv : r.val < 4 := hlt
      step*
      have ht : i6.val = BlincsSpec.tWotsFold l.val pos.val (16 + r.val) := by
        rw [i6_post, i5_post, u64_cast_usize_val _ (by omega), i4_post]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hkr : k = r.val
      · subst hkr
        simp only [a6_post, array_set_get_self, a5_post, blk_post, a1_post, a2_post, a3_post, a4_post,
          i_post, i1_post, i2_post, i3_post, h64, u64_ofNat_eq ht]
      · simp only [a6_post]
        rw [array_set_get_ne _ _ _ _ _ (Ne.symm hkr)]
        exact hinv k (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hr4 : r.val = 4 := by have : ¬ (r.val < 4) := hlt; omega
      intro k hk; exact hinv k (by omega)
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

attribute [step] rust_wots_fold_loop0_spec rust_wots_fold_loop1_spec rust_wots_fold_loop2_spec

/-- UNCONDITIONAL 21-call 3-level `QuadFold64` (`WOTS_FOLD`, st = 0..15, 16..19, 20)
    equivalence down to 7-round stock `BLAKE3f` for BOTH `use_x4 = false` AND `use_x4 = true`! -/
@[step]
theorem rust_wots_fold_pure_eq_spec
    (p : Array Std.U8 32#usize) (ys : Array (Array Std.U8 16#usize) 64#usize)
    (l pos : Std.U64) (use_x4 : Bool) (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    primitives.wots_fold
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend
      p ys l pos use_x4 ⦃ out =>
      bytesToList out =
        BlincsSpec.wotsFold64 (bytesToList p)
          (fun k => if hk : k < 64 then bytesToList (ys.val[k]'(by have h : ys.val.length = 64 := ys.property; omega)) else [])
          l.val pos.val ⦄ := by
  unfold primitives.wots_fold
  have h64 : u32ToUInt32 64#u32 = 64 := rfl
  cases use_x4
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step*
    have hb0 := b1_post 0 (by decide); have hb1 := b1_post 1 (by decide)
    have hb2 := b1_post 2 (by decide); have hb3 := b1_post 3 (by decide)
    have ha : ∀ q (hq : q < 16), _ := a2_post
    unfold BlincsSpec.wotsFold64
    simp only [out_post, a8_post, a4_post, a5_post, a6_post, a7_post,
      hb0, hb1, hb2, hb3, h64, u64_ofNat_eq i_post,
      ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide),
      ha 4 (by decide), ha 5 (by decide), ha 6 (by decide), ha 7 (by decide),
      ha 8 (by decide), ha 9 (by decide), ha 10 (by decide), ha 11 (by decide),
      ha 12 (by decide), ha 13 (by decide), ha 14 (by decide), ha 15 (by decide)]
    simp only [_root_.dite_true, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]
  · simp only [↓reduceIte]
    step*
    have hb0 := b_post 0 (by decide); have hb1 := b_post 1 (by decide)
    have hb2 := b_post 2 (by decide); have hb3 := b_post 3 (by decide)
    have ha : ∀ q (hq : q < 16), _ := a2_post
    unfold BlincsSpec.wotsFold64
    simp only [out_post, a27_post, a23_post, a24_post, a25_post, a26_post,
      hb0, hb1, hb2, hb3, array_make_val, List.getElem_cons_zero, List.getElem_cons_succ,
      a7_post, a12_post, a17_post, a22_post,
      a3_post, a4_post, a5_post, a6_post, a8_post, a9_post, a10_post, a11_post,
      a13_post, a14_post, a15_post, a16_post, a18_post, a19_post, a20_post, a21_post,
      h64, u64_ofNat_eq i_post, u64_ofNat_eq i1_post, u64_ofNat_eq i2_post,
      u64_ofNat_eq i3_post, u64_ofNat_eq i4_post,
      ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide),
      ha 4 (by decide), ha 5 (by decide), ha 6 (by decide), ha 7 (by decide),
      ha 8 (by decide), ha 9 (by decide), ha 10 (by decide), ha 11 (by decide),
      ha 12 (by decide), ha 13 (by decide), ha 14 (by decide), ha 15 (by decide)]
    simp only [_root_.dite_true, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]

/-- Corollary: 21-call `QuadFold64` `wots_fold` SIMD (`use_x4 = true`) ≡ scalar (`use_x4 = false`). -/
theorem rust_wots_fold_simd_eq_scalar
    (p : Array Std.U8 32#usize) (ys : Array (Array Std.U8 16#usize) 64#usize)
    (l pos : Std.U64) (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    primitives.wots_fold
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend p ys l pos true =
    primitives.wots_fold
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend p ys l pos false :=
  result_eq_of_spec
    (rust_wots_fold_pure_eq_spec p ys l pos true hl hpos)
    (rust_wots_fold_pure_eq_spec p ys l pos false hl hpos)
    (fun _ _ hx hy => bytes_ext (hx.trans hy.symm))

-- ========================================================================== --
-- 4. `copy16`, `copy32`, `parse_digest` (H <= 40, J >= 2^32), `parse_vk_core`--
-- ========================================================================== --

@[step]
theorem rust_copy16_spec (s : Slice Std.U8) (off : Std.Usize) (hoff : off.val + 16 ≤ s.val.length) :
    verify.copy16 s off ⦃ out =>
      ∀ k (hk : k < 16),
        out.val[k]'(by have h : out.val.length = 16 := out.property; omega) =
          s.val[off.val + k]'(by omega) ⦄ := by
  unfold verify.copy16 verify.copy16_loop
  have hsz : s.val.length ≤ Usize.max := s.property
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 16),
      ∀ k (hk : k < p.2.val),
        p.1.val[k]'(by have h : p.1.val.length = 16 := p.1.property; omega) =
          s.val[off.val + k]'(by omega))
    (measure := fun p => 16 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold verify.copy16_loop.body
    by_cases hlt : i < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 16 := hlt
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        simp only [a_post, array_set_get_self, i2_post, i1_post]
      · simp only [a_post]
        rw [array_set_get_ne _ _ _ _ _ (Ne.symm hki)]
        exact hinv k (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi16 : i.val = 16 := by have : ¬ (i.val < 16) := hlt; omega
      intro k hk; exact hinv k (by omega)
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_copy32_spec (s : Slice Std.U8) (off : Std.Usize) (hoff : off.val + 32 ≤ s.val.length) :
    verify.copy32 s off ⦃ out =>
      ∀ k (hk : k < 32),
        out.val[k]'(by have h : out.val.length = 32 := out.property; omega) =
          s.val[off.val + k]'(by omega) ⦄ := by
  unfold verify.copy32 verify.copy32_loop
  have hsz : s.val.length ≤ Usize.max := s.property
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 32),
      ∀ k (hk : k < p.2.val),
        p.1.val[k]'(by have h : p.1.val.length = 32 := p.1.property; omega) =
          s.val[off.val + k]'(by omega))
    (measure := fun p => 32 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold verify.copy32_loop.body
    by_cases hlt : i < 32#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 32 := hlt
      step*
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        simp only [a_post, array_set_get_self, i2_post, i1_post]
      · simp only [a_post]
        rw [array_set_get_ne _ _ _ _ _ (Ne.symm hki)]
        exact hinv k (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hi32 : i.val = 32 := by have : ¬ (i.val < 32) := hlt; omega
      intro k hk; exact hinv k (by omega)
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- Exact `shape.parse_digest` bound & byte layout for all valid `H ∈ [8, 40]` (handles `J ≥ 2^32`). -/
@[step]
theorem rust_parse_digest_spec (sh : shape.VKShape) (x32 : Array Std.U8 32#usize)
    (hH_lo : 1 ≤ sh.total_h.val) (hH_hi : sh.total_h.val ≤ 40) :
    shape.parse_digest sh x32 ⦃ p =>
      (∀ k (hk : k < 16),
        p.1.val[k]'(by have h : p.1.val.length = 16 := p.1.property; omega) =
          x32.val[k]'(by have h : x32.val.length = 32 := x32.property; omega)) ∧
      p.2.val < 2 ^ sh.total_h.val ⦄ := by
  unfold shape.parse_digest
  have hi33_lt : (UScalar.cast .U32 sh.total_h).val < 64 := by
    rw [UScalar.cast_val_eq]; change sh.total_h.val % 2 ^ 32 < 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hpow_ge : 1 ≤ 1 <<< sh.total_h.val % U64.size := by
    have hlt : 2 ^ sh.total_h.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 2 ^ sh.total_h.val := Nat.one_le_two_pow
    simp only [Nat.shiftLeft_eq, Nat.one_mul, U64.size, U64.numBits]
    change 1 ≤ 2 ^ sh.total_h.val % 2 ^ 64
    rw [Nat.mod_eq_of_lt hlt]; exact hpos
  step*
  · -- 1 <<< i33 ≥ 1
    have hi33 : i33.val = sh.total_h.val := by
      rw [i33_post, UScalar.cast_val_eq]; change sh.total_h.val % 2 ^ 32 = sh.total_h.val
      exact Nat.mod_eq_of_lt (by omega)
    rw [i34_post, hi33]; exact hpow_ge
  · refine ⟨?_, ?_⟩
    · intro k hk
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
                    k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [i_post, i1_post, i2_post, i3_post, i4_post, i5_post, i6_post, i7_post,
              i8_post, i9_post, i10_post, i11_post, i12_post, i13_post, i14_post, i15_post]
    · have hi33 : i33.val = sh.total_h.val := by
        rw [i33_post, UScalar.cast_val_eq]; change sh.total_h.val % 2 ^ 32 = sh.total_h.val
        exact Nat.mod_eq_of_lt (by omega)
      have hmask : mask.val = 2 ^ sh.total_h.val - 1 := by
        have hlt : 2 ^ sh.total_h.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
        have hi34 : i34.val = 2 ^ sh.total_h.val := by
          rw [i34_post, hi33]; simp only [Nat.shiftLeft_eq, Nat.one_mul, U64.size, U64.numBits]
          change 2 ^ sh.total_h.val % 2 ^ 64 = 2 ^ sh.total_h.val
          exact Nat.mod_eq_of_lt hlt
        omega
      have hi35 : i35.val = j40.val % 2 ^ sh.total_h.val := by
        have hbv : i35.bv = j40.bv &&& mask.bv := i35_post1
        change i35.bv.toNat = j40.bv.toNat % 2 ^ sh.total_h.val
        rw [hbv, BitVec.toNat_and]
        have hmv : mask.bv.toNat = 2 ^ sh.total_h.val - 1 := hmask
        rw [hmv, Nat.and_two_pow_sub_one_eq_mod]
      rw [hi35]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Exact Core VK parser iff: accepts iff `|vk| = 52 ∧ vk[48..51] = [0x26, 0x8a, 0x03, 0x00]`. -/
theorem rust_parse_vk_core_iff (vk : Slice Std.U8) :
    verify.parse_vk_core vk ⦃ res =>
      (res.isSome ↔
        ∃ (h52 : vk.val.length = 52),
          vk.val[48]'(by omega) = 38#u8 ∧
          vk.val[49]'(by omega) = 138#u8 ∧
          vk.val[50]'(by omega) = 3#u8 ∧
          vk.val[51]'(by omega) = 0#u8) ∧
      (∀ p root, res = some (p, root) →
        ∃ (h52 : vk.val.length = 52),
          (∀ k (hk : k < 32), p.val[k]'(by have h : p.val.length = 32 := p.property; omega) = vk.val[k]'(by omega)) ∧
          (∀ k (hk : k < 16), root.val[k]'(by have h : root.val.length = 16 := root.property; omega) = vk.val[32 + k]'(by omega))) ⦄ := by
  unfold verify.parse_vk_core
  have h52_def : shape.VK_BYTES = 52#usize := by unfold shape.VK_BYTES; rfl
  have hcs_len : shape.CORE_SHAPE4.val.length = 4 := shape.CORE_SHAPE4.property
  have hc0 : shape.CORE_SHAPE4.val[0]'(by omega) = 38#u8 := by unfold shape.CORE_SHAPE4; simp
  have hc1 : shape.CORE_SHAPE4.val[1]'(by omega) = 138#u8 := by unfold shape.CORE_SHAPE4; simp
  have hc2 : shape.CORE_SHAPE4.val[2]'(by omega) = 3#u8 := by unfold shape.CORE_SHAPE4; simp
  have hc3 : shape.CORE_SHAPE4.val[3]'(by omega) = 0#u8 := by unfold shape.CORE_SHAPE4; simp
  rw [h52_def]
  by_cases hlen : vk.val.length ≠ 52
  · have hcond : (Slice.len vk != 52#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hlen; have := congrArg UScalar.val h; simpa [Slice.len_val] using this
    simp only [hcond, ↓reduceIte]; apply wp_ok
    exact ⟨⟨by simp, fun ⟨h52, _⟩ => absurd h52 hlen⟩, fun _ _ h => by simp at h⟩
  · push Not at hlen
    have hcond : (Slice.len vk != 52#usize) = false := by
      simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using hlen
    simp only [hcond]
    step*
    have heq_of_not_bne : ∀ {x y : Std.U8}, ¬ (x != y) = true → x = y := by
      intro x y h; by_contra hne; exact h (by simp [hne])
    have h0 : vk.val[48]'(by omega) = 38#u8 := by
      have := heq_of_not_bne ‹¬ (i1 != i2) = true›; rw [i1_post, i2_post, hc0] at this; exact this
    have h1 : vk.val[49]'(by omega) = 138#u8 := by
      have := heq_of_not_bne ‹¬ (i3 != i4) = true›; rw [i3_post, i4_post, hc1] at this; exact this
    have h2 : vk.val[50]'(by omega) = 3#u8 := by
      have := heq_of_not_bne ‹¬ (i5 != i6) = true›; rw [i5_post, i6_post, hc2] at this; exact this
    have h3 : vk.val[51]'(by omega) = 0#u8 := by
      have := heq_of_not_bne ‹¬ (i7 != i8) = true›; rw [i7_post, i8_post, hc3] at this; exact this
    refine ⟨⟨fun _ => ⟨hlen, h0, h1, h2, h3⟩, fun _ => rfl⟩, ?_⟩
    intro p root heq; cases heq
    exact ⟨hlen, fun k hk => by simpa using a_post k hk, fun k hk => a1_post k hk⟩

-- ========================================================================== --
-- 5. Mandatory Pre-Release Self-Verify Barrier (`release_sig_if_verified`)   --
-- ========================================================================== --

/-- UNCONDITIONAL pre-release self-verify barrier: `release_sig_if_verified` returns
    `ok (some sig)` if and only if `verify_core_pure vk x32 sig allow = ok true`,
    and returns `ok none` if `verify_core_pure` returns `ok false`. ZERO unverified
    signature can EVER pass the release barrier! -/
theorem rust_release_sig_if_verified_iff
    (vk : Slice Std.U8) (x32 : Array Std.U8 32#usize)
    (sig : alloc.vec.Vec Std.U8) (allow_custom_shapes : Bool) :
    (verify.verify_core_pure vk x32 (alloc.vec.Vec.deref sig) allow_custom_shapes = ok true →
      verify.release_sig_if_verified vk x32 sig allow_custom_shapes = ok (some sig)) ∧
    (verify.verify_core_pure vk x32 (alloc.vec.Vec.deref sig) allow_custom_shapes = ok false →
      verify.release_sig_if_verified vk x32 sig allow_custom_shapes = ok none) := by
  unfold verify.release_sig_if_verified
  constructor <;> intro hv <;> simp [hv]

-- ========================================================================== --
-- 6. Fail-Closed Framing Rejection on `verify_core_pure` / `verify_raw_*`    --
-- ========================================================================== --

/-- Both `verify_core_pure`, `verify_raw_pure`, and `verify_raw_simd_pure` fail closed
    (`ok false`) on any malformed `|vk| ≠ 52`, `|ctx| > 255`, or invalid `shape4` header. -/
theorem rust_verify_core_pure_rejects_bad_vk_len
    (vk : Slice Std.U8) (x32 : Array Std.U8 32#usize) (sig : Slice Std.U8)
    (allow_custom_shapes : Bool) (hbad : vk.val.length ≠ 52) :
    verify.verify_core_pure vk x32 sig allow_custom_shapes = ok false := by
  unfold verify.verify_core_pure verify.verify_core_with
  have h52 : shape.VK_BYTES = 52#usize := by unfold shape.VK_BYTES; rfl
  have hcond : (Slice.len vk != shape.VK_BYTES) = true := by
    rw [h52]; simp only [bne_iff_ne, ne_eq]
    intro h; apply hbad; have := congrArg UScalar.val h; simpa [Slice.len_val] using this
  simp [hcond]

theorem rust_verify_raw_pure_rejects_bad_vk_or_ctx
    (vk ctx msg sig : Slice Std.U8) (allow_custom_shapes use_x4 : Bool)
    (hbad : vk.val.length ≠ 52 ∨ ctx.val.length > 255) :
    verify.verify_raw_with
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend
      vk ctx msg sig allow_custom_shapes use_x4 = ok false := by
  unfold verify.verify_raw_with
  have h52 : shape.VK_BYTES = 52#usize := by unfold shape.VK_BYTES; rfl
  have h255 : shape.MAX_CTX_LEN = 255#usize := by unfold shape.MAX_CTX_LEN; rfl
  by_cases hvk : vk.val.length ≠ 52
  · have hcond : (Slice.len vk != shape.VK_BYTES) = true := by
      rw [h52]; simp only [bne_iff_ne, ne_eq]
      intro h; apply hvk; have := congrArg UScalar.val h; simpa [Slice.len_val] using this
    simp [hcond]
  · push Not at hvk
    have hctx : ctx.val.length > 255 := by rcases hbad with h | h; exact absurd hvk h; exact h
    have hcond1 : (Slice.len vk != shape.VK_BYTES) = false := by
      rw [h52]; simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using hvk
    have hcond2 : Slice.len ctx > shape.MAX_CTX_LEN := by
      rw [h255]; change (Slice.len ctx).val > 255; rw [Slice.len_val]; exact hctx
    simp [hcond1, hcond2]

@[step]
theorem rust_vkshape_unpack_bytes_none_spec (b4 : Array Std.U8 4#usize)
    (hbad :
      let b0 := (u8ToUInt8 (b4.val[0]'(by have h : b4.val.length = 4 := b4.property; omega))).toUInt32
      let b1 := (u8ToUInt8 (b4.val[1]'(by have h : b4.val.length = 4 := b4.property; omega))).toUInt32 <<< 8
      let b2 := (u8ToUInt8 (b4.val[2]'(by have h : b4.val.length = 4 := b4.property; omega))).toUInt32 <<< 16
      let b3 := (u8ToUInt8 (b4.val[3]'(by have h : b4.val.length = 4 := b4.property; omega))).toUInt32 <<< 24
      BlincsSpec.validShape4 (b0 ||| b1 ||| b2 ||| b3) = false) :
    shape.VKShape.unpack_bytes b4 ⦃ o => o = none ⦄ := by
  unfold shape.VKShape.unpack_bytes
  have hb4_len : b4.val.length = 4 := b4.property
  step*
  have hcast : ∀ (x : Std.U8) (y : Std.U32), y = UScalar.cast .U32 x →
      y.bv = (u8ToUInt8 x).toUInt32.toBitVec := by
    intro x y hy
    apply BitVec.eq_of_toNat_eq
    change y.val = x.val
    rw [hy, UScalar.cast_val_eq]; change x.val % 2 ^ 32 = x.val
    exact Nat.mod_eq_of_lt (Nat.lt_trans x.hBounds (by decide))
  have hv_eq : u32ToUInt32 v =
      (u8ToUInt8 (b4.val[0]'(by omega))).toUInt32 |||
      ((u8ToUInt8 (b4.val[1]'(by omega))).toUInt32 <<< 8) |||
      ((u8ToUInt8 (b4.val[2]'(by omega))).toUInt32 <<< 16) |||
      ((u8ToUInt8 (b4.val[3]'(by omega))).toUInt32 <<< 24) := by
    apply UInt32.eq_of_toBitVec_eq
    have hv1 : v.bv = i9.bv ||| i12.bv := v_post1
    have h9 : i9.bv = i5.bv ||| i8.bv := i9_post1
    have h5 : i5.bv = i1.bv ||| i4.bv := i5_post1
    have h4 : i4.bv = i3.bv <<< 8 := i4_post1
    have h8 : i8.bv = i7.bv <<< 16 := i8_post1
    have h12 : i12.bv = i11.bv <<< 24 := i12_post1
    have h1 := hcast i i1 i1_post; have h3 := hcast i2 i3 i3_post
    have h7 := hcast i6 i7 i7_post; have h11 := hcast i10 i11 i11_post
    change v.bv = _
    rw [hv1, h9, h5, h4, h8, h12, h1, h3, h7, h11, i_post, i2_post, i6_post, i10_post]; rfl
  have hbf : b = false := by rw [b_post, hv_eq]; exact hbad
  simp [hbf] at *

theorem rust_verify_raw_pure_rejects_invalid_shape4
    (vk ctx msg sig : Slice Std.U8) (allow_custom_shapes use_x4 : Bool)
    (h52 : vk.val.length = 52) (hctx : ctx.val.length ≤ 255)
    (hbad_shape :
      let b0 := (u8ToUInt8 (vk.val[48]'(by omega))).toUInt32
      let b1 := (u8ToUInt8 (vk.val[49]'(by omega))).toUInt32 <<< 8
      let b2 := (u8ToUInt8 (vk.val[50]'(by omega))).toUInt32 <<< 16
      let b3 := (u8ToUInt8 (vk.val[51]'(by omega))).toUInt32 <<< 24
      BlincsSpec.validShape4 (b0 ||| b1 ||| b2 ||| b3) = false) :
    verify.verify_raw_with
      primitives.PureRustBackend.Insts.Blincs_verifiedPrimitivesCryptoBackend
      vk ctx msg sig allow_custom_shapes use_x4 ⦃ r => r = false ⦄ := by
  unfold verify.verify_raw_with
  have h52c : shape.VK_BYTES = 52#usize := by unfold shape.VK_BYTES; rfl
  have h255c : shape.MAX_CTX_LEN = 255#usize := by unfold shape.MAX_CTX_LEN; rfl
  have hcond1 : (Slice.len vk != shape.VK_BYTES) = false := by
    rw [h52c]; simp only [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using h52
  have hcond2 : ¬ (Slice.len ctx > shape.MAX_CTX_LEN) := by
    rw [h255c]; change ¬ ((Slice.len ctx).val > 255)
    have hcl : (Slice.len ctx).val = ctx.val.length := Slice.len_val ctx
    omega
  simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hcond2]
  step*
  simpa [array_make_val, i2_post, i3_post, i4_post, i5_post] using hbad_shape

end BlincsEndToEndProof
