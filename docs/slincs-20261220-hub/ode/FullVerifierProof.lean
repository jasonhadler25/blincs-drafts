/-
  FullVerifierProof.lean — End-to-End Two-Layer Formal Verification of the Complete
  Production BLINCS-128 vNext Rust Signature Verifier (`blincs_vnext::core::verify_raw_with`)
  Composed with Dual-Verified Ode 2.0 ARM64 & x86-64 ELF64 `.accord` Machine-Code Contracts!

  ZERO sorryAx · ZERO Lean.ofReduceBool · -DwarningAsError=true!
-/
import Aeneas
import BlincsVerify
import AccordPrelude
import Obj_validate_shape4
import Obj_ct_eq16
import Obj_thash_block_mix16_x4
import Obj_wots_mt_encode_tbl
import AccordBridge_Core
import AccordBridge_ThashX4
import AccordBridge_Mix64
import AccordBridge_Wots

open Aeneas Aeneas.Std Result
open blincs_verify

namespace BlincsFullVerifier

abbrev Bytes16 := Array Std.U8 16#usize
abbrev Bytes32 := Array Std.U8 32#usize
abbrev Bytes52 := Array Std.U8 52#usize
abbrev Bytes64 := Array Std.U8 64#usize

def u64OfNat (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩

def array4ToU8List (b4 : Array Std.U8 4#usize) : List UInt8 :=
  [UInt8.ofNat b4.val[0].val, UInt8.ofNat b4.val[1].val,
   UInt8.ofNat b4.val[2].val, UInt8.ofNat b4.val[3].val]

def array16ToU8List (a : Bytes16) : List UInt8 :=
  a.val.map (fun b => UInt8.ofNat b.val)

def array64ToU8List (a : Bytes64) : List UInt8 :=
  a.val.map (fun b => UInt8.ofNat b.val)

def array32ToU8List (a : Bytes32) : List UInt8 :=
  a.val.map (fun b => UInt8.ofNat b.val)

def mkPad16 (x : Bytes16) : Bytes64 :=
  Array.make 64#usize (x.val ++ List.replicate 48 0#u8) (by simp [x.property])

def mkPadPair (l r : Bytes16) : Bytes64 :=
  Array.make 64#usize (l.val ++ r.val ++ List.replicate 32 0#u8) (by simp [l.property, r.property])

def mkPad4 (c0 c1 c2 c3 : Bytes16) : Bytes64 :=
  Array.make 64#usize (c0.val ++ c1.val ++ c2.val ++ c3.val)
    (by simp [c0.property, c1.property, c2.property, c3.property])

def mk4qChildBlk (pos : Nat) (cur s0 s1 s2 : Bytes16) : Bytes64 :=
  if pos = 0 then mkPad4 cur s0 s1 s2
  else if pos = 1 then mkPad4 s0 cur s1 s2
  else if pos = 2 then mkPad4 s0 s1 cur s2
  else mkPad4 s0 s1 s2 cur

/-- Extract a fixed 16-byte array from a byte list at offset `off` (defaulting out-of-range to `0`). -/
def take16At (bytes : List Std.U8) (off : Nat) : Bytes16 :=
  Array.make 16#usize (List.ofFn (fun i : Fin 16 => bytes.getD (off + i.val) 0#u8)) (by simp)

/-- Extract a fixed 32-byte array from a byte list at offset `off`. -/
def take32At (bytes : List Std.U8) (off : Nat) : Bytes32 :=
  Array.make 32#usize (List.ofFn (fun i : Fin 32 => bytes.getD (off + i.val) 0#u8)) (by simp)

/-- Extract a fixed 4-byte array from a byte list at offset `off`. -/
def take4At (bytes : List Std.U8) (off : Nat) : Array Std.U8 4#usize :=
  Array.make 4#usize (List.ofFn (fun i : Fin 4 => bytes.getD (off + i.val) 0#u8)) (by simp)

/-- Pure mathematical little-endian `u32` value of a 4-byte `shape4` header. -/
def shape4Val (b4 : Array Std.U8 4#usize) : Nat :=
  b4.val[0].val + 256 * b4.val[1].val + 65536 * b4.val[2].val + 16777216 * b4.val[3].val

private theorem usize_ge_32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

private theorem lt_usize_pow {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ UScalarTy.Usize.numBits :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) usize_ge_32)

/-- Pure mathematical `Shape` unpacked from a 26-bit 4-byte `shape4` header (`rev 2026-12-23`). -/
def unpackShapePure (b4 : Array Std.U8 4#usize) : shape.Shape :=
  let v := shape4Val b4
  let d := v % 4 + 1
  let h0 := (v / 4) % 64
  let h1 := (v / 256) % 64
  let h2 := (v / 16384) % 64
  let h3 := (v / 1048576) % 64
  { d := UScalar.ofNatCore (ty := .Usize) d (lt_usize_pow (by omega)),
    heights := Array.make 4#usize [
      UScalar.ofNatCore (ty := .U8) h0 (by change h0 < 256; omega),
      UScalar.ofNatCore (ty := .U8) h1 (by change h1 < 256; omega),
      UScalar.ofNatCore (ty := .U8) h2 (by change h2 < 256; omega),
      UScalar.ofNatCore (ty := .U8) h3 (by change h3 < 256; omega)],
    h_total := UScalar.ofNatCore (ty := .Usize) (h0 + h1 + h2 + h3) (lt_usize_pow (by omega)) }

def sigBytesPure (s : shape.Shape) : Nat :=
  32 + 3328 + s.d.val * 1024 + s.h_total.val * 16

/-- Pure mathematical context frame `0x00 || u8(ctx.len) || ctx || msg`. -/
def ctxFramePure (ctx msg : List Std.U8) : List Std.U8 :=
  0#u8 :: UScalar.ofNatCore (ty := .U8) (ctx.length % 256) (by change ctx.length % 256 < 256; omega) :: (ctx ++ msg)

/-- Pure mathematical constant-shift `< 2^58` tweak formulas (`rev 2026-12-23`). -/
def tWotsChainPure (l pos c s : Nat) : Std.U64 :=
  u64OfNat ((((8 * 2 ^ 51 + l * 2 ^ 49) + pos * 2 ^ 9) + c * 4) + s)

def tForsLeafPure (j_slot ti g : Nat) : Std.U64 :=
  u64OfNat (2 * 2 ^ 56 + j_slot * 2 ^ 15 + ti * 2 ^ 11 + g)

def tForsNodePure (j_slot ti h u : Nat) : Std.U64 :=
  u64OfNat (3 * 2 ^ 56 + j_slot * 2 ^ 16 + ti * 2 ^ 12 + h * 2 ^ 9 + u)

/-- Exact fixed-type `(23, 14, 12, 9, 6)` predicate on a 64-byte WOTS-MT digit array. -/
def IsFixedTypeWots (v : Array Std.U8 64#usize) : Prop :=
  (∀ i (hi : i < 64), (v.val[i]'(by simp [v.property]; exact hi)).val ≤ 4) ∧
  (v.val.countP (fun b => b.val == 0) = 23) ∧
  (v.val.countP (fun b => b.val == 1) = 14) ∧
  (v.val.countP (fun b => b.val == 2) = 12) ∧
  (v.val.countP (fun b => b.val == 3) = 9) ∧
  (v.val.countP (fun b => b.val == 4) = 6)

/-- Pure mathematical BLINCS (`rev 2026-12-23`) cryptographic oracle. -/
structure SpecOracle where
  h_msg_core     : Bytes52 → Bytes32 → List Std.U8 → Bytes32
  parse_digest   : shape.Shape → Bytes32 → Array Std.U16 16#usize × Std.U64
  thash_block16  : Bytes32 → Bytes64 → Std.U64 → Bytes16
  wots_mt_unrank : Bytes16 → Array Std.U8 64#usize
  quad_fold16    : Bytes32 → Array Bytes16 16#usize → Nat → Bytes16
  wots_fold      : Bytes32 → Array Bytes16 64#usize → Nat → Nat → Bytes16
  ht_climb       : Bytes32 → Nat → Bytes16 → List Std.U8 → Nat → Nat → Nat → Bytes16
  parse_bounds   : ∀ s x32,
    s.h_total.val ≤ 40 →
    let (fidx, j_slot) := parse_digest s x32
    (∀ i (hi : i < 16), (fidx.val[i]'(by simp [fidx.property]; exact hi)).val < 256) ∧
    j_slot.val < 2 ^ s.h_total.val
  wots_fixed_type : ∀ d16, IsFixedTypeWots (wots_mt_unrank d16)

/-- Iterated WOTS chain stepping (`rem` steps starting at `start`). -/
def specWotsChain (O : SpecOracle) (p : Bytes32) (l pos c : Nat) :
    Nat → Nat → Bytes16 → Bytes16
  | _, 0, cur => cur
  | start, rem + 1, cur =>
    specWotsChain O p l pos c (start + 1) rem
      (O.thash_block16 p (mkPad16 cur) (tWotsChainPure l pos c start))

/-- Exact pure specification of `wots_verify_pk` (using chained 4-lane `wots_fold`). -/
def specWotsVerifyPk (O : SpecOracle) (p : Bytes32) (d16 : Bytes16)
    (wsig : List Std.U8) (l pos : Nat) : Bytes16 :=
  let v := O.wots_mt_unrank d16
  let ys : Array Bytes16 64#usize := Array.make 64#usize (List.ofFn (fun c : Fin 64 =>
    let vc := (v.val[c.val]'(by simp [v.property])).val
    specWotsChain O p l pos c.val (4 - vc) vc (take16At wsig (c.val * 16)))) (by simp)
  O.wots_fold p ys l pos

/-- Exact pure specification of one pure 4-ary FORS tree climb (`h = 1..=4`, `208 B/tree`). -/
def specForsClimb (O : SpecOracle) (p : Bytes32) (j_slot ti : Nat)
    (stree : List Std.U8) : Nat → Nat → Nat → Bytes16 → Bytes16
  | 0, _, _, cur => cur
  | rem + 1, h, idx, cur =>
    let base := 16 + (h - 1) * 48
    let s0 := take16At stree base
    let s1 := take16At stree (base + 16)
    let s2 := take16At stree (base + 32)
    let blk := mk4qChildBlk (idx % 4) cur s0 s1 s2
    let idx' := idx / 4
    let cur' := O.thash_block16 p blk (tForsNodePure j_slot ti h idx')
    specForsClimb O p j_slot ti stree rem (h + 1) idx' cur'

/-- Exact pure specification of one pure 4-ary FORS tree (`leaf` + 4-level 4-ary climb). -/
def specForsTree (O : SpecOracle) (p : Bytes32) (j_slot ti idx : Nat)
    (stree : List Std.U8) : Bytes16 :=
  let leaf := O.thash_block16 p (mkPad16 (take16At stree 0)) (tForsLeafPure j_slot ti idx)
  specForsClimb O p j_slot ti stree 4 1 idx leaf

/-- Exact pure specification of the `d`-layer hypertree verification loop. -/
def specHtLayers (O : SpecOracle) (p : Bytes32) (s : shape.Shape) (sig : List Std.U8) :
    Nat → Nat → Nat → Bytes16 → Nat → Bytes16
  | 0, _, _, cur, _ => cur
  | rem + 1, l, off, cur, j_rem =>
    let hl := (s.heights.val[l]?.getD 0#u8).val
    let leaf := j_rem % (2 ^ hl)
    let tree_idx := j_rem / (2 ^ hl)
    let wsig := (sig.drop off).take 1024
    let wpk := specWotsVerifyPk O p cur wsig l j_rem
    let auth := (sig.drop (off + 1024)).take (hl * 16)
    let cur' := O.ht_climb p hl wpk auth l tree_idx leaf
    specHtLayers O p s sig rem (l + 1) (off + 1024 + hl * 16) cur' tree_idx

def specForsRoots (O : SpecOracle) (p : Bytes32)
    (fidx : Array Std.U16 16#usize) (j_slot : Std.U64) (sig : List Std.U8) :
    Array Bytes16 16#usize :=
  Array.make 16#usize (List.ofFn (fun ti : Fin 16 =>
    let stree := (sig.drop (32 + ti.val * 208)).take 208
    let idx := (fidx.val[ti.val]'(by simp [fidx.property])).val
    specForsTree O p j_slot.val ti.val idx stree)) (by simp)

def specVerifyPost (O : SpecOracle) (vk : Bytes52) (s : shape.Shape)
    (fidx : Array Std.U16 16#usize) (j_slot : Std.U64) (sig : List Std.U8) :
    core.result.Result Unit blincs_verify.Error :=
  let p := take32At vk.val 0
  let root16 := take16At vk.val 32
  let fors_pk := O.quad_fold16 p (specForsRoots O p fidx j_slot sig) j_slot.val
  let comp_root := specHtLayers O p s sig s.d.val 0 (32 + 3328) fors_pk j_slot.val
  if comp_root = root16 then core.result.Result.Ok ()
  else core.result.Result.Err blincs_verify.Error.VerificationFailed

/-- Complete pure mathematical specification of BLINCS-128 vNext `Verify(vk, ctx, msg, sig)`! -/
def specVerify (O : SpecOracle) (vk : Bytes52) (ctx msg sig : List Std.U8) :
    core.result.Result Unit blincs_verify.Error :=
  let shape4 := take4At vk.val 48
  if ¬ (Accord.Obj_validate_shape4.f0 (array4ToU8List shape4) = 1) then
    core.result.Result.Err blincs_verify.Error.InvalidShape
  else
    let s := unpackShapePure shape4
    if sig.length ≠ sigBytesPure s then
      core.result.Result.Err blincs_verify.Error.InvalidSignatureLength
    else if ctx.length > 255 then
      core.result.Result.Err blincs_verify.Error.ContextTooLong
    else
      let r32 := take32At sig 0
      let framed := ctxFramePure ctx msg
      let x32 := O.h_msg_core vk r32 framed
      let parsed := O.parse_digest s x32
      specVerifyPost O vk s parsed.1 parsed.2 sig

/-- Soundness contract relating a Rust `CryptoBackend B` (instantiated with Ode 2.0 ELF64
    machine-code kernels) to a pure mathematical `SpecOracle O`. -/
structure ValidCryptoBackend (O : SpecOracle) {B : Type _}
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) : Prop where
  has_x4_spec : inst.has_x4 ⦃ b => b = use_x4 ⦄
  h_msg_core_spec : ∀ vk r32 framed,
    inst.h_msg_core vk r32 framed ⦃ x => x = O.h_msg_core vk r32 framed.val ⦄
  parse_digest_spec : ∀ s x32,
    inst.parse_digest s x32 ⦃ res => res = O.parse_digest s x32 ⦄
  wots_mt_unrank_spec : ∀ d16,
    inst.wots_mt_unrank d16 ⦃ v => v = O.wots_mt_unrank d16 ⦄
  wots_chain_step_spec : ∀ p cur l pos c start rem,
    l.val < 4 → pos.val < 2 ^ 40 → c.val < 64 → start.val + rem.val ≤ 4 →
    inst.wots_chain_step p cur l pos c start rem
      ⦃ out => out = specWotsChain O p l.val pos.val c.val start.val rem.val cur ⦄
  thash_mix16_x4_spec : ∀ p blks tw,
    inst.thash_mix16_x4 p blks tw ⦃ outs =>
      ∀ i (hi : i < 4),
        outs.val[i]'(by simp [outs.property]; exact hi) =
        O.thash_block16 p
          (blks.val[i]'(by simp [blks.property]; exact hi))
          (tw.val[i]'(by simp [tw.property]; exact hi)) ⦄
  quad_fold16_spec : ∀ p roots j_slot,
    inst.quad_fold16 p roots j_slot ⦃ out => out = O.quad_fold16 p roots j_slot.val ⦄
  wots_fold_spec : ∀ p ys l pos,
    inst.wots_fold p ys l pos ⦃ out => out = O.wots_fold p ys l.val pos.val ⦄
  fors_tree_verify_spec : ∀ p (stree : Array Std.U8 208#usize) j_slot ti idx,
    ti.val < 16 → idx.val < 256 →
    inst.fors_tree_verify p stree j_slot ti idx
      ⦃ out => out = specForsTree O p j_slot.val ti.val idx.val stree.val ⦄
  ht_climb_verify_spec : ∀ p hl wpk auth l tree_idx leaf,
    1 ≤ hl.val → hl.val ≤ 40 → auth.val.length = hl.val * 16 →
    inst.ht_climb_verify p hl wpk auth l tree_idx leaf
      ⦃ out => out = O.ht_climb p hl.val wpk auth.val l.val tree_idx.val leaf.val ⦄
  ct_eq16_spec : ∀ a b,
    inst.ct_eq16 a b ⦃ eq => eq = decide (a = b) ⦄

/-! ## Section 1: Pure Bitfield, Tweak, Context-Frame & Shape Helpers -/

private theorem wp_ok {α : Type} (x : α) (P : α → Prop) (h : P x) : ok x ⦃ P ⦄ := by
  simp only [Std.WP.spec_ok]; exact h

private theorem nat_lor_eq_add_of_pow (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  induction k generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have hb' : b / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at hb; exact hb)
    have hrec := ih a (b / 2) hb'
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [hpow]; ring
    have hdiv : ((a * 2 ^ (k + 1)) ||| b) / 2 = (a * 2 ^ k) ||| (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [← Nat.testBit_succ, Nat.testBit_lor, Nat.testBit_lor, Nat.testBit_succ, Nat.testBit_succ]
      congr 1
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
    have hmod : ((a * 2 ^ (k + 1)) ||| b) % 2 = b % 2 := by
      have h0 := Nat.testBit_lor (a * 2 ^ (k + 1)) b 0
      simp only [Nat.testBit_zero] at h0
      have hev : (a * 2 ^ (k + 1)) % 2 = 0 := by rw [hmul]; exact Nat.mul_mod_right 2 _
      rw [hev] at h0
      change decide (((a * 2 ^ (k + 1)) ||| b) % 2 = 1) = decide (b % 2 = 1) at h0
      have hlt1 : ((a * 2 ^ (k + 1)) ||| b) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hlt2 : b % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h1 : b % 2 = 1
      · simp only [h1, decide_true, decide_eq_true_eq] at h0; omega
      · have h0' : b % 2 = 0 := by omega
        simp only [h0', Nat.zero_ne_one, decide_false, decide_eq_false_iff_not] at h0; omega
    have hrecomp : ((a * 2 ^ (k + 1)) ||| b) = 2 * (((a * 2 ^ (k + 1)) ||| b) / 2) + ((a * 2 ^ (k + 1)) ||| b) % 2 :=
      (Nat.div_add_mod _ 2).symm
    have hlhs : ((a * 2 ^ (k + 1)) ||| b) = 2 * (a * 2 ^ k + b / 2) + b % 2 := by
      rw [hrecomp, hdiv, hmod, hrec]
    rw [hlhs, hmul]; omega

private theorem u64_or_val_eq_add (x y : Std.U64) (a k : Nat)
    (hx : x.val = a * 2 ^ k) (hy : y.val < 2 ^ k) :
    (x ||| y).val = a * 2 ^ k + y.val := by
  have h1 : (x ||| y).val = x.val ||| y.val := rfl
  rw [h1, hx, nat_lor_eq_add_of_pow a y.val k hy]

private theorem nat_shl_mod_u64 (n s : Nat) (h : n * 2 ^ s < 2 ^ 64) :
    (n <<< s) % U64.size = n * 2 ^ s := by
  rw [Nat.shiftLeft_eq, U64.size_eq]; exact Nat.mod_eq_of_lt h

private theorem u64_eq_ofNat_of_val {x : Std.U64} {n : Nat} (h : x.val = n) (hn : n < 2 ^ 64) :
    x = u64OfNat n := by
  apply UScalar.eq_of_val_eq
  rw [h]; unfold u64OfNat
  change n = n % 2 ^ 64
  exact (Nat.mod_eq_of_lt hn).symm

private theorem verify_t_wots_chain_base_spec (l : Std.Usize) (pos : Std.U64) (c : Std.Usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) (hc : c.val < 64) :
    shape.t_wots_chain_base l pos c ⦃ base =>
      base.val = ((8 * 2 ^ 51 + l.val * 2 ^ 49) + pos.val * 2 ^ 9) + c.val * 4 ⦄ := by
  unfold shape.t_wots_chain_base
  repeat step
  have hcast_u : ∀ (x : Std.Usize), x.val < 2 ^ 64 → (UScalar.cast .U64 x).val = x.val := fun x hx => by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hx
  have h1 : i.val = 8 * 2 ^ 51 := by rw [i_post, nat_shl_mod_u64 1 54 (by decide)]; decide
  have h2 : i1.val = l.val := by rw [i1_post, hcast_u l (by omega)]
  have h3 : i2.val = l.val * 2 ^ 49 := by
    rw [i2_post, h2, nat_shl_mod_u64 _ 49 (lt_trans (Nat.mul_lt_mul_of_pos_right hl (by decide)) (by decide))]
  have h4 : i3.val = 8 * 2 ^ 51 + l.val * 2 ^ 49 := by
    rw [i3_post]
    have hi2_lt : i2.val < 2 ^ 51 := by
      rw [h3]; exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hl (by decide)) (by decide)
    have := u64_or_val_eq_add i i2 8 51 h1 hi2_lt
    rw [h3] at this; exact this
  have h5 : i4.val = pos.val * 2 ^ 9 := by
    rw [i4_post, nat_shl_mod_u64 _ 9 (lt_trans (Nat.mul_lt_mul_of_pos_right hpos (by decide)) (by decide))]
  have h6 : i5.val = (8 * 2 ^ 51 + l.val * 2 ^ 49) + pos.val * 2 ^ 9 := by
    rw [i5_post]
    have h4' : i3.val = (8 * 4 + l.val) * 2 ^ 49 := by
      rw [h4, Nat.add_mul, Nat.mul_assoc]; congr 1
    have hi4_lt : i4.val < 2 ^ 49 := by
      rw [h5]; exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hpos (by decide)) (by decide)
    have := u64_or_val_eq_add i3 i4 (8 * 4 + l.val) 49 h4' hi4_lt
    rw [this, h5, Nat.add_mul, Nat.mul_assoc]; congr 1
  have h7 : i6.val = c.val := by rw [i6_post, hcast_u c (by omega)]
  have h8 : i7.val = c.val * 4 := by
    rw [i7_post, h7, nat_shl_mod_u64 _ 2 (by omega)]; rfl
  have h6' : i5.val = ((8 * 2 ^ 42 + l.val * 2 ^ 40) + pos.val) * 2 ^ 9 := by
    rw [h6, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; rfl
  have hfin := u64_or_val_eq_add i5 i7 ((8 * 2 ^ 42 + l.val * 2 ^ 40) + pos.val) 9 h6' (by omega)
  rw [hfin, h8, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; rfl

/-- Exact spec of `shape.t_wots_chain` matching `tWotsChainPure`! -/
theorem verify_t_wots_chain_spec (l : Std.Usize) (pos : Std.U64) (c s : Std.Usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) (hc : c.val < 64) (hs : s.val < 4) :
    shape.t_wots_chain l pos c s ⦃ t => t = tWotsChainPure l.val pos.val c.val s.val ⦄ := by
  unfold shape.t_wots_chain
  step with verify_t_wots_chain_base_spec l pos c hl hpos hc as ⟨base, hbase⟩
  have hs_eq : (UScalar.cast .U64 s).val = s.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change s.val < 2 ^ 64; omega)
  have hval : (base ||| UScalar.cast .U64 s).val = (((8 * 2 ^ 51 + l.val * 2 ^ 49) + pos.val * 2 ^ 9) + c.val * 4) + s.val := by
    have hb' : base.val = (((8 * 2 ^ 49 + l.val * 2 ^ 47) + pos.val * 2 ^ 7) + c.val) * 2 ^ 2 := by
      rw [hbase, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]; rfl
    have hfin := u64_or_val_eq_add base (UScalar.cast .U64 s) (((8 * 2 ^ 49 + l.val * 2 ^ 47) + pos.val * 2 ^ 7) + c.val) 2 hb' (by omega)
    rw [hfin, hs_eq, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]; rfl
  step
  rw [i1_post]
  have hlt64 : (((8 * 2 ^ 51 + l.val * 2 ^ 49) + pos.val * 2 ^ 9) + c.val * 4) + s.val < 2 ^ 64 := by
    have h1 : l.val * 2 ^ 49 < 4 * 2 ^ 49 := Nat.mul_lt_mul_of_pos_right hl (by decide)
    have h2 : pos.val * 2 ^ 9 < 2 ^ 40 * 2 ^ 9 := Nat.mul_lt_mul_of_pos_right hpos (by decide)
    have h3 : (((8 * 2 ^ 51 + 4 * 2 ^ 49) + 2 ^ 40 * 2 ^ 9) + 64 * 4) + 4 < 2 ^ 64 := by decide
    have ha1 := Nat.add_lt_add_left h1 (8 * 2 ^ 51)
    have ha2 := Nat.add_lt_add ha1 h2
    have ha3 := Nat.add_lt_add ha2 (show c.val * 4 < 64 * 4 by omega)
    have ha4 := Nat.add_lt_add ha3 hs
    exact lt_trans ha4 h3
  exact u64_eq_ofNat_of_val hval hlt64

/-- Exact spec of constant-shift `shape.t_fors_leaf` matching `tForsLeafPure`! -/
theorem verify_t_fors_leaf_spec (j_slot : Std.U64) (ti g : Std.Usize)
    (hj : j_slot.val < 2 ^ 40) (hti : ti.val < 16) (hg : g.val < 256) :
    shape.t_fors_leaf j_slot ti g ⦃ t => t = tForsLeafPure j_slot.val ti.val g.val ⦄ := by
  unfold shape.t_fors_leaf
  repeat step
  have hcast_u : ∀ (x : Std.Usize), x.val < 2 ^ 64 → (UScalar.cast .U64 x).val = x.val := fun x hx => by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hx
  have h0 : i.val = 2 * 2 ^ 56 := by rw [i_post, nat_shl_mod_u64 2 56 (by decide)]
  have hj55 : j_slot.val * 2 ^ 15 < 2 ^ 55 := by
    rw [show (2 ^ 55 : Nat) = 2 ^ 40 * 2 ^ 15 by decide]
    exact Nat.mul_lt_mul_of_pos_right hj (by decide)
  have hj56 : j_slot.val * 2 ^ 15 < 2 ^ 56 := lt_trans hj55 (by decide)
  have h1 : i1.val = j_slot.val * 2 ^ 15 := by
    rw [i1_post, nat_shl_mod_u64 _ 15 (lt_trans hj56 (by decide))]
  have h2 : i2.val = 2 * 2 ^ 56 + j_slot.val * 2 ^ 15 := by
    rw [i2_post]
    have := u64_or_val_eq_add i i1 2 56 h0 (by rw [h1]; exact hj56)
    rw [h1] at this; exact this
  have h3 : i3.val = ti.val := by rw [i3_post, hcast_u ti (lt_trans hti (by decide))]
  have hti15 : ti.val * 2 ^ 11 < 2 ^ 15 := by
    rw [show (2 ^ 15 : Nat) = 16 * 2 ^ 11 by decide]
    exact Nat.mul_lt_mul_of_pos_right hti (by decide)
  have h4 : i4.val = ti.val * 2 ^ 11 := by
    rw [i4_post, h3, nat_shl_mod_u64 _ 11 (lt_trans hti15 (by decide))]
  have h5 : i5.val = (2 * 2 ^ 56 + j_slot.val * 2 ^ 15) + ti.val * 2 ^ 11 := by
    rw [i5_post]
    have h2' : i2.val = (2 * 2 ^ 41 + j_slot.val) * 2 ^ 15 := by
      rw [h2, show (2 * 2 ^ 56 : Nat) = (2 * 2 ^ 41) * 2 ^ 15 by decide, Nat.add_mul]
    have := u64_or_val_eq_add i2 i4 (2 * 2 ^ 41 + j_slot.val) 15 h2' (by rw [h4]; exact hti15)
    rw [this, ← h2', h2, h4]
  have h6 : i6.val = g.val := by rw [i6_post, hcast_u g (lt_trans hg (by decide))]
  have h7 : (i5 ||| i6).val = 2 * 2 ^ 56 + j_slot.val * 2 ^ 15 + ti.val * 2 ^ 11 + g.val := by
    have h5' : i5.val = (2 * 2 ^ 45 + j_slot.val * 2 ^ 4 + ti.val) * 2 ^ 11 := by
      rw [h5, show (2 * 2 ^ 56 : Nat) = (2 * 2 ^ 45) * 2 ^ 11 by decide,
          show (2 ^ 15 : Nat) = 2 ^ 4 * 2 ^ 11 by decide]
      ring
    have := u64_or_val_eq_add i5 i6 (2 * 2 ^ 45 + j_slot.val * 2 ^ 4 + ti.val) 11 h5'
      (by rw [h6]; exact lt_trans hg (by decide))
    rw [this, ← h5', h5, h6]
  have hlt64 : 2 * 2 ^ 56 + j_slot.val * 2 ^ 15 + ti.val * 2 ^ 11 + g.val < 2 ^ 64 := by
    have h12 : 2 * 2 ^ 56 + j_slot.val * 2 ^ 15 < 2 * 2 ^ 56 + 2 ^ 55 := Nat.add_lt_add_left hj55 _
    have h13 : 2 * 2 ^ 56 + j_slot.val * 2 ^ 15 + ti.val * 2 ^ 11 < 2 * 2 ^ 56 + 2 ^ 55 + 2 ^ 15 :=
      Nat.add_lt_add h12 hti15
    have h14 : 2 * 2 ^ 56 + j_slot.val * 2 ^ 15 + ti.val * 2 ^ 11 + g.val < 2 * 2 ^ 56 + 2 ^ 55 + 2 ^ 15 + 256 :=
      Nat.add_lt_add h13 hg
    exact lt_trans h14 (by decide)
  exact u64_eq_ofNat_of_val h7 hlt64

/-- Exact spec of constant-shift `shape.t_fors_node` matching `tForsNodePure`! -/
theorem verify_t_fors_node_spec (j_slot : Std.U64) (ti h : Std.Usize) (u : Std.U64)
    (hj : j_slot.val < 2 ^ 40) (hti : ti.val < 16) (hh : 1 ≤ h.val ∧ h.val ≤ 4) (hu : u.val < 64) :
    shape.t_fors_node j_slot ti h u ⦃ t => t = tForsNodePure j_slot.val ti.val h.val u.val ⦄ := by
  unfold shape.t_fors_node
  repeat step
  have hcast_u : ∀ (x : Std.Usize), x.val < 2 ^ 64 → (UScalar.cast .U64 x).val = x.val := fun x hx => by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hx
  have h0 : i.val = 3 * 2 ^ 56 := by rw [i_post, nat_shl_mod_u64 3 56 (by decide)]
  have hj56 : j_slot.val * 2 ^ 16 < 2 ^ 56 := by
    rw [show (2 ^ 56 : Nat) = 2 ^ 40 * 2 ^ 16 by decide]
    exact Nat.mul_lt_mul_of_pos_right hj (by decide)
  have h1 : i1.val = j_slot.val * 2 ^ 16 := by
    rw [i1_post, nat_shl_mod_u64 _ 16 (lt_trans hj56 (by decide))]
  have h2 : i2.val = 3 * 2 ^ 56 + j_slot.val * 2 ^ 16 := by
    rw [i2_post]
    have := u64_or_val_eq_add i i1 3 56 h0 (by rw [h1]; exact hj56)
    rw [h1] at this; exact this
  have h3 : i3.val = ti.val := by rw [i3_post, hcast_u ti (lt_trans hti (by decide))]
  have hti16 : ti.val * 2 ^ 12 < 2 ^ 16 := by
    rw [show (2 ^ 16 : Nat) = 16 * 2 ^ 12 by decide]
    exact Nat.mul_lt_mul_of_pos_right hti (by decide)
  have h4 : i4.val = ti.val * 2 ^ 12 := by
    rw [i4_post, h3, nat_shl_mod_u64 _ 12 (lt_trans hti16 (by decide))]
  have h5 : i5.val = 3 * 2 ^ 56 + j_slot.val * 2 ^ 16 + ti.val * 2 ^ 12 := by
    rw [i5_post]
    have h2' : i2.val = (3 * 2 ^ 40 + j_slot.val) * 2 ^ 16 := by
      rw [h2, show (3 * 2 ^ 56 : Nat) = (3 * 2 ^ 40) * 2 ^ 16 by decide, Nat.add_mul]
    have := u64_or_val_eq_add i2 i4 (3 * 2 ^ 40 + j_slot.val) 16 h2' (by rw [h4]; exact hti16)
    rw [this, ← h2', h2, h4]
  have h6 : i6.val = h.val := by rw [i6_post, hcast_u h (by omega)]
  have hh12 : h.val * 2 ^ 9 < 2 ^ 12 := by
    have : h.val < 8 := by omega
    rw [show (2 ^ 12 : Nat) = 8 * 2 ^ 9 by decide]
    exact Nat.mul_lt_mul_of_pos_right this (by decide)
  have h7 : i7.val = h.val * 2 ^ 9 := by
    rw [i7_post, h6, nat_shl_mod_u64 _ 9 (lt_trans hh12 (by decide))]
  have h8 : i8.val = 3 * 2 ^ 56 + j_slot.val * 2 ^ 16 + ti.val * 2 ^ 12 + h.val * 2 ^ 9 := by
    rw [i8_post]
    have h5' : i5.val = (3 * 2 ^ 44 + j_slot.val * 2 ^ 4 + ti.val) * 2 ^ 12 := by
      rw [h5, show (3 * 2 ^ 56 : Nat) = (3 * 2 ^ 44) * 2 ^ 12 by decide,
          show (2 ^ 16 : Nat) = 2 ^ 4 * 2 ^ 12 by decide]
      ring
    have := u64_or_val_eq_add i5 i7 (3 * 2 ^ 44 + j_slot.val * 2 ^ 4 + ti.val) 12 h5' (by rw [h7]; exact hh12)
    rw [this, ← h5', h5, h7]
  have h9 : (i8 ||| u).val = 3 * 2 ^ 56 + j_slot.val * 2 ^ 16 + ti.val * 2 ^ 12 + h.val * 2 ^ 9 + u.val := by
    have h8' : i8.val = (3 * 2 ^ 47 + j_slot.val * 2 ^ 7 + ti.val * 2 ^ 3 + h.val) * 2 ^ 9 := by
      rw [h8, show (3 * 2 ^ 56 : Nat) = (3 * 2 ^ 47) * 2 ^ 9 by decide,
          show (2 ^ 16 : Nat) = 2 ^ 7 * 2 ^ 9 by decide,
          show (2 ^ 12 : Nat) = 2 ^ 3 * 2 ^ 9 by decide]
      ring
    have := u64_or_val_eq_add i8 u (3 * 2 ^ 47 + j_slot.val * 2 ^ 7 + ti.val * 2 ^ 3 + h.val) 9 h8'
      (lt_trans hu (by decide))
    rw [this, ← h8', h8]
  have hlt64 : 3 * 2 ^ 56 + j_slot.val * 2 ^ 16 + ti.val * 2 ^ 12 + h.val * 2 ^ 9 + u.val < 2 ^ 64 := by
    have h12 : 3 * 2 ^ 56 + j_slot.val * 2 ^ 16 < 3 * 2 ^ 56 + 2 ^ 56 := Nat.add_lt_add_left hj56 _
    have h13 : 3 * 2 ^ 56 + j_slot.val * 2 ^ 16 + ti.val * 2 ^ 12 < 3 * 2 ^ 56 + 2 ^ 56 + 2 ^ 16 :=
      Nat.add_lt_add h12 hti16
    have h14 : 3 * 2 ^ 56 + j_slot.val * 2 ^ 16 + ti.val * 2 ^ 12 + h.val * 2 ^ 9 < 3 * 2 ^ 56 + 2 ^ 56 + 2 ^ 16 + 2 ^ 12 :=
      Nat.add_lt_add h13 hh12
    have h15 : 3 * 2 ^ 56 + j_slot.val * 2 ^ 16 + ti.val * 2 ^ 12 + h.val * 2 ^ 9 + u.val < 3 * 2 ^ 56 + 2 ^ 56 + 2 ^ 16 + 2 ^ 12 + 64 :=
      Nat.add_lt_add h14 hu
    exact lt_trans h15 (by decide)
  exact u64_eq_ofNat_of_val h9 hlt64

private theorem list_clone_u8 (l : List Std.U8) :
    List.clone core.clone.CloneU8.clone l ⦃ r => r.val = l ⦄ := by
  unfold List.clone
  induction l with
  | nil =>
    simp only [List.mapM_with_length]; apply wp_ok; rfl
  | cons x xs ih =>
    simp only [List.mapM_with_length, liftFun1]
    step with ih as ⟨ys, hys⟩
    exact congrArg (List.cons x) hys

private theorem vec_extend_from_slice_u8 (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (hlen : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ out => out.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [hlen, ↓reduceDIte]
  step with list_clone_u8 s.val as ⟨s', hs'⟩
  simp [hs']

/-- Exact spec of `primitives.ctx_frame` matching `ctxFramePure` and failing closed on `ctx.len > 255`! -/
theorem verify_ctx_frame_spec (ctx msg : Slice Std.U8)
    (hsum : 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    primitives.ctx_frame ctx msg ⦃ res =>
      if ctx.val.length > 255 then
        res = core.result.Result.Err blincs_verify.Error.ContextTooLong
      else
        ∃ v, res = core.result.Result.Ok v ∧ v.val = ctxFramePure ctx.val msg.val ⦄ := by
  unfold primitives.ctx_frame
  by_cases hlen : Slice.len ctx > 255#usize
  · have hgt : ctx.val.length > 255 := hlen
    simp only [hlen, ↓reduceIte, hgt]; apply wp_ok; rfl
  · have hle : ¬ (ctx.val.length > 255) := hlen
    simp only [hlen, ↓reduceIte, hle]
    step; step
    have hw : (alloc.vec.Vec.with_capacity Std.U8 i4).val = [] := rfl
    step; step; step
    step with vec_extend_from_slice_u8 out2 ctx (by
      change out2.val.length + ctx.val.length ≤ Usize.max
      simp only [out2_post, out1_post, hw, List.nil_append, List.cons_append, List.length_cons, List.length_nil]
      omega) as ⟨out3, hout3⟩
    step with vec_extend_from_slice_u8 out3 msg (by
      change out3.val.length + msg.val.length ≤ Usize.max
      simp only [hout3, out2_post, out1_post, hw, List.nil_append, List.cons_append, List.length_cons]
      omega) as ⟨out4, hout4⟩
    refine ⟨out4, rfl, ?_⟩
    have hbyte : i6 = UScalar.ofNatCore (ty := .U8) (ctx.val.length % 256) (by change ctx.val.length % 256 < 256; omega) := by
      apply UScalar.eq_of_val_eq
      rw [i6_post, UScalar.cast_val_eq]; rfl
    simp [hout4, hout3, out2_post, out1_post, hw, ctxFramePure, hbyte]

/-- Exact spec of `shape.Shape.sig_bytes` matching `sigBytesPure`! -/
theorem verify_sig_bytes_spec (s : shape.Shape)
    (hd : s.d.val ≤ 4) (hht : s.h_total.val ≤ 40) :
    shape.Shape.sig_bytes s ⦃ sb => sb.val = sigBytesPure s ⦄ := by
  unfold shape.Shape.sig_bytes shape.FORS_TOTAL_BYTES sigBytesPure
  have hmax : 100000 ≤ Usize.max := by scalar_tac
  step*

/-! ## Section 2: Reusable Slice/Array Copy Helpers + Full `core.wots_verify_pk` Proof -/

private theorem array_ext_getElem {α : Type} {n : Std.Usize} (a b : Array α n)
    (h : ∀ i (hi : i < n.val),
      a.val[i]'(by simp [a.property]; exact hi) = b.val[i]'(by simp [b.property]; exact hi)) :
    a = b := by
  rw [Array.eq_iff]
  apply List.ext_getElem (by simp [a.property, b.property])
  intro i hi1 _
  have hn : i < n.val := by simpa [a.property] using hi1
  exact h i hn

private theorem try_from_slice16_spec (sub : Slice Std.U8) (hlen : sub.val.length = 16) :
    core.array.TryFromSharedArraySlice.try_from 16#usize sub
    ⦃ r => ∃ a : Bytes16, r = core.result.Result.Ok a ∧ a.val = sub.val ⦄ := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have heq : sub.len = 16#usize := UScalar.eq_of_val_eq (by
    change sub.val.length = (16#usize).val; rw [hlen]; scalar_tac)
  simp only [heq, ↓reduceDIte]
  apply wp_ok; exact ⟨_, rfl, Array.from_val _ _⟩

private theorem take16At_eq_of_slice (bytes : List Std.U8) (off : Nat) (h : off + 16 ≤ bytes.length) :
    (take16At bytes off).val = (bytes.drop off).take 16 := by
  unfold take16At
  apply List.ext_getElem (by simp; omega)
  intro i hi1 _
  have hi16 : i < 16 := by simpa using hi1
  simp only [Array.make_val, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

private theorem list_setSlice_zero {α : Type} (l s : List α) (h : s.length ≤ l.length) :
    l.setSlice! 0 s = s ++ l.drop s.length := by
  unfold List.setSlice!
  have hmin : min s.length l.length = s.length := Nat.min_eq_left h
  simp [hmin]

private theorem copy_from_slice_pad16_spec (x : Bytes16) :
    (do
      let a0 := Array.repeat 64#usize 0#u8
      let (s, back) ← core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))
        a0 { start := 0#usize, «end» := 16#usize }
      let sx ← lift (Array.to_slice x)
      let s' ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s sx
      ok (back s')) ⦃ blk => blk = mkPad16 x ⦄ := by
  step*
  rw [Array.eq_iff, s_post2, s'_post, sx_post]
  unfold mkPad16
  have hxlen : x.val.length = 16 := by simp [x.property]
  have hrep : (Array.repeat 64#usize 0#u8).val = List.replicate 64 0#u8 := by simp [Array.repeat_val]
  have hsx : (Array.to_slice x).val = x.val := by simp [Array.to_slice]
  rw [hrep, hsx, list_setSlice_zero _ _ (by simp [hxlen]), hxlen]
  simp [Array.make_val]

/-- Spec of scalar WOTS verification loop `core.wots_verify_pk_loop1` (`has_x4 = false`). -/
theorem wots_verify_pk_loop1_spec (O : SpecOracle) {B : Type _}
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (p : Bytes32) (wsig : Slice Std.U8) (l : Std.Usize) (pos : Std.U64)
    (v : Array Std.U8 64#usize) (ys0 : Array Bytes16 64#usize)
    (hwsig : wsig.val.length = 1024) (hl : l.val < 4) (hpos : pos.val < 2 ^ 40)
    (hv : ∀ c (hc : c < 64), (v.val[c]'(by simp [v.property]; exact hc)).val ≤ 4) :
    core.wots_verify_pk_loop1 inst { start := 0#usize, «end» := 64#usize } p wsig l pos v ys0
      ⦃ ys => ∀ c (hc : c < 64),
        ys.val[c]'(by simp [ys.property]; exact hc) =
          let vc := (v.val[c]'(by simp [v.property]; exact hc)).val
          specWotsChain O p l.val pos.val c (4 - vc) vc (take16At wsig.val (c * 16)) ⦄ := by
  unfold core.wots_verify_pk_loop1
  apply loop.spec_decr_nat
    (measure := fun st => 64 - st.1.start.val)
    (inv := fun st =>
      st.1.start.val ≤ 64 ∧ st.1.«end» = 64#usize ∧
      ∀ c (hc : c < 64), c < st.1.start.val →
        st.2.val[c]'(by simp [st.2.property]; exact hc) =
          let vc := (v.val[c]'(by simp [v.property]; exact hc)).val
          specWotsChain O p l.val pos.val c (4 - vc) vc (take16At wsig.val (c * 16)))
  · rintro ⟨iter, ys⟩ ⟨hst, hend, hinv⟩
    dsimp only at hst hend hinv
    unfold core.wots_verify_pk_loop1.body
    by_cases hlt : iter.start.val < 64
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      step; step; step; step; step
      step
      have hsub_len : s.val.length = 16 := by simp [s_post, List.slice, hwsig]; omega
      step with try_from_slice16_spec s hsub_len as ⟨r_arr, s0_arr, hr_arr, hs0_arr⟩
      subst hr_arr
      step as ⟨s0, hs0_eq0⟩
      have hs0 : s0.val = s.val := by
        have : s0 = s0_arr := by cases hs0_eq0; rfl
        rw [this, hs0_arr]
      have hvc_le : vc.val ≤ 4 := by
        have hvc_eq : vc.val = r.val := by rw [vc_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans r.hBounds (lt_usize_pow (by decide)))
        have hi_eq : r = v.val[iter.start.val]'(by simp [v.property]; exact hlt) := r_post
        rw [hvc_eq, hi_eq]; exact hv iter.start.val hlt
      step
      step with hB.wots_chain_step_spec p s0 l pos iter.start i4 vc hl hpos hlt (by omega) as ⟨a, ha⟩
      step
      refine ⟨by omega, by rw [hend1, hend], ?_, by omega⟩
      intro c hc hclt'
      by_cases hceq : c = iter.start.val
      · subst hceq
        have hs0_eq : s0 = take16At wsig.val (iter.start.val * 16) := by
          rw [Array.eq_iff, hs0, s_post, take16At_eq_of_slice wsig.val (iter.start.val * 16) (by omega)]
          have hi1 : i1.val = iter.start.val * 16 := i1_post
          have hi3 : i3.val - iter.start.val * 16 = 16 := by omega
          simp [List.slice, hi1, hi3]
        have hvc_eq : vc.val = (v.val[iter.start.val]'(by simp [v.property]; exact hlt)).val := by
          rw [vc_post, UScalar.cast_val_eq, r_post]; exact Nat.mod_eq_of_lt (lt_trans (v.val[iter.start.val]'(by simp [v.property]; exact hlt)).hBounds (lt_usize_pow (by decide)))
        simp only [a1_post, Array.set_val_eq, List.getElem_set_self, ha, hs0_eq, i4_post, hvc_eq]
      · have hclt : c < iter.start.val := by omega
        simp only [a1_post, Array.set_val_eq, List.getElem_set_ne (Ne.symm hceq)]
        exact hinv c hc hclt
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho
      apply wp_ok
      intro c hc
      exact hinv c hc (by omega)
  · refine ⟨by scalar_tac, rfl, fun c _ hc => by scalar_tac⟩

/-- Complete scalar path spec of `core.wots_verify_pk` (`has_x4 = false`). -/
theorem wots_verify_pk_scalar_spec (O : SpecOracle) {B : Type _}
    (inst : primitives.CryptoBackend B) (hB : ValidCryptoBackend O inst false)
    (p : Bytes32) (d16 : Bytes16) (wsig : Slice Std.U8) (l : Std.Usize) (pos : Std.U64)
    (hwsig : wsig.val.length = 1024) (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    core.wots_verify_pk inst p d16 wsig l pos
      ⦃ pk => pk = specWotsVerifyPk O p d16 wsig.val l.val pos.val ⦄ := by
  unfold core.wots_verify_pk
  have h1024 : Slice.len wsig = 1024#usize := UScalar.eq_of_val_eq (by
    change wsig.val.length = (1024#usize).val; rw [hwsig]; scalar_tac)
  have hm : massert (Slice.len wsig = 1024#usize) ⦃ _ => True ⦄ := by
    rw [h1024]; simp [massert, Std.WP.spec_ok]
  apply Std.WP.spec_bind hm; intro _ _
  apply Std.WP.spec_bind (hB.wots_mt_unrank_spec d16); intro v hv
  apply Std.WP.spec_bind hB.has_x4_spec; intro bx4 hbx4
  subst hbx4
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hft := O.wots_fixed_type d16
  apply Std.WP.spec_bind (wots_verify_pk_loop1_spec O inst false hB p wsig l pos v _ hwsig hl hpos (by rw [hv]; exact hft.1))
  intro ys1 hys1
  apply Std.WP.spec_mono (hB.wots_fold_spec p ys1 l pos); intro pk hpk
  rw [hpk]; unfold specWotsVerifyPk
  congr 1
  apply array_ext_getElem; intro c hc
  rw [hys1 c hc, hv]; simp only [Array.make_val, List.getElem_ofFn]

private theorem specWotsChain_step_right (O : SpecOracle) (p : Bytes32) (l pos c start k : Nat)
    (cur : Bytes16) :
    O.thash_block16 p (mkPad16 (specWotsChain O p l pos c start k cur)) (tWotsChainPure l pos c (start + k)) =
    specWotsChain O p l pos c start (k + 1) cur := by
  induction k generalizing start cur with
  | zero => simp [specWotsChain]
  | succ k ih =>
    simp only [specWotsChain]
    have hadd : start + 1 + k = start + (k + 1) := by omega
    rw [← hadd]; exact ih (start + 1) _

private def zero64 : Bytes64 := Array.repeat 64#usize 0#u8

private theorem run_wots_chains_x4_inner_spec (l : Std.Usize) (pos : Std.U64)
    (cs : Array Std.Usize 4#usize) (cur : Array Bytes16 4#usize) (s : Std.Usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) (hs : s.val < 4)
    (hcs : ∀ j (hj : j < 4), (cs.val[j]'(by simp [cs.property]; exact hj)).val < 64) :
    core.run_wots_chains_x4_loop0_loop0_loop0 { start := 0#usize, «end» := 4#usize }
      l pos cs cur s (Array.repeat 4#usize (Array.repeat 64#usize 0#u8)) (Array.repeat 4#usize 0#u64)
    ⦃ res =>
      (∀ j (hj : j < 4),
        res.1.val[j]'(by simp [res.1.property]; exact hj) =
        mkPad16 (cur.val[j]'(by simp [cur.property]; exact hj))) ∧
      (∀ j (hj : j < 4),
        res.2.val[j]'(by simp [res.2.property]; exact hj) =
        tWotsChainPure l.val pos.val (cs.val[j]'(by simp [cs.property]; exact hj)).val s.val) ⦄ := by
  unfold core.run_wots_chains_x4_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun st => 4 - st.1.start.val)
    (inv := fun st =>
      st.1.start.val ≤ 4 ∧ st.1.«end» = 4#usize ∧
      (∀ j (hj : j < 4), j < st.1.start.val →
        st.2.1.val[j]'(by simp [st.2.1.property]; exact hj) =
        mkPad16 (cur.val[j]'(by simp [cur.property]; exact hj))) ∧
      (∀ j (hj : j < 4), j < st.1.start.val →
        st.2.2.val[j]'(by simp [st.2.2.property]; exact hj) =
        tWotsChainPure l.val pos.val (cs.val[j]'(by simp [cs.property]; exact hj)).val s.val) ∧
      (∀ j (hj : j < 4), st.1.start.val ≤ j →
        st.2.1.val[j]'(by simp [st.2.1.property]; exact hj) = zero64))
  · rintro ⟨iter, blks, tw⟩ ⟨hst, hend, hb, ht, hz⟩
    dsimp only at hst hend hb ht hz
    unfold core.run_wots_chains_x4_loop0_loop0_loop0.body
    by_cases hlt : iter.start.val < 4
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      step as ⟨a, idx_back, a_post, idx_back_post⟩
      step; step; step; step; step
      have hi_lt : i.val < 64 := by rw [i_post]; exact hcs iter.start.val hlt
      step with verify_t_wots_chain_spec l pos i s hl hpos hi_lt hs as ⟨tw_lane, htw_lane⟩
      step
      have hblk_eq : index_mut_back1 s3 = mkPad16 a1 := by
        rw [Array.eq_iff, s1_post2, s3_post, s2_post]
        have ha_eq : a = Array.repeat 64#usize 0#u8 := by rw [a_post]; exact hz iter.start.val hlt (le_refl _)
        have hrep : a.val = List.replicate 64 0#u8 := by rw [ha_eq]; simp [Array.repeat_val]
        have hxlen : a1.val.length = 16 := by simp [a1.property]
        have hsx : (Array.to_slice a1).val = a1.val := by simp [Array.to_slice]
        rw [hrep, hsx, list_setSlice_zero _ _ (by simp [hxlen]), hxlen]
        unfold mkPad16; simp [Array.make_val]
      refine ⟨by omega, by rw [hend1, hend], ?_, ?_, ?_, by omega⟩
      · intro j hj hjlt
        simp only [idx_back_post, Array.set_val_eq]
        by_cases hjeq : j = iter.start.val
        · subst hjeq; simp only [List.getElem_set_self, hblk_eq, a1_post]
        · simp only [List.getElem_set_ne (Ne.symm hjeq)]; exact hb j hj (by omega)
      · intro j hj hjlt
        simp only [a2_post, Array.set_val_eq]
        by_cases hjeq : j = iter.start.val
        · subst hjeq; simp only [List.getElem_set_self, htw_lane, i_post]
        · simp only [List.getElem_set_ne (Ne.symm hjeq)]; exact ht j hj (by omega)
      · intro j hj hjge
        simp only [idx_back_post, Array.set_val_eq]
        have hne : iter.start.val ≠ j := by omega
        simp only [List.getElem_set_ne hne]; exact hz j hj (by omega)
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho
      apply wp_ok
      exact ⟨fun j hj => hb j hj (by omega), fun j hj => ht j hj (by omega)⟩
  · refine ⟨by scalar_tac, rfl, fun _ _ h => by scalar_tac, fun _ _ h => by scalar_tac, ?_⟩
    intro j hj _
    have h4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> rfl

private theorem run_wots_chains_x4_steps_spec (O : SpecOracle) {B : Type _}
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (p : Bytes32) (l : Std.Usize) (pos : Std.U64) (cs : Array Std.Usize 4#usize)
    (cur0 : Array Bytes16 4#usize) (start_step end_step : Std.Usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40)
    (hse : start_step.val ≤ end_step.val) (he4 : end_step.val ≤ 4)
    (hcs : ∀ j (hj : j < 4), (cs.val[j]'(by simp [cs.property]; exact hj)).val < 64) :
    core.run_wots_chains_x4_loop0_loop0 inst { start := start_step, «end» := end_step } p l pos cs cur0
    ⦃ cur => ∀ j (hj : j < 4),
      cur.val[j]'(by simp [cur.property]; exact hj) =
      specWotsChain O p l.val pos.val (cs.val[j]'(by simp [cs.property]; exact hj)).val
        start_step.val (end_step.val - start_step.val)
        (cur0.val[j]'(by simp [cur0.property]; exact hj)) ⦄ := by
  unfold core.run_wots_chains_x4_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun st => end_step.val - st.1.start.val)
    (inv := fun st =>
      start_step.val ≤ st.1.start.val ∧ st.1.start.val ≤ end_step.val ∧ st.1.«end» = end_step ∧
      ∀ j (hj : j < 4),
        st.2.val[j]'(by simp [st.2.property]; exact hj) =
        specWotsChain O p l.val pos.val (cs.val[j]'(by simp [cs.property]; exact hj)).val
          start_step.val (st.1.start.val - start_step.val)
          (cur0.val[j]'(by simp [cur0.property]; exact hj)))
  · rintro ⟨iter, cur⟩ ⟨hge_s, hle_e, hend, hinv⟩
    dsimp only at hge_s hle_e hend hinv
    unfold core.run_wots_chains_x4_loop0_loop0.body
    by_cases hlt : iter.start.val < end_step.val
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; exact hlt
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      step with run_wots_chains_x4_inner_spec l pos cs cur iter.start hl hpos (by omega) hcs as ⟨blks1, tw1, hblks1, htw1⟩
      step with hB.thash_mix16_x4_spec p blks1 tw1 as ⟨cur1, hcur1⟩
      refine ⟨by omega, by omega, by rw [hend1, hend], ?_, by omega⟩
      intro j hj
      rw [hcur1 j hj, hblks1 j hj, htw1 j hj, hinv j hj]
      have hidx : start_step.val + (iter.start.val - start_step.val) = iter.start.val := by omega
      have hstep : iter1.start.val - start_step.val = (iter.start.val - start_step.val) + 1 := by omega
      rw [hstep, ← specWotsChain_step_right, hidx]
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; omega
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho
      apply wp_ok
      intro j hj
      have heq : iter.start.val = end_step.val := by omega
      rw [← heq]; exact hinv j hj
  · refine ⟨le_refl _, hse, rfl, ?_⟩
    intro j hj; simp [specWotsChain]

/-- Full spec of `core.run_wots_chains_x4` on any 4-divisible slice of distinct chain indices `< 64`. -/
theorem run_wots_chains_x4_spec (O : SpecOracle) {B : Type _}
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (p : Bytes32) (xs0 : Array Bytes16 64#usize) (l : Std.Usize) (pos : Std.U64)
    (idxs : Slice Std.Usize) (start_step steps : Std.Usize)
    (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) (hss : start_step.val + steps.val ≤ 4)
    (hdiv4 : idxs.val.length % 4 = 0) (hlen64 : idxs.val.length ≤ 64)
    (hlt64 : ∀ j (hj : j < idxs.val.length), (idxs.val[j]'hj).val < 64)
    (hnd : ∀ j1 j2 (h1 : j1 < idxs.val.length) (h2 : j2 < idxs.val.length),
      j1 ≠ j2 → (idxs.val[j1]'h1).val ≠ (idxs.val[j2]'h2).val) :
    core.run_wots_chains_x4 inst p xs0 l pos idxs start_step steps
    ⦃ xs =>
      (∀ j (hj : j < idxs.val.length),
        let cj := (idxs.val[j]'hj).val
        xs.val[cj]'(by simp [xs.property]; exact hlt64 j hj) =
        specWotsChain O p l.val pos.val cj start_step.val steps.val
          (xs0.val[cj]'(by simp [xs0.property]; exact hlt64 j hj))) ∧
      (∀ c (hc : c < 64), (∀ j (hj : j < idxs.val.length), (idxs.val[j]'hj).val ≠ c) →
        xs.val[c]'(by simp [xs.property]; exact hc) = xs0.val[c]'(by simp [xs0.property]; exact hc)) ⦄ := by
  unfold core.run_wots_chains_x4
  have hloop0 : core.run_wots_chains_x4_loop0 inst p xs0 l pos idxs start_step steps 0#usize
      ⦃ res =>
        res.2.val = idxs.val.length ∧
        (∀ j (hj : j < idxs.val.length),
          let cj := (idxs.val[j]'hj).val
          res.1.val[cj]'(by simp [res.1.property]; exact hlt64 j hj) =
          specWotsChain O p l.val pos.val cj start_step.val steps.val
            (xs0.val[cj]'(by simp [xs0.property]; exact hlt64 j hj))) ∧
        (∀ c (hc : c < 64), (∀ j (hj : j < idxs.val.length), (idxs.val[j]'hj).val ≠ c) →
          res.1.val[c]'(by simp [res.1.property]; exact hc) = xs0.val[c]'(by simp [xs0.property]; exact hc)) ⦄ := by
    unfold core.run_wots_chains_x4_loop0
    apply loop.spec_decr_nat
      (measure := fun st => idxs.val.length - st.2.val)
      (inv := fun st =>
        st.2.val ≤ idxs.val.length ∧ st.2.val % 4 = 0 ∧
        (∀ j (hj : j < idxs.val.length), j < st.2.val →
          let cj := (idxs.val[j]'hj).val
          st.1.val[cj]'(by simp [st.1.property]; exact hlt64 j hj) =
          specWotsChain O p l.val pos.val cj start_step.val steps.val
            (xs0.val[cj]'(by simp [xs0.property]; exact hlt64 j hj))) ∧
        (∀ c (hc : c < 64), (∀ j (hj : j < idxs.val.length), j < st.2.val → (idxs.val[j]'hj).val ≠ c) →
          st.1.val[c]'(by simp [st.1.property]; exact hc) = xs0.val[c]'(by simp [xs0.property]; exact hc)))
    · rintro ⟨xs, k⟩ ⟨hk_le, hk4, hdone, hrest⟩
      dsimp only at hk_le hk4 hdone hrest
      unfold core.run_wots_chains_x4_loop0.body
      have hk_max : k.val + 4 ≤ Usize.max := by
        have : 68 ≤ Usize.max := by scalar_tac
        omega
      step as ⟨i, i_post⟩
      by_cases hle : i <= Slice.len idxs
      · simp only [hle, ↓reduceIte]
        have hk4_le : k.val + 4 ≤ idxs.val.length := by
          have : i.val ≤ (Slice.len idxs).val := hle
          rw [Slice.len_val, Slice.length] at this; omega
        step; step; step; step; step; step; step
        have hi2 : i2.val < 64 := by simp only [i2_post]; exact hlt64 k.val (by omega)
        have hi4 : i4.val < 64 := by simp only [i4_post, i3_post]; exact hlt64 (k.val + 1) (by omega)
        have hi6 : i6.val < 64 := by simp only [i6_post, i5_post]; exact hlt64 (k.val + 2) (by omega)
        have hi8 : i8.val < 64 := by simp only [i8_post, i7_post]; exact hlt64 (k.val + 3) (by omega)
        step
        have hi9 : i9.val < 64 := by simp only [i9_post, Array.make_val, List.getElem_cons_zero]; exact hi2
        step; step
        have hi10 : i10.val < 64 := by simp only [i10_post, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]; exact hi4
        step; step
        have hi11 : i11.val < 64 := by simp only [i11_post, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]; exact hi6
        step; step
        have hi12 : i12.val < 64 := by simp only [i12_post, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]; exact hi8
        step; step
        have hcs : ∀ j (hj : j < 4),
            ((Array.make 4#usize [i2, i4, i6, i8]).val[j]'(by simp; exact hj)).val < 64 := by
          intro j hj
          have h4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases h4 with rfl | rfl | rfl | rfl <;> simp [hi2, hi4, hi6, hi8]
        step with run_wots_chains_x4_steps_spec O inst use_x4 hB p l pos
            (Array.make 4#usize [i2, i4, i6, i8]) (Array.make 4#usize [a, a1, a2, a3])
            start_step i13 hl hpos (by omega) (by omega) hcs as ⟨cur, hcur⟩
        step; step
        have hi14 : i14 = i2 := by rw [i14_post]; rfl
        have hi14_lt : i14.val < 64 := by rw [hi14]; exact hi2
        step; step; step
        have hi15 : i15 = i4 := by rw [i15_post]; rfl
        have hi15_lt : i15.val < 64 := by rw [hi15]; exact hi4
        step; step; step
        have hi16 : i16 = i6 := by rw [i16_post]; rfl
        have hi16_lt : i16.val < 64 := by rw [hi16]; exact hi6
        step; step; step
        have hi17 : i17 = i8 := by rw [i17_post]; rfl
        have hi17_lt : i17.val < 64 := by rw [hi17]; exact hi8
        step; step
        have hne01 : i2.val ≠ i4.val := by simp only [i2_post, i4_post, i3_post]; exact hnd _ _ (by omega) (by omega) (by omega)
        have hne02 : i2.val ≠ i6.val := by simp only [i2_post, i6_post, i5_post]; exact hnd _ _ (by omega) (by omega) (by omega)
        have hne03 : i2.val ≠ i8.val := by simp only [i2_post, i8_post, i7_post]; exact hnd _ _ (by omega) (by omega) (by omega)
        have hne12 : i4.val ≠ i6.val := by simp only [i4_post, i3_post, i6_post, i5_post]; exact hnd _ _ (by omega) (by omega) (by omega)
        have hne13 : i4.val ≠ i8.val := by simp only [i4_post, i3_post, i8_post, i7_post]; exact hnd _ _ (by omega) (by omega) (by omega)
        have hne23 : i6.val ≠ i8.val := by simp only [i6_post, i5_post, i8_post, i7_post]; exact hnd _ _ (by omega) (by omega) (by omega)
        have ha0 : a = xs0.val[i2.val]'(by simp [xs0.property]; exact hi2) := by
          simp only [a_post, i9_post, Array.make_val, List.getElem_cons_zero]
          exact hrest i2.val hi2 (fun j hj hjk => by simp only [i2_post]; exact hnd _ _ hj (by omega) (by omega))
        have ha1 : a1 = xs0.val[i4.val]'(by simp [xs0.property]; exact hi4) := by
          simp only [a1_post, i10_post, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
          exact hrest i4.val hi4 (fun j hj hjk => by simp only [i4_post, i3_post]; exact hnd _ _ hj (by omega) (by omega))
        have ha2 : a2 = xs0.val[i6.val]'(by simp [xs0.property]; exact hi6) := by
          simp only [a2_post, i11_post, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
          exact hrest i6.val hi6 (fun j hj hjk => by simp only [i6_post, i5_post]; exact hnd _ _ hj (by omega) (by omega))
        have ha3 : a3 = xs0.val[i8.val]'(by simp [xs0.property]; exact hi8) := by
          simp only [a3_post, i12_post, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
          exact hrest i8.val hi8 (fun j hj hjk => by simp only [i8_post, i7_post]; exact hnd _ _ hj (by omega) (by omega))
        have hstep_eq : i13.val - start_step.val = steps.val := by omega
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · intro j hj hjk'
          by_cases hjk : j < k.val
          · have hnj0 : (idxs.val[j]'hj).val ≠ i2.val := by simp only [i2_post]; exact hnd _ _ hj (by omega) (by omega)
            have hnj1 : (idxs.val[j]'hj).val ≠ i4.val := by simp only [i4_post, i3_post]; exact hnd _ _ hj (by omega) (by omega)
            have hnj2 : (idxs.val[j]'hj).val ≠ i6.val := by simp only [i6_post, i5_post]; exact hnd _ _ hj (by omega) (by omega)
            have hnj3 : (idxs.val[j]'hj).val ≠ i8.val := by simp only [i8_post, i7_post]; exact hnd _ _ hj (by omega) (by omega)
            simp only [a8_post, xs3_post, xs2_post, xs1_post, hi14, hi15, hi16, hi17, Array.set_val_eq,
              List.getElem_set_ne (Ne.symm hnj3), List.getElem_set_ne (Ne.symm hnj2),
              List.getElem_set_ne (Ne.symm hnj1), List.getElem_set_ne (Ne.symm hnj0)]
            exact hdone j hj hjk
          · have h4j : j = k.val ∨ j = k.val + 1 ∨ j = k.val + 2 ∨ j = k.val + 3 := by omega
            rcases h4j with rfl | rfl | rfl | rfl
            · have hc : (idxs.val[k.val]'hj).val = i2.val := by simp only [i2_post]
              simp only [hc, a8_post, xs3_post, xs2_post, xs1_post, hi14, hi15, hi16, hi17, Array.set_val_eq,
                List.getElem_set_ne (Ne.symm hne03), List.getElem_set_ne (Ne.symm hne02),
                List.getElem_set_ne (Ne.symm hne01), List.getElem_set_self, a4_post]
              have h0 := hcur 0 (by decide)
              simp only [Array.make_val, List.getElem_cons_zero, hstep_eq, ha0] at h0; exact h0
            · have hc : (idxs.val[k.val + 1]'hj).val = i4.val := by simp only [i4_post, i3_post]
              simp only [hc, a8_post, xs3_post, xs2_post, xs1_post, hi14, hi15, hi16, hi17, Array.set_val_eq,
                List.getElem_set_ne (Ne.symm hne13), List.getElem_set_ne (Ne.symm hne12),
                List.getElem_set_self, a5_post]
              have h1 := hcur 1 (by decide)
              simp only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hstep_eq, ha1] at h1; exact h1
            · have hc : (idxs.val[k.val + 2]'hj).val = i6.val := by simp only [i6_post, i5_post]
              simp only [hc, a8_post, xs3_post, xs2_post, xs1_post, hi14, hi15, hi16, hi17, Array.set_val_eq,
                List.getElem_set_ne (Ne.symm hne23), List.getElem_set_self, a6_post]
              have h2 := hcur 2 (by decide)
              simp only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hstep_eq, ha2] at h2; exact h2
            · have hc : (idxs.val[k.val + 3]'hj).val = i8.val := by simp only [i8_post, i7_post]
              simp only [hc, a8_post, xs3_post, xs2_post, xs1_post, hi14, hi15, hi16, hi17, Array.set_val_eq,
                List.getElem_set_self, a7_post]
              have h3 := hcur 3 (by decide)
              simp only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, hstep_eq, ha3] at h3; exact h3
        · intro c hc hnc
          have hnc0 : i2.val ≠ c := by simp only [i2_post]; exact hnc k.val (by omega) (by omega)
          have hnc1 : i4.val ≠ c := by simp only [i4_post, i3_post]; exact hnc (k.val + 1) (by omega) (by omega)
          have hnc2 : i6.val ≠ c := by simp only [i6_post, i5_post]; exact hnc (k.val + 2) (by omega) (by omega)
          have hnc3 : i8.val ≠ c := by simp only [i8_post, i7_post]; exact hnc (k.val + 3) (by omega) (by omega)
          simp only [a8_post, xs3_post, xs2_post, xs1_post, hi14, hi15, hi16, hi17, Array.set_val_eq,
            List.getElem_set_ne hnc3, List.getElem_set_ne hnc2, List.getElem_set_ne hnc1, List.getElem_set_ne hnc0]
          exact hrest c hc (fun j hj hjk => hnc j hj (by omega))
      · simp only [hle, ↓reduceIte]
        have hk_eq : k.val = idxs.val.length := by
          have hgt : (Slice.len idxs).val < i.val := by
            change ¬ (i.val ≤ (Slice.len idxs).val) at hle; omega
          rw [Slice.len_val, Slice.length] at hgt; omega
        apply wp_ok
        refine ⟨hk_eq, fun j hj => hdone j hj (by omega), fun c hc hnc => hrest c hc (fun j hj _ => hnc j hj)⟩
    · refine ⟨by scalar_tac, by scalar_tac, fun _ _ h => by scalar_tac, fun _ _ _ => rfl⟩
  apply Std.WP.spec_bind hloop0; rintro ⟨xs1, k⟩ ⟨hk_eq, hdone, hrest⟩
  unfold core.run_wots_chains_x4_loop1
  apply loop.spec_decr_nat (measure := fun _ => 0) (inv := fun st => st = (xs1, k))
  · rintro ⟨xs', k'⟩ heq; cases heq
    unfold core.run_wots_chains_x4_loop1.body
    have hnotlt : ¬ (k < Slice.len idxs) := by
      change ¬ (k.val < (Slice.len idxs).val); rw [Slice.len_val, Slice.length, hk_eq]; omega
    simp only [hnotlt, ↓reduceIte]; apply wp_ok; exact ⟨hdone, hrest⟩
  · rfl

private theorem list_countP_take_succ {α : Type} (l : List α) (m : Nat) (hm : m < l.length)
    (p : α → Bool) :
    (l.take (m + 1)).countP p = (l.take m).countP p + if p (l[m]'hm) then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hm, List.countP_append, List.countP_singleton]

private theorem list_countP_take_le {α : Type} (l : List α) (m : Nat) (p : α → Bool) :
    (l.take m).countP p ≤ l.countP p := by
  have h := List.take_append_drop m l
  have hc : l.countP p = (l.take m).countP p + (l.drop m).countP p := by
    conv_lhs => rw [← h]
    exact List.countP_append
  omega

/-- Exact bucket-partition invariant for fixed-type WOTS-MT bucket routing (`wots_verify_pk_loop0`). -/
structure BucketInv (v : Array Std.U8 64#usize) (m k : Nat) {cap : Std.Usize}
    (b : Array Std.Usize cap) (n : Std.Usize) : Prop where
  hm64     : m ≤ 64
  hcnt     : n.val = (v.val.take m).countP (fun x => x.val == k)
  hcap     : n.val ≤ cap.val
  hmem_lt  : ∀ j (hj : j < n.val), (b.val[j]'(by rw [b.property]; omega)).val < m
  hmem_val : ∀ j (hj : j < n.val),
    (v.val[(b.val[j]'(by rw [b.property]; omega)).val]'(by
      have := hmem_lt j hj; rw [v.property]; scalar_tac)).val = k
  hinc     : ∀ j1 j2 (h1 : j1 < n.val) (h2 : j2 < n.val), j1 < j2 →
    (b.val[j1]'(by rw [b.property]; omega)).val < (b.val[j2]'(by rw [b.property]; omega)).val
  hcomp    : ∀ c (hc : c < m),
    (v.val[c]'(by rw [v.property]; scalar_tac)).val = k →
    ∃ (j : Nat) (hj : j < n.val), (b.val[j]'(by rw [b.property]; omega)).val = c

private theorem bucketInv_init (v : Array Std.U8 64#usize) (k : Nat) {cap : Std.Usize}
    (b : Array Std.Usize cap) : BucketInv v 0 k b 0#usize :=
  ⟨by omega, by simp, by scalar_tac,
   fun _ h => by scalar_tac, fun _ h => by scalar_tac,
   fun _ _ h _ _ => by scalar_tac, fun _ h => by omega⟩

private theorem bucketInv_skip {v : Array Std.U8 64#usize} {m k : Nat} {cap : Std.Usize}
    {b : Array Std.Usize cap} {n : Std.Usize}
    (hinv : BucketInv v m k b n) (hm : m < 64)
    (hne : (v.val[m]'(by rw [v.property]; scalar_tac)).val ≠ k) :
    BucketInv v (m + 1) k b n := by
  have hmlen : m < v.val.length := by rw [v.property]; scalar_tac
  have hpf : ((v.val[m]'hmlen).val == k) = false := beq_false_of_ne hne
  refine ⟨by omega, ?_, hinv.hcap, ?_, ?_, hinv.hinc, ?_⟩
  · rw [list_countP_take_succ v.val m hmlen, hpf]; simpa using hinv.hcnt
  · intro j hj; have := hinv.hmem_lt j hj; omega
  · intro j hj; exact hinv.hmem_val j hj
  · intro c hc hvc
    have hcm : c < m := by
      by_cases hceq : c = m
      · subst hceq; exact absurd hvc hne
      · omega
    exact hinv.hcomp c hcm hvc

private theorem bucketInv_push {v : Array Std.U8 64#usize} {m k : Nat} {cap : Std.Usize}
    {b : Array Std.Usize cap} {n mU n1 : Std.Usize}
    (hinv : BucketInv v m k b n) (hm : m < 64) (hmU : mU.val = m)
    (heq : (v.val[m]'(by rw [v.property]; scalar_tac)).val = k)
    (hlt : n.val < cap.val) (hn1 : n1.val = n.val + 1) :
    BucketInv v (m + 1) k (b.set n mU) n1 := by
  have hmlen : m < v.val.length := by rw [v.property]; scalar_tac
  have hpt : ((v.val[m]'hmlen).val == k) = true := beq_iff_eq.mpr heq
  refine ⟨by omega, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · rw [list_countP_take_succ v.val m hmlen, hpt]; simp [hn1, hinv.hcnt]
  · intro j hj
    simp only [Array.set_val_eq]
    by_cases hjn : j = n.val
    · subst hjn; simp only [List.getElem_set_self, hmU]; omega
    · have hjlt : j < n.val := by omega
      simp only [List.getElem_set_ne (Ne.symm hjn)]
      have := hinv.hmem_lt j hjlt; omega
  · intro j hj
    simp only [Array.set_val_eq]
    by_cases hjn : j = n.val
    · subst hjn; simp only [List.getElem_set_self, hmU]; exact heq
    · have hjlt : j < n.val := by omega
      simp only [List.getElem_set_ne (Ne.symm hjn)]
      exact hinv.hmem_val j hjlt
  · intro j1 j2 h1 h2 hlt12
    simp only [Array.set_val_eq]
    by_cases h2n : j2 = n.val
    · subst h2n
      have h1lt : j1 < n.val := by omega
      simp only [List.getElem_set_self, List.getElem_set_ne (show n.val ≠ j1 by omega), hmU]
      exact hinv.hmem_lt j1 h1lt
    · have h1lt : j1 < n.val := by omega
      have h2lt : j2 < n.val := by omega
      simp only [List.getElem_set_ne (show n.val ≠ j1 by omega), List.getElem_set_ne (show n.val ≠ j2 by omega)]
      exact hinv.hinc j1 j2 h1lt h2lt hlt12
  · intro c hc hvc
    by_cases hcm : c = m
    · subst hcm
      refine ⟨n.val, by omega, ?_⟩
      simp only [Array.set_val_eq, List.getElem_set_self, hmU]
    · rcases hinv.hcomp c (by omega) hvc with ⟨j, hj, hbj⟩
      refine ⟨j, by omega, ?_⟩
      simp only [Array.set_val_eq, List.getElem_set_ne (show n.val ≠ j by omega), hbj]

/-- Complete spec of the fixed-type WOTS bucket router `core.wots_verify_pk_loop0`. -/
theorem wots_verify_pk_loop0_spec (wsig : Slice Std.U8) (v : Array Std.U8 64#usize)
    (hwsig : wsig.val.length = 1024) (hft : IsFixedTypeWots v) :
    core.wots_verify_pk_loop0 { start := 0#usize, «end» := 64#usize } wsig v
      (Array.repeat 64#usize (Array.repeat 16#usize 0#u8))
      (Array.repeat 14#usize 0#usize) (Array.repeat 12#usize 0#usize)
      (Array.repeat 9#usize 0#usize) (Array.repeat 6#usize 0#usize)
      0#usize 0#usize 0#usize 0#usize
    ⦃ res =>
      let (ys, b1, b2, b3, b4) := res
      (∀ c (hc : c < 64), ys.val[c]'(by simp [ys.property]; exact hc) = take16At wsig.val (c * 16)) ∧
      BucketInv v 64 1 b1 14#usize ∧
      BucketInv v 64 2 b2 12#usize ∧
      BucketInv v 64 3 b3 9#usize ∧
      BucketInv v 64 4 b4 6#usize ⦄ := by
  unfold core.wots_verify_pk_loop0
  have hvlen : v.val.length = 64 := by simp [v.property]
  apply loop.spec_decr_nat
    (measure := fun st => 64 - st.1.start.val)
    (inv := fun st =>
      let (iter, ys, b1, b2, b3, b4, n1, n2, n3, n4) := st
      iter.start.val ≤ 64 ∧ iter.«end» = 64#usize ∧
      (∀ c (hc : c < 64), c < iter.start.val →
        ys.val[c]'(by simp [ys.property]; exact hc) = take16At wsig.val (c * 16)) ∧
      BucketInv v iter.start.val 1 b1 n1 ∧
      BucketInv v iter.start.val 2 b2 n2 ∧
      BucketInv v iter.start.val 3 b3 n3 ∧
      BucketInv v iter.start.val 4 b4 n4)
  · rintro ⟨iter, ys, b1, b2, b3, b4, n1, n2, n3, n4⟩ ⟨hst, hend, hys, hb1, hb2, hb3, hb4⟩
    unfold core.wots_verify_pk_loop0.body
    by_cases hlt : iter.start.val < 64
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      step as ⟨a, idx_back, a_post, idx_back_post⟩
      step as ⟨s, to_slice_back, s_post, to_slice_back_post⟩
      step; step; step; step
      step
      · simp [s1_post, s_post, List.slice, hwsig]; omega
      step as ⟨i3, hi3⟩
      have hcopy : to_slice_back s2 = take16At wsig.val (iter.start.val * 16) := by
        rw [Array.eq_iff, to_slice_back_post, s2_post,
            take16At_eq_of_slice wsig.val (iter.start.val * 16) (by omega)]
        have hi_eq : i.val = iter.start.val * 16 := i_post
        have hi2_eq : i2.val - iter.start.val * 16 = 16 := by omega
        have h16 : 16 ≤ wsig.val.length - iter.start.val * 16 := by omega
        simp [Array.from_slice, s1_post, List.slice, hi_eq, hi2_eq, h16, Array.from_val]
      have hys_next : ∀ c (hc : c < 64), c < iter1.start.val →
          (idx_back (to_slice_back s2)).val[c]'(by simp [(idx_back (to_slice_back s2)).property]; exact hc) =
          take16At wsig.val (c * 16) := by
        intro c hc hclt
        simp only [idx_back_post, Array.set_val_eq]
        by_cases hceq : c = iter.start.val
        · subst hceq; simp only [List.getElem_set_self, hcopy]
        · simp only [List.getElem_set_ne (Ne.symm hceq)]; exact hys c hc (by omega)
      have hv_le4 : i3.val ≤ 4 := by rw [hi3]; exact hft.1 iter.start.val hlt
      have hv_cases : i3 = 0#uscalar ∨ i3 = 1#uscalar ∨ i3 = 2#uscalar ∨ i3 = 3#uscalar ∨ i3 = 4#uscalar := by
        have : i3.val = 0 ∨ i3.val = 1 ∨ i3.val = 2 ∨ i3.val = 3 ∨ i3.val = 4 := by omega
        rcases this with h | h | h | h | h
        · left; exact UScalar.eq_of_val_eq h
        · right; left; exact UScalar.eq_of_val_eq h
        · right; right; left; exact UScalar.eq_of_val_eq h
        · right; right; right; left; exact UScalar.eq_of_val_eq h
        · right; right; right; right; exact UScalar.eq_of_val_eq h
      have hlt_cap : ∀ k cap_n, (v.val[iter.start.val]'(by rw [v.property]; exact hlt)).val = k →
          v.val.countP (fun x => x.val == k) = cap_n →
          (v.val.take iter.start.val).countP (fun x => x.val == k) < cap_n := by
        intro k cap_n hvk htot
        have hstep := list_countP_take_succ v.val iter.start.val (by rw [v.property]; exact hlt) (fun x => x.val == k)
        have hpt : ((v.val[iter.start.val]'(by rw [v.property]; exact hlt)).val == k) = true := beq_iff_eq.mpr hvk
        have hle := list_countP_take_le v.val (iter.start.val + 1) (fun x => x.val == k)
        rw [hpt] at hstep; simp at hstep; omega
      rcases hv_cases with rfl | rfl | rfl | rfl | rfl
      · apply wp_ok; dsimp only
        refine ⟨by omega, by rw [hend1, hend], hys_next, ?_, ?_, ?_, ?_, by omega⟩
        · rw [hst1]; exact bucketInv_skip hb1 hlt (by rw [← hi3]; decide)
        · rw [hst1]; exact bucketInv_skip hb2 hlt (by rw [← hi3]; decide)
        · rw [hst1]; exact bucketInv_skip hb3 hlt (by rw [← hi3]; decide)
        · rw [hst1]; exact bucketInv_skip hb4 hlt (by rw [← hi3]; decide)
      · have hn1_lt : n1.val < 14 := by
          rw [hb1.hcnt]; exact hlt_cap 1 14 (by rw [← hi3]; rfl) hft.2.2.1
        refine Std.WP.spec_bind (Array.update_spec b1 n1 iter.start (by scalar_tac)) ?_
        rintro a1 a1_post
        refine Std.WP.spec_bind (Usize.add_spec (x := n1) (y := 1#usize) (by scalar_tac)) ?_
        rintro n11 n11_post
        apply wp_ok; dsimp only
        refine ⟨by omega, by rw [hend1, hend], hys_next, ?_, ?_, ?_, ?_, by omega⟩
        · rw [hst1, a1_post]; exact bucketInv_push hb1 hlt rfl (by rw [← hi3]; rfl) hn1_lt n11_post
        · rw [hst1]; exact bucketInv_skip hb2 hlt (by rw [← hi3]; decide)
        · rw [hst1]; exact bucketInv_skip hb3 hlt (by rw [← hi3]; decide)
        · rw [hst1]; exact bucketInv_skip hb4 hlt (by rw [← hi3]; decide)
      · have hn2_lt : n2.val < 12 := by
          rw [hb2.hcnt]; exact hlt_cap 2 12 (by rw [← hi3]; rfl) hft.2.2.2.1
        refine Std.WP.spec_bind (Array.update_spec b2 n2 iter.start (by scalar_tac)) ?_
        rintro a1 a1_post
        refine Std.WP.spec_bind (Usize.add_spec (x := n2) (y := 1#usize) (by scalar_tac)) ?_
        rintro n21 n21_post
        apply wp_ok; dsimp only
        refine ⟨by omega, by rw [hend1, hend], hys_next, ?_, ?_, ?_, ?_, by omega⟩
        · rw [hst1]; exact bucketInv_skip hb1 hlt (by rw [← hi3]; decide)
        · rw [hst1, a1_post]; exact bucketInv_push hb2 hlt rfl (by rw [← hi3]; rfl) hn2_lt n21_post
        · rw [hst1]; exact bucketInv_skip hb3 hlt (by rw [← hi3]; decide)
        · rw [hst1]; exact bucketInv_skip hb4 hlt (by rw [← hi3]; decide)
      · have hn3_lt : n3.val < 9 := by
          rw [hb3.hcnt]; exact hlt_cap 3 9 (by rw [← hi3]; rfl) hft.2.2.2.2.1
        refine Std.WP.spec_bind (Array.update_spec b3 n3 iter.start (by scalar_tac)) ?_
        rintro a1 a1_post
        refine Std.WP.spec_bind (Usize.add_spec (x := n3) (y := 1#usize) (by scalar_tac)) ?_
        rintro n31 n31_post
        apply wp_ok; dsimp only
        refine ⟨by omega, by rw [hend1, hend], hys_next, ?_, ?_, ?_, ?_, by omega⟩
        · rw [hst1]; exact bucketInv_skip hb1 hlt (by rw [← hi3]; decide)
        · rw [hst1]; exact bucketInv_skip hb2 hlt (by rw [← hi3]; decide)
        · rw [hst1, a1_post]; exact bucketInv_push hb3 hlt rfl (by rw [← hi3]; rfl) hn3_lt n31_post
        · rw [hst1]; exact bucketInv_skip hb4 hlt (by rw [← hi3]; decide)
      · have hn4_lt : n4.val < 6 := by
          rw [hb4.hcnt]; exact hlt_cap 4 6 (by rw [← hi3]; rfl) hft.2.2.2.2.2
        refine Std.WP.spec_bind (Array.update_spec b4 n4 iter.start (by scalar_tac)) ?_
        rintro a1 a1_post
        refine Std.WP.spec_bind (Usize.add_spec (x := n4) (y := 1#usize) (by scalar_tac)) ?_
        rintro n41 n41_post
        apply wp_ok; dsimp only
        refine ⟨by omega, by rw [hend1, hend], hys_next, ?_, ?_, ?_, ?_, by omega⟩
        · rw [hst1]; exact bucketInv_skip hb1 hlt (by rw [← hi3]; decide)
        · rw [hst1]; exact bucketInv_skip hb2 hlt (by rw [← hi3]; decide)
        · rw [hst1]; exact bucketInv_skip hb3 hlt (by rw [← hi3]; decide)
        · rw [hst1, a1_post]; exact bucketInv_push hb4 hlt rfl (by rw [← hi3]; rfl) hn4_lt n41_post
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; scalar_tac
      have heq64 : iter.start.val = 64 := by omega
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho
      apply wp_ok
      have htake64 : v.val.take 64 = v.val := List.take_of_length_le (by omega)
      have hn1_eq : n1 = 14#usize := UScalar.eq_of_val_eq (by rw [hb1.hcnt, heq64, htake64, hft.2.2.1]; rfl)
      have hn2_eq : n2 = 12#usize := UScalar.eq_of_val_eq (by rw [hb2.hcnt, heq64, htake64, hft.2.2.2.1]; rfl)
      have hn3_eq : n3 = 9#usize := UScalar.eq_of_val_eq (by rw [hb3.hcnt, heq64, htake64, hft.2.2.2.2.1]; rfl)
      have hn4_eq : n4 = 6#usize := UScalar.eq_of_val_eq (by rw [hb4.hcnt, heq64, htake64, hft.2.2.2.2.2]; rfl)
      rw [heq64, hn1_eq] at hb1; rw [heq64, hn2_eq] at hb2
      rw [heq64, hn3_eq] at hb3; rw [heq64, hn4_eq] at hb4
      exact ⟨fun c hc => hys c hc (by omega), hb1, hb2, hb3, hb4⟩
  · refine ⟨by scalar_tac, rfl, fun _ _ h => by scalar_tac,
      bucketInv_init v 1 _, bucketInv_init v 2 _, bucketInv_init v 3 _, bucketInv_init v 4 _⟩

/-- Continuation helper for a single 16-byte zero-padded lane copy into a 4×64-byte SIMD batch. -/
private theorem bind_lane_copy {α : Type} (blks : Array Bytes64 4#usize) (lane : Std.Usize)
    (ys : Array Bytes16 64#usize) (idx : Std.Usize)
    (hlane : lane.val < 4) (hidx : idx.val < 64)
    (hzero : blks.val[lane.val]'(by rw [blks.property]; exact hlane) = zero64)
    (k : (Bytes64 → Array Bytes64 4#usize) → (Slice Std.U8 → Bytes64) → Slice Std.U8 → Result α)
    (P : α → Prop)
    (hk : ∀ b0 b1 s', b0 (b1 s') = blks.set lane (mkPad16 (ys.val[idx.val]'(by rw [ys.property]; exact hidx))) → k b0 b1 s' ⦃ P ⦄) :
    (do
      let (a, b0) ← Array.index_mut_usize blks lane
      let (s, b1) ← core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))
        a { start := 0#usize, «end» := 16#usize }
      let v ← Array.index_usize ys idx
      let sv ← lift (Array.to_slice v)
      let s' ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s sv
      k b0 b1 s') ⦃ P ⦄ := by
  step as ⟨a, b0, ha, hb0⟩
  step as ⟨s, b1, hs, hs_len, hb1⟩
  step as ⟨v, hv⟩
  step as ⟨sv, hsv⟩
  step as ⟨s', hs'⟩
  apply hk b0 b1 s'
  rw [hb0]
  congr 1
  rw [Array.eq_iff, hb1, hs', hsv, ha, hzero, hv]
  unfold zero64 mkPad16
  rw [list_setSlice_zero _ _ (by simp [(ys.val[idx.val]'(by rw [ys.property]; exact hidx)).property])]
  simp [Array.repeat_val]

/-- Continuation helper for `Array.index_usize r lane` followed by `Array.update ys idx`. -/
private theorem bind_update_lane {α : Type} (r : Array Bytes16 4#usize) (lane : Std.Usize)
    (ys : Array Bytes16 64#usize) (idx : Std.Usize)
    (hlane : lane.val < 4) (hidx : idx.val < 64)
    (k : Array Bytes16 64#usize → Result α) (P : α → Prop)
    (hk : ∀ ys', ys' = ys.set idx (r.val[lane.val]'(by rw [r.property]; exact hlane)) → k ys' ⦃ P ⦄) :
    (do
      let a ← Array.index_usize r lane
      let ys' ← Array.update ys idx a
      k ys') ⦃ P ⦄ := by
  step as ⟨a, ha⟩
  step as ⟨ys', hys'⟩
  exact hk ys' (by rw [hys', ha])

/-- Continuation helper for slicing `b[..k]` via `SliceIndexRangeToUsizeSlice`. -/
private theorem bind_range_to {α : Type} {n : Std.Usize} (b : Array Std.Usize n) (k_end : Std.Usize)
    (hle : k_end.val ≤ n.val)
    (cont : Slice Std.Usize → Result α) (P : α → Prop)
    (hc : ∀ s, s.val = b.val.take k_end.val → s.val.length = k_end.val → cont s ⦃ P ⦄) :
    (do
      let s ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize)) b { «end» := k_end }
      cont s) ⦃ P ⦄ := by
  step as ⟨s, hs, _⟩
  apply hc s
  · rw [hs, List.slice]; simp [Array.to_slice]
  · rw [hs, List.slice]; simp [Array.to_slice, b.property]; omega

private theorem repeat4_zero64_get (j : Nat) (hj : j < 4) :
    (Array.repeat 4#usize (Array.repeat 64#usize 0#u8)).val[j]'(by simp; exact hj) = zero64 := by
  simp only [Array.repeat_val, List.getElem_replicate, zero64]

private theorem u_lt14 {j : Nat} (h : j < 14) : j < (14#usize).val := by scalar_tac
private theorem u_lt12 {j : Nat} (h : j < 12) : j < (12#usize).val := by scalar_tac
private theorem u_lt9  {j : Nat} (h : j < 9)  : j < (9#usize).val  := by scalar_tac
private theorem u_lt6  {j : Nat} (h : j < 6)  : j < (6#usize).val  := by scalar_tac
private theorem u0_val  : (0#usize).val  = 0  := by scalar_tac
private theorem u1_val  : (1#usize).val  = 1  := by scalar_tac
private theorem u2_val  : (2#usize).val  = 2  := by scalar_tac
private theorem u3_val  : (3#usize).val  = 3  := by scalar_tac
private theorem u4_val  : (4#usize).val  = 4  := by scalar_tac
private theorem u5_val  : (5#usize).val  = 5  := by scalar_tac
private theorem u6_val  : (6#usize).val  = 6  := by scalar_tac
private theorem u8_val  : (8#usize).val  = 8  := by scalar_tac
private theorem u9_val  : (9#usize).val  = 9  := by scalar_tac
private theorem u12_val : (12#usize).val = 12 := by scalar_tac
private theorem u13_val : (13#usize).val = 13 := by scalar_tac
private theorem u14_val : (14#usize).val = 14 := by scalar_tac

private theorem bucketInv_distinct {v : Array Std.U8 64#usize} {k : Nat} {cap n : Std.Usize}
    {b : Array Std.Usize cap} (hb : BucketInv v 64 k b n) :
    ∀ j1 j2 (h1 : j1 < n.val) (h2 : j2 < n.val), j1 ≠ j2 →
      (b.val[j1]'(by rw [b.property]; have := hb.hcap; omega)).val ≠
      (b.val[j2]'(by rw [b.property]; have := hb.hcap; omega)).val := by
  intro j1 j2 h1 h2 hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.ne_of_lt (hb.hinc j1 j2 h1 h2 hlt)
  · exact Nat.ne_of_gt (hb.hinc j2 j1 h2 h1 hgt)

private theorem bucketInv_disjoint {v : Array Std.U8 64#usize} {k1 k2 : Nat} {c1 c2 n1 n2 : Std.Usize}
    {b1 : Array Std.Usize c1} {b2 : Array Std.Usize c2}
    (hb1 : BucketInv v 64 k1 b1 n1) (hb2 : BucketInv v 64 k2 b2 n2) (hkne : k1 ≠ k2) :
    ∀ j1 j2 (h1 : j1 < n1.val) (h2 : j2 < n2.val),
      (b1.val[j1]'(by rw [b1.property]; have := hb1.hcap; omega)).val ≠
      (b2.val[j2]'(by rw [b2.property]; have := hb2.hcap; omega)).val := by
  intro j1 j2 h1 h2 heq
  have hv1 := hb1.hmem_val j1 h1
  have hv2 := hb2.hmem_val j2 h2
  simp only [heq] at hv1
  exact hkne (hv1.symm.trans hv2)

/-- Complete soundness of the 4-way SIMD + 4-call zero-scalar tail-packing path (`has_x4 = true`)
    of `core.wots_verify_pk`: bit-identical to `specWotsVerifyPk` and the scalar path! -/
theorem wots_verify_pk_simd_spec {B : Type _} (O : SpecOracle)
    (inst : primitives.CryptoBackend B) (hB : ValidCryptoBackend O inst true)
    (p : Bytes32) (d16 : Bytes16) (wsig : Slice Std.U8) (l : Std.Usize) (pos : Std.U64)
    (hwsig : wsig.val.length = 1024) (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    core.wots_verify_pk inst p d16 wsig l pos
    ⦃ pk => pk = specWotsVerifyPk O p d16 wsig.val l.val pos.val ⦄ := by
  unfold core.wots_verify_pk
  refine Std.WP.spec_bind (m := massert (Slice.len wsig = 1024#usize)) (Pₘ := fun _ => True) ?_ ?_
  · have hlen : Slice.len wsig = 1024#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, hwsig]; rfl)
    rw [massert, ite_eq_left hlen]; apply wp_ok; trivial
  intro _ _
  refine Std.WP.spec_bind (hB.wots_mt_unrank_spec d16) ?_
  rintro v hv_eq
  have hft : IsFixedTypeWots v := hv_eq ▸ O.wots_fixed_type d16
  refine Std.WP.spec_bind hB.has_x4_spec ?_
  rintro b rfl
  rw [ite_eq_left rfl]
  refine Std.WP.spec_bind (wots_verify_pk_loop0_spec wsig v hwsig hft) ?_
  rintro ⟨ys1, b1, b2, b3, b4⟩ ⟨hys1, hb1, hb2, hb3, hb4⟩
  -- Bucket 1: b1[0..12], start=3, steps=1
  refine bind_range_to b1 12#usize (by decide) _ _ fun s hs hs_len => ?_
  refine Std.WP.spec_bind (run_wots_chains_x4_spec O inst true hB p ys1 l pos s 3#usize 1#usize
    hl hpos (by scalar_tac) (by rw [hs_len]; scalar_tac) (by rw [hs_len]; scalar_tac)
    (fun j hj => by simp only [hs, List.getElem_take]; exact hb1.hmem_lt j (by scalar_tac))
    (fun j1 j2 h1 h2 hne => by simp only [hs, List.getElem_take]; exact bucketInv_distinct hb1 j1 j2 (by scalar_tac) (by scalar_tac) hne)) ?_
  rintro ys2 ⟨hys2_done, hys2_rest⟩
  -- Bucket 2: b2[0..12], start=2, steps=2
  refine bind_range_to b2 12#usize (by decide) _ _ fun s1 hs1 hs1_len => ?_
  refine Std.WP.spec_bind (run_wots_chains_x4_spec O inst true hB p ys2 l pos s1 2#usize 2#usize
    hl hpos (by scalar_tac) (by rw [hs1_len]; scalar_tac) (by rw [hs1_len]; scalar_tac)
    (fun j hj => by simp only [hs1, List.getElem_take]; exact hb2.hmem_lt j (by scalar_tac))
    (fun j1 j2 h1 h2 hne => by simp only [hs1, List.getElem_take]; exact bucketInv_distinct hb2 j1 j2 (by scalar_tac) (by scalar_tac) hne)) ?_
  rintro ys3 ⟨hys3_done, hys3_rest⟩
  -- Bucket 3: b3[0..8], start=1, steps=3
  refine bind_range_to b3 8#usize (by decide) _ _ fun s2 hs2 hs2_len => ?_
  refine Std.WP.spec_bind (run_wots_chains_x4_spec O inst true hB p ys3 l pos s2 1#usize 3#usize
    hl hpos (by scalar_tac) (by rw [hs2_len]; scalar_tac) (by rw [hs2_len]; scalar_tac)
    (fun j hj => by simp only [hs2, List.getElem_take]; exact hb3.hmem_lt j (by scalar_tac))
    (fun j1 j2 h1 h2 hne => by simp only [hs2, List.getElem_take]; exact bucketInv_distinct hb3 j1 j2 (by scalar_tac) (by scalar_tac) hne)) ?_
  rintro ys4 ⟨hys4_done, hys4_rest⟩
  -- Bucket 4: b4[0..4], start=0, steps=4
  refine bind_range_to b4 4#usize (by decide) _ _ fun s3 hs3 hs3_len => ?_
  refine Std.WP.spec_bind (run_wots_chains_x4_spec O inst true hB p ys4 l pos s3 0#usize 4#usize
    hl hpos (by scalar_tac) (by rw [hs3_len]; scalar_tac) (by rw [hs3_len]; scalar_tac)
    (fun j hj => by simp only [hs3, List.getElem_take]; exact hb4.hmem_lt j (by scalar_tac))
    (fun j1 j2 h1 h2 hne => by simp only [hs3, List.getElem_take]; exact bucketInv_distinct hb4 j1 j2 (by scalar_tac) (by scalar_tac) hne)) ?_
  rintro ys5 ⟨hys5_done, hys5_rest⟩
  -- Extract the 5 tail indices: c1a = b1[12], c1b = b1[13], c3 = b3[8], c4a = b4[4], c4b = b4[5]
  refine Std.WP.spec_bind (Array.index_usize_spec b1 12#usize (by scalar_tac)) ?_; rintro c1a hc1a
  refine Std.WP.spec_bind (Array.index_usize_spec b1 13#usize (by scalar_tac)) ?_; rintro c1b hc1b
  refine Std.WP.spec_bind (Array.index_usize_spec b3 8#usize (by scalar_tac)) ?_; rintro c3 hc3
  refine Std.WP.spec_bind (Array.index_usize_spec b4 4#usize (by scalar_tac)) ?_; rintro c4a hc4a
  refine Std.WP.spec_bind (Array.index_usize_spec b4 5#usize (by scalar_tac)) ?_; rintro c4b hc4b
  -- Bounds and pairwise distinctness of all 5 tail indices + untouched by b1[0..12], b2[0..12], b3[0..8], b4[0..4]
  have hc1a_lt : c1a.val < 64 := by rw [hc1a]; exact hb1.hmem_lt 12 (by decide)
  have hc1b_lt : c1b.val < 64 := by rw [hc1b]; exact hb1.hmem_lt 13 (by decide)
  have hc3_lt  : c3.val < 64  := by rw [hc3];  exact hb3.hmem_lt 8  (by decide)
  have hc4a_lt : c4a.val < 64 := by rw [hc4a]; exact hb4.hmem_lt 4  (by decide)
  have hc4b_lt : c4b.val < 64 := by rw [hc4b]; exact hb4.hmem_lt 5  (by decide)
  have hne_1a_1b : c1a.val ≠ c1b.val := by rw [hc1a, hc1b]; exact bucketInv_distinct hb1 12 13 (by decide) (by decide) (by decide)
  have hne_1a_3  : c1a.val ≠ c3.val  := by rw [hc1a, hc3];  exact bucketInv_disjoint hb1 hb3 (by decide) 12 8 (by decide) (by decide)
  have hne_1a_4a : c1a.val ≠ c4a.val := by rw [hc1a, hc4a]; exact bucketInv_disjoint hb1 hb4 (by decide) 12 4 (by decide) (by decide)
  have hne_1a_4b : c1a.val ≠ c4b.val := by rw [hc1a, hc4b]; exact bucketInv_disjoint hb1 hb4 (by decide) 12 5 (by decide) (by decide)
  have hne_1b_3  : c1b.val ≠ c3.val  := by rw [hc1b, hc3];  exact bucketInv_disjoint hb1 hb3 (by decide) 13 8 (by decide) (by decide)
  have hne_1b_4a : c1b.val ≠ c4a.val := by rw [hc1b, hc4a]; exact bucketInv_disjoint hb1 hb4 (by decide) 13 4 (by decide) (by decide)
  have hne_1b_4b : c1b.val ≠ c4b.val := by rw [hc1b, hc4b]; exact bucketInv_disjoint hb1 hb4 (by decide) 13 5 (by decide) (by decide)
  have hne_3_4a  : c3.val ≠ c4a.val  := by rw [hc3, hc4a];  exact bucketInv_disjoint hb3 hb4 (by decide) 8 4 (by decide) (by decide)
  have hne_3_4b  : c3.val ≠ c4b.val  := by rw [hc3, hc4b];  exact bucketInv_disjoint hb3 hb4 (by decide) 8 5 (by decide) (by decide)
  have hne_4a_4b : c4a.val ≠ c4b.val := by rw [hc4a, hc4b]; exact bucketInv_distinct hb4 4 5 (by decide) (by decide) (by decide)
  have huntouched_ys5 : ∀ c (hc : c < 64),
      (∀ j (hj : j < 12), (b1.val[j]'(by rw [b1.property]; scalar_tac)).val ≠ c) →
      (∀ j (hj : j < 12), (b2.val[j]'(by rw [b2.property]; scalar_tac)).val ≠ c) →
      (∀ j (hj : j < 8),  (b3.val[j]'(by rw [b3.property]; scalar_tac)).val ≠ c) →
      (∀ j (hj : j < 4),  (b4.val[j]'(by rw [b4.property]; scalar_tac)).val ≠ c) →
      ys5.val[c]'(by simp [ys5.property]; exact hc) = take16At wsig.val (c * 16) := by
    intro c hc h1 h2 h3 h4
    rw [hys5_rest c hc (fun j hj => by simp only [hs3, List.getElem_take]; exact h4 j (by scalar_tac)),
        hys4_rest c hc (fun j hj => by simp only [hs2, List.getElem_take]; exact h3 j (by scalar_tac)),
        hys3_rest c hc (fun j hj => by simp only [hs1, List.getElem_take]; exact h2 j (by scalar_tac)),
        hys2_rest c hc (fun j hj => by simp only [hs,  List.getElem_take]; exact h1 j (by scalar_tac)),
        hys1 c hc]
  have hy5_1a : ys5.val[c1a.val]'(by simp [ys5.property]; exact hc1a_lt) = take16At wsig.val (c1a.val * 16) :=
    huntouched_ys5 c1a.val hc1a_lt
      (fun j hj => by rw [hc1a]; exact bucketInv_distinct hb1 j 12 (u_lt14 (by omega)) (u_lt14 (by decide)) (by omega))
      (fun j hj => by rw [hc1a]; exact bucketInv_disjoint hb2 hb1 (by decide) j 12 (u_lt12 hj) (u_lt14 (by decide)))
      (fun j hj => by rw [hc1a]; exact bucketInv_disjoint hb3 hb1 (by decide) j 12 (u_lt9 (by omega)) (u_lt14 (by decide)))
      (fun j hj => by rw [hc1a]; exact bucketInv_disjoint hb4 hb1 (by decide) j 12 (u_lt6 (by omega)) (u_lt14 (by decide)))
  have hy5_1b : ys5.val[c1b.val]'(by simp [ys5.property]; exact hc1b_lt) = take16At wsig.val (c1b.val * 16) :=
    huntouched_ys5 c1b.val hc1b_lt
      (fun j hj => by rw [hc1b]; exact bucketInv_distinct hb1 j 13 (u_lt14 (by omega)) (u_lt14 (by decide)) (by omega))
      (fun j hj => by rw [hc1b]; exact bucketInv_disjoint hb2 hb1 (by decide) j 13 (u_lt12 hj) (u_lt14 (by decide)))
      (fun j hj => by rw [hc1b]; exact bucketInv_disjoint hb3 hb1 (by decide) j 13 (u_lt9 (by omega)) (u_lt14 (by decide)))
      (fun j hj => by rw [hc1b]; exact bucketInv_disjoint hb4 hb1 (by decide) j 13 (u_lt6 (by omega)) (u_lt14 (by decide)))
  have hy5_3 : ys5.val[c3.val]'(by simp [ys5.property]; exact hc3_lt) = take16At wsig.val (c3.val * 16) :=
    huntouched_ys5 c3.val hc3_lt
      (fun j hj => by rw [hc3]; exact bucketInv_disjoint hb1 hb3 (by decide) j 8 (u_lt14 (by omega)) (u_lt9 (by decide)))
      (fun j hj => by rw [hc3]; exact bucketInv_disjoint hb2 hb3 (by decide) j 8 (u_lt12 hj) (u_lt9 (by decide)))
      (fun j hj => by rw [hc3]; exact bucketInv_distinct hb3 j 8 (u_lt9 (by omega)) (u_lt9 (by decide)) (by omega))
      (fun j hj => by rw [hc3]; exact bucketInv_disjoint hb4 hb3 (by decide) j 8 (u_lt6 (by omega)) (u_lt9 (by decide)))
  have hy5_4a : ys5.val[c4a.val]'(by simp [ys5.property]; exact hc4a_lt) = take16At wsig.val (c4a.val * 16) :=
    huntouched_ys5 c4a.val hc4a_lt
      (fun j hj => by rw [hc4a]; exact bucketInv_disjoint hb1 hb4 (by decide) j 4 (u_lt14 (by omega)) (u_lt6 (by decide)))
      (fun j hj => by rw [hc4a]; exact bucketInv_disjoint hb2 hb4 (by decide) j 4 (u_lt12 hj) (u_lt6 (by decide)))
      (fun j hj => by rw [hc4a]; exact bucketInv_disjoint hb3 hb4 (by decide) j 4 (u_lt9 (by omega)) (u_lt6 (by decide)))
      (fun j hj => by rw [hc4a]; exact bucketInv_distinct hb4 j 4 (u_lt6 (by omega)) (u_lt6 (by decide)) (by omega))
  have hy5_4b : ys5.val[c4b.val]'(by simp [ys5.property]; exact hc4b_lt) = take16At wsig.val (c4b.val * 16) :=
    huntouched_ys5 c4b.val hc4b_lt
      (fun j hj => by rw [hc4b]; exact bucketInv_disjoint hb1 hb4 (by decide) j 5 (u_lt14 (by omega)) (u_lt6 (by decide)))
      (fun j hj => by rw [hc4b]; exact bucketInv_disjoint hb2 hb4 (by decide) j 5 (u_lt12 hj) (u_lt6 (by decide)))
      (fun j hj => by rw [hc4b]; exact bucketInv_disjoint hb3 hb4 (by decide) j 5 (u_lt9 (by omega)) (u_lt6 (by decide)))
      (fun j hj => by rw [hc4b]; exact bucketInv_distinct hb4 j 5 (u_lt6 (by omega)) (u_lt6 (by decide)) (by omega))
  -- Tail Call 1: (c1a@3, c3@1, c4a@0, c4b@0)
  refine bind_lane_copy _ 0#usize ys5 c1a (by decide) hc1a_lt (repeat4_zero64_get 0 (by decide)) _ _ fun _ _ _ hblks1 => ?_
  refine bind_lane_copy _ 1#usize ys5 c3  (by decide) hc3_lt
    (by simp only [hblks1, Array.set_val_eq, u0_val, u1_val, List.getElem_set_ne (show 0 ≠ 1 by decide)]; exact repeat4_zero64_get 1 (by decide)) _ _ fun _ _ _ hblks2 => ?_
  refine bind_lane_copy _ 2#usize ys5 c4a (by decide) hc4a_lt
    (by simp only [hblks2, hblks1, Array.set_val_eq, u0_val, u1_val, u2_val, List.getElem_set_ne (show 1 ≠ 2 by decide), List.getElem_set_ne (show 0 ≠ 2 by decide)]; exact repeat4_zero64_get 2 (by decide)) _ _ fun _ _ _ hblks3 => ?_
  refine bind_lane_copy _ 3#usize ys5 c4b (by decide) hc4b_lt
    (by simp only [hblks3, hblks2, hblks1, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val, List.getElem_set_ne (show 2 ≠ 3 by decide), List.getElem_set_ne (show 1 ≠ 3 by decide), List.getElem_set_ne (show 0 ≠ 3 by decide)]; exact repeat4_zero64_get 3 (by decide)) _ _ fun _ _ _ hblks4 => ?_
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c1a 3#usize hl hpos hc1a_lt (by decide)) ?_; rintro t0 ht0
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c3  1#usize hl hpos hc3_lt  (by decide)) ?_; rintro t1 ht1
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c4a 0#usize hl hpos hc4a_lt (by decide)) ?_; rintro t2 ht2
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c4b 0#usize hl hpos hc4b_lt (by decide)) ?_; rintro t3 ht3
  refine Std.WP.spec_bind (hB.thash_mix16_x4_spec p _ _) ?_; rintro r hr
  refine bind_update_lane r 0#usize ys5 c1a (by decide) hc1a_lt _ _ fun ys6 hys6 => ?_
  refine bind_update_lane r 1#usize ys6 c3  (by decide) hc3_lt  _ _ fun ys7 hys7 => ?_
  refine bind_update_lane r 2#usize ys7 c4a (by decide) hc4a_lt _ _ fun ys8 hys8 => ?_
  refine bind_update_lane r 3#usize ys8 c4b (by decide) hc4b_lt _ _ fun ys9 hys9 => ?_
  have hr0 : r.val[0]'(by rw [r.property]; decide) = specWotsChain O p l.val pos.val c1a.val 3 1 (take16At wsig.val (c1a.val * 16)) := by
    have h := hr 0 (by decide); simp only [hblks4, hblks3, hblks2, hblks1, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val,
      List.getElem_set_ne (show 3 ≠ 0 by decide), List.getElem_set_ne (show 2 ≠ 0 by decide),
      List.getElem_set_ne (show 1 ≠ 0 by decide), List.getElem_set_self, Array.make_val,
      List.getElem_cons_zero, ht0, hy5_1a] at h; simpa [specWotsChain] using h
  have hr1 : r.val[1]'(by rw [r.property]; decide) = specWotsChain O p l.val pos.val c3.val 1 1 (take16At wsig.val (c3.val * 16)) := by
    have h := hr 1 (by decide); simp only [hblks4, hblks3, hblks2, hblks1, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val,
      List.getElem_set_ne (show 3 ≠ 1 by decide), List.getElem_set_ne (show 2 ≠ 1 by decide),
      List.getElem_set_self, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero,
      ht1, hy5_3] at h; simpa [specWotsChain] using h
  have hr2 : r.val[2]'(by rw [r.property]; decide) = specWotsChain O p l.val pos.val c4a.val 0 1 (take16At wsig.val (c4a.val * 16)) := by
    have h := hr 2 (by decide); simp only [hblks4, hblks3, hblks2, hblks1, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val,
      List.getElem_set_ne (show 3 ≠ 2 by decide), List.getElem_set_self, Array.make_val,
      List.getElem_cons_succ, List.getElem_cons_zero, ht2, hy5_4a] at h; simpa [specWotsChain] using h
  have hr3 : r.val[3]'(by rw [r.property]; decide) = specWotsChain O p l.val pos.val c4b.val 0 1 (take16At wsig.val (c4b.val * 16)) := by
    have h := hr 3 (by decide); simp only [hblks4, hblks3, hblks2, hblks1, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val,
      List.getElem_set_self, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero,
      ht3, hy5_4b] at h; simpa [specWotsChain] using h
  have hy9_1b : ys9.val[c1b.val]'(by simp [ys9.property]; exact hc1b_lt) = take16At wsig.val (c1b.val * 16) := by
    simp only [hys9, hys8, hys7, hys6, Array.set_val_eq,
      List.getElem_set_ne (Ne.symm hne_1b_4b), List.getElem_set_ne (Ne.symm hne_1b_4a),
      List.getElem_set_ne (Ne.symm hne_1b_3), List.getElem_set_ne hne_1a_1b, hy5_1b]
  have hy9_3 : ys9.val[c3.val]'(by simp [ys9.property]; exact hc3_lt) = specWotsChain O p l.val pos.val c3.val 1 1 (take16At wsig.val (c3.val * 16)) := by
    simp only [hys9, hys8, hys7, hys6, Array.set_val_eq, u1_val,
      List.getElem_set_ne (Ne.symm hne_3_4b), List.getElem_set_ne (Ne.symm hne_3_4a),
      List.getElem_set_self, hr1]
  have hy9_4a : ys9.val[c4a.val]'(by simp [ys9.property]; exact hc4a_lt) = specWotsChain O p l.val pos.val c4a.val 0 1 (take16At wsig.val (c4a.val * 16)) := by
    simp only [hys9, hys8, hys7, hys6, Array.set_val_eq, u2_val,
      List.getElem_set_ne (Ne.symm hne_4a_4b), List.getElem_set_self, hr2]
  have hy9_4b : ys9.val[c4b.val]'(by simp [ys9.property]; exact hc4b_lt) = specWotsChain O p l.val pos.val c4b.val 0 1 (take16At wsig.val (c4b.val * 16)) := by
    simp only [hys9, hys8, hys7, hys6, Array.set_val_eq, u3_val, List.getElem_set_self, hr3]
  -- Tail Call 2: (c1b@3, c3@2, c4a@1, c4b@1)
  refine bind_lane_copy _ 0#usize ys9 c1b (by decide) hc1b_lt (repeat4_zero64_get 0 (by decide)) _ _ fun _ _ _ hblks6 => ?_
  refine bind_lane_copy _ 1#usize ys9 c3  (by decide) hc3_lt
    (by simp only [hblks6, Array.set_val_eq, u0_val, u1_val, List.getElem_set_ne (show 0 ≠ 1 by decide)]; exact repeat4_zero64_get 1 (by decide)) _ _ fun _ _ _ hblks7 => ?_
  refine bind_lane_copy _ 2#usize ys9 c4a (by decide) hc4a_lt
    (by simp only [hblks7, hblks6, Array.set_val_eq, u0_val, u1_val, u2_val, List.getElem_set_ne (show 1 ≠ 2 by decide), List.getElem_set_ne (show 0 ≠ 2 by decide)]; exact repeat4_zero64_get 2 (by decide)) _ _ fun _ _ _ hblks8 => ?_
  refine bind_lane_copy _ 3#usize ys9 c4b (by decide) hc4b_lt
    (by simp only [hblks8, hblks7, hblks6, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val, List.getElem_set_ne (show 2 ≠ 3 by decide), List.getElem_set_ne (show 1 ≠ 3 by decide), List.getElem_set_ne (show 0 ≠ 3 by decide)]; exact repeat4_zero64_get 3 (by decide)) _ _ fun _ _ _ hblks9 => ?_
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c1b 3#usize hl hpos hc1b_lt (by decide)) ?_; rintro t4 ht4
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c3  2#usize hl hpos hc3_lt  (by decide)) ?_; rintro t5 ht5
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c4a 1#usize hl hpos hc4a_lt (by decide)) ?_; rintro t6 ht6
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c4b 1#usize hl hpos hc4b_lt (by decide)) ?_; rintro t7 ht7
  refine Std.WP.spec_bind (hB.thash_mix16_x4_spec p _ _) ?_; rintro r1 hr1'
  refine bind_update_lane r1 0#usize ys9  c1b (by decide) hc1b_lt _ _ fun ys10 hys10 => ?_
  refine bind_update_lane r1 1#usize ys10 c3  (by decide) hc3_lt  _ _ fun ys11 hys11 => ?_
  refine bind_update_lane r1 2#usize ys11 c4a (by decide) hc4a_lt _ _ fun ys12 hys12 => ?_
  refine bind_update_lane r1 3#usize ys12 c4b (by decide) hc4b_lt _ _ fun ys13 hys13 => ?_
  have hr1_0 : r1.val[0]'(by rw [r1.property]; decide) = specWotsChain O p l.val pos.val c1b.val 3 1 (take16At wsig.val (c1b.val * 16)) := by
    have h := hr1' 0 (by decide); simp only [hblks9, hblks8, hblks7, hblks6, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val,
      List.getElem_set_ne (show 3 ≠ 0 by decide), List.getElem_set_ne (show 2 ≠ 0 by decide),
      List.getElem_set_ne (show 1 ≠ 0 by decide), List.getElem_set_self, Array.make_val,
      List.getElem_cons_zero, ht4, hy9_1b] at h; simpa [specWotsChain] using h
  have hr1_1 : r1.val[1]'(by rw [r1.property]; decide) = specWotsChain O p l.val pos.val c3.val 1 2 (take16At wsig.val (c3.val * 16)) := by
    have h := hr1' 1 (by decide); simp only [hblks9, hblks8, hblks7, hblks6, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val,
      List.getElem_set_ne (show 3 ≠ 1 by decide), List.getElem_set_ne (show 2 ≠ 1 by decide),
      List.getElem_set_self, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero,
      ht5, hy9_3] at h; exact h.trans (specWotsChain_step_right O p l.val pos.val c3.val 1 1 _).symm
  have hr1_2 : r1.val[2]'(by rw [r1.property]; decide) = specWotsChain O p l.val pos.val c4a.val 0 2 (take16At wsig.val (c4a.val * 16)) := by
    have h := hr1' 2 (by decide); simp only [hblks9, hblks8, hblks7, hblks6, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val,
      List.getElem_set_ne (show 3 ≠ 2 by decide), List.getElem_set_self, Array.make_val,
      List.getElem_cons_succ, List.getElem_cons_zero, ht6, hy9_4a] at h
    exact h.trans (specWotsChain_step_right O p l.val pos.val c4a.val 0 1 _).symm
  have hr1_3 : r1.val[3]'(by rw [r1.property]; decide) = specWotsChain O p l.val pos.val c4b.val 0 2 (take16At wsig.val (c4b.val * 16)) := by
    have h := hr1' 3 (by decide); simp only [hblks9, hblks8, hblks7, hblks6, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val,
      List.getElem_set_self, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero,
      ht7, hy9_4b] at h; exact h.trans (specWotsChain_step_right O p l.val pos.val c4b.val 0 1 _).symm
  have hy13_3 : ys13.val[c3.val]'(by simp [ys13.property]; exact hc3_lt) = specWotsChain O p l.val pos.val c3.val 1 2 (take16At wsig.val (c3.val * 16)) := by
    simp only [hys13, hys12, hys11, hys10, Array.set_val_eq, u1_val,
      List.getElem_set_ne (Ne.symm hne_3_4b), List.getElem_set_ne (Ne.symm hne_3_4a),
      List.getElem_set_self, hr1_1]
  have hy13_4a : ys13.val[c4a.val]'(by simp [ys13.property]; exact hc4a_lt) = specWotsChain O p l.val pos.val c4a.val 0 2 (take16At wsig.val (c4a.val * 16)) := by
    simp only [hys13, hys12, hys11, hys10, Array.set_val_eq, u2_val,
      List.getElem_set_ne (Ne.symm hne_4a_4b), List.getElem_set_self, hr1_2]
  have hy13_4b : ys13.val[c4b.val]'(by simp [ys13.property]; exact hc4b_lt) = specWotsChain O p l.val pos.val c4b.val 0 2 (take16At wsig.val (c4b.val * 16)) := by
    simp only [hys13, hys12, hys11, hys10, Array.set_val_eq, u3_val, List.getElem_set_self, hr1_3]
  -- Tail Call 3: (c3@3, c4a@2, c4b@2, dummy)
  refine bind_lane_copy _ 0#usize ys13 c3  (by decide) hc3_lt  (repeat4_zero64_get 0 (by decide)) _ _ fun _ _ _ hblks11 => ?_
  refine bind_lane_copy _ 1#usize ys13 c4a (by decide) hc4a_lt
    (by simp only [hblks11, Array.set_val_eq, u0_val, u1_val, List.getElem_set_ne (show 0 ≠ 1 by decide)]; exact repeat4_zero64_get 1 (by decide)) _ _ fun _ _ _ hblks12 => ?_
  refine bind_lane_copy _ 2#usize ys13 c4b (by decide) hc4b_lt
    (by simp only [hblks12, hblks11, Array.set_val_eq, u0_val, u1_val, u2_val, List.getElem_set_ne (show 1 ≠ 2 by decide), List.getElem_set_ne (show 0 ≠ 2 by decide)]; exact repeat4_zero64_get 2 (by decide)) _ _ fun _ _ _ hblks13 => ?_
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c3  3#usize hl hpos hc3_lt  (by decide)) ?_; rintro t8 ht8
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c4a 2#usize hl hpos hc4a_lt (by decide)) ?_; rintro t9 ht9
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c4b 2#usize hl hpos hc4b_lt (by decide)) ?_; rintro t10 ht10
  refine Std.WP.spec_bind (hB.thash_mix16_x4_spec p _ _) ?_; rintro r2 hr2'
  refine bind_update_lane r2 0#usize ys13 c3  (by decide) hc3_lt  _ _ fun ys14 hys14 => ?_
  refine bind_update_lane r2 1#usize ys14 c4a (by decide) hc4a_lt _ _ fun ys15 hys15 => ?_
  refine bind_update_lane r2 2#usize ys15 c4b (by decide) hc4b_lt _ _ fun ys16 hys16 => ?_
  have hr2_0 : r2.val[0]'(by rw [r2.property]; decide) = specWotsChain O p l.val pos.val c3.val 1 3 (take16At wsig.val (c3.val * 16)) := by
    have h := hr2' 0 (by decide); simp only [hblks13, hblks12, hblks11, Array.set_val_eq, u0_val, u1_val, u2_val, u3_val,
      List.getElem_set_ne (show 2 ≠ 0 by decide), List.getElem_set_ne (show 1 ≠ 0 by decide),
      List.getElem_set_self, Array.make_val, List.getElem_cons_zero, ht8, hy13_3] at h
    exact h.trans (specWotsChain_step_right O p l.val pos.val c3.val 1 2 _).symm
  have hr2_1 : r2.val[1]'(by rw [r2.property]; decide) = specWotsChain O p l.val pos.val c4a.val 0 3 (take16At wsig.val (c4a.val * 16)) := by
    have h := hr2' 1 (by decide); simp only [hblks13, hblks12, hblks11, Array.set_val_eq, u0_val, u1_val, u2_val,
      List.getElem_set_ne (show 2 ≠ 1 by decide), List.getElem_set_self, Array.make_val,
      List.getElem_cons_succ, List.getElem_cons_zero, ht9, hy13_4a] at h
    exact h.trans (specWotsChain_step_right O p l.val pos.val c4a.val 0 2 _).symm
  have hr2_2 : r2.val[2]'(by rw [r2.property]; decide) = specWotsChain O p l.val pos.val c4b.val 0 3 (take16At wsig.val (c4b.val * 16)) := by
    have h := hr2' 2 (by decide); simp only [hblks13, hblks12, hblks11, Array.set_val_eq, u0_val, u1_val, u2_val,
      List.getElem_set_self, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero,
      ht10, hy13_4b] at h
    exact h.trans (specWotsChain_step_right O p l.val pos.val c4b.val 0 2 _).symm
  have hy16_4a : ys16.val[c4a.val]'(by simp [ys16.property]; exact hc4a_lt) = specWotsChain O p l.val pos.val c4a.val 0 3 (take16At wsig.val (c4a.val * 16)) := by
    simp only [hys16, hys15, hys14, Array.set_val_eq, u1_val, List.getElem_set_ne (Ne.symm hne_4a_4b), List.getElem_set_self, hr2_1]
  have hy16_4b : ys16.val[c4b.val]'(by simp [ys16.property]; exact hc4b_lt) = specWotsChain O p l.val pos.val c4b.val 0 3 (take16At wsig.val (c4b.val * 16)) := by
    simp only [hys16, hys15, hys14, Array.set_val_eq, u2_val, List.getElem_set_self, hr2_2]
  -- Tail Call 4: (c4a@3, c4b@3, dummy, dummy)
  refine bind_lane_copy _ 0#usize ys16 c4a (by decide) hc4a_lt (repeat4_zero64_get 0 (by decide)) _ _ fun _ _ _ hblks15 => ?_
  refine bind_lane_copy _ 1#usize ys16 c4b (by decide) hc4b_lt
    (by simp only [hblks15, Array.set_val_eq, u0_val, u1_val, List.getElem_set_ne (show 0 ≠ 1 by decide)]; exact repeat4_zero64_get 1 (by decide)) _ _ fun _ _ _ hblks16 => ?_
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c4a 3#usize hl hpos hc4a_lt (by decide)) ?_; rintro t11 ht11
  refine Std.WP.spec_bind (verify_t_wots_chain_spec l pos c4b 3#usize hl hpos hc4b_lt (by decide)) ?_; rintro t12 ht12
  refine Std.WP.spec_bind (hB.thash_mix16_x4_spec p _ _) ?_; rintro r3 hr3'
  refine bind_update_lane r3 0#usize ys16 c4a (by decide) hc4a_lt _ _ fun ys17 hys17 => ?_
  refine bind_update_lane r3 1#usize ys17 c4b (by decide) hc4b_lt _ _ fun ys18 hys18 => ?_
  have hr3_0 : r3.val[0]'(by rw [r3.property]; decide) = specWotsChain O p l.val pos.val c4a.val 0 4 (take16At wsig.val (c4a.val * 16)) := by
    have h := hr3' 0 (by decide); simp only [hblks16, hblks15, Array.set_val_eq, u0_val, u1_val,
      List.getElem_set_ne (show 1 ≠ 0 by decide), List.getElem_set_self, Array.make_val,
      List.getElem_cons_zero, ht11, hy16_4a, u3_val] at h
    exact h.trans (specWotsChain_step_right O p l.val pos.val c4a.val 0 3 _).symm
  have hr3_1 : r3.val[1]'(by rw [r3.property]; decide) = specWotsChain O p l.val pos.val c4b.val 0 4 (take16At wsig.val (c4b.val * 16)) := by
    have h := hr3' 1 (by decide); simp only [hblks16, hblks15, Array.set_val_eq, u0_val, u1_val,
      List.getElem_set_self, Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero,
      ht12, hy16_4b, u3_val] at h
    exact h.trans (specWotsChain_step_right O p l.val pos.val c4b.val 0 3 _).symm
  -- Final QuadFold64 + prove EVERY chain c < 64 in ys18 equals specWotsChain!
  refine Std.WP.spec_mono (hB.wots_fold_spec p ys18 l pos) ?_
  intro pk hpk
  rw [hpk]; unfold specWotsVerifyPk; congr 1
  rw [Array.eq_iff]
  apply List.ext_getElem (by simp [ys18.property])
  intro c hc1 _
  have hc : c < 64 := by simpa [ys18.property] using hc1
  simp only [Array.make_val, List.getElem_ofFn, ← hv_eq]
  have hvc_le : (v.val[c]'(by rw [v.property]; exact hc)).val ≤ 4 := hft.1 c hc
  have htail_rest : ∀ (hnc1a : c ≠ c1a.val) (hnc1b : c ≠ c1b.val) (hnc3 : c ≠ c3.val)
      (hnc4a : c ≠ c4a.val) (hnc4b : c ≠ c4b.val),
      ys18.val[c]'(by rw [ys18.property]; exact hc) = ys5.val[c]'(by rw [ys5.property]; exact hc) := by
    intro h1a h1b h3 h4a h4b
    simp only [hys18, hys17, hys16, hys15, hys14, hys13, hys12, hys11, hys10, hys9, hys8, hys7, hys6,
      Array.set_val_eq, List.getElem_set_ne (Ne.symm h4b), List.getElem_set_ne (Ne.symm h4a),
      List.getElem_set_ne (Ne.symm h3), List.getElem_set_ne (Ne.symm h1b), List.getElem_set_ne (Ne.symm h1a)]
  have hcases : (v.val[c]'(by rw [v.property]; exact hc)).val = 0 ∨
                (v.val[c]'(by rw [v.property]; exact hc)).val = 1 ∨
                (v.val[c]'(by rw [v.property]; exact hc)).val = 2 ∨
                (v.val[c]'(by rw [v.property]; exact hc)).val = 3 ∨
                (v.val[c]'(by rw [v.property]; exact hc)).val = 4 := by omega
  rcases hcases with hv0 | hv1 | hv2 | hv3 | hv4
  · rw [hv0]; simp only [specWotsChain]
    have hnot : ∀ {k cap n} {b : Array Std.Usize cap} (hb : BucketInv v 64 k b n), k ≠ 0 →
        ∀ j (hj : j < n.val), (b.val[j]'(by rw [b.property]; have := hb.hcap; omega)).val ≠ c := by
      intro k cap n b hb hkn0 j hj heqc
      have hvk := hb.hmem_val j hj; simp only [heqc] at hvk; exact hkn0 (hvk.symm.trans hv0)
    rw [htail_rest
      (Ne.symm (by simp only [hc1a, u12_val]; exact hnot hb1 (by decide) 12 (u_lt14 (by decide))))
      (Ne.symm (by simp only [hc1b, u13_val]; exact hnot hb1 (by decide) 13 (u_lt14 (by decide))))
      (Ne.symm (by simp only [hc3,  u8_val];  exact hnot hb3 (by decide) 8  (u_lt9  (by decide))))
      (Ne.symm (by simp only [hc4a, u4_val];  exact hnot hb4 (by decide) 4  (u_lt6  (by decide))))
      (Ne.symm (by simp only [hc4b, u5_val];  exact hnot hb4 (by decide) 5  (u_lt6  (by decide))))]
    exact huntouched_ys5 c hc
      (fun j hj => hnot hb1 (by decide) j (u_lt14 (by omega)))
      (fun j hj => hnot hb2 (by decide) j (u_lt12 hj))
      (fun j hj => hnot hb3 (by decide) j (u_lt9  (by omega)))
      (fun j hj => hnot hb4 (by decide) j (u_lt6  (by omega)))
  · rw [hv1]
    rcases hb1.hcomp c hc hv1 with ⟨j, hj, hbj⟩
    by_cases hj12 : j < 12
    · rw [htail_rest
        (Ne.symm (by simp only [hc1a, u12_val, ← hbj]; exact bucketInv_distinct hb1 12 j (u_lt14 (by decide)) hj (by omega)))
        (Ne.symm (by simp only [hc1b, u13_val, ← hbj]; exact bucketInv_distinct hb1 13 j (u_lt14 (by decide)) hj (by omega)))
        (Ne.symm (by simp only [hc3,  u8_val,  ← hbj]; exact bucketInv_disjoint hb3 hb1 (by decide) 8 j (u_lt9 (by decide)) hj))
        (Ne.symm (by simp only [hc4a, u4_val,  ← hbj]; exact bucketInv_disjoint hb4 hb1 (by decide) 4 j (u_lt6 (by decide)) hj))
        (Ne.symm (by simp only [hc4b, u5_val,  ← hbj]; exact bucketInv_disjoint hb4 hb1 (by decide) 5 j (u_lt6 (by decide)) hj))]
      rw [hys5_rest c hc (fun i hi => by simp only [hs3, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb4 hb1 (by decide) i j (u_lt6 (by rw [hs3_len, u4_val] at hi; omega)) hj),
          hys4_rest c hc (fun i hi => by simp only [hs2, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb3 hb1 (by decide) i j (u_lt9 (by rw [hs2_len, u8_val] at hi; omega)) hj),
          hys3_rest c hc (fun i hi => by simp only [hs1, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb2 hb1 (by decide) i j (u_lt12 (by rw [hs1_len, u12_val] at hi; omega)) hj)]
      have hd := hys2_done j (by rw [hs_len, u12_val]; exact hj12)
      simp only [hs, List.getElem_take, hbj, hys1 c hc, u3_val, u1_val] at hd; exact hd
    · have hj_cases : j = 12 ∨ j = 13 := by rw [u14_val] at hj; omega
      rcases hj_cases with rfl | rfl
      · have hceq : c = c1a.val := by simp only [hc1a, u12_val, hbj]
        subst hceq
        simp only [hys18, hys17, hys16, hys15, hys14, hys13, hys12, hys11, hys10, hys9, hys8, hys7, hys6,
          Array.set_val_eq, u0_val, List.getElem_set_ne (Ne.symm hne_1a_4b), List.getElem_set_ne (Ne.symm hne_1a_4a),
          List.getElem_set_ne (Ne.symm hne_1a_3), List.getElem_set_ne (Ne.symm hne_1a_1b), List.getElem_set_self, hr0]
      · have hceq : c = c1b.val := by simp only [hc1b, u13_val, hbj]
        subst hceq
        simp only [hys18, hys17, hys16, hys15, hys14, hys13, hys12, hys11, hys10,
          Array.set_val_eq, u0_val, List.getElem_set_ne (Ne.symm hne_1b_4b), List.getElem_set_ne (Ne.symm hne_1b_4a),
          List.getElem_set_ne (Ne.symm hne_1b_3), List.getElem_set_self, hr1_0]
  · rw [hv2]
    rcases hb2.hcomp c hc hv2 with ⟨j, hj, hbj⟩
    rw [htail_rest
      (Ne.symm (by simp only [hc1a, u12_val, ← hbj]; exact bucketInv_disjoint hb1 hb2 (by decide) 12 j (u_lt14 (by decide)) hj))
      (Ne.symm (by simp only [hc1b, u13_val, ← hbj]; exact bucketInv_disjoint hb1 hb2 (by decide) 13 j (u_lt14 (by decide)) hj))
      (Ne.symm (by simp only [hc3,  u8_val,  ← hbj]; exact bucketInv_disjoint hb3 hb2 (by decide) 8 j (u_lt9 (by decide)) hj))
      (Ne.symm (by simp only [hc4a, u4_val,  ← hbj]; exact bucketInv_disjoint hb4 hb2 (by decide) 4 j (u_lt6 (by decide)) hj))
      (Ne.symm (by simp only [hc4b, u5_val,  ← hbj]; exact bucketInv_disjoint hb4 hb2 (by decide) 5 j (u_lt6 (by decide)) hj))]
    rw [hys5_rest c hc (fun i hi => by simp only [hs3, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb4 hb2 (by decide) i j (u_lt6 (by rw [hs3_len, u4_val] at hi; omega)) hj),
        hys4_rest c hc (fun i hi => by simp only [hs2, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb3 hb2 (by decide) i j (u_lt9 (by rw [hs2_len, u8_val] at hi; omega)) hj)]
    have hd := hys3_done j (by rw [hs1_len]; exact hj)
    have hr2c := hys2_rest c hc (fun i hi => by simp only [hs, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb1 hb2 (by decide) i j (u_lt14 (by rw [hs_len, u12_val] at hi; omega)) hj)
    simp only [hs1, List.getElem_take, hbj, hr2c, hys1 c hc, u2_val] at hd; exact hd
  · rw [hv3]
    rcases hb3.hcomp c hc hv3 with ⟨j, hj, hbj⟩
    by_cases hj8 : j < 8
    · rw [htail_rest
        (Ne.symm (by simp only [hc1a, u12_val, ← hbj]; exact bucketInv_disjoint hb1 hb3 (by decide) 12 j (u_lt14 (by decide)) hj))
        (Ne.symm (by simp only [hc1b, u13_val, ← hbj]; exact bucketInv_disjoint hb1 hb3 (by decide) 13 j (u_lt14 (by decide)) hj))
        (Ne.symm (by simp only [hc3,  u8_val,  ← hbj]; exact bucketInv_distinct hb3 8 j (u_lt9 (by decide)) hj (by omega)))
        (Ne.symm (by simp only [hc4a, u4_val,  ← hbj]; exact bucketInv_disjoint hb4 hb3 (by decide) 4 j (u_lt6 (by decide)) hj))
        (Ne.symm (by simp only [hc4b, u5_val,  ← hbj]; exact bucketInv_disjoint hb4 hb3 (by decide) 5 j (u_lt6 (by decide)) hj))]
      rw [hys5_rest c hc (fun i hi => by simp only [hs3, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb4 hb3 (by decide) i j (u_lt6 (by rw [hs3_len, u4_val] at hi; omega)) hj)]
      have hd := hys4_done j (by rw [hs2_len, u8_val]; exact hj8)
      have hr3c := hys3_rest c hc (fun i hi => by simp only [hs1, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb2 hb3 (by decide) i j (u_lt12 (by rw [hs1_len, u12_val] at hi; omega)) hj)
      have hr2c := hys2_rest c hc (fun i hi => by simp only [hs,  List.getElem_take, ← hbj]; exact bucketInv_disjoint hb1 hb3 (by decide) i j (u_lt14 (by rw [hs_len, u12_val] at hi; omega)) hj)
      simp only [hs2, List.getElem_take, hbj, hr3c, hr2c, hys1 c hc, u1_val, u3_val] at hd; exact hd
    · have hj8eq : j = 8 := by rw [u9_val] at hj; omega
      subst hj8eq
      have hceq : c = c3.val := by simp only [hc3, u8_val, hbj]
      subst hceq
      simp only [hys18, hys17, hys16, hys15, hys14, Array.set_val_eq, u0_val,
        List.getElem_set_ne (Ne.symm hne_3_4b), List.getElem_set_ne (Ne.symm hne_3_4a),
        List.getElem_set_self, hr2_0]
  · rw [hv4]
    rcases hb4.hcomp c hc hv4 with ⟨j, hj, hbj⟩
    by_cases hj4 : j < 4
    · rw [htail_rest
        (Ne.symm (by simp only [hc1a, u12_val, ← hbj]; exact bucketInv_disjoint hb1 hb4 (by decide) 12 j (u_lt14 (by decide)) hj))
        (Ne.symm (by simp only [hc1b, u13_val, ← hbj]; exact bucketInv_disjoint hb1 hb4 (by decide) 13 j (u_lt14 (by decide)) hj))
        (Ne.symm (by simp only [hc3,  u8_val,  ← hbj]; exact bucketInv_disjoint hb3 hb4 (by decide) 8 j (u_lt9 (by decide)) hj))
        (Ne.symm (by simp only [hc4a, u4_val,  ← hbj]; exact bucketInv_distinct hb4 4 j (u_lt6 (by decide)) hj (by omega)))
        (Ne.symm (by simp only [hc4b, u5_val,  ← hbj]; exact bucketInv_distinct hb4 5 j (u_lt6 (by decide)) hj (by omega)))]
      have hd := hys5_done j (by rw [hs3_len, u4_val]; exact hj4)
      have hr4c := hys4_rest c hc (fun i hi => by simp only [hs2, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb3 hb4 (by decide) i j (u_lt9 (by rw [hs2_len, u8_val] at hi; omega)) hj)
      have hr3c := hys3_rest c hc (fun i hi => by simp only [hs1, List.getElem_take, ← hbj]; exact bucketInv_disjoint hb2 hb4 (by decide) i j (u_lt12 (by rw [hs1_len, u12_val] at hi; omega)) hj)
      have hr2c := hys2_rest c hc (fun i hi => by simp only [hs,  List.getElem_take, ← hbj]; exact bucketInv_disjoint hb1 hb4 (by decide) i j (u_lt14 (by rw [hs_len, u12_val] at hi; omega)) hj)
      simp only [hs3, List.getElem_take, hbj, hr4c, hr3c, hr2c, hys1 c hc, u0_val, u4_val] at hd; exact hd
    · have hj_cases : j = 4 ∨ j = 5 := by rw [u6_val] at hj; omega
      rcases hj_cases with rfl | rfl
      · have hceq : c = c4a.val := by simp only [hc4a, u4_val, hbj]
        subst hceq
        simp only [hys18, hys17, Array.set_val_eq, u0_val, List.getElem_set_ne (Ne.symm hne_4a_4b), List.getElem_set_self, hr3_0]
      · have hceq : c = c4b.val := by simp only [hc4b, u5_val, hbj]
        subst hceq
        simp only [hys18, Array.set_val_eq, u1_val, List.getElem_set_self, hr3_1]

/-- Unified soundness of `core.wots_verify_pk` for BOTH scalar (`use_x4 = false`) AND
    4-way SIMD + zero-scalar tail-packing (`use_x4 = true`)! -/
theorem wots_verify_pk_spec {B : Type _} (O : SpecOracle)
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (p : Bytes32) (d16 : Bytes16) (wsig : Slice Std.U8) (l : Std.Usize) (pos : Std.U64)
    (hwsig : wsig.val.length = 1024) (hl : l.val < 4) (hpos : pos.val < 2 ^ 40) :
    core.wots_verify_pk inst p d16 wsig l pos
    ⦃ pk => pk = specWotsVerifyPk O p d16 wsig.val l.val pos.val ⦄ := by
  cases use_x4
  · exact wots_verify_pk_scalar_spec O inst hB p d16 wsig l pos hwsig hl hpos
  · exact wots_verify_pk_simd_spec O inst hB p d16 wsig l pos hwsig hl hpos

/-! ## Section 3: Shape Unpacking, Hypertree (`loop1`/`loop3`) & FORS (`loop0`/`loop2`) -/

/-- Well-formedness invariants guaranteed by `Shape::validate_raw` / `Obj_validate_shape4` (26-bit `rev 2026-12-23`). -/
def ValidShape (s : shape.Shape) : Prop :=
  1 ≤ s.d.val ∧ s.d.val ≤ 4 ∧
  8 ≤ s.h_total.val ∧ s.h_total.val ≤ 40 ∧
  (∀ l (hl : l < 4),
    let hlv := (s.heights.val[l]'(by simp [s.heights.property]; exact hl)).val
    if l < s.d.val then 1 ≤ hlv ∧ hlv ≤ 40 else hlv = 0) ∧
  s.h_total.val =
    (s.heights.val[0]'(by simp [s.heights.property])).val +
    (s.heights.val[1]'(by simp [s.heights.property])).val +
    (s.heights.val[2]'(by simp [s.heights.property])).val +
    (s.heights.val[3]'(by simp [s.heights.property])).val

private theorem from_le_bytes_u32_eq_shape4Val (b4 : Array Std.U8 4#usize) :
    (core.num.U32.from_le_bytes b4).val = shape4Val b4 := by
  have hbv : (core.num.U32.from_le_bytes b4).bv =
      (BitVec.fromLEBytes (b4.val.map U8.bv)).cast (by simp [b4.property]) := rfl
  have hval : (core.num.U32.from_le_bytes b4).val = (BitVec.fromLEBytes (b4.val.map U8.bv)).toNat := by
    change (core.num.U32.from_le_bytes b4).bv.toNat = _; rw [hbv, BitVec.toNat_cast]
  rw [hval]
  have h4 : ∀ (l : List Std.U8) (hl : l.length = 4),
      (BitVec.fromLEBytes (l.map U8.bv)).toNat =
        l[0].val + l[1].val * 256 + l[2].val * 65536 + l[3].val * 16777216 := by
    intro l hl
    match l, hl with
    | [x0, x1, x2, x3], _ =>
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
    have hf3 : (BitVec.fromLEBytes [x0.bv, x1.bv, x2.bv, x3.bv]).toNat =
        x0.bv.toNat + (BitVec.fromLEBytes [x1.bv, x2.bv, x3.bv]).toNat * 256 :=
      hstep 3 x0.bv (BitVec.fromLEBytes [x1.bv, x2.bv, x3.bv])
    have hf2 : (BitVec.fromLEBytes [x1.bv, x2.bv, x3.bv]).toNat =
        x1.bv.toNat + (BitVec.fromLEBytes [x2.bv, x3.bv]).toNat * 256 :=
      hstep 2 x1.bv (BitVec.fromLEBytes [x2.bv, x3.bv])
    have hf1 : (BitVec.fromLEBytes [x2.bv, x3.bv]).toNat =
        x2.bv.toNat + (BitVec.fromLEBytes [x3.bv]).toNat * 256 :=
      hstep 1 x2.bv (BitVec.fromLEBytes [x3.bv])
    have hf0 : (BitVec.fromLEBytes [x3.bv]).toNat = x3.bv.toNat + (0#0 : BitVec 0).toNat * 256 :=
      hstep 0 x3.bv (0#0)
    change (BitVec.fromLEBytes [x0.bv, x1.bv, x2.bv, x3.bv]).toNat = _
    rw [hf3, hf2, hf1, hf0]
    have hz : (0#0 : BitVec 0).toNat = 0 := rfl
    have e0 : x0.val = x0.bv.toNat := rfl
    have e1 : x1.val = x1.bv.toNat := rfl
    have e2 : x2.val = x2.bv.toNat := rfl
    have e3 : x3.val = x3.bv.toNat := rfl
    simp only [hz, List.getElem_cons_zero, List.getElem_cons_succ, e0, e1, e2, e3]; omega
  rw [h4 b4.val b4.property]; unfold shape4Val; omega

private theorem shape4Word_eq_from_le_bytes (b4 : Array Std.U8 4#usize) :
    BlincsAccordBridge.shape4Word (array4ToU8List b4) = (core.num.U32.from_le_bytes b4).val := by
  rw [from_le_bytes_u32_eq_shape4Val]
  unfold BlincsAccordBridge.shape4Word array4ToU8List Accord.getU8 shape4Val
  have hto : ∀ u : Std.U8, (UInt8.ofNat u.val).toNat = u.val := fun u => Nat.mod_eq_of_lt u.hBounds
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hto]; omega

/-- Self-contained Two-Layer Rust ↔ Ode ELF64 `.accord` equivalence for `Shape::validate_raw`. -/
theorem verify_validate_shape4_iff (b4 : Array Std.U8 4#usize) :
    shape.Shape.validate_raw b4 ⦃ r =>
      (r = true ↔ Accord.Obj_validate_shape4.f0 (array4ToU8List b4) = (1 : UInt64)) ∧
      (r = true ↔ BlincsAccordBridge.NormativeShape4Valid (array4ToU8List b4)) ⦄ := by
  have hode := BlincsAccordBridge.accord_validate_shape4_iff (array4ToU8List b4)
  have hword := shape4Word_eq_from_le_bytes b4
  set v : Std.U32 := core.num.U32.from_le_bytes b4
  have hv_lt : v.val < 2 ^ 32 := v.hBounds
  set Pnorm : Prop :=
    v.val / 2 ^ 26 = 0 ∧
    (let d := v.val % 4 + 1
     let h0 := (v.val / 2 ^ 2) % 64; let h1 := (v.val / 2 ^ 8) % 64
     let h2 := (v.val / 2 ^ 14) % 64; let h3 := (v.val / 2 ^ 20) % 64
     (1 ≤ h0 ∧ h0 ≤ 40) ∧
     (if 1 < d then 1 ≤ h1 ∧ h1 ≤ 40 else h1 = 0) ∧
     (if 2 < d then 1 ≤ h2 ∧ h2 ≤ 40 else h2 = 0) ∧
     (if 3 < d then 1 ≤ h3 ∧ h3 ≤ 40 else h3 = 0) ∧
     8 ≤ h0 + h1 + h2 + h3 ∧ h0 + h1 + h2 + h3 ≤ 40)
  have hnorm_iff : BlincsAccordBridge.NormativeShape4Valid (array4ToU8List b4) ↔ Pnorm := by
    unfold BlincsAccordBridge.NormativeShape4Valid; rw [hword]; dsimp only [Pnorm]
    have hse : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) → ∀ (A B : Prop), (if P then A else B) ↔ (if Q then A else B) := by
      intro P Q _ _ h A B; by_cases hP : P
      · simp [hP, h.mp hP]
      · have hQ : ¬ Q := fun hq => hP (h.mpr hq); simp [hP, hQ]
    simp only [show 2 ^ 2 = 4 by decide, show 2 ^ 8 = 256 by decide, show 2 ^ 14 = 16384 by decide,
               show 2 ^ 20 = 1048576 by decide]
    constructor
    · rintro ⟨p0, p2, p3, p4, p5, ⟨p6a, p6b⟩⟩
      exact ⟨p0, p2, (hse _ _ (by omega) _ _).mp p3, (hse _ _ (by omega) _ _).mp p4,
             (hse _ _ (by omega) _ _).mp p5, p6a, p6b⟩
    · rintro ⟨p0, p2, p3, p4, p5, p6a, p6b⟩
      exact ⟨p0, p2, (hse _ _ (by omega) _ _).mpr p3, (hse _ _ (by omega) _ _).mpr p4,
             (hse _ _ (by omega) _ _).mpr p5, ⟨p6a, p6b⟩⟩
  have hmain : shape.Shape.validate_raw b4 ⦃ r => r = true ↔ Pnorm ⦄ := by
    unfold shape.Shape.validate_raw
    step with core.num.U32.from_le_bytes.step_spec as ⟨v0, hv0⟩
    have hv_eq : v0 = v := UScalar.eq_of_val_eq (by change v0.bv.toNat = v.bv.toNat; rw [hv0]; rfl)
    subst hv_eq
    have hfalse : ¬ Pnorm → (ok false : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun hP =>
      wp_ok false _ ⟨fun h => Bool.noConfusion h, fun hp => absurd hp hP⟩
    have htrue : Pnorm → (ok true : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun hP =>
      wp_ok true _ ⟨fun _ => hP, fun _ => rfl⟩
    step
    have hi_val : i.val = v.val / 2 ^ 26 := by rw [i_post, Nat.shiftRight_eq_div_pow]
    by_cases htop : i ≠ 0#u32
    · have hc : (i != 0#u32) = true := by simp [htop]
      simp only [hc, ↓reduceIte]; apply hfalse; intro h; apply htop; have : i.val = 0 := by rw [hi_val]; exact h.1
      scalar_tac
    · have h0 : i = 0#u32 := Classical.not_not.mp htop
      have hc : (i != 0#u32) = false := by rw [h0]; rfl
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hv26 : v.val / 2 ^ 26 = 0 := by rw [← hi_val, h0]; rfl
      step; step; step; step; step; step; step; step; step; step; step; step; step; step; step
      have hd_val : d.val = v.val % 4 + 1 := by
        have h1 : i1.val = v.val % 4 := by rw [i1_post]; change (v.val &&& (2 ^ 2 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
        scalar_tac
      have hh0 : h0.val = (v.val / 2 ^ 2) % 64 := by
        have hs : i3.val = v.val / 2 ^ 2 := by rw [i3_post, Nat.shiftRight_eq_div_pow]
        have hm : i4.val = i3.val % 64 := by rw [i4_post]; change (i3.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
        scalar_tac
      have hh1 : h1.val = (v.val / 2 ^ 8) % 64 := by
        have hs : i5.val = v.val / 2 ^ 8 := by rw [i5_post, Nat.shiftRight_eq_div_pow]
        have hm : i6.val = i5.val % 64 := by rw [i6_post]; change (i5.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
        scalar_tac
      have hh2 : h2.val = (v.val / 2 ^ 14) % 64 := by
        have hs : i7.val = v.val / 2 ^ 14 := by rw [i7_post, Nat.shiftRight_eq_div_pow]
        have hm : i8.val = i7.val % 64 := by rw [i8_post]; change (i7.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
        scalar_tac
      have hh3 : h3.val = (v.val / 2 ^ 20) % 64 := by
        have hs : i9.val = v.val / 2 ^ 20 := by rw [i9_post, Nat.shiftRight_eq_div_pow]
        have hm : i10.val = i9.val % 64 := by rw [i10_post]; change (i9.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
        scalar_tac
      have htail : ∀ (ph0 : 1 ≤ h0.val ∧ h0.val ≤ 40)
          (ph1 : if 1 < d.val then 1 ≤ h1.val ∧ h1.val ≤ 40 else h1.val = 0)
          (ph2 : if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0)
          (ph3 : if 3 < d.val then 1 ≤ h3.val ∧ h3.val ≤ 40 else h3.val = 0),
          (do let i11 ← h0 + h1; let i12 ← i11 + h2; let big_h ← i12 + h3
              if big_h >= 8#usize then ok (big_h <= 40#usize) else ok false) ⦃ r => r = true ↔ Pnorm ⦄ := by
        intro ph0 ph1 ph2 ph3
        have hb1 : h1.val ≤ 40 := by split at ph1 <;> omega
        have hb2 : h2.val ≤ 40 := by split at ph2 <;> omega
        have hb3 : h3.val ≤ 40 := by split at ph3 <;> omega
        step; step; step
        have hbh : big_h.val = h0.val + h1.val + h2.val + h3.val := by omega
        by_cases c1 : big_h >= 8#usize
        · simp only [c1, ↓reduceIte]; have hc1 : 8 ≤ big_h.val := c1
          by_cases c2 : big_h <= 40#usize
          · simp only [c2, decide_true]; apply htrue
            have hc2 : big_h.val ≤ 40 := c2
            refine ⟨hv26, ?_⟩; dsimp only; rw [← hd_val, ← hh0, ← hh1, ← hh2, ← hh3]
            exact ⟨ph0, ph1, ph2, ph3, by omega, by omega⟩
          · simp only [c2, decide_false]; apply hfalse; intro hP
            have hc2 : 40 < big_h.val := Nat.lt_of_not_le c2
            have := hP.2.2.2.2.2.2; omega
        · simp only [c1, ↓reduceIte]; apply hfalse; intro hP
          have hc1 : big_h.val < 8 := Nat.lt_of_not_le c1
          have := hP.2.2.2.2.2.1; omega
      by_cases g0a : h0 < 1#usize
      · simp only [g0a, ↓reduceIte]; apply hfalse; intro hP; have : h0.val < 1 := g0a; have := hP.2.1; omega
      simp only [g0a, ↓reduceIte]
      by_cases g0b : h0 > 40#usize
      · simp only [g0b, ↓reduceIte]; apply hfalse; intro hP; have : 40 < h0.val := g0b; have := hP.2.1; omega
      simp only [g0b, ↓reduceIte]
      have ph0 : 1 ≤ h0.val ∧ h0.val ≤ 40 := ⟨Nat.le_of_not_lt g0a, Nat.le_of_not_lt g0b⟩
      have h1_bad : (¬ if 1 < d.val then 1 ≤ h1.val ∧ h1.val ≤ 40 else h1.val = 0) → (ok false : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun h => by
        apply hfalse; intro hP; apply h; rw [hd_val, hh1]; exact hP.2.2.1
      have h2_bad : (¬ if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0) → (ok false : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun h => by
        apply hfalse; intro hP; apply h; rw [hd_val, hh2]; exact hP.2.2.2.1
      have h3_bad : (¬ if 3 < d.val then 1 ≤ h3.val ∧ h3.val ≤ 40 else h3.val = 0) → (ok false : Result Bool) ⦃ r => r = true ↔ Pnorm ⦄ := fun h => by
        apply hfalse; intro hP; apply h; rw [hd_val, hh3]; exact hP.2.2.2.2.1
      by_cases g1 : 1#usize < d
      · simp only [g1, ↓reduceIte]; have hg1d : 1 < d.val := g1
        by_cases g1a : h1 < 1#usize
        · simp only [g1a, ↓reduceIte]; exact h1_bad (by have : h1.val < 1 := g1a; simp only [hg1d, ↓reduceIte]; omega)
        simp only [g1a, ↓reduceIte]
        by_cases g1b : h1 > 40#usize
        · simp only [g1b, ↓reduceIte]; exact h1_bad (by have : 40 < h1.val := g1b; simp only [hg1d, ↓reduceIte]; omega)
        simp only [g1b, ↓reduceIte]
        have ph1 : if 1 < d.val then 1 ≤ h1.val ∧ h1.val ≤ 40 else h1.val = 0 := by simp only [hg1d, ↓reduceIte]; exact ⟨Nat.le_of_not_lt g1a, Nat.le_of_not_lt g1b⟩
        by_cases g2 : 2#usize < d
        · simp only [g2, ↓reduceIte]; have hg2d : 2 < d.val := g2
          by_cases g2a : h2 < 1#usize
          · simp only [g2a, ↓reduceIte]; exact h2_bad (by have : h2.val < 1 := g2a; simp only [hg2d, ↓reduceIte]; omega)
          simp only [g2a, ↓reduceIte]
          by_cases g2b : h2 > 40#usize
          · simp only [g2b, ↓reduceIte]; exact h2_bad (by have : 40 < h2.val := g2b; simp only [hg2d, ↓reduceIte]; omega)
          simp only [g2b, ↓reduceIte]
          have ph2 : if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0 := by simp only [hg2d, ↓reduceIte]; exact ⟨Nat.le_of_not_lt g2a, Nat.le_of_not_lt g2b⟩
          by_cases g3 : 3#usize < d
          · simp only [g3, ↓reduceIte]; have hg3d : 3 < d.val := g3
            by_cases g3a : h3 < 1#usize
            · simp only [g3a, ↓reduceIte]; exact h3_bad (by have : h3.val < 1 := g3a; simp only [hg3d, ↓reduceIte]; omega)
            simp only [g3a, ↓reduceIte]
            by_cases g3b : h3 > 40#usize
            · simp only [g3b, ↓reduceIte]; exact h3_bad (by have : 40 < h3.val := g3b; simp only [hg3d, ↓reduceIte]; omega)
            simp only [g3b, ↓reduceIte]
            exact htail ph0 ph1 ph2 (by simp only [hg3d, ↓reduceIte]; exact ⟨Nat.le_of_not_lt g3a, Nat.le_of_not_lt g3b⟩)
          · simp only [g3, ↓reduceIte]; have hg3d : ¬ (3 < d.val) := g3
            by_cases g3z : h3 ≠ 0#usize
            · have hc : (h3 != 0#usize) = true := by simp [g3z]
              simp only [hc, ↓reduceIte]; exact h3_bad (by simp only [hg3d, ↓reduceIte]; intro hz; apply g3z; exact UScalar.eq_of_val_eq hz)
            have h3eq : h3 = 0#usize := Classical.not_not.mp g3z; have hc : (h3 != 0#usize) = false := by rw [h3eq]; rfl
            simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact htail ph0 ph1 ph2 (by simp only [hg3d, ↓reduceIte]; rw [h3eq]; rfl)
        · simp only [g2, ↓reduceIte]; have hg2d : ¬ (2 < d.val) := g2; have hg3d : ¬ (3 < d.val) := by omega
          by_cases g2z : h2 ≠ 0#usize
          · have hc : (h2 != 0#usize) = true := by simp [g2z]
            simp only [hc, ↓reduceIte]; exact h2_bad (by simp only [hg2d, ↓reduceIte]; intro hz; apply g2z; exact UScalar.eq_of_val_eq hz)
          have h2eq : h2 = 0#usize := Classical.not_not.mp g2z; have hc2 : (h2 != 0#usize) = false := by rw [h2eq]; rfl
          simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          have ph2 : if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0 := by simp only [hg2d, ↓reduceIte]; rw [h2eq]; rfl
          have hg3 : ¬ (3#usize < d) := hg3d; simp only [hg3, ↓reduceIte]
          by_cases g3z : h3 ≠ 0#usize
          · have hc : (h3 != 0#usize) = true := by simp [g3z]
            simp only [hc, ↓reduceIte]; exact h3_bad (by simp only [hg3d, ↓reduceIte]; intro hz; apply g3z; exact UScalar.eq_of_val_eq hz)
          have h3eq : h3 = 0#usize := Classical.not_not.mp g3z; have hc3 : (h3 != 0#usize) = false := by rw [h3eq]; rfl
          simp only [hc3, Bool.false_eq_true, ↓reduceIte]; exact htail ph0 ph1 ph2 (by simp only [hg3d, ↓reduceIte]; rw [h3eq]; rfl)
      · simp only [g1, ↓reduceIte]
        have hg1d : ¬ (1 < d.val) := g1
        have hg2d : ¬ (2 < d.val) := by omega
        have hg3d : ¬ (3 < d.val) := by omega
        by_cases g1z : h1 ≠ 0#usize
        · have hc : (h1 != 0#usize) = true := by simp [g1z]
          simp only [hc, ↓reduceIte]; exact h1_bad (by simp only [hg1d, ↓reduceIte]; intro hz; apply g1z; exact UScalar.eq_of_val_eq hz)
        have h1eq : h1 = 0#usize := Classical.not_not.mp g1z; have hc1 : (h1 != 0#usize) = false := by rw [h1eq]; rfl
        simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        have ph1 : if 1 < d.val then 1 ≤ h1.val ∧ h1.val ≤ 40 else h1.val = 0 := by simp only [hg1d, ↓reduceIte]; rw [h1eq]; rfl
        have hg2 : ¬ (2#usize < d) := hg2d; have hg3 : ¬ (3#usize < d) := hg3d; simp only [hg2, ↓reduceIte]
        by_cases g2z : h2 ≠ 0#usize
        · have hc : (h2 != 0#usize) = true := by simp [g2z]
          simp only [hc, ↓reduceIte]; exact h2_bad (by simp only [hg2d, ↓reduceIte]; intro hz; apply g2z; exact UScalar.eq_of_val_eq hz)
        have h2eq : h2 = 0#usize := Classical.not_not.mp g2z; have hc2 : (h2 != 0#usize) = false := by rw [h2eq]; rfl
        simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        have ph2 : if 2 < d.val then 1 ≤ h2.val ∧ h2.val ≤ 40 else h2.val = 0 := by simp only [hg2d, ↓reduceIte]; rw [h2eq]; rfl
        simp only [hg3, ↓reduceIte]
        by_cases g3z : h3 ≠ 0#usize
        · have hc : (h3 != 0#usize) = true := by simp [g3z]
          simp only [hc, ↓reduceIte]; exact h3_bad (by simp only [hg3d, ↓reduceIte]; intro hz; apply g3z; exact UScalar.eq_of_val_eq hz)
        have h3eq : h3 = 0#usize := Classical.not_not.mp g3z; have hc3 : (h3 != 0#usize) = false := by rw [h3eq]; rfl
        simp only [hc3, Bool.false_eq_true, ↓reduceIte]; exact htail ph0 ph1 ph2 (by simp only [hg3d, ↓reduceIte]; rw [h3eq]; rfl)
  step with hmain as ⟨r, hr⟩
  have hr' : r = true ↔ Pnorm := by
    rw [hr]; dsimp only [Pnorm]; constructor
    · rintro ⟨a0, a2, a3, a4, a5, a6, a7, a8⟩; exact ⟨a0, ⟨a2, a3⟩, a4, a5, a6, a7, a8⟩
    · rintro ⟨a0, ⟨a2, a3⟩, a4, a5, a6, a7, a8⟩; exact ⟨a0, a2, a3, a4, a5, a6, a7, a8⟩
  have hnorm : r = true ↔ BlincsAccordBridge.NormativeShape4Valid (array4ToU8List b4) := hr'.trans hnorm_iff.symm
  exact ⟨hnorm.trans hode.symm, hnorm⟩

/-- Complete soundness of `shape.Shape.unpack_bytes` composed with `Obj_validate_shape4`. -/
theorem verify_unpack_bytes_spec (b4 : Array Std.U8 4#usize) :
    shape.Shape.unpack_bytes b4 ⦃ res =>
      if Accord.Obj_validate_shape4.f0 (array4ToU8List b4) = (1 : UInt64) then
        res = core.result.Result.Ok (unpackShapePure b4) ∧ ValidShape (unpackShapePure b4)
      else
        res = core.result.Result.Err Error.InvalidShape ⦄ := by
  unfold shape.Shape.unpack_bytes
  refine Std.WP.spec_bind (verify_validate_shape4_iff b4) ?_
  rintro b ⟨hode, hnorm⟩
  by_cases hvalid : Accord.Obj_validate_shape4.f0 (array4ToU8List b4) = (1 : UInt64)
  · have hb : b = true := hode.mpr hvalid
    have hn : BlincsAccordBridge.NormativeShape4Valid (array4ToU8List b4) := hnorm.mp hb
    subst hb; simp only [hvalid, ↓reduceIte]
    step with core.num.U32.from_le_bytes.step_spec as ⟨v, hv⟩
    have hv_val : v.val = shape4Val b4 := by
      have : v = core.num.U32.from_le_bytes b4 := UScalar.eq_of_val_eq (by
        change v.bv.toNat = (core.num.U32.from_le_bytes b4).bv.toNat; rw [hv]; rfl)
      rw [this]; exact from_le_bytes_u32_eq_shape4Val b4
    step; step; step; step; step; step; step; step; step; step; step; step; step; step; step
    step; step; step; step; step; step; step; step; step; step; step
    have hd_eq : d.val = shape4Val b4 % 4 + 1 := by
      have h0 : i.val = v.val % 4 := by rw [i_post]; change (v.val &&& (2 ^ 2 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
      scalar_tac
    have hh0_eq : i4.val = (shape4Val b4 / 4) % 64 := by
      have h2 : i2.val = v.val / 4 := by rw [i2_post, Nat.shiftRight_eq_div_pow]
      have h3 : i3.val = i2.val % 64 := by rw [i3_post]; change (i2.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
      scalar_tac
    have hh1_eq : i7.val = (shape4Val b4 / 256) % 64 := by
      have h5 : i5.val = v.val / 256 := by rw [i5_post, Nat.shiftRight_eq_div_pow]
      have h6 : i6.val = i5.val % 64 := by rw [i6_post]; change (i5.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
      scalar_tac
    have hh2_eq : i10.val = (shape4Val b4 / 16384) % 64 := by
      have h8 : i8.val = v.val / 16384 := by rw [i8_post, Nat.shiftRight_eq_div_pow]
      have h9 : i9.val = i8.val % 64 := by rw [i9_post]; change (i8.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
      scalar_tac
    have hh3_eq : i13.val = (shape4Val b4 / 1048576) % 64 := by
      have h11 : i11.val = v.val / 1048576 := by rw [i11_post, Nat.shiftRight_eq_div_pow]
      have h12 : i12.val = i11.val % 64 := by rw [i12_post]; change (i11.val &&& (2 ^ 6 - 1)) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
      scalar_tac
    have hhtot_eq : h_total.val = i4.val + i7.val + i10.val + i13.val := by
      have h14 : i14 = i4 := by rw [i14_post]; rfl
      have h16 : i16 = i7 := by rw [i16_post]; rfl
      have h19 : i19 = i10 := by rw [i19_post]; rfl
      have h22 : i22 = i13 := by rw [i22_post]; rfl
      rw [h14] at i15_post; rw [h16] at i17_post; rw [h19] at i20_post; rw [h22] at i23_post
      scalar_tac
    have hs_eq : ({ d, heights := Array.make 4#usize [i4, i7, i10, i13], h_total } : shape.Shape) = unpackShapePure b4 := by
      unfold unpackShapePure
      congr 1
      · exact UScalar.eq_of_val_eq (by rw [hd_eq]; rfl)
      · rw [Array.eq_iff]; simp only [Array.make_val, List.cons.injEq, and_true]
        refine ⟨UScalar.eq_of_val_eq (by rw [hh0_eq]; rfl),
                UScalar.eq_of_val_eq (by rw [hh1_eq]; rfl),
                UScalar.eq_of_val_eq (by rw [hh2_eq]; rfl),
                UScalar.eq_of_val_eq (by rw [hh3_eq]; rfl)⟩
      · exact UScalar.eq_of_val_eq (by rw [hhtot_eq, hh0_eq, hh1_eq, hh2_eq, hh3_eq]; rfl)
    refine ⟨congrArg core.result.Result.Ok hs_eq, ?_⟩
    rw [← hs_eq]
    unfold BlincsAccordBridge.NormativeShape4Valid BlincsAccordBridge.shape4Word at hn
    have hsw : (Accord.getU8 (array4ToU8List b4) 0).toNat + (Accord.getU8 (array4ToU8List b4) 1).toNat * 256 +
               (Accord.getU8 (array4ToU8List b4) 2).toNat * 65536 + (Accord.getU8 (array4ToU8List b4) 3).toNat * 16777216 =
               shape4Val b4 := by
      unfold array4ToU8List Accord.getU8 shape4Val
      have hto : ∀ u : Std.U8, (UInt8.ofNat u.val).toNat = u.val := fun u => Nat.mod_eq_of_lt u.hBounds
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hto]; omega
    rw [hsw] at hn
    dsimp only at hn
    rcases hn with ⟨_, ph0, ph1, ph2, ph3, ⟨pht1, pht2⟩⟩
    dsimp only [ValidShape]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · intro l hl
      have h4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl
      · simp only [Array.make_val, List.getElem_cons_zero, show (0 : Nat) < d.val by omega, ↓reduceIte]; omega
      · simp only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
        by_cases h1d : 1 < d.val
        · have hge2 : shape4Val b4 % 4 + 1 ≥ 2 := by omega
          simp only [h1d, ↓reduceIte]; simp only [hge2, ↓reduceIte] at ph1; omega
        · have hlt2 : ¬ (shape4Val b4 % 4 + 1 ≥ 2) := by omega
          simp only [h1d, ↓reduceIte]; simp only [hlt2, ↓reduceIte] at ph1; omega
      · simp only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
        by_cases h2d : 2 < d.val
        · have hge3 : shape4Val b4 % 4 + 1 ≥ 3 := by omega
          simp only [h2d, ↓reduceIte]; simp only [hge3, ↓reduceIte] at ph2; omega
        · have hlt3 : ¬ (shape4Val b4 % 4 + 1 ≥ 3) := by omega
          simp only [h2d, ↓reduceIte]; simp only [hlt3, ↓reduceIte] at ph2; omega
      · simp only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero]
        by_cases h3d : 3 < d.val
        · have hge4 : shape4Val b4 % 4 + 1 ≥ 4 := by omega
          simp only [h3d, ↓reduceIte]; simp only [hge4, ↓reduceIte] at ph3; omega
        · have hlt4 : ¬ (shape4Val b4 % 4 + 1 ≥ 4) := by omega
          simp only [h3d, ↓reduceIte]; simp only [hlt4, ↓reduceIte] at ph3; omega
    · simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ]; exact hhtot_eq
  · have hb : b = false := by
      cases b
      · rfl
      · exact absurd (hode.mp rfl) hvalid
    subst hb; simp only [hvalid, ↓reduceIte]; exact wp_ok _ _ rfl

/-- Remaining hypertree signature bytes from layer `l` through `d - 1`. -/
def htRemBytes (heights : Array Std.U8 4#usize) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, l => 1024 + (heights.val[l]?.getD 0#u8).val * 16 + htRemBytes heights rem (l + 1)

private theorem htRemBytes_eq_total (s : shape.Shape) (hvs : ValidShape s) :
    htRemBytes s.heights s.d.val 0 = s.d.val * 1024 + s.h_total.val * 16 := by
  rcases hvs with ⟨hd1, hd4, _, _, hlay, hsum⟩
  have hget : ∀ k (hk : k < 4), (s.heights.val[k]?.getD 0#u8).val =
      (s.heights.val[k]'(by simp [s.heights.property]; exact hk)).val := by
    intro k hk; rw [List.getElem?_eq_getElem (by simp [s.heights.property]; exact hk)]; rfl
  have hd_cases : s.d.val = 1 ∨ s.d.val = 2 ∨ s.d.val = 3 ∨ s.d.val = 4 := by omega
  rcases hd_cases with h | h | h | h <;> rw [h] <;> simp only [htRemBytes, Nat.zero_add, Nat.reduceAdd]
  · have h1 := hlay 1 (by decide); have h2 := hlay 2 (by decide); have h3 := hlay 3 (by decide)
    simp only [h, show ¬ (1 < 1) by decide, show ¬ (2 < 1) by decide, show ¬ (3 < 1) by decide, ↓reduceIte] at h1 h2 h3
    rw [hget 0 (by decide)]; omega
  · have h2 := hlay 2 (by decide); have h3 := hlay 3 (by decide)
    simp only [h, show ¬ (2 < 2) by decide, show ¬ (3 < 2) by decide, ↓reduceIte] at h2 h3
    rw [hget 0 (by decide), hget 1 (by decide)]; omega
  · have h3 := hlay 3 (by decide)
    simp only [h, show ¬ (3 < 3) by decide, ↓reduceIte] at h3
    rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)]; omega
  · rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]; omega

/-- Complete soundness of the `d`-layer hypertree verification loop `core.verify_raw_with_loop1`. -/
theorem verify_raw_with_loop1_spec {B : Type _} (O : SpecOracle)
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (sig : Slice Std.U8) (s : shape.Shape) (p : Bytes32)
    (off0 : Std.Usize) (cur0 : Bytes16) (j_slot : Std.U64)
    (hvs : ValidShape s)
    (h64 : System.Platform.numBits = 64 ∨
      ∀ l (hl : l < 4), (s.heights.val[l]'(by simp [s.heights.property]; exact hl)).val ≤ 32)
    (hsig_len : off0.val + htRemBytes s.heights s.d.val 0 = sig.val.length)
    (hj : j_slot.val < 2 ^ 40) :
    core.verify_raw_with_loop1 inst { start := 0#usize, «end» := s.d } sig s.heights p off0 cur0 j_slot
    ⦃ root => root = specHtLayers O p s sig.val s.d.val 0 off0.val cur0 j_slot.val ⦄ := by
  unfold core.verify_raw_with_loop1
  set target := specHtLayers O p s sig.val s.d.val 0 off0.val cur0 j_slot.val
  have hsig_max : sig.val.length ≤ Usize.max := sig.property
  apply loop.spec_decr_nat
    (measure := fun st => s.d.val - st.1.start.val)
    (inv := fun st =>
      let (iter, off, cur, rem) := st
      iter.start.val ≤ s.d.val ∧ iter.«end» = s.d ∧
      off.val + htRemBytes s.heights (s.d.val - iter.start.val) iter.start.val = sig.val.length ∧
      rem.val < 2 ^ 40 ∧
      specHtLayers O p s sig.val (s.d.val - iter.start.val) iter.start.val off.val cur rem.val = target)
  · rintro ⟨iter, off, cur, rem⟩ ⟨hle, hend, hoff, hrem, hspec⟩
    unfold core.verify_raw_with_loop1.body
    by_cases hlt : iter.start.val < s.d.val
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; exact hlt
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      have hl4 : iter.start.val < 4 := by have := hvs.2.1; omega
      have hhl_bnd := hvs.2.2.2.2.1 iter.start.val hl4
      simp only [hlt, ↓reduceIte] at hhl_bnd
      step; step
      have hhl_val : hl.val = (s.heights.val[iter.start.val]'(by simp [s.heights.property]; exact hl4)).val := by
        rw [hl_post, UScalar.cast_val_eq, r_post]
        exact Nat.mod_eq_of_lt (lt_trans (s.heights.val[iter.start.val]'(by simp [s.heights.property]; exact hl4)).hBounds (lt_usize_pow (by decide)))
      have hhl_1 : 1 ≤ hl.val := by rw [hhl_val]; exact hhl_bnd.1
      have hhl_40 : hl.val ≤ 40 := by rw [hhl_val]; exact hhl_bnd.2
      step
      have hi1_val : i1.val = 2 ^ hl.val := by
        rw [i1_post, Nat.shiftLeft_eq, Nat.one_mul]
        have hlt64 : 2 ^ hl.val < U64.size :=
          lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (show hl.val < 64 by omega)) (by scalar_tac)
        exact Nat.mod_eq_of_lt hlt64
      have hi1_pos : 1 ≤ i1.val := by rw [hi1_val]; exact Nat.one_le_pow hl.val 2 (by decide)
      step
      have hi2_val : i2.val = 2 ^ hl.val - 1 := by scalar_tac
      step
      have hi3_val : i3.val = rem.val % 2 ^ hl.val := by
        rw [i3_post]; change rem.val &&& i2.val = _; rw [hi2_val, Nat.and_two_pow_sub_one_eq_mod]
      step
      have hleaf_lt_pow : rem.val % 2 ^ hl.val < 2 ^ hl.val := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hleaf_fit : i3.val < 2 ^ System.Platform.numBits := by
        rw [hi3_val]
        rcases h64 with h64' | h32
        · rw [h64']; exact lt_trans hleaf_lt_pow (Nat.pow_lt_pow_right (by decide) (by omega))
        · have hle32 : hl.val ≤ 32 := by rw [hhl_val]; exact h32 iter.start.val hl4
          have hge32 := usize_ge_32
          exact lt_of_lt_of_le hleaf_lt_pow (Nat.pow_le_pow_right (by decide) (by omega))
      have hleaf_val : leaf.val = rem.val % 2 ^ hl.val := by
        rw [leaf_post, UScalar.cast_val_eq]
        change i3.val % 2 ^ System.Platform.numBits = _
        rw [Nat.mod_eq_of_lt hleaf_fit, hi3_val]
      step
      have hti_val : tree_idx.val = rem.val / 2 ^ hl.val := by rw [tree_idx_post, Nat.shiftRight_eq_div_pow]
      have hti_lt : tree_idx.val < 2 ^ 40 := by
        rw [hti_val]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hrem
      step
      have hmul_lt : tree_idx.val * 2 ^ hl.val < 2 ^ 64 := by
        have hle_rem : tree_idx.val * 2 ^ hl.val ≤ rem.val := by
          rw [hti_val, Nat.mul_comm]; exact Nat.mul_div_le rem.val (2 ^ hl.val)
        exact lt_trans (lt_of_le_of_lt hle_rem hrem) (by decide)
      have hi4_val : i4.val = tree_idx.val * 2 ^ hl.val := by
        rw [i4_post, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le hmul_lt (by scalar_tac))
      step
      have hi5_val : i5.val = leaf.val := by
        rw [i5_post, UScalar.cast_val_eq]
        change leaf.val % 2 ^ 64 = leaf.val
        exact Nat.mod_eq_of_lt (by rw [hleaf_val]; exact lt_trans hleaf_lt_pow (Nat.pow_lt_pow_right (by decide) (by omega)))
      step
      have hpos_val : pos.val = rem.val := by
        rw [pos_post]; change i4.val ||| i5.val = _
        rw [hi4_val, hi5_val, hleaf_val, nat_lor_eq_add_of_pow _ _ hl.val hleaf_lt_pow, hti_val]
        rw [Nat.mul_comm]; exact Nat.div_add_mod rem.val (2 ^ hl.val)
      have hrem_unfold : s.d.val - iter.start.val = (s.d.val - (iter.start.val + 1)) + 1 := by omega
      have hget_l : (s.heights.val[iter.start.val]?.getD 0#u8).val = hl.val := by
        rw [List.getElem?_eq_getElem (by simp [s.heights.property]; exact hl4), Option.getD_some, hhl_val]
      rw [hrem_unfold, htRemBytes, hget_l] at hoff
      step; step
      have hwsig_len : wsig.val.length = 1024 := by simp [wsig_post, List.slice]; omega
      step with wots_verify_pk_spec O inst use_x4 hB p cur wsig iter.start pos hwsig_len hl4 (by rw [hpos_val]; exact hrem) as ⟨wpk, hwpk⟩
      step; step; step; step
      have hauth_len : auth.val.length = hl.val * 16 := by simp [auth_post, List.slice]; omega
      step with hB.ht_climb_verify_spec p hl wpk auth iter.start tree_idx leaf hhl_1 hhl_40 hauth_len as ⟨cur1, hcur1⟩
      refine ⟨by omega, by rw [hend1, hend], ?_, hti_lt, ?_, by omega⟩
      · rw [hst1]; omega
      · rw [hrem_unfold, specHtLayers] at hspec
        have hwsig_eq : wsig.val = (sig.val.drop off.val).take 1024 := by
          rw [wsig_post, List.slice, show i6.val - off.val = 1024 by omega]
        have hauth_eq : auth.val = (sig.val.drop (off.val + 1024)).take (hl.val * 16) := by
          rw [auth_post, List.slice, show i6.val = off.val + 1024 by omega,
              show i8.val - (off.val + 1024) = hl.val * 16 by omega]
        have hoff1_eq : off1.val = off.val + 1024 + hl.val * 16 := by omega
        rw [hst1, hoff1_eq, hcur1, hwpk, hwsig_eq, hauth_eq, hpos_val, hti_val, hleaf_val]
        simpa only [hget_l] using hspec
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; omega
      have heq : iter.start.val = s.d.val := by omega
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho; apply wp_ok
      rw [heq, Nat.sub_self, specHtLayers] at hspec; exact hspec
  · refine ⟨by scalar_tac, rfl, by simpa using hsig_len, hj, by simp [target]⟩

/-- Identical soundness for `core.verify_raw_with_loop3` (definitionally identical to `loop1`). -/
theorem verify_raw_with_loop3_spec {B : Type _} (O : SpecOracle)
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (sig : Slice Std.U8) (s : shape.Shape) (p : Bytes32)
    (off0 : Std.Usize) (cur0 : Bytes16) (j_slot : Std.U64)
    (hvs : ValidShape s)
    (h64 : System.Platform.numBits = 64 ∨
      ∀ l (hl : l < 4), (s.heights.val[l]'(by simp [s.heights.property]; exact hl)).val ≤ 32)
    (hsig_len : off0.val + htRemBytes s.heights s.d.val 0 = sig.val.length)
    (hj : j_slot.val < 2 ^ 40) :
    core.verify_raw_with_loop3 inst { start := 0#usize, «end» := s.d } sig s.heights p off0 cur0 j_slot
    ⦃ root => root = specHtLayers O p s sig.val s.d.val 0 off0.val cur0 j_slot.val ⦄ :=
  verify_raw_with_loop1_spec O inst use_x4 hB sig s p off0 cur0 j_slot hvs h64 hsig_len hj

private theorem try_from_shared_slice208_spec (s : Slice Std.U8) (hs : s.val.length = 208) :
    core.array.TryFromSharedArraySlice.try_from 208#usize s
    ⦃ r => ∃ arr : Array Std.U8 208#usize, r = core.result.Result.Ok arr ∧ arr.val = s.val ⦄ := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have h208 : s.len = 208#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, hs]; scalar_tac)
  simp only [h208, ↓reduceDIte]
  apply wp_ok; exact ⟨_, rfl, Array.from_val _ _⟩

/-- Complete soundness of the scalar 4-ary FORS verification loop `core.verify_raw_with_loop2`. -/
theorem verify_raw_with_loop2_spec {B : Type _} (O : SpecOracle)
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (sig : Slice Std.U8) (p : Bytes32)
    (fidx : Array Std.U16 16#usize) (j_slot : Std.U64) (tree_stride : Std.Usize)
    (hstride : tree_stride.val = 208)
    (hsig_ge : 32 + 3328 ≤ sig.val.length)
    (hfidx : ∀ ti (hti : ti < 16), (fidx.val[ti]'(by simp [fidx.property]; exact hti)).val < 256) :
    core.verify_raw_with_loop2 inst { start := 0#usize, «end» := 16#usize } sig p fidx j_slot
      32#usize tree_stride (Array.repeat 16#usize (Array.repeat 16#usize 0#u8))
    ⦃ res =>
      res.1.val = 32 + 3328 ∧
      ∀ ti (hti : ti < 16),
        res.2.val[ti]'(by simp [res.2.property]; exact hti) =
        specForsTree O p j_slot.val ti
          (fidx.val[ti]'(by simp [fidx.property]; exact hti)).val
          ((sig.val.drop (32 + ti * 208)).take 208) ⦄ := by
  unfold core.verify_raw_with_loop2
  have hsig_max : sig.val.length ≤ Usize.max := sig.property
  apply loop.spec_decr_nat
    (measure := fun st => 16 - st.1.start.val)
    (inv := fun st =>
      let (iter, off, roots) := st
      iter.start.val ≤ 16 ∧ iter.«end» = 16#usize ∧
      off.val = 32 + iter.start.val * 208 ∧
      ∀ ti (hti : ti < 16), ti < iter.start.val →
        roots.val[ti]'(by simp [roots.property]; exact hti) =
        specForsTree O p j_slot.val ti
          (fidx.val[ti]'(by simp [fidx.property]; exact hti)).val
          ((sig.val.drop (32 + ti * 208)).take 208))
  · rintro ⟨iter, off, roots⟩ ⟨hle, hend, hoff, hinv⟩
    unfold core.verify_raw_with_loop2.body
    by_cases hlt : iter.start.val < 16
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      have hoff_add : off.val + tree_stride.val ≤ sig.val.length := by omega
      step as ⟨off_end, hoff_end⟩
      step as ⟨s, s_post, _⟩
      have hs_len : s.val.length = 208 := by simp [s_post, List.slice]; omega
      step with try_from_shared_slice208_spec s hs_len as ⟨r, stree_arr, hr_ok, hstree_arr⟩
      rw [hr_ok]
      have hunwrap : core.result.Result.unwrap core.fmt.DebugTryFromSliceError (core.result.Result.Ok stree_arr) ⦃ v => v = stree_arr ⦄ := by
        unfold core.result.Result.unwrap; exact wp_ok _ _ rfl
      refine Std.WP.spec_bind hunwrap ?_
      rintro stree rfl
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post⟩
      have hi3_val : i3.val = (fidx.val[iter.start.val]'(by simp [fidx.property]; exact hlt)).val := by
        rw [i3_post, UScalar.cast_val_eq, i2_post]
        exact Nat.mod_eq_of_lt (lt_trans (fidx.val[iter.start.val]'(by simp [fidx.property]; exact hlt)).hBounds (lt_usize_pow (by decide)))
      step with hB.fors_tree_verify_spec p stree j_slot iter.start i3 hlt
        (by rw [hi3_val]; exact hfidx iter.start.val hlt) as ⟨rt, hrt⟩
      step
      refine ⟨by omega, by rw [hend1, hend], ?_, ?_, by omega⟩
      · rw [hst1]; omega
      · intro ti hti hti_lt
        simp only [a1_post, Array.set_val_eq]
        by_cases hteq : ti = iter.start.val
        · subst hteq
          have hstree_val : stree.val = (sig.val.drop (32 + iter.start.val * 208)).take 208 := by
            rw [hstree_arr, s_post, List.slice, hoff]
            have : off_end.val - (32 + iter.start.val * 208) = 208 := by omega
            rw [this]
          simp only [List.getElem_set_self, hrt, hi3_val, hstree_val]
        · simp only [List.getElem_set_ne (Ne.symm hteq)]; exact hinv ti hti (by omega)
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; scalar_tac
      have heq16 : iter.start.val = 16 := by omega
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho; apply wp_ok
      exact ⟨by rw [hoff, heq16], fun ti hti => hinv ti hti (by omega)⟩
  · exact ⟨by scalar_tac, rfl, by scalar_tac, fun _ _ h => by scalar_tac⟩

/-! ### Section 3c: 4-Way SIMD FORS Verification (`verify_raw_with_loop0`) -/

private theorem setSlice_zero64_pair (x y : List Std.U8) (hx : x.length = 16) (hy : y.length = 16) :
    ((List.replicate 64 0#u8).setSlice! 0 x).setSlice! 16 y = x ++ y ++ List.replicate 32 0#u8 := by
  rw [list_setSlice_zero _ _ (by simp [hx]), List.drop_replicate, hx]
  unfold List.setSlice!
  have hlen : (x ++ List.replicate (64 - 16) 0#u8).length = 64 := by simp [hx]
  rw [hy, hlen, show min 16 (64 - 16) = 16 by decide]
  dsimp only
  rw [List.take_append_of_le_length (by omega), show (16 : Nat) = x.length from hx.symm, List.take_length,
      show x.length = y.length by omega, List.take_length,
      List.drop_append, show y.length + y.length - x.length = 16 by omega,
      show List.drop (y.length + y.length) x = [] from List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_replicate, hy]

private theorem take16At_subslice (bytes : List Std.U8) (base off stride : Nat)
    (h1 : off + 16 ≤ stride) (h2 : base + stride ≤ bytes.length) :
    take16At ((bytes.drop base).take stride) off = take16At bytes (base + off) := by
  rw [Array.eq_iff, take16At_eq_of_slice _ _ (by simp; omega),
      take16At_eq_of_slice _ _ (by omega)]
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

/-- Inner 4-lane FORS leaf batch loader (`core.verify_raw_with_loop0_loop0`). -/
private theorem verify_fors_x4_leaves_spec
    (sig : Slice Std.U8) (fidx : Array Std.U16 16#usize)
    (j_slot : Std.U64) (tree_stride t0 : Std.Usize)
    (hj : j_slot.val < 2 ^ 40) (hstride : tree_stride.val = 208)
    (ht0 : t0.val + 4 ≤ 16)
    (hsig_ge : 32 + 3328 ≤ sig.val.length)
    (hfidx : ∀ ti (hti : ti < 16), (fidx.val[ti]'(by simp [fidx.property]; exact hti)).val < 256) :
    core.verify_raw_with_loop0_loop0 { start := 0#usize, «end» := 4#usize }
      sig fidx j_slot tree_stride t0
      (Array.repeat 4#usize (Array.repeat 64#usize 0#u8))
      (Array.repeat 4#usize 0#u64) (Array.repeat 4#usize 0#usize)
    ⦃ res =>
      let (blks, tw, idxs) := res
      ∀ j (hj4 : j < 4),
        let ti := t0.val + j
        let stree := (sig.val.drop (32 + ti * 208)).take 208
        let idx := (fidx.val[ti]'(by simp [fidx.property]; omega)).val
        blks.val[j]'(by simp [blks.property]; exact hj4) = mkPad16 (take16At stree 0) ∧
        tw.val[j]'(by simp [tw.property]; exact hj4) = tForsLeafPure j_slot.val ti idx ∧
        (idxs.val[j]'(by simp [idxs.property]; exact hj4)).val = idx ⦄ := by
  unfold core.verify_raw_with_loop0_loop0
  have hsig_max : sig.val.length ≤ Usize.max := sig.property
  apply loop.spec_decr_nat
    (measure := fun st => 4 - st.1.start.val)
    (inv := fun st =>
      let (iter, blks, tw, idxs) := st
      iter.start.val ≤ 4 ∧ iter.«end» = 4#usize ∧
      (∀ j (hj4 : j < 4), j < iter.start.val →
        let ti := t0.val + j
        let stree := (sig.val.drop (32 + ti * 208)).take 208
        let idx := (fidx.val[ti]'(by simp [fidx.property]; omega)).val
        blks.val[j]'(by simp [blks.property]; exact hj4) = mkPad16 (take16At stree 0) ∧
        tw.val[j]'(by simp [tw.property]; exact hj4) = tForsLeafPure j_slot.val ti idx ∧
        (idxs.val[j]'(by simp [idxs.property]; exact hj4)).val = idx) ∧
      (∀ j (hj4 : j < 4), iter.start.val ≤ j →
        blks.val[j]'(by simp [blks.property]; exact hj4) = zero64))
  · rintro ⟨iter, blks, tw, idxs⟩ ⟨hst, hend, hdone, hzero⟩
    unfold core.verify_raw_with_loop0_loop0.body
    by_cases hlt : iter.start.val < 4
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      step as ⟨ti, ti_post⟩; step; step
      step as ⟨a0, b0, ha0, hb0⟩
      step as ⟨s, b1, hs, hs_len, hb1⟩
      step; step; step
      step; step; step; step
      have hi3_val : i3.val = (fidx.val[ti.val]'(by simp [fidx.property]; omega)).val := by
        rw [i3_post, UScalar.cast_val_eq, i2_post]
        exact Nat.mod_eq_of_lt (lt_trans (fidx.val[ti.val]'(by simp [fidx.property]; omega)).hBounds (lt_usize_pow (by decide)))
      have hi4_eq : i4 = i3 := by simp [i4_post, idxs1_post, Array.set_val_eq]
      have hidx_lt : i4.val < 256 := by rw [hi4_eq, hi3_val]; exact hfidx ti.val (by omega)
      step with verify_t_fors_leaf_spec j_slot ti i4 hj (by omega) hidx_lt as ⟨tw_lane, htw_lane⟩
      step
      refine ⟨by omega, by rw [hend1, hend], ?_, ?_, by omega⟩
      · intro j hj4 hjlt
        by_cases hjeq : j = iter.start.val
        · subst hjeq
          have hblk_eq : b1 s2 = mkPad16 (take16At ((sig.val.drop (32 + (t0.val + iter.start.val) * 208)).take 208) 0) := by
            rw [take16At_subslice sig.val (32 + (t0.val + iter.start.val) * 208) 0 208 (by omega) (by omega),
                Nat.add_zero, Array.eq_iff, hb1, s2_post, s1_post, ha0, hzero iter.start.val hlt (le_refl _)]
            unfold zero64 mkPad16
            have hbase : base.val = 32 + (t0.val + iter.start.val) * 208 := by rw [base_post, i_post, ti_post, hstride]
            have hlen16 : (List.slice base.val i1.val sig.val).length = 16 := by simp [List.slice]; omega
            rw [list_setSlice_zero _ _ (by simp [Array.repeat_val, hlen16]), Array.repeat_val,
                List.drop_replicate, Array.make_val, take16At_eq_of_slice sig.val _ (by omega),
                hlen16, show (64#usize).val = 64 by scalar_tac, List.slice, hbase,
                show i1.val - (32 + (t0.val + iter.start.val) * 208) = 16 by omega]
          refine ⟨?_, ?_, ?_⟩
          · simp only [hb0, Array.set_val_eq, List.getElem_set_self, hblk_eq]
          · simp only [a1_post, Array.set_val_eq, List.getElem_set_self, htw_lane, ti_post, hi4_eq, hi3_val]
          · simp only [idxs1_post, Array.set_val_eq, List.getElem_set_self, hi3_val, ti_post]
        · have hjl : j < iter.start.val := by omega
          rcases hdone j hj4 hjl with ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [hb0, Array.set_val_eq, List.getElem_set_ne (Ne.symm hjeq), h1]
          · simp only [a1_post, Array.set_val_eq, List.getElem_set_ne (Ne.symm hjeq), h2]
          · simp only [idxs1_post, Array.set_val_eq, List.getElem_set_ne (Ne.symm hjeq), h3]
      · intro j hj4 hjge
        have hne : iter.start.val ≠ j := by omega
        simp only [hb0, Array.set_val_eq, List.getElem_set_ne hne]
        exact hzero j hj4 (by omega)
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho; apply wp_ok; exact fun j hj4 => hdone j hj4 (by omega)
  · exact ⟨by scalar_tac, rfl, fun _ _ h => by scalar_tac, fun j hj4 _ => repeat4_zero64_get j hj4⟩

private theorem list_setSlice_eq_concat (xs ys : List Std.U8) (off : Nat)
    (hxs : xs.length = 64) (hys : ys.length = 16) (hoff : off + 16 ≤ 64) :
    xs.setSlice! off ys = xs.take off ++ ys ++ xs.drop (off + 16) := by
  dsimp only [List.setSlice!]
  have hmin : min ys.length (xs.length - off) = 16 := by omega
  rw [hmin, show ys.take 16 = ys from List.take_of_length_le (by omega)]

private theorem list_setSlice_getElem_inside (xs ys : List Std.U8) (off i : Nat)
    (hxs : xs.length = 64) (hys : ys.length = 16) (hoff : off + 16 ≤ 64) (hi1 : off ≤ i) (hi2 : i < off + 16) :
    (xs.setSlice! off ys)[i]'(by simp [List.setSlice!, hxs, hys]; omega) = ys[i - off]'(by omega) := by
  have heq := list_setSlice_eq_concat xs ys off hxs hys hoff
  simp only [heq]
  have hlen_t : (xs.take off).length = off := by simp [hxs]; omega
  rw [List.getElem_append_left (by simp [hlen_t, hys]; omega),
      List.getElem_append_right (by omega)]
  congr 1; omega

private theorem list_setSlice_getElem_outside (xs ys : List Std.U8) (off i : Nat)
    (hxs : xs.length = 64) (hys : ys.length = 16) (hoff : off + 16 ≤ 64)
    (hi : i < 64) (hout : i < off ∨ off + 16 ≤ i) :
    (xs.setSlice! off ys)[i]'(by simp [List.setSlice!, hxs, hys]; omega) = xs[i]'(by omega) := by
  have heq := list_setSlice_eq_concat xs ys off hxs hys hoff
  simp only [heq]
  have hlen_t : (xs.take off).length = off := by simp [hxs]; omega
  rcases hout with hlt | hge
  · rw [List.getElem_append_left (by simp [hlen_t, hys]; omega),
        List.getElem_append_left (by omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp [hlen_t, hys]; omega),
        List.getElem_drop]
    congr 1; simp [hlen_t, hys]; omega

private theorem mkPad4_getElem (c0 c1 c2 c3 : Bytes16) (idx : Nat) (h : idx < 64) :
    (mkPad4 c0 c1 c2 c3).val[idx]'(by simp [mkPad4]; exact h) =
      if idx / 16 = 0 then c0.val[idx % 16]'(by simp [c0.property]; omega)
      else if idx / 16 = 1 then c1.val[idx % 16]'(by simp [c1.property]; omega)
      else if idx / 16 = 2 then c2.val[idx % 16]'(by simp [c2.property]; omega)
      else c3.val[idx % 16]'(by simp [c3.property]; omega) := by
  unfold mkPad4
  simp only [Array.make_val]
  have h0 : c0.val.length = 16 := by simp [c0.property]
  have h1 : c1.val.length = 16 := by simp [c1.property]
  have h2 : c2.val.length = 16 := by simp [c2.property]
  by_cases d0 : idx < 16
  · have : idx / 16 = 0 := by omega
    simp only [this, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h0, h1, h2]; omega),
        List.getElem_append_left (by simp [h0, h1]; omega),
        List.getElem_append_left (by omega)]
    congr 1; omega
  · by_cases d1 : idx < 32
    · have : idx / 16 = 1 := by omega
      simp only [this, show ¬ (1 = 0) by decide, ↓reduceIte]
      rw [List.getElem_append_left (by simp [h0, h1, h2]; omega),
          List.getElem_append_left (by simp [h0, h1]; omega),
          List.getElem_append_right (by omega)]
      congr 1; omega
    · by_cases d2 : idx < 48
      · have : idx / 16 = 2 := by omega
        simp only [this, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte]
        rw [List.getElem_append_left (by simp [h0, h1, h2]; omega),
            List.getElem_append_right (by simp [h0, h1]; omega)]
        congr 1; simp [h0, h1]; omega
      · have : idx / 16 = 3 := by omega
        simp only [this, show ¬ (3 = 0) by decide, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide, ↓reduceIte]
        rw [List.getElem_append_right (by simp [h0, h1, h2]; omega)]
        congr 1; simp [h0, h1, h2]; omega

/-- Innermost 4-child insertion loop (`core.verify_raw_with_loop0_loop1_loop0_loop0`):
    slots `cur[lane]` at child index `pos ∈ {0,1,2,3}` and the 3 ascending siblings from `sig[base..base+48)`
    into the remaining 3 positions of `pblks[lane]`, leaving all other lanes untouched! -/
private theorem verify_fors_x4_insert4_spec
    (sig : Slice Std.U8) (cur : Array Bytes16 4#usize) (pblks0 : Array Bytes64 4#usize)
    (lane base pos : Std.Usize)
    (hlane : lane.val < 4) (hpos : pos.val < 4) (hbase : base.val + 48 ≤ sig.val.length) :
    core.verify_raw_with_loop0_loop1_loop0_loop0 { start := 0#usize, «end» := 4#usize }
      sig cur pblks0 lane base pos 0#usize
    ⦃ pblks1 =>
      pblks1.val[lane.val]'(by simp [pblks1.property]; exact hlane) =
        mk4qChildBlk pos.val
          (cur.val[lane.val]'(by simp [cur.property]; exact hlane))
          (take16At sig.val base.val)
          (take16At sig.val (base.val + 16))
          (take16At sig.val (base.val + 32)) ∧
      ∀ j (hj4 : j < 4), j ≠ lane.val →
        pblks1.val[j]'(by simp [pblks1.property]; exact hj4) =
        pblks0.val[j]'(by simp [pblks0.property]; exact hj4) ⦄ := by
  unfold core.verify_raw_with_loop0_loop1_loop0_loop0
  have hsig_max : sig.val.length ≤ Usize.max := sig.property
  let slotVec : Nat → Bytes16 := fun c =>
    if c = pos.val then cur.val[lane.val]'(by simp [cur.property]; exact hlane)
    else take16At sig.val (base.val + (if c < pos.val then c else c - 1) * 16)
  apply loop.spec_decr_nat
    (measure := fun st => 4 - st.1.start.val)
    (inv := fun st =>
      let (iter, pblks, k) := st
      iter.start.val ≤ 4 ∧ iter.«end» = 4#usize ∧
      k.val = (if iter.start.val ≤ pos.val then iter.start.val else iter.start.val - 1) ∧
      (∀ c, c < iter.start.val → ∀ (hc4 : c < 4) b (hb : b < 16),
        (pblks.val[lane.val]'(by simp [pblks.property]; exact hlane)).val[c * 16 + b]'(by simp [(pblks.val[lane.val]'(by simp [pblks.property]; exact hlane)).property]; omega) =
        (slotVec c).val[b]'(by simp [(slotVec c).property]; exact hb)) ∧
      (∀ j (hj4 : j < 4), j ≠ lane.val →
        pblks.val[j]'(by simp [pblks.property]; exact hj4) =
        pblks0.val[j]'(by simp [pblks0.property]; exact hj4)))
  · rintro ⟨iter, pblks, k⟩ ⟨hst, hend, hk_val, hbytes, hother⟩
    unfold core.verify_raw_with_loop0_loop1_loop0_loop0.body
    by_cases hlt : iter.start.val < 4
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      by_cases hcp : iter.start = pos
      · simp only [hcp, ↓reduceIte]
        have hcpv : iter.start.val = pos.val := congrArg UScalar.val hcp
        step as ⟨a0, b0, ha0, hb0⟩; step; step; step
        step as ⟨s, b1, _, hs_len, hb1⟩; step; step
        step as ⟨s2, s2_post⟩
        · simp [hs_len, s1_post]; omega
        refine ⟨by omega, by rw [hend1, hend], ?_, ?_, ?_, by omega⟩
        · rw [hst1]; split <;> split at hk_val <;> omega
        · intro c hc hc4 b hb
          have hblk_val : ((b0 (b1 s2)).val[lane.val]'(by simp [(b0 (b1 s2)).property]; exact hlane)).val =
              (pblks.val[lane.val]'(by simp [pblks.property]; exact hlane)).val.setSlice! i.val (cur.val[lane.val]'(by simp [cur.property]; exact hlane)).val := by
            have hset_l : (b0 (b1 s2)).val[lane.val]'(by simp [(b0 (b1 s2)).property]; exact hlane) = b1 s2 := by
              simp [hb0, Array.set_val_eq]
            rw [hset_l, hb1, s2_post, s1_post, ha0, a1_post]; simp [Array.to_slice]
          simp only [hblk_val]
          have hcur_len : (cur.val[lane.val]'(by simp [cur.property]; exact hlane)).val.length = 16 := by simp
          have hpblk_len : (pblks.val[lane.val]'(by simp [pblks.property]; exact hlane)).val.length = 64 := by simp
          by_cases hceq : c = iter.start.val
          · subst hceq
            rw [list_setSlice_getElem_inside _ _ i.val (iter.start.val * 16 + b) hpblk_len hcur_len (by omega) (by omega) (by omega)]
            simp only [slotVec, hcpv, ↓reduceIte]
            congr 1; omega
          · rw [list_setSlice_getElem_outside _ _ i.val (c * 16 + b) hpblk_len hcur_len (by omega) (by omega) (by omega)]
            exact hbytes c (by omega) hc4 b hb
        · intro j hj4 hjne
          simp only [hb0, Array.set_val_eq, List.getElem_set_ne (Ne.symm hjne)]
          exact hother j hj4 hjne
      · simp only [hcp, ↓reduceIte]
        have hcpv : iter.start.val ≠ pos.val := fun h => hcp (UScalar.eq_of_val_eq h)
        have hk_lt3 : k.val < 3 := by split at hk_val <;> omega
        step as ⟨a0, b0, ha0, hb0⟩; step; step; step
        step as ⟨s, b1, _, hs_len, hb1⟩; step; step; step; step; step; step
        step as ⟨s2, s2_post⟩
        · simp [hs_len, s1_post, List.slice]; omega
        refine ⟨by omega, by rw [hend1, hend], ?_, ?_, ?_, by omega⟩
        · rw [hst1, i5_post]; split <;> split at hk_val <;> omega
        · intro c hc hc4 b hb
          have hblk_val : ((b0 (b1 s2)).val[lane.val]'(by simp [(b0 (b1 s2)).property]; exact hlane)).val =
              (pblks.val[lane.val]'(by simp [pblks.property]; exact hlane)).val.setSlice! i.val s1.val := by
            have hset_l : (b0 (b1 s2)).val[lane.val]'(by simp [(b0 (b1 s2)).property]; exact hlane) = b1 s2 := by
              simp [hb0, Array.set_val_eq]
            rw [hset_l, hb1, s2_post, ha0]
          have hs1_len : s1.val.length = 16 := by simp [s1_post, List.slice]; omega
          have hpblk_len : (pblks.val[lane.val]'(by simp [pblks.property]; exact hlane)).val.length = 64 := by simp
          simp only [hblk_val]
          by_cases hceq : c = iter.start.val
          · subst hceq
            rw [list_setSlice_getElem_inside _ _ i.val (iter.start.val * 16 + b) hpblk_len hs1_len (by omega) (by omega) (by omega)]
            have hk_eq : k.val = (if iter.start.val < pos.val then iter.start.val else iter.start.val - 1) := by
              split <;> split at hk_val <;> omega
            simp only [slotVec, hcpv, ↓reduceIte, ← hk_eq, s1_post, List.slice,
                       take16At_eq_of_slice sig.val (base.val + k.val * 16) (by omega),
                       List.getElem_take, List.getElem_drop]
            congr 1; omega
          · rw [list_setSlice_getElem_outside _ _ i.val (c * 16 + b) hpblk_len hs1_len (by omega) (by omega) (by omega)]
            exact hbytes c (by omega) hc4 b hb
        · intro j hj4 hjne
          simp only [hb0, Array.set_val_eq, List.getElem_set_ne (Ne.symm hjne)]
          exact hother j hj4 hjne
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; scalar_tac
      have heq4 : iter.start.val = 4 := by omega
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho; apply wp_ok
      refine ⟨?_, hother⟩
      rw [Array.eq_iff]
      apply List.ext_getElem (by simp)
      intro idx hidx1 _
      have hidx64 : idx < 64 := by simpa using hidx1
      have hc4 : idx / 16 < 4 := by omega
      have hb16 : idx % 16 < 16 := by omega
      have hbyt := hbytes (idx / 16) (by omega) hc4 (idx % 16) hb16
      have hdivmod : idx / 16 * 16 + idx % 16 = idx := by omega
      simp only [hdivmod] at hbyt
      rw [hbyt]
      have hp4 : pos.val = 0 ∨ pos.val = 1 ∨ pos.val = 2 ∨ pos.val = 3 := by omega
      have hd4 : idx / 16 = 0 ∨ idx / 16 = 1 ∨ idx / 16 = 2 ∨ idx / 16 = 3 := by omega
      rcases hp4 with hp | hp | hp | hp <;> rcases hd4 with hd | hd | hd | hd <;>
        simp [mk4qChildBlk, mkPad4_getElem _ _ _ _ idx hidx64, slotVec, hp, hd]
  · exact ⟨by scalar_tac, rfl, by simp [show (0#usize).val = 0 by scalar_tac], fun _ h => by scalar_tac, fun _ _ _ => rfl⟩

/-- Inner 4-lane pure 4-ary FORS sibling assembler (`core.verify_raw_with_loop0_loop1_loop0`). -/
private theorem verify_fors_x4_climb_lanes_spec
    (sig : Slice Std.U8) (j_slot : Std.U64)
    (tree_stride t0 : Std.Usize) (tw0 : Array Std.U64 4#usize)
    (idxs0 : Array Std.Usize 4#usize) (cur : Array Bytes16 4#usize) (h : Std.Usize)
    (hj : j_slot.val < 2 ^ 40) (hstride : tree_stride.val = 208) (ht0 : t0.val + 4 ≤ 16)
    (hh_lo : 1 ≤ h.val) (hh_hi : h.val ≤ 4)
    (hsig_ge : 32 + 3328 ≤ sig.val.length)
    (hidxs0 : ∀ j (hj4 : j < 4), (idxs0.val[j]'(by simp [idxs0.property]; exact hj4)).val < 256) :
    core.verify_raw_with_loop0_loop1_loop0 { start := 0#usize, «end» := 4#usize }
      sig j_slot tree_stride t0 tw0 idxs0 cur h
      (Array.repeat 4#usize (Array.repeat 64#usize 0#u8))
    ⦃ res =>
      let (tw1, idxs1, pblks1) := res
      ∀ j (hj4 : j < 4),
        let ti := t0.val + j
        let stree := (sig.val.drop (32 + ti * 208)).take 208
        let idx := (idxs0.val[j]'(by simp [idxs0.property]; exact hj4)).val
        let b := 16 + (h.val - 1) * 48
        let c := cur.val[j]'(by simp [cur.property]; exact hj4)
        tw1.val[j]'(by simp [tw1.property]; exact hj4) = tForsNodePure j_slot.val ti h.val (idx / 4) ∧
        (idxs1.val[j]'(by simp [idxs1.property]; exact hj4)).val = idx / 4 ∧
        pblks1.val[j]'(by simp [pblks1.property]; exact hj4) =
          mk4qChildBlk (idx % 4) c (take16At stree b) (take16At stree (b + 16)) (take16At stree (b + 32)) ⦄ := by
  unfold core.verify_raw_with_loop0_loop1_loop0
  have hsig_max : sig.val.length ≤ Usize.max := sig.property
  apply loop.spec_decr_nat
    (measure := fun st => 4 - st.1.start.val)
    (inv := fun st =>
      let (iter, tw, idxs, pblks) := st
      iter.start.val ≤ 4 ∧ iter.«end» = 4#usize ∧
      (∀ j (hj4 : j < 4), j < iter.start.val →
        let ti := t0.val + j
        let stree := (sig.val.drop (32 + ti * 208)).take 208
        let idx := (idxs0.val[j]'(by simp [idxs0.property]; exact hj4)).val
        let b := 16 + (h.val - 1) * 48
        let c := cur.val[j]'(by simp [cur.property]; exact hj4)
        tw.val[j]'(by simp [tw.property]; exact hj4) = tForsNodePure j_slot.val ti h.val (idx / 4) ∧
        (idxs.val[j]'(by simp [idxs.property]; exact hj4)).val = idx / 4 ∧
        pblks.val[j]'(by simp [pblks.property]; exact hj4) =
          mk4qChildBlk (idx % 4) c (take16At stree b) (take16At stree (b + 16)) (take16At stree (b + 32))) ∧
      (∀ j (hj4 : j < 4), iter.start.val ≤ j →
        idxs.val[j]'(by simp [idxs.property]; exact hj4) = idxs0.val[j]'(by simp [idxs0.property]; exact hj4)))
  · rintro ⟨iter, tw, idxs, pblks⟩ ⟨hst, hend, hdone, hrest⟩
    unfold core.verify_raw_with_loop0_loop1_loop0.body
    by_cases hlt : iter.start.val < 4
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      have _ := usize_ge_32
      step as ⟨ti, ti_post⟩; step; step; step; step; step; step
      step; step; step; step
      have hi5_eq : i5 = idxs0.val[iter.start.val]'(by simp [idxs0.property]; exact hlt) := by
        rw [i5_post]; exact hrest iter.start.val hlt (le_refl _)
      have hpos_val : pos.val = i5.val % 4 := by
        rw [pos_post]; change i5.val &&& (2 ^ 2 - 1) = _; rw [Nat.and_two_pow_sub_one_eq_mod]
      have hbase_val : base.val = 32 + (t0.val + iter.start.val) * 208 + (16 + (h.val - 1) * 48) := by
        rw [base_post, i2_post, i1_post, i_post, ti_post, hstride, i4_post, i3_post]; omega
      have hins := verify_fors_x4_insert4_spec sig cur pblks iter.start base pos hlt (by omega) (by omega)
      refine Std.WP.spec_bind hins ?_
      rintro pblks1 ⟨hpblks_self, hpblks_other⟩
      step; step; step
      have hi7_eq : i7 = i5 := by rw [i7_post, ← i5_post]
      have hi8_val : i8.val = i5.val / 4 := by rw [i8_post, hi7_eq, Nat.shiftRight_eq_div_pow]
      have hu_val : u.val = i5.val / 4 := by
        rw [u_post, UScalar.cast_val_eq, i6_post, Nat.shiftRight_eq_div_pow]
        have : i5.val < 256 := by rw [hi5_eq]; exact hidxs0 iter.start.val hlt
        exact Nat.mod_eq_of_lt (by change i5.val / 4 < 2 ^ 64; omega)
      have hu64 : u.val < 64 := by
        have : i5.val < 256 := by rw [hi5_eq]; exact hidxs0 iter.start.val hlt
        omega
      step with verify_t_fors_node_spec j_slot ti h u hj (by omega) ⟨hh_lo, hh_hi⟩ hu64 as ⟨tw_lane, htw_lane⟩
      step as ⟨a1, a1_post⟩
      refine ⟨by omega, by rw [hend1, hend], ?_, ?_, by omega⟩
      · intro j hj4 hjlt
        by_cases hjeq : j = iter.start.val
        · subst hjeq
          have hsub0 : take16At ((sig.val.drop (32 + (t0.val + iter.start.val) * 208)).take 208) (16 + (h.val - 1) * 48) = take16At sig.val base.val := by
            rw [take16At_subslice sig.val _ _ 208 (by omega) (by omega), ← hbase_val]
          have hsub1 : take16At ((sig.val.drop (32 + (t0.val + iter.start.val) * 208)).take 208) (16 + (h.val - 1) * 48 + 16) = take16At sig.val (base.val + 16) := by
            rw [take16At_subslice sig.val _ _ 208 (by omega) (by omega), show 32 + (t0.val + iter.start.val) * 208 + (16 + (h.val - 1) * 48 + 16) = base.val + 16 by omega]
          have hsub2 : take16At ((sig.val.drop (32 + (t0.val + iter.start.val) * 208)).take 208) (16 + (h.val - 1) * 48 + 32) = take16At sig.val (base.val + 32) := by
            rw [take16At_subslice sig.val _ _ 208 (by omega) (by omega), show 32 + (t0.val + iter.start.val) * 208 + (16 + (h.val - 1) * 48 + 32) = base.val + 32 by omega]
          refine ⟨?_, ?_, ?_⟩
          · simp only [a1_post, Array.set_val_eq, List.getElem_set_self, htw_lane, ti_post, hu_val, hi5_eq]
          · simp only [a_post, Array.set_val_eq, List.getElem_set_self, hi8_val, hi5_eq]
          · rw [hpblks_self, hpos_val, hi5_eq, hsub0, hsub1, hsub2]
        · rcases hdone j hj4 (by omega) with ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [a1_post, Array.set_val_eq, List.getElem_set_ne (Ne.symm hjeq), h1]
          · simp only [a_post, Array.set_val_eq, List.getElem_set_ne (Ne.symm hjeq), h2]
          · rw [hpblks_other j hj4 hjeq, h3]
      · intro j hj4 hjge
        have hne : iter.start.val ≠ j := by omega
        simp only [a_post, Array.set_val_eq, List.getElem_set_ne hne]
        exact hrest j hj4 (by omega)
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho; apply wp_ok; exact fun j hj4 => hdone j hj4 (by omega)
  · exact ⟨by scalar_tac, rfl, fun _ _ h => by scalar_tac, fun _ _ _ => rfl⟩

/-- Parallel 4-lane pure 4-ary FORS climb (`RangeInclusive 1..=4`, `core.verify_raw_with_loop0_loop1`). -/
private theorem verify_fors_x4_climb_spec {B : Type _} (O : SpecOracle)
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (sig : Slice Std.U8) (p : Bytes32) (j_slot : Std.U64)
    (tree_stride t0 : Std.Usize) (tw0 : Array Std.U64 4#usize)
    (idxs0 : Array Std.Usize 4#usize) (cur0 : Array Bytes16 4#usize)
    (hj : j_slot.val < 2 ^ 40)
    (hstride : tree_stride.val = 208) (ht0 : t0.val + 4 ≤ 16)
    (hsig_ge : 32 + 3328 ≤ sig.val.length)
    (hidxs0 : ∀ j (hj4 : j < 4), (idxs0.val[j]'(by simp [idxs0.property]; exact hj4)).val < 256) :
    core.verify_raw_with_loop0_loop1 inst { start := 1#usize, «end» := 4#usize, exhausted := false }
      sig p j_slot tree_stride t0 tw0 idxs0 cur0
    ⦃ roots =>
      ∀ j (hj4 : j < 4),
        let ti := t0.val + j
        let stree := (sig.val.drop (32 + ti * 208)).take 208
        let idx := (idxs0.val[j]'(by simp [idxs0.property]; exact hj4)).val
        roots.val[j]'(by simp [roots.property]; exact hj4) =
        specForsClimb O p j_slot.val ti stree 4 1 idx
          (cur0.val[j]'(by simp [cur0.property]; exact hj4)) ⦄ := by
  unfold core.verify_raw_with_loop0_loop1
  let target : ∀ j, j < 4 → Bytes16 := fun j hj4 =>
    let ti := t0.val + j
    let stree := (sig.val.drop (32 + ti * 208)).take 208
    let idx := (idxs0.val[j]'(by simp [idxs0.property]; exact hj4)).val
    specForsClimb O p j_slot.val ti stree 4 1 idx
      (cur0.val[j]'(by simp [cur0.property]; exact hj4))
  apply loop.spec_decr_nat
    (measure := fun st => if st.1.exhausted then 0 else 5 - st.1.start.val)
    (inv := fun st =>
      let (iter, _tw, idxs, cur) := st
      iter.«end» = 4#usize ∧ 1 ≤ iter.start.val ∧ iter.start.val ≤ 4 ∧
      (iter.exhausted = true → ∀ j (hj4 : j < 4), cur.val[j]'(by simp [cur.property]; exact hj4) = target j hj4) ∧
      (iter.exhausted = false →
        (∀ j (hj4 : j < 4),
          (idxs.val[j]'(by simp [idxs.property]; exact hj4)).val < 256) ∧
        (∀ j (hj4 : j < 4),
          let ti := t0.val + j
          let stree := (sig.val.drop (32 + ti * 208)).take 208
          specForsClimb O p j_slot.val ti stree (5 - iter.start.val) iter.start.val
            (idxs.val[j]'(by simp [idxs.property]; exact hj4)).val
            (cur.val[j]'(by simp [cur.property]; exact hj4)) = target j hj4)))
  · rintro ⟨iter, tw, idxs, cur⟩ ⟨hend, hlo, hhi, hdone, hcont⟩
    unfold core.verify_raw_with_loop0_loop1.body
    step with core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec iter as ⟨o, iter1, hnext⟩
    by_cases hexh : iter.exhausted = true
    · have hcond : iter.exhausted ∨ iter.«end».val < iter.start.val := Or.inl hexh
      simp only [hcond, ↓reduceIte] at hnext
      rcases hnext with ⟨rfl, rfl⟩
      apply wp_ok; exact hdone hexh
    · have hnf : iter.exhausted = false := Bool.eq_false_iff.mpr hexh
      have hnot_empty : ¬ (iter.exhausted ∨ iter.«end».val < iter.start.val) := by
        rw [hend]; intro h; rcases h with h | h; exact hexh h; scalar_tac
      simp only [hnot_empty, ↓reduceIte] at hnext
      rcases hcont hnf with ⟨hidxs_bnd, hclimb⟩
      have hsplit : o = some iter.start ∧
          (if iter.start.val < 4 then
            iter1.start.val = iter.start.val + 1 ∧ iter1.«end» = 4#usize ∧ iter1.exhausted = false
           else
            iter1.start = iter.start ∧ iter1.«end» = 4#usize ∧ iter1.exhausted = true) := by
        by_cases hlt : iter.start.val < 4
        · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; scalar_tac
          simp only [hlt', ↓reduceIte] at hnext
          simp only [hlt, ↓reduceIte]
          exact ⟨hnext.1, hnext.2.1, hnext.2.2.1.trans hend, hnext.2.2.2⟩
        · have hlt' : ¬ (iter.start.val < iter.«end».val) := by rw [hend]; scalar_tac
          simp only [hlt', ↓reduceIte] at hnext
          simp only [hlt, ↓reduceIte]
          exact ⟨hnext.1, hnext.2.1, hnext.2.2.1.trans hend, hnext.2.2.2⟩
      rcases hsplit with ⟨rfl, hit'⟩
      step with verify_fors_x4_climb_lanes_spec sig j_slot tree_stride t0 tw idxs cur iter.start
        hj hstride ht0 hlo hhi hsig_ge hidxs_bnd as ⟨tw1, idxs1, pblks1, hlanes⟩
      step with hB.thash_mix16_x4_spec p pblks1 tw1 as ⟨cur1, hcur1⟩
      have hstep_eq : ∀ j (hj4 : j < 4),
          let ti := t0.val + j
          let stree := (sig.val.drop (32 + ti * 208)).take 208
          specForsClimb O p j_slot.val ti stree (4 - iter.start.val) (iter.start.val + 1)
            (idxs1.val[j]'(by simp [idxs1.property]; exact hj4)).val
            (cur1.val[j]'(by simp [cur1.property]; exact hj4)) = target j hj4 := by
        intro j hj4
        have hc := hclimb j hj4
        have hunf : 5 - iter.start.val = (4 - iter.start.val) + 1 := by omega
        rw [hunf] at hc; unfold specForsClimb at hc; dsimp only at hc
        rcases hlanes j hj4 with ⟨htw_j, hidx_j, hpb_j⟩
        have hcur_j := hcur1 j hj4
        rw [hpb_j, htw_j] at hcur_j; rw [hidx_j, hcur_j]; exact hc
      by_cases hlt : iter.start.val < 4
      · simp only [hlt, ↓reduceIte] at hit'
        rcases hit' with ⟨hst', hend', hexh'⟩
        refine ⟨hend', by omega, by omega, fun h => Bool.noConfusion (hexh'.symm.trans h), fun _ => ⟨?_, ?_⟩, ?_⟩
        · intro j hj4
          have h1 := hidxs_bnd j hj4; have h2 := (hlanes j hj4).2.1
          rw [h2]; omega
        · intro j hj4
          have hsub : 5 - iter1.start.val = 4 - iter.start.val := by omega
          rw [hsub, hst']; exact hstep_eq j hj4
        · simp only [hexh', hnf, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [hlt, ↓reduceIte] at hit'
        rcases hit' with ⟨hst', hend', hexh'⟩
        have heq4 : iter.start.val = 4 := by omega
        refine ⟨hend', by rw [hst']; exact hlo, by rw [hst']; exact hhi, fun _ j hj4 => ?_, fun h => Bool.noConfusion (hexh'.symm.trans h), ?_⟩
        · have h0 := hstep_eq j hj4; rw [heq4, Nat.sub_self] at h0; exact h0
        · simp only [hexh', hnf, Bool.false_eq_true, ↓reduceIte]; omega
  · refine ⟨rfl, by scalar_tac, by scalar_tac, fun h => Bool.noConfusion h, fun _ => ⟨hidxs0, ?_⟩⟩
    intro j hj4; have h1 : (1#usize).val = 1 := by scalar_tac
    simp only [h1, show 5 - 1 = 4 by decide, target]

/-- Complete soundness of the 4-way SIMD pure 4-ary FORS verification loop `core.verify_raw_with_loop0`:
    computes the EXACT same 16 FORS roots as scalar `verify_raw_with_loop2` and `specForsTree`! -/
theorem verify_raw_with_loop0_spec {B : Type _} (O : SpecOracle)
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (sig : Slice Std.U8) (p : Bytes32)
    (fidx : Array Std.U16 16#usize) (j_slot : Std.U64) (tree_stride : Std.Usize)
    (hj : j_slot.val < 2 ^ 40) (hstride : tree_stride.val = 208)
    (hsig_ge : 32 + 3328 ≤ sig.val.length)
    (hfidx : ∀ ti (hti : ti < 16), (fidx.val[ti]'(by simp [fidx.property]; exact hti)).val < 256) :
    core.verify_raw_with_loop0 inst { start := 0#usize, «end» := 4#usize } sig p fidx j_slot
      tree_stride (Array.repeat 16#usize (Array.repeat 16#usize 0#u8))
    ⦃ roots =>
      ∀ ti (hti : ti < 16),
        roots.val[ti]'(by simp [roots.property]; exact hti) =
        specForsTree O p j_slot.val ti
          (fidx.val[ti]'(by simp [fidx.property]; exact hti)).val
          ((sig.val.drop (32 + ti * 208)).take 208) ⦄ := by
  unfold core.verify_raw_with_loop0
  apply loop.spec_decr_nat
    (measure := fun st => 4 - st.1.start.val)
    (inv := fun st =>
      let (iter, roots) := st
      iter.start.val ≤ 4 ∧ iter.«end» = 4#usize ∧
      ∀ ti (hti : ti < 16), ti < 4 * iter.start.val →
        roots.val[ti]'(by simp [roots.property]; exact hti) =
        specForsTree O p j_slot.val ti
          (fidx.val[ti]'(by simp [fidx.property]; exact hti)).val
          ((sig.val.drop (32 + ti * 208)).take 208))
  · rintro ⟨iter, roots⟩ ⟨hst, hend, hinv⟩
    unfold core.verify_raw_with_loop0.body
    by_cases hlt : iter.start.val < 4
    · have hlt' : iter.start.val < iter.«end».val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt' as ⟨o, iter1, ho, hst1, hend1⟩
      subst ho
      step as ⟨t0, ht0⟩
      step with verify_fors_x4_leaves_spec sig fidx j_slot tree_stride t0
        hj hstride (by omega) hsig_ge hfidx as ⟨blks1, tw1, idxs1, hleaves⟩
      step with hB.thash_mix16_x4_spec p blks1 tw1 as ⟨cur, hcur⟩
      step with core.ops.range.RangeInclusive.new_spec 1#usize shape.FORS_Q_LEVELS as ⟨iter2, hs2, he2, hex2⟩
      have hiter2 : iter2 = { start := 1#usize, «end» := 4#usize, exhausted := false } := by
        cases iter2; dsimp at hs2 he2 hex2; subst hs2 he2 hex2; unfold shape.FORS_Q_LEVELS; rfl
      rw [hiter2]
      step with verify_fors_x4_climb_spec O inst use_x4 hB sig p j_slot tree_stride t0 tw1 idxs1 cur
        hj hstride (by omega) hsig_ge
        (fun j hj4 => by rw [(hleaves j hj4).2.2]; exact hfidx (t0.val + j) (by omega)) as ⟨cur1, hcur1⟩
      step as ⟨i1, hi1⟩
      step as ⟨s, b_back, hs, hs_len, hb_back⟩
      step as ⟨s1, hs1⟩
      step as ⟨s2, hs2⟩
      refine ⟨by omega, by rw [hend1, hend], ?_, by omega⟩
      intro ti hti hti_lt
      have hset : (b_back s2).val = roots.val.setSlice! t0.val cur1.val := by
        rw [hb_back, hs2, hs1]; simp
      simp only [hset]
      unfold List.setSlice!
      have hlen16 : roots.val.length = 16 := by simp [roots.property]
      have hlen4  : cur1.val.length = 4 := by simp [cur1.property]
      have hmin4  : min cur1.val.length (roots.val.length - t0.val) = 4 := by omega
      simp only [hmin4, show cur1.val.take 4 = cur1.val from List.take_of_length_le (by omega)]
      by_cases hlt0 : ti < t0.val
      · rw [List.getElem_append_left (by simp [hlen16]; omega),
            List.getElem_append_left (by simp [hlen16]; omega), List.getElem_take]
        exact hinv ti hti (by omega)
      · have hj4 : ti - t0.val < 4 := by omega
        rw [List.getElem_append_left (by simp [hlen16, hlen4]; omega),
            List.getElem_append_right (by simp [hlen16]; omega)]
        simp only [List.length_take, hlen16, Nat.min_eq_left (show t0.val ≤ 16 by omega)]
        have hspec_j := hcur1 (ti - t0.val) hj4
        rcases hleaves (ti - t0.val) hj4 with ⟨hbl, htw, hidx⟩
        have hleaf_j := hcur (ti - t0.val) hj4
        rw [hbl, htw] at hleaf_j
        rw [hspec_j, hidx, hleaf_j]
        simp only [show t0.val + (ti - t0.val) = ti by omega]; rfl
    · have hge : iter.«end».val ≤ iter.start.val := by rw [hend]; scalar_tac
      step with core.iter.range.IteratorRange.next_Usize_none_spec iter hge as ⟨o, iter1, ho, _⟩
      subst ho; apply wp_ok; exact fun ti hti => hinv ti hti (by omega)
  · exact ⟨by scalar_tac, rfl, fun _ _ h => by scalar_tac⟩

/-! ## Section 4: Grand End-to-End Composition (`core.verify_raw_with`) & Ode 2.0 `.accord` Closure -/

private theorem try_from_copy_slice4_spec (s : Slice Std.U8) (hs : s.val.length = 4) :
    core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
    ⦃ r => ∃ arr : Array Std.U8 4#usize, r = core.result.Result.Ok arr ∧ arr.val = s.val ⦄ := by
  unfold core.array.TryFromArrayCopySlice.try_from
  have h4 : s.val.length = (4#usize).val := by rw [hs]; scalar_tac
  simp only [h4, ↓reduceDIte]
  apply wp_ok; exact ⟨_, rfl, Array.from_val _ _⟩

private theorem try_from_shared_slice32_spec (s : Slice Std.U8) (hs : s.val.length = 32) :
    core.array.TryFromSharedArraySlice.try_from 32#usize s
    ⦃ r => ∃ arr : Bytes32, r = core.result.Result.Ok arr ∧ arr.val = s.val ⦄ := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have h32 : s.len = 32#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, hs]; scalar_tac)
  simp only [h32, ↓reduceDIte]
  apply wp_ok; exact ⟨_, rfl, Array.from_val _ _⟩

private theorem try_from_shared_slice16_spec (s : Slice Std.U8) (hs : s.val.length = 16) :
    core.array.TryFromSharedArraySlice.try_from 16#usize s
    ⦃ r => ∃ arr : Bytes16, r = core.result.Result.Ok arr ∧ arr.val = s.val ⦄ := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have h16 : s.len = 16#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, hs]; scalar_tac)
  simp only [h16, ↓reduceDIte]
  apply wp_ok; exact ⟨_, rfl, Array.from_val _ _⟩

private theorem branch_ok_spec {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result T E)
    ⦃ cf => cf = core.ops.control_flow.ControlFlow.Continue x ⦄ :=
  wp_ok _ _ rfl

private theorem branch_err_spec {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E)
    ⦃ cf => cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) ⦄ :=
  wp_ok _ _ rfl

private theorem unwrap_ok_spec {T E : Type} (inst : core.fmt.Debug E) (x : T) :
    core.result.Result.unwrap inst (core.result.Result.Ok x) ⦃ v => v = x ⦄ := by
  unfold core.result.Result.unwrap; exact wp_ok _ _ rfl

private theorem arr_range_slice_spec {n : Std.Usize} (a : Array Std.U8 n) (lo hi : Std.Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ n.val) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a { start := lo, «end» := hi }
    ⦃ s => s.val = List.slice lo.val hi.val a.val ∧ s.val.length = hi.val - lo.val ⦄ := by
  step as ⟨s, hs, _⟩
  have hs' : s.val = List.slice lo.val hi.val a.val := by rw [hs]; simp [Array.to_slice]
  exact ⟨hs', by rw [hs', List.slice]; simp [a.property]; omega⟩

private theorem slice_range_slice_spec (s : Slice Std.U8) (lo hi : Std.Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      s { start := lo, «end» := hi }
    ⦃ r => r.val = List.slice lo.val hi.val s.val ∧ r.val.length = hi.val - lo.val ⦄ := by
  step as ⟨r, hr, _⟩
  exact ⟨hr, by rw [hr, List.slice]; simp; omega⟩

private theorem take4At_eq_of_slice (bytes : List Std.U8) (off : Nat) (h : off + 4 ≤ bytes.length) :
    (take4At bytes off).val = (bytes.drop off).take 4 := by
  unfold take4At
  apply List.ext_getElem (by simp; omega)
  intro i hi1 _
  have hi4 : i < 4 := by simpa using hi1
  simp only [Array.make_val, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

private theorem take32At_eq_of_slice (bytes : List Std.U8) (off : Nat) (h : off + 32 ≤ bytes.length) :
    (take32At bytes off).val = (bytes.drop off).take 32 := by
  unfold take32At
  apply List.ext_getElem (by simp; omega)
  intro i hi1 _
  have hi32 : i < 32 := by simpa using hi1
  simp only [Array.make_val, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

private theorem wp_eq_ok {α : Type} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := by
  cases m with
  | ret v => have hv : v = x := (Std.WP.spec_ok v).mp h; subst hv; rfl
  | vis e k => exact False.elim ((Std.WP.spec_vis e k).mp h)
  | div => exact False.elim (Std.WP.spec_div.mp h)

private theorem specVerify_eval_ok (O : SpecOracle) (vk : Bytes52) (ctx msg sig : List Std.U8)
    (hvalid : Accord.Obj_validate_shape4.f0 (array4ToU8List (take4At vk.val 48)) = 1)
    (hlen : sig.length = sigBytesPure (unpackShapePure (take4At vk.val 48)))
    (hctx : ¬ ctx.length > 255)
    (fidx : Array Std.U16 16#usize) (j_slot : Std.U64)
    (hp : O.parse_digest (unpackShapePure (take4At vk.val 48))
           (O.h_msg_core vk (take32At sig 0) (ctxFramePure ctx msg)) = (fidx, j_slot)) :
    specVerify O vk ctx msg sig =
      specVerifyPost O vk (unpackShapePure (take4At vk.val 48)) fidx j_slot sig := by
  unfold specVerify
  rw [ite_eq_right (not_not.mpr hvalid), ite_eq_right (not_not.mpr hlen), ite_eq_right hctx]
  dsimp only
  rw [hp]

/-- **GRAND END-TO-END THEOREM 1 (`full_verify_raw_exact`):**
    The complete Aeneas-extracted production Rust verifier `blincs_vnext::core::verify_raw_with`
    (NEVER panicking, NEVER overflowing, across ALL valid and invalid `vk`, `ctx`, `msg`, `sig`)
    equals the pure mathematical BLINCS-128 vNext specification `specVerify` — for BOTH
    scalar (`use_x4 = false`) AND 4-way NEON/AVX2 SIMD + zero-scalar WOTS tail packing (`use_x4 = true`)! -/
theorem full_verify_raw_exact {B : Type _} (O : SpecOracle)
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (vk : Bytes52) (ctx msg sig : Slice Std.U8)
    (hframe_fit : 2 + ctx.val.length + msg.val.length ≤ Usize.max)
    (h64 : System.Platform.numBits = 64 ∨
      ∀ l (hl : l < 4), ((unpackShapePure (take4At vk.val 48)).heights.val[l]'(by simp [(unpackShapePure (take4At vk.val 48)).heights.property]; exact hl)).val ≤ 32) :
    core.verify_raw_with inst vk ctx msg sig
    ⦃ res => res = specVerify O vk ctx.val msg.val sig.val ⦄ := by
  unfold core.verify_raw_with
  set spec_rhs := specVerify O vk ctx.val msg.val sig.val
  have hvk52 : vk.val.length = 52 := by simp [vk.property]
  refine Std.WP.spec_bind (arr_range_slice_spec vk 48#usize 52#usize (by scalar_tac) (by scalar_tac)) ?_
  rintro s_sh ⟨hs_sh, hsh_len0⟩
  have hsh_len : s_sh.val.length = 4 := by rw [hsh_len0]; scalar_tac
  refine Std.WP.spec_bind (try_from_copy_slice4_spec s_sh hsh_len) ?_
  rintro r_sh ⟨a_sh, rfl, ha_sh⟩
  refine Std.WP.spec_bind (unwrap_ok_spec core.fmt.DebugTryFromSliceError a_sh) ?_
  rintro b4 rfl
  have hb4_arr : b4 = take4At vk.val 48 := by
    rw [Array.eq_iff, ha_sh, hs_sh, take4At_eq_of_slice vk.val 48 (by omega)]
    have h48 : (48#usize).val = 48 := by scalar_tac
    have h52 : (52#usize).val = 52 := by scalar_tac
    simp [List.slice, h48, h52]
  rw [hb4_arr]
  refine Std.WP.spec_bind (verify_unpack_bytes_spec (take4At vk.val 48)) ?_
  intro r1 hr1
  by_cases hvalid : Accord.Obj_validate_shape4.f0 (array4ToU8List (take4At vk.val 48)) = (1 : UInt64)
  · simp only [hvalid, ↓reduceIte] at hr1
    rcases hr1 with ⟨rfl, hvs⟩
    set s := unpackShapePure (take4At vk.val 48)
    refine Std.WP.spec_bind (branch_ok_spec s) ?_
    rintro cf rfl
    have hs_d4 : s.d.val ≤ 4 := hvs.2.1
    have hs_h40 : s.h_total.val ≤ 40 := hvs.2.2.2.1
    refine Std.WP.spec_bind (verify_sig_bytes_spec s hs_d4 hs_h40) ?_
    intro i1 hi1
    by_cases hlen_eq : sig.val.length = sigBytesPure s
    · have hne_false : (Slice.len sig != i1) = false := by
        have heq : Slice.len sig = i1 := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, hlen_eq, hi1])
        rw [heq]; simp
      rw [ite_eq_right (show ¬ ((Slice.len sig != i1) = true) by rw [hne_false]; decide)]
      refine Std.WP.spec_bind (verify_ctx_frame_spec ctx msg hframe_fit) ?_
      intro r2 hr2
      by_cases hctx : ctx.val.length > 255
      · simp only [hctx, ↓reduceIte] at hr2
        rw [hr2]
        refine Std.WP.spec_bind (branch_err_spec Error.ContextTooLong) ?_
        rintro cf1 rfl
        show (do let v ← (core.convert.FromSame blincs_verify.Error).from Error.ContextTooLong
                 ok (core.result.Result.Err v)) ⦃ res => res = spec_rhs ⦄
        refine Std.WP.spec_bind (wp_ok Error.ContextTooLong (fun v => v = Error.ContextTooLong) rfl) ?_
        rintro v rfl
        apply wp_ok
        change core.result.Result.Err Error.ContextTooLong = specVerify O vk ctx.val msg.val sig.val
        unfold specVerify
        rw [ite_eq_right (not_not.mpr hvalid), ite_eq_right (not_not.mpr hlen_eq), ite_eq_left hctx]
      · simp only [hctx, ↓reduceIte] at hr2
        rcases hr2 with ⟨val1, rfl, hval1⟩
        refine Std.WP.spec_bind (branch_ok_spec val1) ?_
        rintro cf1 rfl
        refine Std.WP.spec_bind (arr_range_slice_spec vk 0#usize 32#usize (by scalar_tac) (by scalar_tac)) ?_
        rintro s1 ⟨hs1, hs1_len0⟩
        have hs1_len : s1.val.length = 32 := by rw [hs1_len0]; scalar_tac
        refine Std.WP.spec_bind (try_from_shared_slice32_spec s1 hs1_len) ?_
        rintro r3 ⟨p_arr, rfl, hp_arr⟩
        refine Std.WP.spec_bind (unwrap_ok_spec core.fmt.DebugTryFromSliceError p_arr) ?_
        rintro p rfl
        have hp_exact : p = take32At vk.val 0 := by
          rw [Array.eq_iff, hp_arr, hs1, take32At_eq_of_slice vk.val 0 (by omega)]
          have h32 : (32#usize).val = 32 := by scalar_tac
          simp [List.slice, h32]
        refine Std.WP.spec_bind (arr_range_slice_spec vk 32#usize 48#usize (by scalar_tac) (by scalar_tac)) ?_
        rintro s2 ⟨hs2, hs2_len0⟩
        have hs2_len : s2.val.length = 16 := by rw [hs2_len0]; scalar_tac
        refine Std.WP.spec_bind (try_from_shared_slice16_spec s2 hs2_len) ?_
        rintro r4 ⟨rt_arr, rfl, hrt_arr⟩
        refine Std.WP.spec_bind (unwrap_ok_spec core.fmt.DebugTryFromSliceError rt_arr) ?_
        rintro root16 rfl
        have hrt_exact : root16 = take16At vk.val 32 := by
          rw [Array.eq_iff, hrt_arr, hs2, take16At_eq_of_slice vk.val 32 (by omega)]
          have h32 : (32#usize).val = 32 := by scalar_tac
          have h48 : (48#usize).val = 48 := by scalar_tac
          simp [List.slice, h32, h48]
        have hsig_ge32 : 32 ≤ sig.val.length := by rw [hlen_eq]; unfold sigBytesPure; omega
        refine Std.WP.spec_bind (slice_range_slice_spec sig 0#usize 32#usize (by scalar_tac) (by scalar_tac)) ?_
        rintro s3 ⟨hs3, hs3_len0⟩
        have hs3_len : s3.val.length = 32 := by rw [hs3_len0]; scalar_tac
        refine Std.WP.spec_bind (try_from_shared_slice32_spec s3 hs3_len) ?_
        rintro r5 ⟨r32_arr, rfl, hr32_arr⟩
        refine Std.WP.spec_bind (unwrap_ok_spec core.fmt.DebugTryFromSliceError r32_arr) ?_
        rintro r32 rfl
        have hr32_exact : r32 = take32At sig.val 0 := by
          rw [Array.eq_iff, hr32_arr, hs3, take32At_eq_of_slice sig.val 0 (by omega)]
          have h32 : (32#usize).val = 32 := by scalar_tac
          simp [List.slice, h32]
        refine Std.WP.spec_bind (hB.h_msg_core_spec vk r32 (alloc.vec.Vec.deref val1)) ?_
        intro x32 hx32
        have hx32_eq : x32 = O.h_msg_core vk (take32At sig.val 0) (ctxFramePure ctx.val msg.val) := by
          rw [hx32, hr32_exact]; congr 1
          simp [alloc.vec.Vec.deref, hval1]
        refine Std.WP.spec_bind (hB.parse_digest_spec s x32) ?_
        rintro ⟨fidx, j_slot⟩ hparse
        have hpb := O.parse_bounds s x32 hs_h40
        rw [← hparse] at hpb
        rcases hpb with ⟨hfidx_bnd, hj_htot⟩
        have hj40 : j_slot.val < 2 ^ 40 := lt_of_lt_of_le hj_htot (Nat.pow_le_pow_right (by decide) hs_h40)
        have hstride_val : shape.FORS_TREE_BYTES.val = 208 := by unfold shape.FORS_TREE_BYTES; scalar_tac
        have hsig_ge_fors : 32 + 3328 ≤ sig.val.length := by
          rw [hlen_eq]; unfold sigBytesPure; omega
        have hht_rem : (32 + 3328) + htRemBytes s.heights s.d.val 0 = sig.val.length := by
          rw [htRemBytes_eq_total s hvs, hlen_eq]; unfold sigBytesPure; omega
        have htarget_roots : ∀ roots : Array Bytes16 16#usize,
            (∀ ti (hti : ti < 16), roots.val[ti]'(by simp [roots.property]; exact hti) =
              specForsTree O p j_slot.val ti
                (fidx.val[ti]'(by simp [fidx.property]; exact hti)).val
                ((sig.val.drop (32 + ti * 208)).take 208)) →
            roots = specForsRoots O p fidx j_slot sig.val := by
          intro roots hroots
          unfold specForsRoots
          rw [Array.eq_iff]
          apply List.ext_getElem (by simp [roots.property])
          intro ti hti1 _
          have hti : ti < 16 := by simpa [roots.property] using hti1
          simp only [Array.make_val, List.getElem_ofFn, hroots ti hti]
        refine Std.WP.spec_bind hB.has_x4_spec ?_
        rintro b rfl
        cases b
        · rw [ite_eq_right (by decide)]
          refine Std.WP.spec_bind (verify_raw_with_loop2_spec O inst false hB sig p fidx j_slot
            shape.FORS_TREE_BYTES hstride_val hsig_ge_fors hfidx_bnd) ?_
          rintro ⟨off, fors_roots1⟩ ⟨hoff_val, hroots1⟩
          refine Std.WP.spec_bind (hB.quad_fold16_spec p fors_roots1 j_slot) ?_
          intro cur hcur
          refine Std.WP.spec_bind (verify_raw_with_loop3_spec O inst false hB sig s p off cur j_slot
            hvs h64 (by rw [hoff_val]; exact hht_rem) hj40) ?_
          intro cur1 hcur1
          refine Std.WP.spec_bind (hB.ct_eq16_spec cur1 root16) ?_
          intro b1 hb1
          have hcur1_spec : cur1 = specHtLayers O (take32At vk.val 0) s sig.val s.d.val 0
              (32 + 3328)
              (O.quad_fold16 (take32At vk.val 0) (specForsRoots O (take32At vk.val 0) fidx j_slot sig.val) j_slot.val)
              j_slot.val := by
            rw [hcur1, hcur, htarget_roots fors_roots1 hroots1, hoff_val, hp_exact]
          have hspec_ok := specVerify_eval_ok O vk ctx.val msg.val sig.val hvalid hlen_eq hctx fidx j_slot
            (by rw [← hx32_eq, ← hparse])
          by_cases heq : cur1 = root16
          · have hb1t : b1 = true := by rw [hb1, decide_eq_true heq]
            rw [hb1t, ite_eq_left rfl]; apply wp_ok
            change core.result.Result.Ok () = specVerify O vk ctx.val msg.val sig.val
            rw [hspec_ok]; unfold specVerifyPost; dsimp only; rw [← hcur1_spec, ← hrt_exact, ite_eq_left heq]
          · have hb1f : b1 = false := by rw [hb1, decide_eq_false heq]
            rw [hb1f, ite_eq_right (by decide)]; apply wp_ok
            change core.result.Result.Err Error.VerificationFailed = specVerify O vk ctx.val msg.val sig.val
            rw [hspec_ok]; unfold specVerifyPost; dsimp only; rw [← hcur1_spec, ← hrt_exact, ite_eq_right heq]
        · rw [ite_eq_left rfl]
          refine Std.WP.spec_bind (verify_raw_with_loop0_spec O inst true hB sig p fidx j_slot
            shape.FORS_TREE_BYTES hj40 hstride_val hsig_ge_fors hfidx_bnd) ?_
          intro fors_roots1 hroots1
          have hsig_max : sig.val.length ≤ Usize.max := sig.property
          refine Std.WP.spec_bind (Usize.mul_spec (x := 16#usize) (y := shape.FORS_TREE_BYTES) (by scalar_tac)) ?_
          rintro i2 hi2
          refine Std.WP.spec_bind (Usize.add_spec (x := 32#usize) (y := i2) (by scalar_tac)) ?_
          rintro off hoff_val
          have hoff_3360 : off.val = 32 + 3328 := by rw [hoff_val, hi2, hstride_val]; scalar_tac
          refine Std.WP.spec_bind (hB.quad_fold16_spec p fors_roots1 j_slot) ?_
          intro cur hcur
          refine Std.WP.spec_bind (verify_raw_with_loop1_spec O inst true hB sig s p off cur j_slot
            hvs h64 (by rw [hoff_3360]; exact hht_rem) hj40) ?_
          intro cur1 hcur1
          refine Std.WP.spec_bind (hB.ct_eq16_spec cur1 root16) ?_
          intro b1 hb1
          have hcur1_spec : cur1 = specHtLayers O (take32At vk.val 0) s sig.val s.d.val 0
              (32 + 3328)
              (O.quad_fold16 (take32At vk.val 0) (specForsRoots O (take32At vk.val 0) fidx j_slot sig.val) j_slot.val)
              j_slot.val := by
            rw [hcur1, hcur, htarget_roots fors_roots1 hroots1, hoff_3360, hp_exact]
          have hspec_ok := specVerify_eval_ok O vk ctx.val msg.val sig.val hvalid hlen_eq hctx fidx j_slot
            (by rw [← hx32_eq, ← hparse])
          by_cases heq : cur1 = root16
          · have hb1t : b1 = true := by rw [hb1, decide_eq_true heq]
            rw [hb1t, ite_eq_left rfl]; apply wp_ok
            change core.result.Result.Ok () = specVerify O vk ctx.val msg.val sig.val
            rw [hspec_ok]; unfold specVerifyPost; dsimp only; rw [← hcur1_spec, ← hrt_exact, ite_eq_left heq]
          · have hb1f : b1 = false := by rw [hb1, decide_eq_false heq]
            rw [hb1f, ite_eq_right (by decide)]; apply wp_ok
            change core.result.Result.Err Error.VerificationFailed = specVerify O vk ctx.val msg.val sig.val
            rw [hspec_ok]; unfold specVerifyPost; dsimp only; rw [← hcur1_spec, ← hrt_exact, ite_eq_right heq]
    · have hne_true : (Slice.len sig != i1) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro heq; apply hlen_eq
        have := congrArg UScalar.val heq
        rw [Slice.len_val, Slice.length, hi1] at this; exact this
      rw [ite_eq_left hne_true]; apply wp_ok
      change core.result.Result.Err Error.InvalidSignatureLength = specVerify O vk ctx.val msg.val sig.val
      unfold specVerify
      rw [ite_eq_right (not_not.mpr hvalid), ite_eq_left hlen_eq]
  · simp only [hvalid, ↓reduceIte] at hr1
    rw [hr1]
    refine Std.WP.spec_bind (branch_err_spec Error.InvalidShape) ?_
    rintro cf rfl
    show (do let v ← (core.convert.FromSame blincs_verify.Error).from Error.InvalidShape
             ok (core.result.Result.Err v)) ⦃ res => res = spec_rhs ⦄
    refine Std.WP.spec_bind (wp_ok Error.InvalidShape (fun v => v = Error.InvalidShape) rfl) ?_
    rintro v rfl
    apply wp_ok
    change core.result.Result.Err Error.InvalidShape = specVerify O vk ctx.val msg.val sig.val
    unfold specVerify
    rw [ite_eq_left hvalid]

/-- **GRAND END-TO-END THEOREM 2 (`full_verify_simd_eq_scalar`):**
    The 4-way NEON/AVX2 SIMD + zero-scalar WOTS tail-packing production verifier and the scalar
    production verifier return the **EXACT SAME RESULT** on EVERY `(vk, ctx, msg, sig)`! -/
theorem full_verify_simd_eq_scalar {B1 B2 : Type _} (O : SpecOracle)
    (inst_x4 : primitives.CryptoBackend B1) (hB1 : ValidCryptoBackend O inst_x4 true)
    (inst_sc : primitives.CryptoBackend B2) (hB2 : ValidCryptoBackend O inst_sc false)
    (vk : Bytes52) (ctx msg sig : Slice Std.U8)
    (hframe_fit : 2 + ctx.val.length + msg.val.length ≤ Usize.max)
    (h64 : System.Platform.numBits = 64 ∨
      ∀ l (hl : l < 4), ((unpackShapePure (take4At vk.val 48)).heights.val[l]'(by simp [(unpackShapePure (take4At vk.val 48)).heights.property]; exact hl)).val ≤ 32) :
    core.verify_raw_with inst_x4 vk ctx msg sig = core.verify_raw_with inst_sc vk ctx msg sig := by
  rw [wp_eq_ok (full_verify_raw_exact O inst_x4 true hB1 vk ctx msg sig hframe_fit h64),
      wp_eq_ok (full_verify_raw_exact O inst_sc false hB2 vk ctx msg sig hframe_fit h64)]

/-- **GRAND END-TO-END THEOREM 3 (`full_verify_rejects_bad_shape4`):**
    Fail-closed guarantee: ANY verifying key whose 4-byte header fails dual-verified Ode 2.0
    ELF64 `Obj_validate_shape4.f0` ALWAYS returns `ok (Err Error.InvalidShape)`. -/
theorem full_verify_rejects_bad_shape4 {B : Type _} (O : SpecOracle)
    (inst : primitives.CryptoBackend B) (use_x4 : Bool) (hB : ValidCryptoBackend O inst use_x4)
    (vk : Bytes52) (ctx msg sig : Slice Std.U8)
    (hframe_fit : 2 + ctx.val.length + msg.val.length ≤ Usize.max)
    (h64 : System.Platform.numBits = 64 ∨
      ∀ l (hl : l < 4), ((unpackShapePure (take4At vk.val 48)).heights.val[l]'(by simp [(unpackShapePure (take4At vk.val 48)).heights.property]; exact hl)).val ≤ 32)
    (hbad : Accord.Obj_validate_shape4.f0 (array4ToU8List (take4At vk.val 48)) ≠ (1 : UInt64)) :
    core.verify_raw_with inst vk ctx msg sig = ok (core.result.Result.Err Error.InvalidShape) := by
  rw [wp_eq_ok (full_verify_raw_exact O inst use_x4 hB vk ctx msg sig hframe_fit h64)]
  unfold specVerify; simp [hbad]

/-- **GRAND END-TO-END THEOREM 4 (`ode_accord_kernel_contracts_compose`):**
    Direct composition with the 4 dual-verified ARM64 & x86-64 Ode 2.0 ELF64 `.accord` leaf
    bridges (`Obj_validate_shape4`, `Obj_ct_eq16`, `Obj_thash_block_mix16_x4`, `Obj_wots_mt_encode_tbl`). -/
theorem ode_accord_kernel_contracts_compose :
    (∀ b4 : Array Std.U8 4#usize,
      shape.Shape.validate_raw b4 ⦃ r => r = true ↔ Accord.Obj_validate_shape4.f0 (array4ToU8List b4) = (1 : UInt64) ⦄) ∧
    (∀ a b : List UInt8, a.length = 16 → b.length = 16 →
      (Accord.Obj_ct_eq16.f0 a b = 1 ↔ a = b)) ∧
    (∀ k b0 b1 b2 b3 : List UInt8, ∀ t0 t1 t2 t3 : UInt64,
      b0.length = 64 → b1.length = 64 → b2.length = 64 → b3.length = 64 →
      Accord.bytes_of (Accord.Obj_thash_block_mix16_x4.f0 k (b0 ++ b1 ++ b2 ++ b3) (Accord.le_bytes 8 [t0, t1, t2, t3])) =
        Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 k b0 t0) ++
        Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 k b1 t1) ++
        Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 k b2 t2) ++
        Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 k b3 t3)) ∧
    (∀ d16 : List UInt8,
      let out := Accord.Obj_wots_mt_encode_tbl.f0 BlincsAccordBridge.buildWotsTable d16
      out.length = 64 ∧ (∀ v ∈ out, v.toNat ≤ 4) ∧
      BlincsAccordBridge.countU8 0 out = 23 ∧ BlincsAccordBridge.countU8 1 out = 14 ∧
      BlincsAccordBridge.countU8 2 out = 12 ∧ BlincsAccordBridge.countU8 3 out = 9 ∧
      BlincsAccordBridge.countU8 4 out = 6 ∧ BlincsAccordBridge.sumU8 out = 89) := by
  refine ⟨fun b4 => Std.WP.spec_mono (verify_validate_shape4_iff b4) (fun _ h => h.1),
          BlincsAccordBridge.accord_ct_eq16_iff,
          BlincsAccordBridge.accord_thash_mix16_x4_eq_4lanes,
          BlincsAccordBridge.accord_wots_fixed_type_and_sum89⟩

end BlincsFullVerifier
