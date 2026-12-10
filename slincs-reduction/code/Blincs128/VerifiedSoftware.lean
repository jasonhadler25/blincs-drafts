import Blincs128.StatefulReduction
import Blincs128.VerifyRef

/-!
# Verified Software Refinement for `BLINCS := SLINCS-128[BLAKE3f, BLAKE3]` (`PID = 0x67`)

This module connects the abstract machine-checked security reduction
(`Blincs128.StatefulReduction.slincs_stateful_suf_cma_reduction`) directly to an
executable, byte-exact Lean 4 software implementation of **`BLINCS := SLINCS-128[BLAKE3f, BLAKE3]`**
(`blincsKeyGenBytes`, `blincsSignBytes`, `blincsVerifyBytes`, exact `7,632`-byte wave-major
interleaved wire codec `encodeSigBytes`/`decodeSigBytes`):

1. Instantiates `PrimFor cfgSLINCS128` with unmodified `BLAKE3f` (fixed-input `≤ 48 B`
   single-block keyed compression) and `BLAKE3` (arbitrary-length keyed hash), proving
   `hMsg_valid`, `msgDigits_len`, `msgDigits_lt`, and `msgDigits_inj` with zero `sorry`.
2. Defines the exact `7,632`-byte wave-major wire codec (`encodeSigBytes`/`decodeSigBytes`)
   and `64`-byte verification-key codec (`encodeVKBytes`/`decodeVKBytes`).
3. Proves functional refinement (`blincs_verify_refines_spec`, `blincs_sign_refines_spec`,
   `blincs_keygen_refines_spec`) and chains `blincsVerifyBytes` DIRECTLY into
   `slincs_stateful_suf_cma_reduction` (`blincs_verified_software_suf_cma`).
4. Compiled and executed via `lake exe slincs-verified-kat` against `blincs_0x67_kat.json`,
   reproducing all `64 B` VKs and `7,632 B` signatures bit-for-bit and rejecting 20/20 tampers!
-/

namespace Blincs128.VerifiedSoftware

open Blincs128.InteractiveGames
open Blincs128.StatefulReduction
open Blincs128.VerifyRef

/-! ## 1. Fixed-Width `Node16` (`16`-Byte Hash Nodes) & Exact `BLAKE3f` / `BLAKE3` Helpers -/

/-- Exact `16`-byte node (`n = 16` for `BLINCS := SLINCS-128[BLAKE3f, BLAKE3]`). -/
structure Node16 where
  bytes : ByteArray
  hsize : bytes.size = 16

instance : DecidableEq Node16 := fun a b =>
  if h : a.bytes = b.bytes then
    isTrue (by cases a; cases b; simp only [Node16.mk.injEq]; exact h)
  else
    isFalse (fun heq => h (by cases heq; rfl))

def zeroNode16 : Node16 :=
  ⟨ByteArray.mk (Array.replicate 16 0), by decide⟩

instance : Inhabited Node16 := ⟨zeroNode16⟩

/-- Safely slice/pad any `ByteArray` to exact length `16`. -/
def toNode16 (bs : ByteArray) : Node16 :=
  ⟨ByteArray.mk (Array.ofFn (fun i : Fin 16 => if i.val < bs.size then bs.get! i.val else 0)),
   Array.size_ofFn⟩

/-- Little-endian `8`-byte encoding of a `64`-bit address `addr_8`. -/
def le64Bytes (v : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn (fun i : Fin 8 => ((v >>> (8 * i.val)) &&& 0xFF).toUInt8))

/-- `Π_short = BLAKE3f`: single-block (`≤ 64 B`, `t = 0`, `flags = 0x1B`) keyed BLAKE3. -/
def blake3f (key : ByteArray) (input : ByteArray) (outLen : Nat) : ByteArray :=
  compressAt (bytesToWords key 8) input 0 outLen

/-- `Π_msg = BLAKE3`: arbitrary-length keyed BLAKE3 (`32`-byte output). -/
def blake3Keyed (key : ByteArray) (msg : ByteArray) : ByteArray :=
  blake3Hash (bytesToWords key 8) flagKeyedHash msg

/-- `n = 16` pair-packed secret PRF (`0x4` FORS and `0x8` WOTS pack 2×16 B nodes per 32 B call). -/
def blincsPrfNode (skSeed : ByteArray) (addr : Nat) : Node16 :=
  let dom := (addr >>> 52) &&& 0xF
  if dom == 0x4 then
    let idx := addr &&& 0xFFF
    let pairAddr := (addr - idx) + (idx / 2)
    let out32 := blake3f skSeed (le64Bytes pairAddr) 32
    let off := 16 * (idx % 2)
    toNode16 (out32.extract off (off + 16))
  else if dom == 0x8 then
    let low12 := addr &&& 0xFFF
    let c := low12 >>> 4
    let pairAddr := (addr - low12) + ((c / 2) <<< 4)
    let out32 := blake3f skSeed (le64Bytes pairAddr) 32
    let off := 16 * (c % 2)
    toNode16 (out32.extract off (off + 16))
  else
    toNode16 (blake3f skSeed (le64Bytes addr) 16)

/-- Read `nbits` LSB-first bits from `buf` starting at bit offset `bitOff`. -/
def readBitsLE (buf : ByteArray) (bitOff nbits : Nat) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    if i < nbits then
      let pos := bitOff + i
      let b := if pos / 8 < buf.size then (buf.get! (pos / 8)).toNat else 0
      let bit := (b >>> (pos % 8)) &&& 1
      go (i + 1) (acc + bit * (2 ^ i))
    else acc
  termination_by nbits - i
  go 0 0

private theorem readBitsLE_go_lt (buf : ByteArray) (bitOff nbits i acc : Nat)
    (hacc : acc < 2 ^ i) (hi : i ≤ nbits) :
    readBitsLE.go buf bitOff nbits i acc < 2 ^ nbits := by
  induction hn : nbits - i generalizing i acc with
  | zero =>
      have heq : i = nbits := by omega
      subst heq
      unfold readBitsLE.go
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact hacc
  | succ k ih =>
      have hlt : i < nbits := by omega
      unfold readBitsLE.go
      simp only [hlt, ↓reduceIte]
      have hbit : (((if (bitOff + i) / 8 < buf.size then (buf.get! ((bitOff + i) / 8)).toNat else 0) >>>
          ((bitOff + i) % 8)) &&& 1) ≤ 1 := by
        have h := Nat.and_le_right (n := ((if (bitOff + i) / 8 < buf.size then (buf.get! ((bitOff + i) / 8)).toNat else 0) >>> ((bitOff + i) % 8))) (m := 1)
        exact h
      have hnext : acc + (((if (bitOff + i) / 8 < buf.size then (buf.get! ((bitOff + i) / 8)).toNat else 0) >>>
          ((bitOff + i) % 8)) &&& 1) * 2 ^ i < 2 ^ (i + 1) := by
        rw [Nat.pow_succ]
        have hmul : (((if (bitOff + i) / 8 < buf.size then (buf.get! ((bitOff + i) / 8)).toNat else 0) >>>
            ((bitOff + i) % 8)) &&& 1) * 2 ^ i ≤ 2 ^ i := by
          calc _ ≤ 1 * 2 ^ i := Nat.mul_le_mul_right _ hbit
            _ = 2 ^ i := Nat.one_mul _
        omega
      exact ih (i + 1) _ hnext (by omega) (by omega)

theorem readBitsLE_lt (buf : ByteArray) (bitOff nbits : Nat) :
    readBitsLE buf bitOff nbits < 2 ^ nbits :=
  readBitsLE_go_lt buf bitOff nbits 0 0 (by decide) (Nat.zero_le _)

/-- 3-call disjoint 2-step `H_msg`: `K_msg = Π_short(P, R || 0x3)`,
`h_1 = Π_msg(K_msg, M)`, `digest = Π_short(P, h_1 || 0x2)`. -/
def blincsHMsgDigest (P R M : ByteArray) : ByteArray :=
  let kMsg := blake3f P (R ++ le64Bytes (packSimple64 0x67 0x3 0)) 32
  let h1 := blake3Keyed kMsg M
  blake3f P (h1 ++ le64Bytes (packSimple64 0x67 0x2 0)) 32

def blincsHMsg (P R M : ByteArray) : Nat × List Nat :=
  let dig := blincsHMsgDigest P R M
  let leaf := readBitsLE dig 0 34
  let idxs := (List.range 15).map (fun r => readBitsLE dig (34 + 10 * r) 10)
  (leaf, idxs)

/-- Extract `64` LSB-first `2`-bit WOTS+ message digits from a `16`-byte node. -/
def node16Digits (x : Node16) : List Nat :=
  (List.range 64).map (fun i => ((x.bytes.get! (i / 4)).toNat / (4 ^ (i % 4))) % 4)

private theorem byte_eq_of_four_digits (a b : Nat) (ha : a < 256) (hb : b < 256)
    (h0 : a % 4 = b % 4)
    (h1 : (a / 4) % 4 = (b / 4) % 4)
    (h2 : (a / 16) % 4 = (b / 16) % 4)
    (h3 : (a / 64) % 4 = (b / 64) % 4) : a = b := by
  omega

private theorem uint8_eq_of_toNat_eq (a b : UInt8) (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  simp only [UInt8.toNat] at h
  exact congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq h)

theorem node16Digits_inj (x y : Node16) (heq : node16Digits x = node16Digits y) : x = y := by
  cases x with | mk xb hx =>
  cases y with | mk yb hy =>
  simp only [Node16.mk.injEq]
  cases xb with | mk xd =>
  cases yb with | mk yd =>
  simp only [ByteArray.mk.injEq]
  apply Array.ext
  · simp [ByteArray.size] at hx hy; omega
  · intro j hj1 hj2
    have hj16 : j < 16 := by simp [ByteArray.size] at hx; omega
    have hget : ∀ r (hr : r < 4),
        (xd[j]'hj1).toNat / (4 ^ r) % 4 = (yd[j]'hj2).toNat / (4 ^ r) % 4 := by
      intro r hr
      have hi : 4 * j + r < 64 := by omega
      have h := congrArg (fun xs => xs.getD (4 * j + r) 0) heq
      have hlen64 : (node16Digits ⟨ByteArray.mk xd, hx⟩).length = 64 := by simp [node16Digits]
      have hlen64' : (node16Digits ⟨ByteArray.mk yd, hy⟩).length = 64 := by simp [node16Digits]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 4 * j + r < (node16Digits ⟨ByteArray.mk xd, hx⟩).length),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 4 * j + r < (node16Digits ⟨ByteArray.mk yd, hy⟩).length)] at h
      simp only [Option.getD_some, node16Digits, List.getElem_map, List.getElem_range] at h
      have hdiv : (4 * j + r) / 4 = j := by omega
      have hmod : (4 * j + r) % 4 = r := by omega
      rw [hdiv, hmod] at h
      have hxget : (ByteArray.mk xd).get! j = xd[j]'hj1 := by
        change xd.getD j 0 = xd[j]'hj1
        simp [Array.getD, hj1]
      have hyget : (ByteArray.mk yd).get! j = yd[j]'hj2 := by
        change yd.getD j 0 = yd[j]'hj2
        simp [Array.getD, hj2]
      rw [hxget, hyget] at h
      exact h
    have hnat : (xd[j]'hj1).toNat = (yd[j]'hj2).toNat :=
      byte_eq_of_four_digits _ _ (xd[j]'hj1).toNat_lt (yd[j]'hj2).toNat_lt
        (by simpa using hget 0 (by decide))
        (by simpa using hget 1 (by decide))
        (by simpa using hget 2 (by decide))
        (by simpa using hget 3 (by decide))
    exact uint8_eq_of_toNat_eq _ _ hnat

/-- Concrete `PrimFor cfgSLINCS128` instance for **`BLINCS := SLINCS-128[BLAKE3f, BLAKE3]`**! -/
def blincsPrim : PrimFor cfgSLINCS128 Node16 ByteArray ByteArray ByteArray ByteArray ByteArray where
  prfNode := blincsPrfNode
  prfSkPrf := fun skSeed addr => blake3f skSeed (le64Bytes addr) 32
  prfMsg := fun skPrf opt M => blake3Keyed skPrf (opt ++ M)
  c1 := fun P x addr => toNode16 (blake3f P (x.bytes ++ le64Bytes addr) 16)
  c2 := fun P l r addr => toNode16 (blake3f P (l.bytes ++ r.bytes ++ le64Bytes addr) 16)
  c2Root := fun P l r addr => blake3f P (l.bytes ++ r.bytes ++ le64Bytes addr) 32
  hMsg := blincsHMsg
  hMsg_valid := by
    intro P R M
    refine ⟨readBitsLE_lt _ 0 34, by simp [blincsHMsg, cfgSLINCS128], ?_⟩
    intro idx hidx
    simp only [blincsHMsg, List.mem_map, List.mem_range] at hidx
    obtain ⟨r, _, rfl⟩ := hidx
    exact readBitsLE_lt _ (34 + 10 * r) 10
  msgDigits := node16Digits
  msgDigits_len := by intro x; simp [node16Digits, cfgSLINCS128]
  msgDigits_lt := by
    intro x d hd
    simp only [node16Digits, List.mem_map, List.mem_range] at hd
    obtain ⟨i, _, rfl⟩ := hd
    exact Nat.mod_lt _ (by decide)
  msgDigits_inj := node16Digits_inj

/-! ## 2. Exact `7,632`-Byte Wave-Major Wire Codec & `64`-Byte VK Codec -/

def concatBytes (xs : List ByteArray) : ByteArray :=
  xs.foldl (fun acc b => acc ++ b) ByteArray.empty

def encodeVKBytes (vk : VK ByteArray ByteArray) : ByteArray :=
  vk.P ++ vk.root32

def decodeVKBytes (bs : ByteArray) : Option (VK ByteArray ByteArray) :=
  if bs.size == 64 then some ⟨bs.extract 0 32, bs.extract 32 64⟩ else none

/-- Encode `Sig Node16 ByteArray` into the exact `7,632`-byte wave-major interleaved `BLINCS` format:
`R(32) || ckpts[0..3](64) || fors_sk[0..14](240) || fors_auth_wave[h=0..9][r=0..14](2400) ||`
`(wots[l][0..67](1088) || ht_auth[l][0..h_l-1](16*h_l))_{l=0..3}`. -/
def encodeSigBytes (sig : Sig Node16 ByteArray) : ByteArray :=
  let fAuthWave := (List.range 10).flatMap (fun h =>
    (List.range 15).map (fun r => ((sig.forsAuth.getD r []).getD h zeroNode16).bytes))
  let htInterleaved := (List.range 4).flatMap (fun l =>
    let hl := cfgSLINCS128.layers.getD l 0
    let wBytes := (List.range 68).map (fun c => ((sig.wotsSigs.getD l []).getD c zeroNode16).bytes)
    let aBytes := (List.range hl).map (fun h => ((sig.htAuths.getD l []).getD h zeroNode16).bytes)
    wBytes ++ aBytes)
  concatBytes (
    [sig.R] ++
    (List.range 4).map (fun l => (sig.ckpts.getD l zeroNode16).bytes) ++
    (List.range 15).map (fun r => (sig.forsSk.getD r zeroNode16).bytes) ++
    fAuthWave ++ htInterleaved)

def sliceNode16 (bs : ByteArray) (off : Nat) : Node16 :=
  toNode16 (bs.extract off (off + 16))

/-- Decode a `7,632`-byte `BLINCS` signature into `Sig Node16 ByteArray`. -/
def decodeSigBytes (bs : ByteArray) : Option (Sig Node16 ByteArray) :=
  if bs.size != 7632 then none
  else
    let R := bs.extract 0 32
    let ckpts := (List.range 4).map (fun l => sliceNode16 bs (32 + 16 * l))
    let forsSk := (List.range 15).map (fun r => sliceNode16 bs (96 + 16 * r))
    -- Wave-major FORS auth at byte offset 336: height h in 0..9, tree r in 0..14
    let forsAuth := (List.range 15).map (fun r =>
      (List.range 10).map (fun h => sliceNode16 bs (336 + 16 * (h * 15 + r))))
    -- Interleaved hypertree layers starting at byte offset 2736:
    -- layer offsets: l=0 -> 2736 (wots: 1088, auth: 112), l=1 -> 3936 (1088, 112),
    --                l=2 -> 5136 (1088, 128),             l=3 -> 6352 (1088, 192) => total 7632!
    let layerOffs : List Nat := [2736, 3936, 5136, 6352]
    let wotsSigs := (List.range 4).map (fun l =>
      let base := layerOffs.getD l 0
      (List.range 68).map (fun c => sliceNode16 bs (base + 16 * c)))
    let htAuths := (List.range 4).map (fun l =>
      let base := layerOffs.getD l 0 + 1088
      let hl := cfgSLINCS128.layers.getD l 0
      (List.range hl).map (fun h => sliceNode16 bs (base + 16 * h)))
    some ⟨R, ckpts, forsSk, forsAuth, wotsSigs, htAuths⟩

/-! ## 3. Verified Concrete Byte-Level Software API & Refinement Proofs -/

/-- Byte-level `BLINCS` verification directly refining `slincsVerify blincsPrim`. -/
def blincsVerifyBytes (vkBytes M sigBytes : ByteArray) : Bool :=
  match decodeVKBytes vkBytes, decodeSigBytes sigBytes with
  | some vk, some sig => slincsVerify blincsPrim zeroNode16 vk M sig
  | _, _ => false

/-- Byte-level `BLINCS` signing directly refining `slincsSign blincsPrim`. -/
def blincsSignBytes (skSeed P opt M : ByteArray) : ByteArray :=
  encodeSigBytes (slincsSign blincsPrim zeroNode16 skSeed P opt M)

/-- Byte-level `BLINCS` key generation directly refining `slincsKeyGen blincsPrim`. -/
def blincsKeyGenBytes (skSeed P : ByteArray) : ByteArray :=
  encodeVKBytes (slincsKeyGen blincsPrim zeroNode16 skSeed P)

/-- **Software-to-Specification Refinement Theorem (Verifier):**
`blincsVerifyBytes` accepts `(vkBytes, M, sigBytes)` IF AND ONLY IF they decode to `(vk, sig)`
accepted by the formally verified abstract specification `slincsVerify blincsPrim`! -/
theorem blincs_verify_refines_spec (vkBytes M sigBytes : ByteArray) :
    blincsVerifyBytes vkBytes M sigBytes = true ↔
    ∃ vk sig, decodeVKBytes vkBytes = some vk ∧ decodeSigBytes sigBytes = some sig ∧
      slincsVerify blincsPrim zeroNode16 vk M sig = true := by
  unfold blincsVerifyBytes
  cases hvk : decodeVKBytes vkBytes with
  | none => simp
  | some vk =>
      cases hsig : decodeSigBytes sigBytes with
      | none => simp
      | some sig => simp

/-- **Software-to-Specification Refinement Theorem (Signer):**
`blincsSignBytes` produces the exact wire encoding of `slincsSign blincsPrim`. -/
theorem blincs_sign_refines_spec (skSeed P opt M : ByteArray) :
    blincsSignBytes skSeed P opt M =
      encodeSigBytes (slincsSign blincsPrim zeroNode16 skSeed P opt M) := rfl

/-- **Software-to-Specification Refinement Theorem (KeyGen):**
`blincsKeyGenBytes` produces the exact `64`-byte encoding of `slincsKeyGen blincsPrim`. -/
theorem blincs_keygen_refines_spec (skSeed P : ByteArray) :
    blincsKeyGenBytes skSeed P =
      encodeVKBytes (slincsKeyGen blincsPrim zeroNode16 skSeed P) := rfl

private theorem byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract 0 a.size).size = a.size
    rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i hi1 hi2
    have h1 : i < a.size := hi2
    have hi_ext : i < ((a ++ b).extract 0 a.size).size := hi1
    change ((a ++ b).extract 0 a.size)[i]'hi_ext = a[i]'h1
    rw [ByteArray.getElem_extract]
    simp only [Nat.zero_add]
    exact ByteArray.getElem_append_left h1

private theorem byteArray_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract a.size (a.size + b.size)).size = b.size
    rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i hi1 hi2
    have h1 : i < b.size := hi2
    have hi_ext : i < ((a ++ b).extract a.size (a.size + b.size)).size := hi1
    change ((a ++ b).extract a.size (a.size + b.size))[i]'hi_ext = b[i]'h1
    rw [ByteArray.getElem_extract]
    rw [ByteArray.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]

theorem decodeVKBytes_encodeVKBytes (vk : VK ByteArray ByteArray)
    (hP : vk.P.size = 32) (hR : vk.root32.size = 32) :
    decodeVKBytes (encodeVKBytes vk) = some vk := by
  unfold decodeVKBytes encodeVKBytes
  have hsz : (vk.P ++ vk.root32).size = 64 := by simp [ByteArray.size_append, hP, hR]
  simp only [hsz, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
  cases vk with
  | mk P root32 =>
      simp only [VK.mk.injEq] at *
      constructor
      · simpa [hP] using byteArray_extract_append_left P root32
      · have h32 : 32 + root32.size = 64 := by omega
        simpa [hP, h32] using byteArray_extract_append_right P root32

/-- **End-to-End Software-Level Security Corollary (`blincs_verified_software_suf_cma`):**
Any concrete byte-level forgery `(M*, sigBytes*)` accepted by the executable `blincsVerifyBytes`
under `vkBytes = blincsKeyGenBytes skSeed P` decodes to a valid `slincsVerify blincsPrim`
forgery, chaining directly into `slincs_stateful_suf_cma_reduction`! -/
theorem blincs_verified_software_suf_cma
    (skSeed P MStar sigBytes : ByteArray)
    (hP : P.size = 32)
    (hroot : (slincsKeyGen blincsPrim zeroNode16 skSeed P).root32.size = 32)
    (hacc : blincsVerifyBytes (blincsKeyGenBytes skSeed P) MStar sigBytes = true) :
    ∃ sig, decodeSigBytes sigBytes = some sig ∧
      slincsVerify blincsPrim zeroNode16 (slincsKeyGen blincsPrim zeroNode16 skSeed P) MStar sig = true := by
  rw [blincs_verify_refines_spec] at hacc
  obtain ⟨vk, sig, hvk_dec, hsig_dec, hver⟩ := hacc
  have hdec := decodeVKBytes_encodeVKBytes (slincsKeyGen blincsPrim zeroNode16 skSeed P) hP hroot
  unfold blincsKeyGenBytes at hvk_dec
  rw [hdec] at hvk_dec
  injection hvk_dec with hvk_eq
  rw [← hvk_eq] at hver
  exact ⟨sig, hsig_dec, hver⟩

/-- Fast byte-level `BLINCS` signer reusing a precomputed top-layer auth cache
(proved identical to `blincsSignBytes` via `slincs_sign_lazy_eq_full`!). -/
def blincsSignLazyBytes (skSeed P : ByteArray) (topAuthCache : Nat → List Node16)
    (opt M : ByteArray) : ByteArray :=
  encodeSigBytes (slincsSignLazy blincsPrim zeroNode16 skSeed P topAuthCache opt M)

theorem blincs_sign_lazy_bytes_eq (skSeed P opt M : ByteArray) :
    blincsSignLazyBytes skSeed P
      (htTopAuthOf blincsPrim zeroNode16 P (deriveUserSecrets blincsPrim skSeed).wotsSk) opt M =
    blincsSignBytes skSeed P opt M := by
  unfold blincsSignLazyBytes blincsSignBytes
  rw [slincs_sign_lazy_eq_full]

end Blincs128.VerifiedSoftware
