/-
  BlincsSpec.lean — Clean, Independent Mathematical Specification of BLINCS
  (pure unmodified stock BLAKE3 + 21-call QuadFold64 WOTS_FOLD).

  ZERO Ode · ZERO opaque cryptographic oracle · ZERO sorryAx · -DwarningAsError=true.
-/
import Aeneas

open Aeneas Aeneas.Std

namespace BlincsSpec

abbrev Bytes16 := Array Std.U8 16#usize
abbrev Bytes32 := Array Std.U8 32#usize
abbrev Bytes64 := Array Std.U8 64#usize
abbrev Words8  := Array Std.U32 8#usize
abbrev Words16 := Array Std.U32 16#usize

-- ========================================================================== --
-- 1. Pure Mathematical 7-Round Stock BLAKE3 Compression (`BLAKE3f`)          --
-- ========================================================================== --

def IV : List UInt32 :=
  [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
   0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

def FLAGS_THASH : UInt32 := 0x1B  -- CHUNK_START | CHUNK_END | ROOT | KEYED_HASH

def rotr32 (x : UInt32) (n : Nat) : UInt32 :=
  ⟨x.toBitVec.rotateRight n⟩

def getW (xs : List UInt32) (i : Nat) : UInt32 := xs.getD i 0
def setW (xs : List UInt32) (i : Nat) (v : UInt32) : List UInt32 := xs.set i v

def gStep (s : List UInt32) (a b c d : Nat) (mx my : UInt32) : List UInt32 :=
  let s := setW s a (getW s a + getW s b + mx)
  let s := setW s d (rotr32 (getW s d ^^^ getW s a) 16)
  let s := setW s c (getW s c + getW s d)
  let s := setW s b (rotr32 (getW s b ^^^ getW s c) 12)
  let s := setW s a (getW s a + getW s b + my)
  let s := setW s d (rotr32 (getW s d ^^^ getW s a) 8)
  let s := setW s c (getW s c + getW s d)
  let s := setW s b (rotr32 (getW s b ^^^ getW s c) 7)
  s

def blake3Round (s m : List UInt32) : List UInt32 :=
  let s := gStep s 0 4  8 12 (getW m 0)  (getW m 1)
  let s := gStep s 1 5  9 13 (getW m 2)  (getW m 3)
  let s := gStep s 2 6 10 14 (getW m 4)  (getW m 5)
  let s := gStep s 3 7 11 15 (getW m 6)  (getW m 7)
  let s := gStep s 0 5 10 15 (getW m 8)  (getW m 9)
  let s := gStep s 1 6 11 12 (getW m 10) (getW m 11)
  let s := gStep s 2 7  8 13 (getW m 12) (getW m 13)
  let s := gStep s 3 4  9 14 (getW m 14) (getW m 15)
  s

def permuteMsg (m : List UInt32) : List UInt32 :=
  [getW m 2, getW m 6, getW m 3, getW m 10,
   getW m 7, getW m 0, getW m 4, getW m 13,
   getW m 1, getW m 11, getW m 12, getW m 5,
   getW m 9, getW m 14, getW m 15, getW m 8]

/-- Normative 7-round BLAKE3 compression returning the 8 folded output words `s[i] ^^^ s[i+8]`. -/
def blake3Compress (cv m : List UInt32) (counter : UInt64) (blockLen flags : UInt32) : List UInt32 :=
  let s0 : List UInt32 :=
    [getW cv 0, getW cv 1, getW cv 2, getW cv 3,
     getW cv 4, getW cv 5, getW cv 6, getW cv 7,
     0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
     counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags]
  let s1 := blake3Round s0 m; let m1 := permuteMsg m
  let s2 := blake3Round s1 m1; let m2 := permuteMsg m1
  let s3 := blake3Round s2 m2; let m3 := permuteMsg m2
  let s4 := blake3Round s3 m3; let m4 := permuteMsg m3
  let s5 := blake3Round s4 m4; let m5 := permuteMsg m4
  let s6 := blake3Round s5 m5; let m6 := permuteMsg m5
  let s7 := blake3Round s6 m6
  [getW s7 0 ^^^ getW s7 8,  getW s7 1 ^^^ getW s7 9,
   getW s7 2 ^^^ getW s7 10, getW s7 3 ^^^ getW s7 11,
   getW s7 4 ^^^ getW s7 12, getW s7 5 ^^^ getW s7 13,
   getW s7 6 ^^^ getW s7 14, getW s7 7 ^^^ getW s7 15]

def loadLe32 (bs : List UInt8) (off : Nat) : UInt32 :=
  (bs.getD off 0).toUInt32 |||
  ((bs.getD (off + 1) 0).toUInt32 <<< 8) |||
  ((bs.getD (off + 2) 0).toUInt32 <<< 16) |||
  ((bs.getD (off + 3) 0).toUInt32 <<< 24)

def loadWords (bs : List UInt8) (n : Nat) : List UInt32 :=
  (List.range n).map (fun i => loadLe32 bs (4 * i))

def storeLe32Bytes (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

def storeWords (ws : List UInt32) (n : Nat) : List UInt8 :=
  ((List.range n).map (fun i => storeLe32Bytes (getW ws i))).flatten

def thashRaw32 (key : List UInt8) (tweak : UInt64) : List UInt8 :=
  storeWords (blake3Compress (loadWords key 8) (List.replicate 16 0) tweak 0 FLAGS_THASH) 8

def thash16 (key blk : List UInt8) (blockLen : UInt32) (tweak : UInt64) : List UInt8 :=
  storeWords (blake3Compress (loadWords key 8) (loadWords blk 16) tweak blockLen FLAGS_THASH) 4

def thash32 (key blk : List UInt8) (blockLen : UInt32) (tweak : UInt64) : List UInt8 :=
  storeWords (blake3Compress (loadWords key 8) (loadWords blk 16) tweak blockLen FLAGS_THASH) 8

-- ========================================================================== --
-- 2. All 9 `< 2^58` Pairwise-Disjoint Tweak Domains (Formally Proved!)       --
-- ========================================================================== --

def tWotsChain (l pos c step : Nat) : Nat :=
  (1 <<< 54) ||| (l <<< 49) ||| (pos <<< 9) ||| (c <<< 2) ||| step

def tWotsPrf (l pos pair : Nat) : Nat :=
  (1 <<< 54) ||| (1 <<< 51) ||| (l <<< 49) ||| (pos <<< 7) ||| pair

def tWotsFold (l pos st : Nat) : Nat :=
  (1 <<< 54) ||| (2 <<< 51) ||| (l <<< 49) ||| (pos <<< 6) ||| st

def tForsFold (J st : Nat) : Nat :=
  (1 <<< 54) ||| (3 <<< 51) ||| (J <<< 4) ||| st

def tHtNode (l tree hl h u : Nat) : Nat :=
  let heapSlot := (1 <<< (hl - h)) ||| u
  (1 <<< 54) ||| (4 <<< 51) ||| (l <<< 40) ||| ((tree <<< hl) ||| heapSlot)

def tKdf (dom tag : Nat) : Nat :=
  (1 <<< 54) ||| (5 <<< 51) ||| (dom <<< 47) ||| tag

def tForsPrf (J i pair : Nat) : Nat :=
  (1 <<< 56) ||| (J <<< 15) ||| (i <<< 11) ||| pair

def tForsLeaf (J i g : Nat) : Nat :=
  (2 <<< 56) ||| (J <<< 15) ||| (i <<< 11) ||| g

def tForsNode (J i h u : Nat) : Nat :=
  (3 <<< 56) ||| (J <<< 16) ||| (i <<< 12) ||| (h <<< 9) ||| u

/-- Top 7 bits `[57:51]` uniquely separate all 9 BLINCS tweak domains (pure `Nat.testBit`, 0 `bv_decide`, 0 axioms)! -/
def domainTag (t : Nat) : Nat := t / (2 ^ 51)

private theorem or_lt_pow2 {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : (a ||| b) < 2 ^ k :=
  Nat.or_lt_two_pow ha hb

private theorem shiftLeft_lt_pow2 {a s k : Nat} (ha : a < 2 ^ (k - s)) (hs : s ≤ k) :
    (a <<< s) < 2 ^ k := by
  rw [Nat.shiftLeft_eq]
  calc a * 2 ^ s < 2 ^ (k - s) * 2 ^ s := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos s)
    _ = 2 ^ ((k - s) + s) := (Nat.pow_add 2 (k - s) s).symm
    _ = 2 ^ k := by rw [Nat.sub_add_cancel hs]

private theorem lt_pow2_mono {a m n : Nat} (ha : a < 2 ^ m) (hmn : m ≤ n) : a < 2 ^ n :=
  Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hmn)

private theorem div_pow2_or_hi {lo hi k : Nat} (hlo : lo < 2 ^ k) :
    ((hi <<< k) ||| lo) / 2 ^ k = hi := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h1 : lo.testBit (i + k) = false :=
    Nat.testBit_lt_two_pow (lt_pow2_mono hlo (Nat.le_add_left k i))
  simp [h1]

private theorem testBit_one_ne_zero {k : Nat} (hk : k ≠ 0) : (1 : Nat).testBit k = false :=
  Nat.testBit_lt_two_pow (lt_pow2_mono (by decide : 1 < 2 ^ 1) (by omega))

private theorem hi_tag_51 (n : Nat) : ((1 <<< 54) ||| (n <<< 51)) = ((8 ||| n) <<< 51) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h51 : 51 ≤ i
  · have h8 : (8 : Nat).testBit (i - 51) = (decide (54 ≤ i) && (1 : Nat).testBit (i - 54)) := by
      by_cases hi : i = 54
      · subst hi; decide
      · have hlt : (8 : Nat).testBit (i - 51) = false := by
          have : (8 : Nat) = 1 <<< 3 := rfl
          rw [this, Nat.testBit_shiftLeft]
          by_cases h3 : 3 ≤ i - 51
          · simp [h3, testBit_one_ne_zero (by omega : i - 51 - 3 ≠ 0)]
          · simp [h3]
        by_cases h54 : 54 ≤ i
        · simp [hlt, h54, testBit_one_ne_zero (by omega : i - 54 ≠ 0)]
        · simp [hlt, h54]
    simp [h51, h8]
  · have h54 : ¬ 54 ≤ i := by omega
    simp [h51, h54]

theorem tWotsChain_bound_tag {l pos c step : Nat}
    (hl : l < 4) (hpos : pos < 2 ^ 40) (hc : c < 64) (hs : step < 4) :
    tWotsChain l pos c step < 2 ^ 58 ∧ domainTag (tWotsChain l pos c step) = 8 := by
  have hlo : ((l <<< 49) ||| (pos <<< 9) ||| (c <<< 2) ||| step) < 2 ^ 51 :=
    or_lt_pow2 (or_lt_pow2 (or_lt_pow2
      (shiftLeft_lt_pow2 (by simpa using hl) (by decide))
      (shiftLeft_lt_pow2 (lt_pow2_mono hpos (by decide)) (by decide)))
      (shiftLeft_lt_pow2 (lt_pow2_mono (by simpa using hc : c < 2 ^ 6) (by decide)) (by decide)))
      (lt_pow2_mono (by simpa using hs : step < 2 ^ 2) (by decide))
  have h1 : tWotsChain l pos c step =
      (8 <<< 51) ||| ((l <<< 49) ||| (pos <<< 9) ||| (c <<< 2) ||| step) := by
    unfold tWotsChain
    have h8 : (1 <<< 54) = (8 <<< 51) := by
      have := hi_tag_51 0; rw [Nat.zero_shiftLeft, Nat.or_zero] at this; exact this
    simp only [Nat.or_assoc, h8]
  rw [h1]
  exact ⟨or_lt_pow2 (shiftLeft_lt_pow2 (by decide) (by decide)) (lt_pow2_mono hlo (by decide)), div_pow2_or_hi hlo⟩

theorem tWotsPrf_bound_tag {l pos pair : Nat}
    (hl : l < 4) (hpos : pos < 2 ^ 40) (hp : pair < 32) :
    tWotsPrf l pos pair < 2 ^ 58 ∧ domainTag (tWotsPrf l pos pair) = 9 := by
  have hlo : ((l <<< 49) ||| (pos <<< 7) ||| pair) < 2 ^ 51 :=
    or_lt_pow2 (or_lt_pow2
      (shiftLeft_lt_pow2 (by simpa using hl) (by decide))
      (shiftLeft_lt_pow2 (lt_pow2_mono hpos (by decide)) (by decide)))
      (lt_pow2_mono (by simpa using hp : pair < 2 ^ 5) (by decide))
  have h1 : tWotsPrf l pos pair = (9 <<< 51) ||| ((l <<< 49) ||| (pos <<< 7) ||| pair) := by
    unfold tWotsPrf; rw [hi_tag_51 1]; simp only [Nat.or_assoc]; rfl
  rw [h1]
  exact ⟨or_lt_pow2 (shiftLeft_lt_pow2 (by decide) (by decide)) (lt_pow2_mono hlo (by decide)), div_pow2_or_hi hlo⟩

theorem tWotsFold_bound_tag {l pos st : Nat}
    (hl : l < 4) (hpos : pos < 2 ^ 40) (hst : st < 21) :
    tWotsFold l pos st < 2 ^ 58 ∧ domainTag (tWotsFold l pos st) = 10 := by
  have hlo : ((l <<< 49) ||| (pos <<< 6) ||| st) < 2 ^ 51 :=
    or_lt_pow2 (or_lt_pow2
      (shiftLeft_lt_pow2 (by simpa using hl) (by decide))
      (shiftLeft_lt_pow2 (lt_pow2_mono hpos (by decide)) (by decide)))
      (lt_pow2_mono (by omega : st < 2 ^ 5) (by decide))
  have h1 : tWotsFold l pos st = (10 <<< 51) ||| ((l <<< 49) ||| (pos <<< 6) ||| st) := by
    unfold tWotsFold; rw [hi_tag_51 2]; simp only [Nat.or_assoc]; rfl
  rw [h1]
  exact ⟨or_lt_pow2 (shiftLeft_lt_pow2 (by decide) (by decide)) (lt_pow2_mono hlo (by decide)), div_pow2_or_hi hlo⟩

theorem tForsFold_bound_tag {J st : Nat} (hJ : J < 2 ^ 40) (hst : st < 5) :
    tForsFold J st < 2 ^ 58 ∧ domainTag (tForsFold J st) = 11 := by
  have hlo : ((J <<< 4) ||| st) < 2 ^ 51 :=
    or_lt_pow2
      (shiftLeft_lt_pow2 (lt_pow2_mono hJ (by decide)) (by decide))
      (lt_pow2_mono (by omega : st < 2 ^ 3) (by decide))
  have h1 : tForsFold J st = (11 <<< 51) ||| ((J <<< 4) ||| st) := by
    unfold tForsFold; rw [hi_tag_51 3]; simp only [Nat.or_assoc]; rfl
  rw [h1]
  exact ⟨or_lt_pow2 (shiftLeft_lt_pow2 (by decide) (by decide)) (lt_pow2_mono hlo (by decide)), div_pow2_or_hi hlo⟩

theorem tHtNode_bound_tag {l tree hl h u : Nat}
    (hl_r : l < 4) (hslot : ((tree <<< hl) ||| ((1 <<< (hl - h)) ||| u)) < 2 ^ 40) :
    tHtNode l tree hl h u < 2 ^ 58 ∧ domainTag (tHtNode l tree hl h u) = 12 := by
  have hlo : ((l <<< 40) ||| ((tree <<< hl) ||| ((1 <<< (hl - h)) ||| u))) < 2 ^ 51 :=
    or_lt_pow2
      (shiftLeft_lt_pow2 (lt_pow2_mono (by simpa using hl_r : l < 2 ^ 2) (by decide)) (by decide))
      (lt_pow2_mono hslot (by decide))
  have h1 : tHtNode l tree hl h u =
      (12 <<< 51) ||| ((l <<< 40) ||| ((tree <<< hl) ||| ((1 <<< (hl - h)) ||| u))) := by
    unfold tHtNode; rw [hi_tag_51 4]; simp only [Nat.or_assoc]; rfl
  rw [h1]
  exact ⟨or_lt_pow2 (shiftLeft_lt_pow2 (by decide) (by decide)) (lt_pow2_mono hlo (by decide)), div_pow2_or_hi hlo⟩

theorem tKdf_bound_tag {dom tag : Nat} (hd : dom < 16) (ht : tag < 16) :
    tKdf dom tag < 2 ^ 58 ∧ domainTag (tKdf dom tag) = 13 := by
  have hlo : ((dom <<< 47) ||| tag) < 2 ^ 51 :=
    or_lt_pow2
      (shiftLeft_lt_pow2 (by simpa using hd) (by decide))
      (lt_pow2_mono (by simpa using ht : tag < 2 ^ 4) (by decide))
  have h1 : tKdf dom tag = (13 <<< 51) ||| ((dom <<< 47) ||| tag) := by
    unfold tKdf; rw [hi_tag_51 5]; simp only [Nat.or_assoc]; rfl
  rw [h1]
  exact ⟨or_lt_pow2 (shiftLeft_lt_pow2 (by decide) (by decide)) (lt_pow2_mono hlo (by decide)), div_pow2_or_hi hlo⟩

theorem tForsPrf_bound_tag {J i pair : Nat} (hJ : J < 2 ^ 40) (hi : i < 16) (hp : pair < 128) :
    tForsPrf J i pair < 2 ^ 58 ∧ tForsPrf J i pair / 2 ^ 56 = 1 := by
  have hlo : ((J <<< 15) ||| (i <<< 11) ||| pair) < 2 ^ 56 :=
    or_lt_pow2 (or_lt_pow2
      (shiftLeft_lt_pow2 (lt_pow2_mono hJ (by decide)) (by decide))
      (shiftLeft_lt_pow2 (lt_pow2_mono (by simpa using hi : i < 2 ^ 4) (by decide)) (by decide)))
      (lt_pow2_mono (by simpa using hp : pair < 2 ^ 7) (by decide))
  have h1 : tForsPrf J i pair = (1 <<< 56) ||| ((J <<< 15) ||| (i <<< 11) ||| pair) := by
    unfold tForsPrf; simp only [Nat.or_assoc]
  rw [h1]
  exact ⟨or_lt_pow2 (shiftLeft_lt_pow2 (by decide) (by decide)) (lt_pow2_mono hlo (by decide)), div_pow2_or_hi hlo⟩

theorem tForsLeaf_bound_tag {J i g : Nat} (hJ : J < 2 ^ 40) (hi : i < 16) (hg : g < 256) :
    tForsLeaf J i g < 2 ^ 58 ∧ tForsLeaf J i g / 2 ^ 56 = 2 := by
  have hlo : ((J <<< 15) ||| (i <<< 11) ||| g) < 2 ^ 56 :=
    or_lt_pow2 (or_lt_pow2
      (shiftLeft_lt_pow2 (lt_pow2_mono hJ (by decide)) (by decide))
      (shiftLeft_lt_pow2 (lt_pow2_mono (by simpa using hi : i < 2 ^ 4) (by decide)) (by decide)))
      (lt_pow2_mono (by simpa using hg : g < 2 ^ 8) (by decide))
  have h1 : tForsLeaf J i g = (2 <<< 56) ||| ((J <<< 15) ||| (i <<< 11) ||| g) := by
    unfold tForsLeaf; simp only [Nat.or_assoc]
  rw [h1]
  exact ⟨or_lt_pow2 (shiftLeft_lt_pow2 (by decide) (by decide)) (lt_pow2_mono hlo (by decide)), div_pow2_or_hi hlo⟩

theorem tForsNode_bound_tag {J i h u : Nat} (hJ : J < 2 ^ 40) (hi : i < 16) (hh : h < 8) (hu : u < 64) :
    tForsNode J i h u < 2 ^ 58 ∧ tForsNode J i h u / 2 ^ 56 = 3 := by
  have hlo : ((J <<< 16) ||| (i <<< 12) ||| (h <<< 9) ||| u) < 2 ^ 56 :=
    or_lt_pow2 (or_lt_pow2 (or_lt_pow2
      (shiftLeft_lt_pow2 (lt_pow2_mono hJ (by decide)) (by decide))
      (shiftLeft_lt_pow2 (lt_pow2_mono (by simpa using hi : i < 2 ^ 4) (by decide)) (by decide)))
      (shiftLeft_lt_pow2 (lt_pow2_mono (by simpa using hh : h < 2 ^ 3) (by decide)) (by decide)))
      (lt_pow2_mono (by simpa using hu : u < 2 ^ 6) (by decide))
  have h1 : tForsNode J i h u = (3 <<< 56) ||| ((J <<< 16) ||| (i <<< 12) ||| (h <<< 9) ||| u) := by
    unfold tForsNode; simp only [Nat.or_assoc]
  rw [h1]
  exact ⟨or_lt_pow2 (shiftLeft_lt_pow2 (by decide) (by decide)) (lt_pow2_mono hlo (by decide)), div_pow2_or_hi hlo⟩

/-- Corollary: Every domain in `{8..13}` (`prefix 00`) is disjoint from `{FORS_PRF, FORS_LEAF, FORS_NODE}` (`prefixes 01, 10, 11`). -/
theorem prefix00_ne_prefix_nonzero {t1 t2 : Nat} (h1 : domainTag t1 < 32) (h2 : 1 ≤ t2 / 2 ^ 56) :
    t1 ≠ t2 := by
  intro heq; subst heq
  have hdiv : t1 / 2 ^ 56 = domainTag t1 / 32 := by
    unfold domainTag
    rw [Nat.div_div_eq_div_mul]
    rfl
  omega

-- ========================================================================== --
-- 3. Pure Mathematical 26-bit `shape4`, QuadFold16 (5), QuadFold64 (21), ... --
-- ========================================================================== --

def validShape4 (v : UInt32) : Bool :=
  if (v >>> 26) != 0 then false
  else
    let d := (v &&& 3).toNat + 1
    let h0 := ((v >>> 2) &&& 63).toNat
    let h1 := ((v >>> 8) &&& 63).toNat
    let h2 := ((v >>> 14) &&& 63).toNat
    let h3 := ((v >>> 20) &&& 63).toNat
    let ok0 := decide (1 ≤ h0 ∧ h0 ≤ 40)
    let ok1 := if 1 < d then decide (1 ≤ h1 ∧ h1 ≤ 40) else decide (h1 = 0)
    let ok2 := if 2 < d then decide (1 ≤ h2 ∧ h2 ≤ 40) else decide (h2 = 0)
    let ok3 := if 3 < d then decide (1 ≤ h3 ∧ h3 ≤ 40) else decide (h3 = 0)
    let H := h0 + h1 + h2 + h3
    ok0 && ok1 && ok2 && ok3 && decide (8 ≤ H ∧ H ≤ 40)

def pad16 (a : List UInt8) : List UInt8 := a ++ List.replicate 48 0
def padPair (a b : List UInt8) : List UInt8 := a ++ b ++ List.replicate 32 0
def padQuad (a b c d : List UInt8) : List UInt8 := a ++ b ++ c ++ d

/-- Pure mathematical 5-call `QuadFold16` (`FORS_FOLD`). -/
def quadFold16 (p : List UInt8) (roots : Nat → List UInt8) (J : Nat) : List UInt8 :=
  let a := fun q =>
    thash16 p (padQuad (roots (4*q)) (roots (4*q+1)) (roots (4*q+2)) (roots (4*q+3))) 64
      (UInt64.ofNat (tForsFold J q))
  thash16 p (padQuad (a 0) (a 1) (a 2) (a 3)) 64 (UInt64.ofNat (tForsFold J 4))

/-- Pure mathematical 21-call 3-level `QuadFold64` (`WOTS_FOLD`, st = 0..15, 16..19, 20). -/
def wotsFold64 (p : List UInt8) (ys : Nat → List UInt8) (l pos : Nat) : List UInt8 :=
  let a := fun q =>
    thash16 p (padQuad (ys (4*q)) (ys (4*q+1)) (ys (4*q+2)) (ys (4*q+3))) 64
      (UInt64.ofNat (tWotsFold l pos q))
  let b := fun r =>
    thash16 p (padQuad (a (4*r)) (a (4*r+1)) (a (4*r+2)) (a (4*r+3))) 64
      (UInt64.ofNat (tWotsFold l pos (16 + r)))
  thash16 p (padQuad (b 0) (b 1) (b 2) (b 3)) 64 (UInt64.ofNat (tWotsFold l pos 20))

end BlincsSpec
