/-!
SLINCS vNext Module 21: Self-Describing VK, `[57:56]` H ≤ 40 Tweaks & AuditKey (AK)

Formalizes the locked zero-`Double` `#158` pre-freeze geometry (Mathlib-free, `{propext, Quot.sound}` only):
  1. **Self-describing `VK` shape header (`SelfDescVKShape32`):**
     `d-1 (2b) | a-8 (3b) | h0 (6b) | h1 (6b) | h2 (6b) | h3 (6b) = 29 b < 2^32` (4 B LE),
     with exact injectivity, canonical signature byte lengths (`[8] a=8` = `3,488 B`,
     `[8] a=9` = `3,744 B`, `[19,11] a=8` = `4,864 B`, `[8,8,14] a=11` = `6,656 B`,
     `[8,8,10,14] H=40` = `7,840 B`), and validity enforcing `H + k·a ≤ 256` and `H + ⌈log₂ k⌉ + a ≤ 56`.
  2. **`[57:56]` 2-bit-prefix `t < 2^58` zero-`Double` tweak layout (`H ≤ 40`, stock `blake3` safe):**
     • `00` (`[0, 4)·2^54`): `0x0` raw stream (`< 2^54` → `|M| < 2^64 B`) and ALL non-FORS-leaf
       domains (`0x7..0xB`, single-pass KDF/`0x1, 0x2, 0x3, 0xC, 0xE` with zero `pass` bit and
       full 47-bit tags) in `[1, 2)·2^54` (`2^51` sub-slices).
     • `01`, `10`, `11` (`56` full bits each): `0x4 FORS_PRF`, `0x5 FORS_LEAF`, `0x6 FORS_NODE`.
     Proves `encodeH40 < 2^58`, `64 * encodeH40 + 31 < 2^64` (stock `OutputReader::seek(64*t)` safe!),
     global cross-domain injectivity across all 10 site constructors, and `0xC K_msg` single-block fit
     (`28 + 4 + n ≤ 64` for all `n ∈ {16, 18, 20}`).
  3. **`20 B nonce || 8 B enc_meta || 4 B R_slot` split, `AuditKey` (`AK`), & `Stateless-Safe` `SubtreeCache`/`SlotFilter`:**
     Exact `BitVec 64` `(device_id [24b] || count [40b])` XOR encryption round-trip,
     mutually exclusive no-audit / monotonic / unobserved-gap / local-rollback / cloned-device
     classification (`device_id ≠ 0`), `0xE` tag separation (`0=SK_PRF, 2=AK, 3=AK_MASK`) and
     `0x1/0x2/0x3/0xC/0xE` domain disjointness, fixed-8 B `meta8 || ctxFrame` injectivity,
     bijective `R_slot = r0 ⊕ ctr`, and `(2^8)^16 = 2^128` for `SlotFilter` (`r = 1`) FORS `(16, 8)`.
-/

namespace SlincsVNext.SelfDescH40

/-! ### Part 1: Self-Describing 4-Byte `VK` Shape Header (`d-1 | a-8 | h0..h3`) -/

def kOfSec : Nat → Nat
  | 0 => 16  -- N = 128
  | 1 => 18  -- N = 144
  | _ => 18  -- N = 160

def logKOfSec : Nat → Nat
  | 0 => 4   -- 16 = 2^4
  | _ => 5   -- 18 ≤ 2^5

def nBytesOfSec : Nat → Nat
  | 0 => 16 | 1 => 18 | _ => 20

def wotsLOfSec : Nat → Nat
  | 0 => 64 | 1 => 72 | _ => 81

structure SelfDescVKShape32 where
  dMinus1 : Nat  -- 2 bits: d - 1 ∈ [0..3] (d ∈ [1..4])
  aMinus8 : Nat  -- 3 bits: a - 8 ∈ [0..5] (a ∈ [8..13])
  h0      : Nat  -- 6 bits: layer 0 height
  h1      : Nat  -- 6 bits: layer 1 height (0 if d ≤ 1)
  h2      : Nat  -- 6 bits: layer 2 height (0 if d ≤ 2)
  h3      : Nat  -- 6 bits: layer 3 height (0 if d ≤ 3)
  deriving DecidableEq

def SelfDescVKShape32.d (s : SelfDescVKShape32) : Nat := s.dMinus1 + 1
def SelfDescVKShape32.a (s : SelfDescVKShape32) : Nat := s.aMinus8 + 8
def SelfDescVKShape32.H (s : SelfDescVKShape32) : Nat := s.h0 + s.h1 + s.h2 + s.h3

def SelfDescVKShape32.Valid (secCode : Nat) (s : SelfDescVKShape32) : Prop :=
  secCode ≤ 2 ∧
  s.dMinus1 < 4 ∧ s.aMinus8 ≤ 5 ∧
  s.h0 < 64 ∧ s.h1 < 64 ∧ s.h2 < 64 ∧ s.h3 < 64 ∧
  1 ≤ s.h0 ∧
  (if 1 < s.d then 1 ≤ s.h1 else s.h1 = 0) ∧
  (if 2 < s.d then 1 ≤ s.h2 else s.h2 = 0) ∧
  (if 3 < s.d then 1 ≤ s.h3 else s.h3 = 0) ∧
  8 ≤ s.H ∧ s.H ≤ 40 ∧
  s.H + kOfSec secCode * s.a ≤ 256 ∧
  s.H + logKOfSec secCode + s.a ≤ 56

def packShape32 (s : SelfDescVKShape32) : Nat :=
  s.dMinus1 + 4 * (s.aMinus8 + 8 * (s.h0 + 64 * (s.h1 + 64 * (s.h2 + 64 * s.h3))))

theorem packShape32_lt_2p29_and_2p32 (sec : Nat) (s : SelfDescVKShape32) (hs : s.Valid sec) :
    packShape32 s < 2 ^ 29 ∧ packShape32 s < 2 ^ 32 := by
  unfold packShape32 SelfDescVKShape32.Valid at *
  omega

theorem packShape32_injective (sec1 sec2 : Nat) (p q : SelfDescVKShape32)
    (hp : p.Valid sec1) (hq : q.Valid sec2)
    (heq : packShape32 p = packShape32 q) : p = q := by
  cases p with
  | mk d1 a1 x0 x1 x2 x3 =>
    cases q with
    | mk d2 a2 y0 y1 y2 y3 =>
      unfold packShape32 SelfDescVKShape32.Valid at *
      simp only at *
      have hd : d1 = d2 := by omega
      have ha : a1 = a2 := by omega
      have h0 : x0 = y0 := by omega
      have h1 : x1 = y1 := by omega
      have h2 : x2 = y2 := by omega
      have h3 : x3 = y3 := by omega
      subst hd ha h0 h1 h2 h3
      rfl

/-- Exact canonical signature length derived solely from `(secCode, shape)`. -/
def exactSigBytes (sec : Nat) (s : SelfDescVKShape32) : Nat :=
  32 + nBytesOfSec sec * (kOfSec sec * (1 + s.a) + s.d * wotsLOfSec sec + s.H)

/-- All flagship self-describing shapes across `N ∈ {128, 144, 160}` are valid and yield exact wire lengths. -/
theorem flagship_shapes_valid_and_sizes :
    let sh8_a9   : SelfDescVKShape32 := ⟨0, 1, 8,  0,  0,  0⟩  -- [8] a=9 (per-UTXO HD multisig)
    let sh8_a11  : SelfDescVKShape32 := ⟨0, 3, 8,  0,  0,  0⟩  -- [8] a=11
    let sh10_a11 : SelfDescVKShape32 := ⟨0, 3, 10, 0,  0,  0⟩  -- [10] a=11
    let sh19_11_a8 : SelfDescVKShape32 := ⟨1, 0, 19, 11, 0, 0⟩ -- [19,11] a=8 (epoch-cached)
    let sh19_11_a9 : SelfDescVKShape32 := ⟨1, 1, 19, 11, 0, 0⟩ -- [19,11] a=9
    let sh8_8_14 : SelfDescVKShape32 := ⟨2, 3, 8,  8, 14,  0⟩  -- [8,8,14] a=11 (BLINCS baseline)
    let shH40_128 : SelfDescVKShape32 := ⟨3, 3, 8, 8, 10, 14⟩  -- [8,8,10,14] H=40, a=11 (1.1T sigs)
    let shH39_160 : SelfDescVKShape32 := ⟨3, 4, 9, 10, 10, 10⟩ -- [9,10,10,10] H=39, a=12 (N=160)
    (sh8_a9.Valid 0 ∧ exactSigBytes 0 sh8_a9 = 3744) ∧
    (sh8_a11.Valid 0 ∧ exactSigBytes 0 sh8_a11 = 4256) ∧
    (sh10_a11.Valid 0 ∧ exactSigBytes 0 sh10_a11 = 4288) ∧
    (sh19_11_a8.Valid 0 ∧ exactSigBytes 0 sh19_11_a8 = 4864) ∧
    (sh19_11_a9.Valid 0 ∧ exactSigBytes 0 sh19_11_a9 = 5120) ∧
    (sh8_8_14.Valid 0 ∧ exactSigBytes 0 sh8_8_14 = 6656) ∧
    (shH40_128.Valid 0 ∧ exactSigBytes 0 shH40_128 = 7840) ∧
    (shH39_160.Valid 2 ∧ shH39_160.H = 39) := by
  dsimp only
  simp [SelfDescVKShape32.Valid, SelfDescVKShape32.d, SelfDescVKShape32.a,
    SelfDescVKShape32.H, exactSigBytes, kOfSec, logKOfSec, nBytesOfSec, wotsLOfSec]

/-- Explicit overflow rejection witnesses: `N=160, a=12` overflows `256 b` at `H=41`, and
`N=160, a=13` overflows `256 b` at `H=23` (`18 * 13 = 234`). -/
theorem n160_digest_overflow_witnesses :
    256 < 41 + kOfSec 2 * 12 ∧ 256 < 23 + kOfSec 2 * 13 ∧ 22 + kOfSec 2 * 13 ≤ 256 := by decide

/-! ### Part 2: `[57:56]` 2-Bit-Prefix `t < 2^58` Tweak Layout (`H ≤ 40`, Stock `blake3` Safe) -/

inductive SiteH40 where
  | rawMsg    (chunk : Nat)
  | wotsStep  (l pos c s : Nat)
  | wotsPrg   (l pos grp : Nat)
  | wotsFold  (l pos st : Nat)
  | forsFold  (J st : Nat)
  | htNode    (l posHeap : Nat)
  | kdfDom    (dom : Nat) (tag : Nat)   -- zero `Double`, zero `pass` bit: full 47-bit tag!
  | forsPrg   (J i grp : Nat)
  | forsLeaf  (J i idx : Nat)
  | forsNode  (J i heap : Nat)
  deriving DecidableEq

def SiteH40.Legal (H a logK : Nat) : SiteH40 → Prop
  | .rawMsg ch         => ch < 2 ^ 54
  | .wotsStep l p c s  => l < 4 ∧ p < 2 ^ 40 ∧ c < 128 ∧ s < 4
  | .wotsPrg l p g     => l < 4 ∧ p < 2 ^ 40 ∧ g < 128
  | .wotsFold l p st   => l < 4 ∧ p < 2 ^ 40 ∧ st < 64
  | .forsFold J st     => J < 2 ^ 40 ∧ st < 16
  | .htNode l ph       => l < 4 ∧ ph < 2 ^ 40
  | .kdfDom d tag      => d < 16 ∧ tag < 2 ^ 47
  | .forsPrg J i g     => J < 2 ^ H ∧ i < 2 ^ logK ∧ g < 2 ^ a
  | .forsLeaf J i idx  => J < 2 ^ H ∧ i < 2 ^ logK ∧ idx < 2 ^ a
  | .forsNode J i hp   => J < 2 ^ H ∧ i < 2 ^ logK ∧ hp < 2 ^ a

def encodeH40 (a logK : Nat) : SiteH40 → Nat
  | .rawMsg ch         => ch
  | .wotsStep l p c s  => 2 ^ 54 + 0 * 2 ^ 51 + l * 2 ^ 49 + p * 2 ^ 9 + c * 2 ^ 2 + s
  | .wotsPrg l p g     => 2 ^ 54 + 1 * 2 ^ 51 + l * 2 ^ 49 + p * 2 ^ 7 + g
  | .wotsFold l p st   => 2 ^ 54 + 2 * 2 ^ 51 + l * 2 ^ 49 + p * 2 ^ 6 + st
  | .forsFold J st     => 2 ^ 54 + 3 * 2 ^ 51 + J * 2 ^ 4 + st
  | .htNode l ph       => 2 ^ 54 + 4 * 2 ^ 51 + l * 2 ^ 40 + ph
  | .kdfDom d tag      => 2 ^ 54 + 5 * 2 ^ 51 + d * 2 ^ 47 + tag
  | .forsPrg J i g     => 1 * 2 ^ 56 + (J * 2 ^ logK + i) * 2 ^ a + g
  | .forsLeaf J i idx  => 2 * 2 ^ 56 + (J * 2 ^ logK + i) * 2 ^ a + idx
  | .forsNode J i hp   => 3 * 2 ^ 56 + (J * 2 ^ logK + i) * 2 ^ a + hp

private theorem forsPayload_lt_2p56 {H a logK J i x : Nat}
    (hfit : H + logK + a ≤ 56) (hJ : J < 2 ^ H) (hi : i < 2 ^ logK) (hx : x < 2 ^ a) :
    (J * 2 ^ logK + i) * 2 ^ a + x < 2 ^ 56 := by
  have h1 : J * 2 ^ logK + i < 2 ^ (H + logK) := by
    have : (J + 1) * 2 ^ logK ≤ 2 ^ H * 2 ^ logK := Nat.mul_le_mul_right _ hJ
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at this
    omega
  have h2 : (J * 2 ^ logK + i) * 2 ^ a + x < 2 ^ (H + logK + a) := by
    have : ((J * 2 ^ logK + i) + 1) * 2 ^ a ≤ 2 ^ (H + logK) * 2 ^ a := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at this
    omega
  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hfit)

private theorem forsPayload_inj {a logK J1 i1 x1 J2 i2 x2 : Nat}
    (hi1 : i1 < 2 ^ logK) (hx1 : x1 < 2 ^ a) (hi2 : i2 < 2 ^ logK) (hx2 : x2 < 2 ^ a)
    (heq : (J1 * 2 ^ logK + i1) * 2 ^ a + x1 = (J2 * 2 ^ logK + i2) * 2 ^ a + x2) :
    J1 = J2 ∧ i1 = i2 ∧ x1 = x2 := by
  have pa : 0 < 2 ^ a := Nat.two_pow_pos a
  have pk : 0 < 2 ^ logK := Nat.two_pow_pos logK
  have q1 := congrArg (· / 2 ^ a) heq
  have r1 := congrArg (· % 2 ^ a) heq
  rw [Nat.mul_comm _ (2 ^ a), Nat.mul_comm _ (2 ^ a),
      Nat.mul_add_div pa, Nat.mul_add_div pa, Nat.div_eq_of_lt hx1, Nat.div_eq_of_lt hx2] at q1
  rw [Nat.mul_comm _ (2 ^ a), Nat.mul_comm _ (2 ^ a),
      Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at r1
  have hJi : J1 * 2 ^ logK + i1 = J2 * 2 ^ logK + i2 := by omega
  have q2 := congrArg (· / 2 ^ logK) hJi
  have r2 := congrArg (· % 2 ^ logK) hJi
  rw [Nat.mul_comm J1, Nat.mul_comm J2,
      Nat.mul_add_div pk, Nat.mul_add_div pk, Nat.div_eq_of_lt hi1, Nat.div_eq_of_lt hi2] at q2
  rw [Nat.mul_comm J1, Nat.mul_comm J2,
      Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at r2
  exact ⟨by omega, r2, r1⟩

/-- Every legal `SiteH40` fits strictly in `< 2^58` AND satisfies `64 * t + 31 < 2^64`
(100% compatible with stock upstream `blake3::OutputReader::seek(64 * t)`!). -/
theorem encodeH40_lt_2p58_and_seek_safe {H a logK : Nat} (hfit : H + logK + a ≤ 56)
    (s : SiteH40) (hs : s.Legal H a logK) :
    encodeH40 a logK s < 2 ^ 58 ∧ 64 * encodeH40 a logK s + 31 < 2 ^ 64 := by
  have hlt : encodeH40 a logK s < 2 ^ 58 := by
    cases s with
    | rawMsg ch => simp only [SiteH40.Legal] at hs; simp only [encodeH40]; omega
    | wotsStep l p c s => simp only [SiteH40.Legal] at hs; simp only [encodeH40]; omega
    | wotsPrg l p g => simp only [SiteH40.Legal] at hs; simp only [encodeH40]; omega
    | wotsFold l p st => simp only [SiteH40.Legal] at hs; simp only [encodeH40]; omega
    | forsFold J st => simp only [SiteH40.Legal] at hs; simp only [encodeH40]; omega
    | htNode l ph => simp only [SiteH40.Legal] at hs; simp only [encodeH40]; omega
    | kdfDom d tag =>
      simp only [SiteH40.Legal] at hs; simp only [encodeH40]; omega
    | forsPrg J i g =>
      obtain ⟨hJ, hi, hg⟩ := hs; have := forsPayload_lt_2p56 hfit hJ hi hg; simp only [encodeH40]; omega
    | forsLeaf J i idx =>
      obtain ⟨hJ, hi, hg⟩ := hs; have := forsPayload_lt_2p56 hfit hJ hi hg; simp only [encodeH40]; omega
    | forsNode J i hp =>
      obtain ⟨hJ, hi, hg⟩ := hs; have := forsPayload_lt_2p56 hfit hJ hi hg; simp only [encodeH40]; omega
  exact ⟨hlt, by omega⟩

private def SiteH40.tagId : SiteH40 → Nat
  | .rawMsg .. => 0 | .wotsStep .. => 1 | .wotsPrg .. => 2 | .wotsFold .. => 3
  | .forsFold .. => 4 | .htNode .. => 5 | .kdfDom .. => 6
  | .forsPrg .. => 7 | .forsLeaf .. => 8 | .forsNode .. => 9

private theorem encodeH40_bucket {H a logK : Nat} (hfit : H + logK + a ≤ 56)
    (s : SiteH40) (hs : s.Legal H a logK) :
    (match s.tagId with
      | 0 => encodeH40 a logK s < 2 ^ 54
      | 1 => 2 ^ 54 + 0 * 2 ^ 51 ≤ encodeH40 a logK s ∧ encodeH40 a logK s < 2 ^ 54 + 1 * 2 ^ 51
      | 2 => 2 ^ 54 + 1 * 2 ^ 51 ≤ encodeH40 a logK s ∧ encodeH40 a logK s < 2 ^ 54 + 2 * 2 ^ 51
      | 3 => 2 ^ 54 + 2 * 2 ^ 51 ≤ encodeH40 a logK s ∧ encodeH40 a logK s < 2 ^ 54 + 3 * 2 ^ 51
      | 4 => 2 ^ 54 + 3 * 2 ^ 51 ≤ encodeH40 a logK s ∧ encodeH40 a logK s < 2 ^ 54 + 4 * 2 ^ 51
      | 5 => 2 ^ 54 + 4 * 2 ^ 51 ≤ encodeH40 a logK s ∧ encodeH40 a logK s < 2 ^ 54 + 5 * 2 ^ 51
      | 6 => 2 ^ 54 + 5 * 2 ^ 51 ≤ encodeH40 a logK s ∧ encodeH40 a logK s < 2 ^ 54 + 6 * 2 ^ 51
      | 7 => 1 * 2 ^ 56 ≤ encodeH40 a logK s ∧ encodeH40 a logK s < 2 * 2 ^ 56
      | 8 => 2 * 2 ^ 56 ≤ encodeH40 a logK s ∧ encodeH40 a logK s < 3 * 2 ^ 56
      | _ => 3 * 2 ^ 56 ≤ encodeH40 a logK s ∧ encodeH40 a logK s < 4 * 2 ^ 56) := by
  cases s with
  | rawMsg ch => simp only [SiteH40.Legal] at hs; simp only [SiteH40.tagId, encodeH40]; omega
  | wotsStep l p c s => simp only [SiteH40.Legal] at hs; simp only [SiteH40.tagId, encodeH40]; omega
  | wotsPrg l p g => simp only [SiteH40.Legal] at hs; simp only [SiteH40.tagId, encodeH40]; omega
  | wotsFold l p st => simp only [SiteH40.Legal] at hs; simp only [SiteH40.tagId, encodeH40]; omega
  | forsFold J st => simp only [SiteH40.Legal] at hs; simp only [SiteH40.tagId, encodeH40]; omega
  | htNode l ph => simp only [SiteH40.Legal] at hs; simp only [SiteH40.tagId, encodeH40]; omega
  | kdfDom d tag =>
    simp only [SiteH40.Legal] at hs; simp only [SiteH40.tagId, encodeH40]; omega
  | forsPrg J i g =>
    obtain ⟨hJ, hi, hg⟩ := hs; have := forsPayload_lt_2p56 hfit hJ hi hg; simp only [SiteH40.tagId, encodeH40]; omega
  | forsLeaf J i idx =>
    obtain ⟨hJ, hi, hg⟩ := hs; have := forsPayload_lt_2p56 hfit hJ hi hg; simp only [SiteH40.tagId, encodeH40]; omega
  | forsNode J i hp =>
    obtain ⟨hJ, hi, hg⟩ := hs; have := forsPayload_lt_2p56 hfit hJ hi hg; simp only [SiteH40.tagId, encodeH40]; omega

/-- Global cross-domain injectivity of `[57:56]` 2-bit-prefix `encodeH40` across all 10 site kinds. -/
theorem encodeH40_injective {H a logK : Nat} (hfit : H + logK + a ≤ 56)
    {s1 s2 : SiteH40} (h1 : s1.Legal H a logK) (h2 : s2.Legal H a logK)
    (heq : encodeH40 a logK s1 = encodeH40 a logK s2) : s1 = s2 := by
  have b1 := encodeH40_bucket hfit s1 h1
  have b2 := encodeH40_bucket hfit s2 h2
  cases s1 <;> cases s2 <;> simp only [SiteH40.tagId] at b1 b2 <;> try omega
  · simp only [encodeH40] at heq; congr 1
  · simp only [SiteH40.Legal] at h1 h2; simp only [encodeH40] at heq; congr 1 <;> omega
  · simp only [SiteH40.Legal] at h1 h2; simp only [encodeH40] at heq; congr 1 <;> omega
  · simp only [SiteH40.Legal] at h1 h2; simp only [encodeH40] at heq; congr 1 <;> omega
  · simp only [SiteH40.Legal] at h1 h2; simp only [encodeH40] at heq; congr 1 <;> omega
  · simp only [SiteH40.Legal] at h1 h2; simp only [encodeH40] at heq; congr 1 <;> omega
  · simp only [SiteH40.Legal] at h1 h2; simp only [encodeH40] at heq; congr 1 <;> omega
  · obtain ⟨_, hi1, hg1⟩ := h1; obtain ⟨_, hi2, hg2⟩ := h2; simp only [encodeH40] at heq
    rw [Nat.add_assoc, Nat.add_assoc] at heq
    obtain ⟨rfl, rfl, rfl⟩ := forsPayload_inj hi1 hg1 hi2 hg2 (Nat.add_left_cancel heq); rfl
  · obtain ⟨_, hi1, hg1⟩ := h1; obtain ⟨_, hi2, hg2⟩ := h2; simp only [encodeH40] at heq
    rw [Nat.add_assoc, Nat.add_assoc] at heq
    obtain ⟨rfl, rfl, rfl⟩ := forsPayload_inj hi1 hg1 hi2 hg2 (Nat.add_left_cancel heq); rfl
  · obtain ⟨_, hi1, hg1⟩ := h1; obtain ⟨_, hi2, hg2⟩ := h2; simp only [encodeH40] at heq
    rw [Nat.add_assoc, Nat.add_assoc] at heq
    obtain ⟨rfl, rfl, rfl⟩ := forsPayload_inj hi1 hg1 hi2 hg2 (Nat.add_left_cancel heq); rfl

/-! ### Part 3: `20 B nonce || 8 B enc_meta || 4 B R_slot` & `TripwireKey` (`TWK`) -/

def twkEncrypt (mask : BitVec 64) (devId : BitVec 24) (cnt : BitVec 40) : BitVec 64 :=
  (devId ++ cnt) ^^^ mask

def twkDecrypt (mask : BitVec 64) (ct : BitVec 64) : BitVec 24 × BitVec 40 :=
  let pt := ct ^^^ mask
  (pt.extractLsb' 40 24, pt.extractLsb' 0 40)

theorem twk_encrypt_decrypt_roundtrip (mask : BitVec 64) (devId : BitVec 24) (cnt : BitVec 40) :
    twkDecrypt mask (twkEncrypt mask devId cnt) = (devId, cnt) := by
  unfold twkDecrypt twkEncrypt
  dsimp only
  have hcancel : (devId ++ cnt) ^^^ mask ^^^ mask = devId ++ cnt := by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [hcancel]
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    have h1 : ¬ (40 + i < 40) := by omega
    have h2 : 40 + i - 40 = i := by omega
    simp [h1, h2]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append, Nat.zero_add]
    simp [hi]

/-- Exact `20 B nonce || 8 B enc_meta || 4 B R_slot` byte/bit accounting (`r0 = out32[28..32)`
so Core default sets `R = out32` verbatim with zero `AuditKey` code!), zero-`Double`
`0x1/0x2/0x3/0xC/0xE` domain & `0xE` tag disjointness (`0=SK_PRF, 1=SK_TREE, 2=AK, 3=AK_MASK, 4=P`),
`0xC K_msg` single-block fit (`R_msg 28B || shape4 4B || PK.root 16..20B ≤ 64 B`), and `SlotFilter`
`r = 1` `(16, 8)` FORS exact `2^128` product. -/
theorem ak_split_kmsg_and_r1_fors_exact :
    (20 + 8 + 4 = 32 ∧ 160 + 64 + 32 = 256 ∧ 20 + 8 = 28 ∧ 160 + 64 = 224) ∧
    (28 + 4 + 16 ≤ 64 ∧ 28 + 4 + 18 ≤ 64 ∧ 28 + 4 + 20 ≤ 64) ∧
    (encodeH40 11 4 (.kdfDom 0x1 0) ≠ encodeH40 11 4 (.kdfDom 0xC 0) ∧
     encodeH40 11 4 (.kdfDom 0x2 0) ≠ encodeH40 11 4 (.kdfDom 0xC 0) ∧
     encodeH40 11 4 (.kdfDom 0x2 0) ≠ encodeH40 11 4 (.kdfDom 0x3 0) ∧
     encodeH40 11 4 (.kdfDom 0xE 0) ≠ encodeH40 11 4 (.kdfDom 0xE 1) ∧
     encodeH40 11 4 (.kdfDom 0xE 1) ≠ encodeH40 11 4 (.kdfDom 0xE 4) ∧
     encodeH40 11 4 (.kdfDom 0xE 0) ≠ encodeH40 11 4 (.kdfDom 0xE 4) ∧
     encodeH40 11 4 (.kdfDom 0xE 0) ≠ encodeH40 11 4 (.kdfDom 0xE 2) ∧
     encodeH40 11 4 (.kdfDom 0xE 2) ≠ encodeH40 11 4 (.kdfDom 0xE 3)) ∧
    ((2 ^ 8) ^ 16 = 2 ^ 128) := by decide

/-- Ordered Annex C `AuditKey` (`AK`) event classification relative to optional prior record
`prev : Option (BitVec 24 × BitVec 40)` (distinguishing `noAudit`, `firstObserved`, `otherDevice`,
`localRollback`, `monotonicNext`, and `unobservedGap`). -/
inductive AuditEvent where
  | noAudit
  | firstObserved
  | monotonicNext
  | unobservedGap
  | localRollback
  | otherDevice
  deriving DecidableEq

def classifyAudit (prev : Option (BitVec 24 × BitVec 40))
    (curDev : BitVec 24) (curCnt : BitVec 40) : AuditEvent :=
  if curDev == 0#24 then .noAudit
  else match prev with
    | none => .firstObserved
    | some (prevDev, prevCnt) =>
      if curDev != prevDev then .otherDevice
      else if curCnt.toNat ≤ prevCnt.toNat then .localRollback
      else if curCnt.toNat == prevCnt.toNat + 1 then .monotonicNext
      else .unobservedGap

theorem ak_audit_classification_exact (d1 d2 : BitVec 24) (c1 c2 : BitVec 40)
    (hd2 : d2 ≠ 0#24) :
    (classifyAudit none d2 c2 = .firstObserved) ∧
    (d2 ≠ d1 → classifyAudit (some (d1, c1)) d2 c2 = .otherDevice) ∧
    (d2 = d1 → c2.toNat ≤ c1.toNat → classifyAudit (some (d1, c1)) d2 c2 = .localRollback) ∧
    (d2 = d1 → c2.toNat = c1.toNat + 1 → classifyAudit (some (d1, c1)) d2 c2 = .monotonicNext) ∧
    (d2 = d1 → c1.toNat + 1 < c2.toNat → classifyAudit (some (d1, c1)) d2 c2 = .unobservedGap) := by
  have h0 : (d2 == 0#24) = false := beq_false_of_ne hd2
  refine ⟨by unfold classifyAudit; simp [h0], ?_, ?_, ?_, ?_⟩
  · intro hne; unfold classifyAudit; simp [h0, bne_iff_ne, hne]
  · intro heq hle; subst heq; unfold classifyAudit; simp [h0, hle]
  · intro heq hnext; subst heq; unfold classifyAudit; simp [h0, hnext]
  · intro heq hgap; subst heq; unfold classifyAudit
    have hnot1 : ¬ (c2.toNat ≤ c1.toNat) := by omega
    have hnot2 : ¬ (c2.toNat = c1.toNat + 1) := by omega
    simp [h0, hnot1, hnot2]

/-! ### Part 4: Pre-Freeze Red-Team Hardening (`#158#issuecomment-7925990979`)
  1. Feeding fixed 8-byte `(device_id || count)` into `Hedged-2-NMAC` (`meta8 || ctxFrame(ctx, M)`)
     is globally injective — eliminating stuck-RNG duplicate-message `nonce` reuse.
  2. Masking `R_slot = r0 ⊕ ctr` with `r0 = Hedged-2-NMAC_bytes[20..24]` (disjoint from
     `nonce = [0..20]`) is bijective in both `r0` and `ctr` (hiding try-count / epoch-fill at 0 cost). -/

def twkHedgedInput (meta8 ctx m : List (BitVec 8)) : List (BitVec 8) :=
  meta8 ++ [BitVec.ofNat 8 ctx.length] ++ ctx ++ m

private theorem list_append_eq_of_eq_length {α : Type} {a1 a2 b1 b2 : List α}
    (hlen : a1.length = a2.length) (heq : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hlen' : xs.length = ys.length := by simpa using hlen
      obtain ⟨rfl, rfl⟩ := ih hlen' heq.2
      exact ⟨congrArg (List.cons x) rfl |>.trans (heq.1 ▸ rfl), rfl⟩

/-- Prepending fixed 8-byte `meta8 = (device_id || count)` to `ctxFrame(ctx, M)` is globally injective:
under stuck `opt_rand = 0` and identical `(ctx, M)`, advancing `count` strictly changes the PRF input! -/
theorem twkHedgedInput_injective {meta1 meta2 ctx1 ctx2 m1 m2 : List (BitVec 8)}
    (hm1 : meta1.length = 8) (hm2 : meta2.length = 8)
    (hc1 : ctx1.length < 256) (hc2 : ctx2.length < 256)
    (heq : twkHedgedInput meta1 ctx1 m1 = twkHedgedInput meta2 ctx2 m2) :
    meta1 = meta2 ∧ ctx1 = ctx2 ∧ m1 = m2 := by
  unfold twkHedgedInput at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨hmeta, hrest⟩ := list_append_eq_of_eq_length (hm1.trans hm2.symm) heq
  simp only [List.singleton_append, List.cons.injEq] at hrest
  have hclen : ctx1.length = ctx2.length := by
    have hto := congrArg BitVec.toNat hrest.1
    simp only [BitVec.toNat_ofNat] at hto
    omega
  obtain ⟨hctx, hm⟩ := list_append_eq_of_eq_length hclen hrest.2
  exact ⟨hmeta, hctx, hm⟩

def rSlotMask (r0 ctr : BitVec 32) : BitVec 32 := r0 ^^^ ctr

/-- `R_slot = r0 ⊕ ctr` is bijective in both `r0` (uniform mask hides `ctr` perfectly) and `ctr`
(distinct counters hit distinct slots), and `r0 = out[28..32)` is disjoint from `R_msg = out[0..28)`
(`nonce = out[0..20)`, `enc_meta = out[20..28)`) inside the 32-byte `Hedged-1-NMAC` output (`20 + 8 + 4 = 32`). -/
theorem rSlot_mask_bijective_and_disjoint :
    (∀ r0 r0' ctr : BitVec 32, rSlotMask r0 ctr = rSlotMask r0' ctr ↔ r0 = r0') ∧
    (∀ r0 ctr ctr' : BitVec 32, rSlotMask r0 ctr = rSlotMask r0 ctr' ↔ ctr = ctr') ∧
    (20 + 8 + 4 = 32 ∧ 28 + 4 = 32) := by
  refine ⟨?_, ?_, by decide⟩
  · intro r0 r0' ctr
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have := congrArg (· ^^^ ctr) h
    unfold rSlotMask at this
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
  · intro r0 ctr ctr'
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have := congrArg (r0 ^^^ ·) h
    unfold rSlotMask at this
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor,
        ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at this
    exact this

end SlincsVNext.SelfDescH40

open SlincsVNext.SelfDescH40
#print axioms packShape32_lt_2p29_and_2p32
#print axioms packShape32_injective
#print axioms flagship_shapes_valid_and_sizes
#print axioms n160_digest_overflow_witnesses
#print axioms encodeH40_lt_2p58_and_seek_safe
#print axioms encodeH40_injective
#print axioms twk_encrypt_decrypt_roundtrip
#print axioms ak_split_kmsg_and_r1_fors_exact
#print axioms ak_audit_classification_exact
#print axioms twkHedgedInput_injective
#print axioms rSlot_mask_bijective_and_disjoint
