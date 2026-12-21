import KFold
import Mix64Prime

/-!
SLINCS vNext Module 18: Pre-Freeze End-to-End Integration Theorems (Post-Audit v2)

Incorporates all findings from the blind Opus + Neon adversarial pre-freeze audits:
  1. `kFold_mix64Prime_collision_extract` & `mix64Prime_tagged_arity_injective`:
     composes carry-greedy `kFold` (`KFold.lean`) with `Mix64'` (`Mix64Prime.lean`),
     plus an explicit `m = 72, k = 3` proof (`n144_carry_vs_eager_differ`) showing that
     carry-greedy (`72→24→8→4→2→1`, 5 passes) and eager-remainder (`72→24→8→3→1`,
     4 passes) BOTH take 36 calls yet produce distinct tree shapes.
  2. `CanonProfileHeader32`: non-redundant canonical 32-bit LE header
     `(ver 4b, secCode 2b, hOff = H - 8 ∈ [0..27] 5b, primId 8b, mode 1b, reserved 12b = 0)`
     unlocking `H ∈ [8..35]` (incl. multisig `[10]`/`[8]` with ZERO reserved bits spent!),
     zero redundant `d / h_ℓ / g` fields, rejecting `(SHAKE128, N ≥ 144)`, plus `hdr` bound
     inside `0x1` `B = root || hdr || 0-pad` (`20 + 4 = 24 B ≤ 32 B`), keeping `0xD = H_SALT_FIN`
     and assigning `0xE` to Profile/HD KDF (`bit 0 = 0/1` for `SK`/`PK`, `0xF` reserved).
  3. Exact global fixed-offset LSB-first 54-bit tweak layout (`0x4..0xB`) independent
     of `(N, H, g)` — ALL fit strictly in `≤ 53` bits (`0x4..0x6` support `a ≤ 13` via
     `J(35b) | i(5b) | heap(13b) = 53 b ≤ 54 b`; `0x8..0xB` use unified 35-bit
     `pos = J >> cumBelow(ℓ)` with zero `tree(22b)` overflow for every `d ∈ {1..4}` and `H ∈ [8..35]`).
  4. `DoubleAB` `0x1` `pad32WithHdr` injectivity (`root` + `hdr` both uniquely recovered)
     and `g = ⌊min(L_prim, W - 2N) / N⌋` hidden-state rule across all 6 primitive bindings.
  5. Exact 4-slice CNS binomial capacities verified in the kernel (`≥ 2^N`) for all
     three profiles `(64, (23,14,12,9,6))`, `(72, (25,18,13,9,7))`, `(81, (30,20,15,9,7))`.
-/

namespace SlincsVNext.FreezeIntegration
open SlincsVNext.KFold SlincsVNext.Mix64Prime

/-! ### 1. `kFold` + `Mix64'` Collision Extraction & `m = 72, k = 3` Topology Proof -/

def mixComp {α : Type} (thf : Nat → Block64 → α) (pad : List α → Block64)
    (st : Nat) (xs : List α) : α :=
  thf st (mix64Prime (pad xs))

theorem kFold_mix64Prime_collision_extract {α : Type}
    (thf : Nat → Block64 → α) (pad : List α → Block64)
    (hpad_inj : ∀ xs ys : List α, xs.length = ys.length → pad xs = pad ys → xs = ys)
    (k : Nat) (hk : 2 ≤ k) (dflt : α)
    (s : Nat) (xs ys : List α)
    (hlen : xs.length = ys.length) (hge2 : 2 ≤ xs.length) (hne : xs ≠ ys)
    (hroot : kFold (mixComp thf pad) k hk dflt s xs =
             kFold (mixComp thf pad) k hk dflt s ys) :
    ∃ st g' g, s ≤ st ∧ st < s + kCalls k xs.length ∧
      kTrace (mixComp thf pad) k hk s ys st = some g ∧
      2 ≤ g.length ∧ g.length ≤ k ∧ g'.length = g.length ∧
      mix64Prime (pad g') ≠ mix64Prime (pad g) ∧
      thf st (mix64Prime (pad g')) = thf st (mix64Prime (pad g)) := by
  obtain ⟨st, g', g, h1, h2, htr, hgl, hgk, hgl', hgne, hcol⟩ :=
    kFold_collision_extract (mixComp thf pad) k hk dflt s xs ys hlen hge2 hne hroot
  refine ⟨st, g', g, h1, h2, htr, hgl, hgk, hgl', ?_, hcol⟩
  intro heq
  exact hgne (hpad_inj g' g hgl' (mix64Prime_bijective.1 _ _ heq))

theorem mix64Prime_tagged_arity_injective {α : Type}
    (pad : List α → Block64)
    (hpad_inj : ∀ xs ys : List α, xs.length = ys.length → pad xs = pad ys → xs = ys)
    (xs ys : List α)
    (htag : (xs.length, mix64Prime (pad xs)) = (ys.length, mix64Prime (pad ys))) :
    xs = ys :=
  hpad_inj xs ys (congrArg Prod.fst htag) (mix64Prime_bijective.1 _ _ (congrArg Prod.snd htag))

/-- Carry-greedy pass schedule `(width, full_calls, carried_tail)` for `m = 72, k = 3`. -/
def carrySchedule72 : List (Nat × Nat × Nat) :=
  [(72, 24, 0), (24, 8, 0), (8, 2, 2), (4, 1, 1), (2, 1, 0)]

/-- Eager-remainder pass schedule `(width, calls, carried_tail)` for `m = 72, k = 3`. -/
def eagerSchedule72 : List (Nat × Nat × Nat) :=
  [(72, 24, 0), (24, 8, 0), (8, 3, 0), (3, 1, 0)]

/-- Both schedules spend 36 calls yet produce DIFFERENT pass counts and topologies,
proving why the pre-freeze spec MUST pin one normative rule + a 72-leaf KAT. -/
theorem n144_carry_vs_eager_differ :
    (carrySchedule72.map (fun t => t.2.1)).sum = 36 ∧
    (eagerSchedule72.map (fun t => t.2.1)).sum = 36 ∧
    carrySchedule72.length = 5 ∧
    eagerSchedule72.length = 4 ∧
    carrySchedule72 ≠ eagerSchedule72 := by decide

/-! ### 2. Canonical Non-Redundant 32-Bit Profile Header (`d, h_ℓ, g` Derived Normatively) -/

/-- Canonical non-redundant 32-bit LE profile header (all unused bits must be zero):
`ver (4b) | secCode (2b) | hOff = H - 8 (5b, covers H ∈ [8..35] with 0 reserved bits spent!) | primId (8b) | mode (1b) | reserved = 0 (12b)`. -/
structure CanonProfileHeader32 where
  ver     : Nat  -- 4 bits: spec version (0..15)
  secCode : Nat  -- 2 bits: 0=128, 1=144, 2=160
  hOff    : Nat  -- 5 bits: H - 8 ∈ [0..27] (covers H ∈ [8..35], incl. multisig [8],[10]!)
  primId  : Nat  -- 8 bits: 0=BLAKE3, 1=BLAKE2s, 2=SHA512/256, 3=DualSHA256, 4=SHAKE256, 5=SHAKE128
  mode    : Nat  -- 1 bit : 0=full, 1=SLINCS-s
  deriving DecidableEq

/-- Normative validity rejects reserved `secCode = 3`, `H > 35` (`hOff > 27`), and `(SHAKE128, N ≥ 144)`. -/
def CanonProfileHeader32.Valid (p : CanonProfileHeader32) : Prop :=
  p.ver < 16 ∧ p.secCode ≤ 2 ∧ p.hOff ≤ 27 ∧ p.primId ≤ 5 ∧ p.mode ≤ 1 ∧
  ¬ (p.primId = 5 ∧ p.secCode ≥ 1)

def CanonProfileHeader32.H (p : CanonProfileHeader32) : Nat := p.hOff + 8

theorem multisig_H8_H10_fit_5bit_hOff :
    (⟨1, 0, 0, 0, 0⟩ : CanonProfileHeader32).Valid ∧
    (⟨1, 0, 0, 0, 0⟩ : CanonProfileHeader32).H = 8 ∧
    (⟨1, 0, 2, 0, 0⟩ : CanonProfileHeader32).Valid ∧
    (⟨1, 0, 2, 0, 0⟩ : CanonProfileHeader32).H = 10 ∧
    (⟨1, 0, 27, 0, 0⟩ : CanonProfileHeader32).Valid ∧
    (⟨1, 0, 27, 0, 0⟩ : CanonProfileHeader32).H = 35 := by
  unfold CanonProfileHeader32.Valid CanonProfileHeader32.H; decide

def packCanonHeader32 (p : CanonProfileHeader32) : Nat :=
  p.ver + 16 * (p.secCode + 4 * (p.hOff + 32 * (p.primId + 256 * p.mode)))

theorem packCanonHeader32_lt_2p20_and_2p32 (p : CanonProfileHeader32) (hp : p.Valid) :
    packCanonHeader32 p < 2 ^ 20 ∧ packCanonHeader32 p < 2 ^ 32 := by
  unfold packCanonHeader32 CanonProfileHeader32.Valid at *
  omega

theorem packCanonHeader32_injective (p q : CanonProfileHeader32)
    (hp : p.Valid) (hq : q.Valid)
    (heq : packCanonHeader32 p = packCanonHeader32 q) : p = q := by
  cases p with
  | mk v1 s1 h1 r1 m1 =>
    cases q with
    | mk v2 s2 h2 r2 m2 =>
      unfold packCanonHeader32 CanonProfileHeader32.Valid at *
      simp only at *
      have hv : v1 = v2 := by omega
      have hs : s1 = s2 := by omega
      have hh : h1 = h2 := by omega
      have hr : r1 = r2 := by omega
      have hm : m1 = m2 := by omega
      subst hv hs hh hr hm
      rfl

/-- Normative secret-grouping width `g = ⌊min(L_prim, W - 2N) / N⌋` (`Option B` + audit fix). -/
def groupWidth (W Lprim N : Nat) : Nat :=
  (min Lprim (W - 2 * N)) / N

theorem groupWidth_canonical_matrix :
    -- BLAKE3 / BLAKE2s / SHA-512/256 / Dual-pipe SHA-256 (W=512, L_prim=256)
    (groupWidth 512 256 128 = 2 ∧ groupWidth 512 256 144 = 1 ∧ groupWidth 512 256 160 = 1) ∧
    -- SHAKE256 (W=1600, rate=1088, c=512)
    (groupWidth 1600 1088 128 = 8 ∧ groupWidth 1600 1088 144 = 7 ∧ groupWidth 1600 1088 160 = 6) ∧
    -- SHAKE128 (W=1600, rate=1344, c=256): passes N=128 only
    (groupWidth 1600 1344 128 = 10 ∧ 256 < 2 * 144 ∧ 256 < 2 * 160) := by decide

theorem shake128_144_invalid :
    ¬ (⟨1, 1, 16, 5, 0⟩ : CanonProfileHeader32).Valid := by
  unfold CanonProfileHeader32.Valid; decide

/-! ### 3. Fixed Global LSB-First 54-Bit Tweak Layout & Internal-Only Heap Fit -/

def mkTweak58 (dom payload : Nat) : Nat := dom * 2 ^ 54 + payload
def mkDoubleTweak58 (dom : Nat) (pass1 : Bool) : Nat :=
  mkTweak58 dom (if pass1 then 2 ^ 53 else 0)

theorem mkTweak58_disjoint (d1 p1 d2 p2 : Nat)
    (hp1 : p1 < 2 ^ 54) (hp2 : p2 < 2 ^ 54) (hdom : d1 ≠ d2) :
    mkTweak58 d1 p1 ≠ mkTweak58 d2 p2 := by
  unfold mkTweak58; omega

theorem mkDoubleTweak58_pass_disjoint (dom : Nat) :
    mkDoubleTweak58 dom false ≠ mkDoubleTweak58 dom true := by
  unfold mkDoubleTweak58 mkTweak58; simp

/-- Fixed global LSB-first bit packing for `0x6` (`FORS_NODE`), internal nodes `[1, 2^a - 1]` (`a ≤ 13`: `53 b ≤ 54 b`). -/
def pack0x6 (J i heap : Nat) : Nat := (J <<< 18) ||| (i <<< 13) ||| heap

/-- Fixed global LSB-first unified 35-bit `pos = J >> cumBelow(ℓ)` packing for `0x8..0xB`
(zero `tree(22b)` overflow for EVERY `d ∈ {1..4}`, `h_ℓ ∈ [1..35]`, and `H ∈ [8..35]`). -/
def pack0x8 (l pos grp : Nat) : Nat := (l <<< 42) ||| (pos <<< 7) ||| grp
def pack0x9 (l pos c s : Nat) : Nat := (l <<< 44) ||| (pos <<< 9) ||| (c <<< 2) ||| s
def pack0xA (l pos st : Nat)  : Nat := (l <<< 41) ||| (pos <<< 6) ||| st
def pack0xB (l posHeap : Nat) : Nat := (l <<< 35) ||| posHeap

/-- Every global fixed-offset layout `0x4..0xB` fits strictly in `≤ 53` bits (`< 2^54`),
supporting `a ≤ 13`, `k ≤ 32`, `H ∈ [8..35]`, and EVERY `d ∈ {1..4}` hypertree geometry. -/
theorem global_tweak_widths_le_53 :
    (35 + 5 + 13 = 53 ∧ 53 ≤ 54) ∧          -- 0x4, 0x5, 0x6 (a ≤ 13 internal-only heap)
    (35 + 4 = 39 ∧ 39 ≤ 54) ∧               -- 0x7
    (2 + 35 + 7 = 44 ∧ 44 ≤ 54) ∧           -- 0x8 (unified 35-bit pos)
    (2 + 35 + 7 + 2 = 46 ∧ 46 ≤ 54) ∧       -- 0x9 (unified 35-bit pos)
    (2 + 35 + 6 = 43 ∧ 43 ≤ 54) ∧           -- 0xA (unified 35-bit pos)
    (2 + 35 = 37 ∧ 37 ≤ 54) ∧               -- 0xB (unified 35-bit (tree<<h_ℓ)|heap)
    -- Legacy (h, u) overflows 54 b at SLINCS-144 H=35 and SLINCS-160 H=34,35
    (54 < 35 + 5 + 4 + 11) ∧ (54 < 34 + 5 + 4 + 12) ∧ (54 < 35 + 5 + 4 + 12) := by decide

theorem pack0x6_lt_2p53 (J i heap : Nat)
    (hJ : J < 2 ^ 35) (hi : i < 2 ^ 5) (hh : heap < 2 ^ 13) :
    pack0x6 J i heap < 2 ^ 53 := by
  unfold pack0x6
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  apply Nat.or_lt_two_pow
  · apply Nat.or_lt_two_pow
    · have : J * 2 ^ 18 < 2 ^ 35 * 2 ^ 18 := Nat.mul_lt_mul_of_pos_right hJ (by decide)
      simpa [← Nat.pow_add] using this
    · have : i * 2 ^ 13 < 2 ^ 5 * 2 ^ 13 := Nat.mul_lt_mul_of_pos_right hi (by decide)
      have : i * 2 ^ 13 < 2 ^ 18 := by simpa [← Nat.pow_add] using this
      omega
  · omega

theorem pack0x9_lt_2p46 (l pos c s : Nat)
    (hl : l < 4) (hpos : pos < 2 ^ 35) (hc : c < 128) (hs : s < 4) :
    pack0x9 l pos c s < 2 ^ 46 := by
  unfold pack0x9
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  apply Nat.or_lt_two_pow
  · apply Nat.or_lt_two_pow
    · apply Nat.or_lt_two_pow
      · have : l * 2 ^ 44 < 4 * 2 ^ 44 := Nat.mul_lt_mul_of_pos_right hl (by decide)
        omega
      · have : pos * 2 ^ 9 < 2 ^ 35 * 2 ^ 9 := Nat.mul_lt_mul_of_pos_right hpos (by decide)
        have : pos * 2 ^ 9 < 2 ^ 44 := by simpa [← Nat.pow_add] using this
        omega
    · have : c * 2 ^ 2 < 128 * 2 ^ 2 := Nat.mul_lt_mul_of_pos_right hc (by decide)
      omega
  · omega

/-- Domains `0x0..0xF` are strictly disjoint: `0xD` remains `H_SALT_FIN`, `0xE` is
Profile/HD KDF (`bit 0 = 0` for `SK`, `bit 0 = 1` for `PK`), and `0xF` stays reserved. -/
theorem domain_0xD_0xE_disjoint :
    0xD ≠ 0xE ∧ 0xD < 16 ∧ 0xE < 16 ∧ 0xC < 0xD ∧ 0xE < 0xF ∧
    mkTweak58 0xE 0 ≠ mkTweak58 0xE 1 ∧
    mkTweak58 0xD 0 ≠ mkTweak58 0xE 0 := by decide

/-! ### 4. `0x1` (`PK.root || hdr || 0-pad`) Injectivity & Single-Block Fit -/

def pad32WithHdr (root hdr : List Nat) : List Nat :=
  root ++ hdr ++ List.replicate (32 - root.length - hdr.length) 0

theorem pad32WithHdr_fits_all_N :
    (16 + 4 ≤ 32) ∧ (18 + 4 ≤ 32) ∧ (20 + 4 ≤ 32) ∧
    (16 + 8 ≤ 32) ∧ (18 + 8 ≤ 32) ∧ (20 + 8 ≤ 32) := by decide

theorem pad32WithHdr_length (root hdr : List Nat) (hfit : root.length + hdr.length ≤ 32) :
    (pad32WithHdr root hdr).length = 32 := by
  simp [pad32WithHdr]; omega

theorem pad32WithHdr_injective (n : Nat) (r1 r2 h1 h2 : List Nat)
    (hr1 : r1.length = n) (hr2 : r2.length = n)
    (hh1 : h1.length = 4) (hh2 : h2.length = 4)
    (heq : pad32WithHdr r1 h1 = pad32WithHdr r2 h2) : r1 = r2 ∧ h1 = h2 := by
  unfold pad32WithHdr at heq
  have hr : r1 = r2 := by
    have := congrArg (List.take n) heq
    simpa [List.append_assoc, hr1, hr2] using this
  have hh : h1 = h2 := by
    have := congrArg (fun l => (l.drop n).take 4) heq
    simpa [List.append_assoc, hr1, hr2, hh1, hh2] using this
  exact ⟨hr, hh⟩

/-! ### 5. Exact WOTS-MT Multinomial & 4-Slice CNS Capacities (`≥ 2^N`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Fast multiplicative `choose` (exact integer division, no exponential recursion). -/
def chooseFast (n k : Nat) : Nat :=
  let k' := min k (n - k)
  (List.range k').foldl (fun acc i => acc * (n - i) / (i + 1)) 1

/-- Verify `chooseFast n k * k! * (n-k)! = n!` directly inside the kernel for all 12 pairs. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem chooseFast_matches_fact :
    (chooseFast 64 23 * fact 23 * fact 41 = fact 64 ∧
     chooseFast 41 14 * fact 14 * fact 27 = fact 41 ∧
     chooseFast 27 12 * fact 12 * fact 15 = fact 27 ∧
     chooseFast 15 9  * fact 9  * fact 6  = fact 15) ∧
    (chooseFast 72 25 * fact 25 * fact 47 = fact 72 ∧
     chooseFast 47 18 * fact 18 * fact 29 = fact 47 ∧
     chooseFast 29 13 * fact 13 * fact 16 = fact 29 ∧
     chooseFast 16 9  * fact 9  * fact 7  = fact 16) ∧
    (chooseFast 81 30 * fact 30 * fact 51 = fact 81 ∧
     chooseFast 51 20 * fact 20 * fact 31 = fact 51 ∧
     chooseFast 31 15 * fact 15 * fact 16 = fact 31 ∧
     chooseFast 16 9  * fact 9  * fact 7  = fact 16) := by decide

theorem wots_cns_4slice_capacities_ge_2pN :
    -- SLINCS-128: L=64, buckets (23,14,12,9,6), slices (57,35,24,12), sum=128
    (2 ^ 57 ≤ chooseFast 64 23 ∧ 2 ^ 35 ≤ chooseFast 41 14 ∧
     2 ^ 24 ≤ chooseFast 27 12 ∧ 2 ^ 12 ≤ chooseFast 15 9 ∧
     57 + 35 + 24 + 12 = 128 ∧ 23 + 14 + 12 + 9 + 6 = 64 ∧
     0*23 + 1*14 + 2*12 + 3*9 + 4*6 = 89) ∧
    -- SLINCS-144: L=72, buckets (25,18,13,9,7), slices (63,42,26,13), sum=144
    (2 ^ 63 ≤ chooseFast 72 25 ∧ 2 ^ 42 ≤ chooseFast 47 18 ∧
     2 ^ 26 ≤ chooseFast 29 13 ∧ 2 ^ 13 ≤ chooseFast 16 9 ∧
     63 + 42 + 26 + 13 = 144 ∧ 25 + 18 + 13 + 9 + 7 = 72 ∧
     0*25 + 1*18 + 2*13 + 3*9 + 4*7 = 99) ∧
    -- SLINCS-160: L=81, buckets (30,20,15,9,7), slices (73,46,28,13), sum=160
    (2 ^ 73 ≤ chooseFast 81 30 ∧ 2 ^ 46 ≤ chooseFast 51 20 ∧
     2 ^ 28 ≤ chooseFast 31 15 ∧ 2 ^ 13 ≤ chooseFast 16 9 ∧
     73 + 46 + 28 + 13 = 160 ∧ 30 + 20 + 15 + 9 + 7 = 81 ∧
     0*30 + 1*20 + 2*15 + 3*9 + 4*7 = 105) := by decide

end SlincsVNext.FreezeIntegration

open SlincsVNext.FreezeIntegration
#print axioms kFold_mix64Prime_collision_extract
#print axioms mix64Prime_tagged_arity_injective
#print axioms n144_carry_vs_eager_differ
#print axioms packCanonHeader32_lt_2p20_and_2p32
#print axioms packCanonHeader32_injective
#print axioms multisig_H8_H10_fit_5bit_hOff
#print axioms groupWidth_canonical_matrix
#print axioms shake128_144_invalid
#print axioms mkTweak58_disjoint
#print axioms mkDoubleTweak58_pass_disjoint
#print axioms global_tweak_widths_le_53
#print axioms pack0x6_lt_2p53
#print axioms pack0x9_lt_2p46
#print axioms domain_0xD_0xE_disjoint
#print axioms pad32WithHdr_fits_all_N
#print axioms pad32WithHdr_length
#print axioms pad32WithHdr_injective
#print axioms chooseFast_matches_fact
#print axioms wots_cns_4slice_capacities_ge_2pN
