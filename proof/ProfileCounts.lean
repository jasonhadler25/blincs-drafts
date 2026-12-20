import UnifiedTweak
/-!
Exact call counts, signature sizes, and validity checks across ALL
canonical SLINCS vNext profiles (fixed-key Double at 5 sites,
Parity-Locked TriFold on 0x7/0xA, whole-secret grouping g >= 1).
-/
namespace SlincsVNext.Counts
open SlincsVNext.Tweak

/-- Greedy 3-ary fold call count (3-to-1 groups, 2-to-1 final pair). -/
def triCalls : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => (n + 3) / 3 + triCalls ((n + 3) / 3 + (n + 3) % 3)
termination_by n => n
decreasing_by omega

/-- Exact closed form: every greedy 3-ary fold of m items uses floor(m / 2) calls. -/
theorem triCalls_eq_div2 : ∀ m : Nat, triCalls m = m / 2
  | 0 => by rw [triCalls]
  | 1 => by rw [triCalls]
  | 2 => by rw [triCalls]
  | n + 3 => by
    rw [triCalls, triCalls_eq_div2 ((n + 3) / 3 + (n + 3) % 3)]
    omega
termination_by m => m
decreasing_by omega

def ceilDiv (m g : Nat) : Nat := if m = 0 then 0 else (m - 1) / g + 1

def subtreeCalls (P : Profile) (h : Nat) : Nat :=
  let perKey := ceilDiv P.L P.g + P.L * (P.w - 1) + triCalls P.L + 1
  2 ^ h * perKey - 1

def keyGenCalls (P : Profile) : Nat := subtreeCalls P (P.layerH (P.d - 1))

def forsCalls (P : Profile) : Nat :=
  P.k * (ceilDiv (2 ^ P.a) P.g + 2 ^ P.a + (2 ^ P.a - 1)) + triCalls P.k

/-- Short-message (|M| <= B_max, c_M = 1) vNext verification calls. -/
def verifyCalls (P : Profile) : Nat :=
  5 + P.k * (1 + P.a) + triCalls P.k + P.d * (P.S + triCalls P.L) + P.H

/-- Short-message vNext cached signing calls (full top-layer cache,
recomputing 2-call 0xC subkey, before any cache path check). -/
def cachedSignCalls (P : Profile) : Nat :=
  let lower := (P.heights.take (P.d - 1)).map (subtreeCalls P)
  let topActive := ceilDiv P.L P.g + (P.L * (P.w - 1) - P.S)
  2 + 5 + 5 + forsCalls P + lower.sum + topActive

def uncachedSignCalls (P : Profile) : Nat :=
  let lower := (P.heights.take (P.d - 1)).map (subtreeCalls P)
  2 + 5 + 5 + forsCalls P + lower.sum + keyGenCalls P

def sigBytes (P : Profile) : Nat :=
  32 + P.nBytes * (P.k * (1 + P.a) + P.d * P.L + P.H)

def vkBytes (P : Profile) : Nat := 32 + P.nBytes

/-- Total physical public-tree TCR targets per user (`0x5..0x7, 0x9..0xB`). -/
def wotsKeyCount (P : Profile) : Nat :=
  ((List.finRange P.d).map fun l => P.nKeys l.val).sum

def htInternalNodes (P : Profile) : Nat :=
  ((List.finRange P.d).map fun l => P.nTrees l.val * (2 ^ P.layerH l.val - 1)).sum

def pubTargets (P : Profile) : Nat :=
  2 ^ P.H * (P.k * (2 ^ P.a + (2 ^ P.a - 1)) + triCalls P.k) +
  wotsKeyCount P * (P.L * (P.w - 1) + triCalls P.L) +
  htInternalNodes P

def slincs128_1e3  : Profile := ⟨[14],        16, 16, 11, 64,  89, 5, 2⟩
def slincs128_1e6  : Profile := ⟨[8, 14],     16, 16, 11, 64,  89, 5, 2⟩
def slincs128_1e9  : Profile := ⟨[8, 8, 14],  16, 16, 11, 64,  89, 5, 2⟩
def slincs128_2e9  : Profile := ⟨[9, 8, 14],  16, 16, 11, 64,  89, 5, 2⟩
def slincs128_32e9 : Profile := ⟨[13, 8, 14], 16, 16, 11, 64,  89, 5, 2⟩
def slincs144_1e9  : Profile := ⟨[8, 8, 14],  18, 18, 11, 72,  99, 5, 1⟩
def slincs160_1e9  : Profile := ⟨[8, 8, 14],  20, 18, 12, 81, 105, 5, 1⟩

theorem all_canonical_valid :
    slincs128_1e3.Valid ∧ slincs128_1e6.Valid ∧ slincs128_1e9.Valid ∧
    slincs128_2e9.Valid ∧ slincs128_32e9.Valid ∧
    slincs144_1e9.Valid ∧ slincs160_1e9.Valid := by
  simp [Profile.Valid, Profile.d, Profile.H,
    slincs128_1e3, slincs128_1e6, slincs128_1e9, slincs128_2e9, slincs128_32e9,
    slincs144_1e9, slincs160_1e9]

/-- Authoritative vNext counts for SLINCS-128 [8,8,14], matching #150 & #156. -/
theorem blincs_vnext_anchor :
    keyGenCalls slincs128_1e9 = 5259263 ∧
    cachedSignCalls slincs128_1e9 = 246473 ∧
    uncachedSignCalls slincs128_1e9 = 5505537 ∧
    verifyCalls slincs128_1e9 = 598 ∧
    sigBytes slincs128_1e9 = 6656 ∧
    vkBytes slincs128_1e9 = 48 ∧
    pubTargets slincs128_1e9 = 70671678308351 := by
  simp only [keyGenCalls, cachedSignCalls, uncachedSignCalls, verifyCalls, sigBytes, vkBytes,
    pubTargets, subtreeCalls, forsCalls, wotsKeyCount, htInternalNodes, ceilDiv, triCalls_eq_div2,
    Profile.d, Profile.H, Profile.layerH, Profile.nTrees, Profile.nKeys, Profile.cumBelow, slincs128_1e9]
  decide +kernel

/-- Exact vNext counts for the #154 low-budget profiles [14] and [8,14]. -/
theorem low_budget_profiles :
    sigBytes slincs128_1e3 = 4352 ∧ vkBytes slincs128_1e3 = 48 ∧ verifyCalls slincs128_1e3 = 340 ∧
      cachedSignCalls slincs128_1e3 = 82123 ∧ keyGenCalls slincs128_1e3 = 5259263 ∧
    sigBytes slincs128_1e6 = 5504 ∧ vkBytes slincs128_1e6 = 48 ∧ verifyCalls slincs128_1e6 = 469 ∧
      cachedSignCalls slincs128_1e6 = 164298 ∧ keyGenCalls slincs128_1e6 = 5259263 := by
  simp only [keyGenCalls, cachedSignCalls, verifyCalls, sigBytes, vkBytes, subtreeCalls, forsCalls,
    ceilDiv, triCalls_eq_div2, Profile.d, Profile.H, Profile.layerH, slincs128_1e3, slincs128_1e6]
  decide +kernel

/-- Exact vNext counts for SLINCS-144 and SLINCS-160 (g=1 at 256-bit output). -/
theorem higher_width_profiles :
    sigBytes slincs144_1e9 = 8348 ∧ vkBytes slincs144_1e9 = 50 ∧ verifyCalls slincs144_1e9 = 665 ∧
      keyGenCalls slincs144_1e9 = 6504447 ∧
    sigBytes slincs160_1e9 = 10172 ∧ vkBytes slincs160_1e9 = 52 ∧ verifyCalls slincs160_1e9 = 713 ∧
      keyGenCalls slincs160_1e9 = 7307263 := by
  simp only [keyGenCalls, verifyCalls, sigBytes, vkBytes, subtreeCalls, ceilDiv, triCalls_eq_div2,
    Profile.d, Profile.H, Profile.layerH, slincs144_1e9, slincs160_1e9]
  decide +kernel

/-- Exact vNext counts for the higher-budget SLINCS-128 profiles [9,8,14] and [13,8,14]. -/
theorem high_budget_profiles :
    sigBytes slincs128_2e9 = 6672 ∧ vkBytes slincs128_2e9 = 48 ∧ verifyCalls slincs128_2e9 = 599 ∧
      keyGenCalls slincs128_2e9 = 5259263 ∧
    sigBytes slincs128_32e9 = 6736 ∧ vkBytes slincs128_32e9 = 48 ∧ verifyCalls slincs128_32e9 = 603 ∧
      keyGenCalls slincs128_32e9 = 5259263 := by
  simp only [keyGenCalls, verifyCalls, sigBytes, vkBytes, subtreeCalls, ceilDiv, triCalls_eq_div2,
    Profile.d, Profile.H, Profile.layerH, slincs128_2e9, slincs128_32e9]
  decide +kernel

end SlincsVNext.Counts
open SlincsVNext.Counts
#print axioms triCalls_eq_div2
#print axioms all_canonical_valid
#print axioms blincs_vnext_anchor
#print axioms low_budget_profiles
#print axioms higher_width_profiles
#print axioms high_budget_profiles
