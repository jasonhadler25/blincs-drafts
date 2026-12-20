import ProfileCounts
/-!
Formal verification of #152 whole-secret grouping (`g = W / N >= 1`) for
secret-generation domains `0x4` (FORS) and `0x8` (WOTS):
  - `divmod(i, g) = (i / g, i % g)` bijectively indexes all `m` logical
    secrets into `ceilDiv m g` generator calls with `g` disjoint N-bit
    slots each, discarding unused tail slots at every tree/key boundary.
  - Because `1 <= g`, `i / g < ceilDiv m g <= m`, so every `0x4`/`0x8`
    group index automatically fits inside `UnifiedTweak.Site.Legal` for
    every valid profile P (no special rule for pairs or groups of pairs).
-/
namespace SlincsVNext.Grouping
open SlincsVNext.Tweak SlincsVNext.Counts

theorem ceilDiv_pos_iff {m g : Nat} :
    ∀ i, i < m → i / g < ceilDiv m g := by
  intro i hi
  unfold ceilDiv
  have hm : m ≠ 0 := by omega
  simp only [hm, ↓reduceIte]
  have hle : i ≤ m - 1 := by omega
  have hdiv : i / g ≤ (m - 1) / g := Nat.div_le_div_right hle
  omega

theorem ceilDiv_le_self {m g : Nat} : ceilDiv m g ≤ m := by
  unfold ceilDiv
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have hdiv : (m - 1) / g ≤ m - 1 := Nat.div_le_self (m - 1) g
    omega

theorem divmod_inj {g i1 i2 : Nat} (h : (i1 / g, i1 % g) = (i2 / g, i2 % g)) :
    i1 = i2 := by
  obtain ⟨hq, hr⟩ := Prod.mk.inj h
  rw [← Nat.div_add_mod i1 g, ← Nat.div_add_mod i2 g, hq, hr]

/-- Every `0x4` FORS secret `idx < 2^a` maps to a legal `UnifiedTweak.Site.forsPrg`
call `grp = idx / g < ceilDiv (2^a) g <= 2^a` and slot `idx % g < g`. -/
theorem forsPrg_site_legal {P : Profile} (hP : P.Valid) {J i idx : Nat}
    (hJ : J < 2 ^ P.H) (hi : i < P.k) (hidx : idx < 2 ^ P.a) :
    (Site.forsPrg (P := P) J i (idx / P.g)).Legal ∧
      idx / P.g < ceilDiv (2 ^ P.a) P.g ∧ idx % P.g < P.g := by
  have hg : 1 ≤ P.g := hP.2.2.2.2.2.2.2.2.2.2.2.2
  have hgrp : idx / P.g < ceilDiv (2 ^ P.a) P.g := ceilDiv_pos_iff idx hidx
  have hle : ceilDiv (2 ^ P.a) P.g ≤ 2 ^ P.a := ceilDiv_le_self
  exact ⟨⟨hJ, hi, Nat.lt_of_lt_of_le hgrp hle⟩, hgrp, Nat.mod_lt _ (by omega)⟩

/-- Every `0x8` WOTS secret `c < L` maps to a legal `UnifiedTweak.Site.wotsPrg`
call `grp = c / g < ceilDiv L g <= L` and slot `c % g < g`. -/
theorem wotsPrg_site_legal {P : Profile} (hP : P.Valid) {l tr lf c : Nat}
    (hl : l < P.d) (htr : tr < P.nTrees l) (hlf : lf < 2 ^ P.layerH l) (hc : c < P.L) :
    (Site.wotsPrg (P := P) l tr lf (c / P.g)).Legal ∧
      c / P.g < ceilDiv P.L P.g ∧ c % P.g < P.g := by
  have hg : 1 ≤ P.g := hP.2.2.2.2.2.2.2.2.2.2.2.2
  have hgrp : c / P.g < ceilDiv P.L P.g := ceilDiv_pos_iff c hc
  have hle : ceilDiv P.L P.g ≤ P.L := ceilDiv_le_self
  exact ⟨⟨hl, htr, hlf, Nat.lt_of_lt_of_le hgrp hle⟩, hgrp, Nat.mod_lt _ (by omega)⟩

/-- Non-overlapping byte-slice bounds inside an approved `W`-byte output
(`g = W / nBytes`, each secret takes `[slot * nBytes, (slot + 1) * nBytes)`). -/
theorem slice_bounds {W nBytes slot : Nat} (hs : slot < W / nBytes) :
    (slot + 1) * nBytes ≤ W := by
  have h1 : (slot + 1) * nBytes ≤ (W / nBytes) * nBytes := Nat.mul_le_mul_right _ hs
  have h2 : (W / nBytes) * nBytes ≤ W := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le W nBytes
  omega

/-- Concrete #152 anchors: BLINCS (W=32B, n=16B -> g=2), SLINCS-144/160 (g=1),
and a hypothetical 48B (384-bit) approved binding at n=16B (g=3). -/
theorem grouping_anchors :
    32 / 16 = 2 ∧ ceilDiv 2048 2 = 1024 ∧ ceilDiv 64 2 = 32 ∧
    32 / 18 = 1 ∧ ceilDiv 2048 1 = 2048 ∧ ceilDiv 72 1 = 72 ∧
    32 / 20 = 1 ∧ ceilDiv 4096 1 = 4096 ∧ ceilDiv 81 1 = 81 ∧
    48 / 16 = 3 ∧ ceilDiv 2048 3 = 683  ∧ ceilDiv 64 3 = 22 := by
  decide

end SlincsVNext.Grouping
open SlincsVNext.Grouping
#print axioms ceilDiv_pos_iff
#print axioms ceilDiv_le_self
#print axioms divmod_inj
#print axioms forsPrg_site_legal
#print axioms wotsPrg_site_legal
#print axioms slice_bounds
#print axioms grouping_anchors
