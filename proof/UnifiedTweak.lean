/-!
Unified 58-bit tweak/address packing for SLINCS vNext across ALL
profiles (1 <= d <= 4 layers, H <= 35, k <= 32, a <= 13, L <= 128,
w <= 5, g >= 1). No profile-specific bit shifts, no legacy QuadFold
marker hacks, and 1-indexed binary-heap node indices on 0x6 and 0xB.
-/
namespace SlincsVNext.Tweak

/-- Profile geometry and primitive parameters, fixed before KeyGen. -/
structure Profile where
  heights : List Nat
  nBytes  : Nat
  k       : Nat
  a       : Nat
  L       : Nat
  S       : Nat
  w       : Nat
  g       : Nat
  deriving DecidableEq

def Profile.d (P : Profile) : Nat := P.heights.length
def Profile.H (P : Profile) : Nat := P.heights.sum

/-- Cumulative height strictly below layer `l`. -/
def Profile.cumBelow (P : Profile) (l : Nat) : Nat := (P.heights.take l).sum

/-- Height of layer `l` (0 if out of range). -/
def Profile.layerH (P : Profile) (l : Nat) : Nat := P.heights.getD l 0

/-- Number of trees at layer `l`. -/
def Profile.nTrees (P : Profile) (l : Nat) : Nat := 2 ^ (P.H - P.cumBelow (l + 1))

/-- Total WOTS keys at layer `l`: `nTrees l * 2^(layerH l) = 2^(H - cumBelow l)`. -/
def Profile.nKeys (P : Profile) (l : Nat) : Nat := 2 ^ (P.H - P.cumBelow l)

def Profile.Valid (P : Profile) : Prop :=
  1 ≤ P.d ∧ P.d ≤ 4 ∧ (∀ h ∈ P.heights, 1 ≤ h) ∧ P.H ≤ 35 ∧
  1 ≤ P.k ∧ P.k ≤ 32 ∧ 1 ≤ P.a ∧ P.a ≤ 13 ∧
  1 ≤ P.L ∧ P.L ≤ 128 ∧ 2 ≤ P.w ∧ P.w ≤ 5 ∧ 1 ≤ P.g

/-- 1-indexed binary-heap node index for an internal Merkle node at
height `1 <= lv <= h` and horizontal position `pos < 2^(h - lv)`. -/
def heapNode (h lv pos : Nat) : Nat := 2 ^ (h - lv) + pos

theorem heapNode_bounds {h lv pos : Nat} (h1 : 1 ≤ lv) (h2 : lv ≤ h) (hp : pos < 2 ^ (h - lv)) :
    1 ≤ heapNode h lv pos ∧ heapNode h lv pos < 2 ^ h := by
  unfold heapNode
  have p1 : 1 ≤ 2 ^ (h - lv) := Nat.pow_pos (by decide)
  have p2 : 2 ^ (h - lv) + 2 ^ (h - lv) ≤ 2 ^ h := by
    have e : 2 ^ (h - lv) + 2 ^ (h - lv) = 2 ^ (h - lv + 1) := by rw [Nat.pow_succ]; omega
    rw [e]; exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem heapNode_inj {h lv1 lv2 pos1 pos2 : Nat}
    (b1 : lv1 ≤ h) (p1 : pos1 < 2 ^ (h - lv1))
    (b2 : lv2 ≤ h) (p2 : pos2 < 2 ^ (h - lv2))
    (eq : heapNode h lv1 pos1 = heapNode h lv2 pos2) :
    lv1 = lv2 ∧ pos1 = pos2 := by
  unfold heapNode at eq
  have ltCase : ∀ x y px py, x < y → px < 2 ^ x → py < 2 ^ y → 2 ^ x + px < 2 ^ y + py := by
    intro x y px py hxy hpx _
    have : 2 ^ x + 2 ^ x ≤ 2 ^ y := by
      have e : 2 ^ x + 2 ^ x = 2 ^ (x + 1) := by rw [Nat.pow_succ]; omega
      rw [e]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hl : h - lv1 = h - lv2 := by
    by_cases hlt : h - lv1 < h - lv2
    · exact absurd eq (Nat.ne_of_lt (ltCase _ _ _ _ hlt p1 p2))
    · by_cases hgt : h - lv2 < h - lv1
      · exact absurd eq.symm (Nat.ne_of_lt (ltCase _ _ _ _ hgt p2 p1))
      · omega
  have hlv : lv1 = lv2 := by omega
  subst hlv; exact ⟨rfl, by omega⟩

theorem cumBelow_step (P : Profile) (l : Nat) (hl : l < P.d) :
    P.cumBelow (l + 1) = P.cumBelow l + P.layerH l := by
  unfold Profile.cumBelow Profile.layerH Profile.d at *
  have e : P.heights.take (l + 1) = P.heights.take l ++ [P.heights[l]] :=
    List.take_succ_eq_append_getElem hl
  rw [e, List.sum_append, List.sum_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rfl

theorem cumBelow_le_H (P : Profile) (l : Nat) : P.cumBelow l ≤ P.H := by
  unfold Profile.cumBelow Profile.H
  have h := congrArg List.sum (List.take_append_drop l P.heights)
  rw [List.sum_append] at h; omega

/-- Tree + leaf flat WOTS key index `< 2^H`, independent of how layers split `H`. -/
def wotsIdx (P : Profile) (l tree leaf : Nat) : Nat := tree * 2 ^ P.layerH l + leaf

theorem wotsIdx_lt (P : Profile) (l tree leaf : Nat) (hl : l < P.d)
    (ht : tree < P.nTrees l) (hf : leaf < 2 ^ P.layerH l) :
    wotsIdx P l tree leaf < 2 ^ P.H := by
  unfold wotsIdx Profile.nTrees at *
  have step := cumBelow_step P l hl
  have hle := cumBelow_le_H P (l + 1)
  have bound : tree * 2 ^ P.layerH l + leaf < 2 ^ (P.H - P.cumBelow (l + 1)) * 2 ^ P.layerH l := by
    have : (tree + 1) * 2 ^ P.layerH l ≤ 2 ^ (P.H - P.cumBelow (l + 1)) * 2 ^ P.layerH l :=
      Nat.mul_le_mul_right _ ht
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  refine Nat.lt_of_lt_of_le bound ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem wotsIdx_inj (P : Profile) (l t1 f1 t2 f2 : Nat)
    (hf1 : f1 < 2 ^ P.layerH l) (hf2 : f2 < 2 ^ P.layerH l)
    (eq : wotsIdx P l t1 f1 = wotsIdx P l t2 f2) : t1 = t2 ∧ f1 = f2 := by
  unfold wotsIdx at eq
  have pos : 0 < 2 ^ P.layerH l := Nat.pow_pos (by decide)
  have q := congrArg (· / 2 ^ P.layerH l) eq
  have r := congrArg (· % 2 ^ P.layerH l) eq
  rw [Nat.mul_comm t1, Nat.mul_comm t2] at q r
  rw [Nat.mul_add_div pos, Nat.mul_add_div pos, Nat.div_eq_of_lt hf1, Nat.div_eq_of_lt hf2] at q
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hf1, Nat.mod_eq_of_lt hf2] at r
  exact ⟨by omega, r⟩

/-- All 15 domains of SLINCS vNext (0x0..0xE; 0xD = H_SALT_FIN, 0xE = Profile/HD KDF, 0xF reserved). -/
inductive Site (P : Profile) where
  | rawMsg
  | double (dom : Nat) (second : Bool) (tag : Nat)
  | forsPrg (J i grp : Nat)
  | forsLeaf (J i idx : Nat)
  | forsNode (J i lv pos : Nat)
  | forsFold (J step : Nat)
  | wotsPrg (l tree leaf grp : Nat)
  | wotsStep (l tree leaf c s : Nat)
  | wotsFold (l tree leaf step : Nat)
  | htNode (l tree lv pos : Nat)
  deriving DecidableEq

def isDoubleDom (d : Nat) : Prop := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 12 ∨ d = 13 ∨ d = 14

def Site.Legal {P : Profile} : Site P → Prop
  | .rawMsg => True
  | .double d _ tag => isDoubleDom d ∧ tag < 2 ^ 53
  | .forsPrg J i grp => J < 2 ^ P.H ∧ i < P.k ∧ grp < 2 ^ P.a
  | .forsLeaf J i idx => J < 2 ^ P.H ∧ i < P.k ∧ idx < 2 ^ P.a
  | .forsNode J i lv pos => J < 2 ^ P.H ∧ i < P.k ∧ 1 ≤ lv ∧ lv ≤ P.a ∧ pos < 2 ^ (P.a - lv)
  | .forsFold J step => J < 2 ^ P.H ∧ step < 16
  | .wotsPrg l tr lf grp => l < P.d ∧ tr < P.nTrees l ∧ lf < 2 ^ P.layerH l ∧ grp < P.L
  | .wotsStep l tr lf c s => l < P.d ∧ tr < P.nTrees l ∧ lf < 2 ^ P.layerH l ∧ c < P.L ∧ s < P.w - 1
  | .wotsFold l tr lf step => l < P.d ∧ tr < P.nTrees l ∧ lf < 2 ^ P.layerH l ∧ step < 64
  | .htNode l tr lv pos =>
      l < P.d ∧ tr < P.nTrees l ∧ 1 ≤ lv ∧ lv ≤ P.layerH l ∧ pos < 2 ^ (P.layerH l - lv)

/-- Single profile-independent 58-bit tweak encoding (`a ≤ 13`: `35 + 5 + 13 = 53 b ≤ 54 b`). -/
def encode {P : Profile} : Site P → Nat
  | .rawMsg => 0
  | .double d second tag => d * 2 ^ 54 + (if second then 2 ^ 53 else 0) + tag
  | .forsPrg J i grp => 4 * 2 ^ 54 + J * 2 ^ 18 + i * 2 ^ 13 + grp
  | .forsLeaf J i idx => 5 * 2 ^ 54 + J * 2 ^ 18 + i * 2 ^ 13 + idx
  | .forsNode J i lv pos => 6 * 2 ^ 54 + J * 2 ^ 18 + i * 2 ^ 13 + heapNode P.a lv pos
  | .forsFold J step => 7 * 2 ^ 54 + J * 2 ^ 4 + step
  | .wotsPrg l tr lf grp => 8 * 2 ^ 54 + l * 2 ^ 42 + wotsIdx P l tr lf * 2 ^ 7 + grp
  | .wotsStep l tr lf c s => 9 * 2 ^ 54 + l * 2 ^ 44 + wotsIdx P l tr lf * 2 ^ 9 + c * 2 ^ 2 + s
  | .wotsFold l tr lf step => 10 * 2 ^ 54 + l * 2 ^ 41 + wotsIdx P l tr lf * 2 ^ 6 + step
  | .htNode l tr lv pos => 11 * 2 ^ 54 + l * 2 ^ 35 + wotsIdx P l tr (heapNode (P.layerH l) lv pos)

def Site.dom {P : Profile} : Site P → Nat
  | .rawMsg => 0 | .double d _ _ => d | .forsPrg .. => 4 | .forsLeaf .. => 5
  | .forsNode .. => 6 | .forsFold .. => 7 | .wotsPrg .. => 8 | .wotsStep .. => 9
  | .wotsFold .. => 10 | .htNode .. => 11

theorem encode_range {P : Profile} (hP : P.Valid) (s : Site P) (hs : s.Legal) :
    encode s / 2 ^ 54 = s.dom ∧ encode s < 15 * 2 ^ 54 ∧ 64 * encode s + 31 < 2 ^ 64 := by
  obtain ⟨_,hd,_,hH,_,hk,_,ha,_,hL,_,hw,_⟩ := hP
  have powH : 2 ^ P.H ≤ 2 ^ 35 := Nat.pow_le_pow_right (by decide) hH
  have powA : 2 ^ P.a ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) ha
  cases s with
  | rawMsg => simp [encode, Site.dom]
  | double d sec tag =>
    obtain ⟨hd',ht⟩ := hs
    rcases hd' with rfl|rfl|rfl|rfl|rfl|rfl <;> cases sec <;> simp [encode, Site.dom] <;> omega
  | forsPrg J i grp => obtain ⟨hJ,hi,hg⟩ := hs; simp only [encode, Site.dom]; omega
  | forsLeaf J i idx => obtain ⟨hJ,hi,hg⟩ := hs; simp only [encode, Site.dom]; omega
  | forsNode J i lv pos =>
    obtain ⟨hJ,hi,h1,h2,hp⟩ := hs
    have hn := (heapNode_bounds h1 h2 hp).2
    simp only [encode, Site.dom]; omega
  | forsFold J step => obtain ⟨hJ,hst⟩ := hs; simp only [encode, Site.dom]; omega
  | wotsPrg l tr lf grp =>
    obtain ⟨hl,htr,hlf,hg⟩ := hs
    have hw' := wotsIdx_lt P l tr lf hl htr hlf
    simp only [encode, Site.dom]; omega
  | wotsStep l tr lf c s =>
    obtain ⟨hl,htr,hlf,hc,hs'⟩ := hs
    have hw' := wotsIdx_lt P l tr lf hl htr hlf
    simp only [encode, Site.dom]; omega
  | wotsFold l tr lf step =>
    obtain ⟨hl,htr,hlf,hst⟩ := hs
    have hw' := wotsIdx_lt P l tr lf hl htr hlf
    simp only [encode, Site.dom]; omega
  | htNode l tr lv pos =>
    obtain ⟨hl,htr,h1,h2,hp⟩ := hs
    have hn := (heapNode_bounds h1 h2 hp).2
    have hw' := wotsIdx_lt P l tr _ hl htr hn
    simp only [encode, Site.dom]; omega

theorem encode_injective {P : Profile} (hP : P.Valid) {s1 s2 : Site P}
    (h1 : s1.Legal) (h2 : s2.Legal) (eq : encode s1 = encode s2) : s1 = s2 := by
  have hd : s1.dom = s2.dom :=
    (encode_range hP s1 h1).1.symm.trans ((congrArg (· / 2 ^ 54) eq).trans (encode_range hP s2 h2).1)
  obtain ⟨_,hdm,_,hH,_,hk,_,ha,_,hL,_,hw,_⟩ := hP
  have powH : 2 ^ P.H ≤ 2 ^ 35 := Nat.pow_le_pow_right (by decide) hH
  have powA : 2 ^ P.a ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) ha
  cases s1 <;> cases s2 <;> simp only [Site.dom] at hd
  · rfl
  · exfalso; rcases h2.1 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  all_goals try (exfalso; omega)
  all_goals try (exfalso; rcases h1.1 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
  all_goals try (exfalso; rcases h2.1 with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
  · obtain ⟨_,ht1⟩ := h1; obtain ⟨_,ht2⟩ := h2
    subst hd
    cases ‹Bool› <;> cases ‹Bool› <;> simp only [encode, Bool.false_eq_true, ↓reduceIte] at eq <;> first | omega | (congr 1; omega)
  · obtain ⟨_,_,_⟩ := h1; obtain ⟨_,_,_⟩ := h2; simp only [encode] at eq; congr 1 <;> omega
  · obtain ⟨_,_,_⟩ := h1; obtain ⟨_,_,_⟩ := h2; simp only [encode] at eq; congr 1 <;> omega
  · rename_i J1 i1 lv1 pos1 J2 i2 lv2 pos2
    obtain ⟨_,_,a1,b1,p1⟩ := h1; obtain ⟨_,_,a2,b2,p2⟩ := h2
    have n1 := (heapNode_bounds a1 b1 p1).2; have n2 := (heapNode_bounds a2 b2 p2).2
    simp only [encode] at eq
    have he : heapNode P.a lv1 pos1 = heapNode P.a lv2 pos2 := by omega
    obtain ⟨rfl,rfl⟩ := heapNode_inj b1 p1 b2 p2 he
    congr 1 <;> omega
  · obtain ⟨_,_⟩ := h1; obtain ⟨_,_⟩ := h2; simp only [encode] at eq; congr 1 <;> omega
  · rename_i l1 t1 f1 g1 l2 t2 f2 g2
    obtain ⟨hl1,ht1,hf1,_⟩ := h1; obtain ⟨hl2,ht2,hf2,_⟩ := h2
    have w1 := wotsIdx_lt P _ _ _ hl1 ht1 hf1; have w2 := wotsIdx_lt P _ _ _ hl2 ht2 hf2
    simp only [encode] at eq
    have : l1 = l2 := by omega
    subst this
    obtain ⟨rfl,rfl⟩ := wotsIdx_inj P l1 t1 f1 t2 f2 hf1 hf2 (by omega)
    congr 1; omega
  · rename_i l1 t1 f1 c1 s1 l2 t2 f2 c2 s2
    obtain ⟨hl1,ht1,hf1,_,_⟩ := h1; obtain ⟨hl2,ht2,hf2,_,_⟩ := h2
    have w1 := wotsIdx_lt P _ _ _ hl1 ht1 hf1; have w2 := wotsIdx_lt P _ _ _ hl2 ht2 hf2
    simp only [encode] at eq
    have : l1 = l2 := by omega
    subst this
    obtain ⟨rfl,rfl⟩ := wotsIdx_inj P l1 t1 f1 t2 f2 hf1 hf2 (by omega)
    congr 1 <;> omega
  · rename_i l1 t1 f1 st1 l2 t2 f2 st2
    obtain ⟨hl1,ht1,hf1,_⟩ := h1; obtain ⟨hl2,ht2,hf2,_⟩ := h2
    have w1 := wotsIdx_lt P _ _ _ hl1 ht1 hf1; have w2 := wotsIdx_lt P _ _ _ hl2 ht2 hf2
    simp only [encode] at eq
    have : l1 = l2 := by omega
    subst this
    obtain ⟨rfl,rfl⟩ := wotsIdx_inj P l1 t1 f1 t2 f2 hf1 hf2 (by omega)
    congr 1; omega
  · rename_i l1 t1 lv1 p1' l2 t2 lv2 p2'
    obtain ⟨hl1,ht1,a1,b1,p1⟩ := h1; obtain ⟨hl2,ht2,a2,b2,p2⟩ := h2
    have n1 := (heapNode_bounds a1 b1 p1).2; have n2 := (heapNode_bounds a2 b2 p2).2
    have w1 := wotsIdx_lt P _ _ _ hl1 ht1 n1; have w2 := wotsIdx_lt P _ _ _ hl2 ht2 n2
    simp only [encode] at eq
    have : l1 = l2 := by omega
    subst this
    obtain ⟨rfl,he⟩ := wotsIdx_inj P l1 t1 _ t2 _ n1 n2 (by omega)
    obtain ⟨rfl,rfl⟩ := heapNode_inj b1 p1 b2 p2 he
    rfl

end SlincsVNext.Tweak
open SlincsVNext.Tweak
#print axioms heapNode_bounds
#print axioms heapNode_inj
#print axioms cumBelow_step
#print axioms cumBelow_le_H
#print axioms wotsIdx_lt
#print axioms wotsIdx_inj
#print axioms encode_range
#print axioms encode_injective
