/-!
# `BLINCS-0x67[BLAKE3]` Structural, Domain-Separation, `top_mid`, and 2-Phase `SM-TCR` Proofs

Machine-checked Lean 4 (`v4.36.0`) formalization faithful to `blincs_0x67_ref.py`:
1. Exact `BLINCS-0x67-{B,F,S}` parameters (`48 B` `VK = pk_seed(16) || root32(32)`,
   `80 B` `R || VK` 2-block `K_msg` input, `5,920 / 5,312 / 5,360 B` signatures, exact
   internal-node caches including `root32`, `H + k*a ≤ 256`, exact `32 B` `SUITE_ID`s).
2. Exact bitwise domain-separation, range (`t < 2^58`, `v[13] ≥ 3 * 2^22`), pairwise
   disjointness, and per-field injectivity for ALL 8 internal `m = 0` counter packers
   (`0x3..0xA`), plus `BLAKE3` flag-byte separation (`v[15] = 27`).
3. Constructive 2-phase `simd_fold_m0` Target-Collision-Resistance (`SM-TCR`) extractor
   (`extractM0Fold` + `simdFold2Phase_honest_tcr`) proving any distinct colliding input
   matrix yields an explicit `(phase, lane, step)` colliding specifically with the HONEST
   single-call evaluation at `(phase, lane, step)`.
4. Exact `top_mid` Merkle-path split equivalence (`merkleRange_split_iff`).
5. Arithmetic compositions of external `drat-trim` single-characteristic Markov ARX bounds.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace Blincs128.Blincs0x67Whitebox

/-! ## §1. Exact `BLINCS-0x67` Profile Parameters (`48 B` `VK`, `top_mid`, `suite_id`) -/

theorem vk_bytes_0x67 : 16 + 32 = 48 := rfl
theorem kmsg_payload_0x67 : 32 + 48 = 80 ∧ 64 + 16 = 80 := by decide

theorem sig_bytes_0x67_B : 32 + 5 * 16 + 13 * 11 * 16 + 4 * 46 * 16 + 36 * 16 = 5920 := rfl
theorem sig_bytes_0x67_F : 32 + 4 * 16 + 13 * 12 * 16 + 3 * 46 * 16 + 32 * 16 = 5312 := rfl
theorem sig_bytes_0x67_S : 32 + 5 * 16 + 14 * 11 * 16 + 4 * 35 * 16 + 34 * 16 = 5360 := rfl

/-- Exact internal-node cache (`h ≥ 1`) bytes INCLUDING `root32` (`32 B` instead of `16 B`):
`(2^h_top - 2) * 16 + 32 = 2^h_top * 16`. -/
theorem cache_bytes_0x67_exact :
    (2 ^ 15 - 2) * 16 + 32 = 512 * 1024 ∧
    (2 ^ 16 - 2) * 16 + 32 = 1024 * 1024 ∧
    (2 ^ 14 - 2) * 16 + 32 = 256 * 1024 := by decide

/-- `H + k * a ≤ 256` fits in a single 32-byte `H_msg` output for all three profiles. -/
theorem hmsg_bits_fit_256_0x67 :
    36 + 13 * 10 = 166 ∧ 166 ≤ 256 ∧
    32 + 13 * 11 = 175 ∧ 175 ≤ 256 ∧
    34 + 14 * 10 = 174 ∧ 174 ≤ 256 := by decide

/-- Exact 32-byte ASCII `SUITE_ID_32` constants (31 ASCII bytes + trailing NUL byte = 32 B). -/
theorem suite_ids_len_32 :
    "BLINCS-128-BLAKE3-0x67B-SUITEID".length + 1 = 32 ∧
    "BLINCS-128-BLAKE3-0x67F-SUITEID".length + 1 = 32 ∧
    "BLINCS-128-BLAKE3-0x67S-SUITEID".length + 1 = 32 := by decide

/-- Compression-call savings of 2-phase `m = 0` folding (`n + n_lanes`) vs binary `C_2` (`2(n - 1)`). -/
theorem simd_fold_savings_0x67 :
    6 + 6 + 6 + 6 + 6 + 6 + 5 + 5 = 46 ∧ 46 + 8 = 54 ∧ 54 < 2 * (46 - 1) ∧
    5 * 7 = 35 ∧ 35 + 7 = 42 ∧ 42 < 2 * (35 - 1) ∧
    4 + 3 + 3 + 3 = 13 ∧ 13 + 4 = 17 ∧ 17 < 2 * (13 - 1) ∧
    4 + 4 + 3 + 3 = 14 ∧ 14 + 4 = 18 ∧ 18 < 2 * (14 - 1) := by decide

/-! ## §2. `BLAKE3` Flag Separation & All-8 Counter Packers (`0x3..0xA`) -/

def flagChunkStart : Nat := 1
def flagChunkEnd   : Nat := 2
def flagParent     : Nat := 4
def flagRoot       : Nat := 8
def flagKeyedHash  : Nat := 16
def flagDeriveCtx  : Nat := 32
def flagDeriveMat  : Nat := 64
def blincsFlagsD27 : Nat :=
  flagKeyedHash ||| flagChunkStart ||| flagChunkEnd ||| flagRoot

theorem flag_separation_0x67 :
    blincsFlagsD27 = 27 ∧
    (blincsFlagsD27 &&& flagKeyedHash = flagKeyedHash) ∧
    (blincsFlagsD27 &&& flagParent = 0) ∧
    (blincsFlagsD27 &&& flagDeriveCtx = 0) ∧
    (blincsFlagsD27 &&& flagDeriveMat = 0) := by decide

theorem flag_unkeyed_ne_d27 (f : Nat) (h : f &&& flagKeyedHash = 0) : f ≠ blincsFlagsD27 := by
  intro heq; rw [heq] at h; revert h; decide

/-- General domain counter packer matching `blincs_0x67_ref.py`: `t = (dom <<< 54) ||| body`. -/
def packDom (dom body : Nat) : Nat := dom * 2 ^ 54 + body

theorem packDom_range_and_v13 (dom body : Nat)
    (hdom_lo : 3 ≤ dom) (hdom_hi : dom ≤ 10) (hbody : body < 2 ^ 54) :
    packDom dom body < 2 ^ 58 ∧
    64 * packDom dom body < 2 ^ 64 ∧
    3 * 2 ^ 22 ≤ packDom dom body / 2 ^ 32 ∧
    packDom dom body / 2 ^ 54 = dom := by
  unfold packDom
  omega

/-- Any two structured calls with distinct domain tags `dom1 ≠ dom2` produce distinct `t`. -/
theorem packDom_pairwise_disjoint (d1 d2 b1 b2 : Nat)
    (hb1 : b1 < 2 ^ 54) (hb2 : b2 < 2 ^ 54) (hne : d1 ≠ d2) :
    packDom d1 b1 ≠ packDom d2 b2 := by
  unfold packDom; omega

/-- Outer `0x0..0x2` hashes have chunk counter `c < 2^48` (`|M| ≤ 2^58 B`), strictly below `packDom`. -/
theorem outer_chunk_counter_disjoint (c dom body : Nat)
    (hc : c < 2 ^ 48) (hdom : 3 ≤ dom) :
    c ≠ packDom dom body := by
  unfold packDom; omega

/-- Exact 8 internal `m = 0` counter packers (`0x3..0xA`) matching `blincs_0x67_ref.py` bit-for-bit. -/
def packWotsChain (layer gi chain step : Nat) : Nat :=
  packDom 0x3 (layer * 2 ^ 46 + gi * 2 ^ 10 + chain * 2 ^ 4 + step)
def packForsLeaf (J j leaf : Nat) : Nat :=
  packDom 0x4 (J * 2 ^ 15 + j * 2 ^ 11 + leaf)
def packForsNode (J j heap step : Nat) : Nat :=
  packDom 0x5 (J * 2 ^ 16 + j * 2 ^ 12 + heap * 2 + step)
def packHtNode (layer h_ell tid heap step : Nat) : Nat :=
  packDom 0x6 (layer * 2 ^ 37 + (tid * 2 ^ h_ell + heap) * 2 + step)
def packForsRoot (J phase lane step : Nat) : Nat :=
  packDom 0x7 (J * 2 ^ 8 + phase * 2 ^ 7 + lane * 2 ^ 4 + step)
def packWotsPrf (layer gi chain : Nat) : Nat :=
  packDom 0x8 (layer * 2 ^ 42 + gi * 2 ^ 6 + chain)
def packForsPrf (J j leaf : Nat) : Nat :=
  packDom 0x9 (J * 2 ^ 15 + j * 2 ^ 11 + leaf)
def packWotsOtk (layer gi phase lane step : Nat) : Nat :=
  packDom 0xA (layer * 2 ^ 46 + gi * 2 ^ 8 + phase * 2 ^ 7 + lane * 2 ^ 4 + step)

theorem packWotsChain_inj (l1 l2 g1 g2 c1 c2 s1 s2 : Nat)
    (_hl1 : l1 < 4) (_hl2 : l2 < 4) (hg1 : g1 < 2 ^ 36) (hg2 : g2 < 2 ^ 36)
    (hc1 : c1 < 64) (hc2 : c2 < 64) (hs1 : s1 < 16) (hs2 : s2 < 16)
    (h : packWotsChain l1 g1 c1 s1 = packWotsChain l2 g2 c2 s2) :
    l1 = l2 ∧ g1 = g2 ∧ c1 = c2 ∧ s1 = s2 := by
  unfold packWotsChain packDom at h; omega

theorem packForsLeaf_inj (J1 J2 j1 j2 f1 f2 : Nat)
    (_hJ1 : J1 < 2 ^ 36) (_hJ2 : J2 < 2 ^ 36) (hj1 : j1 < 16) (hj2 : j2 < 16)
    (hf1 : f1 < 2 ^ 11) (hf2 : f2 < 2 ^ 11)
    (h : packForsLeaf J1 j1 f1 = packForsLeaf J2 j2 f2) :
    J1 = J2 ∧ j1 = j2 ∧ f1 = f2 := by
  unfold packForsLeaf packDom at h; omega

theorem packForsNode_inj (J1 J2 j1 j2 h1 h2 s1 s2 : Nat)
    (_hJ1 : J1 < 2 ^ 36) (_hJ2 : J2 < 2 ^ 36) (hj1 : j1 < 16) (hj2 : j2 < 16)
    (hh1 : h1 < 2 ^ 11) (hh2 : h2 < 2 ^ 11) (hs1 : s1 < 2) (hs2 : s2 < 2)
    (h : packForsNode J1 j1 h1 s1 = packForsNode J2 j2 h2 s2) :
    J1 = J2 ∧ j1 = j2 ∧ h1 = h2 ∧ s1 = s2 := by
  unfold packForsNode packDom at h; omega

theorem packHtNode_inj (h_ell l1 l2 t1 t2 u1 u2 s1 s2 : Nat)
    (_hl1 : l1 < 4) (_hl2 : l2 < 4) (hu1 : u1 < 2 ^ h_ell) (hu2 : u2 < 2 ^ h_ell)
    (hp1 : t1 * 2 ^ h_ell + u1 < 2 ^ 36) (hp2 : t2 * 2 ^ h_ell + u2 < 2 ^ 36)
    (hs1 : s1 < 2) (hs2 : s2 < 2)
    (h : packHtNode l1 h_ell t1 u1 s1 = packHtNode l2 h_ell t2 u2 s2) :
    l1 = l2 ∧ t1 = t2 ∧ u1 = u2 ∧ s1 = s2 := by
  unfold packHtNode packDom at h
  have h1 : l1 = l2 ∧ t1 * 2 ^ h_ell + u1 = t2 * 2 ^ h_ell + u2 ∧ s1 = s2 := by omega
  rcases h1 with ⟨rfl, hpack, rfl⟩
  have hpos : 0 < 2 ^ h_ell := Nat.two_pow_pos h_ell
  have hq := congrArg (· / 2 ^ h_ell) hpack
  have hr := congrArg (· % 2 ^ h_ell) hpack
  rw [Nat.mul_comm t1, Nat.mul_comm t2, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2, Nat.add_zero, Nat.add_zero] at hq
  rw [Nat.mul_comm t1, Nat.mul_comm t2, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hu2] at hr
  exact ⟨rfl, hq, hr, rfl⟩

theorem packForsRoot_inj (J1 J2 p1 p2 n1 n2 s1 s2 : Nat)
    (_hJ1 : J1 < 2 ^ 36) (_hJ2 : J2 < 2 ^ 36) (hp1 : p1 < 2) (hp2 : p2 < 2)
    (hn1 : n1 < 8) (hn2 : n2 < 8) (hs1 : s1 < 16) (hs2 : s2 < 16)
    (h : packForsRoot J1 p1 n1 s1 = packForsRoot J2 p2 n2 s2) :
    J1 = J2 ∧ p1 = p2 ∧ n1 = n2 ∧ s1 = s2 := by
  unfold packForsRoot packDom at h; omega

theorem packWotsPrf_inj (l1 l2 g1 g2 c1 c2 : Nat)
    (_hl1 : l1 < 4) (_hl2 : l2 < 4) (hg1 : g1 < 2 ^ 36) (hg2 : g2 < 2 ^ 36)
    (hc1 : c1 < 64) (hc2 : c2 < 64)
    (h : packWotsPrf l1 g1 c1 = packWotsPrf l2 g2 c2) :
    l1 = l2 ∧ g1 = g2 ∧ c1 = c2 := by
  unfold packWotsPrf packDom at h; omega

theorem packForsPrf_inj (J1 J2 j1 j2 f1 f2 : Nat)
    (_hJ1 : J1 < 2 ^ 36) (_hJ2 : J2 < 2 ^ 36) (hj1 : j1 < 16) (hj2 : j2 < 16)
    (hf1 : f1 < 2 ^ 11) (hf2 : f2 < 2 ^ 11)
    (h : packForsPrf J1 j1 f1 = packForsPrf J2 j2 f2) :
    J1 = J2 ∧ j1 = j2 ∧ f1 = f2 := by
  unfold packForsPrf packDom at h; omega

theorem packWotsOtk_inj (l1 l2 g1 g2 p1 p2 n1 n2 s1 s2 : Nat)
    (_hl1 : l1 < 4) (_hl2 : l2 < 4) (hg1 : g1 < 2 ^ 36) (hg2 : g2 < 2 ^ 36)
    (hp1 : p1 < 2) (hp2 : p2 < 2) (hn1 : n1 < 8) (hn2 : n2 < 8)
    (hs1 : s1 < 16) (hs2 : s2 < 16)
    (h : packWotsOtk l1 g1 p1 n1 s1 = packWotsOtk l2 g2 p2 n2 s2) :
    l1 = l2 ∧ g1 = g2 ∧ p1 = p2 ∧ n1 = n2 ∧ s1 = s2 := by
  unfold packWotsOtk packDom at h; omega

/-! ## §3. Constructive 2-Phase `simd_fold_m0` Target-Collision (`SM-TCR`) Extractor -/

/-- Exact sequential `m = 0` lane fold starting at `(step, acc)`. -/
def m0Fold {α : Type} (F : Nat → α → α → α) (step : Nat) (acc : α) : List α → α
  | []      => acc
  | x :: xs => m0Fold F (step + 1) (F step acc x) xs

/-- Honest accumulator state of `m0Fold F s a xs` immediately before step `s + idx`. -/
def m0FoldState {α : Type} (F : Nat → α → α → α) (s : Nat) (a : α) : List α → Nat → α
  | _,       0       => a
  | [],      _ + 1   => a
  | x :: xs, idx + 1 => m0FoldState F (s + 1) (F s a x) xs idx

/-- Computable single-lane `SM-TCR` collision extractor: given honest `(aHon, xs)` and
forged `(aAdv, ys)`, returns `(idx, uAdv, yAdv)` colliding with the HONEST evaluation at `s + idx`. -/
def extractM0Fold {α : Type} [DecidableEq α]
    (F : Nat → α → α → α) (s : Nat) (aHon aAdv : α) :
    List α → List α → Option (Nat × α × α)
  | [],      []      => none
  | x :: xs, y :: ys =>
    let oHon := F s aHon x
    let oAdv := F s aAdv y
    if oAdv = oHon then
      if aAdv ≠ aHon ∨ y ≠ x then some (0, aAdv, y)
      else (extractM0Fold F (s + 1) oHon oAdv xs ys).map fun (i, u, v) => (i + 1, u, v)
    else
      (extractM0Fold F (s + 1) oHon oAdv xs ys).map fun (i, u, v) => (i + 1, u, v)
  | _,       _       => none

theorem extractM0Fold_honest_tcr {α : Type} [DecidableEq α]
    (F : Nat → α → α → α) (s : Nat) (aHon aAdv : α) (xs ys : List α)
    (hlen : xs.length = ys.length)
    (hneq : aAdv ≠ aHon ∨ ys ≠ xs)
    (hcoll : m0Fold F s aAdv ys = m0Fold F s aHon xs) :
    ∃ (idx : Nat) (uAdv yAdv : α) (hidx : idx < xs.length),
      extractM0Fold F s aHon aAdv xs ys = some (idx, uAdv, yAdv) ∧
      (uAdv ≠ m0FoldState F s aHon xs idx ∨ yAdv ≠ xs[idx]'hidx) ∧
      F (s + idx) uAdv yAdv = F (s + idx) (m0FoldState F s aHon xs idx) (xs[idx]'hidx) := by
  induction xs generalizing s aHon aAdv ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [m0Fold] at hcoll
      rcases hneq with h1 | h2
      · exact absurd hcoll h1
      · exact absurd rfl h2
    | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yt =>
      have hlen' : xt.length = yt.length := by simpa using hlen
      simp only [m0Fold] at hcoll
      by_cases hf : F s aAdv y = F s aHon x
      · by_cases hin : aAdv ≠ aHon ∨ y ≠ x
        · refine ⟨0, aAdv, y, Nat.zero_lt_succ _, ?_, hin, by simpa [m0FoldState] using hf⟩
          simp [extractM0Fold, hf, hin]
        · have ha : aAdv = aHon := Classical.byContradiction (fun h => hin (Or.inl h))
          have hx : y = x := Classical.byContradiction (fun h => hin (Or.inr h))
          have htail : yt ≠ xt := by
            rcases hneq with h1 | h2
            · exact absurd ha h1
            · intro ht; apply h2; rw [hx, ht]
          rcases ih (s + 1) (F s aHon x) (F s aAdv y) yt hlen' (Or.inr htail) hcoll with
            ⟨i, u, v, hi, hext, hdiff, hfeq⟩
          refine ⟨i + 1, u, v, Nat.succ_lt_succ hi, ?_, ?_, ?_⟩
          · simp only [extractM0Fold]
            rw [ite_eq_left_iff.mpr (fun hn => absurd hf hn),
                ite_eq_right_iff.mpr (fun hp => absurd hp hin), hext]
            rfl
          · simpa [m0FoldState] using hdiff
          · have hs : s + (i + 1) = (s + 1) + i := by omega
            rw [hs]; simpa [m0FoldState] using hfeq
      · rcases ih (s + 1) (F s aHon x) (F s aAdv y) yt hlen' (Or.inl hf) hcoll with
          ⟨i, u, v, hi, hext, hdiff, hfeq⟩
        refine ⟨i + 1, u, v, Nat.succ_lt_succ hi, ?_, ?_, ?_⟩
        · simp [extractM0Fold, hf, hext]
        · simpa [m0FoldState] using hdiff
        · have hs : s + (i + 1) = (s + 1) + i := by omega
          rw [hs]; simpa [m0FoldState] using hfeq

/-- Exact 2-phase `simd_fold_m0` matching `blincs_0x67_ref.py`:
Phase 0 folds each lane `li` starting from `pk` at step 0; Phase 1 folds lane outputs from `pk`. -/
def simdLaneOut {α : Type} (F : Nat → Nat → Nat → α → α → α) (pk : α) (li : Nat) (lane : List α) : α :=
  m0Fold (F 0 li) 0 pk lane

def simdLaneOuts {α : Type} (F : Nat → Nat → Nat → α → α → α) (pk : α) (li : Nat) : List (List α) → List α
  | []      => []
  | l :: ls => simdLaneOut F pk li l :: simdLaneOuts F pk (li + 1) ls

def simdFold2Phase {α : Type} (F : Nat → Nat → Nat → α → α → α) (pk : α) (lanes : List (List α)) : α :=
  m0Fold (F 1 0) 0 pk (simdLaneOuts F pk 0 lanes)

/-- Find the first lane index where two same-shape lane lists differ. -/
def findDiffLane {α : Type} [DecidableEq α] (li : Nat) :
    List (List α) → List (List α) → Option (Nat × List α × List α)
  | [],        []        => none
  | l1 :: ls1, l2 :: ls2 =>
    if l2 ≠ l1 then some (li, l1, l2) else findDiffLane (li + 1) ls1 ls2
  | _,         _         => none

theorem simdLaneOuts_len {α : Type} (F : Nat → Nat → Nat → α → α → α) (pk : α) (li : Nat)
    (ls : List (List α)) : (simdLaneOuts F pk li ls).length = ls.length := by
  induction ls generalizing li with
  | nil => rfl
  | cons _ _ ih => simp [simdLaneOuts, ih]

/-- Pure-core same-shape predicate for two lists of lanes. -/
inductive SameShape {α : Type} : List (List α) → List (List α) → Prop
  | nil : SameShape [] []
  | cons {l1 l2 : List α} {ls1 ls2 : List (List α)} :
      l1.length = l2.length → SameShape ls1 ls2 → SameShape (l1 :: ls1) (l2 :: ls2)

theorem SameShape.length_eq {α : Type} {hs as : List (List α)} (h : SameShape hs as) :
    hs.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **2-Phase `simd_fold_m0` Constructive `SM-TCR` Theorem:**
Any distinct same-shape input matrix `adv ≠ hon` with `simdFold2Phase F pk adv = simdFold2Phase F pk hon`
yields an explicit `(phase, lane, step, uAdv, yAdv)` colliding specifically with the HONEST
compression call `F phase lane step uHon xHon` in either Phase 1 (if lane outputs differ)
or Phase 0 at the first differing lane (if all lane outputs coincide). -/
theorem simdFold2Phase_honest_tcr {α : Type} [DecidableEq α]
    (F : Nat → Nat → Nat → α → α → α) (pk : α)
    (hon adv : List (List α))
    (hshape : SameShape hon adv)
    (hneq : adv ≠ hon)
    (hcoll : simdFold2Phase F pk adv = simdFold2Phase F pk hon) :
    (∃ (idx : Nat) (uAdv yAdv : α) (hidx : idx < (simdLaneOuts F pk 0 hon).length),
        extractM0Fold (F 1 0) 0 pk pk (simdLaneOuts F pk 0 hon) (simdLaneOuts F pk 0 adv) =
          some (idx, uAdv, yAdv) ∧
        (uAdv ≠ m0FoldState (F 1 0) 0 pk (simdLaneOuts F pk 0 hon) idx ∨
         yAdv ≠ (simdLaneOuts F pk 0 hon)[idx]'hidx) ∧
        F 1 0 idx uAdv yAdv =
          F 1 0 idx (m0FoldState (F 1 0) 0 pk (simdLaneOuts F pk 0 hon) idx)
                    ((simdLaneOuts F pk 0 hon)[idx]'hidx)) ∨
    (∃ (li : Nat) (lHon lAdv : List α) (idx : Nat) (uAdv yAdv : α) (hidx : idx < lHon.length),
        findDiffLane 0 hon adv = some (li, lHon, lAdv) ∧
        extractM0Fold (F 0 li) 0 pk pk lHon lAdv = some (idx, uAdv, yAdv) ∧
        (uAdv ≠ m0FoldState (F 0 li) 0 pk lHon idx ∨ yAdv ≠ lHon[idx]'hidx) ∧
        F 0 li idx uAdv yAdv =
          F 0 li idx (m0FoldState (F 0 li) 0 pk lHon idx) (lHon[idx]'hidx)) := by
  by_cases ho : simdLaneOuts F pk 0 adv ≠ simdLaneOuts F pk 0 hon
  · left
    have hlen : (simdLaneOuts F pk 0 hon).length = (simdLaneOuts F pk 0 adv).length := by
      rw [simdLaneOuts_len, simdLaneOuts_len, hshape.length_eq]
    rcases extractM0Fold_honest_tcr (F 1 0) 0 pk pk
      (simdLaneOuts F pk 0 hon) (simdLaneOuts F pk 0 adv) hlen (Or.inr ho) hcoll with
      ⟨idx, u, y, hidx, hext, hdiff, hfeq⟩
    exact ⟨idx, u, y, hidx, hext, hdiff, by simpa using hfeq⟩
  · right
    have heqOuts : simdLaneOuts F pk 0 adv = simdLaneOuts F pk 0 hon :=
      Classical.byContradiction ho
    suffices ∀ (li : Nat) (hs as : List (List α)),
        SameShape hs as →
        as ≠ hs → simdLaneOuts F pk li as = simdLaneOuts F pk li hs →
        ∃ (lj : Nat) (lH lA : List α) (idx : Nat) (u y : α) (hidx : idx < lH.length),
          findDiffLane li hs as = some (lj, lH, lA) ∧
          extractM0Fold (F 0 lj) 0 pk pk lH lA = some (idx, u, y) ∧
          (u ≠ m0FoldState (F 0 lj) 0 pk lH idx ∨ y ≠ lH[idx]'hidx) ∧
          F 0 lj idx u y = F 0 lj idx (m0FoldState (F 0 lj) 0 pk lH idx) (lH[idx]'hidx) by
      exact this 0 hon adv hshape hneq heqOuts
    intro li hs as hsh
    induction hsh generalizing li with
    | nil => intro hne; exact absurd rfl hne
    | cons hlen hrest ih =>
      rename_i l1 l2 ls1 ls2
      intro hne houts
      simp only [simdLaneOuts, List.cons.injEq] at houts
      by_cases hl : l2 ≠ l1
      · rcases extractM0Fold_honest_tcr (F 0 li) 0 pk pk l1 l2 hlen (Or.inr hl) houts.1 with
          ⟨idx, u, y, hidx, hext, hdiff, hfeq⟩
        exact ⟨li, l1, l2, idx, u, y, hidx, by simp [findDiffLane, hl], hext, hdiff, by simpa using hfeq⟩
      · have hlEq : l2 = l1 := Classical.byContradiction hl
        have htailNe : ls2 ≠ ls1 := fun h => hne (by rw [hlEq, h])
        rcases ih (li + 1) htailNe houts.2 with ⟨lj, lH, lA, idx, u, y, hidx, hf, hext, hdiff, hfeq⟩
        exact ⟨lj, lH, lA, idx, u, y, hidx, by simp [findDiffLane, hl, hf], hext, hdiff, hfeq⟩

/-! ## §4. Exact `top_mid` Merkle-Path Split Equivalence -/

def merkleStep {α : Type} (H : Nat → α → α → α) (pos : Nat) (cur sib : α) : α :=
  let parent := pos / 2
  if pos % 2 = 0 then H parent cur sib else H parent sib cur

def merkleRange {α : Type} (H : Nat → α → α → α) : Nat → α → List α → α
  | _,   cur, []        => cur
  | pos, cur, s :: auth => merkleRange H (pos / 2) (merkleStep H pos cur s) auth

theorem merkleRange_append {α : Type} (H : Nat → α → α → α) (pos : Nat) (cur : α)
    (a1 a2 : List α) :
    merkleRange H pos cur (a1 ++ a2) =
      merkleRange H (pos / 2 ^ a1.length) (merkleRange H pos cur a1) a2 := by
  induction a1 generalizing pos cur with
  | nil => simp [merkleRange]
  | cons s rest ih =>
    simp only [List.cons_append, merkleRange, List.length_cons]
    rw [ih, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- **`top_mid` Split Soundness & Completeness:**
Splitting the top Merkle path `a1 ++ a2` at checkpoint `topMid` accepts iff the unsplit
path reaches `root32` AND `topMid` equals the unique honest intermediate node. -/
theorem merkleRange_split_iff {α : Type} (H : Nat → α → α → α) (pos : Nat) (leaf topMid root32 : α)
    (a1 a2 : List α) :
    (merkleRange H pos leaf a1 = topMid ∧
     merkleRange H (pos / 2 ^ a1.length) topMid a2 = root32) ↔
    (merkleRange H pos leaf (a1 ++ a2) = root32 ∧
     merkleRange H pos leaf a1 = topMid) := by
  rw [merkleRange_append]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1]; exact ⟨h2, rfl⟩
  · rintro ⟨h2, h1⟩; rw [h1] at h2; exact ⟨h1, h2⟩

/-! ## §5. Arithmetic Compositions of External `drat-trim` Single-Characteristic Markov Bounds -/

/-- External `drat-trim` UNSAT lower bounds composed across 14 semi-rounds (7R `BLAKE3`, `m = 0`):
  - Min over ALL keyed `m = 0` call shapes (`v07` `C_2` Call 2 / fold `s ≥ 1`, 5-col cover `r=3 ≥ 38`):
    `38 + 3×30 = 128` (arb), `38 + 60 + 24 = 122` (128-bit coll; vs `2^64` generic birthday)
  - `v47` (`C_1` / Step 0, `CERT_diff_blake_v47_r3_B45_*`, 5-col cover `r=3 ≥ 46`):
    `46 + 3×30 = 136` (arb; `+6 b` over `0x66`'s `130 b`), `46 + 60 + 24 = 130` (128-bit coll)
  - `0x8`/`0x9` PRF (`Δt ≠ 0`): `37 + 3×30 = 127` (arb), `37 + 60 + 35 = 132` (256-bit coll)
  - Unconstrained 512-bit linear `|cor|^2` across all `m = 0` domains: `2 * (23 + 3×18) = 154` -/
theorem drat_composition_arithmetic_0x67 :
    38 + 30 + 30 + 30 = 128 ∧
    38 + 30 + 30 + 24 = 122 ∧
    46 + 30 + 30 + 30 = 136 ∧
    46 + 30 + 30 + 24 = 130 ∧
    37 + 30 + 30 + 30 = 127 ∧
    37 + 30 + 30 + 35 = 132 ∧
    2 * (23 + 18 + 18 + 18) = 154 := by decide

end Blincs128.Blincs0x67Whitebox
