/-
  Blincs128.Blincs0x66Transparent — Lean 4 Mechanized Combinatorial Lemmas,
  Wire/Domain Packing, and Sound Segment-Weight Compositions for BLINCS-0x66.

  Exact scope verified by Lean 4 v4.36.0 (0 warnings, 0 `sorry`, 0 `native_decide`,
  0 custom axioms):
    1. Exact parameters, `4,808 B` wire size, `1,048,560 B` (< 1.0 MiB) pruned L2 cache,
       injective 56-bit `addr` packing for `BLINCS-0x66[Π]`, and prefix-free 58-bit `t`
       packing (`137–145` b seed on `0x5/0x9/C_1`, telescoping `2^32 - 1` hypertree nodes)
       for `BLINCS-0x66[BLAKE3]`.
    2. Standard NIST FIPS 205 `w = 16` (`L1 = 32, L2 = 3, L = 35`) WOTS+ checksum
       incomparability (`wots16_checksum_forces_smaller_digit`).
    3. Explicit constructive `SM-DSPR`-free WOTS+ chain extraction lemmas for both
       `d' < d` (`wots_chain_dspr_free_extraction`) and `d' = d` (`wots_chain_equal_digit_extraction`),
       pinning the exact forgery-derived preimage witness `chainIter F d' (d - 1 - d') x_forged`
       and the exact honest chain node `chainIter F d j x_d` in the `SM-TCR` collision disjunct.
    4. Exhaustive 3-case tree-node collision partition (`two_call_m0_tree_node_cases`) and
       sound boundary-respecting 2-call fold-chain differential bound (`two_call_fold_chain_sound_lb`).
    5. Sound arithmetic compositions of `drat-trim`-verified single-characteristic Markov trail-weight
       lower bounds (`cor_0x66_14sr_v03_arb_ge_130`, `cor_0x66_14sr_v07_arb_ge_112`,
       `cor_0x66_14sr_prf_arb_ge_127`, `cor_0x66_14sr_prf_coll256_ge_132`,
       `cor_0x66_14sr_v03_coll128`, `cor_0x66_14sr_lin128_ge_150`, `cor_0x66_14sr_lin256_ge_130`,
       and `cor_0x66_0x3_chain_ge_112`), where SAT segment lower bounds enter explicitly as theorem
       hypotheses (quantified over in-range parity-matched windows `s + 4 ≤ 14` with `s % 2 = 0`
       for column-start or `s % 2 = 1` for diagonal-start) rather than axioms.
  (Probabilistic game hops, `mu-SM-oPRE`, `42 · mu-SM-UD` / superset `14 · mu-SM-UD`, and
   `drat-trim`/CNF-encoding soundness are proved on paper. Sections 4–5 and the BLAKE3 58-bit `t`
   packers belong to the companion white-box paper on `BLINCS-0x66[BLAKE3]`.)
-/
import Blincs128.Blincs0x65
import Blincs128.BitLevelArxBounds

namespace Blincs128.Blincs0x66Transparent

open Blincs128.Blincs0x65
open Blincs128.BitLevelArx

-- ============================================================================
-- 1. NORMATIVE BLINCS-0x66 PARAMETERS, EXACT 4,808 B WIRE & DOMAIN PACKING
-- ============================================================================

def h0 : Nat := 7
def h1 : Nat := 7
def h2 : Nat := 18
def H_total : Nat := h0 + h1 + h2       -- 32
def forsK : Nat := 13
def forsA : Nat := 11
def wotsW : Nat := 16
def wotsL1 : Nat := 32
def wotsL2 : Nat := 3
def wotsL : Nat := wotsL1 + wotsL2      -- 35

theorem H_total_eq_32 : H_total = 32 := rfl
theorem wotsL_eq_35 : wotsL = 35 := rfl

/-- `0x3 H_SUBSET` requires `32 + 13 * 11 = 175` bits, fitting strictly inside ONE 256-bit `B3_32` call. -/
theorem subset_bits_fit_single_b3_32 : H_total + forsK * forsA = 175 ∧ 175 ≤ 256 := by
  decide

/-- Exact `4,808`-byte signature wire layout (zero counters `ctr_f`/`ctr_w`, zero unused bytes):
    `R(32) + pk_seed(24) + 4 ckpts(64) + 13 FORS leaves(208) + 3×35 WOTS+(1680) + 175 siblings(2800)`. -/
theorem wire_size_0x66_exact_4808 :
    32 + 24 + 4 * 16 + forsK * 16 + 3 * wotsL * 16 + (forsK * forsA + H_total) * 16 = 4808 := by
  decide

/-- 11-wave parallel verification depth: `L2` splits `9 + 9` at `top_mid`, matching `forsA = 11`. -/
theorem parallel_verify_waves_11 :
    max forsA (max h0 (max h1 (h2 / 2))) = 11 := by
  decide

/-- Pruned L2 cache (`h = 3..18`, exact `2^16 - 1 = 65,535` nodes = `1,048,560` B < `1.0 MiB`)
    requires recomputing only `7` sibling WOTS+ leaves per signature. -/
theorem l2_cache_exact_under_1mib :
    (2 ^ (h2 - 3 + 1) - 1) * 16 = 1048560 ∧ 1048560 < 1048576 ∧ 2 ^ 3 - 1 = 7 := by
  decide

/-- Prefix-free 58-bit `t` allocation (`0 ≤ t < 2^58 => seek = 64*t < 2^64`), with exact
    full-range `32`-bit `gi` at Layer 0 (`2^32` L0 leaves) and telescoping hypertree node count:
    - `[0, 2^54)`: raw `BLAKE3_keyed_hash` chunk counters (`|M| < 2^64` B)
    - `[2^54, 2^55)`: 11 sub-domains (`0001 || sub(4) || pay(50)`):
        * `0x4`: `gi0(32) + pair(14) = 46 <= 50`
        * `0x7`: `gi0(32) + idx(4, <12) + call(1) = 37` -> 13 b `P_hi` -> **141-bit** `pk_seed`
        * `0x8`: `wots_id(33) + pair(5) = 38 <= 50`
        * `0xA`: `wots_id(33) + idx(6, <34) + call(1) = 40` -> 10 b `P_hi` -> **138-bit** `pk_seed`
        * `0xB`: `ht_node_id(32, exact 2^32-1) + call(1) = 33` -> 17 b `P_hi` -> **145-bit** `pk_seed`
    - `[2^55, 2^56)`: `0x9 WOTS_CHAIN` (`wots_id(33) + cs(10, <525) = 43` -> 12 b `P_hi` -> **140-bit** `pk_seed`)
    - `[2^56, 2^57)`: `0x5 FORS_LEAF` (`gi0(32) + g(15, <26624) = 47` -> 9 b `P_hi` -> **137-bit** `pk_seed`)
    - `[2^57, 2^58)`: `0x6 FORS_NODE` (`gi0(32) + fnode(15, <26611) + call(1) = 48` -> 9 b `P_hi` -> **137-bit** `pk_seed`)
    Every domain is globally disjoint, accommodates all `2^32` L0 leaves, and carries `≥ 137`-bit `pk_seed`. -/
theorem all_0x66_prefix_free_t_and_137bit_pkseed :
    let total_wots_keys := 2 ^ 32 + 2 ^ 25 + 2 ^ 18
    let total_ht_inodes := 2 ^ 25 * (2 ^ 7 - 1) + 2 ^ 18 * (2 ^ 7 - 1) + (2 ^ 18 - 1)
    (total_wots_keys < 2 ^ 33) ∧
    (total_ht_inodes = 2 ^ 32 - 1) ∧
    (35 * 15 < 2 ^ 10) ∧ (34 < 2 ^ 6) ∧ (12 < 2 ^ 4) ∧
    (13 * 2047 < 2 ^ 15) ∧ (13 * 2048 < 2 ^ 15) ∧
    (48 + 9 = 57) ∧ (47 + 9 = 56) ∧ (43 + 12 = 55) ∧
    (46 ≤ 50) ∧ (37 + 13 = 50) ∧ (38 ≤ 50) ∧ (40 + 10 = 50) ∧ (33 + 17 = 50) ∧
    (2 ^ 54 < 2 ^ 55) ∧ (2 ^ 55 < 2 ^ 56) ∧ (2 ^ 56 < 2 ^ 57) ∧ (2 ^ 57 < 2 ^ 58) ∧
    (64 * (2 ^ 58 - 1) < 2 ^ 64) := by
  decide

/-- Concrete 58-bit prefix-free `t` packing functions matching `blincs_0x66_ref.py` bit-for-bit:
    - Raw chunks (`0000`): `t < 2^54`
    - 11 sub-domains (`0001 || sub(4) || pay(50)`): `2^54 + sub * 2^50 + pay` (`sub < 16, pay < 2^50`)
    - `0x9 WOTS_CHAIN` (`001`): `2^55 + phi12 * 2^43 + wid * 2^10 + cs`
    - `0x5 FORS_LEAF` (`01`): `2^56 + phi9 * 2^47 + gi0 * 2^15 + g`
    - `0x6 FORS_NODE` (`1`): `2^57 + phi9 * 2^48 + gi0 * 2^16 + fnode * 2 + phase` -/
def packT_sub (sub pay50 : Nat) : Nat := 2 ^ 54 + sub * 2 ^ 50 + pay50
def packT_0x9 (phi12 wid cs : Nat) : Nat := 2 ^ 55 + phi12 * 2 ^ 43 + wid * 2 ^ 10 + cs
def packT_0x5 (phi9 gi0 g : Nat) : Nat := 2 ^ 56 + phi9 * 2 ^ 47 + gi0 * 2 ^ 15 + g
def packT_0x6 (phi9 gi0 fnode phase : Nat) : Nat := 2 ^ 57 + phi9 * 2 ^ 48 + gi0 * 2 ^ 16 + fnode * 2 + phase

theorem packT_sub_range_and_inj (s1 s2 p1 p2 : Nat)
    (hs1 : s1 < 16) (hp1 : p1 < 2 ^ 50) (hp2 : p2 < 2 ^ 50) :
    (2 ^ 54 ≤ packT_sub s1 p1 ∧ packT_sub s1 p1 < 2 ^ 55) ∧
    (packT_sub s1 p1 = packT_sub s2 p2 → s1 = s2 ∧ p1 = p2) := by
  unfold packT_sub; refine ⟨by omega, fun h => ⟨by omega, by omega⟩⟩

theorem packT_0x9_range_and_inj (a1 a2 w1 w2 c1 c2 : Nat)
    (ha1 : a1 < 2 ^ 12)
    (hw1 : w1 < 2 ^ 33) (hw2 : w2 < 2 ^ 33)
    (hc1 : c1 < 2 ^ 10) (hc2 : c2 < 2 ^ 10) :
    (2 ^ 55 ≤ packT_0x9 a1 w1 c1 ∧ packT_0x9 a1 w1 c1 < 2 ^ 56) ∧
    (packT_0x9 a1 w1 c1 = packT_0x9 a2 w2 c2 → a1 = a2 ∧ w1 = w2 ∧ c1 = c2) := by
  unfold packT_0x9; refine ⟨by omega, fun h => ⟨by omega, by omega, by omega⟩⟩

theorem packT_0x5_range_and_inj (a1 a2 g1 g2 k1 k2 : Nat)
    (ha1 : a1 < 2 ^ 9)
    (hg1 : g1 < 2 ^ 32) (hg2 : g2 < 2 ^ 32)
    (hk1 : k1 < 2 ^ 15) (hk2 : k2 < 2 ^ 15) :
    (2 ^ 56 ≤ packT_0x5 a1 g1 k1 ∧ packT_0x5 a1 g1 k1 < 2 ^ 57) ∧
    (packT_0x5 a1 g1 k1 = packT_0x5 a2 g2 k2 → a1 = a2 ∧ g1 = g2 ∧ k1 = k2) := by
  unfold packT_0x5; refine ⟨by omega, fun h => ⟨by omega, by omega, by omega⟩⟩

theorem packT_0x6_range_and_inj (a1 a2 g1 g2 f1 f2 p1 p2 : Nat)
    (ha1 : a1 < 2 ^ 9)
    (hg1 : g1 < 2 ^ 32) (hg2 : g2 < 2 ^ 32)
    (hf1 : f1 < 2 ^ 15) (hf2 : f2 < 2 ^ 15)
    (hp1 : p1 < 2) (hp2 : p2 < 2) :
    (2 ^ 57 ≤ packT_0x6 a1 g1 f1 p1 ∧ packT_0x6 a1 g1 f1 p1 < 2 ^ 58) ∧
    (packT_0x6 a1 g1 f1 p1 = packT_0x6 a2 g2 f2 p2 → a1 = a2 ∧ g1 = g2 ∧ f1 = f2 ∧ p1 = p2) := by
  unfold packT_0x6; refine ⟨by omega, fun h => ⟨by omega, by omega, by omega, by omega⟩⟩

/-- Generic 56-bit `addr` packing for `BLINCS-0x66[Π]` FORS domains:
    `gi0(32) || idx(15) || flags(5)` (52 bits < 56 bits), proved injective. -/
def packAddr56Fors (gi0 idx flags : Nat) : Nat :=
  gi0 * 2 ^ 20 + idx * 2 ^ 5 + flags

theorem packAddr56Fors_injective (g1 g2 i1 i2 f1 f2 : Nat)
    (hi1 : i1 < 2 ^ 15) (hi2 : i2 < 2 ^ 15) (hf1 : f1 < 2 ^ 5) (hf2 : f2 < 2 ^ 5)
    (heq : packAddr56Fors g1 i1 f1 = packAddr56Fors g2 i2 f2) :
    g1 = g2 ∧ i1 = i2 ∧ f1 = f2 := by
  unfold packAddr56Fors at heq
  refine ⟨by omega, by omega, by omega⟩

theorem packAddr56Fors_lt_2_56 (gi0 idx flags : Nat)
    (hg : gi0 < 2 ^ 32) (hi : idx < 2 ^ 15) (hf : flags < 2 ^ 5) :
    packAddr56Fors gi0 idx flags < 2 ^ 56 := by
  unfold packAddr56Fors; omega

/-- Generic 56-bit `addr` packing for `BLINCS-0x66[Π]` WOTS+/HT domains:
    `ell(2) || gi(32) || c(6) || s(4)` (44 bits < 56 bits), proved injective. -/
def packAddr56Wots (ell gi c s : Nat) : Nat :=
  ell * 2 ^ 42 + gi * 2 ^ 10 + c * 2 ^ 4 + s

theorem packAddr56Wots_injective (e1 e2 g1 g2 c1 c2 s1 s2 : Nat)
    (hg1 : g1 < 2 ^ 32) (hg2 : g2 < 2 ^ 32)
    (hc1 : c1 < 2 ^ 6) (hc2 : c2 < 2 ^ 6)
    (hs1 : s1 < 2 ^ 4) (hs2 : s2 < 2 ^ 4)
    (heq : packAddr56Wots e1 g1 c1 s1 = packAddr56Wots e2 g2 c2 s2) :
    e1 = e2 ∧ g1 = g2 ∧ c1 = c2 ∧ s1 = s2 := by
  unfold packAddr56Wots at heq
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem packAddr56Wots_lt_2_56 (ell gi c s : Nat)
    (he : ell < 4) (hg : gi < 2 ^ 32) (hc : c < 2 ^ 6) (hs : s < 2 ^ 4) :
    packAddr56Wots ell gi c s < 2 ^ 56 := by
  unfold packAddr56Wots; omega

-- ============================================================================
-- 2. Standard `w = 16` WOTS+ checksum incomparability theorem (zero grinding)
-- ============================================================================

def digitSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, d => d 0 + digitSum (fun i => d i.succ)

theorem digitSum_le_of_pointwise {n : Nat} (a b : Fin n → Nat)
    (h : ∀ i, a i ≤ b i) : digitSum a ≤ digitSum b := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold digitSum
    have h0 := h 0
    have hrest := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => h i.succ)
    omega

theorem digitSum_lt_of_pointwise_and_strict {n : Nat} (a b : Fin n → Nat)
    (hle : ∀ i, a i ≤ b i) (j : Fin n) (hlt : a j < b j) :
    digitSum a < digitSum b := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold digitSum
    revert hlt
    refine Fin.cases ?_ ?_ j
    · intro hlt0
      have hrest := digitSum_le_of_pointwise (fun i => a i.succ) (fun i => b i.succ) (fun i => hle i.succ)
      omega
    · intro j' hlt'
      have h0 := hle 0
      have hrest := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => hle i.succ) j' hlt'
      omega

def base16Val3 (c : Fin 3 → Nat) : Nat :=
  c 0 * 256 + c 1 * 16 + c 2

theorem base16Val3_le_of_pointwise (a b : Fin 3 → Nat) (h : ∀ i, a i ≤ b i) :
    base16Val3 a ≤ base16Val3 b := by
  unfold base16Val3
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  omega

/-- **WOTS+ (`w = 16`, `L1 = 32`, `L2 = 3`) Checksum Incomparability Theorem:**
    every forgery on `m' ≠ m` must have at least one chain index with strictly smaller digit `d' < d`. -/
theorem wots16_checksum_forces_smaller_digit
    (m m' : Fin 32 → Nat) (c c' : Fin 3 → Nat)
    (hc : base16Val3 c + digitSum m = 480)
    (hc' : base16Val3 c' + digitSum m' = 480)
    (hne : ∃ i, m' i ≠ m i) :
    (∃ i, m' i < m i) ∨ (∃ j, c' j < c j) := by
  apply Classical.byContradiction
  intro hnone
  have hm_ge : ∀ i, m i ≤ m' i := by
    intro i
    apply Classical.byContradiction
    intro hlt
    exact hnone (Or.inl ⟨i, by omega⟩)
  have hc_ge : ∀ j, c j ≤ c' j := by
    intro j
    apply Classical.byContradiction
    intro hlt
    exact hnone (Or.inr ⟨j, by omega⟩)
  rcases hne with ⟨i0, hi0⟩
  have hstrict : m i0 < m' i0 := by have := hm_ge i0; omega
  have hsum_lt := digitSum_lt_of_pointwise_and_strict m m' hm_ge i0 hstrict
  have hcsum_le := base16Val3_le_of_pointwise c c' hc_ge
  omega

-- ============================================================================
-- 3. `SM-DSPR`-free WOTS+ chain reduction (falsifiable: `SM-TCR` + `SM-PRE` + `SM-UD`)
-- ============================================================================

def chainIter {α : Type} (F : Nat → α → α) : Nat → Nat → α → α
  | _, 0, x => x
  | s, k + 1, x => chainIter F (s + 1) k (F s x)

/-- Exact first-collision extraction pinning BOTH colliding inputs to the concrete iterates
    `chainIter F s j a` (forged branch) and `chainIter F s j b` (honest chain node). -/
theorem chainIter_collision_extracts_step {α : Type} [DecidableEq α]
    (F : Nat → α → α) :
    ∀ (k s : Nat) (a b : α),
      a ≠ b →
      chainIter F s k a = chainIter F s k b →
      ∃ j < k,
        chainIter F s j a ≠ chainIter F s j b ∧
        F (s + j) (chainIter F s j a) = F (s + j) (chainIter F s j b) := by
  intro k
  induction k with
  | zero =>
    intro s a b hne heq; exact absurd heq hne
  | succ m ih =>
    intro s a b hne heq
    by_cases hstep : F s a = F s b
    · exact ⟨0, Nat.zero_lt_succ m, by simpa [chainIter] using hne, by simpa [chainIter] using hstep⟩
    · rcases ih (s + 1) (F s a) (F s b) hstep heq with ⟨j, hj, hne', hF⟩
      refine ⟨j + 1, Nat.succ_lt_succ hj, hne', ?_⟩
      have hidx : s + (j + 1) = s + 1 + j := by omega
      rw [hidx]
      exact hF

theorem chainIter_add {α : Type} (F : Nat → α → α) :
    ∀ (a b s : Nat) (x : α),
      chainIter F s (a + b) x = chainIter F (s + a) b (chainIter F s a x) := by
  intro a
  induction a with
  | zero => intro b s x; simp [chainIter]
  | succ k ih =>
    intro b s x
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    have h2 : s + (k + 1) = s + 1 + k := by omega
    calc
      chainIter F s (k + 1 + b) x
          = chainIter F s ((k + b) + 1) x := by rw [h1]
      _ = chainIter F (s + 1) (k + b) (F s x) := rfl
      _ = chainIter F (s + 1 + k) b (chainIter F (s + 1) k (F s x)) := ih b (s + 1) (F s x)
      _ = chainIter F (s + (k + 1)) b (chainIter F s (k + 1) x) := by rw [← h2]; rfl

/-- **Exact Constructive `SM-DSPR`-Free WOTS+ Chain Extraction Theorem (`d' < d`):**
    Given forged `(d', x_forged)` with `d' < d ≤ W` matching the honest tip from `(d, x_d)`,
    define `z_forged := chainIter F d' (d - 1 - d') x_forged` and `y_forged := F (d - 1) z_forged`.
    Then EITHER:
    (1) `∃ j < W - d` where the forged iterate `chainIter F d j y_forged` is distinct from the
        honest chain node `chainIter F d j x_d` yet collides with it under `F (d + j)` (explicit
        `SM-TCR` win against the honest node), OR
    (2) `F (d - 1) z_forged = x_d` — the exact forgery-derived value `z_forged` is a preimage of `x_d`. -/
theorem wots_chain_dspr_free_extraction {α : Type} [DecidableEq α]
    (F : Nat → α → α) (W d d' : Nat) (x_d x_forged : α)
    (hd_le : d ≤ W) (h_lt : d' < d)
    (htip : chainIter F d' (W - d') x_forged = chainIter F d (W - d) x_d) :
    (∃ j < W - d,
      chainIter F d j (F (d - 1) (chainIter F d' (d - 1 - d') x_forged)) ≠ chainIter F d j x_d ∧
      F (d + j) (chainIter F d j (F (d - 1) (chainIter F d' (d - 1 - d') x_forged))) =
      F (d + j) (chainIter F d j x_d)) ∨
    (F (d - 1) (chainIter F d' (d - 1 - d') x_forged) = x_d) := by
  let z := chainIter F d' (d - 1 - d') x_forged
  let y_at_d := F (d - 1) z
  have hy_eq : chainIter F d' (d - d') x_forged = y_at_d := by
    have hsplit : d - d' = (d - 1 - d') + 1 := by omega
    rw [hsplit, chainIter_add]
    have hidx : d' + (d - 1 - d') = d - 1 := by omega
    rw [hidx]; rfl
  have htip_split : chainIter F d (W - d) y_at_d = chainIter F d (W - d) x_d := by
    have hlen : W - d' = (d - d') + (W - d) := by omega
    rw [hlen, chainIter_add] at htip
    have hidx : d' + (d - d') = d := by omega
    rw [hidx, hy_eq] at htip
    exact htip
  by_cases hmatch : y_at_d = x_d
  · exact Or.inr hmatch
  · exact Or.inl (chainIter_collision_extracts_step F (W - d) d y_at_d x_d hmatch htip_split)

/-- **Constructive Equal-Digit WOTS+ Chain Extraction (`d' = d`, needed for `SUF-CMA`):**
    If `x_forged ≠ x_d` reaches the same tip from `d`, then stepping forward from `d` yields
    an explicit `j < W - d` where the forged iterate `chainIter F d j x_forged` collides with
    the honest chain node `chainIter F d j x_d` under `F (d + j)` (exact `SM-TCR` win). -/
theorem wots_chain_equal_digit_extraction {α : Type} [DecidableEq α]
    (F : Nat → α → α) (W d : Nat) (x_d x_forged : α)
    (hne : x_forged ≠ x_d)
    (htip : chainIter F d (W - d) x_forged = chainIter F d (W - d) x_d) :
    ∃ j < W - d,
      chainIter F d j x_forged ≠ chainIter F d j x_d ∧
      F (d + j) (chainIter F d j x_forged) = F (d + j) (chainIter F d j x_d) :=
  chainIter_collision_extracts_step F (W - d) d x_forged x_d hne htip

-- ============================================================================
-- 4. EXHAUSTIVE 3-CASE WHITE-BOX `m = 0` 2-CALL TREE NODE REDUCTION
-- ============================================================================

/-- **Two-Call `m = 0` Tree Node (`0x6, 0x7, 0xA, 0xB`) Exhaustive Collision Theorem:**
    For `treeNode(L, R) = F2(R, F1(L, P_16))`, EVERY second preimage `(L', R') ≠ (L, R)`
    triggers one of three `m = 0` white-box cases (`v03` Call 1, `v03` Call 2, or `v07` Call 2). -/
theorem two_call_m0_tree_node_cases {α : Type} [DecidableEq α]
    (F1 F2 : α → α → α) (P16 L R L' R' : α)
    (hne : L' ≠ L ∨ R' ≠ R)
    (hcoll : F2 R' (F1 L' P16) = F2 R (F1 L P16)) :
    (L' ≠ L ∧ F1 L' P16 = F1 L P16) ∨
    (R' ≠ R ∧ F2 R' (F1 L P16) = F2 R (F1 L P16)) ∨
    (F1 L' P16 ≠ F1 L P16 ∧ F2 R' (F1 L' P16) = F2 R (F1 L P16)) := by
  by_cases hu : F1 L' P16 = F1 L P16
  · rcases hne with hL | hR
    · exact Or.inl ⟨hL, hu⟩
    · rw [hu] at hcoll; exact Or.inr (Or.inl ⟨hR, hcoll⟩)
  · exact Or.inr (Or.inr ⟨hu, hcoll⟩)

-- ============================================================================
-- 5. SOUND 14-SR WHITE-BOX EDCP & LINEAR BOUNDS (IN-RANGE WINDOWS `s + 4 ≤ 14`)
-- ============================================================================

/-- **Sound Two-Call Fold-Chain Differential Branch Bound (`0x3`):**
    Across two sequential `m = 0` calls `cv_sub -> cv_1 -> X` separated by a non-invertible
    fold, any non-zero input difference either (a) cancels in the fold (`Δcv_1 = 0`, incurring
    at least `w_coll256` on Call 1 alone) or (b) stays active in Call 2 (incurring at least
    `w_arb` on Call 1 AND `w_arb` on Call 2). Thus the sound combined lower bound is
    `min w_coll256 (w_arb + w_arb)` (not `7 * 30` across the fold boundary). -/
theorem two_call_fold_chain_sound_lb (w1 w2 w_coll256 w_arb : Nat) (fold_coll : Prop)
    [Decidable fold_coll]
    (h_coll : fold_coll → w1 ≥ w_coll256)
    (h_act1 : ¬fold_coll → w1 ≥ w_arb)
    (h_act2 : ¬fold_coll → w2 ≥ w_arb) :
    w1 + w2 ≥ min w_coll256 (w_arb + w_arb) := by
  by_cases hc : fold_coll
  · have h1 := h_coll hc; omega
  · have h1 := h_act1 hc; have h2 := h_act2 hc; omega

/-- **Instantiated `0x3` Two-Call Fold-Chain Differential Bound (`≥ 112` bits):**
    Since any fold-colliding trail is an arbitrary-output trail, `w_coll256 ≥ 112` and `w_arb = 112`
    immediately yield `w1 + w2 ≥ 112` (and `≥ 224` whenever `¬fold_coll`). -/
theorem cor_0x66_0x3_chain_ge_112 (w1 w2 : Nat) (fold_coll : Prop) [Decidable fold_coll]
    (h_coll : fold_coll → w1 ≥ 112)
    (h_act1 : ¬fold_coll → w1 ≥ 112)
    (h_act2 : ¬fold_coll → w2 ≥ 112) :
    w1 + w2 ≥ 112 := by
  have h := two_call_fold_chain_sound_lb w1 w2 112 112 fold_coll h_coll h_act1 h_act2
  omega

/-- **14-SR `v03` (`B3_16(x || P_16, "", t)`) Arbitrary-Output EDCP Bound (`≥ 130` bits):**
    Composes DRAT-verified `CERT_v03_r2_b39` (`W_v03(2 SR) ≥ 40`) with even column-start 4-SR
    windows `s ∈ {2, 6, 10}` (`W_diff_free(4 SR) ≥ 30`, `CNC_diff_blake_free_r4_B29_*`). -/
theorem cor_0x66_14sr_v03_arb_ge_130 (w : Nat → Nat)
    (h2 : sliceSum w 0 2 ≥ 40)
    (h4 : ∀ s, s + 4 ≤ 14 → s % 2 = 0 → sliceSum w s 4 ≥ 30) :
    sliceSum w 0 14 ≥ 130 := by
  have s1 : sliceSum w 0 14 = sliceSum w 0 2 + sliceSum w 2 12 := sliceSum_append w 0 2 12
  have s2 : sliceSum w 2 12 = sliceSum w 2 4 + sliceSum w 6 8 := sliceSum_append w 2 4 8
  have s3 : sliceSum w 6 8 = sliceSum w 6 4 + sliceSum w 10 4 := sliceSum_append w 6 4 4
  have a := h4 2 (by omega) (by omega)
  have b := h4 6 (by omega) (by omega)
  have c := h4 10 (by omega) (by omega)
  omega

/-- **14-SR `v07` (`B3_16(R || u, "", t_1)`, Call 2 Case C) Arbitrary-Output EDCP Bound (`≥ 112` bits):**
    Composes DRAT-verified `CERT_diff_blake_v07_r2_b21` (`W_v07(2 SR) = 22`) with even column-start
    4-SR windows `s ∈ {2, 6, 10}` (`3 × 30`). -/
theorem cor_0x66_14sr_v07_arb_ge_112 (w : Nat → Nat)
    (h2 : sliceSum w 0 2 ≥ 22)
    (h4 : ∀ s, s + 4 ≤ 14 → s % 2 = 0 → sliceSum w s 4 ≥ 30) :
    sliceSum w 0 14 ≥ 112 := by
  have s1 : sliceSum w 0 14 = sliceSum w 0 2 + sliceSum w 2 12 := sliceSum_append w 0 2 12
  have s2 : sliceSum w 2 12 = sliceSum w 2 4 + sliceSum w 6 8 := sliceSum_append w 2 4 8
  have s3 : sliceSum w 6 8 = sliceSum w 6 4 + sliceSum w 10 4 := sliceSum_append w 6 4 4
  have a := h4 2 (by omega) (by omega)
  have b := h4 6 (by omega) (by omega)
  have c := h4 10 (by omega) (by omega)
  omega

/-- **14-SR `v03` 128-bit Collision Composition Theorem (`3 + 4 + 4 + 3`, explicit diagonal-start windows):**
    Explicitly takes diagonal-start 4-SR hypotheses (`s ∈ {3, 7}`, transferred from column-start `B29`
    by the column/diagonal conjugation involution). -/
theorem cor_0x66_14sr_v03_coll128 (w : Nat → Nat) (wIn wOut : Nat)
    (hIn : sliceSum w 0 3 ≥ wIn)
    (hDiag4 : ∀ s, s + 4 ≤ 14 → s % 2 = 1 → sliceSum w s 4 ≥ 30)
    (hOut : sliceSum w 11 3 ≥ wOut) :
    sliceSum w 0 14 ≥ wIn + 60 + wOut := by
  have s1 : sliceSum w 0 14 = sliceSum w 0 3 + sliceSum w 3 11 := sliceSum_append w 0 3 11
  have s2 : sliceSum w 3 11 = sliceSum w 3 4 + sliceSum w 7 7 := sliceSum_append w 3 4 7
  have s3 : sliceSum w 7 7 = sliceSum w 7 4 + sliceSum w 11 3 := sliceSum_append w 7 4 3
  have a := hDiag4 3 (by omega) (by omega)
  have b := hDiag4 7 (by omega) (by omega)
  omega

/-- **14-SR PRF Arbitrary-Output EDCP Bound (`≥ 127` bits):**
    Composes exact DRAT-verified `CNC_diff_blake_T_r2_B36` (`W_T(2 SR) = 37`) with even column-start
    4-SR windows `s ∈ {2, 6, 10}` (`3 × 30`). -/
theorem cor_0x66_14sr_prf_arb_ge_127 (w : Nat → Nat)
    (h2 : sliceSum w 0 2 ≥ 37)
    (h4 : ∀ s, s + 4 ≤ 14 → s % 2 = 0 → sliceSum w s 4 ≥ 30) :
    sliceSum w 0 14 ≥ 127 := by
  have s1 : sliceSum w 0 14 = sliceSum w 0 2 + sliceSum w 2 12 := sliceSum_append w 0 2 12
  have s2 : sliceSum w 2 12 = sliceSum w 2 4 + sliceSum w 6 8 := sliceSum_append w 2 4 8
  have s3 : sliceSum w 6 8 = sliceSum w 6 4 + sliceSum w 10 4 := sliceSum_append w 6 4 4
  have a := h4 2 (by omega) (by omega)
  have b := h4 6 (by omega) (by omega)
  have c := h4 10 (by omega) (by omega)
  omega

/-- **14-SR PRF 256-bit Collision EDCP Bound (`≥ 132` bits, explicit diagonal-start windows):**
    Composes `CERT_diff_blake_T_r3_b44` (`≥ 45`), diagonal-start 4-SR bounds on `s ∈ {3, 7}`
    (transferred from column-start `B29` by the column/diagonal conjugation involution), and
    `CERT_collout_blake_blake_coll_256_r3_b26` (`≥ 27`). -/
theorem cor_0x66_14sr_prf_coll256_ge_132 (w : Nat → Nat)
    (hIn : sliceSum w 0 3 ≥ 45)
    (hDiag4 : ∀ s, s + 4 ≤ 14 → s % 2 = 1 → sliceSum w s 4 ≥ 30)
    (hOut : sliceSum w 11 3 ≥ 27) :
    sliceSum w 0 14 ≥ 132 := by
  have s1 : sliceSum w 0 14 = sliceSum w 0 3 + sliceSum w 3 11 := sliceSum_append w 0 3 11
  have s2 : sliceSum w 3 11 = sliceSum w 3 4 + sliceSum w 7 7 := sliceSum_append w 3 4 7
  have s3 : sliceSum w 7 7 = sliceSum w 7 4 + sliceSum w 11 3 := sliceSum_append w 7 4 3
  have a := hDiag4 3 (by omega) (by omega)
  have b := hDiag4 7 (by omega) (by omega)
  omega

/-- **14-SR 128-bit Output Linear Squared-Correlation Bound (`|cor|^2 ≤ 2^{-150}`):**
    Composes even column-start 4-SR windows `s ∈ {0, 4, 8}` (`CERT_lin_blake_free_r4_b16`, `≥ 17`)
    with `W_lin_out128(2 SR) ≥ 24` (`CERT_blake_blake_128_r2_b23`) on `[12,14)`. -/
theorem cor_0x66_14sr_lin128_ge_150 (w : Nat → Nat)
    (h4 : ∀ s, s + 4 ≤ 14 → s % 2 = 0 → sliceSum w s 4 ≥ 17)
    (hOut : sliceSum w 12 2 ≥ 24) :
    2 * sliceSum w 0 14 ≥ 150 := by
  have s1 : sliceSum w 0 14 = sliceSum w 0 4 + sliceSum w 4 10 := sliceSum_append w 0 4 10
  have s2 : sliceSum w 4 10 = sliceSum w 4 4 + sliceSum w 8 6 := sliceSum_append w 4 4 6
  have s3 : sliceSum w 8 6 = sliceSum w 8 4 + sliceSum w 12 2 := sliceSum_append w 8 4 2
  have a := h4 0 (by omega) (by omega)
  have b := h4 4 (by omega) (by omega)
  have c := h4 8 (by omega) (by omega)
  omega

/-- **14-SR 256-bit Output Linear Squared-Correlation Bound (`|cor|^2 ≤ 2^{-130}`):**
    Composes even column-start 4-SR windows `s ∈ {0, 4, 8}` (`CERT_lin_blake_free_r4_b16`, `≥ 17`)
    with `W_lin_out256(2 SR) ≥ 14` (`CERT_blake_blake_256_r2_b13`) on `[12,14)`. -/
theorem cor_0x66_14sr_lin256_ge_130 (w : Nat → Nat)
    (h4 : ∀ s, s + 4 ≤ 14 → s % 2 = 0 → sliceSum w s 4 ≥ 17)
    (hOut : sliceSum w 12 2 ≥ 14) :
    2 * sliceSum w 0 14 ≥ 130 := by
  have s1 : sliceSum w 0 14 = sliceSum w 0 4 + sliceSum w 4 10 := sliceSum_append w 0 4 10
  have s2 : sliceSum w 4 10 = sliceSum w 4 4 + sliceSum w 8 6 := sliceSum_append w 4 4 6
  have s3 : sliceSum w 8 6 = sliceSum w 8 4 + sliceSum w 12 2 := sliceSum_append w 8 4 2
  have a := h4 0 (by omega) (by omega)
  have b := h4 4 (by omega) (by omega)
  have c := h4 8 (by omega) (by omega)
  omega

end Blincs128.Blincs0x66Transparent
