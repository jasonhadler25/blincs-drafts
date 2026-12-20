import UnifiedTweak

/-!
Formal verification of SLINCS vNext #156 (`Double`) and #153 (`Process`)
over `UnifiedTweak`:
  1. Exact 58-bit tweak disjointness between Pass 0 and Pass 1 of `Double`
     and every tree/generator/message site across all valid profiles.
  2. Unconditional Pass-1 input injectivity of masked-word-first `Double`:
     even for an ARBITRARY (possibly broken/colliding) Pass-0 function `F0`,
       ((B1 ^^^ F0 K A1 tag1, A1, tag1) = (B2 ^^^ F0 K A2 tag2, A2, tag2))
       <-> (B1 = B2 ∧ A1 = A2 ∧ tag1 = tag2).
  3. Exact feed-forward masking involution/bijection (`z -> z ^^^ y`).
  4. **Broken-Π_msg Hedged Salt Theorem (`Process` on 0x3/0xD):**
     - Honest-fresh-`opt_rand` side: for EVERY arbitrary (even constant or
       adversarially colliding) `Π_msg`, `F_{0x3}`, and `F_{0xD,0}`, distinct
       `opt_rand` values unconditionally produce distinct `0xD` Pass-1 queries.
     - Stuck-`opt_rand` hedge side: even if `opt_rand` is fixed/zero, distinct
       `(D, lenTag)` still produce distinct `0xD` Pass-1 queries.
     - Exact finite-distribution adaptive theorem: over any bit-width `w`, for
       ANY adaptive adversary choosing `M_i` from prior salts `(R_0..R_{i-1})`,
       ANY `Π_msg`, ANY `F_{0x3}`, and ANY `F0`, conditional on pairwise-distinct
       `opt_rand_0..opt_rand_{q-1}`, the adaptive salt transcript `(R_0..R_{q-1})`
       is IDENTICALLY UNIFORM over `(BitVec w)^q` under an ideal Pass-1 function `F1`.
-/
namespace SlincsVNext.DoubleProcess
open SlincsVNext.Tweak

/-- Pass-0 and Pass-1 tweaks for a `Double` domain (`0x1, 0x2, 0x3, 0xC, 0xD`). -/
def pass0Site (P : Profile) (dom tag : Nat) : Site P := .double dom false tag
def pass1Site (P : Profile) (dom tag : Nat) : Site P := .double dom true tag

theorem double_passes_disjoint {P : Profile} (hP : P.Valid) {dom tag1 tag2 : Nat}
    (hdom : isDoubleDom dom) (ht1 : tag1 < 2 ^ 53) (ht2 : tag2 < 2 ^ 53) :
    encode (pass0Site P dom tag1) ≠ encode (pass1Site P dom tag2) := by
  intro heq
  have hl1 : (pass0Site P dom tag1).Legal := ⟨hdom, ht1⟩
  have hl2 : (pass1Site P dom tag2).Legal := ⟨hdom, ht2⟩
  have h := encode_injective hP hl1 hl2 heq
  simp [pass0Site, pass1Site] at h

theorem double_disjoint_from_tree {P : Profile} (hP : P.Valid) {dom tag : Nat} {sec : Bool}
    (hdom : isDoubleDom dom) (htag : tag < 2 ^ 53)
    (s : Site P) (hs : s.Legal) (hnot : ∀ d b t, s ≠ .double d b t) :
    encode (Site.double dom sec tag : Site P) ≠ encode s := by
  intro heq
  have hl1 : (Site.double dom sec tag : Site P).Legal := ⟨hdom, htag⟩
  have h := encode_injective hP hl1 hs heq
  exact hnot dom sec tag h.symm

/-- Masked-word-first `Double` (#156) parameterized by bit-width `w` (concrete `w = 256`). -/
def doublePass1In {w : Nat} (F0 : BitVec w → Nat → BitVec w)
    (A B : BitVec w) (tag : Nat) : BitVec w × BitVec w × Nat :=
  (B ^^^ F0 A tag, A, tag)

def doubleEval {w : Nat}
    (F0 : BitVec w → Nat → BitVec w)
    (F1 : BitVec w × BitVec w × Nat → BitVec w)
    (A B : BitVec w) (tag : Nat) : BitVec w :=
  let y := F0 A tag
  F1 (B ^^^ y, A, tag) ^^^ y

private theorem bv_xor_right_cancel {w : Nat} {a b c : BitVec w} (h : a ^^^ c = b ^^^ c) : a = b := by
  ext i hi
  have hi' := congrArg (fun x : BitVec w => x[i]) h
  simp only [BitVec.getElem_xor] at hi'
  generalize a[i] = ba at hi' ⊢; generalize b[i] = bb at hi' ⊢; generalize c[i] = bc at hi'
  cases ba <;> cases bb <;> cases bc <;> simp_all

private theorem bv_xor_invol {w : Nat} (a y : BitVec w) : (a ^^^ y) ^^^ y = a := by
  ext i hi; simp only [BitVec.getElem_xor]
  cases a[i] <;> cases y[i] <;> rfl

/-- Core algebraic property of #156 masked-word-first `Double`:
Pass-1 input `((B ^^^ F0(A, tag)), A, tag)` is UNCONDITIONALLY injective in `(A, B, tag)`
for EVERY deterministic `F0` (even completely constant or colliding `F0`). -/
theorem double_pass1_input_injective {w : Nat} (F0 : BitVec w → Nat → BitVec w)
    {A1 B1 A2 B2 : BitVec w} {tag1 tag2 : Nat} :
    doublePass1In F0 A1 B1 tag1 = doublePass1In F0 A2 B2 tag2 ↔
      (B1 = B2 ∧ A1 = A2 ∧ tag1 = tag2) := by
  constructor
  · intro h
    unfold doublePass1In at h
    rcases Prod.mk.inj h with ⟨hlead, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    exact ⟨bv_xor_right_cancel hlead, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Feed-forward masking `z ↦ z ^^^ y` is an exact involution/bijection on `BitVec w`. -/
theorem xor_mask_bijective {w : Nat} (y : BitVec w) :
    (∀ z : BitVec w, (z ^^^ y) ^^^ y = z) ∧
    (∀ z1 z2 : BitVec w, z1 ^^^ y = z2 ^^^ y → z1 = z2) :=
  ⟨fun z => bv_xor_invol z y, fun _ _ h => bv_xor_right_cancel h⟩

/-! ### Unified 3-step `Process(K, Z, M, first, last)` (#153) -/

/-- Step 2 digest and Step 3 Pass-1 query of `Process` with completely arbitrary
`firstEval`, `piMsg`, and `F0` (modeling even broken/adversarial `Π_msg`!). -/
def processDigest {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (Z : BitVec w) (M : Msg) : BitVec w :=
  piMsg (firstEval Z) M

def processPass1Query {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (Z : BitVec w) (M : Msg) : BitVec w × BitVec w × Nat :=
  let D := processDigest firstEval piMsg Z M
  doublePass1In F0 D Z (lenTag M)

def processOut {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (F1 : BitVec w × BitVec w × Nat → BitVec w)
    (Z : BitVec w) (M : Msg) : BitVec w :=
  let D := processDigest firstEval piMsg Z M
  doubleEval F0 F1 D Z (lenTag M)

/-- **Broken-`Π_msg` Unconditional Salt Separation (#153 + #156):**
Even when `Π_msg`, `firstEval` (`0x3`), and `F0` (`0xD` Pass 0) are completely arbitrary
(possibly constant or colliding, and even though `D` depends on `Z = opt_rand`),
two `Process` calls produce the same `0xD` Pass-1 query ONLY IF `Z1 = Z2`, `D1 = D2`,
and `lenTag M1 = lenTag M2`. -/
theorem process_pass1_eq_implies_Z_eq {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    {Z1 Z2 : BitVec w} {M1 M2 : Msg}
    (heq : processPass1Query firstEval piMsg lenTag F0 Z1 M1 =
           processPass1Query firstEval piMsg lenTag F0 Z2 M2) :
    Z1 = Z2 ∧
    processDigest firstEval piMsg Z1 M1 = processDigest firstEval piMsg Z2 M2 ∧
    lenTag M1 = lenTag M2 :=
  (double_pass1_input_injective F0).mp heq

/-- Corollary 1 (Honest Fresh `opt_rand`): distinct `opt_rand` ALWAYS give distinct
`0xD` Pass-1 queries, with ZERO assumptions on `Π_msg`, `0x3`, or `0xD` Pass 0. -/
theorem process_fresh_opt_distinct_queries {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    {Z1 Z2 : BitVec w} {M1 M2 : Msg} (hne : Z1 ≠ Z2) :
    processPass1Query firstEval piMsg lenTag F0 Z1 M1 ≠
    processPass1Query firstEval piMsg lenTag F0 Z2 M2 :=
  fun h => hne (process_pass1_eq_implies_Z_eq firstEval piMsg lenTag F0 h).1

/-- Corollary 2 (Stuck/Zero `opt_rand` Hedge): if `opt_rand` is stuck (`Z1 = Z2`),
distinct `(D, lenTag)` STILL give distinct `0xD` Pass-1 queries. -/
theorem process_stuck_opt_hedged {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    {Z : BitVec w} {M1 M2 : Msg}
    (hdiff : processDigest firstEval piMsg Z M1 ≠ processDigest firstEval piMsg Z M2 ∨
             lenTag M1 ≠ lenTag M2) :
    processPass1Query firstEval piMsg lenTag F0 Z M1 ≠
    processPass1Query firstEval piMsg lenTag F0 Z M2 := by
  intro h
  obtain ⟨_, hD, hL⟩ := process_pass1_eq_implies_Z_eq firstEval piMsg lenTag F0 h
  rcases hdiff with h1 | h2
  · exact h1 hD
  · exact h2 hL

/-! ### Exact Adaptive Finite-Distribution Uniformity of `Process` Under Ideal Pass 1 -/

/-- Complete unweighted enumeration of all `2^w` bitvectors of width `w`
(used as a uniform multiplicity domain of exact size `2^w`, no Mathlib). -/
def allBV (w : Nat) : List (BitVec w) :=
  (List.finRange (2 ^ w)).map fun i => BitVec.ofNat w i.val

theorem allBV_length (w : Nat) : (allBV w).length = 2 ^ w := by
  simp [allBV]

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    obtain ⟨hmem, hnd⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj hnd⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact hmem (hinj b a hfb ▸ hb)

theorem mem_allBV {w : Nat} (x : BitVec w) : x ∈ allBV w := by
  unfold allBV
  refine List.mem_map.mpr ⟨⟨x.toNat, x.isLt⟩, List.mem_finRange _, ?_⟩
  exact BitVec.eq_of_toNat_eq (by simp)

theorem nodup_allBV (w : Nat) : (allBV w).Nodup := by
  unfold allBV
  refine nodup_map_inj ?_ (List.nodup_finRange (2 ^ w))
  intro a b hab
  have := congrArg BitVec.toNat hab
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
  exact Fin.ext this

/-- Lazy ideal random-function oracle on `Q`: caches answered queries in `tbl`,
samples fresh uniform `BitVec w` on any unseen query `u`, and feeds `(ans, tbl')` to `k`. -/
def evalIdealRF {w : Nat} {Q α : Type} [DecidableEq Q]
    (tbl : List (Q × BitVec w)) (u : Q)
    (k : BitVec w → List (Q × BitVec w) → α) : List α :=
  match tbl.lookup u with
  | some v => (allBV w).map fun _ => k v tbl
  | none   => (allBV w).map fun v => k v ((u, v) :: tbl)

/-- Adaptive `q`-query `Process` experiment under an ideal Pass-1 random function `F1`,
where `adv` adaptively chooses each message `M_i` from all previous salts `hist`,
and `opts` supplies the per-query `opt_rand` list. -/
def runAdaptiveProcess {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (adv : List (BitVec w) → Msg) :
    List (BitVec w) → List (BitVec w) →
    List ((BitVec w × BitVec w × Nat) × BitVec w) → List (List (BitVec w))
  | [], hist, _ => [hist]
  | z :: zs, hist, tbl =>
      let M := adv hist
      let D := processDigest firstEval piMsg z M
      let u := doublePass1In F0 D z (lenTag M)
      let y := F0 D (lenTag M)
      (evalIdealRF tbl u fun v tbl' =>
        runAdaptiveProcess firstEval piMsg lenTag F0 adv zs (hist ++ [v ^^^ y]) tbl').flatten

/-- Ideal uniform sampler drawing `q` independent uniform `BitVec w` outputs. -/
def runUniformSalts (w : Nat) : Nat → List (BitVec w) → List (List (BitVec w))
  | 0, hist => [hist]
  | n + 1, hist => ((allBV w).map fun r => runUniformSalts w n (hist ++ [r])).flatten

private theorem countP_flatten {α : Type} (p : α → Bool) (xss : List (List α)) :
    xss.flatten.countP p = (xss.map (List.countP p)).sum := by
  induction xss with
  | nil => rfl
  | cons xs rest ih => simp [List.countP_append, ih]

private theorem perm_sum_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Bijection-invariance of summing `f (v ^^^ y)` over all `v ∈ allBV w`. -/
private theorem sum_map_xor_allBV {w : Nat} (y : BitVec w) (f : BitVec w → Nat) :
    ((allBV w).map fun v => f (v ^^^ y)).sum = ((allBV w).map f).sum := by
  have hperm : ((allBV w).map (· ^^^ y)).Perm (allBV w) := by
    refine (List.perm_ext_iff_of_nodup ?_ (nodup_allBV w)).mpr ?_
    · exact nodup_map_inj (fun _ _ h => bv_xor_right_cancel h) (nodup_allBV w)
    · intro x
      constructor
      · intro _; exact mem_allBV x
      · intro _; exact List.mem_map.mpr ⟨x ^^^ y, mem_allBV _, bv_xor_invol x y⟩
  have hsum := perm_sum_eq (hperm.map f)
  rw [List.map_map] at hsum
  exact hsum

private theorem lookup_none_of_Z_not_mem {w : Nat}
    {tbl : List ((BitVec w × BitVec w × Nat) × BitVec w)}
    {F0 : BitVec w → Nat → BitVec w} {D Z : BitVec w} {tag : Nat}
    (hfresh : ∀ e ∈ tbl, e.1.1 ^^^ F0 e.1.2.1 e.1.2.2 ≠ Z) :
    tbl.lookup (doublePass1In F0 D Z tag) = none := by
  induction tbl with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.lookup]
    have hne : (doublePass1In F0 D Z tag == e.1) = false := by
      cases h : (doublePass1In F0 D Z tag == e.1)
      · rfl
      · exfalso
        have heq : doublePass1In F0 D Z tag = e.1 := eq_of_beq h
        have h1 := hfresh e (List.mem_cons_self)
        rw [← heq] at h1
        unfold doublePass1In at h1
        exact h1 (bv_xor_invol Z (F0 D tag))
    rw [hne]
    exact ih (fun e' he' => hfresh e' (List.mem_cons_of_mem _ he'))

/-- **Adaptive Exact-Uniformity Theorem for `Process` (#153 + #156):**
For EVERY bit-width `w`, EVERY arbitrary `firstEval` (`0x3`), EVERY arbitrary (even broken/constant)
`piMsg`, EVERY arbitrary `lenTag`, EVERY arbitrary Pass-0 `F0`, EVERY adaptive adversary `adv`,
EVERY `Nodup` list of `opt_rand` draws `opts`, and EVERY event `E` on the salt transcript:
the exact count of ideal Pass-1 runs satisfying `E` equals the exact count under `opts.length`
independent uniform random draws! -/
theorem adaptive_process_exact_uniform {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (adv : List (BitVec w) → Msg)
    (E : List (BitVec w) → Bool) :
    ∀ (opts : List (BitVec w)) (hist : List (BitVec w))
      (tbl : List ((BitVec w × BitVec w × Nat) × BitVec w)),
      opts.Nodup →
      (∀ z ∈ opts, ∀ e ∈ tbl, e.1.1 ^^^ F0 e.1.2.1 e.1.2.2 ≠ z) →
      (runAdaptiveProcess firstEval piMsg lenTag F0 adv opts hist tbl).countP E =
      (runUniformSalts w opts.length hist).countP E := by
  intro opts
  induction opts with
  | nil => intro hist tbl _ _; rfl
  | cons z zs ih =>
    intro hist tbl hnodup htbl
    obtain ⟨hz_not_mem, hzs_nodup⟩ := List.nodup_cons.mp hnodup
    have hlook : tbl.lookup (doublePass1In F0 (processDigest firstEval piMsg z (adv hist)) z
                              (lenTag (adv hist))) = none :=
      lookup_none_of_Z_not_mem (htbl z List.mem_cons_self)
    simp only [runAdaptiveProcess, evalIdealRF, hlook, runUniformSalts, List.length_cons]
    rw [countP_flatten, countP_flatten, List.map_map, List.map_map]
    have hstep : ∀ v : BitVec w,
        (runAdaptiveProcess firstEval piMsg lenTag F0 adv zs
          (hist ++ [v ^^^ F0 (processDigest firstEval piMsg z (adv hist)) (lenTag (adv hist))])
          ((doublePass1In F0 (processDigest firstEval piMsg z (adv hist)) z (lenTag (adv hist)), v) :: tbl)).countP E =
        (runUniformSalts w zs.length
          (hist ++ [v ^^^ F0 (processDigest firstEval piMsg z (adv hist)) (lenTag (adv hist))])).countP E := by
      intro v
      refine ih _ _ hzs_nodup ?_
      intro z' hz' e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp only [doublePass1In]
        rw [bv_xor_invol]
        intro heq; exact hz_not_mem (heq ▸ hz')
      · exact htbl z' (List.mem_cons_of_mem _ hz') e he'
    have hmap : ((allBV w).map (List.countP E ∘ fun v =>
          runAdaptiveProcess firstEval piMsg lenTag F0 adv zs
            (hist ++ [v ^^^ F0 (processDigest firstEval piMsg z (adv hist)) (lenTag (adv hist))])
            ((doublePass1In F0 (processDigest firstEval piMsg z (adv hist)) z (lenTag (adv hist)), v) :: tbl))) =
        ((allBV w).map fun v =>
          (runUniformSalts w zs.length
            (hist ++ [v ^^^ F0 (processDigest firstEval piMsg z (adv hist)) (lenTag (adv hist))])).countP E) := by
      refine List.map_congr_left fun v _ => hstep v
    rw [hmap]
    exact sum_map_xor_allBV (F0 (processDigest firstEval piMsg z (adv hist)) (lenTag (adv hist)))
      (fun r => (runUniformSalts w zs.length (hist ++ [r])).countP E)

/-- Clean top-level specialization starting from empty transcript & empty Pass-1 table. -/
theorem adaptive_process_uniform_from_empty {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (adv : List (BitVec w) → Msg)
    (E : List (BitVec w) → Bool)
    (opts : List (BitVec w)) (hnodup : opts.Nodup) :
    (runAdaptiveProcess firstEval piMsg lenTag F0 adv opts [] []).countP E =
    (runUniformSalts w opts.length []).countP E :=
  adaptive_process_exact_uniform firstEval piMsg lenTag F0 adv E opts [] [] hnodup
    (fun _ _ _ h => absurd h List.not_mem_nil)

/-! ### Unconditional Adaptive Birthday Bound over All Uniform `opt_rand` Sequences -/

private theorem length_flatten_const {α : Type} (c : Nat) :
    ∀ (xss : List (List α)), (∀ xs ∈ xss, xs.length = c) → xss.flatten.length = xss.length * c
  | [], _ => by simp
  | xs :: rest, h => by
      have h1 : xs.length = c := h xs List.mem_cons_self
      have h2 := length_flatten_const c rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp [List.length_append, h1, h2, Nat.succ_mul, Nat.add_comm]

theorem runAdaptiveProcess_length {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (adv : List (BitVec w) → Msg) :
    ∀ (opts hist : List (BitVec w)) (tbl : List ((BitVec w × BitVec w × Nat) × BitVec w)),
      (runAdaptiveProcess firstEval piMsg lenTag F0 adv opts hist tbl).length = (2 ^ w) ^ opts.length
  | [], hist, tbl => by simp [runAdaptiveProcess]
  | z :: zs, hist, tbl => by
      simp only [runAdaptiveProcess, evalIdealRF, List.length_cons, Nat.pow_succ]
      split <;>
      · rw [length_flatten_const ((2 ^ w) ^ zs.length)]
        · simp [allBV_length, Nat.mul_comm]
        · intro xs hxs
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hxs
          exact runAdaptiveProcess_length firstEval piMsg lenTag F0 adv zs _ _

theorem runUniformSalts_length (w : Nat) :
    ∀ (q : Nat) (hist : List (BitVec w)),
      (runUniformSalts w q hist).length = (2 ^ w) ^ q
  | 0, hist => by simp [runUniformSalts]
  | n + 1, hist => by
      simp only [runUniformSalts, Nat.pow_succ]
      rw [length_flatten_const ((2 ^ w) ^ n)]
      · simp [allBV_length, Nat.mul_comm]
      · intro xs hxs
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hxs
        exact runUniformSalts_length w n _

/-- All `(2^w)^q` uniform `opt_rand` sequences of length `q`. -/
def allOpts (w : Nat) : Nat → List (List (BitVec w))
  | 0 => [[]]
  | q + 1 => ((allBV w).map fun z => (allOpts w q).map (z :: ·)).flatten

theorem allOpts_length (w : Nat) : ∀ q : Nat, (allOpts w q).length = (2 ^ w) ^ q
  | 0 => by simp [allOpts]
  | q + 1 => by
      simp only [allOpts, Nat.pow_succ]
      rw [length_flatten_const ((2 ^ w) ^ q)]
      · simp [allBV_length, Nat.mul_comm]
      · intro xs hxs
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hxs
        simp [allOpts_length w q]

theorem mem_allOpts_length {w : Nat} : ∀ {q : Nat} {xs : List (BitVec w)}, xs ∈ allOpts w q → xs.length = q
  | 0, xs, h => by simp [allOpts] at h; subst h; rfl
  | q + 1, xs, h => by
      simp only [allOpts, List.mem_flatten, List.mem_map] at h
      obtain ⟨ys, ⟨z, _, rfl⟩, hmem⟩ := h
      obtain ⟨zs, hzs, rfl⟩ := List.mem_map.mp hmem
      simp [mem_allOpts_length hzs]

private theorem map_const_sum {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ t ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem countP_mem_allOpts_le (w : Nat) :
    ∀ (q : Nat) (z : BitVec w),
      (allOpts w q).countP (fun ys => decide (z ∈ ys)) ≤ q * (2 ^ w) ^ (q - 1)
  | 0, z => by simp [allOpts]
  | q + 1, z => by
      simp only [allOpts]
      rw [countP_flatten, List.map_map]
      have hterm : ∀ x : BitVec w,
          ((allOpts w q).map (x :: ·)).countP (fun ys => decide (z ∈ ys)) =
            if x = z then (2 ^ w) ^ q else (allOpts w q).countP (fun ys => decide (z ∈ ys)) := by
        intro x
        by_cases hx : x = z
        · subst hx
          simp only [↓reduceIte]
          have hall : ∀ ys ∈ (allOpts w q).map (x :: ·), decide (x ∈ ys) = true := by
            intro ys hys; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hys; simp
          rw [List.countP_eq_length.mpr hall, List.length_map, allOpts_length]
        · simp only [hx, ↓reduceIte, List.countP_map]
          refine List.countP_congr fun ys _ => ?_
          simp [Function.comp, Ne.symm hx]
      have hmap : ((allBV w).map (List.countP (fun ys => decide (z ∈ ys)) ∘ fun x => (allOpts w q).map (x :: ·))) =
          (allBV w).map (fun x => if x = z then (2 ^ w) ^ q else (allOpts w q).countP (fun ys => decide (z ∈ ys))) :=
        List.map_congr_left fun x _ => hterm x
      rw [hmap]
      have hsum_ite : ∀ (l : List (BitVec w)) (a b : Nat), l.Nodup → z ∈ l →
          (l.map fun x => if x = z then a else b).sum = a + (l.length - 1) * b := by
        intro l a b hnd hm
        induction l with
        | nil => exact absurd hm List.not_mem_nil
        | cons hd tl ih =>
            obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp only [List.map_cons, ↓reduceIte, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
              have hrest : (tl.map fun x => if x = z then a else b) = tl.map (fun _ => b) := by
                refine List.map_congr_left fun x hx => ?_
                have : x ≠ z := fun heq => hnot (heq ▸ hx)
                simp [this]
              rw [hrest, map_const_sum]
            · have hne : hd ≠ z := fun heq => hnot (heq ▸ hm')
              simp only [List.map_cons, hne, ↓reduceIte, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
              rw [ih hnd' hm']
              have hpos : 1 ≤ tl.length := List.length_pos_of_mem hm'
              have htl : (tl.length - 1) + 1 = tl.length := by omega
              calc b + (a + (tl.length - 1) * b)
                  = a + ((tl.length - 1) + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
                _ = a + tl.length * b := by rw [htl]
      rw [hsum_ite (allBV w) _ _ (nodup_allBV w) (mem_allBV z), allBV_length]
      have ihq := countP_mem_allOpts_le w q z
      cases q with
      | zero => simp [allOpts]
      | succ q' =>
          simp only [Nat.add_sub_cancel] at ihq ⊢
          have h1 : (2 ^ w - 1) * (allOpts w (q' + 1)).countP (fun ys => decide (z ∈ ys)) ≤
                    (2 ^ w) * ((q' + 1) * (2 ^ w) ^ q') :=
            Nat.mul_le_mul (Nat.sub_le _ _) ihq
          have h2 : (2 ^ w) * ((q' + 1) * (2 ^ w) ^ q') = (q' + 1) * (2 ^ w) ^ (q' + 1) := by
            rw [Nat.pow_succ]; ac_rfl
          have h3 : (2 ^ w) ^ (q' + 1) + (q' + 1) * (2 ^ w) ^ (q' + 1) = (q' + 1 + 1) * (2 ^ w) ^ (q' + 1) := by
            rw [Nat.add_mul (q' + 1) 1, Nat.one_mul, Nat.add_comm]
          omega

/-- Exact finite birthday bound on repeated `opt_rand` sequences:
the number of non-`Nodup` sequences in `(BitVec w)^q` is at most `(q*(q-1)/2) * (2^w)^(q-1)`. -/
theorem repeat_opts_birthday_bound (w : Nat) :
    ∀ q : Nat,
      (allOpts w q).countP (fun xs => !decide xs.Nodup) ≤ (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1)
  | 0 => by simp [allOpts]
  | q + 1 => by
      simp only [allOpts]
      rw [countP_flatten, List.map_map]
      have hterm : ∀ z : BitVec w,
          ((allOpts w q).map (z :: ·)).countP (fun xs => !decide xs.Nodup) ≤
          (allOpts w q).countP (fun ys => decide (z ∈ ys)) +
          (allOpts w q).countP (fun ys => !decide ys.Nodup) := by
        intro z
        rw [List.countP_map]
        have hle : ∀ (l : List (List (BitVec w))),
            l.countP ((fun xs => !decide xs.Nodup) ∘ (z :: ·)) ≤
            l.countP (fun ys => decide (z ∈ ys)) + l.countP (fun ys => !decide ys.Nodup) := by
          intro l; induction l with
          | nil => simp
          | cons y t iht =>
              simp only [List.countP_cons, Function.comp, List.nodup_cons]
              by_cases h1 : z ∈ y <;> by_cases h2 : y.Nodup <;> simp [h1, h2] <;> omega
        exact hle (allOpts w q)
      have hsum_le : ∀ (l : List (BitVec w)) (f g : BitVec w → Nat),
          (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
        intro l f g h; induction l with
        | nil => simp
        | cons x t iht =>
            have h1 := h x List.mem_cons_self
            have h2 := iht (fun y hy => h y (List.mem_cons_of_mem _ hy))
            simp only [List.map_cons, List.sum_cons]; omega
      have hbound : ((allBV w).map (List.countP (fun xs => !decide xs.Nodup) ∘ fun z => (allOpts w q).map (z :: ·))).sum ≤
          ((allBV w).map fun _ => q * (2 ^ w) ^ (q - 1) + (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1)).sum := by
        refine hsum_le (allBV w) _ _ fun z _ => ?_
        calc ((allOpts w q).map (z :: ·)).countP (fun xs => !decide xs.Nodup)
            ≤ (allOpts w q).countP (fun ys => decide (z ∈ ys)) + (allOpts w q).countP (fun ys => !decide ys.Nodup) := hterm z
          _ ≤ q * (2 ^ w) ^ (q - 1) + (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) :=
              Nat.add_le_add (countP_mem_allOpts_le w q z) (repeat_opts_birthday_bound w q)
      rw [map_const_sum, allBV_length] at hbound
      cases q with
      | zero => simp at hbound ⊢; exact hbound
      | succ q' =>
          simp only [Nat.add_sub_cancel] at hbound ⊢
          have htri : (q' + 1) + (q' + 1) * q' / 2 = (q' + 1 + 1) * (q' + 1) / 2 := by
            have hmul2 : (q' + 1 + 1) * (q' + 1) = (q' + 1) * q' + 2 * (q' + 1) := by
              have h1 : q' + 1 + 1 = q' + 2 := by omega
              rw [h1, Nat.add_mul, Nat.mul_comm q' (q' + 1)]
            rw [hmul2, Nat.add_mul_div_left _ _ (by decide)]
            omega
          have hmul : 2 ^ w * ((q' + 1) * (2 ^ w) ^ q' + (q' + 1) * q' / 2 * (2 ^ w) ^ q') =
                      ((q' + 1) + (q' + 1) * q' / 2) * (2 ^ w) ^ (q' + 1) := by
            rw [Nat.pow_succ, ← Nat.add_mul]; ac_rfl
          rw [hmul, htri] at hbound
          exact hbound

/-- Total adaptive count over all `(2^w)^q` uniform `opt_rand` sequences × `(2^w)^q` ideal Pass-1 runs. -/
def totalAdaptiveCount {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (adv : List (BitVec w) → Msg)
    (E : List (BitVec w) → Bool) (q : Nat) : Nat :=
  ((allOpts w q).map fun opts =>
    (runAdaptiveProcess firstEval piMsg lenTag F0 adv opts [] []).countP E).sum

/-- Total ideal uniform count over the same `(2^w)^q * (2^w)^q` product space. -/
def totalUniformCount (w : Nat) (E : List (BitVec w) → Bool) (q : Nat) : Nat :=
  (2 ^ w) ^ q * (runUniformSalts w q []).countP E

/-- Explicit common-denominator normalization: for the always-true event `E ≡ true`,
BOTH `totalAdaptiveCount` and `totalUniformCount` equal `(2^w)^q * (2^w)^q`. -/
theorem totalCounts_const_true {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (adv : List (BitVec w) → Msg) (q : Nat) :
    totalAdaptiveCount firstEval piMsg lenTag F0 adv (fun _ => true) q = (2 ^ w) ^ q * (2 ^ w) ^ q ∧
    totalUniformCount w (fun _ => true) q = (2 ^ w) ^ q * (2 ^ w) ^ q := by
  unfold totalAdaptiveCount totalUniformCount
  constructor
  · have hmap : ((allOpts w q).map fun opts =>
        (runAdaptiveProcess firstEval piMsg lenTag F0 adv opts [] []).countP (fun _ => true)) =
        (allOpts w q).map (fun _ => (2 ^ w) ^ q) := by
      refine List.map_congr_left fun opts hopts => ?_
      rw [List.countP_eq_length.mpr (fun _ _ => rfl), runAdaptiveProcess_length, mem_allOpts_length hopts]
    rw [hmap, map_const_sum, allOpts_length]
  · rw [List.countP_eq_length.mpr (fun _ _ => rfl), runUniformSalts_length]

/-- **UNCONDITIONAL Adaptive Broken-`Π_msg` Salt-Sampler Theorem (#153 + #156):**
Over the full product space of `(2^w)^q` uniform `opt_rand` draws and `(2^w)^q` ideal Pass-1 runs
(common total weight `(2^w)^q * (2^w)^q`, certified by `totalCounts_const_true`),
for EVERY deterministic adaptive adversary `adv`, EVERY arbitrary `Π_msg` (even constant/colliding!),
EVERY `F_{0x3}`, EVERY Pass-0 `F0`, and EVERY event `E`:
  `|totalAdaptiveCount - totalUniformCount| <= (q*(q-1)/2) * (2^w)^(q-1) * (2^w)^q`. -/
theorem adaptive_process_unconditional_tv_bound {w : Nat} {Msg : Type}
    (firstEval : BitVec w → BitVec w)
    (piMsg : BitVec w → Msg → BitVec w)
    (lenTag : Msg → Nat)
    (F0 : BitVec w → Nat → BitVec w)
    (adv : List (BitVec w) → Msg)
    (E : List (BitVec w) → Bool) (q : Nat) :
    let realC := totalAdaptiveCount firstEval piMsg lenTag F0 adv E q
    let idealC := totalUniformCount w E q
    let err := (q * (q - 1) / 2) * (2 ^ w) ^ (q - 1) * (2 ^ w) ^ q
    realC ≤ idealC + err ∧ idealC ≤ realC + err := by
  dsimp only
  unfold totalAdaptiveCount totalUniformCount
  have hu_le : (runUniformSalts w q []).countP E ≤ (2 ^ w) ^ q := by
    have := List.countP_le_length (p := E) (l := runUniformSalts w q [])
    rwa [runUniformSalts_length] at this
  have hsum_diff : ∀ (l : List (List (BitVec w))),
      (∀ opts ∈ l, opts.length = q) →
      let r := (l.map fun opts => (runAdaptiveProcess firstEval piMsg lenTag F0 adv opts [] []).countP E).sum
      let id := l.length * (runUniformSalts w q []).countP E
      let bad := l.countP (fun xs => !decide xs.Nodup) * (2 ^ w) ^ q
      r ≤ id + bad ∧ id ≤ r + bad := by
    intro l hl
    induction l with
    | nil => simp
    | cons opts rest ih =>
        have hlen := hl opts List.mem_cons_self
        have ⟨ih1, ih2⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons, Nat.succ_mul]
        by_cases hnd : opts.Nodup
        · have heq := adaptive_process_uniform_from_empty firstEval piMsg lenTag F0 adv E opts hnd
          rw [hlen] at heq
          simp only [hnd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
        · have hr_le : (runAdaptiveProcess firstEval piMsg lenTag F0 adv opts [] []).countP E ≤ (2 ^ w) ^ q := by
            have := List.countP_le_length (p := E) (l := runAdaptiveProcess firstEval piMsg lenTag F0 adv opts [] [])
            rwa [runAdaptiveProcess_length, hlen] at this
          simp only [hnd, decide_false, Bool.not_false, ↓reduceIte]
          rw [Nat.add_mul, Nat.one_mul]
          omega
  have ⟨h1, h2⟩ := hsum_diff (allOpts w q) (fun _ hx => mem_allOpts_length hx)
  rw [allOpts_length] at h1 h2
  have hb := Nat.mul_le_mul_right ((2 ^ w) ^ q) (repeat_opts_birthday_bound w q)
  omega

end SlincsVNext.DoubleProcess

open SlincsVNext.DoubleProcess
#print axioms double_passes_disjoint
#print axioms double_disjoint_from_tree
#print axioms double_pass1_input_injective
#print axioms xor_mask_bijective
#print axioms process_pass1_eq_implies_Z_eq
#print axioms process_fresh_opt_distinct_queries
#print axioms process_stuck_opt_hedged
#print axioms adaptive_process_exact_uniform
#print axioms adaptive_process_uniform_from_empty
#print axioms repeat_opts_birthday_bound
#print axioms totalCounts_const_true
#print axioms adaptive_process_unconditional_tv_bound
