import UnifiedTweak
import TriFold
/-!
Recursive d-layer SLINCS hypertree, arbitrary valid profile P
(heights : List Nat, k, a, L, w >= 2), arbitrary antichain encoding,
and concrete step-indexed greedy 3-ary folding (TriFold). Proves
verification completeness (including fixed auth-path lengths) for
every profile and every hybrid chain level t.
-/
namespace SlincsVNext.General
open SlincsVNext.Tweak SlincsVNext.Fold

/-- Generic binary Merkle tree of height `h` over leaves `leaf : Nat → N`.
`node lv pos` hashes the two children at level `lv` (1 <= lv <= h). -/
def merkleBuild {N : Type} (node : Nat → Nat → N → N → N) (leaf : Nat → N) :
    Nat → Nat → N
  | 0, pos => leaf pos
  | h + 1, pos => node (h + 1) pos (merkleBuild node leaf h (2 * pos))
                                   (merkleBuild node leaf h (2 * pos + 1))

def merkleAuth {N : Type} (node : Nat → Nat → N → N → N) (leaf : Nat → N) :
    Nat → Nat → List N
  | 0, _ => []
  | h + 1, idx =>
      let sib := if idx % 2 = 0 then idx + 1 else idx - 1
      merkleBuild node leaf 0 sib ::
        merkleAuth (fun lv p => node (lv + 1) p)
                   (fun p => node 1 p (leaf (2 * p)) (leaf (2 * p + 1))) h (idx / 2)

/-- Bottom-up Merkle path evaluation at height `h`, starting at level 1. -/
def merkleEval {N : Type} (node : Nat → Nat → N → N → N) :
    Nat → Nat → N → List N → N
  | _, _, cur, [] => cur
  | lv, idx, cur, sib :: rest =>
      let parent := if idx % 2 = 0 then node lv (idx / 2) cur sib
                    else node lv (idx / 2) sib cur
      merkleEval node (lv + 1) (idx / 2) parent rest

private theorem merkleBuild_shift {N : Type} (node : Nat → Nat → N → N → N)
    (leaf : Nat → N) (h pos : Nat) :
    merkleBuild (fun lv p => node (lv + 1) p)
                (fun p => node 1 p (leaf (2 * p)) (leaf (2 * p + 1))) h pos =
    merkleBuild node leaf (h + 1) pos := by
  induction h generalizing pos with
  | zero => rfl
  | succ h ih => simp only [merkleBuild, ih]

theorem merkleEval_auth {N : Type} (node : Nat → Nat → N → N → N) (leaf : Nat → N) :
    ∀ (h idx : Nat),
      merkleEval node 1 idx (leaf idx) (merkleAuth node leaf h idx) =
      merkleBuild node leaf h (idx / 2 ^ h)
  | 0, idx => by simp [merkleAuth, merkleEval, merkleBuild]
  | h + 1, idx => by
      have evShift : ∀ (lv i : Nat) (x : N) (auth : List N),
          merkleEval node (lv + 1) i x auth = merkleEval (fun l p => node (l + 1) p) lv i x auth := by
        intro lv i x auth; induction auth generalizing lv i x with
        | nil => rfl
        | cons s rs ih => simp only [merkleEval, ih]
      simp only [merkleAuth, merkleEval, merkleBuild]
      have step : (if idx % 2 = 0 then node 1 (idx / 2) (leaf idx) (leaf (if idx % 2 = 0 then idx + 1 else idx - 1))
                   else node 1 (idx / 2) (leaf (if idx % 2 = 0 then idx + 1 else idx - 1)) (leaf idx)) =
                  node 1 (idx / 2) (leaf (2 * (idx / 2))) (leaf (2 * (idx / 2) + 1)) := by
        by_cases he : idx % 2 = 0 <;> simp only [he, ↓reduceIte]
        · congr 1 <;> congr 1 <;> omega
        · congr 1 <;> congr 1 <;> omega
      rw [step, evShift]
      exact (merkleEval_auth (fun lv p => node (lv + 1) p)
          (fun p => node 1 p (leaf (2 * p)) (leaf (2 * p + 1))) h (idx / 2)).trans
        (by rw [merkleBuild_shift, Nat.div_div_eq_div_mul, ← Nat.pow_succ']; rfl)

theorem merkleAuth_length {N : Type} (node : Nat → Nat → N → N → N) (leaf : Nat → N) :
    ∀ (h idx : Nat), (merkleAuth node leaf h idx).length = h
  | 0, _ => rfl
  | h + 1, idx => by simp only [merkleAuth, List.length_cons, merkleAuth_length]

/-- `chainIter step s steps x` applies `step s, step (s+1), ..., step (s+steps-1)`. -/
def chainIter {N : Type} (step : Nat → N → N) : Nat → Nat → N → N
  | _, 0, x => x
  | s, n + 1, x => chainIter step (s + 1) n (step s x)

theorem chainIter_add {N : Type} (step : Nat → N → N) (s a b : Nat) (x : N) :
    chainIter step s (a + b) x = chainIter step (s + a) b (chainIter step s a x) := by
  induction a generalizing s x with
  | zero => simp [chainIter]
  | succ a ih =>
      rw [Nat.succ_add, chainIter, ih, show s + 1 + a = s + (a + 1) by omega]; rfl

/-- Generic antichain cut-point map (covers constant-sum WOTS-MT and checksum WOTS+). -/
structure Antichain (N : Type) (L w : Nat) where
  cut : N → Fin L → Nat
  cut_lt : ∀ m c, cut m c < w
  antichain : ∀ m1 m2, m1 ≠ m2 → ∃ c : Fin L, cut m2 c < cut m1 c

/-- Generic abstract primitive bundle for any profile `P`, using real
step-indexed single-compression TriFold callbacks on 0x7 and 0xA. -/
structure Prim (P : Profile) (N Seed Msg Rand : Type) where
  defVal       : N
  ac           : Antichain N P.L P.w
  hMsg         : Seed → Rand → Msg → Nat × (Fin P.k → Nat)
  hMsg_J       : ∀ p r m, (hMsg p r m).1 < 2 ^ P.H
  hMsg_idx     : ∀ p r m i, (hMsg p r m).2 i < 2 ^ P.a
  forsLeaf     : Seed → Nat → Fin P.k → Nat → N → N
  forsNode     : Seed → Nat → Fin P.k → Nat → Nat → N → N → N
  forsFoldComp : Seed → Nat → Nat → List N → N
  wotsStep     : Seed → Nat → Nat → Nat → Fin P.L → Nat → N → N
  wotsFoldComp : Seed → Nat → Nat → Nat → Nat → List N → N
  htNode       : Seed → Nat → Nat → Nat → Nat → N → N → N

def Prim.forsFold {P : Profile} {N Seed Msg Rand : Type} (Pi : Prim P N Seed Msg Rand)
    (pk : Seed) (J : Nat) (v : Fin P.k → N) : N :=
  triFold Pi.defVal (Pi.forsFoldComp pk J) 0 ((List.finRange P.k).map v)

def Prim.wotsFold {P : Profile} {N Seed Msg Rand : Type} (Pi : Prim P N Seed Msg Rand)
    (pk : Seed) (l tr lf : Nat) (v : Fin P.L → N) : N :=
  triFold Pi.defVal (Pi.wotsFoldComp pk l tr lf) 0 ((List.finRange P.L).map v)

/-- Tree and leaf coordinates of slot `J` at layer `l`. -/
def htTree (P : Profile) (J l : Nat) : Nat := J / 2 ^ P.cumBelow (l + 1)
def htLeaf (P : Profile) (J l : Nat) : Nat := (J / 2 ^ P.cumBelow l) % 2 ^ P.layerH l

theorem htTree_lt (P : Profile) (J l : Nat) (hJ : J < 2 ^ P.H) :
    htTree P J l < P.nTrees l := by
  unfold htTree Profile.nTrees
  have hle := cumBelow_le_H P (l + 1)
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)), ← Nat.pow_add,
    Nat.sub_add_cancel hle]
  exact hJ

theorem htLeaf_lt (P : Profile) (J l : Nat) : htLeaf P J l < 2 ^ P.layerH l :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem ht_recombine (P : Profile) (J l : Nat) (hl : l < P.d) :
    htTree P J l * 2 ^ P.layerH l + htLeaf P J l = J / 2 ^ P.cumBelow l := by
  unfold htTree htLeaf
  rw [cumBelow_step P l hl, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem htTree_top_zero (P : Profile) (J : Nat) (hd : 1 ≤ P.d) (hJ : J < 2 ^ P.H) :
    htTree P J (P.d - 1) = 0 := by
  unfold htTree
  have e : P.cumBelow (P.d - 1 + 1) = P.H := by
    rw [Nat.sub_add_cancel hd, Profile.cumBelow, Profile.d, List.take_length]; rfl
  rw [e]; exact Nat.div_eq_of_lt hJ

/-- Per-user coins: FORS leaf secrets and `w` hybrid chain rows (`row s` at step `s`). -/
structure Coins (P : Profile) (N : Type) where
  forsSk : Nat → Fin P.k → Nat → N
  wotsRow : Nat → Nat → Nat → Nat → Fin P.L → N

variable {P : Profile} {N Seed Msg Rand : Type} (Pi : Prim P N Seed Msg Rand) (pk : Seed)

/-- Hybrid chain value at cut `dc`, target step `s`, hybrid depth `t`:
for `t = 0`, purely forward from `row 0`; for `t > 0`, starts at `min t dc` if `s >= min t dc`. -/
def hybridVal (c : Coins P N) (l tr lf : Nat) (ch : Fin P.L) (t dc s : Nat) : N :=
  let start := if t < dc then t else dc
  if s < start then c.wotsRow s l tr lf ch
  else chainIter (Pi.wotsStep pk l tr lf ch) start (s - start) (c.wotsRow start l tr lf ch)

def forsLeafHash (c : Coins P N) (J : Nat) (i : Fin P.k) (idx : Nat) : N :=
  Pi.forsLeaf pk J i idx (c.forsSk J i idx)

def forsRoot (c : Coins P N) (J : Nat) : N :=
  Pi.forsFold pk J fun i => merkleBuild (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i) P.a 0

/-- Single recursive hypertree root at layer `l`, tree `tr` (no `d = 3` hard-coding!). -/
def htRoot (c : Coins P N) (t : Nat) : Nat → Nat → N
  | 0, tr =>
      let leaf := fun lf =>
        let msg := forsRoot Pi pk c (tr * 2 ^ P.layerH 0 + lf)
        Pi.wotsFold pk 0 tr lf fun ch =>
          hybridVal Pi pk c 0 tr lf ch t (Pi.ac.cut msg ch) (P.w - 1)
      merkleBuild (Pi.htNode pk 0 tr) leaf (P.layerH 0) 0
  | l + 1, tr =>
      let leaf := fun lf =>
        let msg := htRoot c t l (tr * 2 ^ P.layerH (l + 1) + lf)
        Pi.wotsFold pk (l + 1) tr lf fun ch =>
          hybridVal Pi pk c (l + 1) tr lf ch t (Pi.ac.cut msg ch) (P.w - 1)
      merkleBuild (Pi.htNode pk (l + 1) tr) leaf (P.layerH (l + 1)) 0

def layerTarget (c : Coins P N) (t : Nat) : Nat → Nat → Nat → N
  | 0, tr, lf => forsRoot Pi pk c (tr * 2 ^ P.layerH 0 + lf)
  | l + 1, tr, lf => htRoot Pi pk c t l (tr * 2 ^ P.layerH (l + 1) + lf)

def wotsPkAt (c : Coins P N) (t l tr lf : Nat) : N :=
  let msg := layerTarget Pi pk c t l tr lf
  Pi.wotsFold pk l tr lf fun ch =>
    hybridVal Pi pk c l tr lf ch t (Pi.ac.cut msg ch) (P.w - 1)

theorem htRoot_eq (c : Coins P N) (t l tr : Nat) :
    htRoot Pi pk c t l tr = merkleBuild (Pi.htNode pk l tr) (wotsPkAt Pi pk c t l tr) (P.layerH l) 0 := by
  cases l <;> rfl

/-- Generic `d`-layer signature. -/
structure Sig (P : Profile) (N Rand : Type) where
  rand     : Rand
  forsSk   : Fin P.k → N
  forsAuth : Fin P.k → List N
  wotsSig  : Nat → Fin P.L → N
  htAuth   : Nat → List N

def sign (c : Coins P N) (t : Nat) (r : Rand) (m : Msg) : Sig P N Rand :=
  let (J, fidx) := Pi.hMsg pk r m
  { rand := r
    forsSk := fun i => c.forsSk J i (fidx i)
    forsAuth := fun i => merkleAuth (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i) P.a (fidx i)
    wotsSig := fun l ch =>
      let tr := htTree P J l; let lf := htLeaf P J l
      let msg := layerTarget Pi pk c t l tr lf
      hybridVal Pi pk c l tr lf ch t (Pi.ac.cut msg ch) (Pi.ac.cut msg ch)
    htAuth := fun l =>
      let tr := htTree P J l; let lf := htLeaf P J l
      merkleAuth (Pi.htNode pk l tr) (wotsPkAt Pi pk c t l tr) (P.layerH l) lf }

def verifyFors (J : Nat) (fidx : Fin P.k → Nat) (s : Sig P N Rand) : N :=
  Pi.forsFold pk J fun i =>
    merkleEval (Pi.forsNode pk J i) 1 (fidx i) (Pi.forsLeaf pk J i (fidx i) (s.forsSk i)) (s.forsAuth i)

def verifyLayer (J l : Nat) (msg : N) (s : Sig P N Rand) : N :=
  let tr := htTree P J l; let lf := htLeaf P J l
  let wpk := Pi.wotsFold pk l tr lf fun ch =>
    let d := Pi.ac.cut msg ch
    chainIter (Pi.wotsStep pk l tr lf ch) d (P.w - 1 - d) (s.wotsSig l ch)
  merkleEval (Pi.htNode pk l tr) 1 lf wpk (s.htAuth l)

/-- Bottom-up verification over the first `n` layers (`0 .. n-1`). -/
def verifyUp (J : Nat) (fidx : Fin P.k → Nat) (s : Sig P N Rand) : Nat → N
  | 0 => verifyFors Pi pk J fidx s
  | n + 1 => verifyLayer Pi pk J n (verifyUp J fidx s n) s

/-- Fixed-length authentication paths matching profile `P`, enforced by `verify`. -/
def WellFormedSig {P : Profile} {N Rand : Type} (s : Sig P N Rand) : Prop :=
  (∀ i : Fin P.k, (s.forsAuth i).length = P.a) ∧
  (∀ l, l < P.d → (s.htAuth l).length = P.layerH l)

def verify (root : N) (m : Msg) (s : Sig P N Rand) : Prop :=
  WellFormedSig s ∧
  let (J, fidx) := Pi.hMsg pk s.rand m
  verifyUp Pi pk J fidx s P.d = root

theorem sign_verify_true (hP : P.Valid) (c : Coins P N) (t : Nat) (r : Rand) (m : Msg) :
    verify Pi pk (htRoot Pi pk c t (P.d - 1) 0) m (sign Pi pk c t r m) := by
  refine ⟨⟨fun i => merkleAuth_length _ _ P.a _, fun l _ => merkleAuth_length _ _ (P.layerH l) _⟩, ?_⟩
  let J := (Pi.hMsg pk r m).1
  let fidx := (Pi.hMsg pk r m).2
  have hJ : J < 2 ^ P.H := Pi.hMsg_J pk r m
  have hFors : verifyFors Pi pk J fidx (sign Pi pk c t r m) = forsRoot Pi pk c J := by
    unfold verifyFors forsRoot sign; dsimp only [J, fidx]
    congr 1; funext i
    exact (merkleEval_auth (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i) P.a (fidx i)).trans
      (by rw [Nat.div_eq_of_lt (Pi.hMsg_idx pk r m i)])
  have step : ∀ n, n ≤ P.d → verifyUp Pi pk J fidx (sign Pi pk c t r m) n =
      if n = 0 then forsRoot Pi pk c J else htRoot Pi pk c t (n - 1) (htTree P J (n - 1)) := by
    intro n; induction n with
    | zero => intro _; exact hFors
    | succ n ih =>
      intro hn
      have hlt : n < P.d := by omega
      have hprev := ih (by omega)
      have hmsg : verifyUp Pi pk J fidx (sign Pi pk c t r m) n =
          layerTarget Pi pk c t n (htTree P J n) (htLeaf P J n) := by
        rw [hprev]
        cases n with
        | zero =>
          simp only [↓reduceIte, layerTarget]
          have e := ht_recombine P J 0 hlt
          rw [show P.cumBelow 0 = 0 from rfl, Nat.pow_zero, Nat.div_one] at e
          rw [e]
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, layerTarget]
          have e := ht_recombine P J (m + 1) hlt
          rw [e]; rfl
      simp only [verifyUp, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      unfold verifyLayer; rw [hmsg]; dsimp only
      have wpkEq : (Pi.wotsFold pk n (htTree P J n) (htLeaf P J n) fun ch =>
          let d := Pi.ac.cut (layerTarget Pi pk c t n (htTree P J n) (htLeaf P J n)) ch
          chainIter (Pi.wotsStep pk n (htTree P J n) (htLeaf P J n) ch) d (P.w - 1 - d)
            ((sign Pi pk c t r m).wotsSig n ch)) =
          wotsPkAt Pi pk c t n (htTree P J n) (htLeaf P J n) := by
        unfold wotsPkAt sign; dsimp only [J, fidx]; congr 1; funext ch
        unfold hybridVal; dsimp only
        have hdc : Pi.ac.cut (layerTarget Pi pk c t n (htTree P J n) (htLeaf P J n)) ch < P.w :=
          Pi.ac.cut_lt _ ch
        generalize Pi.ac.cut (layerTarget Pi pk c t n (htTree P J n) (htLeaf P J n)) ch = dc at hdc ⊢
        by_cases htd : t < dc
        · simp only [htd, ↓reduceIte, show ¬ dc < t by omega, show ¬ P.w - 1 < t by omega]
          have hadd := chainIter_add (Pi.wotsStep pk n (htTree P J n) (htLeaf P J n) ch)
            t (dc - t) (P.w - 1 - dc) (c.wotsRow t n (htTree P J n) (htLeaf P J n) ch)
          rw [show dc - t + (P.w - 1 - dc) = P.w - 1 - t by omega, show t + (dc - t) = dc by omega] at hadd
          exact hadd.symm
        · simp only [htd, ↓reduceIte, show ¬ dc < dc by omega, show ¬ P.w - 1 < dc by omega, Nat.sub_self, chainIter]
      rw [wpkEq, show (sign Pi pk c t r m).htAuth n =
          merkleAuth (Pi.htNode pk n (htTree P J n)) (wotsPkAt Pi pk c t n (htTree P J n)) (P.layerH n) (htLeaf P J n)
          from rfl, merkleEval_auth, Nat.div_eq_of_lt (htLeaf_lt P J n), htRoot_eq]
  unfold verifyUp at *; dsimp only [J, fidx]
  have hd : 1 ≤ P.d := hP.1
  have top := step P.d (Nat.le_refl _)
  simp only [show ¬ P.d = 0 by omega, ↓reduceIte, htTree_top_zero P J hd hJ] at top
  exact top

end SlincsVNext.General
open SlincsVNext.General
#print axioms merkleEval_auth
#print axioms merkleAuth_length
#print axioms chainIter_add
#print axioms htTree_lt
#print axioms htLeaf_lt
#print axioms ht_recombine
#print axioms htTree_top_zero
#print axioms htRoot_eq
#print axioms sign_verify_true
