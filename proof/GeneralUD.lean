import GeneralExtract
/-!
General d-layer, arbitrary-w (w >= 2) `#155` single-score UD + OWF chain
shortening for EVERY valid SLINCS vNext profile P:
  - Uses `anchor t dc = if dc = 0 then 0 else min t (dc - 1)`:
    * at t = 0: bit-for-bit identical to honest chains (`GeneralExtract`)
    * w - 2 UD hops (`t = 0 .. w - 3`, i.e. 3 hops for w = 5):
      real step `stepRow c t` preserves `htRootA`, `signA`, `WotsCutHitA`
      identically across all d layers, with zero overlap between active
      challenge coordinates (`dc >= t + 2`) and preimage coordinates (`dc <= t + 1`)
    * at t = w - 2: `WotsCutHitA` directly outputs a one-step OWF preimage
      `wotsStep (dc - 1) y = wotsStep (dc - 1) (wotsRow (dc - 1))`, and the
      entire PK + signing view factors strictly through those OWF images.
-/
namespace SlincsVNext.UD
open SlincsVNext.Tweak SlincsVNext.General SlincsVNext.Extract

variable {P : Profile} {N Seed Msg Rand : Type} (Pi : Prim P N Seed Msg Rand) (pk : Seed)

/-- Anchor row index for hybrid depth `t` and chain cut `dc`:
stops at `dc - 1` so the final step into `dc` remains an OWF challenge. -/
def anchor (t dc : Nat) : Nat :=
  if dc = 0 then 0 else if t < dc - 1 then t else dc - 1

def hybridAnchorVal (c : Coins P N) (l tr lf : Nat) (ch : Fin P.L) (t dc s : Nat) : N :=
  let st := anchor t dc
  if s < st then c.wotsRow s l tr lf ch
  else chainIter (Pi.wotsStep pk l tr lf ch) st (s - st) (c.wotsRow st l tr lf ch)

def htRootA (c : Coins P N) (t : Nat) : Nat → Nat → N
  | 0, tr =>
      let leaf := fun lf =>
        let msg := forsRoot Pi pk c (tr * 2 ^ P.layerH 0 + lf)
        Pi.wotsFold pk 0 tr lf fun ch =>
          hybridAnchorVal Pi pk c 0 tr lf ch t (Pi.ac.cut msg ch) (P.w - 1)
      merkleBuild (Pi.htNode pk 0 tr) leaf (P.layerH 0) 0
  | l + 1, tr =>
      let leaf := fun lf =>
        let msg := htRootA c t l (tr * 2 ^ P.layerH (l + 1) + lf)
        Pi.wotsFold pk (l + 1) tr lf fun ch =>
          hybridAnchorVal Pi pk c (l + 1) tr lf ch t (Pi.ac.cut msg ch) (P.w - 1)
      merkleBuild (Pi.htNode pk (l + 1) tr) leaf (P.layerH (l + 1)) 0

def layerTargetA (c : Coins P N) (t : Nat) : Nat → Nat → Nat → N
  | 0, tr, lf => forsRoot Pi pk c (tr * 2 ^ P.layerH 0 + lf)
  | l + 1, tr, lf => htRootA Pi pk c t l (tr * 2 ^ P.layerH (l + 1) + lf)

def wotsPkA (c : Coins P N) (t l tr lf : Nat) : N :=
  let msg := layerTargetA Pi pk c t l tr lf
  Pi.wotsFold pk l tr lf fun ch =>
    hybridAnchorVal Pi pk c l tr lf ch t (Pi.ac.cut msg ch) (P.w - 1)

def signA (c : Coins P N) (t : Nat) (r : Rand) (m : Msg) : Sig P N Rand :=
  let (J, fidx) := Pi.hMsg pk r m
  { rand := r
    forsSk := fun i => c.forsSk J i (fidx i)
    forsAuth := fun i => merkleAuth (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i) P.a (fidx i)
    wotsSig := fun l ch =>
      let tr := htTree P J l; let lf := htLeaf P J l
      let msg := layerTargetA Pi pk c t l tr lf
      hybridAnchorVal Pi pk c l tr lf ch t (Pi.ac.cut msg ch) (Pi.ac.cut msg ch)
    htAuth := fun l =>
      let tr := htTree P J l; let lf := htLeaf P J l
      merkleAuth (Pi.htNode pk l tr) (wotsPkA Pi pk c t l tr) (P.layerH l) lf }

def WotsCutHitA (c : Coins P N) (t : Nat) (J : Nat) (fidx : Fin P.k → Nat) (s : Sig P N Rand) : Prop :=
  ∃ l, l < P.d ∧ ∃ ch : Fin P.L,
    let tr := htTree P J l; let lf := htLeaf P J l
    let df := Pi.ac.cut (verifyUp Pi pk J fidx s l) ch
    let dc := Pi.ac.cut (layerTargetA Pi pk c t l tr lf) ch
    df < dc ∧
      chainIter (Pi.wotsStep pk l tr lf ch) df (dc - df) (s.wotsSig l ch) =
        hybridAnchorVal Pi pk c l tr lf ch t dc dc

/-- At `t = 0`, `hybridAnchorVal` equals `hybridVal` unconditionally. -/
theorem hybridAnchorVal_zero (c : Coins P N) (l tr lf : Nat) (ch : Fin P.L) (dc s : Nat) :
    hybridAnchorVal Pi pk c l tr lf ch 0 dc s = hybridVal Pi pk c l tr lf ch 0 dc s := by
  rw [hybridVal_zero]; unfold hybridAnchorVal anchor; dsimp only
  have ha : (if dc = 0 then 0 else if 0 < dc - 1 then 0 else dc - 1) = 0 := by
    split
    · rfl
    · split <;> omega
  simp only [ha, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]

theorem htRootA_zero (c : Coins P N) (l tr : Nat) :
    htRootA Pi pk c 0 l tr = htRoot Pi pk c 0 l tr := by
  induction l generalizing tr with
  | zero =>
      unfold htRootA htRoot; dsimp only; congr 1; funext lf; congr 1; funext ch
      exact hybridAnchorVal_zero Pi pk c 0 tr lf ch _ _
  | succ l ih =>
      unfold htRootA htRoot; dsimp only; congr 1; funext lf; simp only [ih]; congr 1; funext ch
      exact hybridAnchorVal_zero Pi pk c (l + 1) tr lf ch _ _

theorem layerTargetA_zero (c : Coins P N) (l tr lf : Nat) :
    layerTargetA Pi pk c 0 l tr lf = layerTarget Pi pk c 0 l tr lf := by
  cases l with
  | zero => rfl
  | succ l => exact htRootA_zero Pi pk c l _

theorem wotsCutHitA_zero (c : Coins P N) (J : Nat) (fidx : Fin P.k → Nat) (s : Sig P N Rand) :
    WotsCutHitA Pi pk c 0 J fidx s ↔ WotsCutHit Pi pk c 0 J fidx s := by
  unfold WotsCutHitA WotsCutHit
  simp only [layerTargetA_zero, hybridAnchorVal_zero]

/-- Plug a challenge grid `chal` into row `t + 1` of `local`. -/
def simCoins (loc : Coins P N) (chal : Nat → Nat → Nat → Fin P.L → N) (t : Nat) : Coins P N :=
  { forsSk := loc.forsSk
    wotsRow := fun s l tr lf ch => if s = t + 1 then chal l tr lf ch else loc.wotsRow s l tr lf ch }

/-- Real UD world: row `t + 1` equals one real step from `loc.wotsRow t`. -/
def realStepChal (loc : Coins P N) (t : Nat) : Nat → Nat → Nat → Fin P.L → N :=
  fun l tr lf ch => Pi.wotsStep pk l tr lf ch t (loc.wotsRow t l tr lf ch)

theorem step_val_congr (loc : Coins P N) (l tr lf : Nat) (ch : Fin P.L) (t dc s : Nat) (hs : dc ≤ s) :
    hybridAnchorVal Pi pk (simCoins loc (realStepChal Pi pk loc t) t) l tr lf ch (t + 1) dc s =
    hybridAnchorVal Pi pk loc l tr lf ch t dc s := by
  unfold hybridAnchorVal simCoins realStepChal anchor; dsimp only
  by_cases hz : dc = 0
  · subst hz; simp only [↓reduceIte, Nat.not_lt_zero, Nat.sub_zero, show (0 : Nat) ≠ t + 1 by omega]
  · simp only [hz, ↓reduceIte]
    by_cases ht0 : t < dc - 1
    · have ha1 : (if t + 1 < dc - 1 then t + 1 else dc - 1) = t + 1 := by split <;> omega
      simp only [ha1, ht0, ↓reduceIte, show ¬ s < t + 1 by omega, show ¬ s < t by omega]
      rw [show s - t = (s - (t + 1)) + 1 by omega, chainIter]
    · have ha1 : (if t + 1 < dc - 1 then t + 1 else dc - 1) = dc - 1 := by split <;> omega
      simp only [ha1, ht0, ↓reduceIte, show ¬ s < dc - 1 by omega, show dc - 1 ≠ t + 1 by omega]

theorem step_htRoot_congr (loc : Coins P N) (t l tr : Nat) :
    htRootA Pi pk (simCoins loc (realStepChal Pi pk loc t) t) (t + 1) l tr =
    htRootA Pi pk loc t l tr := by
  induction l generalizing tr with
  | zero =>
      unfold htRootA; dsimp only; congr 1; funext lf; congr 1; funext ch
      have hdc : Pi.ac.cut (forsRoot Pi pk loc (tr * 2 ^ P.layerH 0 + lf)) ch ≤ P.w - 1 := by
        have := Pi.ac.cut_lt (forsRoot Pi pk loc (tr * 2 ^ P.layerH 0 + lf)) ch; omega
      exact step_val_congr Pi pk loc 0 tr lf ch t _ _ hdc
  | succ l ih =>
      unfold htRootA; dsimp only; congr 1; funext lf; simp only [ih]; congr 1; funext ch
      have hdc : Pi.ac.cut (htRootA Pi pk loc t l (tr * 2 ^ P.layerH (l + 1) + lf)) ch ≤ P.w - 1 := by
        have := Pi.ac.cut_lt (htRootA Pi pk loc t l (tr * 2 ^ P.layerH (l + 1) + lf)) ch; omega
      exact step_val_congr Pi pk loc (l + 1) tr lf ch t _ _ hdc

theorem step_layerTarget_congr (loc : Coins P N) (t l tr lf : Nat) :
    layerTargetA Pi pk (simCoins loc (realStepChal Pi pk loc t) t) (t + 1) l tr lf =
    layerTargetA Pi pk loc t l tr lf := by
  cases l with
  | zero => rfl
  | succ l => exact step_htRoot_congr Pi pk loc t l _

/-- Exact hop invariance: advancing one real step `t -> t + 1` leaves `signA` and `WotsCutHitA` identical. -/
theorem step_sign_and_hit_congr (loc : Coins P N) (t : Nat) (r : Rand) (m : Msg)
    (J : Nat) (fidx : Fin P.k → Nat) (s : Sig P N Rand) :
    signA Pi pk (simCoins loc (realStepChal Pi pk loc t) t) (t + 1) r m = signA Pi pk loc t r m ∧
    (WotsCutHitA Pi pk (simCoins loc (realStepChal Pi pk loc t) t) (t + 1) J fidx s ↔
      WotsCutHitA Pi pk loc t J fidx s) := by
  constructor
  · unfold signA; dsimp only; congr 1
    · funext l ch; rw [step_layerTarget_congr]
      exact step_val_congr Pi pk loc l _ _ ch t _ _ (Nat.le_refl _)
    · funext l; congr 1; funext lf; unfold wotsPkA; dsimp only; rw [step_layerTarget_congr]
      congr 1; funext ch
      exact step_val_congr Pi pk loc l _ lf ch t _ _ (Nat.le_sub_one_of_lt (Pi.ac.cut_lt _ ch))
  · unfold WotsCutHitA
    simp only [step_layerTarget_congr]
    constructor <;> (rintro ⟨l, hl, ch, hlt, heq⟩; refine ⟨l, hl, ch, hlt, ?_⟩)
    · rwa [step_val_congr Pi pk loc l _ _ ch t _ _ (Nat.le_refl _)] at heq
    · rwa [step_val_congr Pi pk loc l _ _ ch t _ _ (Nat.le_refl _)]

/-- General non-interference (`Separate`) across ALL `d` layers:
two `(loc, chal)` pairs that agree on `forsSk`, on `loc.wotsRow s` for every `s <= t`
where `s = anchor (t+1) dc` (so NEVER requiring `loc.wotsRow t` where `dc >= t + 2`!),
and on `chal` ONLY where `dc >= t + 2` produce identical `htRootA`, `signA`, and `WotsCutHitA`! -/
def AgreeAt (t : Nat) (loc1 loc2 : Coins P N) (chal1 chal2 : Nat → Nat → Nat → Fin P.L → N) : Prop :=
  loc1.forsSk = loc2.forsSk ∧
  ∀ l tr lf ch,
    let dc := Pi.ac.cut (layerTargetA Pi pk (simCoins loc1 chal1 t) (t + 1) l tr lf) ch
    if dc ≥ t + 2 then chal1 l tr lf ch = chal2 l tr lf ch
    else loc1.wotsRow (anchor (t + 1) dc) l tr lf ch = loc2.wotsRow (anchor (t + 1) dc) l tr lf ch

theorem ud_noninterference_val (t : Nat) {loc1 loc2 : Coins P N} {chal1 chal2 : Nat → Nat → Nat → Fin P.L → N}
    (h : AgreeAt Pi pk t loc1 loc2 chal1 chal2) (l tr lf : Nat) (ch : Fin P.L) (s : Nat)
    (hs : Pi.ac.cut (layerTargetA Pi pk (simCoins loc1 chal1 t) (t + 1) l tr lf) ch ≤ s) :
    hybridAnchorVal Pi pk (simCoins loc1 chal1 t) l tr lf ch (t + 1)
      (Pi.ac.cut (layerTargetA Pi pk (simCoins loc1 chal1 t) (t + 1) l tr lf) ch) s =
    hybridAnchorVal Pi pk (simCoins loc2 chal2 t) l tr lf ch (t + 1)
      (Pi.ac.cut (layerTargetA Pi pk (simCoins loc1 chal1 t) (t + 1) l tr lf) ch) s := by
  have hc := h.2 l tr lf ch
  generalize Pi.ac.cut (layerTargetA Pi pk (simCoins loc1 chal1 t) (t + 1) l tr lf) ch = dc at hc hs ⊢
  unfold hybridAnchorVal simCoins anchor; dsimp only
  by_cases hz : dc = 0
  · subst hz; simp only [show ¬ (0 : Nat) ≥ t + 2 by omega, ↓reduceIte, anchor] at hc
    simp only [↓reduceIte, Nat.not_lt_zero, Nat.sub_zero, show (0 : Nat) ≠ t + 1 by omega, hc]
  · by_cases hbig : dc ≥ t + 2
    · simp only [hbig, ↓reduceIte] at hc
      have hst : (if t + 1 < dc - 1 then t + 1 else dc - 1) = t + 1 := by split <;> omega
      simp only [hz, hst, ↓reduceIte, show ¬ s < t + 1 by omega, hc]
    · simp only [hbig, ↓reduceIte] at hc
      have hst : (if t + 1 < dc - 1 then t + 1 else dc - 1) = dc - 1 := by split <;> omega
      have ha : anchor (t + 1) dc = dc - 1 := by unfold anchor; simp only [hz, ↓reduceIte, hst]
      rw [ha] at hc
      simp only [hz, hst, ↓reduceIte, show ¬ s < dc - 1 by omega, show dc - 1 ≠ t + 1 by omega, hc]

theorem ud_noninterference_root (t : Nat) {loc1 loc2 : Coins P N} {chal1 chal2 : Nat → Nat → Nat → Fin P.L → N}
    (h : AgreeAt Pi pk t loc1 loc2 chal1 chal2) (l tr : Nat) :
    htRootA Pi pk (simCoins loc1 chal1 t) (t + 1) l tr =
    htRootA Pi pk (simCoins loc2 chal2 t) (t + 1) l tr := by
  induction l generalizing tr with
  | zero =>
      unfold htRootA; dsimp only; congr 1; funext lf
      have hf : forsRoot Pi pk (simCoins loc1 chal1 t) (tr * 2 ^ P.layerH 0 + lf) =
                forsRoot Pi pk (simCoins loc2 chal2 t) (tr * 2 ^ P.layerH 0 + lf) := by
        unfold forsRoot forsLeafHash simCoins; dsimp only; rw [h.1]
      rw [← hf]; congr 1; funext ch
      have hdc := Pi.ac.cut_lt (layerTargetA Pi pk (simCoins loc1 chal1 t) (t + 1) 0 tr lf) ch
      exact ud_noninterference_val Pi pk t h 0 tr lf ch (P.w - 1) (by omega)
  | succ l ih =>
      unfold htRootA; dsimp only; congr 1; funext lf; rw [← ih]; congr 1; funext ch
      have hdc := Pi.ac.cut_lt (layerTargetA Pi pk (simCoins loc1 chal1 t) (t + 1) (l + 1) tr lf) ch
      exact ud_noninterference_val Pi pk t h (l + 1) tr lf ch (P.w - 1) (by omega)

theorem ud_noninterference_sign_and_hit (t : Nat) {loc1 loc2 : Coins P N}
    {chal1 chal2 : Nat → Nat → Nat → Fin P.L → N}
    (h : AgreeAt Pi pk t loc1 loc2 chal1 chal2) (r : Rand) (m : Msg)
    (J : Nat) (fidx : Fin P.k → Nat) (s : Sig P N Rand) :
    signA Pi pk (simCoins loc1 chal1 t) (t + 1) r m =
      signA Pi pk (simCoins loc2 chal2 t) (t + 1) r m ∧
    (WotsCutHitA Pi pk (simCoins loc1 chal1 t) (t + 1) J fidx s ↔
      WotsCutHitA Pi pk (simCoins loc2 chal2 t) (t + 1) J fidx s) := by
  have hlt : ∀ l tr lf, layerTargetA Pi pk (simCoins loc1 chal1 t) (t + 1) l tr lf =
      layerTargetA Pi pk (simCoins loc2 chal2 t) (t + 1) l tr lf := by
    intro l tr lf; cases l with
    | zero => unfold layerTargetA forsRoot forsLeafHash simCoins; dsimp only; rw [h.1]
    | succ l => exact ud_noninterference_root Pi pk t h l _
  constructor
  · unfold signA; dsimp only; congr 1
    · funext i; exact congrFun (congrFun (congrFun h.1 _) _) _
    · funext i; unfold forsLeafHash simCoins; dsimp only; rw [h.1]
    · funext l ch; rw [← hlt]
      exact ud_noninterference_val Pi pk t h l _ _ ch _ (Nat.le_refl _)
    · funext l; congr 1; funext lf; unfold wotsPkA; dsimp only; rw [← hlt]; congr 1; funext ch
      exact ud_noninterference_val Pi pk t h l _ lf ch (P.w - 1) (Nat.le_sub_one_of_lt (Pi.ac.cut_lt _ ch))
  · unfold WotsCutHitA
    constructor <;> (rintro ⟨l, hl, ch, hcut, heq⟩; refine ⟨l, hl, ch, ?_, ?_⟩)
    · rwa [← hlt]
    · rw [← hlt]; exact heq.trans (ud_noninterference_val Pi pk t h l _ _ ch _ (Nat.le_refl _))
    · rwa [hlt]
    · rw [← hlt] at heq; exact heq.trans (ud_noninterference_val Pi pk t h l _ _ ch _ (Nat.le_refl _)).symm

/-- Terminal (`t = P.w - 2`) direct one-step OWF extraction:
every `WotsCutHitA` yields `wotsStep (dc - 1) y = wotsStep (dc - 1) (wotsRow (dc - 1))`. -/
theorem terminal_owf_witness (c : Coins P N) (J : Nat) (fidx : Fin P.k → Nat) (s : Sig P N Rand)
    (hhit : WotsCutHitA Pi pk c (P.w - 2) J fidx s) :
    ∃ l, l < P.d ∧ ∃ ch : Fin P.L,
      let tr := htTree P J l; let lf := htLeaf P J l
      let df := Pi.ac.cut (verifyUp Pi pk J fidx s l) ch
      let dc := Pi.ac.cut (layerTargetA Pi pk c (P.w - 2) l tr lf) ch
      let y  := chainIter (Pi.wotsStep pk l tr lf ch) df (dc - 1 - df) (s.wotsSig l ch)
      1 ≤ dc ∧ dc < P.w ∧
        Pi.wotsStep pk l tr lf ch (dc - 1) y =
          Pi.wotsStep pk l tr lf ch (dc - 1) (c.wotsRow (dc - 1) l tr lf ch) := by
  obtain ⟨l, hl, ch, hlt, heq⟩ := hhit
  refine ⟨l, hl, ch, ?_⟩
  dsimp only at hlt heq ⊢
  have hdc : Pi.ac.cut (layerTargetA Pi pk c (P.w - 2) l (htTree P J l) (htLeaf P J l)) ch < P.w :=
    Pi.ac.cut_lt _ ch
  generalize Pi.ac.cut (verifyUp Pi pk J fidx s l) ch = df at hlt heq ⊢
  generalize Pi.ac.cut (layerTargetA Pi pk c (P.w - 2) l (htTree P J l) (htLeaf P J l)) ch = dc at hlt heq hdc ⊢
  refine ⟨by omega, hdc, ?_⟩
  have hlhs : chainIter (Pi.wotsStep pk l (htTree P J l) (htLeaf P J l) ch) df (dc - df) (s.wotsSig l ch) =
      Pi.wotsStep pk l (htTree P J l) (htLeaf P J l) ch (dc - 1)
        (chainIter (Pi.wotsStep pk l (htTree P J l) (htLeaf P J l) ch) df (dc - 1 - df) (s.wotsSig l ch)) := by
    have ha := chainIter_add (Pi.wotsStep pk l (htTree P J l) (htLeaf P J l) ch) df (dc - 1 - df) 1 (s.wotsSig l ch)
    rw [show dc - 1 - df + 1 = dc - df by omega, show df + (dc - 1 - df) = dc - 1 by omega] at ha
    simpa only [chainIter] using ha
  have hrhs : hybridAnchorVal Pi pk c l (htTree P J l) (htLeaf P J l) ch (P.w - 2) dc dc =
      Pi.wotsStep pk l (htTree P J l) (htLeaf P J l) ch (dc - 1)
        (c.wotsRow (dc - 1) l (htTree P J l) (htLeaf P J l) ch) := by
    unfold hybridAnchorVal anchor
    simp only [show dc ≠ 0 by omega, show ¬ P.w - 2 < dc - 1 by omega, ↓reduceIte,
      show ¬ dc < dc - 1 by omega, show dc - (dc - 1) = 1 by omega, chainIter]
  rw [← hlhs, ← hrhs]; exact heq

/-- Terminal (`t = P.w - 2`) view factors strictly through the OWF images `wotsStep (dc - 1) (wotsRow (dc - 1))`:
changing any `dc >= 1` preimage to another with the same 1-step image leaves `htRootA` and `signA` identical. -/
def SameOwfImages (c1 c2 : Coins P N) : Prop :=
  c1.forsSk = c2.forsSk ∧
  ∀ l tr lf ch,
    let dc := Pi.ac.cut (layerTargetA Pi pk c1 (P.w - 2) l tr lf) ch
    if dc = 0 then c1.wotsRow 0 l tr lf ch = c2.wotsRow 0 l tr lf ch
    else Pi.wotsStep pk l tr lf ch (dc - 1) (c1.wotsRow (dc - 1) l tr lf ch) =
         Pi.wotsStep pk l tr lf ch (dc - 1) (c2.wotsRow (dc - 1) l tr lf ch)

theorem terminal_val_factors {c1 c2 : Coins P N} (h : SameOwfImages Pi pk c1 c2)
    (l tr lf : Nat) (ch : Fin P.L) (s : Nat)
    (hs : Pi.ac.cut (layerTargetA Pi pk c1 (P.w - 2) l tr lf) ch ≤ s) :
    hybridAnchorVal Pi pk c1 l tr lf ch (P.w - 2)
      (Pi.ac.cut (layerTargetA Pi pk c1 (P.w - 2) l tr lf) ch) s =
    hybridAnchorVal Pi pk c2 l tr lf ch (P.w - 2)
      (Pi.ac.cut (layerTargetA Pi pk c1 (P.w - 2) l tr lf) ch) s := by
  have hi := h.2 l tr lf ch
  have hdc := Pi.ac.cut_lt (layerTargetA Pi pk c1 (P.w - 2) l tr lf) ch
  generalize Pi.ac.cut (layerTargetA Pi pk c1 (P.w - 2) l tr lf) ch = dc at hi hdc hs ⊢
  unfold hybridAnchorVal anchor
  by_cases hz : dc = 0
  · subst hz; simp only [↓reduceIte, Nat.not_lt_zero, Nat.sub_zero] at hi ⊢; rw [hi]
  · simp only [hz, ↓reduceIte] at hi
    simp only [hz, show ¬ P.w - 2 < dc - 1 by omega, ↓reduceIte, show ¬ s < dc - 1 by omega]
    rw [show s - (dc - 1) = (s - dc) + 1 by omega, chainIter, chainIter, hi]

theorem terminal_root_factors {c1 c2 : Coins P N} (h : SameOwfImages Pi pk c1 c2) (l tr : Nat) :
    htRootA Pi pk c1 (P.w - 2) l tr = htRootA Pi pk c2 (P.w - 2) l tr := by
  induction l generalizing tr with
  | zero =>
      unfold htRootA; dsimp only; congr 1; funext lf
      have hf : forsRoot Pi pk c1 (tr * 2 ^ P.layerH 0 + lf) =
                forsRoot Pi pk c2 (tr * 2 ^ P.layerH 0 + lf) := by
        unfold forsRoot forsLeafHash; rw [h.1]
      rw [← hf]; congr 1; funext ch
      have hdc := Pi.ac.cut_lt (layerTargetA Pi pk c1 (P.w - 2) 0 tr lf) ch
      exact terminal_val_factors Pi pk h 0 tr lf ch (P.w - 1) (by omega)
  | succ l ih =>
      unfold htRootA; dsimp only; congr 1; funext lf; rw [← ih]; congr 1; funext ch
      have hdc := Pi.ac.cut_lt (layerTargetA Pi pk c1 (P.w - 2) (l + 1) tr lf) ch
      exact terminal_val_factors Pi pk h (l + 1) tr lf ch (P.w - 1) (by omega)

theorem terminal_sign_factors {c1 c2 : Coins P N} (h : SameOwfImages Pi pk c1 c2)
    (r : Rand) (m : Msg) :
    signA Pi pk c1 (P.w - 2) r m = signA Pi pk c2 (P.w - 2) r m := by
  have hlt : ∀ l tr lf, layerTargetA Pi pk c1 (P.w - 2) l tr lf =
      layerTargetA Pi pk c2 (P.w - 2) l tr lf := by
    intro l tr lf; cases l with
    | zero => unfold layerTargetA forsRoot forsLeafHash; rw [h.1]
    | succ l => exact terminal_root_factors Pi pk h l _
  unfold signA; dsimp only; congr 1
  · funext i; exact congrFun (congrFun (congrFun h.1 _) _) _
  · funext i; unfold forsLeafHash; rw [h.1]
  · funext l ch; rw [← hlt]
    exact terminal_val_factors Pi pk h l _ _ ch _ (Nat.le_refl _)
  · funext l; congr 1; funext lf; unfold wotsPkA; dsimp only; rw [← hlt]; congr 1; funext ch
    exact terminal_val_factors Pi pk h l _ lf ch (P.w - 1) (Nat.le_sub_one_of_lt (Pi.ac.cut_lt _ ch))

end SlincsVNext.UD
open SlincsVNext.UD
#print axioms hybridAnchorVal_zero
#print axioms htRootA_zero
#print axioms wotsCutHitA_zero
#print axioms step_val_congr
#print axioms step_htRoot_congr
#print axioms step_sign_and_hit_congr
#print axioms ud_noninterference_val
#print axioms ud_noninterference_root
#print axioms ud_noninterference_sign_and_hit
#print axioms terminal_owf_witness
#print axioms terminal_val_factors
#print axioms terminal_root_factors
#print axioms terminal_sign_factors
