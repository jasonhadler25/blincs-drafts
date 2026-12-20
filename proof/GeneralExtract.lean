import GeneralTree
/-!
General d-layer honest-chain (t = 0) top-down forgery exhaustion for
EVERY valid SLINCS vNext profile P (arbitrary heights, k, a, L, w >= 2,
arbitrary antichain, concrete step-indexed TriFold). Every extracted
collision sits at a proven-legal UnifiedTweak.Site P address, fold
collisions bind to the exact honest TriFold trace block of arity 2 or 3,
and unopened FORS leaf collisions land directly in ColAt (leaving ExactHit
= exact secret recovery).
-/
namespace SlincsVNext.Extract
open SlincsVNext.Tweak SlincsVNext.Fold SlincsVNext.General

theorem merkle_diff_col {N : Type} (node : Nat → Nat → N → N → N) (leaf : Nat → N) :
    ∀ (h idx : Nat) (x : N) (auth : List N),
      auth.length = h → idx < 2 ^ h → x ≠ leaf idx →
      merkleEval node 1 idx x auth = merkleBuild node leaf h 0 →
      ∃ lv pos l' r', 1 ≤ lv ∧ lv ≤ h ∧ pos < 2 ^ (h - lv) ∧
        (l', r') ≠ (merkleBuild node leaf (lv - 1) (2 * pos),
                    merkleBuild node leaf (lv - 1) (2 * pos + 1)) ∧
        node lv pos l' r' = merkleBuild node leaf lv pos
  | 0, idx, x, [], _, hidx, hne, heq => by
      have : idx = 0 := by omega
      subst this; exact absurd heq hne
  | h + 1, idx, x, sib :: rest, hlen, hidx, hne, heq => by
      have evShift : ∀ (lv i : Nat) (v : N) (au : List N),
          merkleEval node (lv + 1) i v au = merkleEval (fun l p => node (l + 1) p) lv i v au := by
        intro lv i v au; induction au generalizing lv i v with
        | nil => rfl
        | cons s rs ih => simp only [merkleEval, ih]
      have mbShift : ∀ (k p : Nat),
          merkleBuild (fun lv q => node (lv + 1) q)
                      (fun q => node 1 q (leaf (2 * q)) (leaf (2 * q + 1))) k p =
          merkleBuild node leaf (k + 1) p := by
        intro k; induction k with
        | zero => intro p; rfl
        | succ k ih => intro p; simp only [merkleBuild, ih]
      let par := if idx % 2 = 0 then node 1 (idx / 2) x sib else node 1 (idx / 2) sib x
      let hPar := node 1 (idx / 2) (leaf (2 * (idx / 2))) (leaf (2 * (idx / 2) + 1))
      have hpos : idx / 2 < 2 ^ h := by
        rw [Nat.pow_succ] at hidx; omega
      by_cases hp : par = hPar
      · by_cases he : idx % 2 = 0
        · refine ⟨1, idx / 2, x, sib, Nat.le_refl _, by omega, by simpa using hpos, ?_, ?_⟩
          · intro hpair; apply hne
            have h1 := congrArg Prod.fst hpair
            dsimp only [merkleBuild] at h1
            rwa [show 2 * (idx / 2) = idx by omega] at h1
          · simpa only [par, hPar, he, ↓reduceIte, merkleBuild] using hp
        · refine ⟨1, idx / 2, sib, x, Nat.le_refl _, by omega, by simpa using hpos, ?_, ?_⟩
          · intro hpair; apply hne
            have h2 := congrArg Prod.snd hpair
            dsimp only [merkleBuild] at h2
            rwa [show 2 * (idx / 2) + 1 = idx by omega] at h2
          · simpa only [par, hPar, he, ↓reduceIte, merkleBuild] using hp
      · have heq' : merkleEval (fun l p => node (l + 1) p) 1 (idx / 2) par rest =
            merkleBuild (fun l p => node (l + 1) p)
                        (fun q => node 1 q (leaf (2 * q)) (leaf (2 * q + 1))) h 0 := by
          rw [← evShift, mbShift]; exact heq
        have hlen' : rest.length = h := by simp only [List.length_cons] at hlen; omega
        obtain ⟨lv, pos, l', r', h1, h2, hpos', hdiff, hcol⟩ :=
          merkle_diff_col (fun l p => node (l + 1) p)
            (fun q => node 1 q (leaf (2 * q)) (leaf (2 * q + 1)))
            h (idx / 2) par rest hlen' hpos hp heq'
        refine ⟨lv + 1, pos, l', r', by omega, by omega, by simpa [show h + 1 - (lv + 1) = h - lv by omega] using hpos', ?_, ?_⟩
        · have e1 := mbShift (lv - 1) (2 * pos)
          have e2 := mbShift (lv - 1) (2 * pos + 1)
          rw [show lv - 1 + 1 = lv by omega] at e1 e2
          simpa only [Nat.add_sub_cancel, ← e1, ← e2] using hdiff
        · rw [← mbShift lv pos]; exact hcol

theorem chain_diff_col {N : Type} (step : Nat → N → N) :
    ∀ (s steps : Nat) (y x : N),
      y ≠ x → chainIter step s steps y = chainIter step s steps x →
      ∃ j u, j < steps ∧ u ≠ chainIter step s j x ∧
        step (s + j) u = step (s + j) (chainIter step s j x)
  | _, 0, _, _, hne, heq => absurd heq hne
  | s, n + 1, y, x, hne, heq => by
      by_cases h1 : step s y = step s x
      · exact ⟨0, y, Nat.succ_pos _, hne, by simpa [chainIter] using h1⟩
      · obtain ⟨j, u, hj, hu, hcol⟩ := chain_diff_col step (s + 1) n (step s y) (step s x) h1 heq
        refine ⟨j + 1, u, by omega, hu, ?_⟩
        simpa [chainIter, show s + (j + 1) = s + 1 + j by omega] using hcol

variable {P : Profile} {N Seed Msg Rand : Type} (Pi : Prim P N Seed Msg Rand) (pk : Seed)

/-- Site-indexed honest-target single-compression collision across all
public-tree sites (`0x5..0x7, 0x9..0xB`). Indexed BY the exact colliding
`Site P` so legality is non-vacuous and TriFold collisions carry their
exact step index `st < m / 2`. -/
inductive ColAt (c : Coins P N) : Site P → Prop where
  | forsLeaf (J : Nat) (i : Fin P.k) (idx : Nat) (x' : N)
      (hJ : J < 2 ^ P.H) (hidx : idx < 2 ^ P.a)
      (hne : x' ≠ c.forsSk J i idx)
      (heq : Pi.forsLeaf pk J i idx x' = forsLeafHash Pi pk c J i idx) :
      ColAt c (.forsLeaf J i.val idx)
  | forsNode (J : Nat) (i : Fin P.k) (lv pos : Nat) (l' r' : N)
      (hJ : J < 2 ^ P.H) (h1 : 1 ≤ lv) (h2 : lv ≤ P.a) (hp : pos < 2 ^ (P.a - lv))
      (hne : (l', r') ≠ (merkleBuild (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i) (lv - 1) (2 * pos),
                         merkleBuild (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i) (lv - 1) (2 * pos + 1)))
      (heq : Pi.forsNode pk J i lv pos l' r' = merkleBuild (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i) lv pos) :
      ColAt c (.forsNode J i.val lv pos)
  | forsFold (J st : Nat) (g' g : List N)
      (hJ : J < 2 ^ P.H) (hst : st < P.k / 2)
      (htr : triTrace (Pi.forsFoldComp pk J) 0
        ((List.finRange P.k).map fun i => merkleBuild (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i) P.a 0)
        st = some g)
      (har : g.length = 2 ∨ g.length = 3) (hgl : g'.length = g.length)
      (hne : g' ≠ g) (heq : Pi.forsFoldComp pk J st g' = Pi.forsFoldComp pk J st g) :
      ColAt c (.forsFold J st)
  | wotsStep (l tr lf : Nat) (ch : Fin P.L) (s : Nat) (u : N)
      (hl : l < P.d) (htr : tr < P.nTrees l) (hlf : lf < 2 ^ P.layerH l)
      (hcut : Pi.ac.cut (layerTarget Pi pk c 0 l tr lf) ch ≤ s) (hs : s < P.w - 1)
      (hne : u ≠ hybridVal Pi pk c l tr lf ch 0 (Pi.ac.cut (layerTarget Pi pk c 0 l tr lf) ch) s)
      (heq : Pi.wotsStep pk l tr lf ch s u =
             Pi.wotsStep pk l tr lf ch s
               (hybridVal Pi pk c l tr lf ch 0 (Pi.ac.cut (layerTarget Pi pk c 0 l tr lf) ch) s)) :
      ColAt c (.wotsStep l tr lf ch.val s)
  | wotsFold (l tr lf st : Nat) (g' g : List N)
      (hl : l < P.d) (htr : tr < P.nTrees l) (hlf : lf < 2 ^ P.layerH l)
      (hst : st < P.L / 2)
      (htrace : triTrace (Pi.wotsFoldComp pk l tr lf) 0
        ((List.finRange P.L).map fun ch =>
          hybridVal Pi pk c l tr lf ch 0 (Pi.ac.cut (layerTarget Pi pk c 0 l tr lf) ch) (P.w - 1))
        st = some g)
      (har : g.length = 2 ∨ g.length = 3) (hgl : g'.length = g.length)
      (hne : g' ≠ g) (heq : Pi.wotsFoldComp pk l tr lf st g' = Pi.wotsFoldComp pk l tr lf st g) :
      ColAt c (.wotsFold l tr lf st)
  | htNode (l tr lv pos : Nat) (l' r' : N)
      (hl : l < P.d) (htr : tr < P.nTrees l) (h1 : 1 ≤ lv) (h2 : lv ≤ P.layerH l)
      (hp : pos < 2 ^ (P.layerH l - lv))
      (hne : (l', r') ≠ (merkleBuild (Pi.htNode pk l tr) (wotsPkAt Pi pk c 0 l tr) (lv - 1) (2 * pos),
                         merkleBuild (Pi.htNode pk l tr) (wotsPkAt Pi pk c 0 l tr) (lv - 1) (2 * pos + 1)))
      (heq : Pi.htNode pk l tr lv pos l' r' = merkleBuild (Pi.htNode pk l tr) (wotsPkAt Pi pk c 0 l tr) lv pos) :
      ColAt c (.htNode l tr lv pos)

/-- Non-vacuous legality: every `ColAt` collision occurs at ITS OWN legal `Site P`. -/
theorem ColAt.legal (hP : P.Valid) {c : Coins P N} {site : Site P} (h : ColAt Pi pk c site) :
    site.Legal := by
  obtain ⟨_,_,_,_,_,hk,_,_,_,hL,_,_,_⟩ := hP
  cases h with
  | forsLeaf J i idx _ hJ hidx _ _ => exact ⟨hJ, i.isLt, hidx⟩
  | forsNode J i lv pos _ _ hJ h1 h2 hp _ _ => exact ⟨hJ, i.isLt, h1, h2, hp⟩
  | forsFold J st _ _ hJ hst _ _ _ _ _ => exact ⟨hJ, by omega⟩
  | wotsStep l tr lf ch s _ hl htr hlf _ hs _ _ => exact ⟨hl, htr, hlf, ch.isLt, hs⟩
  | wotsFold l tr lf st _ _ hl htr hlf hst _ _ _ _ _ => exact ⟨hl, htr, hlf, by omega⟩
  | htNode l tr lv pos _ _ hl htr h1 h2 hp _ _ => exact ⟨hl, htr, h1, h2, hp⟩

/-- EUF-CMA freshness: forged message `m` was never queried to the signing oracle. -/
def FreshQuery (qs : List (Rand × Msg)) (m : Msg) : Prop :=
  ∀ q ∈ qs, q.2 ≠ m

/-- Earlier-cut WOTS preimage win at hybrid depth `t` (single score across all `d` layers). -/
def WotsCutHit (c : Coins P N) (t : Nat) (J : Nat) (fidx : Fin P.k → Nat) (s : Sig P N Rand) : Prop :=
  ∃ l, l < P.d ∧ ∃ ch : Fin P.L,
    let tr := htTree P J l
    let lf := htLeaf P J l
    let df := Pi.ac.cut (verifyUp Pi pk J fidx s l) ch
    let dc := Pi.ac.cut (layerTarget Pi pk c t l tr lf) ch
    df < dc ∧
      chainIter (Pi.wotsStep pk l tr lf ch) df (dc - df) (s.wotsSig l ch) =
        hybridVal Pi pk c l tr lf ch t dc dc

/-- Whether FORS leaf `(J, i, idx)` was opened by any recorded signing query `(r, m)`. -/
def leafOpened (qs : List (Rand × Msg)) (J : Nat) (i : Fin P.k) (idx : Nat) : Prop :=
  ∃ q ∈ qs, (Pi.hMsg pk q.1 q.2).1 = J ∧ (Pi.hMsg pk q.1 q.2).2 i = idx

/-- Exact recovery `E` of an actual unopened FORS leaf secret. -/
def ExactHit (c : Coins P N) (qs : List (Rand × Msg)) (J : Nat) (fidx : Fin P.k → Nat)
    (s : Sig P N Rand) : Prop :=
  ∃ i : Fin P.k, ¬ leafOpened Pi pk qs J i (fidx i) ∧ s.forsSk i = c.forsSk J i (fidx i)

/-- Fresh ITSR win: `m` is fresh (not a replay) yet all `k` forged FORS leaves were already opened. -/
def FreshItsrWin (qs : List (Rand × Msg)) (m : Msg) (J : Nat) (fidx : Fin P.k → Nat) : Prop :=
  FreshQuery qs m ∧ ∀ i : Fin P.k, leafOpened Pi pk qs J i (fidx i)

private theorem map_finRange_ne {m : Nat} {α : Type} {f g : Fin m → α} (hne : f ≠ g) :
    (List.finRange m).map f ≠ (List.finRange m).map g := by
  intro h; apply hne; funext i
  have e := congrArg (fun l => l[i.val]?) h
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at e
  simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq] at e
  exact e

/-- At hybrid depth `t = 0`, `hybridVal` always starts at step 0, independent of `dc`. -/
theorem hybridVal_zero (c : Coins P N) (l tr lf : Nat) (ch : Fin P.L) (dc s : Nat) :
    hybridVal Pi pk c l tr lf ch 0 dc s =
      chainIter (Pi.wotsStep pk l tr lf ch) 0 s (c.wotsRow 0 l tr lf ch) := by
  unfold hybridVal
  have hst : (if 0 < dc then 0 else dc) = 0 := by split <;> omega
  simp only [hst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]

/-- General `d`-layer honest-chain (`t = 0`) pointwise exhaustion theorem. -/
theorem general_early_exhaustion (hP : P.Valid) (c : Coins P N) (qs : List (Rand × Msg))
    (m : Msg) (s : Sig P N Rand)
    (hfresh : FreshQuery qs m)
    (hver : verify Pi pk (htRoot Pi pk c 0 (P.d - 1) 0) m s) :
    let (J, fidx) := Pi.hMsg pk s.rand m
    (∃ site : Site P, site.Legal ∧ ColAt Pi pk c site) ∨
      WotsCutHit Pi pk c 0 J fidx s ∨
      ExactHit Pi pk c qs J fidx s ∨ FreshItsrWin Pi pk qs m J fidx := by
  obtain ⟨hwf, hver_eq⟩ := hver
  let J := (Pi.hMsg pk s.rand m).1
  let fidx := (Pi.hMsg pk s.rand m).2
  have hJ : J < 2 ^ P.H := Pi.hMsg_J pk s.rand m
  dsimp only [J, fidx]
  have wrapCol : ∀ {site : Site P}, ColAt Pi pk c site → ∃ st : Site P, st.Legal ∧ ColAt Pi pk c st :=
    fun h => ⟨_, h.legal Pi pk hP, h⟩
  -- Downward layer induction: from `verifyUp ... n = honest(n)` down to `verifyFors = forsRoot`.
  have down : ∀ n, n ≤ P.d →
      verifyUp Pi pk J fidx s n =
        (if n = 0 then forsRoot Pi pk c J else htRoot Pi pk c 0 (n - 1) (htTree P J (n - 1))) →
      (∃ site : Site P, site.Legal ∧ ColAt Pi pk c site) ∨
        WotsCutHit Pi pk c 0 J fidx s ∨ verifyFors Pi pk J fidx s = forsRoot Pi pk c J := by
    intro n; induction n with
    | zero => intro _ heq; exact Or.inr (Or.inr heq)
    | succ n ih =>
      intro hn heq
      have hlt : n < P.d := by omega
      simp only [verifyUp, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at heq
      let tr := htTree P J n
      let lf := htLeaf P J n
      have htr : tr < P.nTrees n := htTree_lt P J n hJ
      have hlf : lf < 2 ^ P.layerH n := htLeaf_lt P J n
      have hHonEq : layerTarget Pi pk c 0 n tr lf =
          (if n = 0 then forsRoot Pi pk c J else htRoot Pi pk c 0 (n - 1) (htTree P J (n - 1))) := by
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
      by_cases hmsg : verifyUp Pi pk J fidx s n = layerTarget Pi pk c 0 n tr lf
      · exact ih (by omega) (hmsg.trans hHonEq)
      · -- Layer `n` signed message differs from honest `layerTarget`, yet root matches!
        unfold verifyLayer at heq; dsimp only at heq
        rw [htRoot_eq] at heq
        let wpkForg := Pi.wotsFold pk n tr lf fun ch =>
          let d := Pi.ac.cut (verifyUp Pi pk J fidx s n) ch
          chainIter (Pi.wotsStep pk n tr lf ch) d (P.w - 1 - d) (s.wotsSig n ch)
        by_cases hwpk : wpkForg = wotsPkAt Pi pk c 0 n tr lf
        · -- WOTS public keys match; compare tip vectors passed to `wotsFold`.
          let tipsForg : Fin P.L → N := fun ch =>
            let d := Pi.ac.cut (verifyUp Pi pk J fidx s n) ch
            chainIter (Pi.wotsStep pk n tr lf ch) d (P.w - 1 - d) (s.wotsSig n ch)
          let tipsHon : Fin P.L → N := fun ch =>
            hybridVal Pi pk c n tr lf ch 0 (Pi.ac.cut (layerTarget Pi pk c 0 n tr lf) ch) (P.w - 1)
          by_cases htips : tipsForg = tipsHon
          · -- Tip vectors match on every chain; antichain gives `df < dc`.
            obtain ⟨ch, hlt_cut⟩ := Pi.ac.antichain _ _ (Ne.symm hmsg)
            set_option linter.unusedVariables false in
            have htip_ch : tipsForg ch = tipsHon ch := congrFun htips ch
            let df := Pi.ac.cut (verifyUp Pi pk J fidx s n) ch
            let dc := Pi.ac.cut (layerTarget Pi pk c 0 n tr lf) ch
            have hdc : dc < P.w := Pi.ac.cut_lt _ ch
            have hsplit : tipsForg ch =
                chainIter (Pi.wotsStep pk n tr lf ch) dc (P.w - 1 - dc)
                  (chainIter (Pi.wotsStep pk n tr lf ch) df (dc - df) (s.wotsSig n ch)) := by
              dsimp only [tipsForg, df]
              have ha := chainIter_add (Pi.wotsStep pk n tr lf ch) df (dc - df) (P.w - 1 - dc) (s.wotsSig n ch)
              rw [show dc - df + (P.w - 1 - dc) = P.w - 1 - df by omega,
                  show df + (dc - df) = dc by omega] at ha
              exact ha
            have hhon : tipsHon ch =
                chainIter (Pi.wotsStep pk n tr lf ch) dc (P.w - 1 - dc)
                  (hybridVal Pi pk c n tr lf ch 0 dc dc) := by
              dsimp only [tipsHon, dc]
              rw [hybridVal_zero, hybridVal_zero]
              have ha := chainIter_add (Pi.wotsStep pk n tr lf ch) 0 dc (P.w - 1 - dc) (c.wotsRow 0 n tr lf ch)
              rw [show dc + (P.w - 1 - dc) = P.w - 1 by omega, Nat.zero_add] at ha
              exact ha
            let reached := chainIter (Pi.wotsStep pk n tr lf ch) df (dc - df) (s.wotsSig n ch)
            let honCut := hybridVal Pi pk c n tr lf ch 0 dc dc
            by_cases hcutEq : reached = honCut
            · exact Or.inr (Or.inl ⟨n, hlt, ch, hlt_cut, hcutEq⟩)
            · have hchainEq : chainIter (Pi.wotsStep pk n tr lf ch) dc (P.w - 1 - dc) reached =
                  chainIter (Pi.wotsStep pk n tr lf ch) dc (P.w - 1 - dc) honCut := by
                rw [← hsplit, ← hhon]; exact htip_ch
              obtain ⟨j, u, hj, hne_u, hcol_u⟩ :=
                chain_diff_col (Pi.wotsStep pk n tr lf ch) dc (P.w - 1 - dc) reached honCut hcutEq hchainEq
              have hval_j : chainIter (Pi.wotsStep pk n tr lf ch) dc j honCut =
                  hybridVal Pi pk c n tr lf ch 0 dc (dc + j) := by
                dsimp only [honCut]
                rw [hybridVal_zero, hybridVal_zero]
                have ha := chainIter_add (Pi.wotsStep pk n tr lf ch) 0 dc j (c.wotsRow 0 n tr lf ch)
                rw [Nat.zero_add] at ha; exact ha.symm
              rw [hval_j] at hne_u hcol_u
              exact Or.inl (wrapCol (.wotsStep n tr lf ch (dc + j) u hlt htr hlf (by omega) (by omega) hne_u hcol_u))
          · obtain ⟨st, g', g, _, hst, htrace, har, hgl, hdiff, hcol⟩ :=
              triFold_diff_col Pi.defVal (Pi.wotsFoldComp pk n tr lf) 0
                ((List.finRange P.L).map tipsForg) ((List.finRange P.L).map tipsHon)
                (by simp) (map_finRange_ne htips) hwpk
            simp only [List.length_map, List.length_finRange, Nat.zero_add] at hst
            exact Or.inl (wrapCol (.wotsFold n tr lf st g' g hlt htr hlf hst htrace har hgl hdiff hcol))
        · obtain ⟨lv, pos, l', r', h1, h2, hp, hdiff, hcol⟩ :=
            merkle_diff_col (Pi.htNode pk n tr) (wotsPkAt Pi pk c 0 n tr)
              (P.layerH n) lf wpkForg (s.htAuth n) (hwf.2 n hlt) hlf hwpk heq
          exact Or.inl (wrapCol (.htNode n tr lv pos l' r' hlt htr h1 h2 hp hdiff hcol))
  have hd : 1 ≤ P.d := hP.1
  have htop : verifyUp Pi pk J fidx s P.d =
      (if P.d = 0 then forsRoot Pi pk c J else htRoot Pi pk c 0 (P.d - 1) (htTree P J (P.d - 1))) := by
    simp only [show ¬ P.d = 0 by omega, ↓reduceIte, htTree_top_zero P J hd hJ]
    exact hver_eq
  rcases down P.d (Nat.le_refl _) htop with hcol | hwots | hfors
  · exact Or.inl hcol
  · exact Or.inr (Or.inl hwots)
  · -- `verifyFors = forsRoot`: peel `forsFold`, `forsNode`, and `forsLeaf` (opened OR unopened).
    let rootsForg : Fin P.k → N := fun i =>
      merkleEval (Pi.forsNode pk J i) 1 (fidx i) (Pi.forsLeaf pk J i (fidx i) (s.forsSk i)) (s.forsAuth i)
    let rootsHon : Fin P.k → N := fun i =>
      merkleBuild (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i) P.a 0
    by_cases hroots : rootsForg = rootsHon
    · by_cases hleaves : ∀ i : Fin P.k,
          Pi.forsLeaf pk J i (fidx i) (s.forsSk i) = forsLeafHash Pi pk c J i (fidx i)
      · by_cases halls : ∀ i : Fin P.k, leafOpened Pi pk qs J i (fidx i)
        · exact Or.inr (Or.inr (Or.inr ⟨hfresh, halls⟩))
        · have hex : ∃ i : Fin P.k, ¬ leafOpened Pi pk qs J i (fidx i) := by
            apply Classical.byContradiction; intro hno
            exact halls fun i => Classical.byContradiction fun hn => hno ⟨i, hn⟩
          obtain ⟨i, hunopen⟩ := hex
          by_cases hsk : s.forsSk i = c.forsSk J i (fidx i)
          · exact Or.inr (Or.inr (Or.inl ⟨i, hunopen, hsk⟩))
          · exact Or.inl (wrapCol (.forsLeaf J i (fidx i) (s.forsSk i) hJ (Pi.hMsg_idx pk s.rand m i) hsk (hleaves i)))
      · have hex : ∃ i : Fin P.k,
            Pi.forsLeaf pk J i (fidx i) (s.forsSk i) ≠ forsLeafHash Pi pk c J i (fidx i) := by
          apply Classical.byContradiction; intro hno
          exact hleaves fun i => Classical.byContradiction fun hn => hno ⟨i, hn⟩
        obtain ⟨i, hne_leaf⟩ := hex
        obtain ⟨lv, pos, l', r', h1, h2, hp, hdiff, hcol⟩ :=
          merkle_diff_col (Pi.forsNode pk J i) (forsLeafHash Pi pk c J i)
            P.a (fidx i) (Pi.forsLeaf pk J i (fidx i) (s.forsSk i)) (s.forsAuth i)
            (hwf.1 i) (Pi.hMsg_idx pk s.rand m i) hne_leaf (congrFun hroots i)
        exact Or.inl (wrapCol (.forsNode J i lv pos l' r' hJ h1 h2 hp hdiff hcol))
    · obtain ⟨st, g', g, _, hst, htrace, har, hgl, hdiff, hcol⟩ :=
        triFold_diff_col Pi.defVal (Pi.forsFoldComp pk J) 0
          ((List.finRange P.k).map rootsForg) ((List.finRange P.k).map rootsHon)
          (by simp) (map_finRange_ne hroots) hfors
      simp only [List.length_map, List.length_finRange, Nat.zero_add] at hst
      exact Or.inl (wrapCol (.forsFold J st g' g hJ hst htrace har hgl hdiff hcol))

end SlincsVNext.Extract
open SlincsVNext.Extract
#print axioms merkle_diff_col
#print axioms chain_diff_col
#print axioms ColAt.legal
#print axioms general_early_exhaustion
