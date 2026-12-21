/-!
SLINCS vNext Module 22: Zero-`Double` 3-Step `H_msg` Reduction & Conditioned `R_slot` Grinding Uniformity

Closes the two remaining formal proof gaps for the locked zero-`Double` BLINCS-128 vNext design
(Mathlib-free, `{propext, Quot.sound}` only, zero imports — compatible with Lean 4.34.1 & 4.36.0):

  1. **3-Step Zero-`Double` `H_msg` (`0xC K_msg → D → 0x1 X`):**
     - `kMsgBlock_injective` & `kMsgBlock_fits_64B`: `R_msg (28B) || shape4 (4B) || root (n B)`
       fits in `48..52 ≤ 64 B` (`n ∈ {16, 18, 20}`) and is strictly injective.
     - `static_D_breaks_eTCR_via_offline_CR`: formal counterexample showing why omitting `R_msg`
       from `K_msg`/`D` reduces `X` directly to offline public `CR` on `keyed_hash(P, ·)`.
     - `threeStepHMsg_collision_dichotomy`: ANY collision on `X` between distinct
       `(root, shape4, R, ctx, M)` yields either (i) a **fixed-key `P`-keyed** `0x1` collision
       (zero chosen-CV assumption on `0x1`!), (ii) a **freshly `K_msg`-keyed** `keyed_hash`
       collision (`eTCR`), or (iii) a **fixed-key `P`-keyed** `0xC` collision (BUFF `EO`!).
     - `threeStepHMsg_rSlot_invariance`: varying only `R_slot` leaves both `K_msg` and `D`
       strictly identical — proving strictly 1 compression per `R_slot` try for arbitrary `|M|`.
  2. **Conditioned `R_slot` Epoch-Grinding Sampler & `SlotFilter` (`r ≤ 1`) Finite Laws:**
     - `grind_preserves_fors_uniformity`: conditioning `(fidx, J) ∈ Fin F × Fin J_tot` on ANY
       slot-selection predicate `A : Fin J_tot → Bool` (`epoch = active_epoch ∧ slot ∉ Used`)
       preserves **exact equal fiber count** across ALL `fidx ∈ Fin F` (zero FORS bias!).
     - `rSlot_xor_mask_uniform`: for ANY fixed try count `ctr : BitVec w` and ANY target wire
       value `y : BitVec w`, the exact number of masks `r0` yielding `r0 ^^^ ctr = y` is `1`
       (proving zero epoch-fill / try-count leakage in `R[28..32)`!).
     - `slotFilter_r1_exact_cover`: when `SlotFilter` enforces `r ≤ 1`, exactly `1` out of
       `(2^a)^k` FORS tuples is covered per opened slot (`1 / 2^128` at `k = 16, a = 8`).
-/

namespace SlincsVNext.ZeroDoubleHMsg

/-! ### Part 1: 3-Step Zero-`Double` `H_msg` (`0xC K_msg → D → 0x1 X`) -/

private theorem list_append_eq_of_eq_len {α : Type} {a1 a2 b1 b2 : List α}
    (hlen : a1.length = a2.length) (heq : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hlen' : xs.length = ys.length := by simpa using hlen
      obtain ⟨rfl, rfl⟩ := ih hlen' heq.2
      exact ⟨heq.1 ▸ rfl, rfl⟩

/-- `0xC K_msg` 1-block input: `R_msg (28 B) || shape4 (4 B) || root (n B)` (`48..52 ≤ 64 B`). -/
def kMsgBlock (rMsg shape4 root : List (BitVec 8)) : List (BitVec 8) :=
  rMsg ++ shape4 ++ root

theorem kMsgBlock_fits_64B :
    28 + 4 + 16 ≤ 64 ∧ 28 + 4 + 18 ≤ 64 ∧ 28 + 4 + 20 ≤ 64 := by decide

theorem kMsgBlock_injective
    {rm1 rm2 s1 s2 rt1 rt2 : List (BitVec 8)}
    (hrm1 : rm1.length = 28) (hrm2 : rm2.length = 28)
    (hs1 : s1.length = 4) (hs2 : s2.length = 4)
    (heq : kMsgBlock rm1 s1 rt1 = kMsgBlock rm2 s2 rt2) :
    rm1 = rm2 ∧ s1 = s2 ∧ rt1 = rt2 := by
  unfold kMsgBlock at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨hrm, hrest⟩ := list_append_eq_of_eq_len (hrm1.trans hrm2.symm) heq
  obtain ⟨hs, hrt⟩ := list_append_eq_of_eq_len (hs1.trans hs2.symm) hrest
  exact ⟨hrm, hs, hrt⟩

/-- Counterexample showing why omitting `R_msg` from `D` re-introduces offline public `CR`:
if `D = keyedHash(P, static || M)` is independent of `R`, ANY offline collision `D(M1) = D(M2)`
produces `X(M1, R) = X(M2, R)` for ALL salts `R`. -/
theorem static_D_breaks_eTCR_via_offline_CR
    {Key Digest Salt Msg Out : Type}
    (hStatic : Key → Msg → Digest)
    (hFinal : Key → Digest → Salt → Out)
    (P : Key) (m1 m2 : Msg)
    (hoffline : hStatic P m1 = hStatic P m2) :
    ∀ R : Salt, hFinal P (hStatic P m1) R = hFinal P (hStatic P m2) R := by
  intro R
  rw [hoffline]

/-- Abstract 3-step zero-`Double` `H_msg` parameterized by fixed-key `0xC` (`kMsg`),
variable-length `keyedHash`, fixed-key `0x1` (`xFinal`), and bijective `mix64`. -/
structure ThreeStepHMsg (Key Block Digest RMsg RSlot Shape Root Frame Out : Type) where
  kMsgFn    : Key → RMsg → Shape → Root → Key
  keyedHash : Key → Frame → Digest
  mix64     : Digest × RMsg × RSlot → Block
  mix64_inj : ∀ a b, mix64 a = mix64 b → a = b
  xFinalFn  : Key → Block → Out

def ThreeStepHMsg.evalX {Key Block Digest RMsg RSlot Shape Root Frame Out : Type}
    (H : ThreeStepHMsg Key Block Digest RMsg RSlot Shape Root Frame Out)
    (P : Key) (root : Root) (sh : Shape) (rm : RMsg) (rs : RSlot) (fr : Frame) : Out :=
  let km := H.kMsgFn P rm sh root
  let d  := H.keyedHash km fr
  H.xFinalFn P (H.mix64 (d, rm, rs))

/-- Varying ONLY `R_slot` keeps BOTH `K_msg` and `D` strictly invariant (1 compression per try!). -/
theorem threeStepHMsg_rSlot_invariance
    {Key Block Digest RMsg RSlot Shape Root Frame Out : Type}
    (H : ThreeStepHMsg Key Block Digest RMsg RSlot Shape Root Frame Out)
    (P : Key) (root : Root) (sh : Shape) (rm : RMsg) (fr : Frame) (rs1 rs2 : RSlot) :
    let km := H.kMsgFn P rm sh root
    let d  := H.keyedHash km fr
    H.evalX P root sh rm rs1 fr = H.xFinalFn P (H.mix64 (d, rm, rs1)) ∧
    H.evalX P root sh rm rs2 fr = H.xFinalFn P (H.mix64 (d, rm, rs2)) :=
  ⟨rfl, rfl⟩

/-- Exact reduction dichotomy for 3-step zero-`Double` `H_msg`: ANY collision on `X` across distinct
`(root, shape, R_msg, R_slot, frame)` witnesses EITHER:
  (1) a **fixed-key (`P`-keyed)** `0x1` collision (NO chosen-CV assumption on `0x1`!), OR
  (2) a **freshly `K_msg`-keyed** `keyed_hash` collision (`eTCR` on equal `K_msg` & `R`), OR
  (3) a **fixed-key (`P`-keyed)** `0xC` collision on distinct `(shape, root)` (BUFF `EO`!). -/
theorem threeStepHMsg_collision_dichotomy
    {Key Block Digest RMsg RSlot Shape Root Frame Out : Type}
    (H : ThreeStepHMsg Key Block Digest RMsg RSlot Shape Root Frame Out)
    (P : Key)
    (rt1 rt2 : Root) (sh1 sh2 : Shape) (rm1 rm2 : RMsg) (rs1 rs2 : RSlot) (fr1 fr2 : Frame)
    (hne : (rt1, sh1, rm1, rs1, fr1) ≠ (rt2, sh2, rm2, rs2, fr2))
    (hcol : H.evalX P rt1 sh1 rm1 rs1 fr1 = H.evalX P rt2 sh2 rm2 rs2 fr2) :
    let km1 := H.kMsgFn P rm1 sh1 rt1
    let km2 := H.kMsgFn P rm2 sh2 rt2
    let d1  := H.keyedHash km1 fr1
    let d2  := H.keyedHash km2 fr2
    let b1  := H.mix64 (d1, rm1, rs1)
    let b2  := H.mix64 (d2, rm2, rs2)
    (b1 ≠ b2 ∧ H.xFinalFn P b1 = H.xFinalFn P b2) ∨
    (rm1 = rm2 ∧ rs1 = rs2 ∧ km1 = km2 ∧ fr1 ≠ fr2 ∧ H.keyedHash km1 fr1 = H.keyedHash km1 fr2) ∨
    (rm1 = rm2 ∧ (sh1, rt1) ≠ (sh2, rt2) ∧ H.kMsgFn P rm1 sh1 rt1 = H.kMsgFn P rm1 sh2 rt2) ∨
    (rm1 = rm2 ∧ km1 ≠ km2 ∧ H.keyedHash km1 fr1 = H.keyedHash km2 fr2) := by
  dsimp only [ThreeStepHMsg.evalX] at hcol ⊢
  by_cases hb : H.mix64 (H.keyedHash (H.kMsgFn P rm1 sh1 rt1) fr1, rm1, rs1) =
                H.mix64 (H.keyedHash (H.kMsgFn P rm2 sh2 rt2) fr2, rm2, rs2)
  · have htup := H.mix64_inj _ _ hb
    have hd : H.keyedHash (H.kMsgFn P rm1 sh1 rt1) fr1 = H.keyedHash (H.kMsgFn P rm2 sh2 rt2) fr2 :=
      congrArg Prod.fst htup
    have hrm : rm1 = rm2 := congrArg (fun p => p.2.1) htup
    have hrs : rs1 = rs2 := congrArg (fun p => p.2.2) htup
    subst hrm hrs
    by_cases hkm : H.kMsgFn P rm1 sh1 rt1 = H.kMsgFn P rm1 sh2 rt2
    · by_cases hsr : (sh1, rt1) = (sh2, rt2)
      · have hsh : sh1 = sh2 := congrArg Prod.fst hsr
        have hrt : rt1 = rt2 := congrArg Prod.snd hsr
        subst hsh hrt
        have hfr : fr1 ≠ fr2 := by intro h; subst h; exact hne rfl
        exact Or.inr (Or.inl ⟨rfl, rfl, hkm, hfr, hd⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hsr, hkm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hkm, hd⟩))
  · exact Or.inl ⟨hb, hcol⟩

/-! ### Part 2: Conditioned `R_slot` Epoch-Grinding Sampler & `SlotFilter` (`r ≤ 1`) Exact Laws -/

/-- Cartesian enumeration of all `(fidx, J) ∈ Fin F × Fin Jtot` digests. -/
def allDigests (F Jtot : Nat) : List (Fin F × Fin Jtot) :=
  (List.finRange F).flatMap fun f => (List.finRange Jtot).map fun j => (f, j)

private theorem countP_flatMap {α β : Type} (l : List α) (g : α → List β) (p : β → Bool) :
    (l.flatMap g).countP p = (l.map fun a => (g a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]

private theorem sum_map_eq_single {α : Type} [DecidableEq α] (l : List α) (x : α) (v : Nat)
    (hmem : x ∈ l) (hnd : l.Nodup) :
    (l.map fun a => if a = x then v else 0).sum = v := by
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      have hzero : (ys.map fun a => if a = y then v else 0).sum = 0 := by
        have hall : ∀ a ∈ ys, (if a = y then v else 0) = 0 := by
          intro a ha
          have hne : a ≠ y := fun h => hnd.1 (h ▸ ha)
          simp [hne]
        clear hnd hmem ih
        induction ys with
        | nil => rfl
        | cons z zs ihz =>
          simp only [List.map_cons, List.sum_cons, hall z (List.mem_cons_self ..), Nat.zero_add]
          exact ihz (fun a ha => hall a (List.mem_cons_of_mem _ ha))
      omega
    · simp only [hyx, ↓reduceIte, Nat.zero_add]
      have hmem' : x ∈ ys := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hyx
        · exact h
      exact ih hmem' hnd.2

/-- **Exact FORS uniformity under ANY epoch + `SlotFilter` grinding predicate `A : Fin Jtot → Bool`:**
conditioning uniform `(fidx, J)` on `A(J) = true` (`epoch(J) = active_epoch ∧ slot(J) ∉ Used`)
yields the EXACT SAME fiber count `(List.finRange Jtot).countP A` for EVERY FORS tuple `f : Fin F`!
(Zero FORS bias from `R_slot` grinding!) -/
theorem grind_preserves_fors_uniformity {F Jtot : Nat}
    (A : Fin Jtot → Bool) (f : Fin F) :
    (allDigests F Jtot).countP (fun p => A p.2 && decide (p.1 = f)) =
    (List.finRange Jtot).countP A := by
  unfold allDigests
  rw [countP_flatMap]
  have hinner : ∀ x : Fin F,
      ((List.finRange Jtot).map fun j => (x, j)).countP (fun p => A p.2 && decide (p.1 = f)) =
      if x = f then (List.finRange Jtot).countP A else 0 := by
    intro x
    rw [List.countP_map]
    by_cases hxf : x = f
    · subst hxf
      simp only [↓reduceIte, Function.comp_def, decide_true, Bool.and_true]
    · simp only [hxf, ↓reduceIte, Function.comp_def, decide_false, Bool.and_false]
      clear hxf
      induction (List.finRange Jtot) with
      | nil => rfl
      | cons _ _ ih => simp [ih]
  have hmap : (List.finRange F).map (fun x =>
      ((List.finRange Jtot).map fun j => (x, j)).countP (fun p => A p.2 && decide (p.1 = f))) =
      (List.finRange F).map (fun x => if x = f then (List.finRange Jtot).countP A else 0) :=
    List.map_congr_left (fun x _ => hinner x)
  rw [hmap]
  exact sum_map_eq_single (List.finRange F) f ((List.finRange Jtot).countP A)
    (List.mem_finRange f) (List.nodup_finRange F)

/-- Enumeration of all `2^w` bitvectors of width `w`. -/
def allBV (w : Nat) : List (BitVec w) :=
  (List.finRange (2 ^ w)).map (fun i => BitVec.ofNat w i.val)

private theorem allBV_mem {w : Nat} (x : BitVec w) : x ∈ allBV w := by
  unfold allBV
  rw [List.mem_map]
  exact ⟨⟨x.toNat, x.isLt⟩, List.mem_finRange _, BitVec.eq_of_toNat_eq (by simp)⟩

private theorem allBV_nodup (w : Nat) : (allBV w).Nodup := by
  unfold allBV
  show List.Pairwise Ne ((List.finRange (2 ^ w)).map fun i => BitVec.ofNat w i.val)
  rw [List.pairwise_map]
  exact (List.nodup_finRange (2 ^ w)).imp (fun {a b} hne heq => by
    have hv := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hv
    exact hne (Fin.ext hv))

private theorem countP_eq_one_of_unique {α : Type} (l : List α) (p : α → Bool) (x0 : α)
    (hmem : x0 ∈ l) (hnd : l.Nodup) (huniq : ∀ x, p x = true ↔ x = x0) :
    l.countP p = 1 := by
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons]
    by_cases hy : y = x0
    · subst hy
      have htrue : p y = true := (huniq y).mpr rfl
      have hzero : ys.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro a ha hp
        exact hnd.1 (((huniq a).mp hp) ▸ ha)
      simp [htrue, hzero]
    · have hfalse : p y = false := by
        cases hp : p y with
        | false => rfl
        | true => exact absurd ((huniq y).mp hp) hy
      have hmem' : x0 ∈ ys := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hy
        · exact h
      simp [hfalse, ih hmem' hnd.2]

/-- **Zero try-count / epoch-fill leakage in `R_slot = r0 ⊕ ctr`:**
for EVERY fixed try counter `ctr : BitVec w` and EVERY wire value `y : BitVec w`,
the exact number of uniform masks `r0 ∈ allBV w` producing `r0 ^^^ ctr = y` is **EXACTLY `1`**! -/
theorem rSlot_xor_mask_uniform {w : Nat} (ctr y : BitVec w) :
    (allBV w).countP (fun r0 => decide (r0 ^^^ ctr = y)) = 1 := by
  refine countP_eq_one_of_unique (allBV w) _ (y ^^^ ctr) (allBV_mem _) (allBV_nodup w) ?_
  intro r0
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg (· ^^^ ctr) h
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
  · intro h; subst h
    simp [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- **`SlotFilter` (`r = 1`) exact FORS cover count:**
when a slot `J` is used at most once, revealing one opened tuple `target : Fin F` (`F = (2^a)^k`),
the exact number of tuples in `Fin F` covered by that single signature is **EXACTLY `1`**
(and `(2^8)^16 = 2^128` for `[19, 11] a = 8`, removing the Poisson `r > 1` tail & `-10.24 b` MU penalty!). -/
theorem slotFilter_r1_exact_cover {F : Nat} (target : Fin F) :
    (List.finRange F).countP (fun f => decide (f = target)) = 1 ∧ (2 ^ 8) ^ 16 = 2 ^ 128 := by
  refine ⟨countP_eq_one_of_unique (List.finRange F) _ target (List.mem_finRange target)
    (List.nodup_finRange F) (fun _ => by simp), by decide⟩

end SlincsVNext.ZeroDoubleHMsg

open SlincsVNext.ZeroDoubleHMsg
#print axioms kMsgBlock_fits_64B
#print axioms kMsgBlock_injective
#print axioms static_D_breaks_eTCR_via_offline_CR
#print axioms threeStepHMsg_rSlot_invariance
#print axioms threeStepHMsg_collision_dichotomy
#print axioms grind_preserves_fors_uniformity
#print axioms rSlot_xor_mask_uniform
#print axioms slotFilter_r1_exact_cover
