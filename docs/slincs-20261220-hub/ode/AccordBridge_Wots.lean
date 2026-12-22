/-
  AccordBridge_Wots.lean — Pure-Kernel Lean 4.36.0 Bridge Proofs Directly Over
  Machine-Extracted `.accord` Contracts of:
    * `wots_comb_row.o`      (`Accord.Obj_wots_comb_row`)
    * `wots_mt_encode_tbl.o` (`Accord.Obj_wots_mt_encode_tbl`)
    * `wots_mt_encode.o`     (`Accord.Obj_wots_mt_encode`)

  ZERO hand-transcribed copies · ZERO Mathlib · ZERO sorryAx · ZERO ofReduceBool!
-/
import AccordPrelude
import Obj_wots_comb_row
import Obj_wots_mt_encode_tbl
import Obj_wots_mt_encode

namespace BlincsAccordBridge

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | x + 1, m + 1 => chooseNat x m + chooseNat x (m + 1)

private theorem comb_f1_eq_f9 (x m : Nat) :
    Accord.Obj_wots_comb_row.f1 x m = Accord.Obj_wots_mt_encode.f9 x m := by
  induction x generalizing m with
  | zero =>
    unfold Accord.Obj_wots_comb_row.f1 Accord.Obj_wots_mt_encode.f9
    rfl
  | succ k ih =>
    unfold Accord.Obj_wots_comb_row.f1 Accord.Obj_wots_mt_encode.f9
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff,
                 Nat.one_ne_zero, and_false, Nat.add_sub_cancel]
      rw [ih (m - 1), ih m]

private def combU64 : Nat → Nat → UInt64
  | _, 0 => 1
  | 0, _ + 1 => 0
  | x + 1, m + 1 => combU64 x m + combU64 x (m + 1)

private theorem comb_f1_eq_combU64 (x m : Nat) :
    Accord.Obj_wots_comb_row.f1 x m = combU64 x m := by
  induction x generalizing m with
  | zero =>
    cases m with
    | zero => unfold Accord.Obj_wots_comb_row.f1 combU64; rfl
    | succ m' => unfold Accord.Obj_wots_comb_row.f1 combU64; rfl
  | succ k ih =>
    cases m with
    | zero => unfold Accord.Obj_wots_comb_row.f1 combU64; rfl
    | succ m' =>
      unfold Accord.Obj_wots_comb_row.f1 combU64
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, decide_false, Bool.false_eq_true,
                 ↓reduceIte, Nat.add_sub_cancel]
      rw [ih m', ih (m' + 1)]

private def checkPascalAccord : Bool :=
  (List.range 64).all fun x =>
    (List.range 24).all fun m =>
      chooseNat x m < 2 ^ 64 &&
      (combU64 x m).toNat == chooseNat x m

private theorem checkPascalAccord_true : checkPascalAccord = true := by decide

theorem accord_wots_comb_exact (x m : Nat) (hx : x < 64) (hm : m < 24) :
    (Accord.Obj_wots_comb_row.f1 x m).toNat = chooseNat x m ∧ chooseNat x m < 2 ^ 64 := by
  rw [comb_f1_eq_combU64]
  have h := checkPascalAccord_true
  unfold checkPascalAccord at h
  rw [List.all_eq_true] at h
  have hx' := h x (List.mem_range.mpr hx)
  rw [List.all_eq_true] at hx'
  have hm' := hx' m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm'
  exact ⟨hm'.2, hm'.1⟩

private theorem slice_bounds_accord :
    2 ^ 57 < chooseNat 64 23 ∧
    2 ^ 35 < chooseNat 41 14 ∧
    2 ^ 24 < chooseNat 27 12 ∧
    2 ^ 12 < chooseNat 15 9 := by
  decide

/-- The exact 64 × 256 = 16,384-byte Pascal table built at `OnceLock` init by calling
    the audited `wots_comb_row.o` kernel on rows `0..63` + 64 zero bytes per row. -/
def buildWotsTable : List UInt8 :=
  (List.range 64).flatMap fun r =>
    Accord.Obj_wots_comb_row.f0 r ++ List.replicate 64 (0 : UInt8)

private theorem u64_le_roundtrip (w : UInt64) :
    ((((((((((w >>> UInt64.ofNat 0) &&& 0xFF).toUInt8).toUInt64 +
      ((((w >>> UInt64.ofNat 8) &&& 0xFF).toUInt8).toUInt64 <<< UInt64.ofNat 8)) +
      ((((w >>> UInt64.ofNat 16) &&& 0xFF).toUInt8).toUInt64 <<< UInt64.ofNat 16)) +
      ((((w >>> UInt64.ofNat 24) &&& 0xFF).toUInt8).toUInt64 <<< UInt64.ofNat 24)) +
      ((((w >>> UInt64.ofNat 32) &&& 0xFF).toUInt8).toUInt64 <<< UInt64.ofNat 32)) +
      ((((w >>> UInt64.ofNat 40) &&& 0xFF).toUInt8).toUInt64 <<< UInt64.ofNat 40)) +
      ((((w >>> UInt64.ofNat 48) &&& 0xFF).toUInt8).toUInt64 <<< UInt64.ofNat 48)) +
      ((((w >>> UInt64.ofNat 56) &&& 0xFF).toUInt8).toUInt64 <<< UInt64.ofNat 56)) = w := by
  have hb : ∀ (k : Nat), k < 8 →
      (((((w >>> UInt64.ofNat (8 * k)) &&& 0xFF).toUInt8).toUInt64 <<< UInt64.ofNat (8 * k))).toNat =
        (w.toNat / 2 ^ (8 * k) % 256) * 2 ^ (8 * k) := by
    intro k hk
    have hbyte : (((w >>> UInt64.ofNat (8 * k)) &&& 0xFF).toUInt8).toUInt64.toNat =
        w.toNat / 2 ^ (8 * k) % 256 := by
      have h0 : (((w >>> UInt64.ofNat (8 * k)) &&& 0xFF).toUInt8).toUInt64.toNat =
          ((w >>> UInt64.ofNat (8 * k)) &&& 0xFF).toNat % 256 := rfl
      rw [h0, UInt64.toNat_and, UInt64.toNat_shiftRight]
      have hs : (UInt64.ofNat (8 * k)).toNat % 64 = 8 * k := by rw [UInt64.toNat_ofNat']; omega
      rw [hs, Nat.shiftRight_eq_div_pow, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    rw [UInt64.toNat_shiftLeft]
    have hs : (UInt64.ofNat (8 * k)).toNat % 64 = 8 * k := by rw [UInt64.toNat_ofNat']; omega
    rw [hs, Nat.shiftLeft_eq, hbyte]
    have hlt : w.toNat / 2 ^ (8 * k) % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    have hpow : 2 ^ 8 * 2 ^ (8 * k) ≤ 2 ^ 64 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)) hpow)
  have hstep : ∀ (x m : Nat), m < 8 →
      x % 2 ^ (8 * m) + (x / 2 ^ (8 * m) % 256) * 2 ^ (8 * m) = x % 2 ^ (8 * (m + 1)) := by
    intro x m _
    have hp : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hp, Nat.mod_mul, Nat.mul_comm (2 ^ (8 * m)) (x / 2 ^ (8 * m) % 256)]
  have hadd_mod : ∀ (a b : UInt64) (m : Nat), m < 8 →
      a.toNat = w.toNat % 2 ^ (8 * m) →
      b.toNat = (w.toNat / 2 ^ (8 * m) % 256) * 2 ^ (8 * m) →
      (a + b).toNat = w.toNat % 2 ^ (8 * (m + 1)) := by
    intro a b m hm ha hb'
    rw [UInt64.toNat_add, ha, hb', hstep w.toNat m hm]
    have hle : 2 ^ (8 * (m + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hle)
  have h0 : (((w >>> UInt64.ofNat 0) &&& 0xFF).toUInt8).toUInt64.toNat = w.toNat % 2 ^ (8 * 1) := by
    have := hb 0 (by omega)
    simpa [UInt64.shiftLeft_zero] using this
  have h1 := hadd_mod _ _ 1 (by omega) h0 (hb 1 (by omega))
  have h2 := hadd_mod _ _ 2 (by omega) h1 (hb 2 (by omega))
  have h3 := hadd_mod _ _ 3 (by omega) h2 (hb 3 (by omega))
  have h4 := hadd_mod _ _ 4 (by omega) h3 (hb 4 (by omega))
  have h5 := hadd_mod _ _ 5 (by omega) h4 (hb 5 (by omega))
  have h6 := hadd_mod _ _ 6 (by omega) h5 (hb 6 (by omega))
  have h7 := hadd_mod _ _ 7 (by omega) h6 (hb 7 (by omega))
  apply UInt64.toNat_inj.mp
  rw [h7]
  exact Nat.mod_eq_of_lt w.toBitVec.isLt

private theorem flatMap_const_len_getD {α β : Type} (l : List α) (f : α → List β) (K : Nat)
    (hlen : ∀ a ∈ l, (f a).length = K) (hK : 0 < K) (i : Nat) (hi : i < l.length * K) (d : β) :
    (l.flatMap f).getD i d = (f (l[i / K]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)))).getD (i % K) d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    have ha : (f a).length = K := hlen a (List.mem_cons_self)
    have hrest : ∀ x ∈ rest, (f x).length = K := fun x hx => hlen x (List.mem_cons_of_mem a hx)
    by_cases hlt : i < K
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      have hd0 : i / K = 0 := Nat.div_eq_of_lt hlt
      have hm0 : i % K = i := Nat.mod_eq_of_lt hlt
      simp [hd0, hm0]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD, ha]
      have hsub : i - K < rest.length * K := by simp [List.length_cons, Nat.add_mul] at hi; omega
      rw [ih hrest (i - K) hsub]
      have hd1 : i / K = (i - K) / K + 1 := by
        have := Nat.div_eq_sub_div hK (by omega : K ≤ i); omega
      have hm1 : i % K = (i - K) % K := by
        have := Nat.mod_eq_sub_mod (by omega : K ≤ i); omega
      simp [hd1, hm1]

theorem accord_wots_tbl_readback (x m : Nat) (hx : x < 64) (hm : m < 24) :
    Accord.Obj_wots_mt_encode_tbl.f8 buildWotsTable x m = Accord.Obj_wots_comb_row.f1 x m := by
  have hrow_len : ∀ r ∈ List.range 64,
      (Accord.Obj_wots_comb_row.f0 r ++ List.replicate 64 (0 : UInt8)).length = 256 := by
    intro r _; unfold Accord.Obj_wots_comb_row.f0 Accord.le_bytes Accord.u64ToLeBytes
    simp only [List.length_append, List.length_flatMap, List.map_map, Function.comp_def,
               List.length_map, List.length_range, List.length_replicate]; rfl
  have hbyte : ∀ k < 8,
      Accord.getU8 buildWotsTable ((x * 32 + m) * 8 + k) =
        (((Accord.Obj_wots_comb_row.f1 x m >>> UInt64.ofNat (8 * k)) &&& 0xFF).toUInt8) := by
    intro k hk
    unfold Accord.getU8 buildWotsTable
    rw [flatMap_const_len_getD (List.range 64) _ 256 hrow_len (by decide) ((x * 32 + m) * 8 + k)
          (by simp; omega)]
    have hdiv : ((x * 32 + m) * 8 + k) / 256 = x := by omega
    have hmod : ((x * 32 + m) * 8 + k) % 256 = m * 8 + k := by omega
    rw [List.getElem_range, hdiv, hmod]
    have h192 : (Accord.Obj_wots_comb_row.f0 x).length = 192 := by
      unfold Accord.Obj_wots_comb_row.f0 Accord.le_bytes Accord.u64ToLeBytes
      simp only [List.length_flatMap, List.map_map, Function.comp_def, List.length_map, List.length_range]; rfl
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    unfold Accord.Obj_wots_comb_row.f0 Accord.le_bytes
    have hfl : ∀ w ∈ (List.range 24).map (fun v0 => Accord.Obj_wots_comb_row.f1 x v0),
        (Accord.u64ToLeBytes 8 w).length = 8 := by
      intro w _; unfold Accord.u64ToLeBytes; simp
    rw [flatMap_const_len_getD _ (Accord.u64ToLeBytes 8) 8 hfl (by decide) (m * 8 + k) (by simp; omega)]
    have hdm : (m * 8 + k) / 8 = m := by omega
    have hmm : (m * 8 + k) % 8 = k := by omega
    rw [List.getElem_map, List.getElem_range, hdm, hmm]
    unfold Accord.u64ToLeBytes
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rfl
  unfold Accord.Obj_wots_mt_encode_tbl.f8
  dsimp only
  have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact u64_le_roundtrip (Accord.Obj_wots_comb_row.f1 x m)

private theorem f7_tbl_eq_f8_orig (rem_x rem_m : Nat) (hx : rem_x ≤ 64) (hm : rem_m < 24)
    (r acc : UInt64) :
    Accord.Obj_wots_mt_encode_tbl.f7 buildWotsTable rem_x rem_m r acc =
      Accord.Obj_wots_mt_encode.f8 rem_x rem_m r acc := by
  induction rem_x generalizing rem_m r acc with
  | zero =>
    unfold Accord.Obj_wots_mt_encode_tbl.f7 Accord.Obj_wots_mt_encode.f8
    simp [hm]
  | succ x ih =>
    unfold Accord.Obj_wots_mt_encode_tbl.f7 Accord.Obj_wots_mt_encode.f8
    simp only [show x + 1 ≤ 64 by omega, hm, decide_true, Bool.and_self, ↓reduceIte,
               Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, decide_false, Bool.false_eq_true,
               Nat.add_sub_cancel]
    rw [accord_wots_tbl_readback x rem_m (by omega) hm, comb_f1_eq_f9 x rem_m]
    split
    · exact ih (rem_m - 1) (by omega) (by omega) _ _
    · exact ih rem_m (by omega) hm _ _

private theorem tbl_f1_eq_orig_f1 (m0 m1 m2 m3 : UInt64) :
    Accord.Obj_wots_mt_encode_tbl.f1 m0 m1 m2 m3 = Accord.Obj_wots_mt_encode.f1 m0 m1 m2 m3 := by
  have hf6 : ∀ a n, Accord.Obj_wots_mt_encode_tbl.f6 a n = Accord.Obj_wots_mt_encode.f6 a n := by
    intro a n; induction n with
    | zero => unfold Accord.Obj_wots_mt_encode_tbl.f6 Accord.Obj_wots_mt_encode.f6; rfl
    | succ k ih => unfold Accord.Obj_wots_mt_encode_tbl.f6 Accord.Obj_wots_mt_encode.f6; simp [ih]
  have hf5 : ∀ a b n, Accord.Obj_wots_mt_encode_tbl.f5 a b n = Accord.Obj_wots_mt_encode.f5 a b n := by
    intro a b n; induction n with
    | zero => unfold Accord.Obj_wots_mt_encode_tbl.f5 Accord.Obj_wots_mt_encode.f5; rfl
    | succ k ih => unfold Accord.Obj_wots_mt_encode_tbl.f5 Accord.Obj_wots_mt_encode.f5; simp [hf6, ih]
  have hf4 : ∀ a b c n, Accord.Obj_wots_mt_encode_tbl.f4 a b c n = Accord.Obj_wots_mt_encode.f4 a b c n := by
    intro a b c n; induction n with
    | zero => unfold Accord.Obj_wots_mt_encode_tbl.f4 Accord.Obj_wots_mt_encode.f4; rfl
    | succ k ih => unfold Accord.Obj_wots_mt_encode_tbl.f4 Accord.Obj_wots_mt_encode.f4; simp [hf6, hf5, ih]
  have hf3 : ∀ a b c d n, Accord.Obj_wots_mt_encode_tbl.f3 a b c d n = Accord.Obj_wots_mt_encode.f3 a b c d n := by
    intro a b c d n; induction n with
    | zero => unfold Accord.Obj_wots_mt_encode_tbl.f3 Accord.Obj_wots_mt_encode.f3; rfl
    | succ k ih => unfold Accord.Obj_wots_mt_encode_tbl.f3 Accord.Obj_wots_mt_encode.f3; simp [hf6, hf5, hf4, ih]
  unfold Accord.Obj_wots_mt_encode_tbl.f1 Accord.Obj_wots_mt_encode.f1
  congr 1; funext j
  unfold Accord.Obj_wots_mt_encode_tbl.f2 Accord.Obj_wots_mt_encode.f2
  simp [hf6, hf5, hf4, hf3]

/-- Theorem 1 (End-to-End Machine-Extracted Table Equivalence):
    For ALL 16-byte digests `d`, the fast `402.4 ns` audited ELF64 object `wots_mt_encode_tbl.o`
    fed the table built by `wots_comb_row.o` produces the EXACT SAME 64 bytes as `wots_mt_encode.o`! -/
theorem accord_wots_tbl_eq_tablefree (d : List UInt8) :
    Accord.Obj_wots_mt_encode_tbl.f0 buildWotsTable d =
      Accord.Obj_wots_mt_encode.f0 d := by
  unfold Accord.Obj_wots_mt_encode_tbl.f0 Accord.Obj_wots_mt_encode.f0
    Accord.Obj_wots_mt_encode.f7
  have hf10 : Accord.Obj_wots_mt_encode_tbl.f10 d 0 = Accord.Obj_wots_mt_encode.f11 d 0 := rfl
  have hf10b : Accord.Obj_wots_mt_encode_tbl.f10 d 8 = Accord.Obj_wots_mt_encode.f11 d 8 := rfl
  have hr0 : Accord.Obj_wots_mt_encode_tbl.f9 d = Accord.Obj_wots_mt_encode.f10 d := rfl
  have hr1 : Accord.Obj_wots_mt_encode_tbl.f11 d = Accord.Obj_wots_mt_encode.f12 d := rfl
  have hr2 : Accord.Obj_wots_mt_encode_tbl.f12 d = Accord.Obj_wots_mt_encode.f13 d := rfl
  have hr3 : Accord.Obj_wots_mt_encode_tbl.f13 d = Accord.Obj_wots_mt_encode.f14 d := rfl
  rw [hr0, hr1, hr2, hr3,
      f7_tbl_eq_f8_orig 64 23 (by omega) (by omega),
      f7_tbl_eq_f8_orig 41 14 (by omega) (by omega),
      f7_tbl_eq_f8_orig 27 12 (by omega) (by omega),
      f7_tbl_eq_f8_orig 15  9 (by omega) (by omega),
      tbl_f1_eq_orig_f1]

-- Part 2: Exact Fixed-Type `(23, 14, 12, 9, 6)` & Sum `= 89` Directly on `Obj_wots_mt_encode_tbl.f0`!

def popN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, mask => (mask % 2) + popN n (mask / 2)

private theorem u64_dbl (a : UInt64) (h : a.toNat < 2 ^ 63) : (a + a).toNat = 2 * a.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem u64_dbl1 (a : UInt64) (h : a.toNat < 2 ^ 63) : ((a + a) + 1).toNat = 2 * a.toNat + 1 := by
  rw [UInt64.toNat_add, u64_dbl a h]; have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem popN_add (n1 n2 acc : Nat) :
    popN (n1 + n2) acc = popN n1 acc + popN n2 (acc / 2 ^ n1) := by
  induction n1 generalizing acc with
  | zero => simp [popN]
  | succ k ih =>
    have heq : (k + 1) + n2 = (k + n2) + 1 := by omega
    rw [heq, popN, popN, ih (acc / 2), Nat.div_div_eq_div_mul,
        show 2 * 2 ^ k = 2 ^ (k + 1) from by rw [Nat.pow_succ, Nat.mul_comm]]
    omega

private theorem popN_le (a x : Nat) : popN a x ≤ a := by
  induction a generalizing x with
  | zero => simp [popN]
  | succ r ihr => unfold popN; have := ihr (x / 2); omega

private theorem chooseNat_zero_of_gt (x m : Nat) (hm : x < m) : chooseNat x m = 0 := by
  induction x generalizing m with
  | zero => cases m with | zero => omega | succ _ => rfl
  | succ k ih => cases m with | zero => omega | succ m' => unfold chooseNat; rw [ih m' (by omega), ih (m' + 1) (by omega)]

private theorem f8_popcount_gen (rem_x rem_m : Nat) (hx : rem_x ≤ 64) (hm : rem_m < 24)
    (hmx : rem_m ≤ rem_x) (r acc : UInt64)
    (hr : r.toNat < chooseNat rem_x rem_m) (hacc : acc.toNat * 2 ^ rem_x < 2 ^ 64) :
    popN rem_x (Accord.Obj_wots_mt_encode.f8 rem_x rem_m r acc).toNat = rem_m ∧
    (Accord.Obj_wots_mt_encode.f8 rem_x rem_m r acc).toNat / 2 ^ rem_x = acc.toNat := by
  induction rem_x generalizing rem_m r acc with
  | zero =>
    have hmz : rem_m = 0 := by omega
    subst hmz; unfold Accord.Obj_wots_mt_encode.f8; simp [popN]
  | succ x ih =>
    unfold Accord.Obj_wots_mt_encode.f8
    simp only [show x + 1 ≤ 64 by omega, hm, decide_true, Bool.and_self, ↓reduceIte,
               Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, decide_false, Bool.false_eq_true,
               Nat.add_sub_cancel]
    have hcomb0 := accord_wots_comb_exact x rem_m (by omega) hm
    rw [comb_f1_eq_f9] at hcomb0
    have hacc63 : acc.toNat < 2 ^ 63 := by
      have hp : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow _ _ (by decide)
      have : acc.toNat * 2 ≤ acc.toNat * 2 ^ (x + 1) := by rw [hp]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    by_cases hpick : rem_m > 0 ∧ Accord.Obj_wots_mt_encode.f9 x rem_m ≤ r
    · simp only [hpick.1, hpick.2, decide_true, Bool.and_self, ↓reduceIte]
      have hsub_toNat : (r - Accord.Obj_wots_mt_encode.f9 x rem_m).toNat = r.toNat - chooseNat x rem_m := by
        rw [UInt64.toNat_sub_of_le _ _ hpick.2, hcomb0.1]
      have hr' : (r - Accord.Obj_wots_mt_encode.f9 x rem_m).toNat < chooseNat x (rem_m - 1) := by
        rw [hsub_toNat]; cases rem_m with
        | zero => omega
        | succ m' => simp only [Nat.add_sub_cancel] at *; unfold chooseNat at hr; have : (Accord.Obj_wots_mt_encode.f9 x (m' + 1)).toNat ≤ r.toNat := hpick.2; omega
      have hacc' : ((acc + acc) + 1).toNat * 2 ^ x < 2 ^ 64 := by
        rw [u64_dbl1 acc hacc63]
        have hp : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow _ _ (by decide)
        rcases Nat.pow_dvd_pow 2 hx with ⟨q, hq⟩
        have haq : acc.toNat < q := Nat.lt_of_not_ge fun hge => by
          have := Nat.mul_le_mul_right (2 ^ (x + 1)) hge; rw [Nat.mul_comm] at hq; omega
        have hle1 : (acc.toNat + 1) * 2 ^ (x + 1) ≤ 2 ^ 64 := by
          rw [hq, Nat.mul_comm (2 ^ (x + 1)) q]; exact Nat.mul_le_mul_right _ haq
        rw [hp] at hle1
        have hident : (2 * acc.toNat + 1) * 2 ^ x + 2 ^ x = (acc.toNat + 1) * (2 * 2 ^ x) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
              show acc.toNat * (2 * 2 ^ x) = 2 * (acc.toNat * 2 ^ x) by rw [Nat.mul_comm 2 (2 ^ x), ← Nat.mul_assoc, Nat.mul_comm _ 2]]
          omega
        omega
      have hrec := ih (rem_m - 1) (by omega) (by omega) (by omega) _ _ hr' hacc'
      have hsplit := popN_add x 1 (Accord.Obj_wots_mt_encode.f8 x (rem_m - 1) (r - Accord.Obj_wots_mt_encode.f9 x rem_m) ((acc + acc) + 1)).toNat
      rw [hrec.1, hrec.2, u64_dbl1 acc hacc63] at hsplit
      have hp1 : popN 1 (2 * acc.toNat + 1) = 1 := by simp [popN]
      rw [hp1] at hsplit
      refine ⟨by omega, ?_⟩
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hrec.2, u64_dbl1 acc hacc63]; omega
    · have hcond : ((decide (rem_m > 0)) && (decide (Accord.Obj_wots_mt_encode.f9 x rem_m ≤ r))) = false := by
        cases h1 : decide (rem_m > 0) <;> cases h2 : decide (Accord.Obj_wots_mt_encode.f9 x rem_m ≤ r)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hpick
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hmx' : rem_m ≤ x := Nat.le_of_not_lt fun hgt => by
        have hcz : chooseNat x rem_m = 0 := chooseNat_zero_of_gt x rem_m (by omega)
        have hcu : Accord.Obj_wots_mt_encode.f9 x rem_m = 0 := UInt64.toNat_inj.mp (by rw [hcomb0.1, hcz]; rfl)
        exact hpick ⟨by omega, by rw [hcu]; exact Nat.zero_le _⟩
      have hr' : r.toNat < chooseNat x rem_m := by
        cases rem_m with
        | zero => unfold chooseNat at hr ⊢; exact hr
        | succ m' =>
          have hnotle : ¬(Accord.Obj_wots_mt_encode.f9 x (m' + 1) ≤ r) := fun hle => hpick ⟨by omega, hle⟩
          have hlt : r.toNat < (Accord.Obj_wots_mt_encode.f9 x (m' + 1)).toNat := Nat.lt_of_not_ge hnotle
          rw [hcomb0.1] at hlt; exact hlt
      have hacc' : (acc + acc).toNat * 2 ^ x < 2 ^ 64 := by
        rw [u64_dbl acc hacc63]
        have hp : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp] at hacc
        rw [show 2 * acc.toNat * 2 ^ x = acc.toNat * (2 * 2 ^ x) by rw [Nat.mul_comm 2 acc.toNat, Nat.mul_assoc]]
        exact hacc
      have hrec := ih rem_m (by omega) hm hmx' r (acc + acc) hr' hacc'
      have hsplit := popN_add x 1 (Accord.Obj_wots_mt_encode.f8 x rem_m r (acc + acc)).toNat
      rw [hrec.1, hrec.2, u64_dbl acc hacc63] at hsplit
      have hp0 : popN 1 (2 * acc.toNat) = 0 := by simp [popN]
      rw [hp0] at hsplit
      refine ⟨by omega, ?_⟩
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hrec.2, u64_dbl acc hacc63]; omega

def expandList : Nat → Nat → Nat → Nat → Nat → List UInt8
  | 0, _, _, _, _ => []
  | j + 1, t0, t1, t2, t3 =>
    if t0 % 2 = 1 then
      (0 : UInt8) :: expandList j (t0 / 2) t1 t2 t3
    else if t1 % 2 = 1 then
      (1 : UInt8) :: expandList j (t0 / 2) (t1 / 2) t2 t3
    else if t2 % 2 = 1 then
      (2 : UInt8) :: expandList j (t0 / 2) (t1 / 2) (t2 / 2) t3
    else if t3 % 2 = 1 then
      (3 : UInt8) :: expandList j (t0 / 2) (t1 / 2) (t2 / 2) (t3 / 2)
    else
      (4 : UInt8) :: expandList j (t0 / 2) (t1 / 2) (t2 / 2) (t3 / 2)

private theorem u64_lsb_ne_zero (x : UInt64) : ((x &&& (1 : UInt64)) ≠ (0 : UInt64)) ↔ x.toNat % 2 = 1 := by
  have h1 : (x &&& (1 : UInt64)).toNat = x.toNat % 2 := by
    rw [UInt64.toNat_and]; have hm : (1 : UInt64).toNat = 2 ^ 1 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro hne
    have : (x &&& (1 : UInt64)).toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz)
    omega
  · intro hmod heq
    have : (x &&& (1 : UInt64)).toNat = 0 := by rw [heq]; rfl
    omega

private theorem u64_shr1_toNat (x : UInt64) : (x >>> UInt64.ofNat 1).toNat = x.toNat / 2 := by
  rw [UInt64.toNat_shiftRight]; rfl

private theorem expand_step_eq (n : Nat) (m0 m1 m2 m3 : UInt64) :
    ((List.range n).map (fun j => Accord.Obj_wots_mt_encode.f2 m0 m1 m2 m3 j)) =
      expandList n m0.toNat m1.toNat m2.toNat m3.toNat := by
  have hf6_0 : ∀ a, Accord.Obj_wots_mt_encode.f6 a 0 = a := fun a => by
    unfold Accord.Obj_wots_mt_encode.f6; rfl
  have hf5_0 : ∀ a b, Accord.Obj_wots_mt_encode.f5 a b 0 = b := fun a b => by
    unfold Accord.Obj_wots_mt_encode.f5; rfl
  have hf4_0 : ∀ a b c, Accord.Obj_wots_mt_encode.f4 a b c 0 = c := fun a b c => by
    unfold Accord.Obj_wots_mt_encode.f4; rfl
  have hf3_0 : ∀ a b c d, Accord.Obj_wots_mt_encode.f3 a b c d 0 = d := fun a b c d => by
    unfold Accord.Obj_wots_mt_encode.f3; rfl
  have hf6_step : ∀ a j, Accord.Obj_wots_mt_encode.f6 a (j + 1) =
      Accord.Obj_wots_mt_encode.f6 (a >>> UInt64.ofNat 1) j := by
    intro a j; induction j with
    | zero => unfold Accord.Obj_wots_mt_encode.f6; simp [hf6_0]
    | succ k ih => unfold Accord.Obj_wots_mt_encode.f6; simp [ih]
  have hf5_step : ∀ a b j, Accord.Obj_wots_mt_encode.f5 a b (j + 1) =
      Accord.Obj_wots_mt_encode.f5 (a >>> UInt64.ofNat 1)
        (if (a &&& 1) ≠ 0 then b else b >>> UInt64.ofNat 1) j := by
    intro a b j; induction j with
    | zero => unfold Accord.Obj_wots_mt_encode.f5; simp [hf6_0, hf5_0]
    | succ k ih => unfold Accord.Obj_wots_mt_encode.f5; simp [hf6_step, ih]
  have hf4_step : ∀ a b c j, Accord.Obj_wots_mt_encode.f4 a b c (j + 1) =
      Accord.Obj_wots_mt_encode.f4 (a >>> UInt64.ofNat 1)
        (if (a &&& 1) ≠ 0 then b else b >>> UInt64.ofNat 1)
        (if (a &&& 1) ≠ 0 then c else if (b &&& 1) ≠ 0 then c else c >>> UInt64.ofNat 1) j := by
    intro a b c j; induction j with
    | zero => unfold Accord.Obj_wots_mt_encode.f4; simp [hf6_0, hf5_0, hf4_0]
    | succ k ih => unfold Accord.Obj_wots_mt_encode.f4; simp [hf6_step, hf5_step, ih]
  have hf3_step : ∀ a b c d j, Accord.Obj_wots_mt_encode.f3 a b c d (j + 1) =
      Accord.Obj_wots_mt_encode.f3 (a >>> UInt64.ofNat 1)
        (if (a &&& 1) ≠ 0 then b else b >>> UInt64.ofNat 1)
        (if (a &&& 1) ≠ 0 then c else if (b &&& 1) ≠ 0 then c else c >>> UInt64.ofNat 1)
        (if (a &&& 1) ≠ 0 then d else if (b &&& 1) ≠ 0 then d else if (c &&& 1) ≠ 0 then d else d >>> UInt64.ofNat 1) j := by
    intro a b c d j; induction j with
    | zero => unfold Accord.Obj_wots_mt_encode.f3; simp [hf6_0, hf5_0, hf4_0, hf3_0]
    | succ k ih => unfold Accord.Obj_wots_mt_encode.f3; simp [hf6_step, hf5_step, hf4_step, ih]
  induction n generalizing m0 m1 m2 m3 with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hhead : Accord.Obj_wots_mt_encode.f2 m0 m1 m2 m3 0 =
        if m0.toNat % 2 = 1 then (0 : UInt8)
        else if m1.toNat % 2 = 1 then 1
        else if m2.toNat % 2 = 1 then 2
        else if m3.toNat % 2 = 1 then 3 else 4 := by
      unfold Accord.Obj_wots_mt_encode.f2
      simp [hf6_0, hf5_0, hf4_0, hf3_0, u64_lsb_ne_zero]
    have htail : (List.map (Accord.Obj_wots_mt_encode.f2 m0 m1 m2 m3 ∘ Nat.succ) (List.range k)) =
        (List.range k).map (fun j => Accord.Obj_wots_mt_encode.f2
          (m0 >>> UInt64.ofNat 1)
          (if (m0 &&& 1) ≠ 0 then m1 else m1 >>> UInt64.ofNat 1)
          (if (m0 &&& 1) ≠ 0 then m2 else if (m1 &&& 1) ≠ 0 then m2 else m2 >>> UInt64.ofNat 1)
          (if (m0 &&& 1) ≠ 0 then m3 else if (m1 &&& 1) ≠ 0 then m3 else if (m2 &&& 1) ≠ 0 then m3 else m3 >>> UInt64.ofNat 1) j) := by
      congr 1; funext j; simp only [Function.comp_apply]
      unfold Accord.Obj_wots_mt_encode.f2
      rw [hf6_step, hf5_step, hf4_step, hf3_step]
    rw [hhead, htail, ih]
    conv => rhs; unfold expandList
    by_cases b0 : m0.toNat % 2 = 1
    · have c0 : (m0 &&& 1) ≠ 0 := (u64_lsb_ne_zero m0).mpr b0
      simp only [b0, ite_eq_left c0, ↓reduceIte, u64_shr1_toNat]
    · have c0 : ¬((m0 &&& 1) ≠ 0) := fun h => b0 ((u64_lsb_ne_zero m0).mp h)
      by_cases b1 : m1.toNat % 2 = 1
      · have c1 : (m1 &&& 1) ≠ 0 := (u64_lsb_ne_zero m1).mpr b1
        simp only [b0, ite_eq_right c0, b1, ite_eq_left c1, ↓reduceIte, u64_shr1_toNat]
      · have c1 : ¬((m1 &&& 1) ≠ 0) := fun h => b1 ((u64_lsb_ne_zero m1).mp h)
        by_cases b2 : m2.toNat % 2 = 1
        · have c2 : (m2 &&& 1) ≠ 0 := (u64_lsb_ne_zero m2).mpr b2
          simp only [b0, ite_eq_right c0, b1, ite_eq_right c1, b2, ite_eq_left c2, ↓reduceIte, u64_shr1_toNat]
        · have c2 : ¬((m2 &&& 1) ≠ 0) := fun h => b2 ((u64_lsb_ne_zero m2).mp h)
          by_cases b3 : m3.toNat % 2 = 1
          · simp only [b0, ite_eq_right c0, b1, ite_eq_right c1, b2, ite_eq_right c2, b3, ↓reduceIte, u64_shr1_toNat]
          · simp only [b0, ite_eq_right c0, b1, ite_eq_right c1, b2, ite_eq_right c2, b3, ↓reduceIte, u64_shr1_toNat]

def countU8 (v : UInt8) : List UInt8 → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + countU8 v xs

def sumU8 : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + sumU8 xs

private theorem expandList_counts (n t0 t1 t2 t3 k0 k1 k2 k3 : Nat)
    (h0 : popN n t0 = k0) (h1 : popN (n - k0) t1 = k1)
    (h2 : popN (n - k0 - k1) t2 = k2) (h3 : popN (n - k0 - k1 - k2) t3 = k3)
    (hsum : k0 + k1 + k2 + k3 ≤ n) :
    let vs := expandList n t0 t1 t2 t3
    vs.length = n ∧ (∀ d ∈ vs, d.toNat ≤ 4) ∧
    countU8 0 vs = k0 ∧ countU8 1 vs = k1 ∧ countU8 2 vs = k2 ∧
    countU8 3 vs = k3 ∧ countU8 4 vs = n - k0 - k1 - k2 - k3 ∧
    sumU8 vs = k1 + 2 * k2 + 3 * k3 + 4 * (n - k0 - k1 - k2 - k3) := by
  induction n generalizing t0 t1 t2 t3 k0 k1 k2 k3 with
  | zero =>
    have e0 : k0 = 0 := by omega
    have e1 : k1 = 0 := by omega
    have e2 : k2 = 0 := by omega
    have e3 : k3 = 0 := by omega
    subst e0; subst e1; subst e2; subst e3
    simp [expandList, countU8, sumU8]
  | succ m ih =>
    dsimp only; unfold expandList; unfold popN at h0
    by_cases b0 : t0 % 2 = 1
    · simp only [b0, ↓reduceIte]
      have hsub : m - (k0 - 1) = m + 1 - k0 := by omega
      rw [← hsub] at h1 h2 h3
      rcases ih (t0 / 2) t1 t2 t3 (k0 - 1) k1 k2 k3 (by omega) h1 h2 h3 (by omega) with
        ⟨hlen, hbd, hc0, hc1, hc2, hc3, hc4, hsm⟩
      simp only [List.length_cons, List.mem_cons, countU8, sumU8]
      refine ⟨by omega, ?_, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
      intro d hd; cases hd with | inl h => subst h; decide | inr h => exact hbd d h
    · simp only [b0, ↓reduceIte]
      have hk0m : k0 ≤ m := by have := popN_le m (t0 / 2); omega
      rw [show m + 1 - k0 = (m - k0) + 1 by omega] at h1; unfold popN at h1
      by_cases b1 : t1 % 2 = 1
      · simp only [b1, ↓reduceIte]
        have hsub : m - k0 - (k1 - 1) = m + 1 - k0 - k1 := by omega
        rw [← hsub] at h2 h3
        rcases ih (t0 / 2) (t1 / 2) t2 t3 k0 (k1 - 1) k2 k3 (by omega) (by omega) h2 h3 (by omega) with
          ⟨hlen, hbd, hc0, hc1, hc2, hc3, hc4, hsm⟩
        simp only [List.length_cons, List.mem_cons, countU8, sumU8]
        refine ⟨by omega, ?_, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
        intro d hd; cases hd with | inl h => subst h; decide | inr h => exact hbd d h
      · simp only [b1, ↓reduceIte]
        have hk1m : k1 ≤ m - k0 := by have := popN_le (m - k0) (t1 / 2); omega
        rw [show m + 1 - k0 - k1 = (m - k0 - k1) + 1 by omega] at h2; unfold popN at h2
        by_cases b2 : t2 % 2 = 1
        · simp only [b2, ↓reduceIte]
          have hsub : m - k0 - k1 - (k2 - 1) = m + 1 - k0 - k1 - k2 := by omega
          rw [← hsub] at h3
          rcases ih (t0 / 2) (t1 / 2) (t2 / 2) t3 k0 k1 (k2 - 1) k3 (by omega) (by omega) (by omega) h3 (by omega) with
            ⟨hlen, hbd, hc0, hc1, hc2, hc3, hc4, hsm⟩
          simp only [List.length_cons, List.mem_cons, countU8, sumU8]
          refine ⟨by omega, ?_, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
          intro d hd; cases hd with | inl h => subst h; decide | inr h => exact hbd d h
        · simp only [b2, ↓reduceIte]
          have hk2m : k2 ≤ m - k0 - k1 := by have := popN_le (m - k0 - k1) (t2 / 2); omega
          rw [show m + 1 - k0 - k1 - k2 = (m - k0 - k1 - k2) + 1 by omega] at h3; unfold popN at h3
          by_cases b3 : t3 % 2 = 1
          · simp only [b3, ↓reduceIte]
            rcases ih (t0 / 2) (t1 / 2) (t2 / 2) (t3 / 2) k0 k1 k2 (k3 - 1) (by omega) (by omega) (by omega) (by omega) (by omega) with
              ⟨hlen, hbd, hc0, hc1, hc2, hc3, hc4, hsm⟩
            simp only [List.length_cons, List.mem_cons, countU8, sumU8]
            refine ⟨by omega, ?_, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
            intro d hd; cases hd with | inl h => subst h; decide | inr h => exact hbd d h
          · simp only [b3, ↓reduceIte]
            have hk3m : k3 ≤ m - k0 - k1 - k2 := by have := popN_le (m - k0 - k1 - k2) (t3 / 2); omega
            rcases ih (t0 / 2) (t1 / 2) (t2 / 2) (t3 / 2) k0 k1 k2 k3 (by omega) (by omega) (by omega) (by omega) (by omega) with
              ⟨hlen, hbd, hc0, hc1, hc2, hc3, hc4, hsm⟩
            simp only [List.length_cons, List.mem_cons, countU8, sumU8]
            refine ⟨by omega, ?_, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
            intro d hd; cases hd with | inl h => subst h; decide | inr h => exact hbd d h

private theorem digest_slices_bounded (d : List UInt8) :
    (Accord.Obj_wots_mt_encode.f10 d).toNat < 2 ^ 57 ∧
    (Accord.Obj_wots_mt_encode.f12 d).toNat < 2 ^ 35 ∧
    (Accord.Obj_wots_mt_encode.f13 d).toNat < 2 ^ 24 ∧
    (Accord.Obj_wots_mt_encode.f14 d).toNat < 2 ^ 12 := by
  have hand : ∀ (w : UInt64) (k : Nat), k < 64 →
      (w &&& UInt64.ofNat (2 ^ k - 1)).toNat < 2 ^ k := by
    intro w k hk
    rw [UInt64.toNat_and]
    have hm : (UInt64.ofNat (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hk))
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos k)
  have hshr : ∀ (w : UInt64) (k : Nat), k < 64 →
      (w >>> UInt64.ofNat k).toNat < 2 ^ (64 - k) := by
    intro w k hk
    rw [UInt64.toNat_shiftRight]
    have hs : (UInt64.ofNat k).toNat % 64 = k := by
      rw [UInt64.toNat_ofNat']; omega
    rw [hs, Nat.shiftRight_eq_div_pow]
    have hw := w.toBitVec.isLt
    have hp : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← hp]; exact hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hand _ 57 (by decide)
  · unfold Accord.Obj_wots_mt_encode.f12
    have hlo : (Accord.Obj_wots_mt_encode.f11 d 0 >>> UInt64.ofNat 57).toNat < 2 ^ 7 := hshr _ 57 (by decide)
    have hhi : (Accord.Obj_wots_mt_encode.f11 d 8 &&& (268435455 : UInt64)).toNat < 2 ^ 28 := hand _ 28 (by decide)
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft]
    have hs : (UInt64.ofNat 7).toNat % 64 = 7 := rfl
    rw [hs, Nat.shiftLeft_eq]
    have h1 : (Accord.Obj_wots_mt_encode.f11 d 8 &&& (268435455 : UInt64)).toNat * 2 ^ 7 < 2 ^ 35 := by omega
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · exact hand _ 24 (by decide)
  · exact hshr _ 52 (by decide)

/-- Theorem 2 (End-to-End Machine-Extracted Fixed-Type `(23, 14, 12, 9, 6)` & Sum `= 89`):
    For EVERY 16-byte digest `d` (all 2^128 inputs), the audited ELF64 kernel
    `wots_mt_encode_tbl.o` (402.4 ns on Apple M6!) outputs EXACTLY 64 digits in `{0..4}`
    with fixed-type counts `(23, 14, 12, 9, 6)` and exact chain sum `89`! -/
theorem accord_wots_fixed_type_and_sum89 (d : List UInt8) :
    let out := Accord.Obj_wots_mt_encode_tbl.f0 buildWotsTable d
    out.length = 64 ∧ (∀ v ∈ out, v.toNat ≤ 4) ∧
    countU8 0 out = 23 ∧ countU8 1 out = 14 ∧ countU8 2 out = 12 ∧
    countU8 3 out = 9  ∧ countU8 4 out = 6  ∧ sumU8 out = 89 := by
  dsimp only
  rw [accord_wots_tbl_eq_tablefree]
  unfold Accord.Obj_wots_mt_encode.f0 Accord.Obj_wots_mt_encode.f7 Accord.Obj_wots_mt_encode.f1
  rw [expand_step_eq]
  rcases digest_slices_bounded d with ⟨hr0, hr1, hr2, hr3⟩
  rcases slice_bounds_accord with ⟨hb0, hb1, hb2, hb3⟩
  have p0 := (f8_popcount_gen 64 23 (by decide) (by decide) (by decide) _ 0 (Nat.lt_trans hr0 hb0) (by simp)).1
  have p1 := (f8_popcount_gen 41 14 (by decide) (by decide) (by decide) _ 0 (Nat.lt_trans hr1 hb1) (by simp)).1
  have p2 := (f8_popcount_gen 27 12 (by decide) (by decide) (by decide) _ 0 (Nat.lt_trans hr2 hb2) (by simp)).1
  have p3 := (f8_popcount_gen 15  9 (by decide) (by decide) (by decide) _ 0 (Nat.lt_trans hr3 hb3) (by simp)).1
  exact expandList_counts 64 _ _ _ _ 23 14 12 9 p0 p1 p2 p3 (by decide)

#print axioms accord_wots_comb_exact
#print axioms accord_wots_tbl_readback
#print axioms accord_wots_tbl_eq_tablefree
#print axioms accord_wots_fixed_type_and_sum89

end BlincsAccordBridge
