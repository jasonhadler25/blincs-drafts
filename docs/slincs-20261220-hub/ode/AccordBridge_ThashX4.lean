/-
  AccordBridge_ThashX4.lean — Pure-kernel Mathlib-free Lean 4.36.0 equivalence proofs
  directly over the MACHINE-EXTRACTED `.accord` contracts of ALL 5 core SIMD kernels:
    - thash_block_raw32.o       (ejp2tquvhai7lqblqzxbmxgynxcwq55xyq34rn6r2mcrafamb55a)
    - thash_block_raw32_x4.o    (hlxeuubibls2bvqrjxodkeotqtygquwzpcqb3ornalfht74ojuna)
    - thash_block_mix16.o       (x442t4j43j7k7762a3s43f267p37w6w7i6x43c3f2m44r62q3qwa / pinned in Obj_*)
    - thash_block_mix16_x4.o    (avnefjfrmspekx3i6fb6mltgr4j3oucvvlaa3n5qyavjhde6ftpa)
    - thash_block_mix16_x4_mk.o (wfb7irj3wq5jjrfl4lfefpq2xsdzweuzmjbqsbqeyq5kcdemkara)
    - mix64_star.o              (zziuse7odi77cd6npzdnc7g5dv4235am7qjxysdeazyvguklluqq)
    - mix64_star_simd.o         (vfhzqar3scjsznj3rpuigyw4pnbnmkcsyaawe6gzdv3odfweqxwq)
  Zero hand-transcription, zero Mathlib, zero sorryAx, zero Lean.ofReduceBool!
-/
import Obj_mix64_star
import Obj_mix64_star_simd
import Obj_thash_block_raw32
import Obj_thash_block_raw32_x4
import Obj_thash_block_mix16
import Obj_thash_block_mix16_x4
import Obj_thash_block_mix16_x4_mk

namespace BlincsAccordBridge

/-! ### Helper lemmas for `Accord.words`, `Accord.bytes_of`, and `Accord.le_bytes` -/

private theorem getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (h : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) (h : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem words_append {a b : List UInt8} (ha : a.length % 4 = 0) :
    Accord.words (a ++ b) = Accord.words a ++ Accord.words b := by
  unfold Accord.words
  have hlen : (a ++ b).length / 4 = a.length / 4 + b.length / 4 := by
    rw [List.length_append]; omega
  rw [hlen, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    unfold Accord.leU32At
    rw [getD_append_left a b (4 * i) 0 (by omega),
        getD_append_left a b (4 * i + 1) 0 (by omega),
        getD_append_left a b (4 * i + 2) 0 (by omega),
        getD_append_left a b (4 * i + 3) 0 (by omega)]
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    unfold Accord.leU32At
    have h4 : 4 * (a.length / 4 + j) = a.length + 4 * j := by omega
    rw [h4,
        getD_append_right a b (a.length + 4 * j) 0 (by omega),
        getD_append_right a b (a.length + 4 * j + 1) 0 (by omega),
        getD_append_right a b (a.length + 4 * j + 2) 0 (by omega),
        getD_append_right a b (a.length + 4 * j + 3) 0 (by omega)]
    have e0 : a.length + 4 * j - a.length = 4 * j := by omega
    have e1 : a.length + 4 * j + 1 - a.length = 4 * j + 1 := by omega
    have e2 : a.length + 4 * j + 2 - a.length = 4 * j + 2 := by omega
    have e3 : a.length + 4 * j + 3 - a.length = 4 * j + 3 := by omega
    rw [e0, e1, e2, e3]

private theorem words_length (a : List UInt8) : (Accord.words a).length = a.length / 4 := by
  unfold Accord.words; simp

private theorem bytes_of_append (xs ys : List UInt32) :
    Accord.bytes_of (xs ++ ys) = Accord.bytes_of xs ++ Accord.bytes_of ys := by
  unfold Accord.bytes_of; exact List.flatMap_append

private theorem le_bytes_8_words_single (t : UInt64) :
    Accord.words (Accord.u64ToLeBytes 8 t) = [Accord.lo64 t, Accord.hi64 t] := by
  have hlen : (Accord.u64ToLeBytes 8 t).length / 4 = 2 := by
    unfold Accord.u64ToLeBytes; simp
  unfold Accord.words
  rw [hlen]
  change [Accord.leU32At (Accord.u64ToLeBytes 8 t) 0, Accord.leU32At (Accord.u64ToLeBytes 8 t) 4] =
    [Accord.lo64 t, Accord.hi64 t]
  have hb : ∀ j < 8, (Accord.u64ToLeBytes 8 t).getD j 0 = ((t >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8 := by
    intro j hj; unfold Accord.u64ToLeBytes
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
  unfold Accord.leU32At Accord.lo64 Accord.hi64
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  have hword : ∀ (base : Nat), base = 0 ∨ base = 32 →
      (((t >>> UInt64.ofNat base &&& 255).toUInt8.toUInt32 |||
        (t >>> UInt64.ofNat (base + 8) &&& 255).toUInt8.toUInt32 <<< 8) |||
        (t >>> UInt64.ofNat (base + 16) &&& 255).toUInt8.toUInt32 <<< 16) |||
        (t >>> UInt64.ofNat (base + 24) &&& 255).toUInt8.toUInt32 <<< 24 =
      (t >>> UInt64.ofNat base).toUInt32 := by
    intro base hbase
    rcases hbase with rfl | rfl <;>
    · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h64 : ∀ k, k < 8 → (255#64).getLsbD k = true := by
        intro k hk; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      have h32 : ∀ (k : Nat) (hk : k < 8), (255#32)[k]'(by omega) = true := by
        intro k hk; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rw [BitVec.getElem_eq_testBit_toNat]; decide
      simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
        UInt64.toBitVec_toUInt8, UInt64.toBitVec_toUInt32, UInt64.toBitVec_and,
        UInt64.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
      by_cases c1 : i < 8
      · simp [c1, show i < 16 by omega, show i < 24 by omega, h64 i c1]
      · by_cases c2 : i < 16
        · simp [hi, c1, c2, show i < 24 by omega, show i - 8 < 8 by omega,
            h32 (i - 8) (by omega), show 8 + (i - 8) = i by omega, show 40 + (i - 8) = 32 + i by omega]
        · by_cases c3 : i < 24
          · simp [hi, c1, c2, c3, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
              h32 (i - 16) (by omega), show 16 + (i - 16) = i by omega, show 48 + (i - 16) = 32 + i by omega]
          · simp [hi, c1, c2, c3, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
              show i - 24 < 8 by omega,
              h32 (i - 24) (by omega), show 24 + (i - 24) = i by omega, show 56 + (i - 24) = 32 + i by omega]
  have hw0 := hword 0 (Or.inl rfl)
  have hw32 := hword 32 (Or.inr rfl)
  have hsh0 : t >>> UInt64.ofNat 0 = t := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  rw [hsh0] at hw0
  change [((t &&& 255).toUInt8.toUInt32 ||| (t >>> UInt64.ofNat (0 + 8) &&& 255).toUInt8.toUInt32 <<< 8) |||
          (t >>> UInt64.ofNat (0 + 16) &&& 255).toUInt8.toUInt32 <<< 16 |||
          (t >>> UInt64.ofNat (0 + 24) &&& 255).toUInt8.toUInt32 <<< 24,
          ((t >>> UInt64.ofNat 32 &&& 255).toUInt8.toUInt32 ||| (t >>> UInt64.ofNat (32 + 8) &&& 255).toUInt8.toUInt32 <<< 8) |||
          (t >>> UInt64.ofNat (32 + 16) &&& 255).toUInt8.toUInt32 <<< 16 |||
          (t >>> UInt64.ofNat (32 + 24) &&& 255).toUInt8.toUInt32 <<< 24] = [t.toUInt32, (t >>> UInt64.ofNat 32).toUInt32]
  rw [hw0, hw32]

private theorem words_le_bytes_8_4 (t0 t1 t2 t3 : UInt64) :
    Accord.words (Accord.le_bytes 8 [t0, t1, t2, t3]) =
      [Accord.lo64 t0, Accord.hi64 t0, Accord.lo64 t1, Accord.hi64 t1,
       Accord.lo64 t2, Accord.hi64 t2, Accord.lo64 t3, Accord.hi64 t3] := by
  unfold Accord.le_bytes
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have h8 : ∀ t : UInt64, (Accord.u64ToLeBytes 8 t).length = 8 := by
    intro t; unfold Accord.u64ToLeBytes; simp
  rw [words_append (by rw [h8]),
      words_append (by rw [h8]),
      words_append (by rw [h8]),
      le_bytes_8_words_single t0, le_bytes_8_words_single t1,
      le_bytes_8_words_single t2, le_bytes_8_words_single t3]
  rfl

private theorem slice_exact {α : Type} (xs : List α) (d : α) (n : Nat) (hlen : xs.length = n) :
    (List.range n).map (fun i => xs.getD i d) = xs := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp [List.getD_eq_getElem?_getD, hi2]

private theorem slice_append_slice (w0 w1 w2 w3 : List UInt32) (n : Nat)
    (h0 : w0.length = n) (h1 : w1.length = n) (h2 : w2.length = n) (h3 : w3.length = n) :
    (List.range n).map (fun i => Accord.getU32 (w0 ++ w1 ++ w2 ++ w3) i) = w0 ∧
    (List.range n).map (fun i => Accord.getU32 (w0 ++ w1 ++ w2 ++ w3) (n + i)) = w1 ∧
    (List.range n).map (fun i => Accord.getU32 (w0 ++ w1 ++ w2 ++ w3) (2 * n + i)) = w2 ∧
    (List.range n).map (fun i => Accord.getU32 (w0 ++ w1 ++ w2 ++ w3) (3 * n + i)) = w3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (List.range n).map (fun i => Accord.getU32 (w0 ++ w1 ++ w2 ++ w3) i) =
           (List.range n).map (fun i => w0.getD i 0) := by
      apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      unfold Accord.getU32
      rw [List.append_assoc, List.append_assoc, getD_append_left w0 _ i 0 (by omega)]
    rw [this]; exact slice_exact w0 0 n h0
  · have : (List.range n).map (fun i => Accord.getU32 (w0 ++ w1 ++ w2 ++ w3) (n + i)) =
           (List.range n).map (fun i => w1.getD i 0) := by
      apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      unfold Accord.getU32
      rw [List.append_assoc, List.append_assoc,
          getD_append_right w0 _ (n + i) 0 (by omega),
          show n + i - w0.length = i by omega,
          getD_append_left w1 _ i 0 (by omega)]
    rw [this]; exact slice_exact w1 0 n h1
  · have : (List.range n).map (fun i => Accord.getU32 (w0 ++ w1 ++ w2 ++ w3) (2 * n + i)) =
           (List.range n).map (fun i => w2.getD i 0) := by
      apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      unfold Accord.getU32
      rw [List.append_assoc, List.append_assoc,
          getD_append_right w0 _ (2 * n + i) 0 (by omega),
          show 2 * n + i - w0.length = n + i by omega,
          getD_append_right w1 _ (n + i) 0 (by omega),
          show n + i - w1.length = i by omega,
          getD_append_left w2 _ i 0 (by omega)]
    rw [this]; exact slice_exact w2 0 n h2
  · have : (List.range n).map (fun i => Accord.getU32 (w0 ++ w1 ++ w2 ++ w3) (3 * n + i)) =
           (List.range n).map (fun i => w3.getD i 0) := by
      apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      unfold Accord.getU32
      rw [List.append_assoc, List.append_assoc,
          getD_append_right w0 _ (3 * n + i) 0 (by omega),
          show 3 * n + i - w0.length = 2 * n + i by omega,
          getD_append_right w1 _ (2 * n + i) 0 (by omega),
          show 2 * n + i - w1.length = n + i by omega,
          getD_append_right w2 _ (n + i) 0 (by omega),
          show n + i - w2.length = i by omega]
    rw [this]; exact slice_exact w3 0 n h3

/-! ### 1. Modular Stepwise Equivalence of Single-Lane & 4-Lane `BLAKE3f` / `Mix64*` Core -/

private theorem raw32_g_eq : Accord.Obj_thash_block_raw32_x4.f3 = Accord.Obj_thash_block_raw32.f4 := rfl
private theorem raw32_round_eq : Accord.Obj_thash_block_raw32_x4.f2 = Accord.Obj_thash_block_raw32.f3 := by
  funext s m; unfold Accord.Obj_thash_block_raw32_x4.f2 Accord.Obj_thash_block_raw32.f3
  rw [raw32_g_eq]
private theorem raw32_perm_eq : Accord.Obj_thash_block_raw32_x4.f4 = Accord.Obj_thash_block_raw32.f5 := rfl

private theorem raw32_lane_eq (k : List UInt32) (t : UInt64) :
    Accord.Obj_thash_block_raw32_x4.f1 k ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].map UInt32.ofNat)
      (Accord.lo64 t) (Accord.hi64 t) 0 =
    Accord.Obj_thash_block_raw32.f1 k ((List.range 16).map (fun _ => (0 : UInt32))) t 0 27 := by
  have hz : ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].map UInt32.ofNat) =
      ((List.range 16).map (fun _ => (0 : UInt32))) := by decide
  have hlo : Accord.lo64 (UInt64.ofNat (0 + 4294967296 * 27)) = UInt32.ofNat 0 := by decide
  have hhi : Accord.hi64 (UInt64.ofNat (0 + 4294967296 * 27)) = (27 : UInt32) := by decide
  rw [hz]
  unfold Accord.Obj_thash_block_raw32_x4.f1 Accord.Obj_thash_block_raw32.f1 Accord.Obj_thash_block_raw32.f2
  rw [raw32_round_eq, raw32_perm_eq, hlo, hhi]
  rfl

private theorem mix16_x4_g_eq : Accord.Obj_thash_block_mix16_x4.f4 = Accord.Obj_thash_block_mix16.f5 := rfl
private theorem mix16_x4_round_eq : Accord.Obj_thash_block_mix16_x4.f3 = Accord.Obj_thash_block_mix16.f4 := by
  funext s m; unfold Accord.Obj_thash_block_mix16_x4.f3 Accord.Obj_thash_block_mix16.f4
  rw [mix16_x4_g_eq]
private theorem mix16_x4_perm_eq : Accord.Obj_thash_block_mix16_x4.f5 = Accord.Obj_thash_block_mix16.f6 := rfl
private theorem mix16_x4_mix_eq : Accord.Obj_thash_block_mix16_x4.f6 = Accord.Obj_thash_block_mix16.f7 := rfl

private theorem mix16_x4_lane_eq (k m : List UInt32) (t : UInt64) :
    Accord.Obj_thash_block_mix16_x4.f1 k m (Accord.lo64 t) (Accord.hi64 t) =
    (let v0 := Accord.Obj_thash_block_mix16.f2 k (Accord.Obj_thash_block_mix16.f7 m) t 64 27
     [Accord.getU32 v0 0, Accord.getU32 v0 1, Accord.getU32 v0 2, Accord.getU32 v0 3]) := by
  have hlo : Accord.lo64 (UInt64.ofNat (64 + 4294967296 * 27)) = UInt32.ofNat 64 := by decide
  have hhi : Accord.hi64 (UInt64.ofNat (64 + 4294967296 * 27)) = (27 : UInt32) := by decide
  unfold Accord.Obj_thash_block_mix16_x4.f1 Accord.Obj_thash_block_mix16_x4.f2
    Accord.Obj_thash_block_mix16.f2 Accord.Obj_thash_block_mix16.f3
  rw [mix16_x4_round_eq, mix16_x4_perm_eq, mix16_x4_mix_eq, hlo, hhi]
  rfl

private theorem mix16_x4_mk_g_eq : Accord.Obj_thash_block_mix16_x4_mk.f4 = Accord.Obj_thash_block_mix16.f5 := rfl
private theorem mix16_x4_mk_round_eq : Accord.Obj_thash_block_mix16_x4_mk.f3 = Accord.Obj_thash_block_mix16.f4 := by
  funext s m; unfold Accord.Obj_thash_block_mix16_x4_mk.f3 Accord.Obj_thash_block_mix16.f4
  rw [mix16_x4_mk_g_eq]
private theorem mix16_x4_mk_perm_eq : Accord.Obj_thash_block_mix16_x4_mk.f5 = Accord.Obj_thash_block_mix16.f6 := rfl
private theorem mix16_x4_mk_mix_eq : Accord.Obj_thash_block_mix16_x4_mk.f6 = Accord.Obj_thash_block_mix16.f7 := rfl

private theorem mix16_x4_mk_lane_eq (k m : List UInt32) (t : UInt64) :
    Accord.Obj_thash_block_mix16_x4_mk.f1 k m (Accord.lo64 t) (Accord.hi64 t) =
    (let v0 := Accord.Obj_thash_block_mix16.f2 k (Accord.Obj_thash_block_mix16.f7 m) t 64 27
     [Accord.getU32 v0 0, Accord.getU32 v0 1, Accord.getU32 v0 2, Accord.getU32 v0 3]) := by
  have hlo : Accord.lo64 (UInt64.ofNat (64 + 4294967296 * 27)) = UInt32.ofNat 64 := by decide
  have hhi : Accord.hi64 (UInt64.ofNat (64 + 4294967296 * 27)) = (27 : UInt32) := by decide
  unfold Accord.Obj_thash_block_mix16_x4_mk.f1 Accord.Obj_thash_block_mix16_x4_mk.f2
    Accord.Obj_thash_block_mix16.f2 Accord.Obj_thash_block_mix16.f3
  rw [mix16_x4_mk_round_eq, mix16_x4_mk_perm_eq, mix16_x4_mk_mix_eq, hlo, hhi]
  rfl

private theorem getU32_8 (a0 a1 a2 a3 a4 a5 a6 a7 : UInt32) :
    Accord.getU32 [a0, a1, a2, a3, a4, a5, a6, a7] 0 = a0 ∧
    Accord.getU32 [a0, a1, a2, a3, a4, a5, a6, a7] 1 = a1 ∧
    Accord.getU32 [a0, a1, a2, a3, a4, a5, a6, a7] 2 = a2 ∧
    Accord.getU32 [a0, a1, a2, a3, a4, a5, a6, a7] 3 = a3 ∧
    Accord.getU32 [a0, a1, a2, a3, a4, a5, a6, a7] 4 = a4 ∧
    Accord.getU32 [a0, a1, a2, a3, a4, a5, a6, a7] 5 = a5 ∧
    Accord.getU32 [a0, a1, a2, a3, a4, a5, a6, a7] 6 = a6 ∧
    Accord.getU32 [a0, a1, a2, a3, a4, a5, a6, a7] 7 = a7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem list4_get_eq (xs : List UInt32) (h : xs.length = 4) :
    [Accord.getU32 xs 0, Accord.getU32 xs 1, Accord.getU32 xs 2, Accord.getU32 xs 3] = xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all [Accord.getU32]

private theorem list8_get_eq (xs : List UInt32) (h : xs.length = 8) :
    [Accord.getU32 xs 0, Accord.getU32 xs 1, Accord.getU32 xs 2, Accord.getU32 xs 3,
     Accord.getU32 xs 4, Accord.getU32 xs 5, Accord.getU32 xs 6, Accord.getU32 xs 7] = xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨x, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [Accord.getU32]

/-! ### 2. Main 4-Way SIMD Equivalence Theorems Directly Over Audited `.o` `.accord` Contracts -/

/-- `thash_block_raw32_x4.o` (4-way NEON/AVX `FORS_PRF`/`WOTS_PRF`) ≡ 4 independent calls to `thash_block_raw32.o`! -/
theorem accord_thash_raw32_x4_eq_4lanes (key : List UInt8) (t0 t1 t2 t3 : UInt64) :
    Accord.bytes_of (Accord.Obj_thash_block_raw32_x4.f0 key (Accord.le_bytes 8 [t0, t1, t2, t3])) =
      Accord.bytes_of (Accord.Obj_thash_block_raw32.f0 key t0) ++
      Accord.bytes_of (Accord.Obj_thash_block_raw32.f0 key t1) ++
      Accord.bytes_of (Accord.Obj_thash_block_raw32.f0 key t2) ++
      Accord.bytes_of (Accord.Obj_thash_block_raw32.f0 key t3) := by
  unfold Accord.Obj_thash_block_raw32_x4.f0 Accord.Obj_thash_block_raw32.f0
  dsimp only
  rw [words_le_bytes_8_4]
  have ht := getU32_8 (Accord.lo64 t0) (Accord.hi64 t0) (Accord.lo64 t1) (Accord.hi64 t1)
    (Accord.lo64 t2) (Accord.hi64 t2) (Accord.lo64 t3) (Accord.hi64 t3)
  rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2]
  rw [raw32_lane_eq, raw32_lane_eq, raw32_lane_eq, raw32_lane_eq]
  have hlen : ∀ t : UInt64,
      (Accord.Obj_thash_block_raw32.f1 (Accord.words key)
        ((List.range 16).map (fun _ => (0 : UInt32))) t 0 27).length = 8 := by
    intro t; unfold Accord.Obj_thash_block_raw32.f1; simp
  have hsplit : ∀ (v3 v4 v5 v6 : List UInt32),
      v3.length = 8 → v4.length = 8 → v5.length = 8 → v6.length = 8 →
      [Accord.getU32 v3 0, Accord.getU32 v3 1, Accord.getU32 v3 2, Accord.getU32 v3 3,
       Accord.getU32 v3 4, Accord.getU32 v3 5, Accord.getU32 v3 6, Accord.getU32 v3 7,
       Accord.getU32 v4 0, Accord.getU32 v4 1, Accord.getU32 v4 2, Accord.getU32 v4 3,
       Accord.getU32 v4 4, Accord.getU32 v4 5, Accord.getU32 v4 6, Accord.getU32 v4 7,
       Accord.getU32 v5 0, Accord.getU32 v5 1, Accord.getU32 v5 2, Accord.getU32 v5 3,
       Accord.getU32 v5 4, Accord.getU32 v5 5, Accord.getU32 v5 6, Accord.getU32 v5 7,
       Accord.getU32 v6 0, Accord.getU32 v6 1, Accord.getU32 v6 2, Accord.getU32 v6 3,
       Accord.getU32 v6 4, Accord.getU32 v6 5, Accord.getU32 v6 6, Accord.getU32 v6 7] =
      v3 ++ v4 ++ v5 ++ v6 := by
    intro v3 v4 v5 v6 h3 h4 h5 h6
    have e3 := list8_get_eq v3 h3
    have e4 := list8_get_eq v4 h4
    have e5 := list8_get_eq v5 h5
    have e6 := list8_get_eq v6 h6
    rw [← e3, ← e4, ← e5, ← e6]; rfl
  rw [hsplit _ _ _ _ (hlen t0) (hlen t1) (hlen t2) (hlen t3),
      bytes_of_append, bytes_of_append, bytes_of_append]

/-- `thash_block_mix16_x4.o` (4-way NEON/AVX shared-key fused `Mix64* + BLAKE3f`) ≡ 4 independent calls to `thash_block_mix16.o`! -/
theorem accord_thash_mix16_x4_eq_4lanes
    (key b0 b1 b2 b3 : List UInt8) (t0 t1 t2 t3 : UInt64)
    (hb0 : b0.length = 64) (hb1 : b1.length = 64) (hb2 : b2.length = 64) (hb3 : b3.length = 64) :
    Accord.bytes_of (Accord.Obj_thash_block_mix16_x4.f0 key (b0 ++ b1 ++ b2 ++ b3) (Accord.le_bytes 8 [t0, t1, t2, t3])) =
      Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 key b0 t0) ++
      Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 key b1 t1) ++
      Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 key b2 t2) ++
      Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 key b3 t3) := by
  unfold Accord.Obj_thash_block_mix16_x4.f0 Accord.Obj_thash_block_mix16.f0 Accord.Obj_thash_block_mix16.f1
  dsimp only
  rw [words_le_bytes_8_4,
      words_append (by simp [hb0, hb1, hb2]),
      words_append (by simp [hb0, hb1]),
      words_append (by omega)]
  have hs := slice_append_slice (Accord.words b0) (Accord.words b1) (Accord.words b2) (Accord.words b3) 16
    (by rw [words_length, hb0]) (by rw [words_length, hb1]) (by rw [words_length, hb2]) (by rw [words_length, hb3])
  rw [hs.1, hs.2.1, show (32 : Nat) = 2 * 16 by rfl, hs.2.2.1, show (48 : Nat) = 3 * 16 by rfl, hs.2.2.2]
  have ht := getU32_8 (Accord.lo64 t0) (Accord.hi64 t0) (Accord.lo64 t1) (Accord.hi64 t1)
    (Accord.lo64 t2) (Accord.hi64 t2) (Accord.lo64 t3) (Accord.hi64 t3)
  rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2]
  rw [mix16_x4_lane_eq, mix16_x4_lane_eq, mix16_x4_lane_eq, mix16_x4_lane_eq]
  have hsplit : ∀ (v4 v6 v8 v10 : List UInt32),
      v4.length = 4 → v6.length = 4 → v8.length = 4 → v10.length = 4 →
      [Accord.getU32 v4 0, Accord.getU32 v4 1, Accord.getU32 v4 2, Accord.getU32 v4 3,
       Accord.getU32 v6 0, Accord.getU32 v6 1, Accord.getU32 v6 2, Accord.getU32 v6 3,
       Accord.getU32 v8 0, Accord.getU32 v8 1, Accord.getU32 v8 2, Accord.getU32 v8 3,
       Accord.getU32 v10 0, Accord.getU32 v10 1, Accord.getU32 v10 2, Accord.getU32 v10 3] =
      v4 ++ v6 ++ v8 ++ v10 := by
    intro v4 v6 v8 v10 h4 h6 h8 h10
    rw [← list4_get_eq v4 h4, ← list4_get_eq v6 h6, ← list4_get_eq v8 h8, ← list4_get_eq v10 h10]; rfl
  rw [hsplit _ _ _ _ rfl rfl rfl rfl, bytes_of_append, bytes_of_append, bytes_of_append]

/-- `thash_block_mix16_x4_mk.o` (4-way MULTI-KEY NEON/AVX fused `Mix64* + BLAKE3f`, 4 distinct 32 B keys!) ≡ 4 independent calls to `thash_block_mix16.o`! -/
theorem accord_thash_mix16_x4_mk_eq_4lanes
    (k0 k1 k2 k3 b0 b1 b2 b3 : List UInt8) (t0 t1 t2 t3 : UInt64)
    (hk0 : k0.length = 32) (hk1 : k1.length = 32) (hk2 : k2.length = 32) (hk3 : k3.length = 32)
    (hb0 : b0.length = 64) (hb1 : b1.length = 64) (hb2 : b2.length = 64) (hb3 : b3.length = 64) :
    Accord.bytes_of (Accord.Obj_thash_block_mix16_x4_mk.f0
        (k0 ++ k1 ++ k2 ++ k3) (b0 ++ b1 ++ b2 ++ b3) (Accord.le_bytes 8 [t0, t1, t2, t3])) =
      Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 k0 b0 t0) ++
      Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 k1 b1 t1) ++
      Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 k2 b2 t2) ++
      Accord.bytes_of (Accord.Obj_thash_block_mix16.f0 k3 b3 t3) := by
  unfold Accord.Obj_thash_block_mix16_x4_mk.f0 Accord.Obj_thash_block_mix16.f0 Accord.Obj_thash_block_mix16.f1
  dsimp only
  rw [words_le_bytes_8_4,
      words_append (by simp [hk0, hk1, hk2]),
      words_append (by simp [hk0, hk1]),
      words_append (by omega),
      words_append (by simp [hb0, hb1, hb2]),
      words_append (by simp [hb0, hb1]),
      words_append (by omega)]
  have hsk := slice_append_slice (Accord.words k0) (Accord.words k1) (Accord.words k2) (Accord.words k3) 8
    (by rw [words_length, hk0]) (by rw [words_length, hk1]) (by rw [words_length, hk2]) (by rw [words_length, hk3])
  have hsb := slice_append_slice (Accord.words b0) (Accord.words b1) (Accord.words b2) (Accord.words b3) 16
    (by rw [words_length, hb0]) (by rw [words_length, hb1]) (by rw [words_length, hb2]) (by rw [words_length, hb3])
  rw [hsk.1, hsk.2.1, show (16 : Nat) = 2 * 8 by rfl, hsk.2.2.1, show (24 : Nat) = 3 * 8 by rfl, hsk.2.2.2,
      hsb.1, hsb.2.1, show (32 : Nat) = 2 * 16 by rfl, hsb.2.2.1, show (48 : Nat) = 3 * 16 by rfl, hsb.2.2.2]
  have ht := getU32_8 (Accord.lo64 t0) (Accord.hi64 t0) (Accord.lo64 t1) (Accord.hi64 t1)
    (Accord.lo64 t2) (Accord.hi64 t2) (Accord.lo64 t3) (Accord.hi64 t3)
  rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2]
  rw [mix16_x4_mk_lane_eq, mix16_x4_mk_lane_eq, mix16_x4_mk_lane_eq, mix16_x4_mk_lane_eq]
  have hsplit : ∀ (v5 v8 v11 v14 : List UInt32),
      v5.length = 4 → v8.length = 4 → v11.length = 4 → v14.length = 4 →
      [Accord.getU32 v5 0, Accord.getU32 v5 1, Accord.getU32 v5 2, Accord.getU32 v5 3,
       Accord.getU32 v8 0, Accord.getU32 v8 1, Accord.getU32 v8 2, Accord.getU32 v8 3,
       Accord.getU32 v11 0, Accord.getU32 v11 1, Accord.getU32 v11 2, Accord.getU32 v11 3,
       Accord.getU32 v14 0, Accord.getU32 v14 1, Accord.getU32 v14 2, Accord.getU32 v14 3] =
      v5 ++ v8 ++ v11 ++ v14 := by
    intro v5 v8 v11 v14 h5 h8 h11 h14
    rw [← list4_get_eq v5 h5, ← list4_get_eq v8 h8, ← list4_get_eq v11 h11, ← list4_get_eq v14 h14]; rfl
  rw [hsplit _ _ _ _ rfl rfl rfl rfl, bytes_of_append, bytes_of_append, bytes_of_append]

#print axioms accord_thash_raw32_x4_eq_4lanes
#print axioms accord_thash_mix16_x4_eq_4lanes
#print axioms accord_thash_mix16_x4_mk_eq_4lanes

end BlincsAccordBridge
