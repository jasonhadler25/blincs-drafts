import KFold

/-!
Formal verification of SLINCS vNext `#150` **Option 1B (Pure Binary Dual-Parity `Pack`)**,
including the universal 64-byte `Pack_2` formula across ALL `N ∈ {128, 144, 160}`:
  • **Serialization convention (little-endian bit/byte order, matching BLAKE3/SLINCS):**
    Byte `b` of a `BitVec (8*n)` occupies bits `8*b .. 8*b+7` (bit 0 = LSB of byte 0),
    `pq = p0 || q0` places `p0` in low bytes `0 .. n-1` and `q0` in bytes `n .. 2n-1`,
    and `rotl_bits`/`rotr_bits` act on this little-endian bit index. All `N=144/160`
    prefix nullity theorems below are proven specifically for this LE layout.
  • `k = 1` (`0x5`, `0x9`):
      N = 128     : Pack_1(x) = rotl_bytes(x,4) || x || rotl_bytes(x,8) || rotl_bytes(x,12)  (64 B)
      N = 144/160 : Pack_1(x) = rotl_bytes(x,4) || x                                         (36/40 B)
  • `k = 2` (`0x6`, `0x7`, `0xA`, `0xB`):
      p0 = L ⊕ rotl_bits(R, 32),   q0 = R ⊕ rotr_bits(L, 1)
      pq = p0 || q0   (2n bytes),  P = 64 - 2n (32, 28, 24 bytes for N = 128, 144, 160; 2n < 2P)
      blk[0..P-1] = XOR-fold of pq modulo P  (single wrap, exact since 2n < 2P for n ∈ {16,18,20})
      blk[P..63]  = L || R  (verbatim; trivial slice left-inverse!)

Scope note on the `(p0, q0)` kernel vs. folded prefix:
  `pack2_universal_pq_kernel_iff` characterizes the exact kernel of the UNFOLDED pair `(p0, q0)`
  (`{(0,0), (allOnes, allOnes)}`), which equals `blk[0..P-1]` verbatim at `N = 128` (`P = 32 = 2n`).
  At `N ∈ {144, 160}`, folding `2n` bytes into `P < 2n` bytes necessarily introduces a two-child
  prefix kernel of dimension `≥ 64` / `≥ 128`; the structural guarantee proven for the actual folded
  64-byte block across ALL THREE `N ∈ {128, 144, 160}` is **exact single-child zero-nullity**
  (`ΔL ≠ 0 → Δblk ≠ 0` and `ΔR ≠ 0 → Δblk ≠ 0`), plus trivial injectivity of `Pack_2` via `L || R`.
-/
namespace SlincsVNext.BinaryDualParity
open SlincsVNext.KFold

/-! ### 1. Exact bit-vector rotation & XOR identities -/

def allOnes (N : Nat) : BitVec N := BitVec.allOnes N
def rotl (N : Nat) (x : BitVec N) (r : Nat) : BitVec N := BitVec.rotateLeft x r
def rotr (N : Nat) (x : BitVec N) (r : Nat) : BitVec N := BitVec.rotateRight x r

private theorem bv_getElem_congr {N : Nat} (x : BitVec N) {a b : Nat}
    (ha : a < N) (hb : b < N) (h : a = b) : x[a]'ha = x[b]'hb := by
  subst h; rfl

theorem rotl_getElem {N : Nat} (hN : 0 < N) (x : BitVec N) (r i : Nat) (hi : i < N) :
    (rotl N x r)[i] = x[(i + N - r % N) % N]'(Nat.mod_lt _ hN) := by
  unfold rotl
  rw [BitVec.getElem_rotateLeft]
  have hm : r % N < N := Nat.mod_lt _ hN
  split
  · rename_i hlt
    exact bv_getElem_congr x _ _ (by
      have h2 : i + N - r % N = N - r % N + i := by omega
      have h3 : N - r % N + i < N := by omega
      rw [h2, Nat.mod_eq_of_lt h3])
  · rename_i hge
    exact bv_getElem_congr x _ _ (by
      have h2 : i + N - r % N = (i - r % N) + N := by omega
      have h3 : i - r % N < N := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt h3])

theorem rotr_eq_rotl {N : Nat} (hN : 0 < N) (x : BitVec N) :
    rotr N x 1 = rotl N x (N - 1) := by
  ext i hi
  unfold rotr
  rw [BitVec.getElem_rotateRight, rotl_getElem hN]
  have hm : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
  by_cases hN1 : N = 1
  · subst hN1
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  · have h1m : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    split
    · rename_i hlt
      exact bv_getElem_congr x _ _ (by
        have hlt' : i < N - 1 := by rwa [h1m] at hlt
        rw [hm, h1m]
        have h2 : i + N - (N - 1) = 1 + i := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)])
    · rename_i hge
      exact bv_getElem_congr x _ _ (by
        have hge' : ¬ i < N - 1 := by rwa [h1m] at hge
        rw [hm, h1m]
        have h2 : i + N - (N - 1) = N := by omega
        rw [h2, Nat.mod_self]; omega)

theorem rotl_xor {N : Nat} (x y : BitVec N) (r : Nat) :
    rotl N (x ^^^ y) r = rotl N x r ^^^ rotl N y r := by
  ext i hi
  simp only [rotl, BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  split <;> rfl

theorem rotl_add {N : Nat} (hN : 0 < N) (x : BitVec N) (r1 r2 : Nat) :
    rotl N (rotl N x r1) r2 = rotl N x (r1 + r2) := by
  ext i hi
  rw [rotl_getElem hN, rotl_getElem hN, rotl_getElem hN]
  have hm1 : r1 % N < N := Nat.mod_lt _ hN
  have hm2 : r2 % N < N := Nat.mod_lt _ hN
  refine bv_getElem_congr x _ _ ?_
  have h2 : ((i + N - r2 % N) % N + N - r1 % N) % N =
            ((i + N - r2 % N) + (N - r1 % N)) % N := by
    have ha : (i + N - r2 % N) % N + N - r1 % N = (i + N - r2 % N) % N + (N - r1 % N) := by omega
    rw [ha, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h2]
  have h3 : (i + N - r2 % N) + (N - r1 % N) = i + 2 * N - (r1 % N + r2 % N) := by omega
  rw [h3]
  by_cases hsum : r1 % N + r2 % N < N
  · have hr : (r1 + r2) % N = r1 % N + r2 % N := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hsum]
    rw [hr]
    have : i + 2 * N - (r1 % N + r2 % N) = (i + N - (r1 % N + r2 % N)) + N := by omega
    rw [this, Nat.add_mod_right]
  · have hr : (r1 + r2) % N = r1 % N + r2 % N - N := by
      rw [Nat.add_mod]
      have hs : r1 % N + r2 % N = (r1 % N + r2 % N - N) + N := by omega
      conv => lhs; rw [hs]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hr]
    have : i + 2 * N - (r1 % N + r2 % N) = i + N - (r1 % N + r2 % N - N) := by omega
    rw [this]

theorem rotl_inj {N : Nat} (hN : 0 < N) (r : Nat) {x y : BitVec N}
    (h : rotl N x r = rotl N y r) : x = y := by
  have hinv : ∀ z : BitVec N, rotl N (rotl N z r) (N - r % N) = z := by
    intro z; ext i hi
    rw [rotl_add hN, rotl_getElem hN]
    have hm : r % N < N := Nat.mod_lt _ hN
    have h0 : (r + (N - r % N)) % N = 0 := by
      have : r + (N - r % N) = (r / N + 1) * N := by
        have := Nat.div_add_mod r N
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r / N)]; omega
      rw [this, Nat.mul_mod_left]
    exact bv_getElem_congr z _ _ (by rw [h0]; simp [Nat.add_mod_right, Nat.mod_eq_of_lt hi])
  have h1 := congrArg (fun z => rotl N z (N - r % N)) h
  rwa [hinv, hinv] at h1

theorem rotl_zero_eq {N : Nat} (hN : 0 < N) (r : Nat) : rotl N (0 : BitVec N) r = 0 := by
  ext i hi; rw [rotl_getElem hN]; simp

theorem bv_xor_eq_zero_iff {N : Nat} (x y : BitVec N) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h; ext i hi
    have h1 := congrArg (fun v : BitVec N => v[i]) h
    simp only [BitVec.getElem_xor] at h1
    cases hx : x[i] <;> cases hy : y[i] <;> simp_all
  · intro h; subst h; ext i hi; simp

/-! ### 2. `Pack_1` (`0x5`, `0x9`): injectivity & full block activation -/

def pack1_128 (x : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  (rotl 128 x 32, x, rotl 128 x 64, rotl 128 x 96)

def pack1_narrow {N : Nat} (x : BitVec N) : BitVec N × BitVec N :=
  (rotl N x 32, x)

theorem pack1_128_injective {x y : BitVec 128} (h : pack1_128 x = pack1_128 y) : x = y :=
  congrArg (fun t => t.2.1) h

theorem pack1_narrow_injective {N : Nat} {x y : BitVec N}
    (h : pack1_narrow x = pack1_narrow y) : x = y :=
  congrArg Prod.snd h

theorem pack1_128_all_four_active {x y : BitVec 128} (hne : x ≠ y) :
    (pack1_128 x).1 ≠ (pack1_128 y).1 ∧
    (pack1_128 x).2.1 ≠ (pack1_128 y).2.1 ∧
    (pack1_128 x).2.2.1 ≠ (pack1_128 y).2.2.1 ∧
    (pack1_128 x).2.2.2 ≠ (pack1_128 y).2.2.2 := by
  refine ⟨?_, hne, ?_, ?_⟩
  · intro h; exact hne (rotl_inj (by decide) 32 h)
  · intro h; exact hne (rotl_inj (by decide) 64 h)
  · intro h; exact hne (rotl_inj (by decide) 96 h)

theorem pack1_narrow_both_active {N : Nat} (hN : 0 < N) {x y : BitVec N} (hne : x ≠ y) :
    (pack1_narrow x).1 ≠ (pack1_narrow y).1 ∧ (pack1_narrow x).2 ≠ (pack1_narrow y).2 :=
  ⟨fun h => hne (rotl_inj hN 32 h), hne⟩

/-! ### 3. Universal 64-byte `Pack_2` (`0x6`, `0x7`, `0xA`, `0xB`):
  `p0 = L ⊕ rotl(R, 32)`, `q0 = R ⊕ rotr(L, 1)`, `blk[0..P-1] = fold_P(p0 || q0)`, `blk[P..63] = L || R` -/

def parity0 {N : Nat} (L R : BitVec N) : BitVec N := L ^^^ rotl N R 32
def parityQ {N : Nat} (L R : BitVec N) : BitVec N := R ^^^ rotr N L 1

/-- Fixed points of a coprime cyclic rotation on `BitVec N` are ONLY `0` and `allOnes`. -/
theorem rotl_coprime_fixed_iff {N s : Nat} (hN : 0 < N) (hcop : Nat.Coprime s N) (x : BitVec N) :
    rotl N x s = x ↔ x = 0 ∨ x = allOnes N := by
  constructor
  · intro hfix
    have hstep : ∀ k : Nat, ∀ i (hi : i < N),
        x[(i + k * s) % N]'(Nat.mod_lt _ hN) = x[i] := by
      intro k
      induction k with
      | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]
      | succ k ih =>
          intro i hi
          have hrot := congrArg (fun v : BitVec N => v[(i + (k + 1) * s) % N]'(Nat.mod_lt _ hN)) hfix
          rw [rotl_getElem hN] at hrot
          have hidx : ((i + (k + 1) * s) % N + N - s % N) % N = (i + k * s) % N := by
            have hm : s % N < N := Nat.mod_lt _ hN
            have h1 : (i + (k + 1) * s) % N + N - s % N =
                      (i + (k + 1) * s) % N + (N - s % N) := by omega
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : i + (k + 1) * s + (N - s % N) = (i + k * s) + (s / N + 1) * N := by
              have := Nat.div_add_mod s N
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (s / N)]; omega
            rw [h2, Nat.add_mul_mod_self_right]
          have hprev : x[(i + (k + 1) * s) % N]'(Nat.mod_lt _ hN) =
                       x[(i + k * s) % N]'(Nat.mod_lt _ hN) := by
            rw [← hrot]; exact bv_getElem_congr x _ _ hidx
          rw [hprev, ih i hi]
    have hconst : ∀ i (hi : i < N), x[i] = x[0]'hN := by
      intro i hi
      have hdvd_sub : ∀ {x y : Nat}, x ≤ y → x % N = y % N → N ∣ (y - x) := by
        intro x y hle hmod
        refine ⟨y / N - x / N, ?_⟩
        have hx := Nat.div_add_mod x N
        have hy := Nat.div_add_mod y N
        have hq : x / N ≤ y / N := Nat.div_le_div_right hle
        rw [Nat.mul_sub_left_distrib]
        omega
      have hinj : ∀ a b : Fin N, (a.val * s) % N = (b.val * s) % N → a = b := by
        intro a b hab
        apply Fin.ext
        by_cases hle : a.val ≤ b.val
        · have hd : N ∣ (b.val - a.val) * s := by
            rw [Nat.sub_mul]
            exact hdvd_sub (Nat.mul_le_mul_right s hle) hab
          have hdiv : N ∣ (b.val - a.val) := hcop.symm.dvd_of_dvd_mul_right hd
          have h0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
          omega
        · have hd : N ∣ (a.val - b.val) * s := by
            rw [Nat.sub_mul]
            exact hdvd_sub (Nat.mul_le_mul_right s (by omega)) hab.symm
          have hdiv : N ∣ (a.val - b.val) := hcop.symm.dvd_of_dvd_mul_right hd
          have h0 : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
          omega
      let f : Fin N → Fin N := fun k => ⟨(k.val * s) % N, Nat.mod_lt _ hN⟩
      have hf_inj : Function.Injective f := fun a b h => hinj a b (congrArg Fin.val h)
      have hmap_nodup : ∀ {α β : Type} (g : α → β), Function.Injective g →
          ∀ l : List α, l.Nodup → (l.map g).Nodup := by
        intro α β g hg l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a t ih =>
            intro hnd
            simp only [List.map_cons, List.nodup_cons] at hnd ⊢
            refine ⟨?_, ih hnd.2⟩
            intro hm
            rw [List.mem_map] at hm
            obtain ⟨b, hb, hgb⟩ := hm
            exact hnd.1 (hg hgb ▸ hb)
      have hsurj : ∃ k : Fin N, f k = ⟨i, hi⟩ := by
        let img := (List.finRange N).map f
        have hnd : img.Nodup := hmap_nodup f hf_inj (List.finRange N) (List.nodup_finRange N)
        refine Classical.byContradiction fun hnot => ?_
        have hmem : ⟨i, hi⟩ ∉ img := by
          intro hm; rw [List.mem_map] at hm
          obtain ⟨k, _, hk⟩ := hm; exact hnot ⟨k, hk⟩
        have hnd2 : (⟨i, hi⟩ :: img).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
        have hsub : ∀ z ∈ (⟨i, hi⟩ :: img), z ∈ List.finRange N := fun z _ => List.mem_finRange z
        have hlen_le : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
            l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
          intro α _ l1
          induction l1 with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons a t ih =>
              intro l2 hnd1 hsub1
              rw [List.nodup_cons] at hnd1
              have ha : a ∈ l2 := hsub1 a (by simp)
              have hsub' : ∀ z ∈ t, z ∈ l2.erase a := by
                intro z hz
                have hne : z ≠ a := fun he => hnd1.1 (he ▸ hz)
                exact (List.mem_erase_of_ne hne).mpr (hsub1 z (by simp [hz]))
              have hrec := ih (l2.erase a) hnd1.2 hsub'
              have her : (l2.erase a).length + 1 = l2.length := by
                rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
              simp only [List.length_cons]; omega
        have hbad := hlen_le (⟨i, hi⟩ :: img) (List.finRange N) hnd2 hsub
        simp only [List.length_cons, img, List.length_map, List.length_finRange] at hbad
        omega
      obtain ⟨k, hk⟩ := hsurj
      have hval : (0 + k.val * s) % N = i := by
        simpa [f] using congrArg Fin.val hk
      have hs := hstep k.val 0 hN
      rw [← hs]; exact bv_getElem_congr x _ _ hval.symm
    cases hb : x[0]'hN with
    | false => left; ext i hi; rw [hconst i hi, hb]; simp
    | true  => right; ext i hi; rw [hconst i hi, hb]; simp [allOnes]
  · intro h
    rcases h with rfl | rfl
    · exact rotl_zero_eq hN s
    · ext i hi; rw [rotl_getElem hN]; simp [allOnes]

/-- **Crown Jewel Option 1B Universal Kernel Theorem:** For EVERY bit-width `N` with
`gcd(31, N) = 1` (covering ALL THREE `N ∈ {128, 144, 160}`), both `p0 = L ⊕ rotl(R, 32)`
and `q0 = R ⊕ rotr(L, 1)` stay unchanged under `(L, R) ↦ (L', R')` IF AND ONLY IF
`(L', R') = (L, R)` or `(L', R') = (L ⊕ allOnes, R ⊕ allOnes)`. -/
theorem pack2_universal_pq_kernel_iff {N : Nat} (hN : 0 < N) (hcop : Nat.Coprime 31 N)
    (L R L' R' : BitVec N) :
    (parity0 L' R' = parity0 L R ∧ parityQ L' R' = parityQ L R) ↔
    ((L' = L ∧ R' = R) ∨ (L' = L ^^^ allOnes N ∧ R' = R ^^^ allOnes N)) := by
  let dL := L' ^^^ L
  let dR := R' ^^^ R
  have hdL : L' = L ^^^ dL := by
    ext i hi; simp [dL, BitVec.getElem_xor]; cases L[i] <;> cases L'[i] <;> rfl
  have hdR : R' = R ^^^ dR := by
    ext i hi; simp [dR, BitVec.getElem_xor]; cases R[i] <;> cases R'[i] <;> rfl
  have hp0 : parity0 L' R' = parity0 L R ↔ dL = rotl N dR 32 := by
    unfold parity0; rw [hdL, hdR, rotl_xor]
    constructor
    · intro h; ext i hi
      have h1 := congrArg (fun v : BitVec N => v[i]) h
      simp only [BitVec.getElem_xor] at h1
      generalize L[i] = a at h1; generalize dL[i] = b at h1 ⊢
      generalize (rotl N R 32)[i] = c at h1; generalize (rotl N dR 32)[i] = d at h1 ⊢
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all
    · intro h; rw [h]; ext i hi; simp only [BitVec.getElem_xor]
      generalize L[i] = a; generalize (rotl N R 32)[i] = c; generalize (rotl N dR 32)[i] = d
      cases a <;> cases c <;> cases d <;> rfl
  have hq0 : parityQ L' R' = parityQ L R ↔ dR = rotl N dL (N - 1) := by
    unfold parityQ; rw [rotr_eq_rotl hN, rotr_eq_rotl hN, hdL, hdR, rotl_xor]
    constructor
    · intro h; ext i hi
      have h1 := congrArg (fun v : BitVec N => v[i]) h
      simp only [BitVec.getElem_xor] at h1
      generalize R[i] = a at h1; generalize dR[i] = b at h1 ⊢
      generalize (rotl N L (N - 1))[i] = c at h1; generalize (rotl N dL (N - 1))[i] = d at h1 ⊢
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all
    · intro h; rw [h]; ext i hi; simp only [BitVec.getElem_xor]
      generalize R[i] = a; generalize (rotl N L (N - 1))[i] = c; generalize (rotl N dL (N - 1))[i] = d
      cases a <;> cases c <;> cases d <;> rfl
  rw [hp0, hq0]
  have hrot_iff : (dL = rotl N dR 32 ∧ dR = rotl N dL (N - 1)) ↔
                  (dL = rotl N dR 32 ∧ rotl N dR 31 = dR) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1, rotl_add hN] at h2
      have hsame : rotl N dR (32 + (N - 1)) = rotl N dR 31 := by
        ext i hi; rw [rotl_getElem hN, rotl_getElem hN]
        have : (32 + (N - 1)) % N = 31 % N := by
          have : 32 + (N - 1) = 31 + N := by omega
          rw [this, Nat.add_mod_right]
        exact bv_getElem_congr dR _ _ (by rw [this])
      rw [hsame] at h2; exact h2.symm
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1, rotl_add hN]
      have hsame : rotl N dR (32 + (N - 1)) = rotl N dR 31 := by
        ext i hi; rw [rotl_getElem hN, rotl_getElem hN]
        have : (32 + (N - 1)) % N = 31 % N := by
          have : 32 + (N - 1) = 31 + N := by omega
          rw [this, Nat.add_mod_right]
        exact bv_getElem_congr dR _ _ (by rw [this])
      rw [hsame]; exact h2.symm
  rw [hrot_iff, rotl_coprime_fixed_iff hN hcop]
  constructor
  · rintro ⟨h1, h0 | ha⟩
    · left
      have hdL0 : dL = 0 := by rw [h1, h0, rotl_zero_eq hN]
      exact ⟨(bv_xor_eq_zero_iff L' L).mp hdL0, (bv_xor_eq_zero_iff R' R).mp h0⟩
    · right
      have hrotA : rotl N (allOnes N) 32 = allOnes N := by
        ext i hi; rw [rotl_getElem hN]; simp [allOnes]
      have hdLA : dL = allOnes N := by rw [h1, ha, hrotA]
      exact ⟨by rw [hdL, hdLA], by rw [hdR, ha]⟩
  · rintro (⟨hL', hR'⟩ | ⟨hL', hR'⟩)
    · have h0L : dL = 0 := by simp [dL, hL']
      have h0R : dR = 0 := by simp [dR, hR']
      exact ⟨by rw [h0L, h0R, rotl_zero_eq hN], Or.inl h0R⟩
    · have haL : dL = allOnes N := by
        ext i hi; simp only [dL, hL', BitVec.getElem_xor, allOnes, BitVec.getElem_allOnes]
        cases L[i] <;> rfl
      have haR : dR = allOnes N := by
        ext i hi; simp only [dR, hR', BitVec.getElem_xor, allOnes, BitVec.getElem_allOnes]
        cases R[i] <;> rfl
      have hrotA : rotl N (allOnes N) 32 = allOnes N := by
        ext i hi; rw [rotl_getElem hN]; simp [allOnes]
      exact ⟨by rw [haL, haR, hrotA], Or.inr haR⟩

theorem gcd_31_canonical :
    Nat.Coprime 31 128 ∧ Nat.Coprime 31 144 ∧ Nat.Coprime 31 160 := by
  decide

/-! ### 4. Exact Modulo-`P` Folded 64-Byte `Pack_2` (`P = 64 - 2n`) & Single-Child Nullity Zero -/

def foldPrefixBit {n P : Nat} (p0 q0 : BitVec (8 * n)) (j : Nat) : Bool :=
  let byteIdx := j / 8
  let bitIdx  := j % 8
  let pqBit (k : Nat) : Bool :=
    if h1 : k < 8 * n then p0[k]'h1
    else if h2 : k - 8 * n < 8 * n then q0[k - 8 * n]'h2
    else false
  let b0 := pqBit (8 * byteIdx + bitIdx)
  let b1 := if byteIdx + P < 2 * n then pqBit (8 * (byteIdx + P) + bitIdx) else false
  b0 != b1

def bvOfFn : {w : Nat} → (Fin w → Bool) → BitVec w
  | 0, _ => 0#0
  | w + 1, f => BitVec.cons (f ⟨w, Nat.lt_succ_self w⟩) (bvOfFn fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem getElem_bvOfFn : ∀ {w : Nat} (f : Fin w → Bool) (i : Nat) (hi : i < w),
    (bvOfFn f)[i]'hi = f ⟨i, hi⟩
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, f, i, hi => by
      simp only [bvOfFn, BitVec.getElem_cons]
      split
      · rename_i heq; subst heq; rfl
      · rename_i hne; exact getElem_bvOfFn _ i (by omega)

def foldPrefix {n P : Nat} (L R : BitVec (8 * n)) : BitVec (8 * P) :=
  bvOfFn fun j => foldPrefixBit (n := n) (P := P) (parity0 L R) (parityQ L R) j.val

def pack2_univ {n P : Nat} (L R : BitVec (8 * n)) : BitVec (8 * P) × BitVec (8 * n) × BitVec (8 * n) :=
  (foldPrefix (n := n) (P := P) L R, L, R)

theorem pack2_univ_injective {n P : Nat} {L1 R1 L2 R2 : BitVec (8 * n)}
    (h : pack2_univ (n := n) (P := P) L1 R1 = pack2_univ (n := n) (P := P) L2 R2) :
    L1 = L2 ∧ R1 = R2 :=
  ⟨congrArg (fun t => t.2.1) h, congrArg (fun t => t.2.2) h⟩

theorem parity0_right_zero {N : Nat} (hN : 0 < N) (d : BitVec N) : parity0 d 0 = d := by
  unfold parity0; rw [rotl_zero_eq hN]; ext i hi; simp

theorem parity0_left_zero {N : Nat} (d : BitVec N) : parity0 0 d = rotl N d 32 := by
  unfold parity0; ext i hi; simp

theorem parityQ_right_zero {N : Nat} (hN : 0 < N) (d : BitVec N) : parityQ d 0 = rotl N d (N - 1) := by
  unfold parityQ; rw [rotr_eq_rotl hN]; ext i hi; simp

theorem parityQ_left_zero {N : Nat} (hN : 0 < N) (d : BitVec N) : parityQ 0 d = d := by
  unfold parityQ; rw [rotr_eq_rotl hN, rotl_zero_eq hN]; ext i hi; simp

theorem foldPrefix_xor {n P : Nat} (hN : 0 < 8 * n) (L1 R1 L2 R2 : BitVec (8 * n)) :
    foldPrefix (n := n) (P := P) (L1 ^^^ L2) (R1 ^^^ R2) =
    foldPrefix (n := n) (P := P) L1 R1 ^^^ foldPrefix (n := n) (P := P) L2 R2 := by
  have hp : parity0 (L1 ^^^ L2) (R1 ^^^ R2) = parity0 L1 R1 ^^^ parity0 L2 R2 := by
    unfold parity0; rw [rotl_xor]; ext i hi; simp only [BitVec.getElem_xor]
    cases L1[i] <;> cases L2[i] <;> cases (rotl (8*n) R1 32)[i] <;> cases (rotl (8*n) R2 32)[i] <;> rfl
  have hq : parityQ (L1 ^^^ L2) (R1 ^^^ R2) = parityQ L1 R1 ^^^ parityQ L2 R2 := by
    unfold parityQ; rw [rotr_eq_rotl hN, rotr_eq_rotl hN, rotr_eq_rotl hN, rotl_xor]
    ext i hi; simp only [BitVec.getElem_xor]
    cases R1[i] <;> cases R2[i] <;> cases (rotl (8*n) L1 (8*n-1))[i] <;> cases (rotl (8*n) L2 (8*n-1))[i] <;> rfl
  ext j hj
  unfold foldPrefix
  rw [hp, hq]
  simp only [getElem_bvOfFn, BitVec.getElem_xor, foldPrefixBit]
  have hx : ∀ (a1 a2 b1 b2 : Bool), ((a1 ^^ a2) != (b1 ^^ b2)) = ((a1 != b1) ^^ (a2 != b2)) := by decide
  have hxf : ∀ (a1 a2 : Bool), ((a1 ^^ a2) != false) = ((a1 != false) ^^ (a2 != false)) := by decide
  have hfx : ∀ (b1 b2 : Bool), (false != (b1 ^^ b2)) = ((false != b1) ^^ (false != b2)) := by decide
  by_cases h1 : 8 * (j / 8) + j % 8 < 8 * n <;>
  by_cases h2 : 8 * (j / 8) + j % 8 - 8 * n < 8 * n <;>
  by_cases h3 : j / 8 + P < 2 * n <;>
  by_cases h4 : 8 * (j / 8 + P) + j % 8 < 8 * n <;>
  by_cases h5 : 8 * (j / 8 + P) + j % 8 - 8 * n < 8 * n <;>
  simp only [h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte] <;>
  first | exact hx _ _ _ _ | exact hxf _ _ | exact hfx _ _ | rfl

theorem pack2_128_single_child_activates_prefix (L R L' R' : BitVec 128) :
    (L' ≠ L → foldPrefix (n := 16) (P := 32) L' R ≠ foldPrefix (n := 16) (P := 32) L R) ∧
    (R' ≠ R → foldPrefix (n := 16) (P := 32) L R' ≠ foldPrefix (n := 16) (P := 32) L R) := by
  refine ⟨fun hne heq => hne ?_, fun hne heq => hne ?_⟩
  · ext i hi
    have h1 := congrArg (fun v : BitVec 256 => v[i]'(by omega)) heq
    simp only [foldPrefix, getElem_bvOfFn, foldPrefixBit] at h1
    have hc1 : 8 * (i / 8) + i % 8 = i := by omega
    have hc2 : ¬ (i / 8 + 32 < 32) := by omega
    simp only [hc1, hi, hc2, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at h1
    simp only [parity0, BitVec.getElem_xor] at h1
    cases hL' : L'[i] <;> cases hL : L[i] <;> cases hR : (rotl 128 R 32)[i] <;> simp_all
  · ext i hi
    have h1 := congrArg (fun v : BitVec 256 => v[128 + i]'(by omega)) heq
    simp only [foldPrefix, getElem_bvOfFn, foldPrefixBit] at h1
    have hc1 : 8 * ((128 + i) / 8) + (128 + i) % 8 = 128 + i := by omega
    have hc2 : ¬ (128 + i < 128) := by omega
    have hc3 : 128 + i - 128 = i := by omega
    have hc4 : ¬ ((128 + i) / 8 + 32 < 32) := by omega
    simp only [hc1, hc2, hc3, hi, hc4, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at h1
    simp only [parityQ, BitVec.getElem_xor] at h1
    cases hR' : R'[i] <;> cases hR : R[i] <;> cases hL : (rotr 128 L 1)[i] <;> simp_all

theorem pack2_144_single_child_activates_prefix (L R L' R' : BitVec 144) :
    (L' ≠ L → foldPrefix (n := 18) (P := 28) L' R ≠ foldPrefix (n := 18) (P := 28) L R) ∧
    (R' ≠ R → foldPrefix (n := 18) (P := 28) L R' ≠ foldPrefix (n := 18) (P := 28) L R) := by
  have hL0 : ∀ d : BitVec 144, foldPrefix (n := 18) (P := 28) d 0 = 0 → d = 0 := by
    intro d hd
    have hpos : ∀ i (hi : i < 144), 1 ≤ i → i < 64 → d[i]'hi = false := by
      intro i hi h1i h64
      have hidx : 144 + (i - 1) < 224 := by omega
      have h1 := congrArg (fun v : BitVec 224 => v[144 + (i - 1)]'hidx) hd
      unfold foldPrefix at h1
      rw [parity0_right_zero (by decide), parityQ_right_zero (by decide)] at h1
      simp only [getElem_bvOfFn, foldPrefixBit] at h1
      have hc1 : 8 * ((144 + (i - 1)) / 8) + (144 + (i - 1)) % 8 = 144 + (i - 1) := by omega
      have hc2 : ¬ (144 + (i - 1) < 144) := by omega
      have hc3 : 144 + (i - 1) - 144 = i - 1 := by omega
      have hc4 : i - 1 < 144 := by omega
      have hc5 : ¬ ((144 + (i - 1)) / 8 + 28 < 36) := by omega
      simp only [hc1, hc2, hc3, hc4, hc5, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at h1
      rw [rotl_getElem (by decide)] at h1
      have hval := bv_getElem_congr d (by omega : (i - 1 + 144 - 143 % 144) % 144 < 144) hi (by omega)
      rw [hval] at h1; simpa using h1
    ext i hi
    by_cases hhi : 64 ≤ i
    · have h1 := congrArg (fun v : BitVec 224 => v[i]'(by omega)) hd
      unfold foldPrefix at h1
      rw [parity0_right_zero (by decide), parityQ_right_zero (by decide)] at h1
      simp only [getElem_bvOfFn, foldPrefixBit] at h1
      have hc1 : 8 * (i / 8) + i % 8 = i := by omega
      have hc2 : ¬ (i / 8 + 28 < 36) := by omega
      simp only [hc1, hi, hc2, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at h1
      simpa using h1
    · by_cases h0 : i = 0
      · subst h0
        have hbit := congrArg (fun v : BitVec 224 => v[63]'(by decide)) hd
        unfold foldPrefix at hbit
        rw [parity0_right_zero (by decide), parityQ_right_zero (by decide)] at hbit
        simp only [getElem_bvOfFn, foldPrefixBit] at hbit
        have hc1 : 8 * (63 / 8) + 63 % 8 = 63 := by decide
        have hc2 : 63 < 8 * 18 := by decide
        have hc3 : 63 / 8 + 28 < 2 * 18 := by decide
        have hc4 : 8 * (63 / 8 + 28) + 63 % 8 = 287 := by decide
        have hc5 : ¬ (287 < 8 * 18) := by decide
        have hc6 : 287 - 8 * 18 = 143 := by decide
        have hc7 : 143 < 8 * 18 := by decide
        simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, ↓reduceDIte, ↓reduceIte] at hbit
        have h63 : d[63]'(by decide) = false := hpos 63 (by decide) (by decide) (by decide)
        rw [rotl_getElem (by decide)] at hbit
        have hval := bv_getElem_congr d (by decide : (143 + 8 * 18 - (8 * 18 - 1) % (8 * 18)) % (8 * 18) < 144) (by decide : 0 < 144) (by decide)
        rw [hval, h63] at hbit; simpa using hbit
      · simpa using hpos i hi (by omega) (by omega)
  have hR0 : ∀ d : BitVec 144, foldPrefix (n := 18) (P := 28) 0 d = 0 → d = 0 := by
    intro d hd
    ext i hi
    by_cases hlo : i < 80
    · have h1 := congrArg (fun v : BitVec 224 => v[144 + i]'(by omega)) hd
      unfold foldPrefix at h1
      rw [parity0_left_zero, parityQ_left_zero (by decide)] at h1
      simp only [getElem_bvOfFn, foldPrefixBit] at h1
      have hc1 : 8 * ((144 + i) / 8) + (144 + i) % 8 = 144 + i := by omega
      have hc2 : ¬ (144 + i < 144) := by omega
      have hc3 : 144 + i - 144 = i := by omega
      have hc4 : ¬ ((144 + i) / 8 + 28 < 36) := by omega
      simp only [hc1, hc2, hc3, hi, hc4, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at h1
      simpa using h1
    · have hmid : ∀ k (hk : k < 144), 80 ≤ k → k < 112 → d[k]'hk = false := by
        intro k hk h1 h2
        have hpos : k + 32 < 144 := by omega
        have hbit := congrArg (fun v : BitVec 224 => v[k + 32]'(by omega)) hd
        unfold foldPrefix at hbit
        rw [parity0_left_zero, parityQ_left_zero (by decide)] at hbit
        simp only [getElem_bvOfFn, foldPrefixBit] at hbit
        have hc1 : 8 * ((k + 32) / 8) + (k + 32) % 8 = k + 32 := by omega
        have hc2 : ¬ ((k + 32) / 8 + 28 < 36) := by omega
        simp only [hc1, hpos, hc2, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hbit
        rw [rotl_getElem (by decide)] at hbit
        have hval := bv_getElem_congr d (by omega : (k + 32 + 8 * 18 - 32 % (8 * 18)) % (8 * 18) < 144) hk (by omega)
        rw [hval] at hbit; simpa using hbit
      by_cases hlt112 : i < 112
      · simpa using hmid i hi (by omega) hlt112
      · let j := i - 112
        have hbit := congrArg (fun v : BitVec 224 => v[j]'(by omega)) hd
        unfold foldPrefix at hbit
        rw [parity0_left_zero, parityQ_left_zero (by decide)] at hbit
        simp only [getElem_bvOfFn, foldPrefixBit] at hbit
        have hc1 : 8 * (j / 8) + j % 8 = j := by omega
        have hc2 : j < 144 := by omega
        have hc3 : j / 8 + 28 < 36 := by omega
        have hc4 : 8 * (j / 8 + 28) + j % 8 = 224 + j := by omega
        have hc5 : ¬ (224 + j < 144) := by omega
        have hc6 : 224 + j - 144 = 80 + j := by omega
        have hc7 : 80 + j < 144 := by omega
        simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, ↓reduceDIte, ↓reduceIte] at hbit
        rw [rotl_getElem (by decide)] at hbit
        have hzero80 : d[80 + j]'hc7 = false := hmid (80 + j) hc7 (by omega) (by omega)
        have hval := bv_getElem_congr d (by omega : (j + 8 * 18 - 32 % (8 * 18)) % (8 * 18) < 144) hi (by omega)
        rw [hval, hzero80] at hbit; simpa using hbit
  refine ⟨fun hne heq => hne ?_, fun hne heq => hne ?_⟩
  · have hz : foldPrefix (n := 18) (P := 28) (L' ^^^ L) 0 = 0 := by
      have hsub := congrArg (fun v => v ^^^ foldPrefix (n := 18) (P := 28) L R) heq
      rw [← foldPrefix_xor (by decide)] at hsub
      have hrr : R ^^^ R = 0 := (bv_xor_eq_zero_iff R R).mpr rfl
      rw [hrr, (bv_xor_eq_zero_iff _ _).mpr rfl] at hsub; exact hsub
    exact (bv_xor_eq_zero_iff L' L).mp (hL0 _ hz)
  · have hz : foldPrefix (n := 18) (P := 28) 0 (R' ^^^ R) = 0 := by
      have hsub := congrArg (fun v => v ^^^ foldPrefix (n := 18) (P := 28) L R) heq
      rw [← foldPrefix_xor (by decide)] at hsub
      have hll : L ^^^ L = 0 := (bv_xor_eq_zero_iff L L).mpr rfl
      rw [hll, (bv_xor_eq_zero_iff _ _).mpr rfl] at hsub; exact hsub
    exact (bv_xor_eq_zero_iff R' R).mp (hR0 _ hz)

theorem pack2_160_single_child_activates_prefix (L R L' R' : BitVec 160) :
    (L' ≠ L → foldPrefix (n := 20) (P := 24) L' R ≠ foldPrefix (n := 20) (P := 24) L R) ∧
    (R' ≠ R → foldPrefix (n := 20) (P := 24) L R' ≠ foldPrefix (n := 20) (P := 24) L R) := by
  have hL0 : ∀ d : BitVec 160, foldPrefix (n := 20) (P := 24) d 0 = 0 → d = 0 := by
    intro d hd
    have hhi : ∀ i (hi : i < 160), 128 ≤ i → d[i]'hi = false := by
      intro i hi h128
      have hbit := congrArg (fun v : BitVec 192 => v[i]'(by omega)) hd
      unfold foldPrefix at hbit
      rw [parity0_right_zero (by decide), parityQ_right_zero (by decide)] at hbit
      simp only [getElem_bvOfFn, foldPrefixBit] at hbit
      have hc1 : 8 * (i / 8) + i % 8 = i := by omega
      have hc2 : ¬ (i / 8 + 24 < 40) := by omega
      simp only [hc1, hi, hc2, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hbit
      simpa using hbit
    have hq0 : ∀ i (hi : i < 160), 1 ≤ i → i ≤ 32 → d[i]'hi = false := by
      intro i hi h1 h32
      have hj : 160 + (i - 1) < 192 := by omega
      have hbit := congrArg (fun v : BitVec 192 => v[160 + (i - 1)]'hj) hd
      unfold foldPrefix at hbit
      rw [parity0_right_zero (by decide), parityQ_right_zero (by decide)] at hbit
      simp only [getElem_bvOfFn, foldPrefixBit] at hbit
      have hc1 : 8 * ((160 + (i - 1)) / 8) + (160 + (i - 1)) % 8 = 160 + (i - 1) := by omega
      have hc2 : ¬ (160 + (i - 1) < 160) := by omega
      have hc3 : 160 + (i - 1) - 160 = i - 1 := by omega
      have hc4 : i - 1 < 160 := by omega
      have hc5 : ¬ ((160 + (i - 1)) / 8 + 24 < 40) := by omega
      simp only [hc1, hc2, hc3, hc4, hc5, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hbit
      rw [rotl_getElem (by decide)] at hbit
      have hval := bv_getElem_congr d (by omega : (i - 1 + 160 - 159 % 160) % 160 < 160) hi (by omega)
      rw [hval] at hbit; simpa using hbit
    have hfold : ∀ j (hj : j < 128), d[j]'(by omega) = d[(j + 33) % 160]'(by omega) := by
      intro j hj
      have hbit := congrArg (fun v : BitVec 192 => v[j]'(by omega)) hd
      unfold foldPrefix at hbit
      rw [parity0_right_zero (by decide), parityQ_right_zero (by decide)] at hbit
      simp only [getElem_bvOfFn, foldPrefixBit] at hbit
      have hc1 : 8 * (j / 8) + j % 8 = j := by omega
      have hc2 : j < 160 := by omega
      have hc3 : j / 8 + 24 < 40 := by omega
      have hc4 : 8 * (j / 8 + 24) + j % 8 = 192 + j := by omega
      have hc5 : ¬ (192 + j < 160) := by omega
      have hc6 : 192 + j - 160 = 32 + j := by omega
      have hc7 : 32 + j < 160 := by omega
      simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, ↓reduceDIte, ↓reduceIte] at hbit
      rw [rotl_getElem (by decide)] at hbit
      have hval := bv_getElem_congr d
        (by omega : (32 + j + 8 * 20 - (8 * 20 - 1) % (8 * 20)) % (8 * 20) < 160)
        (by omega : (j + 33) % 160 < 160) (by omega)
      rw [hval] at hbit
      have hz : (0 : BitVec 192)[j]'(by omega) = false := by simp
      rw [hz] at hbit
      cases ha : d[j]'hc2 <;> cases hb : d[(j + 33) % 160]'(by omega) <;> simp [ha, hb] at hbit ⊢
    -- Step down from [128..159] -> [95..126] -> [62..93] -> [29..60], then wrap: 0 -> 127 -> 94 -> 61!
    have h95 : ∀ i (hi : i < 160), 95 ≤ i → i ≤ 126 → d[i]'hi = false := by
      intro i hi h1 h2
      rw [hfold i (by omega)]
      have hmod : (i + 33) % 160 = i + 33 := Nat.mod_eq_of_lt (by omega)
      rw [bv_getElem_congr d _ (by omega : i + 33 < 160) hmod]
      exact hhi (i + 33) (by omega) (by omega)
    have h62 : ∀ i (hi : i < 160), 62 ≤ i → i ≤ 93 → d[i]'hi = false := by
      intro i hi h1 h2
      rw [hfold i (by omega)]
      have hmod : (i + 33) % 160 = i + 33 := Nat.mod_eq_of_lt (by omega)
      rw [bv_getElem_congr d _ (by omega : i + 33 < 160) hmod]
      exact h95 (i + 33) (by omega) (by omega) (by omega)
    have h29 : ∀ i (hi : i < 160), 29 ≤ i → i ≤ 60 → d[i]'hi = false := by
      intro i hi h1 h2
      rw [hfold i (by omega)]
      have hmod : (i + 33) % 160 = i + 33 := Nat.mod_eq_of_lt (by omega)
      rw [bv_getElem_congr d _ (by omega : i + 33 < 160) hmod]
      exact h62 (i + 33) (by omega) (by omega) (by omega)
    have h0  : d[0]'(by decide)   = false := by rw [hfold 0 (by decide)]; exact h29 33 (by decide) (by decide) (by decide)
    have h127 : d[127]'(by decide) = false := by rw [hfold 127 (by decide)]; exact h0
    have h94  : d[94]'(by decide)  = false := by rw [hfold 94 (by decide)]; exact h127
    have h61  : d[61]'(by decide)  = false := by rw [hfold 61 (by decide)]; exact h94
    ext i hi
    have hzero : (0 : BitVec 160)[i]'hi = false := by simp
    rw [hzero]
    by_cases c0 : i = 0
    · subst c0; exact h0
    · by_cases c1 : i ≤ 32
      · exact hq0 i hi (by omega) c1
      · by_cases c2 : i ≤ 60
        · exact h29 i hi (by omega) c2
        · by_cases c3 : i = 61
          · subst c3; exact h61
          · by_cases c4 : i ≤ 93
            · exact h62 i hi (by omega) c4
            · by_cases c5 : i = 94
              · subst c5; exact h94
              · by_cases c6 : i ≤ 126
                · exact h95 i hi (by omega) c6
                · by_cases c7 : i = 127
                  · subst c7; exact h127
                  · exact hhi i hi (by omega)
  have hR0 : ∀ d : BitVec 160, foldPrefix (n := 20) (P := 24) 0 d = 0 → d = 0 := by
    intro d hd
    have h0_31 : ∀ i (hi : i < 160), i < 32 → d[i]'hi = false := by
      intro i hi h32
      have hbit := congrArg (fun v : BitVec 192 => v[160 + i]'(by omega)) hd
      unfold foldPrefix at hbit
      rw [parity0_left_zero, parityQ_left_zero (by decide)] at hbit
      simp only [getElem_bvOfFn, foldPrefixBit] at hbit
      have hc1 : 8 * ((160 + i) / 8) + (160 + i) % 8 = 160 + i := by omega
      have hc2 : ¬ (160 + i < 160) := by omega
      have hc3 : 160 + i - 160 = i := by omega
      have hc4 : ¬ ((160 + i) / 8 + 24 < 40) := by omega
      simp only [hc1, hc2, hc3, hi, hc4, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hbit
      simpa using hbit
    have h96_127 : ∀ i (hi : i < 160), 96 ≤ i → i < 128 → d[i]'hi = false := by
      intro i hi h1 h2
      have hbit := congrArg (fun v : BitVec 192 => v[i + 32]'(by omega)) hd
      unfold foldPrefix at hbit
      rw [parity0_left_zero, parityQ_left_zero (by decide)] at hbit
      simp only [getElem_bvOfFn, foldPrefixBit] at hbit
      have hc1 : 8 * ((i + 32) / 8) + (i + 32) % 8 = i + 32 := by omega
      have hc2 : i + 32 < 160 := by omega
      have hc3 : ¬ ((i + 32) / 8 + 24 < 40) := by omega
      simp only [hc1, hc2, hc3, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hbit
      rw [rotl_getElem (by decide)] at hbit
      have hval := bv_getElem_congr d (by omega : (i + 32 + 8 * 20 - 32 % (8 * 20)) % (8 * 20) < 160) hi (by omega)
      rw [hval] at hbit; simpa using hbit
    have hfold : ∀ j (hj : j < 128), d[(j + 128) % 160]'(by omega) = d[32 + j]'(by omega) := by
      intro j hj
      have hbit := congrArg (fun v : BitVec 192 => v[j]'(by omega)) hd
      unfold foldPrefix at hbit
      rw [parity0_left_zero, parityQ_left_zero (by decide)] at hbit
      simp only [getElem_bvOfFn, foldPrefixBit] at hbit
      have hc1 : 8 * (j / 8) + j % 8 = j := by omega
      have hc2 : j < 160 := by omega
      have hc3 : j / 8 + 24 < 40 := by omega
      have hc4 : 8 * (j / 8 + 24) + j % 8 = 192 + j := by omega
      have hc5 : ¬ (192 + j < 160) := by omega
      have hc6 : 192 + j - 160 = 32 + j := by omega
      have hc7 : 32 + j < 160 := by omega
      simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, ↓reduceDIte, ↓reduceIte] at hbit
      rw [rotl_getElem (by decide)] at hbit
      have hval := bv_getElem_congr d
        (by omega : (j + 8 * 20 - 32 % (8 * 20)) % (8 * 20) < 160)
        (by omega : (j + 128) % 160 < 160) (by omega)
      rw [hval] at hbit
      have hz : (0 : BitVec 192)[j]'(by omega) = false := by simp
      rw [hz] at hbit
      cases ha : d[(j + 128) % 160]'(by omega) <;> cases hb : d[32 + j]'hc7 <;> simp [ha, hb] at hbit ⊢
    have h64_95 : ∀ i (hi : i < 160), 64 ≤ i → i < 96 → d[i]'hi = false := by
      intro i hi h1 h2
      have hf := hfold (i - 32) (by omega)
      have hm1 : (i - 32 + 128) % 160 = i - 64 := by omega
      have hm2 : 32 + (i - 32) = i := by omega
      rw [bv_getElem_congr d _ (by omega : i - 64 < 160) hm1, bv_getElem_congr d _ hi hm2] at hf
      rw [← hf]; exact h0_31 (i - 64) (by omega) (by omega)
    have h128_159 : ∀ i (hi : i < 160), 128 ≤ i → d[i]'hi = false := by
      intro i hi h1
      have hf := hfold (i - 32) (by omega)
      have hm1 : (i - 32 + 128) % 160 = i - 64 := by omega
      have hm2 : 32 + (i - 32) = i := by omega
      rw [bv_getElem_congr d _ (by omega : i - 64 < 160) hm1, bv_getElem_congr d _ hi hm2] at hf
      rw [← hf]; exact h64_95 (i - 64) (by omega) (by omega) (by omega)
    have h32_63 : ∀ i (hi : i < 160), 32 ≤ i → i < 64 → d[i]'hi = false := by
      intro i hi h1 h2
      have hf := hfold (i - 32) (by omega)
      have hm1 : (i - 32 + 128) % 160 = i + 96 := by omega
      have hm2 : 32 + (i - 32) = i := by omega
      rw [bv_getElem_congr d _ (by omega : i + 96 < 160) hm1, bv_getElem_congr d _ hi hm2] at hf
      rw [← hf]; exact h128_159 (i + 96) (by omega) (by omega)
    ext i hi
    by_cases c1 : i < 32
    · simpa using h0_31 i hi c1
    · by_cases c2 : i < 64
      · simpa using h32_63 i hi (by omega) c2
      · by_cases c3 : i < 96
        · simpa using h64_95 i hi (by omega) c3
        · by_cases c4 : i < 128
          · simpa using h96_127 i hi (by omega) c4
          · simpa using h128_159 i hi (by omega)
  refine ⟨fun hne heq => hne ?_, fun hne heq => hne ?_⟩
  · have hz : foldPrefix (n := 20) (P := 24) (L' ^^^ L) 0 = 0 := by
      have hsub := congrArg (fun v => v ^^^ foldPrefix (n := 20) (P := 24) L R) heq
      rw [← foldPrefix_xor (by decide)] at hsub
      have hrr : R ^^^ R = 0 := (bv_xor_eq_zero_iff R R).mpr rfl
      rw [hrr, (bv_xor_eq_zero_iff _ _).mpr rfl] at hsub; exact hsub
    exact (bv_xor_eq_zero_iff L' L).mp (hL0 _ hz)
  · have hz : foldPrefix (n := 20) (P := 24) 0 (R' ^^^ R) = 0 := by
      have hsub := congrArg (fun v => v ^^^ foldPrefix (n := 20) (P := 24) L R) heq
      rw [← foldPrefix_xor (by decide)] at hsub
      have hll : L ^^^ L = 0 := (bv_xor_eq_zero_iff L L).mpr rfl
      rw [hll, (bv_xor_eq_zero_iff _ _).mpr rfl] at hsub; exact hsub
    exact (bv_xor_eq_zero_iff R' R).mp (hR0 _ hz)

/-- Contrast: why plain `p0 || L || R` (without folding `q0`) leaked 47.95σ at `N=144` / 15.95σ at `N=160`. -/
theorem plain_p0_bypass_exists {N : Nat} (L R δ : BitVec N) (hδ : δ ≠ 0) :
    let L' := L ^^^ rotl N δ 32
    let R' := R ^^^ δ
    (L', R') ≠ (L, R) ∧ parity0 L' R' = parity0 L R := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h; apply hδ
    have hR := congrArg Prod.snd h
    ext i hi
    have h1 := congrArg (fun v : BitVec N => v[i]) hR
    simp only [BitVec.getElem_xor] at h1
    cases hRi : R[i] <;> cases hdi : δ[i] <;> simp_all
  · unfold parity0; rw [rotl_xor]; ext i hi
    simp only [BitVec.getElem_xor]
    cases L[i] <;> cases (rotl N δ 32)[i] <;> cases (rotl N R 32)[i] <;> rfl

/-! ### 5. Pure binary odd-carry fold (`k = 2`), `Pack_2` extraction & exact Option 1B counts -/

theorem binFold_calls_eq_pred {m : Nat} (hm : 1 ≤ m) : kCalls 2 m = m - 1 := by
  unfold kCalls; split <;> omega

def binPackComp {B Blk : Type} (pack2 : B → B → Blk) (comp : Nat → Blk → B) (dflt : B)
    (st : Nat) (g : List B) : B :=
  match g with | [a, b] => comp st (pack2 a b) | _ => dflt

theorem binFold_pack2_collision_extract {B Blk : Type} (pack2 : B → B → Blk)
    (hpack_inj : ∀ a1 b1 a2 b2, pack2 a1 b1 = pack2 a2 b2 → a1 = a2 ∧ b1 = b2)
    (comp : Nat → Blk → B) (dflt : B) (s : Nat) (xs ys : List B)
    (hlen : xs.length = ys.length) (h2 : 2 ≤ xs.length) (hne : xs ≠ ys)
    (heq : kFold (binPackComp pack2 comp dflt) 2 (by decide) dflt s xs =
           kFold (binPackComp pack2 comp dflt) 2 (by decide) dflt s ys) :
    ∃ st L' R' L R, s ≤ st ∧ st < s + (xs.length - 1) ∧
      kTrace (binPackComp pack2 comp dflt) 2 (by decide) s ys st = some [L, R] ∧
      (L', R') ≠ (L, R) ∧
      pack2 L' R' ≠ pack2 L R ∧
      comp st (pack2 L' R') = comp st (pack2 L R) := by
  let cf := binPackComp pack2 comp dflt
  obtain ⟨st, g', g, hs1, hs2, htr, hgl2, hglk, hg'l, hdiff, hcol⟩ :=
    kFold_collision_extract cf 2 (by decide) dflt s xs ys hlen h2 hne heq
  have hg_len : g.length = 2 := by omega
  have hg'_len : g'.length = 2 := by omega
  rcases g with _ | ⟨L, _ | ⟨R, _ | _⟩⟩ <;> simp at hg_len
  rcases g' with _ | ⟨L', _ | ⟨R', _ | _⟩⟩ <;> simp at hg'_len
  have hst_lt : st < s + (xs.length - 1) := by rwa [binFold_calls_eq_pred (by omega)] at hs2
  have hpair_ne : (L', R') ≠ (L, R) := by
    intro hp; apply hdiff; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl
  have hpack_ne : pack2 L' R' ≠ pack2 L R := fun h => hpair_ne (by
    obtain ⟨h1, h2⟩ := hpack_inj _ _ _ _ h; exact Prod.ext h1 h2)
  exact ⟨st, L', R', L, R, hs1, hst_lt, htr, hpair_ne, hpack_ne, hcol⟩

/-- Concrete instantiation of `binFold_pack2_collision_extract` at the actual universal 64-byte
`pack2_univ` (`blk[0..P-1] || L || R`) for any `(n, P)` (specifically `(16,32), (18,28), (20,24)`). -/
theorem binFold_pack2_univ_collision_extract {n P : Nat}
    (comp : Nat → BitVec (8 * P) × BitVec (8 * n) × BitVec (8 * n) → BitVec (8 * n))
    (dflt : BitVec (8 * n)) (s : Nat) (xs ys : List (BitVec (8 * n)))
    (hlen : xs.length = ys.length) (h2 : 2 ≤ xs.length) (hne : xs ≠ ys)
    (heq : kFold (binPackComp (pack2_univ (n := n) (P := P)) comp dflt) 2 (by decide) dflt s xs =
           kFold (binPackComp (pack2_univ (n := n) (P := P)) comp dflt) 2 (by decide) dflt s ys) :
    ∃ st L' R' L R, s ≤ st ∧ st < s + (xs.length - 1) ∧
      kTrace (binPackComp (pack2_univ (n := n) (P := P)) comp dflt) 2 (by decide) s ys st = some [L, R] ∧
      (L', R') ≠ (L, R) ∧
      pack2_univ (n := n) (P := P) L' R' ≠ pack2_univ (n := n) (P := P) L R ∧
      comp st (pack2_univ (n := n) (P := P) L' R') = comp st (pack2_univ (n := n) (P := P) L R) :=
  binFold_pack2_collision_extract (pack2_univ (n := n) (P := P))
    (fun _ _ _ _ h => pack2_univ_injective h) comp dflt s xs ys hlen h2 hne heq

theorem option1B_exact_counts_and_widths :
    (kCalls 2 16 = 15 ∧ kCalls 2 64 = 63 ∧
     kCalls 3 16 = 8  ∧ kCalls 3 64 = 32 ∧
     (15 + 1 * 63) - (8 + 1 * 32) = 38 ∧
     (15 + 2 * 63) - (8 + 2 * 32) = 69 ∧
     (15 + 3 * 63) - (8 + 3 * 32) = 100 ∧
     (15 + 3 * 63) - (5 + 3 * 21) = 136 ∧
     560 + 136 = 696 ∧
     240832 + 10 + 512 * 42 = 262346 ∧
     5079039 + 16384 * 42 = 5767167) ∧
    (kCalls 2 18 = 17 ∧ kCalls 2 72 = 71 ∧ kCalls 2 81 = 80 ∧
     kCalls 2 18 < 2 ^ 5 ∧ kCalls 2 81 < 2 ^ 7 ∧ 2 ^ 6 ≤ kCalls 2 72) := by
  decide

/-! ### 6. Unified 1-child specialization via `Pack(x, rotl_bits(x, 64))` (`block_len = 64` everywhere) -/

/-- Collapsing `Pack_1` into universal 64-byte `Pack_2`: `Pack(x, rotl_bits(x, 64))` for `0x5` / `0x9`. -/
def pack1_via_pack2 {n P : Nat} (x : BitVec (8 * n)) :
    BitVec (8 * P) × BitVec (8 * n) × BitVec (8 * n) :=
  pack2_univ (n := n) (P := P) x (rotl (8 * n) x 64)

theorem pack1_via_pack2_injective {n P : Nat} {x y : BitVec (8 * n)}
    (h : pack1_via_pack2 (n := n) (P := P) x = pack1_via_pack2 (n := n) (P := P) y) : x = y :=
  (pack2_univ_injective h).1

private theorem foldPrefix_allOnes_self {n P : Nat} (hn : 0 < n) :
    foldPrefix (n := n) (P := P) (allOnes (8 * n)) (rotl (8 * n) (allOnes (8 * n)) 64) = 0 := by
  have hN : 0 < 8 * n := by omega
  have hrot64 : rotl (8 * n) (allOnes (8 * n)) 64 = allOnes (8 * n) := by
    ext i hi; rw [rotl_getElem hN]; simp [allOnes]
  have hrot32 : rotl (8 * n) (allOnes (8 * n)) 32 = allOnes (8 * n) := by
    ext i hi; rw [rotl_getElem hN]; simp [allOnes]
  have hrotr1 : rotr (8 * n) (allOnes (8 * n)) 1 = allOnes (8 * n) := by
    rw [rotr_eq_rotl hN]; ext i hi; rw [rotl_getElem hN]; simp [allOnes]
  have hp0 : parity0 (allOnes (8 * n)) (rotl (8 * n) (allOnes (8 * n)) 64) = 0 := by
    unfold parity0; rw [hrot64, hrot32]; exact (bv_xor_eq_zero_iff _ _).mpr rfl
  have hq0 : parityQ (allOnes (8 * n)) (rotl (8 * n) (allOnes (8 * n)) 64) = 0 := by
    unfold parityQ; rw [hrot64, hrotr1]; exact (bv_xor_eq_zero_iff _ _).mpr rfl
  unfold foldPrefix; rw [hp0, hq0]
  ext i hi
  simp only [getElem_bvOfFn, foldPrefixBit]
  split <;> simp

private theorem foldPrefix_zero_self {n P : Nat} (hn : 0 < n) :
    foldPrefix (n := n) (P := P) (0 : BitVec (8 * n)) (rotl (8 * n) 0 64) = 0 := by
  have hN : 0 < 8 * n := by omega
  have h0 : rotl (8 * n) (0 : BitVec (8 * n)) 64 = 0 := rotl_zero_eq hN 64
  rw [h0]
  unfold foldPrefix
  have hp0 : parity0 (0 : BitVec (8 * n)) 0 = 0 := by
    unfold parity0; rw [rotl_zero_eq hN]; simp
  have hq0 : parityQ (0 : BitVec (8 * n)) 0 = 0 := by
    unfold parityQ; rw [rotr_eq_rotl hN, rotl_zero_eq hN]; simp
  rw [hp0, hq0]
  ext i hi
  simp only [getElem_bvOfFn, foldPrefixBit]
  split <;> simp

private theorem const_bits_eq_zero_or_allOnes {N : Nat} (hN : 0 < N) (x : BitVec N)
    (hconst : ∀ i (hi : i < N), x[i]'hi = x[0]'hN) : x = 0 ∨ x = allOnes N := by
  cases hx0 : x[0]'hN with
  | false => left; ext i hi; rw [hconst i hi, hx0]; simp
  | true  => right; ext i hi; rw [hconst i hi, hx0]; simp [allOnes]

/-- Exact prefix kernel of `Pack(x, rotl_bits(x, 64))` at `N = 128` (`P = 32`): `{0, 1^128}`. -/
theorem pack1_via_pack2_prefix_kernel_iff_128 (x : BitVec 128) :
    foldPrefix (n := 16) (P := 32) x (rotl 128 x 64) = 0 ↔ x = 0 ∨ x = allOnes 128 := by
  constructor
  · intro hz
    have hpq : parity0 x (rotl 128 x 64) = 0 ∧ parityQ x (rotl 128 x 64) = 0 := by
      constructor
      · ext i hi
        have hb := congrArg (fun v : BitVec 256 => v[i]'(by omega)) hz
        unfold foldPrefix at hb; simp only [getElem_bvOfFn, foldPrefixBit] at hb
        have h1 : 8 * (i / 8) + i % 8 = i := by omega
        have h2 : i < 128 := hi
        have h3 : ¬ (i / 8 + 32 < 32) := by omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hb
        simpa using hb
      · ext i hi
        have hb := congrArg (fun v : BitVec 256 => v[128 + i]'(by omega)) hz
        unfold foldPrefix at hb; simp only [getElem_bvOfFn, foldPrefixBit] at hb
        have h1 : 8 * ((128 + i) / 8) + (128 + i) % 8 = 128 + i := by omega
        have h2 : ¬ (128 + i < 128) := by omega
        have h3 : 128 + i - 128 = i := by omega
        have h4 : ¬ ((128 + i) / 8 + 32 < 32) := by omega
        simp only [h1, h2, h3, hi, h4, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hb
        simpa using hb
    have h0p : parity0 (0 : BitVec 128) 0 = 0 := by
      unfold parity0; rw [rotl_zero_eq (by decide)]; simp
    have h0q : parityQ (0 : BitVec 128) 0 = 0 := by
      unfold parityQ; rw [rotr_eq_rotl (by decide), rotl_zero_eq (by decide)]; simp
    have hker := (pack2_universal_pq_kernel_iff (N := 128) (by decide) gcd_31_canonical.1 0 0 x (rotl 128 x 64)).mp
      ⟨by rw [hpq.1, h0p], by rw [hpq.2, h0q]⟩
    rcases hker with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact Or.inl hx
    · exact Or.inr (by simpa using hx)
  · rintro (rfl | rfl)
    · exact foldPrefix_zero_self (n := 16) (P := 32) (by decide)
    · exact foldPrefix_allOnes_self (n := 16) (P := 32) (by decide)

/-- Exact prefix kernel of `Pack(x, rotl_bits(x, 64))` at `N = 144` (`P = 28`): `{0, 1^144}`. -/
theorem pack1_via_pack2_prefix_kernel_iff_144 (x : BitVec 144) :
    foldPrefix (n := 18) (P := 28) x (rotl 144 x 64) = 0 ↔ x = 0 ∨ x = allOnes 144 := by
  constructor
  · intro hz
    have hp0_eq : ∀ i (hi : i < 144), 64 ≤ i → x[i]'hi = x[(i + 48) % 144]'(by omega) := by
      intro i hi h64
      have hb := congrArg (fun v : BitVec 224 => v[i]'(by omega)) hz
      unfold foldPrefix at hb; simp only [getElem_bvOfFn, foldPrefixBit] at hb
      have h1 : 8 * (i / 8) + i % 8 = i := by omega
      have h2 : ¬ (i / 8 + 28 < 36) := by omega
      simp only [h1, hi, h2, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hb
      unfold parity0 at hb
      rw [BitVec.getElem_xor, rotl_add (by decide), rotl_getElem (by decide)] at hb
      have hidx := bv_getElem_congr x (by omega : (i + 144 - (64 + 32) % 144) % 144 < 144)
        (by omega : (i + 48) % 144 < 144) (by omega)
      rw [hidx] at hb
      have hz0 : (0 : BitVec 224)[i]'(by omega) = false := by simp
      rw [hz0] at hb
      cases ha : x[i]'hi <;> cases hbx : x[(i + 48) % 144]'(by omega) <;> simp [ha, hbx] at hb ⊢
    have hq0_eq : ∀ j (hj : j < 80), x[(j + 80) % 144]'(by omega) = x[j + 1]'(by omega) := by
      intro j hj
      have hb := congrArg (fun v : BitVec 224 => v[144 + j]'(by omega)) hz
      unfold foldPrefix at hb; simp only [getElem_bvOfFn, foldPrefixBit] at hb
      have h1 : 8 * ((144 + j) / 8) + (144 + j) % 8 = 144 + j := by omega
      have h2 : ¬ (144 + j < 144) := by omega
      have h3 : 144 + j - 144 = j := by omega
      have h4 : ¬ ((144 + j) / 8 + 28 < 36) := by omega
      simp only [h1, h2, h3, (by omega : j < 144), h4, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hb
      unfold parityQ at hb
      rw [BitVec.getElem_xor, rotr_eq_rotl (by decide), rotl_getElem (by decide), rotl_getElem (by decide)] at hb
      have hi1 := bv_getElem_congr x (by omega : (j + 144 - 64 % 144) % 144 < 144)
        (by omega : (j + 80) % 144 < 144) (by omega)
      have hi2 := bv_getElem_congr x (by omega : (j + 144 - (144 - 1) % 144) % 144 < 144)
        (by omega : j + 1 < 144) (by omega)
      rw [hi1, hi2] at hb
      have hz0 : (0 : BitVec 224)[144 + j]'(by omega) = false := by simp
      rw [hz0] at hb
      cases ha : x[(j + 80) % 144]'(by omega) <;> cases hbx : x[j + 1]'(by omega) <;> simp [ha, hbx] at hb ⊢
    -- Step 1: x[96+t] = x[t] (t < 48), and x[64+s] = x[16+s] (s < 32)
    have h96 : ∀ t (ht : t < 48), x[96 + t]'(by omega) = x[t]'(by omega) := by
      intro t ht
      have h := hp0_eq (96 + t) (by omega) (by omega)
      have hi := bv_getElem_congr x (by omega : (96 + t + 48) % 144 < 144) (by omega : t < 144) (by omega)
      exact h.trans hi
    have h64 : ∀ s (hs : s < 32), x[64 + s]'(by omega) = x[16 + s]'(by omega) := by
      intro s hs
      have h1 := hp0_eq (64 + s) (by omega) (by omega)
      have hi1 := bv_getElem_congr x (by omega : (64 + s + 48) % 144 < 144) (by omega : 96 + (16 + s) < 144) (by omega)
      exact h1.trans (hi1.trans (h96 (16 + s) (by omega)))
    -- Step 2: x[t] = x[t + 17] for t < 48, and x[t] = x[t + 31] for 1 <= t <= 16, and x[15] = x[1]
    have hstep17 : ∀ t (ht : t < 48), x[t]'(by omega) = x[t + 17]'(by omega) := by
      intro t ht
      have h1 := (h96 t ht).symm
      have hi1 := bv_getElem_congr x (by omega : 96 + t < 144) (by omega : (16 + t + 80) % 144 < 144) (by omega)
      have h2 := hq0_eq (16 + t) (by omega)
      have hi2 := bv_getElem_congr x (by omega : 16 + t + 1 < 144) (by omega : t + 17 < 144) (by omega)
      exact h1.trans (hi1.trans (h2.trans hi2))
    have hstep31 : ∀ t (h1 : 1 ≤ t) (h2 : t ≤ 16), x[t]'(by omega) = x[t + 31]'(by omega) := by
      intro t h1 h2
      have hi0 := bv_getElem_congr x (by omega : t < 144) (by omega : t - 1 + 1 < 144) (by omega)
      have hq := (hq0_eq (t - 1) (by omega)).symm
      have hi1 := bv_getElem_congr x (by omega : (t - 1 + 80) % 144 < 144) (by omega : 64 + (t + 15) < 144) (by omega)
      have hp := h64 (t + 15) (by omega)
      have hi2 := bv_getElem_congr x (by omega : 16 + (t + 15) < 144) (by omega : t + 31 < 144) (by omega)
      exact hi0.trans (hq.trans (hi1.trans (hp.trans hi2)))
    have hstep3 : ∀ t (h1 : 3 ≤ t) (h2 : t ≤ 16), x[t]'(by omega) = x[t - 3]'(by omega) := by
      intro t h1 h2
      have ha := hstep31 t (by omega) h2
      have hi1 := bv_getElem_congr x (by omega : t + 31 < 144) (by omega : t + 14 + 17 < 144) (by omega)
      have hb := (hstep17 (t + 14) (by omega)).symm
      have hi2 := bv_getElem_congr x (by omega : t + 14 < 144) (by omega : t - 3 + 17 < 144) (by omega)
      have hc := (hstep17 (t - 3) (by omega)).symm
      exact ha.trans (hi1.trans (hb.trans (hi2.trans hc)))
    have h15_1 : x[15]'(by decide) = x[1]'(by decide) := by
      have hi0 := bv_getElem_congr x (by decide : 15 < 144) (by decide : (79 + 80) % 144 < 144) (by decide)
      have ha := hq0_eq 79 (by decide)
      have hi1 := bv_getElem_congr x (by decide : 79 + 1 < 144) (by decide : (0 + 80) % 144 < 144) (by decide)
      have hb := hq0_eq 0 (by decide)
      exact hi0.trans (ha.trans (hi1.trans hb))
    have hmod3 : ∀ t (ht : t ≤ 16), x[t]'(by omega) = x[t % 3]'(by omega) := by
      intro t ht
      have aux : ∀ k (hk : k ≤ 16), x[k]'(by omega) = x[k % 3]'(by omega) := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
            intro hk
            by_cases hlt : k < 3
            · exact bv_getElem_congr x (by omega : k < 144) (by omega : k % 3 < 144) (Nat.mod_eq_of_lt hlt).symm
            · have hs := hstep3 k (by omega) hk
              have hrec := ih (k - 3) (by omega) (by omega)
              have hm := bv_getElem_congr x (by omega : (k - 3) % 3 < 144) (by omega : k % 3 < 144) (by omega)
              exact hs.trans (hrec.trans hm)
      exact aux t ht
    have h1_0 : x[1]'(by decide) = x[0]'(by decide) := by
      have h15 := hmod3 15 (by decide)
      exact h15_1.symm.trans h15
    have h2_0 : x[2]'(by decide) = x[0]'(by decide) := by
      have ha := hstep31 2 (by decide) (by decide)
      have hi1 := bv_getElem_congr x (by decide : 2 + 31 < 144) (by decide : 16 + 17 < 144) (by decide)
      have hb := (hstep17 16 (by decide)).symm
      have hc := hmod3 16 (by decide)
      exact ha.trans (hi1.trans (hb.trans (hc.trans h1_0)))
    have h0_16 : ∀ t (ht : t ≤ 16), x[t]'(by omega) = x[0]'(by decide) := by
      intro t ht
      have hm := hmod3 t ht
      have hlt : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hlt with h | h | h
      · exact hm.trans (bv_getElem_congr x (by omega : t % 3 < 144) (by decide : 0 < 144) h)
      · exact hm.trans ((bv_getElem_congr x (by omega : t % 3 < 144) (by decide : 1 < 144) h).trans h1_0)
      · exact hm.trans ((bv_getElem_congr x (by omega : t % 3 < 144) (by decide : 2 < 144) h).trans h2_0)
    have h0_64 : ∀ t (ht : t ≤ 64), x[t]'(by omega) = x[0]'(by decide) := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
          intro ht
          by_cases h16 : t ≤ 16
          · exact h0_16 t h16
          · have hi := bv_getElem_congr x (by omega : t < 144) (by omega : t - 17 + 17 < 144) (by omega)
            exact hi.trans ((hstep17 (t - 17) (by omega)).symm.trans (ih (t - 17) (by omega) (by omega)))
    refine const_bits_eq_zero_or_allOnes (by decide) x fun i hi => ?_
    by_cases c1 : i ≤ 64
    · exact h0_64 i c1
    · by_cases c2 : i < 96
      · have hi1 := bv_getElem_congr x hi (by omega : 64 + (i - 64) < 144) (by omega)
        exact hi1.trans ((h64 (i - 64) (by omega)).trans (h0_64 (16 + (i - 64)) (by omega)))
      · have hi1 := bv_getElem_congr x hi (by omega : 96 + (i - 96) < 144) (by omega)
        exact hi1.trans ((h96 (i - 96) (by omega)).trans (h0_64 (i - 96) (by omega)))
  · rintro (rfl | rfl)
    · exact foldPrefix_zero_self (n := 18) (P := 28) (by decide)
    · exact foldPrefix_allOnes_self (n := 18) (P := 28) (by decide)

/-- Exact prefix kernel of `Pack(x, rotl_bits(x, 64))` at `N = 160` (`P = 24`): `{0, 1^160}`. -/
theorem pack1_via_pack2_prefix_kernel_iff_160 (x : BitVec 160) :
    foldPrefix (n := 20) (P := 24) x (rotl 160 x 64) = 0 ↔ x = 0 ∨ x = allOnes 160 := by
  constructor
  · intro hz
    have hU1 : ∀ t (ht : t < 32), x[128 + t]'(by omega) = x[32 + t]'(by omega) := by
      intro t ht
      have hb := congrArg (fun v : BitVec 192 => v[128 + t]'(by omega)) hz
      unfold foldPrefix at hb; simp only [getElem_bvOfFn, foldPrefixBit] at hb
      have h1 : 8 * ((128 + t) / 8) + (128 + t) % 8 = 128 + t := by omega
      have h2 : 128 + t < 160 := by omega
      have h3 : ¬ ((128 + t) / 8 + 24 < 40) := by omega
      simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hb
      unfold parity0 at hb
      rw [BitVec.getElem_xor, rotl_add (by decide), rotl_getElem (by decide)] at hb
      have hi1 := bv_getElem_congr x (by omega : (128 + t + 160 - (64 + 32) % 160) % 160 < 160)
        (by omega : 32 + t < 160) (by omega)
      rw [hi1] at hb
      have hz0 : (0 : BitVec 192)[128 + t]'(by omega) = false := by simp
      rw [hz0] at hb
      cases ha : x[128 + t]'h2 <;> cases hbx : x[32 + t]'(by omega) <;> simp [ha, hbx] at hb ⊢
    have hU2 : ∀ t (ht : t < 32), x[96 + t]'(by omega) = x[1 + t]'(by omega) := by
      intro t ht
      have hb := congrArg (fun v : BitVec 192 => v[160 + t]'(by omega)) hz
      unfold foldPrefix at hb; simp only [getElem_bvOfFn, foldPrefixBit] at hb
      have h1 : 8 * ((160 + t) / 8) + (160 + t) % 8 = 160 + t := by omega
      have h2 : ¬ (160 + t < 160) := by omega
      have h3 : 160 + t - 160 = t := by omega
      have h4 : ¬ ((160 + t) / 8 + 24 < 40) := by omega
      simp only [h1, h2, h3, (by omega : t < 160), h4, ↓reduceDIte, ↓reduceIte, Bool.bne_false] at hb
      unfold parityQ at hb
      rw [BitVec.getElem_xor, rotr_eq_rotl (by decide), rotl_getElem (by decide), rotl_getElem (by decide)] at hb
      have hi1 := bv_getElem_congr x (by omega : (t + 160 - 64 % 160) % 160 < 160)
        (by omega : 96 + t < 160) (by omega)
      have hi2 := bv_getElem_congr x (by omega : (t + 160 - (160 - 1) % 160) % 160 < 160)
        (by omega : 1 + t < 160) (by omega)
      rw [hi1, hi2] at hb
      have hz0 : (0 : BitVec 192)[160 + t]'(by omega) = false := by simp
      rw [hz0] at hb
      cases ha : x[96 + t]'(by omega) <;> cases hbx : x[1 + t]'(by omega) <;> simp [ha, hbx] at hb ⊢
    have hFold : ∀ k (hk : k < 128),
        (x[k]'(by omega) ^^ x[(k + 64) % 160]'(by omega)) ^^
        (x[(k + 128) % 160]'(by omega) ^^ x[(k + 33) % 160]'(by omega)) = false := by
      intro k hk
      have hb := congrArg (fun v : BitVec 192 => v[k]'(by omega)) hz
      unfold foldPrefix at hb; simp only [getElem_bvOfFn, foldPrefixBit] at hb
      have h1 : 8 * (k / 8) + k % 8 = k := by omega
      have h2 : k < 160 := by omega
      have h3 : k / 8 + 24 < 40 := by omega
      have h4 : 8 * (k / 8 + 24) + k % 8 = 192 + k := by omega
      have h5 : ¬ (192 + k < 160) := by omega
      have h6 : 192 + k - 160 = 32 + k := by omega
      have h7 : 32 + k < 160 := by omega
      simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte, ↓reduceIte] at hb
      unfold parity0 parityQ at hb
      rw [BitVec.getElem_xor, BitVec.getElem_xor, rotl_add (by decide), rotr_eq_rotl (by decide),
          rotl_getElem (by decide), rotl_getElem (by decide), rotl_getElem (by decide)] at hb
      have hi1 := bv_getElem_congr x (by omega : (k + 160 - (64 + 32) % 160) % 160 < 160)
        (by omega : (k + 64) % 160 < 160) (by omega)
      have hi2 := bv_getElem_congr x (by omega : (32 + k + 160 - 64 % 160) % 160 < 160)
        (by omega : (k + 128) % 160 < 160) (by omega)
      have hi3 := bv_getElem_congr x (by omega : (32 + k + 160 - (160 - 1) % 160) % 160 < 160)
        (by omega : (k + 33) % 160 < 160) (by omega)
      rw [hi1, hi2, hi3] at hb
      have hz0 : (0 : BitVec 192)[k]'(by omega) = false := by simp
      rw [hz0] at hb
      cases ha : x[k]'(by omega) <;> cases hb1 : x[(k + 64) % 160]'(by omega) <;>
        cases hc1 : x[(k + 128) % 160]'(by omega) <;> cases hd1 : x[(k + 33) % 160]'(by omega) <;>
        simp [ha, hb1, hc1, hd1] at hb ⊢
    -- Block C (k = 64 + t, t < 32): x[128+t] == x[32+t] cancels => x[64+t] = x[97+t]
    have hC : ∀ t (ht : t < 32), x[64 + t]'(by omega) = x[97 + t]'(by omega) := by
      intro t ht
      have hf := hFold (64 + t) (by omega)
      have hi1 := bv_getElem_congr x (by omega : (64 + t + 64) % 160 < 160) (by omega : 128 + t < 160) (by omega)
      have hi2 := bv_getElem_congr x (by omega : (64 + t + 128) % 160 < 160) (by omega : 32 + t < 160) (by omega)
      have hi3 := bv_getElem_congr x (by omega : (64 + t + 33) % 160 < 160) (by omega : 97 + t < 160) (by omega)
      rw [hi1, hi2, hi3, hU1 t ht] at hf
      cases ha : x[64 + t]'(by omega) <;> cases hb : x[32 + t]'(by omega) <;>
        cases hc : x[97 + t]'(by omega) <;> simp [ha, hb, hc] at hf ⊢
    have h64_30 : ∀ t (ht : t < 31), x[64 + t]'(by omega) = x[2 + t]'(by omega) := by
      intro t ht
      have hc := hC t (by omega)
      have hi1 := bv_getElem_congr x (by omega : 97 + t < 160) (by omega : 96 + (t + 1) < 160) (by omega)
      have hu := hU2 (t + 1) (by omega)
      have hi2 := bv_getElem_congr x (by omega : 1 + (t + 1) < 160) (by omega : 2 + t < 160) (by omega)
      exact hc.trans (hi1.trans (hu.trans hi2))
    have h95 : x[95]'(by decide) = x[32]'(by decide) := by
      have hc := hC 31 (by decide)
      exact hc.trans (hU1 0 (by decide))
    -- Block A ^ Block D (t < 31): x[32 + t] = x[1 + t]
    have h32_30 : ∀ t (ht : t < 31), x[32 + t]'(by omega) = x[1 + t]'(by omega) := by
      intro t ht
      have hA := hFold t (by omega)
      have ha1 := bv_getElem_congr x (by omega : (t + 64) % 160 < 160) (by omega : 64 + t < 160) (by omega)
      have ha2 := bv_getElem_congr x (by omega : (t + 128) % 160 < 160) (by omega : 128 + t < 160) (by omega)
      have ha3 := bv_getElem_congr x (by omega : (t + 33) % 160 < 160) (by omega : 33 + t < 160) (by omega)
      rw [ha1, ha2, ha3, hU1 t (by omega)] at hA
      have hD := hFold (96 + t) (by omega)
      have hd1 := bv_getElem_congr x (by omega : (96 + t + 64) % 160 < 160) (by omega : t < 160) (by omega)
      have hd2 := bv_getElem_congr x (by omega : (96 + t + 128) % 160 < 160) (by omega : 64 + t < 160) (by omega)
      have hd3 := bv_getElem_congr x (by omega : (96 + t + 33) % 160 < 160) (by omega : 128 + (t + 1) < 160) (by omega)
      have hd4 := bv_getElem_congr x (by omega : 32 + (t + 1) < 160) (by omega : 33 + t < 160) (by omega)
      rw [hd1, hd2, hd3, hU2 t (by omega), hU1 (t + 1) (by omega), hd4] at hD
      cases ha : x[t]'(by omega) <;> cases hb : x[64 + t]'(by omega) <;>
        cases hc : x[32 + t]'(by omega) <;> cases hd : x[33 + t]'(by omega) <;>
        cases he : x[1 + t]'(by omega) <;> simp [ha, hb, hc, hd, he] at hA hD ⊢
    -- Plug into Block A (t < 30): x[t] = x[1 + t]
    have hstep : ∀ t (ht : t < 30), x[t]'(by omega) = x[t + 1]'(by omega) := by
      intro t ht
      have hA := hFold t (by omega)
      have ha1 := bv_getElem_congr x (by omega : (t + 64) % 160 < 160) (by omega : 64 + t < 160) (by omega)
      have ha2 := bv_getElem_congr x (by omega : (t + 128) % 160 < 160) (by omega : 128 + t < 160) (by omega)
      have ha3 := bv_getElem_congr x (by omega : (t + 33) % 160 < 160) (by omega : 32 + (t + 1) < 160) (by omega)
      have ha4 := bv_getElem_congr x (by omega : 1 + (t + 1) < 160) (by omega : 2 + t < 160) (by omega)
      have ha5 := bv_getElem_congr x (by omega : 1 + t < 160) (by omega : t + 1 < 160) (by omega)
      rw [ha1, ha2, ha3, hU1 t (by omega), h64_30 t (by omega), h32_30 t (by omega),
          h32_30 (t + 1) (by omega), ha4, ha5] at hA
      cases ha : x[t]'(by omega) <;> cases hb : x[2 + t]'(by omega) <;>
        cases hc : x[t + 1]'(by omega) <;> simp [ha, hb, hc] at hA ⊢
    have h0_30 : ∀ t (ht : t ≤ 30), x[t]'(by omega) = x[0]'(by decide) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih => intro ht; exact (hstep t (by omega)).symm.trans (ih (by omega))
    -- Boundary bits 32, 31, 63
    have hx32 : x[32]'(by decide) = x[0]'(by decide) := by
      have hB30 := hFold 62 (by decide)
      have hb1 := bv_getElem_congr x (by decide : (62 + 64) % 160 < 160) (by decide : 96 + 30 < 160) (by decide)
      have hb2 := bv_getElem_congr x (by decide : (62 + 128) % 160 < 160) (by decide : 30 < 160) (by decide)
      have hb3 := bv_getElem_congr x (by decide : (62 + 33) % 160 < 160) (by decide : 95 < 160) (by decide)
      have hb4 := bv_getElem_congr x (by decide : 62 < 160) (by decide : 32 + 30 < 160) (by decide)
      rw [hb1, hb2, hb3, hb4, h32_30 30 (by decide), hU2 30 (by decide), h95, h0_30 30 (by decide)] at hB30
      cases ha : x[31]'(by decide) <;> cases hb : x[0]'(by decide) <;>
        cases hc : x[32]'(by decide) <;> simp [ha, hb, hc] at hB30 ⊢
    have hx31 : x[31]'(by decide) = x[0]'(by decide) := by
      have hD31 := hFold 127 (by decide)
      have hd0 := bv_getElem_congr x (by decide : 127 < 160) (by decide : 96 + 31 < 160) (by decide)
      have hd1 := bv_getElem_congr x (by decide : (127 + 64) % 160 < 160) (by decide : 31 < 160) (by decide)
      have hd2 := bv_getElem_congr x (by decide : (127 + 128) % 160 < 160) (by decide : 95 < 160) (by decide)
      have hd3 := bv_getElem_congr x (by decide : (127 + 33) % 160 < 160) (by decide : 0 < 160) (by decide)
      rw [hd0, hd1, hd2, hd3, hU2 31 (by decide), h95, hx32] at hD31
      cases ha : x[0]'(by decide) <;> cases hb : x[31]'(by decide) <;> simp [ha, hb] at hD31 ⊢
    have hx63 : x[63]'(by decide) = x[0]'(by decide) := by
      have hA30 := hFold 30 (by decide)
      have ha1 := bv_getElem_congr x (by decide : (30 + 64) % 160 < 160) (by decide : 64 + 30 < 160) (by decide)
      have ha2 := bv_getElem_congr x (by decide : (30 + 128) % 160 < 160) (by decide : 128 + 30 < 160) (by decide)
      have ha3 := bv_getElem_congr x (by decide : (30 + 33) % 160 < 160) (by decide : 63 < 160) (by decide)
      rw [ha1, ha2, ha3, hU1 30 (by decide), h64_30 30 (by decide), h32_30 30 (by decide),
          h0_30 30 (by decide), hx32, hx31] at hA30
      cases ha : x[0]'(by decide) <;> cases hb : x[63]'(by decide) <;> simp [ha, hb] at hA30 ⊢
    have h0_63 : ∀ t (ht : t < 64), x[t]'(by omega) = x[0]'(by decide) := by
      intro t ht
      by_cases c1 : t ≤ 30
      · exact h0_30 t c1
      · by_cases c2 : t = 31
        · subst c2; exact hx31
        · by_cases c3 : t = 63
          · subst c3; exact hx63
          · have hi0 := bv_getElem_congr x (by omega : t < 160) (by omega : 32 + (t - 32) < 160) (by omega)
            have h := hi0.trans (h32_30 (t - 32) (by omega))
            by_cases c4 : 1 + (t - 32) = 31
            · exact h.trans ((bv_getElem_congr x (by omega : 1 + (t - 32) < 160) (by decide : 31 < 160) c4).trans hx31)
            · exact h.trans (h0_30 (1 + (t - 32)) (by omega))
    refine const_bits_eq_zero_or_allOnes (by decide) x fun i hi => ?_
    by_cases c1 : i < 64
    · exact h0_63 i c1
    · by_cases c2 : i < 95
      · have hi0 := bv_getElem_congr x hi (by omega : 64 + (i - 64) < 160) (by omega)
        exact hi0.trans ((h64_30 (i - 64) (by omega)).trans (h0_63 (2 + (i - 64)) (by omega)))
      · by_cases c3 : i = 95
        · subst c3; exact h95.trans hx32
        · by_cases c4 : i < 128
          · have hi0 := bv_getElem_congr x hi (by omega : 96 + (i - 96) < 160) (by omega)
            exact hi0.trans ((hU2 (i - 96) (by omega)).trans (h0_63 (1 + (i - 96)) (by omega)))
          · have hi0 := bv_getElem_congr x hi (by omega : 128 + (i - 128) < 160) (by omega)
            exact hi0.trans ((hU1 (i - 128) (by omega)).trans (h0_63 (32 + (i - 128)) (by omega)))
  · rintro (rfl | rfl)
    · exact foldPrefix_zero_self (n := 20) (P := 24) (by decide)
    · exact foldPrefix_allOnes_self (n := 20) (P := 24) (by decide)

#print axioms pack1_128_injective
#print axioms pack1_128_all_four_active
#print axioms pack1_narrow_both_active
#print axioms pack2_universal_pq_kernel_iff
#print axioms gcd_31_canonical
#print axioms pack2_univ_injective
#print axioms pack2_128_single_child_activates_prefix
#print axioms pack2_144_single_child_activates_prefix
#print axioms pack2_160_single_child_activates_prefix
#print axioms plain_p0_bypass_exists
#print axioms binFold_calls_eq_pred
#print axioms binFold_pack2_collision_extract
#print axioms binFold_pack2_univ_collision_extract
#print axioms option1B_exact_counts_and_widths
#print axioms pack1_via_pack2_injective
#print axioms pack1_via_pack2_prefix_kernel_iff_128
#print axioms pack1_via_pack2_prefix_kernel_iff_144
#print axioms pack1_via_pack2_prefix_kernel_iff_160

end SlincsVNext.BinaryDualParity
