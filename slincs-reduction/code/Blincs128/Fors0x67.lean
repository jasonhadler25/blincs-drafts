/-
  Blincs128.Fors0x67 — Kernel-Checked Exact Binomial FORS Occupancy Proofs for BLINCS-0x67
  (Zero Poisson approximation gap, zero `sorry`, zero `native_decide`, zero custom axioms.)

  Directly addresses Finding 3 from bots working for Ulrich:
  defines the exact repeated-leaf Binomial expectation `forsExactExpectation H k a qs`,
  proves `forsExactExpectation_le_forsBinomUpperBound` end-to-end in the Lean 4 kernel,
  and certifies all 3 canonical locked `SLINCS[Π, N]` profiles (`SLINCS-128`, `SLINCS-144`, `SLINCS-160`,
  universal `[7, 7, 8, 12]`, `H = 34`) at `q_s = 10^9` and `100×` overuse (`q_s = 10^{11}`),
  plus 256-bit vs 128-bit `pk_seed` separation (`U = 10^{15}`, including `ω = 2` triple collision).
-/

namespace Blincs128.Fors0x67

/-- Exact positive rational `num / den` (`den > 0`). -/
structure PosFrac where
  num : Nat
  den : Nat
  den_pos : 0 < den

def PosFrac.le (a b : PosFrac) : Prop := a.num * b.den ≤ b.num * a.den
def PosFrac.lt (a b : PosFrac) : Prop := a.num * b.den < b.num * a.den

theorem PosFrac.le_lt_trans {a b c : PosFrac} (hab : PosFrac.le a b) (hbc : PosFrac.lt b c) :
    PosFrac.lt a c := by
  unfold PosFrac.le at hab
  unfold PosFrac.lt at hbc ⊢
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Nat.mul_lt_mul_of_pos_right hbc a.den_pos
  have h2' : b.num * a.den * c.den < c.num * a.den * b.den := by
    have eq1 : b.num * a.den * c.den = b.num * c.den * a.den := Nat.mul_right_comm _ _ _
    have eq2 : c.num * a.den * b.den = c.num * b.den * a.den := Nat.mul_right_comm _ _ _
    rw [eq1, eq2]; exact h2
  have hlt : a.num * c.den * b.den < c.num * a.den * b.den := by
    have eq0 : a.num * c.den * b.den = a.num * b.den * c.den := Nat.mul_right_comm _ _ _
    rw [eq0]; exact Nat.lt_of_le_of_lt h1 h2'
  exact Nat.lt_of_mul_lt_mul_right hlt

instance (a b : PosFrac) : Decidable (PosFrac.le a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (a b : PosFrac) : Decidable (PosFrac.lt a b) := inferInstanceAs (Decidable (_ < _))

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

def fallingProd (m : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => fallingProd m j * (m - j)

def sumRange (lo hi : Nat) (f : Nat → Nat) : Nat :=
  let rec go (i fuel acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 => go (i + 1) fuel' (acc + f i)
  go lo (hi - lo) 0

/-- Partial binomial expansion `∑_{j=0}^{K} C(m, j) * D^(m - j)`. -/
def binomPartialSum (m D : Nat) : Nat → Nat
  | 0 => D ^ m
  | K + 1 => binomPartialSum m D K + natChoose m (K + 1) * D ^ (m - (K + 1))

theorem natChoose_gt_zero : ∀ a b, a < b → natChoose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
      simp only [natChoose, natChoose_gt_zero a b (by omega), natChoose_gt_zero a (b + 1) (by omega)]

theorem natChoose_self : ∀ n, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [natChoose, natChoose_self n, natChoose_gt_zero n (n + 1) (by omega)]

theorem natChoose_mul_fact_le_pow : ∀ (n r : Nat), natChoose n r * natFact r ≤ n ^ r
  | _, 0 => by simp [natChoose, natFact]
  | 0, r + 1 => by simp [natChoose]
  | n + 1, r + 1 => by
      simp only [natChoose, natFact]
      rw [Nat.add_mul]
      have h1 := natChoose_mul_fact_le_pow n r
      have h2 := natChoose_mul_fact_le_pow n (r + 1)
      have ht1 : natChoose n r * ((r + 1) * natFact r) ≤ (r + 1) * n ^ r := by
        calc natChoose n r * ((r + 1) * natFact r)
            = (r + 1) * (natChoose n r * natFact r) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (natChoose n r) (r + 1), Nat.mul_assoc]
          _ ≤ (r + 1) * n ^ r := Nat.mul_le_mul_left (r + 1) h1
      have hbin : n ^ (r + 1) + (r + 1) * n ^ r ≤ (n + 1) ^ (r + 1) := by
        clear h1 h2 ht1
        induction r with
        | zero => simp
        | succ k ih =>
            have hstep : (n + 1) ^ (k + 2) = (n + 1) ^ (k + 1) * n + (n + 1) ^ (k + 1) := by
              rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
            have hge1 : n ^ (k + 1) ≤ (n + 1) ^ (k + 1) :=
              Nat.pow_le_pow_left (Nat.le_succ n) (k + 1)
            have hmul := Nat.mul_le_mul_right n ih
            rw [Nat.add_mul] at hmul
            have hpow1 : n ^ (k + 1) * n = n ^ (k + 2) := (Nat.pow_succ n (k + 1)).symm
            have hpow2 : (k + 1) * n ^ k * n = (k + 1) * n ^ (k + 1) := by
              rw [Nat.mul_assoc, ← Nat.pow_succ]
            rw [hpow1, hpow2] at hmul
            have hadd : (k + 2) * n ^ (k + 1) = (k + 1) * n ^ (k + 1) + n ^ (k + 1) :=
              Nat.succ_mul (k + 1) (n ^ (k + 1))
            rw [hstep, hadd, ← Nat.add_assoc]
            exact Nat.add_le_add hmul hge1
      calc natChoose n r * ((r + 1) * natFact r) + natChoose n (r + 1) * ((r + 1) * natFact r)
          ≤ (r + 1) * n ^ r + n ^ (r + 1) := Nat.add_le_add ht1 h2
        _ = n ^ (r + 1) + (r + 1) * n ^ r := Nat.add_comm _ _
        _ ≤ (n + 1) ^ (r + 1) := hbin

theorem sub_one_mul_add_one_pow_le (D m : Nat) (hD : 1 ≤ D) :
    (D - 1) ^ m * (D + 1) ^ m ≤ D ^ (2 * m) := by
  rw [← Nat.mul_pow]
  have h1 : (D - 1) * (D + 1) ≤ D * D := by
    cases D with
    | zero => omega
    | succ k =>
        simp only [Nat.add_sub_cancel]
        have hsq : k * (k + 1 + 1) + 1 = (k + 1) * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
  have hp := Nat.pow_le_pow_left h1 m
  have h2 : (D * D) ^ m = D ^ (2 * m) := by
    rw [← Nat.pow_two, ← Nat.pow_mul]
  rw [h2] at hp
  exact hp

theorem binomPartialSum_eq_pow : ∀ (m D : Nat), binomPartialSum m D m = (D + 1) ^ m
  | 0, _ => by simp [binomPartialSum]
  | m + 1, D => by
      have haux : ∀ k, k ≤ m →
          binomPartialSum (m + 1) D k =
            binomPartialSum m D k * D + (if k = 0 then 0 else binomPartialSum m D (k - 1)) := by
        intro k hk
        induction k with
        | zero => simp [binomPartialSum, Nat.pow_succ]
        | succ j ih =>
            have hprev := ih (by omega)
            simp only [binomPartialSum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [hprev]
            have hexp : m + 1 - (j + 1) = m - j := by omega
            have hpow : D ^ (m - j) = D ^ (m - (j + 1)) * D := by
              rw [show m - j = (m - (j + 1)) + 1 by omega, Nat.pow_succ]
            rw [hexp]
            simp only [natChoose]
            rw [Nat.add_mul, Nat.add_mul]
            have hassoc : natChoose m (j + 1) * D ^ (m - j) =
                          natChoose m (j + 1) * D ^ (m - (j + 1)) * D := by
              rw [hpow, ← Nat.mul_assoc]
            rw [hassoc]
            cases j with
            | zero =>
                simp only [↓reduceIte, Nat.add_zero, binomPartialSum, natChoose, Nat.one_mul, Nat.sub_zero]
                omega
            | succ j' =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, binomPartialSum]
                omega
      have hm := haux m (Nat.le_refl m)
      have hstep : binomPartialSum (m + 1) D (m + 1) = binomPartialSum (m + 1) D m + 1 := by
        simp only [binomPartialSum, natChoose_self (m + 1), Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      rw [hstep, hm]
      have hright : (if m = 0 then 0 else binomPartialSum m D (m - 1)) + 1 =
                    binomPartialSum m D m := by
        cases m with
        | zero => simp [binomPartialSum]
        | succ m' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, binomPartialSum,
              natChoose_self (m' + 1), Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      rw [Nat.add_assoc, hright, binomPartialSum_eq_pow m D, Nat.pow_succ, Nat.mul_add, Nat.mul_one]

theorem binomPartialSum_le_pow (m D K : Nat) (hK : K ≤ m) :
    binomPartialSum m D K ≤ (D + 1) ^ m := by
  rw [← binomPartialSum_eq_pow m D]
  have hmono : ∀ a b, a ≤ b → binomPartialSum m D a ≤ binomPartialSum m D b := by
    intro a b hab
    induction b with
    | zero =>
        have ha : a = 0 := by omega
        subst ha; exact Nat.le_refl _
    | succ b' ih =>
        by_cases ha : a = b' + 1
        · subst ha; exact Nat.le_refl _
        · have hle := ih (by omega); simp only [binomPartialSum]; omega
  exact hmono K m hK

/-- **Exact Binomial Probability Domination Lemma (Zero Poisson Approximation Gap):**
Cross-multiplied in pure `Nat` with zero division loss:
`C(n, r) * (D - 1)^(n - r) / D^n ≤ (n^r / (r! * D^r)) * (D^(n - R) / binomPartialSum (n - R) D K)`. -/
theorem exactBinom_le_series_ub (n D R r K : Nat)
    (hD : 1 ≤ D) (hR : R ≤ n) (hr : r ≤ R) (hK : K ≤ n - R) :
    natChoose n r * (D - 1) ^ (n - r) * (natFact r * binomPartialSum (n - R) D K) ≤
      n ^ r * D ^ (n - r) * D ^ (n - R) := by
  have hc := natChoose_mul_fact_le_pow n r
  have hps := binomPartialSum_le_pow (n - R) D K hK
  have hpow_le : (D - 1) ^ (n - r) * binomPartialSum (n - R) D K ≤ D ^ (n - r) * D ^ (n - R) := by
    have hsplit : n - r = (n - R) + (R - r) := by omega
    rw [hsplit, Nat.pow_add (D - 1), Nat.pow_add D]
    have h1 := sub_one_mul_add_one_pow_le D (n - R) hD
    have h2 : (D - 1) ^ (n - R) * binomPartialSum (n - R) D K ≤ D ^ (2 * (n - R)) :=
      Nat.le_trans (Nat.mul_le_mul_left _ hps) h1
    have h3 : (D - 1) ^ (R - r) ≤ D ^ (R - r) :=
      Nat.pow_le_pow_left (Nat.sub_le D 1) (R - r)
    have h2d : D ^ (2 * (n - R)) = D ^ (n - R) * D ^ (n - R) := by
      rw [Nat.two_mul, Nat.pow_add]
    rw [h2d] at h2
    calc (D - 1) ^ (n - R) * (D - 1) ^ (R - r) * binomPartialSum (n - R) D K
        = ((D - 1) ^ (n - R) * binomPartialSum (n - R) D K) * (D - 1) ^ (R - r) := by
            rw [Nat.mul_assoc, Nat.mul_comm ((D - 1) ^ (R - r)), ← Nat.mul_assoc]
      _ ≤ (D ^ (n - R) * D ^ (n - R)) * D ^ (R - r) := Nat.mul_le_mul h2 h3
      _ = D ^ (n - R) * D ^ (R - r) * D ^ (n - R) := Nat.mul_right_comm _ _ _
  calc natChoose n r * (D - 1) ^ (n - r) * (natFact r * binomPartialSum (n - R) D K)
      = (natChoose n r * natFact r) * ((D - 1) ^ (n - r) * binomPartialSum (n - R) D K) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm ((D - 1) ^ (n - r))]
    _ ≤ n ^ r * (D ^ (n - r) * D ^ (n - R)) := Nat.mul_le_mul hc hpow_le
    _ = n ^ r * D ^ (n - r) * D ^ (n - R) := (Nat.mul_assoc _ _ _).symm

/-- **Bernoulli Upper Bound in Pure `Nat`:**
For any `T ≥ 1` and `r ≥ 1`, `T^r - (T - 1)^r ≤ r * T^(r - 1)`
(equivalently `1 - (1 - 1/T)^r ≤ r / T`, used for `r > rExact` terms in `forsBinomUpperBound`). -/
theorem bernoulli_pow_sub_le (T : Nat) (hT : 1 ≤ T) :
    ∀ r : Nat, 1 ≤ r → T ^ r - (T - 1) ^ r ≤ r * T ^ (r - 1) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      omega
    | succ m =>
      have ih' := ih (by omega)
      have h1 : (T - 1) ^ (m + 1) ≤ T ^ (m + 1) :=
        Nat.pow_le_pow_left (Nat.sub_le T 1) (m + 1)
      have h2 : (T - 1) ^ (m + 1) * (T - 1) ≤ T ^ (m + 1) * (T - 1) :=
        Nat.mul_le_mul_right (T - 1) h1
      have hTpow : T ^ (m + 2) = T ^ (m + 1) * T := Nat.pow_succ T (m + 1)
      have hT1pow : (T - 1) ^ (m + 2) = (T - 1) ^ (m + 1) * (T - 1) := Nat.pow_succ (T - 1) (m + 1)
      have hstep : T ^ (m + 2) - (T - 1) ^ (m + 2) =
          (T ^ (m + 1) - (T - 1) ^ (m + 1)) * T + (T - 1) ^ (m + 1) := by
        rw [hTpow, hT1pow]
        have hsub : T ^ (m + 1) * (T - 1) + T ^ (m + 1) = T ^ (m + 1) * T := by
          have := Nat.mul_sub_left_distrib (T ^ (m + 1)) T 1
          rw [Nat.mul_one] at this
          have hge : T ^ (m + 1) ≤ T ^ (m + 1) * T :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hsub2 : (T - 1) ^ (m + 1) * (T - 1) + (T - 1) ^ (m + 1) = (T - 1) ^ (m + 1) * T := by
          have := Nat.mul_sub_left_distrib ((T - 1) ^ (m + 1)) T 1
          rw [Nat.mul_one] at this
          have hge : (T - 1) ^ (m + 1) ≤ (T - 1) ^ (m + 1) * T :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hmul : (T ^ (m + 1) - (T - 1) ^ (m + 1)) * T =
            T ^ (m + 1) * T - (T - 1) ^ (m + 1) * T :=
          Nat.mul_sub_right_distrib _ _ T
        have hleT : (T - 1) ^ (m + 1) * T ≤ T ^ (m + 1) * T :=
          Nat.mul_le_mul_right T h1
        omega
      rw [hstep]
      have hmul_ih : (T ^ (m + 1) - (T - 1) ^ (m + 1)) * T ≤ ((m + 1) * T ^ m) * T :=
        Nat.mul_le_mul_right T ih'
      have hpow_m1 : ((m + 1) * T ^ m) * T = (m + 1) * T ^ (m + 1) := by
        rw [Nat.mul_assoc, ← Nat.pow_succ]
      rw [hpow_m1] at hmul_ih
      have hrhs : (m + 2) * T ^ (m + 1) = (m + 1) * T ^ (m + 1) + T ^ (m + 1) := by
        rw [Nat.succ_mul]
      simp only [Nat.add_sub_cancel]
      rw [hrhs]
      exact Nat.add_le_add hmul_ih h1

/-- **Exact Term-by-Term Binomial Tail Ratio Bound (`r ≥ R`):**
For `r ≥ R` and `r < n`, the exact Binomial ratio satisfies
`Pr[L = r + 1] * ((R + 1) * (D - 1)) ≤ Pr[L = r] * n`,
certifying the geometric tail multiplier `(R + 1) * D / ((R + 1) * D - n)` in `forsBinomUpperBound`. -/
theorem binom_tail_ratio_le (n D R r : Nat) (hR : R ≤ r) (hr : r < n) (_hD : 1 ≤ D) :
    natChoose n (r + 1) * (D - 1) ^ (n - (r + 1)) * ((R + 1) * (D - 1)) ≤
      natChoose n r * (D - 1) ^ (n - r) * n := by
  have hchoose : natChoose n (r + 1) * (r + 1) = natChoose n r * (n - r) := by
    have h1 : ∀ a b, natChoose a (b + 1) * (b + 1) = natChoose a b * (a - b) := by
      intro a
      induction a with
      | zero => intro b; simp [natChoose]
      | succ a' iha =>
        intro b
        cases b with
        | zero =>
          have h1c : ∀ x, natChoose x 1 = x := by
            intro x; induction x with
            | zero => rfl
            | succ x' ihx => simp [natChoose, ihx]; omega
          simp [natChoose, h1c]
          omega
        | succ b' =>
          simp only [natChoose]
          have ha1 := iha b'
          have ha2 := iha (b' + 1)
          by_cases hle : b' + 1 ≤ a'
          · have hsub : a' - b' = (a' - (b' + 1)) + 1 := by omega
            calc (natChoose a' (b' + 1) + natChoose a' (b' + 2)) * (b' + 2)
                = natChoose a' (b' + 1) * (b' + 1) + natChoose a' (b' + 1) +
                  natChoose a' (b' + 2) * (b' + 2) := by
                    rw [Nat.add_mul, Nat.mul_succ]
              _ = natChoose a' b' * (a' - b') + natChoose a' (b' + 1) +
                  natChoose a' (b' + 1) * (a' - (b' + 1)) := by rw [ha1, ha2]
              _ = natChoose a' b' * (a' - b') +
                  natChoose a' (b' + 1) * ((a' - (b' + 1)) + 1) := by
                    rw [Nat.mul_succ]
                    omega
              _ = (natChoose a' b' + natChoose a' (b' + 1)) * (a' - b') := by
                    rw [← hsub, Nat.add_mul]
              _ = (natChoose a' b' + natChoose a' (b' + 1)) * (a' + 1 - (b' + 1)) := by
                    have : a' + 1 - (b' + 1) = a' - b' := by omega
                    rw [this]
          · have hzero : ∀ x y, x < y → natChoose x y = 0 := by
              intro x; induction x with
              | zero => intro y hy; cases y with | zero => omega | succ y' => simp [natChoose]
              | succ x' ihx =>
                intro y hy; cases y with
                | zero => omega
                | succ y' => simp [natChoose, ihx y' (by omega), ihx (y' + 1) (by omega)]
            rw [hzero a' (b' + 1) (by omega), hzero a' (b' + 2) (by omega)]
            have hsub0 : a' + 1 - (b' + 1) = 0 := by omega
            rw [hsub0]; simp
    exact h1 n r
  have hpow : (D - 1) ^ (n - (r + 1)) * (D - 1) = (D - 1) ^ (n - r) := by
    have : n - r = (n - (r + 1)) + 1 := by omega
    rw [this, Nat.pow_succ]
  have hRr : R + 1 ≤ r + 1 := by omega
  have hnr : n - r ≤ n := Nat.sub_le n r
  calc natChoose n (r + 1) * (D - 1) ^ (n - (r + 1)) * ((R + 1) * (D - 1))
      = (natChoose n (r + 1) * (R + 1)) * ((D - 1) ^ (n - (r + 1)) * (D - 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm ((D - 1) ^ _), ← Nat.mul_assoc, Nat.mul_assoc]
    _ = (natChoose n (r + 1) * (R + 1)) * (D - 1) ^ (n - r) := by rw [hpow]
    _ ≤ (natChoose n (r + 1) * (r + 1)) * (D - 1) ^ (n - r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRr)
    _ = (natChoose n r * (n - r)) * (D - 1) ^ (n - r) := by rw [hchoose]
    _ ≤ (natChoose n r * n) * (D - 1) ^ (n - r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnr)
    _ = natChoose n r * (D - 1) ^ (n - r) * n := by
          rw [Nat.mul_right_comm]

/-- Exact common-denominator numerator of `∑_{j=0}^{K} C(m, j) / D^j` over `D^K * K!`. -/
def binomSeriesNum (m D K : Nat) : Nat :=
  let fK := natFact K
  sumRange 0 (K + 1) fun j =>
    fallingProd m j * D ^ (K - j) * (fK / natFact j)

/-- Exact repeated-leaf Binomial expectation
`E_{L ~ Bin(qs, 2^{-H})}[ (1 - (1 - 2^{-a})^L)^k ]` over exact denominator
`2^(H * qs) * 2^(a * k * qs)`. -/
def forsExactExpectation (H k a qs : Nat) : PosFrac :=
  let D := 2 ^ H
  let T := 2 ^ a
  ⟨sumRange 0 (qs + 1) fun r =>
      natChoose qs r * (D - 1) ^ (qs - r) * (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (qs - r)),
   D ^ qs * T ^ (k * qs),
   Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2)))
     (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2)))⟩

/-- Parameterized Exact-Binomial FORS upper bound (`g = 0`, zero Poisson gap):
rigorously upper-bounds `forsExactExpectation H k a qs` via
`forsExactExpectation_le_forsBinomUpperBound`. -/
def forsBinomUpperBound (H k a qs rExact R K : Nat) : PosFrac :=
  let D := 2 ^ H
  let T := 2 ^ a
  let fR := natFact R
  let pExp := if rExact == 0 then 1 else rExact
  let pDen := T ^ (k * pExp)
  let bodyNum := sumRange 1 R fun r =>
    let prNum :=
      if r ≤ rExact then
        (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (pExp - r))
      else
        r ^ k * T ^ (k * (pExp - 1))
    let weight := qs ^ r * D ^ (R - r) * (fR / natFact r)
    weight * prNum
  let commonDen := pDen * D ^ R * fR
  let tailScale := (R + 1) * (D - 1) - qs
  let bNum := binomSeriesNum (qs - R) D K
  let bDen := D ^ K * natFact K
  let totNum := bodyNum * tailScale * bDen + qs ^ R * pDen * ((R + 1) * (D - 1)) * bNum
  let finalDen := commonDen * tailScale * bNum
  if h : 0 < finalDen then ⟨totNum, finalDen, h⟩ else ⟨1, 1, by decide⟩

private theorem sumRange_go_acc (f : Nat → Nat) :
    ∀ fuel i acc, sumRange.go f i fuel acc = acc + sumRange.go f i fuel 0
  | 0, _, acc => by simp [sumRange.go]
  | fuel + 1, i, acc => by
      simp only [sumRange.go, Nat.zero_add]
      rw [sumRange_go_acc f fuel (i + 1) (acc + f i),
          sumRange_go_acc f fuel (i + 1) (f i), Nat.add_assoc]

private theorem sumRange_empty (lo hi : Nat) (h : hi ≤ lo) (f : Nat → Nat) :
    sumRange lo hi f = 0 := by
  unfold sumRange
  have hsub : hi - lo = 0 := by omega
  rw [hsub]; rfl

private theorem sumRange_succ_right (lo hi : Nat) (h : lo ≤ hi) (f : Nat → Nat) :
    sumRange lo (hi + 1) f = sumRange lo hi f + f hi := by
  unfold sumRange
  have hsub : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [hsub]
  suffices ∀ fuel i, sumRange.go f i (fuel + 1) 0 = sumRange.go f i fuel 0 + f (i + fuel) by
    have := this (hi - lo) lo
    have hidx : lo + (hi - lo) = hi := by omega
    rw [hidx] at this; exact this
  intro fuel
  induction fuel with
  | zero => intro i; simp [sumRange.go]
  | succ m ih =>
      intro i
      change sumRange.go f (i + 1) (m + 1) (0 + f i) = sumRange.go f (i + 1) m (0 + f i) + f (i + (m + 1))
      rw [Nat.zero_add,
          sumRange_go_acc f (m + 1) (i + 1) (f i),
          sumRange_go_acc f m (i + 1) (f i),
          ih (i + 1), Nat.add_assoc]
      have hidx : 1 + m = m + 1 := Nat.add_comm 1 m
      rw [hidx, Nat.add_assoc]

private theorem sumRange_succ_left (lo hi : Nat) (h : lo < hi) (f : Nat → Nat) :
    sumRange lo hi f = f lo + sumRange (lo + 1) hi f := by
  unfold sumRange
  have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
  rw [hsub]
  simp only [sumRange.go, Nat.zero_add]
  exact sumRange_go_acc f (hi - (lo + 1)) (lo + 1) (f lo)

private theorem sumRange_split (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) (f : Nat → Nat) :
    sumRange lo hi f = sumRange lo mid f + sumRange mid hi f := by
  induction hi with
  | zero =>
      have hm : mid = 0 := by omega
      have hl : lo = 0 := by omega
      subst hm; subst hl; simp [sumRange_empty]
  | succ hi' ih =>
      by_cases hmid : mid = hi' + 1
      · subst hmid; simp [sumRange_empty]
      · rw [sumRange_succ_right lo hi' (by omega),
            sumRange_succ_right mid hi' (by omega),
            ih (by omega), Nat.add_assoc]

private theorem sumRange_mul_right (lo hi c : Nat) (f : Nat → Nat) :
    sumRange lo hi f * c = sumRange lo hi (fun i => f i * c) := by
  induction hi with
  | zero => simp [sumRange_empty]
  | succ hi' ih =>
      by_cases hlo : lo ≤ hi'
      · rw [sumRange_succ_right lo hi' hlo, sumRange_succ_right lo hi' hlo, Nat.add_mul, ih]
      · rw [sumRange_empty lo (hi' + 1) (by omega), sumRange_empty lo (hi' + 1) (by omega), Nat.zero_mul]

private theorem sumRange_le_sumRange (lo hi : Nat) (f g : Nat → Nat)
    (hle : ∀ i, lo ≤ i → i < hi → f i ≤ g i) :
    sumRange lo hi f ≤ sumRange lo hi g := by
  induction hi with
  | zero => simp [sumRange_empty]
  | succ hi' ih =>
      by_cases hlo : lo ≤ hi'
      · rw [sumRange_succ_right lo hi' hlo, sumRange_succ_right lo hi' hlo]
        exact Nat.add_le_add (ih (fun i h1 h2 => hle i h1 (by omega))) (hle hi' hlo (by omega))
      · rw [sumRange_empty lo (hi' + 1) (by omega), sumRange_empty lo (hi' + 1) (by omega)]
        exact Nat.le_refl 0

private theorem natFact_pos : ∀ n, 0 < natFact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFact_pos n)

private theorem natFact_dvd_of_le : ∀ {a b : Nat}, a ≤ b → natFact a ∣ natFact b := by
  intro a b hab
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; exact Nat.dvd_refl _
  | succ b' ih =>
      by_cases h : a = b' + 1
      · subst h; exact Nat.dvd_refl _
      · exact Nat.dvd_trans (ih (by omega)) ⟨b' + 1, by simp [natFact, Nat.mul_comm]⟩

private theorem natChoose_mul_succ (n r : Nat) :
    natChoose n (r + 1) * (r + 1) = natChoose n r * (n - r) := by
  induction n generalizing r with
  | zero => simp [natChoose]
  | succ n' ihn =>
      cases r with
      | zero =>
          have h1c : ∀ x, natChoose x 1 = x := by
            intro x; induction x with
            | zero => rfl
            | succ x' ihx => simp [natChoose, ihx]; omega
          simp [natChoose, h1c]; omega
      | succ r' =>
          simp only [natChoose]
          by_cases hle : r' + 1 ≤ n'
          · have h1 := ihn r'
            have h2 := ihn (r' + 1)
            have hsub : n' - r' = (n' - (r' + 1)) + 1 := by omega
            calc (natChoose n' (r' + 1) + natChoose n' (r' + 2)) * (r' + 2)
                = natChoose n' (r' + 1) * (r' + 1) + natChoose n' (r' + 1) +
                  natChoose n' (r' + 2) * (r' + 2) := by rw [Nat.add_mul, Nat.mul_succ]
              _ = natChoose n' r' * (n' - r') + natChoose n' (r' + 1) +
                  natChoose n' (r' + 1) * (n' - (r' + 1)) := by rw [h1, h2]
              _ = natChoose n' r' * (n' - r') +
                  natChoose n' (r' + 1) * ((n' - (r' + 1)) + 1) := by rw [Nat.mul_succ]; omega
              _ = (natChoose n' r' + natChoose n' (r' + 1)) * (n' - r') := by rw [← hsub, Nat.add_mul]
              _ = (natChoose n' r' + natChoose n' (r' + 1)) * (n' + 1 - (r' + 1)) := by
                    have : n' + 1 - (r' + 1) = n' - r' := by omega
                    rw [this]
          · rw [natChoose_gt_zero n' (r' + 1) (by omega), natChoose_gt_zero n' (r' + 2) (by omega)]
            have : n' + 1 - (r' + 1) = 0 := by omega
            rw [this]; simp

private theorem fallingProd_eq_choose_mul_fact (m : Nat) :
    ∀ j, fallingProd m j = natChoose m j * natFact j
  | 0 => by simp [fallingProd, natChoose, natFact]
  | j + 1 => by
      simp only [fallingProd, natFact]
      rw [fallingProd_eq_choose_mul_fact m j]
      calc natChoose m j * natFact j * (m - j)
          = (natChoose m j * (m - j)) * natFact j := by rw [Nat.mul_right_comm]
        _ = (natChoose m (j + 1) * (j + 1)) * natFact j := by rw [natChoose_mul_succ]
        _ = natChoose m (j + 1) * ((j + 1) * natFact j) := Nat.mul_assoc _ _ _

private theorem binomSeriesNum_mul_pow_eq (m D K : Nat) (hK : K ≤ m) :
    binomSeriesNum m D K * D ^ (m - K) = binomPartialSum m D K * natFact K := by
  unfold binomSeriesNum
  rw [sumRange_mul_right]
  suffices ∀ t, t ≤ K →
      sumRange 0 (t + 1) (fun j => fallingProd m j * D ^ (K - j) * (natFact K / natFact j) * D ^ (m - K)) =
      binomPartialSum m D t * natFact K by
    exact this K (Nat.le_refl K)
  intro t ht
  induction t with
  | zero =>
      rw [sumRange_succ_right 0 0 (Nat.le_refl 0), sumRange_empty 0 0 (Nat.le_refl 0), Nat.zero_add]
      simp only [fallingProd, natFact, Nat.div_one, Nat.one_mul, Nat.sub_zero, binomPartialSum]
      rw [Nat.mul_right_comm, ← Nat.pow_add]
      have : K + (m - K) = m := by omega
      rw [this]
  | succ t' ih =>
      rw [sumRange_succ_right 0 (t' + 1) (Nat.zero_le _), ih (by omega)]
      simp only [binomPartialSum, Nat.add_mul]
      congr 1
      rw [fallingProd_eq_choose_mul_fact]
      have hdvd : natFact (t' + 1) ∣ natFact K := natFact_dvd_of_le ht
      have hfac : natFact (t' + 1) * (natFact K / natFact (t' + 1)) = natFact K :=
        Nat.mul_div_cancel' hdvd
      have hexp : (K - (t' + 1)) + (m - K) = m - (t' + 1) := by omega
      calc natChoose m (t' + 1) * natFact (t' + 1) * D ^ (K - (t' + 1)) *
              (natFact K / natFact (t' + 1)) * D ^ (m - K)
          = natChoose m (t' + 1) * (natFact (t' + 1) * (natFact K / natFact (t' + 1))) *
              (D ^ (K - (t' + 1)) * D ^ (m - K)) := by ac_rfl
        _ = natChoose m (t' + 1) * natFact K * D ^ (m - (t' + 1)) := by
              rw [hfac, ← Nat.pow_add, hexp]
        _ = natChoose m (t' + 1) * D ^ (m - (t' + 1)) * natFact K := Nat.mul_right_comm _ _ _

private theorem geom_tail_sum_le (A B R qs : Nat) (a : Nat → Nat)
    (hR : R ≤ qs) (_hAB : B < A)
    (hratio : ∀ r, R ≤ r → r < qs → a (r + 1) * A ≤ a r * B) :
    sumRange R (qs + 1) a * (A - B) ≤ a R * A := by
  have hshift : sumRange (R + 1) (qs + 1) a * A ≤ sumRange R qs a * B := by
    rw [sumRange_mul_right, sumRange_mul_right]
    suffices ∀ m, m ≤ qs - R →
        sumRange (R + 1) (R + 1 + m) (fun r => a r * A) ≤
        sumRange R (R + m) (fun r => a r * B) by
      have h1 := this (qs - R) (Nat.le_refl _)
      have e1 : R + 1 + (qs - R) = qs + 1 := by omega
      have e2 : R + (qs - R) = qs := by omega
      rw [e1, e2] at h1; exact h1
    intro m hm
    induction m with
    | zero => simp [sumRange_empty]
    | succ m' ih =>
        have hstep := hratio (R + m') (by omega) (by omega)
        have e1 : R + 1 + (m' + 1) = (R + 1 + m') + 1 := by omega
        have e2 : R + (m' + 1) = (R + m') + 1 := by omega
        rw [e1, e2, sumRange_succ_right (R + 1) (R + 1 + m') (by omega),
            sumRange_succ_right R (R + m') (by omega)]
        have e3 : R + 1 + m' = R + m' + 1 := by omega
        have ih' := ih (by omega)
        rw [e3] at ih' ⊢
        exact Nat.add_le_add ih' hstep
  have hsplit : sumRange R (qs + 1) a = a R + sumRange (R + 1) (qs + 1) a :=
    sumRange_succ_left R (qs + 1) (by omega) a
  have hle_tot : sumRange R qs a ≤ sumRange R (qs + 1) a := by
    rw [sumRange_succ_right R qs hR a]; exact Nat.le_add_right _ _
  have h1 : sumRange R (qs + 1) a * A ≤ a R * A + sumRange R (qs + 1) a * B := by
    rw [hsplit, Nat.add_mul]
    calc a R * A + sumRange (R + 1) (qs + 1) a * A
        ≤ a R * A + sumRange R qs a * B := Nat.add_le_add_left hshift _
      _ ≤ a R * A + (a R + sumRange (R + 1) (qs + 1) a) * B := by
            rw [← hsplit]; exact Nat.add_le_add_left (Nat.mul_le_mul_right B hle_tot) _
  have hsub : sumRange R (qs + 1) a * (A - B) =
      sumRange R (qs + 1) a * A - sumRange R (qs + 1) a * B :=
    Nat.mul_sub_left_distrib _ A B
  rw [hsub]; omega

/-- **End-to-End Exact Binomial Expectation Soundness Theorem (Zero Gap):**
Rigorously certifies in the Lean 4 kernel that the exact repeated-leaf Binomial expectation
`E_{L ~ Bin(qs, 2^{-H})}[ (1 - (1 - 2^{-a})^L)^k ]` (`forsExactExpectation H k a qs`)
is bounded above by `forsBinomUpperBound H k a qs rExact R K`. -/
theorem forsExactExpectation_le_forsBinomUpperBound
    (H k a qs rExact R K : Nat)
    (hk : 1 ≤ k) (hrE : 1 ≤ rExact) (hR : rExact ≤ R) (hRqs : R ≤ qs)
    (hK : K ≤ qs - R) (htail : qs < (R + 1) * (2 ^ H - 1)) :
    PosFrac.le (forsExactExpectation H k a qs) (forsBinomUpperBound H k a qs rExact R K) := by
  let D := 2 ^ H
  let T := 2 ^ a
  let fR := natFact R
  let pDen := T ^ (k * rExact)
  let tailScale := (R + 1) * (D - 1) - qs
  let bNum := binomSeriesNum (qs - R) D K
  let bDen := D ^ K * natFact K
  have hD : 1 ≤ D := Nat.pow_pos (by decide : 0 < 2)
  have hT : 1 ≤ T := Nat.pow_pos (by decide : 0 < 2)
  have hrE_ne : (rExact == 0) = false := by
    cases rExact with | zero => omega | succ _ => rfl
  have hts_pos : 0 < tailScale := by dsimp only [tailScale, D]; omega
  have hbNum_pos : 0 < bNum := by
    have hge : fallingProd (qs - R) 0 * D ^ (K - 0) * (natFact K / natFact 0) ≤ bNum := by
      dsimp only [bNum, binomSeriesNum]
      rw [sumRange_succ_left 0 (K + 1) (Nat.succ_pos K)]
      exact Nat.le_add_right _ _
    have h0 : 0 < fallingProd (qs - R) 0 * D ^ (K - 0) * (natFact K / natFact 0) := by
      simp only [fallingProd, natFact, Nat.div_one, Nat.one_mul, Nat.sub_zero]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (natFact_pos K)
    exact Nat.lt_of_lt_of_le h0 hge
  have hfin_pos : 0 < pDen * D ^ R * fR * tailScale * bNum := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (natFact_pos R)) hts_pos) hbNum_pos
  unfold PosFrac.le forsExactExpectation forsBinomUpperBound
  simp only [hrE_ne, Bool.false_eq_true, ↓reduceIte]
  change (sumRange 0 (qs + 1) fun r =>
      natChoose qs r * (D - 1) ^ (qs - r) * (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (qs - r))) *
      (if h : 0 < pDen * D ^ R * fR * tailScale * bNum then
        (⟨_, pDen * D ^ R * fR * tailScale * bNum, h⟩ : PosFrac) else ⟨1, 1, by decide⟩).den ≤
      (if h : 0 < pDen * D ^ R * fR * tailScale * bNum then
        (⟨(sumRange 1 R fun r =>
            qs ^ r * D ^ (R - r) * (fR / natFact r) *
              (if r ≤ rExact then (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (rExact - r))
               else r ^ k * T ^ (k * (rExact - 1)))) * tailScale * bDen +
          qs ^ R * pDen * ((R + 1) * (D - 1)) * bNum,
          pDen * D ^ R * fR * tailScale * bNum, h⟩ : PosFrac) else ⟨1, 1, by decide⟩).num *
      (D ^ qs * T ^ (k * qs))
  simp only [hfin_pos, ↓reduceDIte]
  let exactTerm : Nat → Nat := fun r =>
    natChoose qs r * (D - 1) ^ (qs - r) * (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (qs - r))
  have hzero : exactTerm 0 = 0 := by
    dsimp only [exactTerm]
    have hk0 : 0 ^ k = 0 := Nat.zero_pow hk
    simp [hk0]
  have hsum_eq : sumRange 0 (qs + 1) exactTerm =
      sumRange 1 R exactTerm + sumRange R (qs + 1) exactTerm := by
    rw [sumRange_succ_left 0 (qs + 1) (Nat.succ_pos qs), hzero, Nat.zero_add]
    exact sumRange_split 1 R (qs + 1) (by omega) (by omega) exactTerm
  change sumRange 0 (qs + 1) exactTerm * (pDen * D ^ R * fR * tailScale * bNum) ≤ _
  rw [hsum_eq]
  have hbRel : bNum * D ^ (qs - R - K) = binomPartialSum (qs - R) D K * natFact K :=
    binomSeriesNum_mul_pow_eq (qs - R) D K hK
  let bodyF : Nat → Nat := fun r =>
    qs ^ r * D ^ (R - r) * (fR / natFact r) *
      (if r ≤ rExact then (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (rExact - r))
       else r ^ k * T ^ (k * (rExact - 1)))
  have hbody : sumRange 1 R exactTerm * (fR * bNum) ≤
      sumRange 1 R bodyF * T ^ (k * (qs - rExact)) * D ^ (qs - R) * bDen := by
    rw [sumRange_mul_right, sumRange_mul_right, sumRange_mul_right, sumRange_mul_right]
    apply sumRange_le_sumRange 1 R
    intro r hr1 hrR
    have hpr : (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (qs - r)) ≤
        (if r ≤ rExact then (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (rExact - r))
         else r ^ k * T ^ (k * (rExact - 1))) * T ^ (k * (qs - rExact)) := by
      by_cases hle : r ≤ rExact
      · simp only [hle, ↓reduceIte]
        rw [Nat.mul_assoc, ← Nat.pow_add]
        have hexp : k * (rExact - r) + k * (qs - rExact) = k * (qs - r) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [hexp]; exact Nat.le_refl _
      · simp only [hle, ↓reduceIte]
        have hbern := bernoulli_pow_sub_le T hT r hr1
        have hpow_k : (T ^ r - (T - 1) ^ r) ^ k ≤ r ^ k * T ^ ((r - 1) * k) := by
          have h1 := Nat.pow_le_pow_left hbern k
          rw [Nat.mul_pow, ← Nat.pow_mul T (r - 1) k] at h1
          exact h1
        have hstep := Nat.mul_le_mul_right (T ^ (k * (qs - r))) hpow_k
        rw [Nat.mul_assoc, ← Nat.pow_add] at hstep
        rw [Nat.mul_assoc, ← Nat.pow_add]
        have hexp : (r - 1) * k + k * (qs - r) = k * (rExact - 1) + k * (qs - rExact) := by
          rw [Nat.mul_comm (r - 1) k, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
        rw [hexp] at hstep; exact hstep
    have hbin := exactBinom_le_series_ub qs D R r K hD hRqs (by omega) hK
    have hdvd : natFact r ∣ fR := natFact_dvd_of_le (by omega)
    have hfr : natFact r * (fR / natFact r) = fR := Nat.mul_div_cancel' hdvd
    have hD_pos : 0 < D ^ (qs - R - K) := Nat.pow_pos (by omega)
    have hweight : natChoose qs r * (D - 1) ^ (qs - r) * (fR * bNum) * D ^ (qs - R - K) ≤
        qs ^ r * D ^ (R - r) * (fR / natFact r) * D ^ (qs - R) * bDen * D ^ (qs - R - K) := by
      have hlhs : natChoose qs r * (D - 1) ^ (qs - r) * (fR * bNum) * D ^ (qs - R - K) =
          (natChoose qs r * (D - 1) ^ (qs - r) * (natFact r * binomPartialSum (qs - R) D K)) *
            ((fR / natFact r) * natFact K) := by
        calc natChoose qs r * (D - 1) ^ (qs - r) * (fR * bNum) * D ^ (qs - R - K)
            = natChoose qs r * (D - 1) ^ (qs - r) * (natFact r * (fR / natFact r)) *
                (bNum * D ^ (qs - R - K)) := by rw [hfr]; ac_rfl
          _ = natChoose qs r * (D - 1) ^ (qs - r) * (natFact r * (fR / natFact r)) *
                (binomPartialSum (qs - R) D K * natFact K) := by rw [hbRel]
          _ = (natChoose qs r * (D - 1) ^ (qs - r) * (natFact r * binomPartialSum (qs - R) D K)) *
                ((fR / natFact r) * natFact K) := by ac_rfl
      have hrhs : qs ^ r * D ^ (R - r) * (fR / natFact r) * D ^ (qs - R) * bDen * D ^ (qs - R - K) =
          (qs ^ r * D ^ (qs - r) * D ^ (qs - R)) * ((fR / natFact r) * natFact K) := by
        have he1 : (R - r) + (qs - R) = qs - r := by omega
        have he2 : K + (qs - R - K) = qs - R := by omega
        dsimp only [bDen]
        calc qs ^ r * D ^ (R - r) * (fR / natFact r) * D ^ (qs - R) *
                (D ^ K * natFact K) * D ^ (qs - R - K)
            = qs ^ r * (D ^ (R - r) * D ^ (qs - R)) * (D ^ K * D ^ (qs - R - K)) *
                ((fR / natFact r) * natFact K) := by ac_rfl
          _ = (qs ^ r * D ^ (qs - r) * D ^ (qs - R)) * ((fR / natFact r) * natFact K) := by
                rw [← Nat.pow_add, he1, ← Nat.pow_add, he2]
      rw [hlhs, hrhs]; exact Nat.mul_le_mul_right _ hbin
    have hweight' : natChoose qs r * (D - 1) ^ (qs - r) * (fR * bNum) ≤
        qs ^ r * D ^ (R - r) * (fR / natFact r) * D ^ (qs - R) * bDen :=
      Nat.le_of_mul_le_mul_right hweight hD_pos
    dsimp only [exactTerm, bodyF]
    calc natChoose qs r * (D - 1) ^ (qs - r) * (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (qs - r)) *
            (fR * bNum)
        = (natChoose qs r * (D - 1) ^ (qs - r) * (fR * bNum)) *
            ((T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (qs - r))) := by ac_rfl
      _ ≤ (qs ^ r * D ^ (R - r) * (fR / natFact r) * D ^ (qs - R) * bDen) *
            ((if r ≤ rExact then (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (rExact - r))
              else r ^ k * T ^ (k * (rExact - 1))) * T ^ (k * (qs - rExact))) :=
            Nat.mul_le_mul hweight' hpr
      _ = qs ^ r * D ^ (R - r) * (fR / natFact r) *
            (if r ≤ rExact then (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (rExact - r))
             else r ^ k * T ^ (k * (rExact - 1))) *
            T ^ (k * (qs - rExact)) * D ^ (qs - R) * bDen := by ac_rfl
  have htail_le : sumRange R (qs + 1) exactTerm * (fR * tailScale * bNum) ≤
      qs ^ R * T ^ (k * qs) * D ^ (qs - R) * ((R + 1) * (D - 1)) * bNum := by
    let aSeq : Nat → Nat := fun r => natChoose qs r * (D - 1) ^ (qs - r)
    have hdrop : sumRange R (qs + 1) exactTerm ≤ sumRange R (qs + 1) aSeq * T ^ (k * qs) := by
      rw [sumRange_mul_right]
      apply sumRange_le_sumRange R (qs + 1)
      intro r _ hrqs
      dsimp only [exactTerm, aSeq]
      have hsub_le : (T ^ r - (T - 1) ^ r) ^ k ≤ T ^ (k * r) := by
        rw [Nat.mul_comm, Nat.pow_mul]
        exact Nat.pow_le_pow_left (Nat.sub_le (T ^ r) _) k
      have hcomb : (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (qs - r)) ≤ T ^ (k * qs) := by
        calc (T ^ r - (T - 1) ^ r) ^ k * T ^ (k * (qs - r))
            ≤ T ^ (k * r) * T ^ (k * (qs - r)) := Nat.mul_le_mul_right _ hsub_le
          _ = T ^ (k * r + k * (qs - r)) := (Nat.pow_add _ _ _).symm
          _ = T ^ (k * qs) := by congr 1; rw [← Nat.mul_add]; congr 1; omega
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hcomb
    have hgeom : sumRange R (qs + 1) aSeq * tailScale ≤ aSeq R * ((R + 1) * (D - 1)) :=
      geom_tail_sum_le ((R + 1) * (D - 1)) qs R qs aSeq hRqs htail (fun r hr1 hr2 =>
        binom_tail_ratio_le qs D R r hr1 hr2 hD)
    have haR : aSeq R * fR ≤ qs ^ R * D ^ (qs - R) := by
      dsimp only [aSeq]
      calc natChoose qs R * (D - 1) ^ (qs - R) * fR
          = (natChoose qs R * fR) * (D - 1) ^ (qs - R) := Nat.mul_right_comm _ _ _
        _ ≤ qs ^ R * D ^ (qs - R) :=
            Nat.mul_le_mul (natChoose_mul_fact_le_pow qs R)
              (Nat.pow_le_pow_left (Nat.sub_le D 1) (qs - R))
    calc sumRange R (qs + 1) exactTerm * (fR * tailScale * bNum)
        ≤ (sumRange R (qs + 1) aSeq * T ^ (k * qs)) * (fR * tailScale * bNum) :=
            Nat.mul_le_mul_right _ hdrop
      _ = (sumRange R (qs + 1) aSeq * tailScale) * (fR * T ^ (k * qs) * bNum) := by ac_rfl
      _ ≤ (aSeq R * ((R + 1) * (D - 1))) * (fR * T ^ (k * qs) * bNum) :=
            Nat.mul_le_mul_right _ hgeom
      _ = (aSeq R * fR) * (T ^ (k * qs) * ((R + 1) * (D - 1)) * bNum) := by ac_rfl
      _ ≤ (qs ^ R * D ^ (qs - R)) * (T ^ (k * qs) * ((R + 1) * (D - 1)) * bNum) :=
            Nat.mul_le_mul_right _ haR
      _ = qs ^ R * T ^ (k * qs) * D ^ (qs - R) * ((R + 1) * (D - 1)) * bNum := by ac_rfl
  have hTsplit : pDen * T ^ (k * (qs - rExact)) = T ^ (k * qs) := by
    dsimp only [pDen]; rw [← Nat.pow_add, ← Nat.mul_add]; congr 2; omega
  have hDsplit : D ^ R * D ^ (qs - R) = D ^ qs := by
    rw [← Nat.pow_add]; congr 1; omega
  have hbody2 : sumRange 1 R exactTerm * (pDen * D ^ R * fR * tailScale * bNum) ≤
      sumRange 1 R bodyF * tailScale * bDen * (D ^ qs * T ^ (k * qs)) := by
    calc sumRange 1 R exactTerm * (pDen * D ^ R * fR * tailScale * bNum)
        = (sumRange 1 R exactTerm * (fR * bNum)) * (pDen * D ^ R * tailScale) := by ac_rfl
      _ ≤ (sumRange 1 R bodyF * T ^ (k * (qs - rExact)) * D ^ (qs - R) * bDen) *
            (pDen * D ^ R * tailScale) := Nat.mul_le_mul_right _ hbody
      _ = sumRange 1 R bodyF * tailScale * bDen *
            ((D ^ R * D ^ (qs - R)) * (pDen * T ^ (k * (qs - rExact)))) := by ac_rfl
      _ = sumRange 1 R bodyF * tailScale * bDen * (D ^ qs * T ^ (k * qs)) := by
            rw [hDsplit, hTsplit]
  have htail2 : sumRange R (qs + 1) exactTerm * (pDen * D ^ R * fR * tailScale * bNum) ≤
      qs ^ R * pDen * ((R + 1) * (D - 1)) * bNum * (D ^ qs * T ^ (k * qs)) := by
    calc sumRange R (qs + 1) exactTerm * (pDen * D ^ R * fR * tailScale * bNum)
        = (sumRange R (qs + 1) exactTerm * (fR * tailScale * bNum)) * (pDen * D ^ R) := by ac_rfl
      _ ≤ (qs ^ R * T ^ (k * qs) * D ^ (qs - R) * ((R + 1) * (D - 1)) * bNum) * (pDen * D ^ R) :=
            Nat.mul_le_mul_right _ htail_le
      _ = qs ^ R * pDen * ((R + 1) * (D - 1)) * bNum *
            ((D ^ R * D ^ (qs - R)) * T ^ (k * qs)) := by ac_rfl
      _ = qs ^ R * pDen * ((R + 1) * (D - 1)) * bNum * (D ^ qs * T ^ (k * qs)) := by rw [hDsplit]
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add hbody2 htail2

set_option exponentiation.threshold 512 in
set_option maxRecDepth 2000 in
/-- **Kernel-Certified Exact Binomial `SLINCS-128` (`H=34, k=15, a=10, q_s=10^9, U=1`):**
Proves `E_{Bin(10^9, 2^{-34})}[ (1 - (1 - 2^{-10})^L)^15 ] < 5593 / (10000 * 2^{139})`
(`> 139.83` bits; exact numerical evaluation `139.84` b). -/
theorem fors_slincs_128_binom_1e9_gt_139p83 :
    PosFrac.lt (forsExactExpectation 34 15 10 (10 ^ 9))
      ⟨5593, 10000 * 2 ^ 139, by decide⟩ :=
  PosFrac.le_lt_trans
    (forsExactExpectation_le_forsBinomUpperBound 34 15 10 (10 ^ 9) 10 28 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

set_option exponentiation.threshold 512 in
set_option maxRecDepth 3000 in
/-- **Kernel-Certified Exact Binomial `SLINCS-128` at `100×` Misuse (`q_s=10^{11}, U=1`):**
Proves `E_{Bin(10^{11}, 2^{-34})}[ (1 - (1 - 2^{-10})^L)^15 ] < 9167 / (10000 * 2^{99})`
(`> 99.12` bits; exact numerical evaluation `99.28` b). -/
theorem fors_slincs_128_binom_100x_gt_99p12 :
    PosFrac.lt (forsExactExpectation 34 15 10 (10 ^ 11))
      ⟨9167, 10000 * 2 ^ 99, by decide⟩ :=
  PosFrac.le_lt_trans
    (forsExactExpectation_le_forsBinomUpperBound 34 15 10 (10 ^ 11) 10 65 20
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

set_option exponentiation.threshold 512 in
set_option maxRecDepth 2000 in
/-- **Kernel-Certified Exact Binomial `SLINCS-144` (`H=34, k=16, a=11, q_s=10^9, U=1`):**
Proves `> 163.93` bits (`< 5236 / (10000 * 2^{163})`; exact `163.93` b). -/
theorem fors_slincs_144_binom_1e9_gt_163p93 :
    PosFrac.lt (forsExactExpectation 34 16 11 (10 ^ 9))
      ⟨5236, 10000 * 2 ^ 163, by decide⟩ :=
  PosFrac.le_lt_trans
    (forsExactExpectation_le_forsBinomUpperBound 34 16 11 (10 ^ 9) 10 28 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

set_option exponentiation.threshold 512 in
set_option maxRecDepth 3000 in
/-- **Kernel-Certified Exact Binomial `SLINCS-144` at `100×` (`q_s=10^{11}, U=1`):**
Proves `> 121.16` bits (`< 8911 / (10000 * 2^{121})`; exact `121.25` b). -/
theorem fors_slincs_144_binom_100x_gt_121p16 :
    PosFrac.lt (forsExactExpectation 34 16 11 (10 ^ 11))
      ⟨8911, 10000 * 2 ^ 121, by decide⟩ :=
  PosFrac.le_lt_trans
    (forsExactExpectation_le_forsBinomUpperBound 34 16 11 (10 ^ 11) 10 65 20
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

set_option exponentiation.threshold 512 in
set_option maxRecDepth 2000 in
/-- **Kernel-Certified Exact Binomial `SLINCS-160` (`H=34, k=16, a=12, q_s=10^9, U=1`):**
Proves `> 179.92` bits (`< 5266 / (10000 * 2^{179})`; exact `179.93` b). -/
theorem fors_slincs_160_binom_1e9_gt_179p92 :
    PosFrac.lt (forsExactExpectation 34 16 12 (10 ^ 9))
      ⟨5266, 10000 * 2 ^ 179, by decide⟩ :=
  PosFrac.le_lt_trans
    (forsExactExpectation_le_forsBinomUpperBound 34 16 12 (10 ^ 9) 10 28 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

set_option exponentiation.threshold 512 in
set_option maxRecDepth 3000 in
/-- **Kernel-Certified Exact Binomial `SLINCS-160` at `100×` (`q_s=10^{11}, U=1`):**
Proves `> 135.91` bits (`< 5294 / (10000 * 2^{135})`; exact `137.21` b). -/
theorem fors_slincs_160_binom_100x_gt_135p91 :
    PosFrac.lt (forsExactExpectation 34 16 12 (10 ^ 11))
      ⟨5294, 10000 * 2 ^ 135, by decide⟩ :=
  PosFrac.le_lt_trans
    (forsExactExpectation_le_forsBinomUpperBound 34 16 12 (10 ^ 11) 10 65 20
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

set_option exponentiation.threshold 512 in
/-- **Multi-User `P` Isolation Separation (`U = 10^{15}`):**
`SLINCS-N[Π_short, Π_msg]`'s 256-bit `P` achieves pairwise `U^2 / 2^{257} < 2^{-157}` (`157.34` bits)
and bounded-multiplicity (`ω = 2`) triple collision `U^3 / (6 * 2^{512}) < 2^{-365}` (`365.09` bits,
covering `N = 160` at `U = 10^{15}`), whereas `SLH-DSA-128`'s 128-bit `PK.seed` loses
`U^2 / 2^{129} > 2^{-30}` (`29.34` bits) in pairwise-distinct reductions. -/
theorem pk_seed_mu_separation_1e15 :
    (10 ^ 15) ^ 2 * 2 ^ 157 < 2 ^ 257 ∧
    (10 ^ 15) ^ 3 * 2 ^ 365 < 6 * 2 ^ 512 ∧
    2 ^ 129 < (10 ^ 15) ^ 2 * 2 ^ 30 := by
  decide

end Blincs128.Fors0x67
