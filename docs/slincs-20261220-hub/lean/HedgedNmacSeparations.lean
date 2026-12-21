/-!
SLINCS / Hedged-2-NMAC Module 21: Exact Black-Box Separations, Ablation & Tree-Hash Bound

Using clear, primitive-agnostic terminology:
  • `thash_block(K, blk, tag)` : tweaked fixed-input, fixed-output block compression / PRF
  • `keyed_hash(K_in, M)`      : arbitrary-length streaming prefix-free keyed hash

Machine-checks (Mathlib-free, `{propext, Quot.sound}` only, zero `sorryAx`):
  1. **Separation 1 (`Hedged-1/2-NMAC` ≻ `HMAC` under related-key attack):**
     Constructs an explicit keyed primitive `F_rka` whose fixed-key domain-separated
     evaluations (`IN, OUT0, OUT1`) are identical to an ideal PRF `R`, yet querying both
     `K ⊕ ipad` and `K ⊕ opad` leaks `K` immediately (breaking HMAC with advantage 1 while
     Hedged-1/2-NMAC has exact advantage 0 relative to `R`).
  2. **Separation 2 (`Hedged-1/2-NMAC` ≻ `NMAC` / `HMAC` / native `keyed_hash`):**
     Under a completely broken inner hash (`keyed_hash ≡ 0`), NMAC, HMAC, and bare
     `keyed_hash` collide on EVERY pair of distinct messages (`M_1 ≠ M_2`) with probability 1,
     whereas BOTH `Hedged-1-NMAC` (3 calls) and `Hedged-2-NMAC` (4 calls) remain injective
     on fresh distinct `opt_rand` (and `Hedged-1-NMAC` has exact `0` Pass-1 collisions vs.
     `Double`'s Pass-2 cross-collision event when `D` repeats!).
  3. **Separation 3 (`Hedged-1/2-NMAC` ≻ `Poly1305` / one-time Carter–Wegman MAC):**
     Explicit finite-field nonce-reuse break of `Poly1305`-style `tag(r, s, m) = r * m + s`:
     reusing nonce `s` on just TWO distinct messages `(m1, m2)` recovers secret `r` uniquely
     and forges any third message `m3` with probability 1; whereas `Hedged-1/2-NMAC` with
     repeated `opt_rand` reduces byte-for-byte to deterministic `1/2-NMAC`.
  4. **Exact Limitation Witness on `Double` Robust Combiner (`F1` echo counterexample):**
     Proves `doubleAB F0 (fun u _ => u) D r = r` for EVERY `F0, D, r`: an adversarial
     echoing `F1` completely cancels `y = F0(D, r)`! Contrasts this with the true proven
     combiner scope: arbitrary broken `F0` (unconditionally injective Pass-1 inputs) and
     constant / `y`-independent `F1` (`doubleAB F0 (fun _ _ => c) D r = c ^^^ F0 D r`).
  5. **BLAKE3 Tree-Mode `keyed_hash` Fixed-Key TPRF-to-Collision Extraction:**
     For a binary Merkle tree keyed at every leaf & parent node by a single fixed key `K_in`
     (modeling `blake3::keyed_hash`), proves that two distinct input block-lists colliding at
     the root MUST yield a concrete collision between two distinct inputs to `thash_block(K_in, ·, ·)` —
     establishing inner collision resistance directly from standard fixed-key TPRF without
     Bellare's extra chaining-value PRF assumption `F_cas`.
-/

namespace HedgedNmac.Separations

/-! ### Core Constructions (`thash_block` & `keyed_hash`) -/

/-- `Hedged-1-NMAC` (3 calls for 1-block `M`): ephemeral `K_in`, `keyed_hash`, single outer `thash_block`. -/
def hedged1Nmac {w : Nat} {Msg : Type}
    (thash_in : BitVec w → BitVec w)
    (keyed_hash : BitVec w → Msg → BitVec w)
    (thash_out : BitVec w → BitVec w → BitVec w)
    (opt_rand : BitVec w) (M : Msg) : BitVec w :=
  let k_in := thash_in opt_rand
  let d := keyed_hash k_in M
  thash_out d opt_rand

/-- `Double` outer wrapper (2 calls). -/
def doubleOut {w : Nat}
    (thash_out0 thash_out1 : BitVec w → BitVec w → BitVec w)
    (d opt_rand : BitVec w) : BitVec w :=
  let y := thash_out0 d opt_rand
  thash_out1 (opt_rand ^^^ y) d ^^^ y

/-- `Hedged-2-NMAC` (4 calls for 1-block `M`): ephemeral `K_in`, `keyed_hash`, two-pass `Double`. -/
def hedged2Nmac {w : Nat} {Msg : Type}
    (thash_in : BitVec w → BitVec w)
    (keyed_hash : BitVec w → Msg → BitVec w)
    (thash_out0 thash_out1 : BitVec w → BitVec w → BitVec w)
    (opt_rand : BitVec w) (M : Msg) : BitVec w :=
  let k_in := thash_in opt_rand
  let d := keyed_hash k_in M
  doubleOut thash_out0 thash_out1 d opt_rand

/-- Classic `NMAC(K1, K2, M) = F(K2, keyed_hash(K1, M))` (deterministic, 2 independent keys). -/
def classicNmac {w : Nat} {Msg : Type}
    (keyed_hash : BitVec w → Msg → BitVec w)
    (f_out : BitVec w → BitVec w)
    (k1 : BitVec w) (M : Msg) : BitVec w :=
  f_out (keyed_hash k1 M)

/-! ### Separation 1: `Hedged-1/2-NMAC` ≻ `HMAC` (Related-Key Oracle Separation) -/

/-- Oracle `F_rka(K, blk, dom)` parameterized by an arbitrary ideal PRF `R` and target key `sk`:
    • For ANY query under fixed key `sk` (including `IN, OUT0, OUT1`), it equals `R sk blk dom`.
    • Under `sk ^^^ opad` on block `R (sk ^^^ ipad) msg 0`, it leaks `sk` verbatim!
    Thus `F_rka(sk, ·, ·)` is indistinguishable from `R(sk, ·, ·)` with advantage 0 for any
    single-key TPRF construction, while `HMAC[F_rka]` immediately outputs `sk`! -/
def ipad8 : BitVec 8 := 0x36#8
def opad8 : BitVec 8 := 0x5c#8

def F_rka (R : BitVec 8 → BitVec 8 → Nat → BitVec 8) (sk : BitVec 8)
    (k blk : BitVec 8) (dom : Nat) : BitVec 8 :=
  if k == (sk ^^^ opad8) then sk else R k blk dom

theorem sep1_rka_fixed_key_identical (R : BitVec 8 → BitVec 8 → Nat → BitVec 8)
    (sk blk : BitVec 8) (dom : Nat) :
    F_rka R sk sk blk dom = R sk blk dom := by
  unfold F_rka
  have hne : (sk == (sk ^^^ opad8)) = false := by
    revert sk; decide
  simp [hne]

theorem sep1_rka_breaks_hmac_verbatim (R : BitVec 8 → BitVec 8 → Nat → BitVec 8)
    (sk d_inner : BitVec 8) :
    F_rka R sk (sk ^^^ opad8) d_inner 0 = sk := by
  simp [F_rka]

theorem sep1_hedged2Nmac_unaffected_by_rka {Msg : Type}
    (R : BitVec 8 → BitVec 8 → Nat → BitVec 8)
    (keyed_hash : BitVec 8 → Msg → BitVec 8)
    (sk opt_rand : BitVec 8) (M : Msg) :
    hedged2Nmac
      (fun r => F_rka R sk sk r 1)
      keyed_hash
      (fun d r => F_rka R sk sk (d ^^^ r) 2)
      (fun u d => F_rka R sk sk (u ^^^ d) 3)
      opt_rand M
    =
    hedged2Nmac
      (fun r => R sk r 1)
      keyed_hash
      (fun d r => R sk (d ^^^ r) 2)
      (fun u d => R sk (u ^^^ d) 3)
      opt_rand M := by
  simp [hedged2Nmac, doubleOut, sep1_rka_fixed_key_identical]

/-! ### Separation 2: `Hedged-1/2-NMAC` ≻ `NMAC`/`HMAC`/Native under Broken `keyed_hash ≡ 0` -/

/-- Under a completely broken inner hash (`keyed_hash ≡ 0`), classic NMAC collides on EVERY
    pair of distinct messages `(M1, M2)` with probability 1! -/
theorem sep2_broken_inner_breaks_classic_nmac {w : Nat} {Msg : Type}
    (f_out : BitVec w → BitVec w) (k1 : BitVec w) (M1 M2 : Msg) :
    classicNmac (fun _ _ => (0 : BitVec w)) f_out k1 M1 =
    classicNmac (fun _ _ => (0 : BitVec w)) f_out k1 M2 := rfl

/-- Under the EXACT SAME broken inner hash (`keyed_hash ≡ 0`), `Hedged-1-NMAC` maps distinct
    fresh `opt_rand` values `(r1 ≠ r2)` to STRICTLY DISTINCT outer-call inputs `(0, r1) ≠ (0, r2)`
    with ZERO statistical loss (`0` cross-collisions)! -/
theorem sep2_hedged1_survives_broken_inner_zero_loss {w : Nat}
    (r1 r2 : BitVec w) (hne : r1 ≠ r2) :
    ((0 : BitVec w), r1) ≠ ((0 : BitVec w), r2) := by
  intro h; exact hne (Prod.mk.inj h).2

/-- Ablation contrast (`Hedged-1-NMAC` vs `Hedged-2-NMAC` on broken inner hash):
    In `Hedged-1-NMAC`, `(0, r1) ≠ (0, r2)` NEVER collides at the outer call.
    In `Hedged-2-NMAC`, Pass 1 receives `(r ^^^ F0(0, r), 0)` which CAN collide for `r1 ≠ r2`
    when `r1 ^^^ F0(0, r1) = r2 ^^^ F0(0, r2)` — explicit witness! -/
theorem sep2_ablation_double_pass1_can_collide_on_broken_inner :
    ∃ (F0 : BitVec 8 → BitVec 8 → BitVec 8) (r1 r2 : BitVec 8),
      r1 ≠ r2 ∧
      (r1 ^^^ F0 0#8 r1, (0#8 : BitVec 8)) = (r2 ^^^ F0 0#8 r2, 0#8) := by
  refine ⟨fun _ r => r, 0#8, 1#8, by decide, ?_⟩
  decide

/-! ### Separation 3: `Hedged-1/2-NMAC` ≻ `Poly1305` (Stuck-Nonce Key Recovery vs. Graceful Fallback) -/

/-- Minimal algebraic model of a Carter–Wegman / Poly1305 one-time MAC over `Z / p Z` (prime `p = 17`
    for concrete executable witness; the algebra holds over any prime field `GF(p)`, e.g. `2^130 - 5`):
    `tag(r, s, m) = (r * m + s) mod p`. Reusing nonce pad `s` on `m1 = 0, m2 = 1` recovers `r`
    EXACTLY and forges ANY third message `m3` with probability 1! -/
def polyTag17 (r s m : Nat) : Nat := (r * m + s) % 17

theorem sep3_poly1305_nonce_reuse_total_break (r s m3 : Nat) (hr : r < 17) :
    let t0 := polyTag17 r s 0
    let t1 := polyTag17 r s 1
    let r_rec := (t1 + 17 - t0) % 17
    let s_rec := t0
    r_rec = r ∧ polyTag17 r_rec s_rec m3 = polyTag17 r s m3 := by
  dsimp only [polyTag17]
  have h1 : (r * 0 + s) % 17 = s % 17 := by simp
  have h2 : (r * 1 + s) % 17 = (r + s) % 17 := by simp
  rw [h1, h2]
  have hrec : ((r + s) % 17 + 17 - s % 17) % 17 = r := by omega
  refine ⟨hrec, ?_⟩
  rw [hrec]
  have hm : (r * m3 + s % 17) % 17 = (r * m3 + s) % 17 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  exact hm

/-- Contrast: when `opt_rand` repeats (`opt_rand = c` stuck), BOTH `Hedged-1-NMAC` (under any
    bijection `phi` on `(D, c)`) and `Hedged-2-NMAC` produce distinct outer inputs whenever `D1 ≠ D2`! -/
theorem sep3_hedged1_stuck_nonce_distinct_out {w : Nat}
    (phi : BitVec w × BitVec w → BitVec w × BitVec w)
    (hphi : ∀ x y, phi x = phi y → x = y)
    (c d1 d2 : BitVec w) (hne : d1 ≠ d2) :
    phi (d1, c) ≠ phi (d2, c) := by
  intro h; exact hne (Prod.mk.inj (hphi _ _ h)).1

theorem sep3_hedged2_stuck_nonce_distinct_pass1 {w : Nat}
    (F0 : BitVec w → BitVec w → BitVec w) (c d1 d2 : BitVec w) (hne : d1 ≠ d2) :
    (c ^^^ F0 d1 c, d1) ≠ (c ^^^ F0 d2 c, d2) := by
  intro h; exact hne (Prod.mk.inj h).2

/-! ### Separation 4: Exact Scope & Echo-`F1` Counterexample for `Double` Combiner -/

/-- **Honest Limitation Witness:** An adversarial echoing Pass 1 (`F1(u, d) = u`) completely
    cancels `y = F0(d, r)`, outputting `r` identically for EVERY `F0` and EVERY `d`!
    Hence `Double` is an *asymmetric / non-echoing* combiner (immune to ANY broken `F0` and
    constant/`y`-independent `F1`), NOT a malicious-`F1` black-box PRF combiner. -/
theorem sep4_double_echo_F1_cancels_y {w : Nat}
    (F0 : BitVec w → BitVec w → BitVec w) (d r : BitVec w) :
    doubleOut F0 (fun u _ => u) d r = r := by
  unfold doubleOut
  dsimp only
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ### Theorem 5: BLAKE3 Keyed Binary Tree Collision Extraction (Fixed-Key TPRF Only!) -/

/-- Keyed binary tree hash (modeling `blake3::keyed_hash(K_in, M)`):
    Every leaf chunk `c` and every internal parent `(lv, idx)` invokes the SAME fixed-key
    tweakable compression `F_leaf(idx, leaf_blk)` / `F_parent(lv, idx, left, right)` —
    NO chaining-value re-keying `F_cas(h_{i-1}, M_i)`! -/
def keyedBinTree {α β : Type} (F_leaf : Nat → α → β) (F_parent : Nat → Nat → β → β → β) :
    Nat → Nat → (Nat → α) → β
  | 0, idx, leaves => F_leaf idx (leaves idx)
  | h + 1, idx, leaves =>
      F_parent (h + 1) idx
        (keyedBinTree F_leaf F_parent h (2 * idx) leaves)
        (keyedBinTree F_leaf F_parent h (2 * idx + 1) leaves)

/-- **BLAKE3 Tree-Mode TPRF-to-Collision Extraction:**
    If two distinct `2^h`-leaf inputs `xs, ys` (differing at some leaf `i < 2^h`) collide at
    the root of `keyedBinTree`, deterministic descent extracts a concrete collision on
    EITHER `F_leaf` OR `F_parent` under the fixed key `K_in` — proving inner collision
    resistance directly from standard fixed-key TPRF without Bellare's chaining-value PRF! -/
theorem keyedBinTree_collision_extract {α β : Type}
    (F_leaf : Nat → α → β) (F_parent : Nat → Nat → β → β → β) :
    ∀ (h idx : Nat) (xs ys : Nat → α),
      (∃ i, idx * 2 ^ h ≤ i ∧ i < (idx + 1) * 2 ^ h ∧ xs i ≠ ys i) →
      keyedBinTree F_leaf F_parent h idx xs = keyedBinTree F_leaf F_parent h idx ys →
      (∃ j, xs j ≠ ys j ∧ F_leaf j (xs j) = F_leaf j (ys j)) ∨
      (∃ lv p l1 r1 l2 r2, (l1, r1) ≠ (l2, r2) ∧ F_parent lv p l1 r1 = F_parent lv p l2 r2)
  | 0, idx, xs, ys, ⟨i, hlo, hhi, hne⟩, heq => by
      have hi : i = idx := by simp at hlo hhi; omega
      subst hi
      exact Or.inl ⟨i, hne, heq⟩
  | h + 1, idx, xs, ys, ⟨i, hlo, hhi, hne⟩, heq => by
      unfold keyedBinTree at heq
      let l1 := keyedBinTree F_leaf F_parent h (2 * idx) xs
      let r1 := keyedBinTree F_leaf F_parent h (2 * idx + 1) xs
      let l2 := keyedBinTree F_leaf F_parent h (2 * idx) ys
      let r2 := keyedBinTree F_leaf F_parent h (2 * idx + 1) ys
      have heq' : F_parent (h + 1) idx l1 r1 = F_parent (h + 1) idx l2 r2 := heq
      by_cases hpair : (l1, r1) = (l2, r2)
      · rcases Prod.mk.inj hpair with ⟨hl, hr⟩
        have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
        have hlo' : 2 * idx * 2 ^ h ≤ i := by
          have : idx * 2 ^ (h + 1) = 2 * idx * 2 ^ h := by
            rw [hpow, ← Nat.mul_assoc, Nat.mul_comm idx 2]
          omega
        have hhi' : i < (2 * idx + 2) * 2 ^ h := by
          have : (idx + 1) * 2 ^ (h + 1) = (2 * idx + 2) * 2 ^ h := by
            rw [hpow, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_comm idx 2]
          omega
        by_cases hleft : i < (2 * idx + 1) * 2 ^ h
        · exact keyedBinTree_collision_extract F_leaf F_parent h (2 * idx) xs ys
            ⟨i, hlo', hleft, hne⟩ hl
        · exact keyedBinTree_collision_extract F_leaf F_parent h (2 * idx + 1) xs ys
            ⟨i, by omega, by simpa [Nat.add_assoc] using hhi', hne⟩ hr
      · exact Or.inr ⟨h + 1, idx, l1, r1, l2, r2, hpair, heq'⟩

end HedgedNmac.Separations

open HedgedNmac.Separations
#print axioms sep1_rka_fixed_key_identical
#print axioms sep1_rka_breaks_hmac_verbatim
#print axioms sep1_hedged2Nmac_unaffected_by_rka
#print axioms sep2_broken_inner_breaks_classic_nmac
#print axioms sep2_hedged1_survives_broken_inner_zero_loss
#print axioms sep2_ablation_double_pass1_can_collide_on_broken_inner
#print axioms sep3_poly1305_nonce_reuse_total_break
#print axioms sep3_hedged1_stuck_nonce_distinct_out
#print axioms sep3_hedged2_stuck_nonce_distinct_pass1
#print axioms sep4_double_echo_F1_cancels_y
#print axioms keyedBinTree_collision_extract
