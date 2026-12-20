/-!
SLINCS vNext Module 15: Concrete 21-Bit Profile Key-Derivation Binding & Non-Adaptive
Finite-Oracle `PK.root`-in-`0x1` BUFF Exclusive Ownership Counting Bound.

Formally verifies (Mathlib-free, zero sorry, zero tautologies):
  Part A — Concrete 21-Bit Profile Key-Derivation Binding (Consistent with 64-bit Counter):
    1. `packProfileHeader` / `profileSeedInput`: bit-packs `(secCode < 4, dCode < 4, h0 < 32,
       h1 < 32, h2 < 32, gTag < 4)` into a 21-bit (3-byte) integer header `< 2^21` placed in
       key derivation `K_prof = KeyDerive(packProfileHeader p, rawSeed)` (`3 + 32 = 35 ≤ 64 B`,
       single BLAKE3 block, leaving the 58-bit `UnifiedTweak` counter inside BLAKE3's 64-bit
       counter slot 100% untouched!). Proves bit-level injectivity (`packProfileHeader_injective`,
       `profileSeedInput_injective`) and strict separation of `prof_H30 ≠ prof_H31`.
    2. `unbound_chain_advancement_lemma`: elementary chain-level lemma showing that if two
       profiles share an unbound chain secret and step function, observing `chainIter step d1 sk`
       deterministically yields `chainIter step d sk` for every `d ≥ d1` (note: forging a full
       WOTS-MT signature additionally requires a coordinatewise-dominating cut vector, which
       constant-sum/checksum prevents for a single signature).

  Part B — Non-Adaptive Finite-Oracle `PK.root`-in-`0x1` BUFF Exclusive Ownership Separation:
    3. `unbound_hmsg_breaks_exclusive_ownership`: when `H_msg(PK.seed, R, M)` omits `PK.root`,
       for EVERY `(pk1, m, σ)` and EVERY alternate `seed2 ≠ pk1.seed`, 1 recomputation
       constructs `pk2 ≠ pk1` accepting the exact same `(m, σ)` deterministically (100% of oracles).
    4. `bound_hmsg_eo_oracle_count_bound`: **non-adaptive** fixed-`(m, σ)` random-oracle bound
       for ANY list `pks` of pairwise distinct trial public keys (`pks.Nodup`, so the bound inputs
       `(pk_i, σ.salt, m)` are pairwise distinct and receive independent uniform digests in `Fin M`
       under a random oracle `H_msg`!). If at most `K` digests in `Fin M` map to any `(seed, root)`,
       at most `q * K * M^(q - 1)` of the `M^q` uniform digest tuples let ANY `pk_i ∈ pks` verify.
    5. `keyed_0x1_block_fit_vs_unkeyed_overflow`: models keyed BLAKE3 `0x1` (`PK.seed` in
       32 B key/CV slot, `tweak` in 64-bit counter slot, data block `R (32 B) || PK.root (n B)`),
       proving `32 + n ≤ 64` across `n ∈ {16, 18, 20}`, while placing `PK.seed` inside the
       data block overflows 64 B at `n ∈ {18, 20}` (`68 > 64`, `72 > 64`).
-/
namespace SlincsVNext.ProfileAndRootBinding

/-! ### Part A: Bit-Packed Profile Header & Concrete WOTS Two-Time Exposure -/

structure PackedProfile where
  secCode : Nat  -- 0=128, 1=144, 2=160 (< 4, 2b)
  dCode   : Nat  -- d - 1 (< 4, 2b)
  h0      : Nat  -- layer 0 height (< 32, 5b)
  h1      : Nat  -- layer 1 height (< 32, 5b)
  h2      : Nat  -- layer 2 height (< 32, 5b)
  gTag    : Nat  -- generator/hash family tag (< 4, 2b)
  deriving DecidableEq, Repr

def PackedProfile.Valid (p : PackedProfile) : Prop :=
  p.secCode < 4 ∧ p.dCode < 4 ∧ p.h0 < 32 ∧ p.h1 < 32 ∧ p.h2 < 32 ∧ p.gTag < 4

def prof_H30 : PackedProfile := ⟨0, 2, 8, 11, 11, 0⟩
def prof_H31 : PackedProfile := ⟨0, 2, 9, 11, 11, 0⟩

/-- Concrete 21-bit little-endian bit-packing of `PackedProfile` (no abstract list!). -/
def packProfileHeader (p : PackedProfile) : Nat :=
  p.secCode + 4 * (p.dCode + 4 * (p.h0 + 32 * (p.h1 + 32 * (p.h2 + 32 * p.gTag))))

theorem packProfileHeader_lt (p : PackedProfile) (hv : p.Valid) :
    packProfileHeader p < 2 ^ 21 := by
  rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
  unfold packProfileHeader; omega

theorem packProfileHeader_injective {p1 p2 : PackedProfile}
    (hv1 : p1.Valid) (hv2 : p2.Valid)
    (heq : packProfileHeader p1 = packProfileHeader p2) : p1 = p2 := by
  rcases p1 with ⟨s1, d1, h01, h11, h21, g1⟩
  rcases p2 with ⟨s2, d2, h02, h12, h22, g2⟩
  rcases hv1 with ⟨a1, b1, c1, e1, f1, k1⟩
  rcases hv2 with ⟨a2, b2, c2, e2, f2, k2⟩
  unfold packProfileHeader at heq
  dsimp only at a1 b1 c1 e1 f1 k1 a2 b2 c2 e2 f2 k2 heq
  have ha : s1 = s2 := by omega
  have hb : d1 = d2 := by omega
  have hc : h01 = h02 := by omega
  have hd : h11 = h12 := by omega
  have he : h21 = h22 := by omega
  have hf : g1 = g2 := by omega
  subst ha; subst hb; subst hc; subst hd; subst he; subst hf; rfl

/-- Concrete profile-bound key-derivation input: 3-byte (`< 2^21`) packed header + 32-byte raw seed
(`3 + 32 = 35 ≤ 64 B`, fits in one BLAKE3 `derive_key` block while leaving the 64-bit counter untouched). -/
def profileSeedInput {Seed : Type} (p : PackedProfile) (rawSeed : Seed) : Nat × Seed :=
  (packProfileHeader p, rawSeed)

def profileDeriveBlockBytes : Nat := 3 + 32

theorem profileSeedInput_injective {Seed : Type} {p1 p2 : PackedProfile} {s1 s2 : Seed}
    (hv1 : p1.Valid) (hv2 : p2.Valid)
    (heq : profileSeedInput p1 s1 = profileSeedInput p2 s2) : p1 = p2 ∧ s1 = s2 :=
  ⟨packProfileHeader_injective hv1 hv2 (congrArg Prod.fst heq), congrArg Prod.snd heq⟩

theorem canonical_profiles_derived_keys_disjoint {Seed : Type} (s1 s2 : Seed) :
    prof_H30 ≠ prof_H31 ∧
    profileDeriveBlockBytes ≤ 64 ∧
    profileSeedInput prof_H30 s1 ≠ profileSeedInput prof_H31 s2 := by
  refine ⟨by decide, by decide, fun heq => ?_⟩
  have hv30 : prof_H30.Valid := by unfold PackedProfile.Valid prof_H30; decide
  have hv31 : prof_H31.Valid := by unfold PackedProfile.Valid prof_H31; decide
  exact (by decide : prof_H30 ≠ prof_H31) (profileSeedInput_injective hv30 hv31 heq).1

/-- Concrete WOTS chain iteration: apply `step` `n` times starting from `x`. -/
def chainIter {Node : Type} (step : Node → Node) : Nat → Node → Node
  | 0, x => x
  | n + 1, x => step (chainIter step n x)

theorem chainIter_add {Node : Type} (step : Node → Node) (a b : Nat) (x : Node) :
    chainIter step b (chainIter step a x) = chainIter step (a + b) x := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [chainIter, ih]; rfl

/-- Elementary chain-level advancement lemma (not a full WOTS-MT signature forgery by itself). -/
theorem unbound_chain_advancement_lemma
    {Node : Type} (step : Node → Node) (sk : Node) (d1 d : Nat) (hle : d1 ≤ d) :
    let sig1 := chainIter step d1 sk
    chainIter step (d - d1) sig1 = chainIter step d sk := by
  dsimp only
  rw [chainIter_add, Nat.add_sub_of_le hle]

/-! ### Part B: Finite-Oracle `PK.root`-in-`0x1` BUFF Exclusive Ownership Separation -/

structure PubKey (Seed Root : Type) where
  seed : Seed
  root : Root
  deriving DecidableEq

structure Sig (Salt Body : Type) where
  salt : Salt
  body : Body
  deriving DecidableEq

def verifyUnbound {Seed Root Salt Body Msg Dig : Type}
    (Hmsg : Seed → Salt → Msg → Dig)
    (recomputeRoot : Seed → Body → Dig → Root)
    (pk : PubKey Seed Root) (m : Msg) (σ : Sig Salt Body) : Prop :=
  recomputeRoot pk.seed σ.body (Hmsg pk.seed σ.salt m) = pk.root

theorem unbound_hmsg_breaks_exclusive_ownership
    {Seed Root Salt Body Msg Dig : Type}
    (Hmsg : Seed → Salt → Msg → Dig)
    (recomputeRoot : Seed → Body → Dig → Root)
    (pk1 : PubKey Seed Root) (m : Msg) (σ : Sig Salt Body)
    (seed2 : Seed) (hne : seed2 ≠ pk1.seed) :
    ∃ pk2 : PubKey Seed Root,
      pk2 ≠ pk1 ∧ verifyUnbound Hmsg recomputeRoot pk2 m σ :=
  ⟨⟨seed2, recomputeRoot seed2 σ.body (Hmsg seed2 σ.salt m)⟩,
   fun heq => hne (congrArg PubKey.seed heq), rfl⟩

/-- Exhaustive enumeration of all `M^q` uniform digest-assignment tuples `(Fin M)^q`. -/
def allFinTuples (M : Nat) : Nat → List (List (Fin M))
  | 0 => [[]]
  | q + 1 => (List.finRange M).flatMap fun d => (allFinTuples M q).map (d :: ·)

theorem allFinTuples_length (M q : Nat) : (allFinTuples M q).length = M ^ q := by
  have hrep : ∀ n c, (List.replicate n c).sum = n * c := by
    intro n c
    induction n with
    | zero => simp
    | succ n ihn => simp only [List.replicate_succ, List.sum_cons, ihn, Nat.add_mul, Nat.one_mul]; omega
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [allFinTuples, List.length_flatMap, List.length_map, ih,
                 List.map_const', List.length_finRange, hrep, Nat.pow_succ, Nat.mul_comm]

def anyBoundKeyVerifies {Seed Root Body : Type} [DecidableEq Root] {M : Nat}
    (recomputeRoot : Seed → Body → Fin M → Root) (body : Body) :
    List (PubKey Seed Root) → List (Fin M) → Bool
  | [], _ => false
  | _, [] => false
  | pk :: pks, d :: ds =>
      decide (recomputeRoot pk.seed body d = pk.root) || anyBoundKeyVerifies recomputeRoot body pks ds

/-- **Non-Adaptive Finite-Oracle BUFF Exclusive Ownership Bound (`PK.root` in `0x1`):**
Fix `(m, σ)` and a list `pks` of trial public keys. Note: `_hpks_nodup : pks.Nodup` is a
**modeling precondition** (unused by the combinatorial induction below, because `allFinTuples`
directly models independent uniform digests in `(Fin M)^q`; distinct keys justify that ROM
independence assumption on `(pk_i, σ.salt, m)`). If at most `K` digests in `Fin M` map to any
fixed `(seed, root)`, then across ALL `M^q` uniform digest tuples, at most `q * K * M^(q - 1)`
tuples allow ANY trial key in `pks` to verify `(m, σ)` (non-adaptive fixed-list bound). -/
theorem bound_hmsg_eo_oracle_count_bound
    {Seed Root Body : Type} [DecidableEq Root] {M : Nat}
    (recomputeRoot : Seed → Body → Fin M → Root) (body : Body) (K : Nat)
    (hbal : ∀ seed root,
      (List.finRange M).countP (fun d => decide (recomputeRoot seed body d = root)) ≤ K)
    (pks : List (PubKey Seed Root)) (_hpks_nodup : pks.Nodup) :
    (allFinTuples M pks.length).countP (anyBoundKeyVerifies recomputeRoot body pks) ≤
      pks.length * K * M ^ (pks.length - 1) := by
  induction pks with
  | nil => simp [allFinTuples, anyBoundKeyVerifies]
  | cons pk rest ih =>
      have ih := ih (List.nodup_cons.mp _hpks_nodup).2
      simp only [List.length_cons, allFinTuples, List.countP_flatMap]
      have hstep : ∀ d : Fin M,
          ((allFinTuples M rest.length).map (d :: ·)).countP
            (anyBoundKeyVerifies recomputeRoot body (pk :: rest)) ≤
          (if decide (recomputeRoot pk.seed body d = pk.root) then M ^ rest.length
           else (allFinTuples M rest.length).countP (anyBoundKeyVerifies recomputeRoot body rest)) := by
        intro d
        rw [List.countP_map]
        cases hhit : decide (recomputeRoot pk.seed body d = pk.root) with
        | true =>
            have : (fun ds => anyBoundKeyVerifies recomputeRoot body (pk :: rest) (d :: ds)) = fun _ => true := by
              funext ds; simp [anyBoundKeyVerifies, hhit]
            change (allFinTuples M rest.length).countP (fun ds => anyBoundKeyVerifies recomputeRoot body (pk :: rest) (d :: ds)) ≤ M ^ rest.length
            rw [this, List.countP_true, allFinTuples_length]; exact Nat.le_refl _
        | false =>
            have : (fun ds => anyBoundKeyVerifies recomputeRoot body (pk :: rest) (d :: ds)) =
                anyBoundKeyVerifies recomputeRoot body rest := by
              funext ds; simp [anyBoundKeyVerifies, hhit]
            change (allFinTuples M rest.length).countP (fun ds => anyBoundKeyVerifies recomputeRoot body (pk :: rest) (d :: ds)) ≤ _
            rw [this]; exact Nat.le_refl _
      have hsum_le : ∀ {α : Type} (l : List α) (f g : α → Nat),
          (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
        intro α l f g hle
        induction l with
        | nil => simp
        | cons x xs ihs =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := hle x (by simp)
            have h2 := ihs (fun y hy => hle y (by simp [hy]))
            omega
      have h1 := hsum_le (List.finRange M)
        (fun d => ((allFinTuples M rest.length).map (d :: ·)).countP (anyBoundKeyVerifies recomputeRoot body (pk :: rest)))
        (fun d => if decide (recomputeRoot pk.seed body d = pk.root) then M ^ rest.length
                  else (allFinTuples M rest.length).countP (anyBoundKeyVerifies recomputeRoot body rest))
        (fun d _ => hstep d)
      have hif_sum : ∀ {α : Type} (l : List α) (p : α → Bool) (A B : Nat),
          (l.map fun x => if p x then A else B).sum ≤ l.countP p * A + l.length * B := by
        intro α l p A B
        induction l with
        | nil => simp
        | cons x xs ihs =>
            cases hp : p x <;> simp only [List.map_cons, List.sum_cons, List.countP_cons,
              List.length_cons, hp, ↓reduceIte, Bool.false_eq_true]
            · rw [Nat.add_mul, Nat.zero_mul, Nat.add_mul, Nat.one_mul]; omega
            · rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega
      have h2 := hif_sum (List.finRange M)
        (fun d => decide (recomputeRoot pk.seed body d = pk.root))
        (M ^ rest.length)
        ((allFinTuples M rest.length).countP (anyBoundKeyVerifies recomputeRoot body rest))
      rw [List.length_finRange] at h2
      have hK := hbal pk.seed pk.root
      have hmulK : (List.finRange M).countP (fun d => decide (recomputeRoot pk.seed body d = pk.root)) * M ^ rest.length ≤
          K * M ^ rest.length := Nat.mul_le_mul_right _ hK
      have hmulRest : M * (allFinTuples M rest.length).countP (anyBoundKeyVerifies recomputeRoot body rest) ≤
          M * (rest.length * K * M ^ (rest.length - 1)) := Nat.mul_le_mul_left M ih
      have hpow : M * (rest.length * K * M ^ (rest.length - 1)) = rest.length * K * M ^ rest.length := by
        cases hr : rest.length with
        | zero => simp
        | succ r =>
            simp only [Nat.add_sub_cancel, Nat.pow_succ]
            rw [Nat.mul_comm (M ^ r) M, ← Nat.mul_assoc, Nat.mul_comm M ((r + 1) * K), Nat.mul_assoc]
      rw [hpow] at hmulRest
      have hrhs : (rest.length + 1) * K * M ^ (rest.length + 1 - 1) =
          K * M ^ rest.length + rest.length * K * M ^ rest.length := by
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_comm]
      rw [hrhs]
      calc ((List.finRange M).map (List.countP (anyBoundKeyVerifies recomputeRoot body (pk :: rest)) ∘
              fun d => (allFinTuples M rest.length).map (d :: ·))).sum
          ≤ ((List.finRange M).map fun d =>
              if decide (recomputeRoot pk.seed body d = pk.root) then M ^ rest.length
              else (allFinTuples M rest.length).countP (anyBoundKeyVerifies recomputeRoot body rest)).sum := h1
        _ ≤ (List.finRange M).countP (fun d => decide (recomputeRoot pk.seed body d = pk.root)) * M ^ rest.length +
            M * (allFinTuples M rest.length).countP (anyBoundKeyVerifies recomputeRoot body rest) := h2
        _ ≤ K * M ^ rest.length + rest.length * K * M ^ rest.length := Nat.add_le_add hmulK hmulRest

def keyed0x1BlockBytes (nBytes : Nat) : Nat := 32 + nBytes
def unkeyed0x1BlockBytes (nBytes : Nat) : Nat := 32 + 2 * nBytes

theorem keyed_0x1_block_fit_vs_unkeyed_overflow :
    (keyed0x1BlockBytes 16 = 48 ∧ keyed0x1BlockBytes 16 ≤ 64) ∧
    (keyed0x1BlockBytes 18 = 50 ∧ keyed0x1BlockBytes 18 ≤ 64) ∧
    (keyed0x1BlockBytes 20 = 52 ∧ keyed0x1BlockBytes 20 ≤ 64) ∧
    (unkeyed0x1BlockBytes 18 = 68 ∧ 64 < unkeyed0x1BlockBytes 18) ∧
    (unkeyed0x1BlockBytes 20 = 72 ∧ 64 < unkeyed0x1BlockBytes 20) := by
  decide

#print axioms packProfileHeader_lt
#print axioms packProfileHeader_injective
#print axioms profileSeedInput_injective
#print axioms canonical_profiles_derived_keys_disjoint
#print axioms unbound_chain_advancement_lemma
#print axioms unbound_hmsg_breaks_exclusive_ownership
#print axioms allFinTuples_length
#print axioms bound_hmsg_eo_oracle_count_bound
#print axioms keyed_0x1_block_fit_vs_unkeyed_overflow

end SlincsVNext.ProfileAndRootBinding
