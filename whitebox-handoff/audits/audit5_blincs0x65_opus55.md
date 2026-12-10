# Audit 5: Isolated Hostile Audit of BLINCS-0x65

**Auditor:** Opus 5.5, working in isolation and adversarially
**Audited, read-only:** `BLINCS_0x65.md`, `blincs_0x65_ref.py`, `breakthrough-fB3/lean-check/Blincs128/Blincs0x65.lean`
**Work directory:** `audit5_work/`. Every script and its `.log` is there. The official-BLAKE3 oracle is the Rust `blake3` crate via pip `blake3==1.0.12`, plus `/opt/homebrew/bin/b3sum`.

---

## Verdict

**No CRITICAL finding. I found no forgery, no SUF-CMA malleability, no domain-separation collision and no spec-vs-code bit-packing error.** The construction is a straightforward use of unmodified keyed BLAKE3 with `seek = 64·t`, and its concrete wire and Verify logic held up under every attack I ran. That includes a true KeyGen→Sign→Verify round trip, which the authors never ran, and 13,506 tampering attempts on a real signature.

The documents around the construction are much weaker than the construction itself:

- The reference's "5/5 PASS" validation is **vacuous**: `verify_sig` returns `True` **zero** times in its self-test.
- The "standard-model FORS Theorem C1" cannot hold as stated, and its number is misquoted.
- Theorem I's "zero tree hashing" isolation can be escaped by any forger.
- Several §3–§4 claims (quantum, ARX certificate meaning, Sign cost) are overclaimed or wrong.

| Severity | Count | IDs |
|---|---:|---|
| CRITICAL | 0 | — |
| HIGH | 3 | H1 vacuous self-test / no KAT · H2 "standard-model" FORS C1 is incoherent and misquoted · H3 Theorem I isolation escape via long `M*` |
| MEDIUM | 5 | M1 Theorem I/II missing terms · M2 §4 certificate→security mapping · M3 quantum `MAXDEPTH` overclaim · M4 normative spec under-specified · M5 Sign-cost claim wrong |
| LOW | 7 | L1 Lean overclaims · L2 domain-table labelling · L3 fault-hardening "should" · L4 `0x1` `b=40` HR0 shape · L5 wire micro-optimisations · L6 hand-annotated stats · L7 arithmetic slip `117` vs `116` |
| VERIFIED-SOLID | 12 | V1–V12 |

### Reproduce everything

```bash
cd /Users/jasonhadler/tmp/blincs-0x64-research/audit5_work
uv venv -q .venv && uv pip install -q --python .venv/bin/python blake3 mpmath
cc -O3 -march=native -o l2leaves l2leaves.c
.venv/bin/python a1_api_fidelity.py        # BLAKE3 API fidelity (V1)
.venv/bin/python a2_selftest_vacuous.py    # H1
.venv/bin/python a3_kat_roundtrip.py       # true KAT, counts, SUF probes (~50 s)
.venv/bin/python a4_numerics.py            # H2, M3, M5 numbers
.venv/bin/python a5_exhaustive_tamper.py   # 13,506 wire mutations (12 procs, ~45 s)
.venv/bin/python a7_domain_packing.py      # domain table / bit-packing
.venv/bin/python a8_short_core_escape.py   # H3
(cd ../../breakthrough-fB3/lean-check && lake env lean ../../blincs-0x64-research/audit5_work/a6_axioms.lean)  # L1
```

---

## HIGH

### H1: The reference self-test never sees a valid signature, so every "PASS" about Verify or tampering is vacuous

`self_test()` signs with a made-up `kv_test = bytes(0xA0+i)` that is **not** the public key. It also uses fake authentication paths such as `bytes([m, h]) * 8`. The final check `h_kv(pk_seed, root) == kv_test` therefore always fails, so `verify_sig` always returns `False`. The assertion `res == (reconstructed_kv == kv_test)` then passes as `False == False`.

PASS 4's tamper test inherits this: it "rejects" tampered copies of a signature that was already invalid. There is no KeyGen and no Sign function anywhere in `blincs_0x65_ref.py`. The spec's claim "PASS 3–5: … byte-tamper rejection … all verified" has no evidential value.

**Reproduction** (`a2_selftest_vacuous.py`, log `a2_selftest_vacuous.log`). The script wraps `verify_sig` with a spy and mutation-tests the reference:

```
[A2.1] verify_sig return values seen inside self_test(): [(0, 6516, False), (32, 6516, False), ... 15 calls ...]
[A2.1] number of True results: 0
[A2.2] MUTANT SURVIVED (self-test still prints 'ALL 5/5 PASSED'): M1 final check always False
[A2.2] MUTANT SURVIVED (self-test still prints 'ALL 5/5 PASSED'): M2 drop WOTS sum==72 check
[A2.2] mutant killed: M3 drop ctr_w range check ()
[A2.2] MUTANT SURVIVED (self-test still prints 'ALL 5/5 PASSED'): M4 layer-2 top path uses tree=1
```

Three of the four mutants pass:

- A verifier that **always rejects** passes.
- A verifier that **drops the WOTS+C `sum == 72` check** passes. That check is what makes WOTS+C secure: without it, digits can be lowered at will and the scheme is forgeable.
- A verifier whose layer-2 top path is **non-interoperable** passes.

**Fix (done here as audit evidence).** `kat_lib.py` and `a3_kat_roundtrip.py` implement a real KeyGen and Sign. The layer-2 WOTS+C leaves come from an independent C re-implementation, `l2leaves.c`, spot-checked against the reference's own functions. Everything else, including the ref's `verify_sig`, is the reference code. Results (`a3_kat_roundtrip.log`):

```
pk = K_v = 9eea69ddb7669462a4526e3b9472c1eb43583b56b5bc639c21d4ad649f11bb7b   (master_seed = 00 01 .. 1f)
|M|=0,1,32,64      verify=True  verify_calls=635  flags=[27]
|M|=65,1024,1025,2500 verify=True (636/650/652/676 calls)
|M|=1 MiB          verify=True  calls=18,041
KeyGen compressions = 18,874,371  (matches spec exactly)
sha256(sig, M="A"*64, opt_rand=0^32) = b5c2a6a3d8c00557327bc36f795746b6f46dea450941d367e73c79a27c2885f8
```

The authors should ship `KeyGen` and `Sign` in the reference and commit KAT files (`pk`, `sig`, `sha256`) for |M| ∈ {0, 1, 32, 64, 65, 1024, 1025, 1 MiB} in both deterministic and hedged modes. The self-test must assert `verify_sig(...) is True` on the genuine signature before any rejection test.

### H2: "Standard-model FORS (Theorem C1, zero ROM on `0x3`) … modeling `0x3` solely as a PRF … `2^-134.73`" cannot be correct, and the number is not the cover probability

1. **The model doesn't make sense.** `0x3` is keyed by `K_v`, which is the **public key**. `cv_sub` is a public function of `(R, μ)`, and the grind step is keyed by `cv_sub`.
   - PRF security says nothing once the adversary holds the key, and every adversary can evaluate `0x3` itself.
   - So no reduction to PRF security of `0x3` can bound the FORS cover probability.
   - What FORS-with-grinding actually needs is **interleaved target subset resilience (ITSR)** of `H_SUBSET`, a non-standard hash property (Bernstein–Hülsing–Kölbl–Niederhagen–Rijneveld–Schwabe 2019; Hülsing–Kudinov 2022). In practice it is only ever argued in the (Q)ROM.
2. **The number is misquoted.** The exact per-subset cover probability for k=16, a=10, H=31, q_s=10⁹ is **2^-133.77**, not 2^-134.73. From `a4_numerics.log`:
   ```
   [A4.1] q_s=1e+09: per-subset FORS cover = 2^-133.77;  x 2^-g (g=10) = 2^-143.77;  x 2^-8 = 2^-141.77
   ```
   - The spec's own "ideal g=10" value `2^-143.77` implies a base of 133.77. Its "standard-model" value 134.73 is therefore **stronger than the true ideal cover probability**, which is impossible for a weaker model.
   - `2^-134.73` comes from the earlier 0x63/0x64 C1 statement `Pr_unif[ρ_emp > 2^-118] ≤ 2^-134.73`. That is a tail bound for a **uniform function**, i.e. itself a ROM/ITSR-type statement (already flagged in `audit2`). It is not a cover probability.
3. **Nothing in Lean covers 0x65's FORS parameters.** `Blincs128/Params.lean` has `forsGrind := 8` and `sigBytes = 6520`. `theoremC1_*` in `SecurityBounds.lean` and `ForsOccupancy.lean` are instantiated for 0x63/0x64 parameters. Nothing mechanises `g=10`, `ctr_f < 2^20`, or 6,516 B.

**Fix.** Delete the "standard-model FORS" bullet. State the honest version:

> In the ROM for `0x3`-grind (equivalently: assuming ITSR of `H_SUBSET`), single-user FORS forgery probability per grind query ≤ 2^-10 · 2^-133.77 = 2^-143.77.

Add Lean instantiations for 0x65's own parameters, or stop citing Lean for them.

### H3: Theorem I's "zero tree hashing" isolation is escapable, because Verify accepts any `|M*|`

Theorem I restricts the **signing** use case to |M| ≤ 64 and claims that "100.000% of … Verify … executes exclusively single-call `f_B3(d=27)`". But the verifier, in the spec and in `verify_sig`, accepts messages of any length, and the **forger chooses `M*`**.

In case 3b of Theorem I, `(R*, μ*) = (R_i, μ_i)` with `M* ≠ M_i`. Here a forger may submit `|M*| > 64`. The required property is then a **cross-length** target collision:

```
f_B3(K_M, pad(M_i), 0, |M_i|, 27)  ==  BLAKE3-tree(K_M, M*),   |M*| > 64
```

That is a property of BLAKE3's multi-block/tree mode. Theorem I's slogan says this mode is never relied on. Likewise, the Lean lemma `short_msg_single_flag_immunity` only holds under the hypothesis `prog.onlyIn ShortCoreSlice`, which is **false** for Verify on attacker input.

**Reproduction** (`a8_short_core_escape.py`): Verify, run on a real signature but with a forger-chosen long message, executes tree flags:

```
[A8] verify_sig(pk, |M*|=65,   sig_for_64B_msg) -> False; compressions=5,  flags=[17, 26, 27]
[A8] verify_sig(pk, |M*|=4096, sig_for_64B_msg) -> False; compressions=70, flags=[16, 17, 18, 20, 27, 28]
```

**Impact.** This is not a forgery, because BLAKE3's tree mode is believed secure. But the main selling point of the design, a reliance set isolated to the short-message core, is false as specified.

**Fix.** Choose one:

- **(a)** Define a normative *short-message profile* in which Verify **MUST** reject |M| > 64 before hashing. Bind the profile into the key, e.g. via a distinct `SUITE_ID_64` → distinct `K_suite`/`P`/`H_CONST`, so the same key can never be verified under the long profile.
- **(b)** Restate Theorem I: "for adversaries whose *forgery message* also satisfies |M*| ≤ 64", and add the cross-length TCR term to the general theorem.

---

## MEDIUM

### M1: Theorems I and II are lists of named advantages with missing or mislabelled terms, and give no concrete total bound

1. **No final inequality.** Neither theorem says `Adv ≤ Σ terms ≤ 2^-x`. A security level cannot be read off them.
2. **No SM-DSPR / undetectability term.** Item 4 cites only `h-sm-tcr`, `sm-ud`/`sm-ow`. The tight SPHINCS+ proof (Hülsing–Kudinov, ASIACRYPT 2022) needs PRF + **SM-TCR + SM-DSPR** (plus ITSR) for chain (`0x9`) and leaf (`0x5`) preimage-to-forgery steps. OW+TCR alone gives a loose reduction. Either add SM-DSPR for `0x5` and `0x9`, or cite the specific WOTS-TW/FORS-TW proof being used.
3. **Item 3a is mislabelled.** It reads "fixed-key (`K_v`), fixed-tweak 256-bit TCR break, Factor-1".
   - The key `K_v` is fixed and public *before* the targets exist. The targets `(R_i‖μ_i)` are random and there are **q_s per user**.
   - So this is multi-target second-preimage resistance (`mt-SPR`) of `f_B3(K_v,·)`, with loss factor q_s ≈ 2^30 (generic 2^256/2^30 = 2^226). It is not TCR, and not "Factor-1".
   - Numerically irrelevant, but the label is wrong.
4. **The non-minimal-`ctr_f` case is missing.** Case 3c is `(R*, μ*, ctr_f*) = (R_i, μ_i, ctr_{f,i})`. But a forger can keep `(R_i, μ_i)` and present a **different valid** `ctr_f' > ctr_{f,i}`. Verify does not and cannot enforce minimality (`a3` §A3.5: `ctr_f' ∈ {1264, 1409, …}` all parse-valid). That case falls into the FORS/ITSR term on an *already-signed* `cv_sub`. The ITSR game must explicitly allow grinding on signed `cv_sub` values.
5. **The key distribution in case 3b is unstated.** `K_{M,i} = B3(K_v, R_i, 0x2≪54)` is a public deterministic function of a PRF output. TCR must be stated for that key distribution, or `0x2` K_M must be assumed to output near-uniform keys (a PRG-type assumption on a public-key call).
6. **Theorem II PRF term.** For |M| > 64, `0x0` is a PRF of BLAKE3 keyed tree mode under *adaptively chosen* messages, with public outputs `R`. This is fine, but it is the same term as Theorem I item 1 extended. Say so, rather than presenting it as new.

### M2: The §4 ARX certificate table mis-states what the certificates prove for 0x65

Checked against the CNF generators in `/Users/jasonhadler/tmp/arx-sat/run_collout_and_certs.py`, `arx_sat_m0.py` and `arx_sat_fb3.py`:

- **(a) The folded output without `^K` is correctly modelled** (VERIFIED, see V10). But the property is wrong for the PRF row.
  - `CERT_collout_blake_blake_coll_256_r3_b26` constrains `Δs[i] == Δs[i+8]` for `i<8`, i.e. a **zero difference on the folded output**: a collision.
  - A PRF distinguisher for `0x4/0x8/0xE(1)/0xF` can use **any fixed output difference**. The composable single-trail bound for arbitrary output difference is 45 (T, 3SR) + 28 + 28 + 12 (free 3SR) = **113 bits**, not 128.
  - The "Security meaning" column ("BOTH … bounds proved ≤ 2^-128", implying PRF) overstates. The linear bound `|cor|² ≤ 2^-130` does apply to the PRF.
- **(b) "Strictly past 64-bit birthday floor" uses the wrong benchmark.** The tree and chain domains need **target**-collision resistance.
  - A message-difference differential `Δ → 0` with probability p, applied to an honest node input, *is* a second-preimage/TCR attack costing ≈1/p.
  - The relevant floor is therefore 128 bits for `0x5–0xC` and 256 bits for `0x2/0x3`.
  - The certified lower bounds are only 57 (`b=32`), 74 (`b=16`) and 46 (`0x2`, 256-bit).
  - These are segment-split *lower* bounds, so there is no attack. But they give no evidence for the claimed 128/256-bit security, which rests entirely on BLAKE3's public cryptanalysis.
- **(c) Domains missing from the table.**
  - `0x0 H_SALT`: secret key, **adversary-chosen M up to a full 64-B block (HR0 skip possible), public outputs R**. It is the one PRF in the system with chosen inputs, and has no row.
  - `0x3` pre: `b=64` with `μ` in `m[8..15]`.
  - `0x1` K_V: `b=40`, see L4.
  - `0xD` and `0xE(0)`: both `b=64`.
  - Note that `BIT_LEVEL_ARX_BREAKTHROUGH.md` labels `0xD..0xF` as "m=0", but `0xD` and `0xE(0)` have 64-byte messages.
- **(d) The `0x3`-grind certificate (`b=4`, "≥117 bits") answers the wrong question.**
  - It bounds collisions between counters `ctr_f ≠ ctr_f'` under a fixed `cv_sub`. Such a collision has **no security consequence**: it just repeats a subset.
  - What `0x3`-grind needs is pseudo-randomness of index selection under *adversarially chosen* `cv_sub` (key/CV differences: the free-start/related-key class).
- **(e)** The `0x3` 7R arithmetic is wrong by one bit: see L7.
- **(f)** In `arx_sat_m0.py` the "K" class is `active_words = range(4,12)`. That is ChaCha's key layout; BLAKE3's key/CV is `v[0..7]`. 0x65's headline row uses only the T class (`v[12..15]` = counter, `b`, `d`, which is correct for BLAKE3), so this does not change 0x65's numbers. Any BLAKE "fixed-key `K`-only" claim, however, is mislabelled.

**Fix.** Re-label the column as "certified single-trail lower bound (evidence only)". Add the missing rows. Report the 113-bit arbitrary-output figure for the PRFs. State plainly that 128-bit TCR for `0x5–0xC` rests on BLAKE3's public cryptanalysis, not on these certificates.

### M3: The quantum `MAXDEPTH` paragraph contradicts itself and overclaims Category 1

The formula `W ≳ (2^128 / D_max) · d · g` is the right shape: P = N d²/D² machines give W = N·d·g/D. The spec's numbers are where it goes wrong:

- **The implied circuit size is impossibly small.** "2^104–2^112 at `MAXDEPTH` 2^40" implies **d·g = 2^16–2^24**.
  - A reversible 7-round BLAKE3 compression has 336 32-bit modular additions, computed and uncomputed: ≈ 2^17 gates at depth ≈ 2^13, so **d·g ≈ 2^30**.
  - That gives W ≈ 2^118 at D=2^40 and 2^94 at D=2^64 (`a4_numerics.log` §A4.5).
- **"Matching or exceeding NIST Category 1 (AES-128)" is false by the spec's own numbers.** NIST's Category-1 reference is AES-128 ≈ 2^170/MAXDEPTH gates, i.e. **2^130** at D=2^40 and **2^106** at D=2^64. The quoted 2^104–2^112 and 2^80–2^88 are 2^18–2^26 *below* those.
- **Even with realistic d·g, the spec does not reach Cat-1.** A 128-bit-output preimage on a cheaper-than-AES circuit sits about 2^9–2^12 below NIST's AES-128 figure. This is the same structural position as SLH-DSA-128, which NIST accepts, but it is not "exceeding".

**Fix.** Replace the paragraph with:

> Generic quantum preimage on 128-bit `f_B3` targets costs ≈ 2^(128+log₂(d·g))/D ≈ 2^158/D gates (d·g ≈ 2^30), about 2^12 below NIST's AES-128 reference (2^170/D). This is the same position as SLH-DSA-128s/f. No QROM proof is claimed for FORS grinding.

### M4: The "normative" specification can't be implemented interoperably from the document alone

§2 promises "Algorithms", but there is no KeyGen, Sign or Verify pseudocode. The following exist **only** in the Python, and the reference has no KeyGen or Sign at all:

- Merkle left/right rule (`idx & 1`).
- Node index convention: `u` is the index *after* the shift; FORS uses the global `u = (m ≪ (10−h)) + idx`.
- FORS leaf index `g = 1024·m + x_m`, and the PRF pair `g ≫ 1` with half-select `g & 1`.
- WOTS chain direction: the signature reveals position `3 − d`, and the verifier applies steps `3−d … 2`.
- Digit decoding order: four 2-bit digits per byte, LSB first.
- 2-ary commit order for `0x7` and `0xA`.
- Order inside each wave: 16 FORS, then `l0`, then `l1`, `l2lo`, `l2hi`.
- Hypertree index math: `gi1 = J≫7`, `gi2 = J≫15`, `top_mid = node(h=8, k2≫8)`.
- What the signer caches (see M5).

In addition:

- `H_CONST` is defined as a SHA-256 output, but its 32-byte literal is never printed. An implementer must run SHA-256, contrary to the "only BLAKE3" claim. The value is `707382d31715a1b03d3875ca7e8d9bdfeab4ba357cbd73fdda9f7c134b133729`.
- §2.3 cites "§7.3", which does not exist.

**Fix.** Add normative pseudocode for the three algorithms, publish the `H_CONST` hex literal, and remove the dangling section reference.

### M5: The Sign-cost claim (~371,000 compressions) is wrong and unverifiable as specified

The measured cost with real signing (`a3_kat_roundtrip.log`) is **161,671–166,329** compressions, *with the entire layer-2 tree cached* (2^17 × 16 B ≈ 2 MiB of derived public state). Analytically (`a4_numerics.log` §A4.6):

| Signer state | Sign compressions |
|---|---:|
| Full layer-2 tree cached (2 MiB) | ≈ 156–166 k (measured) |
| Only top 8 levels of layer 2 cached | ≈ 229 k |
| Nothing cached (stateless `sk = master_seed`) | **≈ 19.0 M** |

None of these is 371 k, and the "+0.20% vs 0x63" comparison appears to be copied from an older geometry. The spec never says what the signer stores. Without the cache, Sign is roughly 115× slower than claimed.

**Fix.** Specify the signer's cached state normatively (e.g. "MAY cache layer-2 nodes; Sign cost ≈ 163 k with cache, 19 M without") and correct the numbers.

---

## LOW

### L1: The Lean file compiles cleanly, but much of what it is cited for is arithmetic or tautology

`lake env lean Blincs128/Blincs0x65.lean` builds on v4.36.0, and all theorems use only `propext`/`Quot.sound` or no axioms at all (`a6_axioms.log`). The limitations:

- **Injectivity is proved for only three domains.** The file proves it for `0x6`, `0xA` and `0xB`. Both §2.2 ("every bit field in every payload is formally proved disjoint") and the file header ("field injectivity for ALL address-bearing domains") overclaim. `a6_axioms.lean` proves the missing `0x7` case in three lines, so this is a gap in mechanisation rather than a flaw.
- **`wire_size_exact_6516` and `verify_calls_short_exact_635` are `decide` on numeral sums.** They are not connected to the Python or to any model of Verify. My KAT confirms both numbers empirically.
- **`short_msg_single_flag_immunity` assumes its key hypothesis `prog.onlyIn ShortCoreSlice`** rather than proving it. That hypothesis is false for Verify on attacker messages (H3).
- **Three lemmas carry no cryptographic content:**
  - `b_le_32_forbids_hr0_skip` is a tautology.
  - `blincs0x65_tweak1_km_reflexivity` is `congrArg`.
  - `chunk_counter_disjoint_from_dom_seek` is true but irrelevant (see V1).

**Fix.** Downgrade the wording to "arithmetic sanity lemmas", and add the six missing injectivity lemmas.

### L2: The domain table's "Dom" column disagrees with the actual `t`-nibble

`0x2 H_MSG` runs at `t = 0`, nibble 0, not 2. `0x0 H_SALT` and `0x2 H_MSG` share nibble 0 and payload 0, and are separated only by their keys (`K_salt` and `K_M`). That is sound: both keys are pseudo-random and independent, and no `P`-, `S`- or `K_v`-keyed call uses nibble 0 (`a7` §A7.3). It should still be stated explicitly. "Dom ∈ {1..15}" also contradicts the `0x0` row.

### L3: Fault hardening is a "should"

For deterministic hypertree WOTS+C, a fault during subtree or `J` computation causes one-time-key reuse. This is the class of grafting-tree / fault attacks on SPHINCS (Castelnovi–Martinelli–Prest 2018; Genêt et al. 2018). The verify-after-sign check (`root == pk_root`) and the `(R, μ)` re-derivation should be **MUST**. Cost is < 0.2 % of Sign.

### L4: `0x1` K_V (`|X| = 40`) has the HR0-skip shape the spec says it eliminated "everywhere"

`root[8..16]` lands in `m[8..9]`. The shape exists but cannot be exploited: a difference confined to `m[8..9]` needs `pk_seed* = pk_seed` and a 64-bit partial collision on the honest 128-bit root first. Even then a 256-bit second preimage is still required. Rewording to "all tree/chain domains" suffices.

### L5: Missed wire optimisations (all pure BLAKE3, security-neutral)

1. **The four checkpoints `[68,132)` are redundant.** Verify recomputes each one and only compares it for equality. Dropping them gives **6,452 B (−64 B)**, at the cost of parallel per-layer verification; if parallelism is the reason, say so.
2. **The counters are loosely packed.** `ctr_f` (20 b) plus three `ctr_w` (17 b each) is 71 bits in 12 B. Packing into 9 B saves 3 B; keep canonicity by rejecting the top unused bit.
3. **`pk_seed` could move into the public key.** PK = `pk_seed‖root` (40 B) with no `0x1` gives a signature of 6,492 B. It removes the shared-key `H_CONST` multi-target term (2^206 classical, ≈2^103 Grover) and the `b=40` call. This is a trade-off against the 32-B PK.

### L6: `STATS["max_b_tree_chain"]` is hand-written, not measured

The value is set to a constant inside each helper, so the "max b = 32" PASS asserts the annotation, not real `|X|`. Measure `len(X)` inside `blake3_keyed_xof` instead.

### L7: The `0x3`-grind seven-round sum is 116, not 117

The certified segments are 70 + 28 + 18 = 116. `BIT_LEVEL_ARX_BREAKTHROUGH.md` itself says "≥ 116 DRAT". §4 of the spec says 117.

---

## VERIFIED-SOLID

**V1: The BLAKE3 API is unmodified, and `seek = 64·t` is correct** (`a1_api_fidelity.log`).
- 16,770 short-call vectors (|X| = 0..64; 46 values of `t` each, including 0, 2^32±1, 2^54±1, every `dom≪54`, every `dom≪54 | (2^54−1)`, 2^58−1; L = 16/24/32) match the official Rust BLAKE3.
- The full 64-B XOF block equals `(s[0..7]⊕s[8..15]) ‖ (s[8..15]⊕K)`. BLINCS reads only the first half, with no `^K`.
- 71 multi-chunk lengths (65 … 140,000 B, every 2^k and 2^k±1 chunk edge) match at `t=0`.
- `b3sum --seek 18446744073709551552` (t = 2^58−1) matches, and seek 2^64 is rejected (`OverflowError`).
- The flag sets are {27} for |X| ≤ 64. For longer inputs they are {17,26}, {16,17,26} and {16..20,28}.
- The maximal chunk counter for |M| = 2^64−1 is 2^54−1. Parent nodes use counter 0 and flags 20/28.
- Counter disjointness is true, but it is **not** what separates `0x0/0x2` from the other domains. Non-root compressions never carry ROOT, and the keys differ.

**V2: True round trip.** KeyGen→Sign→Verify returns `True` for 8 message lengths and 1 MiB, in both deterministic and hedged modes. Re-signing deterministically gives identical bytes. A wrong message or wrong public key is rejected (`a3`).

**V3: Counts.** Verify for |M| ≤ 64 is exactly **635** calls with flags {27}. Verify at 1 MiB is exactly **18,041**. KeyGen is exactly **18,874,371**.

**V4: SUF-CMA on the wire** (`a5_exhaustive_tamper.log`).
- **13,506** mutations of a real valid signature, with **0 accepted**:
  - bit 0 and bit 7 of every byte;
  - every bit of the 12 counter bytes;
  - swaps of every pair of adjacent 16-B nodes.
- Each of the 6,516 bytes is consumed exactly once, and the u24 padding bits are canonical because of the range checks.
- The unused bits of `X` (`X[3]` bit 7, `X[5]` bits 2–7, `X[6..12)`) are hash *outputs*, not wire bytes, so they cannot cause malleability.
- Substituting other parse-valid `ctr_f'` values, or other `ctr_w'` values with digit sum 72, is rejected (A3.5/A3.6).
- The generic cost of swapping `ctr_w` at a fixed `val` is 2^17·2^-128 = 2^-111.

**V5: Domain table and bit-packing** (`a7_domain_packing.log`).
- All fields of `0x4..0xC` at their maximum *reachable* values are pairwise disjoint and fit below 2^54. Payload widths are 44/45/48/36/38/41/41/46/33 bits, matching the spec's table:
  - `0x6`: h ≤ 10 in 4 bits, u < 8192.
  - `0x7`: lvl ≤ 3, q < 8.
  - `0xA`: lvl ≤ 5.
  - `0xB`: tree < 2^24, h ≤ 16 in 5 bits, u < 2^15.
  - `0xC`: gi < 2^31.
- Exhaustive injectivity holds for all 16,368 FORS internal nodes, 15 commit nodes, 63 OTK nodes, 192 chain steps, and 65,917 hypertree nodes at extreme tree ids.
- A real Verify trace has 635 distinct `(key, t, |X|)` tuples, none of which is reused with a different `X`.
- Spec, Python and Lean agree on every shift.

**V6: Numbers re-derived exactly** (`a4_numerics.log`).
- `ctr_f` exhaustion: 2^-1478.04 (spec: < 2^-1477).
- P(digit sum = 72): 2^-9.696, i.e. about 829 tries.
- `ctr_w` exhaustion: **2^-228.17** (exact match).
- `pk_seed` collision among 10^15 users: 2^-93.34.
- Ideal FORS per grind query: **2^-143.77** (exact match).
- Quantum FORS: √ ≈ 2^71.9.

**V7: `K_M` collisions are harmless.** `R` itself enters `0x3`-pre (`R‖μ`), so `K_M(R*) = K_M(R_i)` with `R* ≠ R_i` still changes `cv_sub`.

**V8: `opt_rand = 0^32` is safe.** Deterministic signing is just `K_salt` fixed per key; hedged signing changes `K_salt`. Either way `0x0` is one single-block PRF call for |M| ≤ 64.

**V9: Multi-user separation.** `P`, `S` and `K_v` are distinct per user, and every hash query targets exactly one user's `(P, t)`. There is no multi-target gain on the 128-bit domains. The only shared key is `H_CONST` (`0x1`): 2^206 classical, ≈2^103 Grover.

**V10: The certificates do apply to the 0x65 fold without `^K`.** The `blake_coll_256` constraint is literally `Δs[i] = Δs[i+8]`, i.e. Δ(s_lo ⊕ s_hi) = 0, which is exactly 0x65's output. With ΔK = 0 a `^K` feed-forward contributes no difference, so it is irrelevant either way. The T class (`v[12..15]`) correctly models BLAKE3's counter, `b` and `d` words. The caveats are in M2(a)/(f).

**V11: WOTS+C forgery logic is sound.** The fixed digit sum (72), together with "reveal position 3−d", means any forgery from a single signature needs `d' ≤ d` component-wise with equal sum, hence `d' = d`. The same digit vector means the full 128-bit `0xC` output must match. Minimal `ctr_w` is correctly required of the signer, but Verify cannot enforce it, so it is a signer-side MUST only.

**V12: Lean builds, with no `sorry` and no custom axioms.**

---

## Can BLINCS-0x65 be broken or strengthened further (BLAKE3 only)?

**Broken: no.** Every generic avenue costs at least ≈2^128 classically, under BLAKE3's public cryptanalysis (the best published reduced-round attacks on BLAKE2s/BLAKE3 reach far fewer than 7 rounds). That covers 128-bit TCR/SPR on fixed `(P, t)`, FORS ITSR at 2^-143.77 per query, 256-bit `0x1/0x2/0x3`, and swapping or grinding counters. I found no structural shortcut: no domain overlap, no XOF-stream reuse with the same `(K, X, t)`, no unbound wire byte, and no counter-wrap.

**Strengthened, in priority order:**

1. **(H3)** Add a normative short-message profile in which Verify MUST reject |M| > 64 and the profile is key-bound.
2. **(H1, M4)** Ship normative pseudocode, KeyGen/Sign in the reference, and real KATs. Use mutation-killing tests: reject when `sum≠72`, `ctr` is out of range, or any byte is flipped; accept the genuine signature.
3. **(H2, M1)** Rewrite the security theorem as one concrete inequality in Hülsing–Kudinov form (PRF, SM-TCR, SM-DSPR, ITSR (ROM), mt-SPR (`0x1`, `0x3`), TCR (`0x2`)), with honest numbers.
4. **(L3)** Make verify-after-sign MUST.
5. **(L5)** Wire options: −64 B (drop checkpoints), −3 B (pack counters), or a PK/sig trade-off of 40 B / 6,492 B.
6. **(M2)** Get real certificate evidence for what is actually needed:
   - free-start / CV-difference bounds for `0x3`-grind;
   - arbitrary-output-difference bounds for the PRFs;
   - a row for `0x0 H_SALT` with chosen `b=64` messages.
