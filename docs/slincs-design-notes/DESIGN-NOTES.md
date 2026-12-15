# SLINCS and BLINCS · Design notebook (public editorial view)

**14 December 2026 · Working outline, notes and references** · Public-source editorial view (not proposed manuscript prose).

<a id="i"></a>

## I. Motivations

1. **People relying on a signature.** The two existing opening paragraphs, unchanged. Confidence despite quantum advances or unexpected classical discoveries; efficiency sufficient for adoption. [Opening](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L34-L36)
2. [A publisher restores a backup](#example) · a device checks an update against a key it already trusts. Why avoid having to remember which signing step came last? Statelessness, not freedom from operational limits.
3. [Why hash-based? Why another scheme?](#why) · Daira-Emma Hopwood’s point about assumptions users already make. SPHINCS+ and its standardized descendant SLH-DSA already permit stateless signing. The new bargain: less lifetime capacity per key in exchange for smaller signatures and cheaper verification, with costs at setup and in operation.
4. [Why design the parts together?](#links) · a second setting, checking a signature inside a proof. Having to reserve work in advance changed the signature encoding, the security argument and ordinary CPU execution. [Strategy note](https://github.com/servil-software-factory/blincs-paper/issues/120#issuecomment-7625638191)
5. [Priorities when goals conflict](#priorities) · prevent a forgery against any of many keys; scrutinize assumptions and actual primitives; make the reasoning checkable; withstand failures; fit small devices; then optimize costs. Priority order, not reading order.

<a id="target-outline"></a>

### Security level targets: why 128 bits?

1. [What must remain trustworthy, and for how long?](#targets) · an unauthorized update under any eligible key. A classical design goal, not a promise of a century’s safety.
2. [Can aiming higher weaken a design?](#strength) · a proved trade-off in output exposure; related-key vs single-key AES; wider words and single-block limits. Longer independent keys still buy generic margin.
3. [Could someone afford brute force by 2126?](#century) · one chance in two against one ideal target. Smaller chances, [cheap future electricity and hardware](#growth), [quantum costs](#quantum). Distinguish assumptions from evidence.
4. [Where to spend extra bits](#allocation) · many users, even if each signs relatively little. When to reconsider the target. Next: the actual forgery question, not generic key search.

<a id="ii"></a>

## II. Integrated design and engineering

**Decision pattern** · need → alternatives → evidence that changed the choice → price paid → what remains to check. BLAKE3 as a starting point, not an afterthought. [Original hypotheses](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L38-L49)

<a id="iia"></a>

### A. Black-box reductions: from SPHINCS+ to SLINCS

1. [The forgery to be ruled out](#game) · adaptive requests, target chosen last; count keys, not people or replicas.
2. [One verification, without dimensions](#inherited) · message → few-time signature → one-time signatures on roots → expected root. What SLINCS inherits.
3. [Three plugin contracts](#plugins) · `SLINCS-N[Π_PRF, Π_THF, Π_msg]`; who sees each key, which properties belong to a composition.
4. [Changes to scheme vs proof](#contrast) · direct multi-user bound, addressed short calls, shorter chains, adaptive openings, costs still paid. Hardness of actual calls → B. Packed proof at N = 128 with shared short function → III.

<a id="iib"></a>

### B. White-box cryptanalysis and hardening

**Original study and experiments: Devon Jonte (Shielded Labs).**

1. [Decisions from the study](#decisions) · BLAKE3: keep four known nodes per input; reject four secrets per output; keep finalization. Initial evidence vs later corroboration.
2. [Requirements for a wrapper](#wrappers) · P1–P5 in the Spec vs W1–W3 as proposed research guidance.
3. [Evidence by question](#study) · structural results, experiments, quantum resource models, open margins. Technical detail with the decision it informs, not a second introduction.

<a id="iic"></a>

### C. Choice of primitives

1. [Why BLAKE3 here?](#choice) · alternatives, shared assumptions, fit to the work, cost of concentrating trust.
2. [One interoperable BLINCS](#binding) · three roles, one binding; separation, widths and limits on substitutions.

<a id="iid"></a>

### D. Optimized implementation and deployment budgets

1. [Two budgets](#budgets) · 10⁹ signatures per key across all copies; 10¹⁵ independent keys. Reuse, overrun, seed length and [consequences for shape, setup and bytes](#geometry).
2. [The circuit requirement that changed the signature](#wots) · Joseph Johnston’s routing insight. Fixed chain populations, no search. [Binary-field R1CS](#circuit): pooled vs per-chain hash cores; unpriced routing and checks.
3. [SIMD and memory layout](#layout) · one encoding, different vector batches. Streaming, [cache sizes and recomputation](#work).
4. [Microcontrollers](#mcu) · RAM, Flash and stack. Separate analytical timings, compiled footprints, emulation and missing board measurements.
5. [Native timings](#measure) · pinned workloads and open provenance question on the later dataset.

<a id="iie"></a>

### E. Practical security engineering

1. [Trust without a required PKI](#identity) · authentic keys, message framing, backup, replacement and exhaustion.
2. [Key generation and hedged signing](#hedge) · fresh draws, silent repetition vs signaled failure, supplemental CSPRNG state or source and its limits.
3. [Before release](#release) · immutable input, cache checks, self-verification and fault tolerance. Required vs recommended vs Rust defaults; what the optional glitch check actually repeats.
4. [Side channels and residual state](#side) · secrets vs public values; what the signer, library, compiler and operator must each do.

<a id="iii"></a>

## III. Formal verification

**Start at the device’s answer.** Which bytes did it accept? Would it reject everything the specification rejects? What exactly did a proof checker establish?

1. [Objects of proof](#objects) · canonical byte verifier, probability bound, white-box lemmas and certificates, source functions, assembly kernels. One claim and one boundary per object.
2. [Lean and HOL Light](#kernels) · two formulations of the same objective. What the packed proof covers; what remains a paper argument.
3. [From model to implementation](#refinement) · manual models vs Rust extraction vs executable Lean; accounting for external calls. [Cache example](#pilot)
4. [How a reader can check](#replay) · source pins, theorem names, assumptions, replay and tests; the remaining trust between proof and deployed binary. Return to the publisher and the device.

---

**How to read the notes** · Security targets added 14 December (including Issue #131 and dual reader checks); project pins and replay records as of 13 December. Spec = requirements or guidance as marked. Reduction = theorem or model as marked. Code = pinned source, not necessarily the measured build. Earlier versions and open PRs record choices, not current rules.

<a id="why"></a>

## I · Research notes on motivation

**Opening anchor** · [Design, lines 34 and 36](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L34-L36) = [third reading, p. 1](https://jasonhadler25.github.io/blincs-drafts/slincs-review-3/SLINCS_DESIGN_AND_MOTIVATION.pdf#page=1). Aim, not rank. First questions already there: what would a forger have to break; what does it cost to sign and check? No need for new opening text.

**Reader's problem before the construction**

- **Reliance over time.** Today’s choice vs both post-quantum risks and unexpected classical advances. Motivation for a post-quantum signature, not a quantitative quantum guarantee. [Quantum scope](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L544-L552) Motive for hash-based signatures: avoid adding an unrelated family of hardness assumptions to systems already relying on hashing. Not an argument that any hash property suffices, or that every user already relies on BLAKE3. Owner’s rationale; credit there to Daira-Emma Hopwood. [Manifesto 5–8](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/docs/history/manifesto.md?plain=1#L5-L8) [Design 38–47](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L38-L47)
- **Why stateless?** Routine restores, parallel installations and crash recovery. Cost of failing to record the last one-time key used in a stateful design. Contrast: no synchronized next-leaf state in SLINCS; still a lifetime budget and operational state. Same basic advantage in SPHINCS+ and SLH-DSA. [Manifesto 10–13](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/docs/history/manifesto.md?plain=1#L10-L13) [SP 800-208 §§7, 8.1, 9.1](https://doi.org/10.6028/NIST.SP.800-208) [LMS §9.2](https://www.rfc-editor.org/rfc/rfc8554.html#section-9.2) [FIPS 205 §§1–3](https://doi.org/10.6028/NIST.FIPS.205)
- **Why another scheme?** A specific trade the standardized scheme need not make: a lower lifetime cap in return for smaller signatures, cheaper verification and room to harden other choices. Costs to acknowledge: key setup, cache, signature bandwidth, operational envelope, less deployment history. No implication that signing 2⁶⁴ times never matters. [Manifesto 14–25](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/docs/history/manifesto.md?plain=1#L14-L25) [Design 72–90](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L72-L90) [Comparison 1219–1247](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L1219-L1247)
- **Why one profile and a general construction?** Simplicity for implementers and relying parties; room to ask which cryptographic properties the proof actually needs. No runtime negotiation of interchangeable hashes. [Manifesto 27–36](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/docs/history/manifesto.md?plain=1#L27-L36) [Spec 140–165](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L140-L165) [Three-role decision](https://github.com/servil-software-factory/blincs-paper/issues/125#issuecomment-7659487327)
- **Why work across levels?** [Three original hypotheses](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L38-L49): BLAKE3 as a starting point, recent research on hash-based signatures, integrated engineering. [#120 · strategy note](https://github.com/servil-software-factory/blincs-paper/issues/120#issuecomment-7625638191): “integrated whole-system design strategy”; operations and hardware influencing SLINCS, not just speeding up a finished design. Posted by `jasonhadler25`, attributed there to Zooko. Different from the issue opener’s interpretation and from the later [corrections](https://github.com/servil-software-factory/blincs-paper/issues/120#issuecomment-7624387036).

<a id="example"></a>

### One example to carry through the outline

*Illustrative workload, not a deployment claim.*

| Question from the example | Where to answer |
|---|---|
| Whose update is this, and what exactly is authorized? | I: reliance; II.E: pinned expected key, tagged bytes, version/rollback policy outside the signature. |
| How long will the device trust this key? | I: [security level targets](#targets), the cost of waiting, and the difference between key retirement and the end of acceptance. |
| If a release signer is restored, what must it remember? | II.D/E: aggregate budget across copies; replaceable public cache vs private randomness state; no one-time-key cursor. |
| What if the eventual target is whichever publisher is easiest? | II.A: many independently generated keys, adaptive target choice; II.D: public-seed width. |
| What does a small device have to retain while checking? | II.D: forward-only signature and message input; RAM vs Flash vs tested build. |
| What if another system checks a short signed digest inside a proof? | II.D: fixed chain populations; separate application binding of the digest to the original object. |
| What justifies trusting the answer “valid”? | III: exact bytes and assumptions at each boundary. Distinguish correct verification from authentic identity and permission to install. |

<a id="priorities"></a>

### Priority record

**Ranking source** · [Design §2](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L52-L70). Not a ranking of schemes. Difference between the order of exposition and the order for settling a design conflict.

1. **MU-EUF-CMA** at scale; [128-bit classical *target*](#targets); examine degradation beyond the signing cap, not permission to exceed it.
2. **Checkable assumptions** and scrutiny of the actual invocation, not just the name of the hash.
3. **Proof simplicity** and cross-checks in two proof systems. Formal verification gets a full section, not a parenthesis after a theorem count.
4. **Operation under failures**: rollback, entropy, deterministic work, errors, physical access.
5. **Embedded feasibility**: stated 100 MHz M33 goals, not achieved-on-device claims.
6. **Efficiency within those constraints**: short binary-field circuit → warm-cache desktop signing → wire size → desktop CPU verification. [Zooko on Sign vs KeyGen](https://github.com/servil-software-factory/blincs/issues/17#issuecomment-7489448982): explicitly about the sub-ms to tens-of-ms regime, not a waiver of the embedded setup goal.

**Older design method** · [November sizing & minimax notes](https://github.com/servil-software-factory/blincs/blob/a94e606248d90e1e66ad702608f74623393ca682/DESIGN.md?plain=1#L27-L60); [bytes and protocol thresholds](https://github.com/servil-software-factory/blincs/blob/a94e606248d90e1e66ad702608f74623393ca682/DESIGN.md?plain=1#L126-L165); [Rivest credit](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/docs/history/manifesto.md?plain=1#L33-L36). Look for the bottleneck that disqualifies a use, rather than the maximum of one benchmark. Early optimizer and its weights are history, not a claim that they mathematically select today's profile.

<a id="links"></a>

### Decisions connecting the sections

| Starting constraint | Choice that crossed a boundary | Price or remaining check |
|---|---|---|
| A circuit has to allocate work before seeing signatures | Fixed **counts per chain length**, not merely a fixed total → a retry-free encoding, a deterministic proof invariant and schedulable SIMD batches. [A](#contrast) · [D](#wots) · [III](#kernels) | More chains than the 128s checksum design; permutation and digit checks still needed. |
| One well-defined short call to study | Keep key and address out of the data bytes → room for four known nodes, yet binary paths where extra siblings cost wire bytes. [A](#contrast) · [B](#decisions) · [C](#binding) | Wider input in a minority of calls; reduced-round trade-off to report. |
| White-box review of the actual output | Give up four secrets per call → two, derived from just the folded half; proof needs the split law, code needs new vectors. [B](#decisions) · [III](#objects) | More signing and setup work; no change in verification count or length. |
| A billion signatures, many independent keys | Shorter lifetime than SLH-DSA; larger allowance than several specialized schemes. Reinvest in the few-time layer and key separation. [A](#game) · [D](#budgets) | Restriction shared by every copy. A public seed separates users; it cannot authenticate them. |
| Caches that may be discarded or rebuilt | Put work into setup; separate layout arithmetic, cache contents and release checks. [D](#layout) · [E](#release) · [III](#pilot) | Setup latency; varying recomputation. Proving indexing is not proving cache validity. |
| Recovery without a synchronized signing counter | Secret-keyed, randomized signing; supplemental state separate from the protocol. [A](#plugins) · [E](#hedge) · [III](#replay) | Need good key generation, signaled-error handling and stable input. No general faulty-host theorem. |

<a id="targets"></a>

## I · Security level targets

**Decision for the publisher’s device** · How long will it accept this key? How much would one unauthorized update be worth? Could the device change what it trusts before that judgment changes? [Example](#example) · [Replacement](#identity)

- **Can aiming higher weaken a design?** Yes, if the change sacrifices a different security property. No general penalty for crossing 128 bits. [A proved example and the evidence on real designs](#strength)
- **Could anyone afford brute force by 2126?** Unlikely on today’s evidence for a substantial chance against one ideal 128-bit target — a judgment, not a proof or century guarantee. Even a trillion dollars for electricity alone requires extraordinary efficiency, yet modest shifts in assumed century-long gains (4-year vs 3.9-year doubling) or assumed quantum layer speeds cross the threshold, and much smaller odds or shared targets cost far less. [Classical budget](#century) · [Changes over time](#growth) · [Quantum budget](#quantum)
- **What follows for SLINCS?** A reason to consider 128 classical bits, not proof that BLINCS achieves them. Ask what extra width buys *in each role*. [Return to the design](#allocation)

<a id="strength"></a>

### Can a higher target weaken symmetric cryptography?

**Control** · Same ideal cipher model, independent uniform key, enough information to identify one answer, same cost per trial. Going from 128 to 192 key bits **multiplies** the generic classical search space by 2⁶⁴. No reversal. Distinguish key length, returned bits, hidden state, word width and rounds.

**A proved trade-off: expose more of the same secret permutation.** Fix a random permutation on `b = 192` bits. Return the first `t` bits. Two questions: how hard is a blind guess of one output, and how long can this interface pass for a random function? A permutation never repeats a full output on distinct inputs. Shortened outputs do repeat, just as outputs of the random function used for comparison do; it is the *difference* between the two distributions that becomes harder to detect when part of each output stays hidden.

| Bits returned | Bits hidden | Blind guess, one isolated output | Classical queries for constant distinguishing advantage, order of magnitude |
|---|---|---|---|
| 128 | 64 | 2⁻¹²⁸ | 2¹²⁸ |
| 192 | 0 | 2⁻¹⁹² | 2⁹⁶ |

- **What weakened** · resistance to distinguishing the interface from a random function of the same output length. Raising the one-guess target by 64 bits **costs 32 bits** in the distinguishing exponent here. No sharp cliff at 128. Not an authentication bound, key recovery, or a finding about BLAKE3.
- **Derivation** · [Gilboa & Gueron, Theorem 1](https://arxiv.org/pdf/1610.02518v5#page=4): classical forward queries, unrestricted computation. With `m = b − t` hidden bits, constant advantage at order `2^((b+m)/2) = 2^(b−t/2)`. Example widths chosen here. Increasing `b` as well can preserve the distinguishing margin.

**What the evidence on actual designs says**

| Evidence | Supported reading | Overreach to avoid |
|---|---|---|
| Full AES in a **related-key** model | Biryukov & Khovratovich (2009): about `2^99.5` time **and data** for AES-256 (vs `2^256` generic; four related keys in [Design](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L83)). [NISTIR 8319, Table 2](https://nvlpubs.nist.gov/nistpubs/ir/2021/NIST.IR.8319.pdf#page=11) lists **no full-round related-key attack on AES-128** (`2^176` time for AES-192). Shows a stretched key schedule can introduce related-key structure absent from a shorter variant. [Published abstract](https://link.springer.com/chapter/10.1007/978-3-642-10366-7_1) · [ePrint, including later revision note](https://eprint.iacr.org/2009/317) | Not four independent users. Not a comparison of AES-256 and AES-128 under a single random key. No practical break follows. |
| Full AES, **single key** | Bogdanov, Khovratovich & Rechberger (2011): historical biclique estimates `2^126.1` for AES-128 and `2^254.4` for AES-256. Same 128-bit block; 10 vs 14 rounds and different key expansion. [Authors](https://eprint.iacr.org/2011/449) · [FIPS 197, Table 3 and §5.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.197-upd1.pdf#page=19) | These are published costs, not lower bounds or current records. Even the unit matters: full encryptions vs elementary operations. [NISTIR 8319, Table 2 and §§3.2–3.3](https://nvlpubs.nist.gov/nistpubs/ir/2021/NIST.IR.8319.pdf#page=11) |
| **Single-block limits** in hash signatures | Round-3 Category-5 (256-bit) `SPHINCS+-SHA-256` suffered a multi-block internal-hash attack while Category-1 stood ([Perlner–Kelsey–Cooper 2022](https://doi.org/10.1007/978-3-031-17234-2_23)); FIPS 205 moved Cat-3/5 SHA-2 instances to SHA-512. In SLINCS, 192- or 256-bit nodes on 64-byte blocks break single-block confinement unless the primitive changes. [Jonte, Issue 131 §4](https://github.com/servil-software-factory/blincs-paper/issues/131) | Not a claim that 144/160-bit `TriFold` breaks single-block confinement (54/60 B ≤ 64 B), or that Cat-1 SLH-DSA is single-block. |
| **Reduced rounds**, word width (`BLAKE` vs `SHA-2`) | Devon Jonte reports weaker per-round sparse mixing in 64-bit siblings at matched rounds, with sharp reversals in `SHA-2` (`SHA-512` recursive message-schedule cascades). In `BLAKE` (permutation-only schedule, no recursive expansion), he argues sparse diffusion dominates: reduced-round `BLAKE2b` breaks 3.0r unkeyed and unknown-key MAC where `BLAKE2s` stays sealed, with only a `+2`-bit diagonal feed-forward reversal (`W_ff = 7` vs `6`), offset at full rounds by 12 vs 10 rounds and larger state. [PR 128](https://github.com/devonjonte/blincs-paper/blob/223129fb043e487c0021f071d6f803c03c8b6b48/SLINCS_DESIGN_AND_MOTIVATION.tex#L85-L140) · [Issue 131 §§2, 5](https://github.com/servil-software-factory/blincs-paper/issues/131) | Project-internal reduced-round distinguisher/MAC results and Lean/`drat-trim` theorems, not independently reproduced here; not full-round breaks and not full `T × M'` SLINCS key-recovery curves for `BLAKE2s`/`BLAKE2b`. |

**Asymmetric intuition vs. symmetric knobs** · In asymmetric systems (`RSA`, pairing curves, lattices), gradual algebraic advances have often been absorbed by raising parameter sizes (barring total structural breaks). Below 128 bits, wider symmetric keys and blocks also prevented real generic breaks (such as 56-bit keys or 64-bit block birthday limits). **Above 128 bits**, widening bits addresses *generic* search, whereas margin against novel *cryptanalysis* usually comes from **round count and round structure** — in `AES-256`, four extra rounds aided single-key margin (`NISTIR 8319, Table 2`) while the stretched key schedule created the related-key weakness ([Jonte, Issue 131 addendum](https://github.com/servil-software-factory/blincs-paper/issues/131#issuecomment-7718694924)).

**Margin-threshold caveat** · Raising the bar on a *fixed-round* primitive (`2^128 → 2^256`) classifies more reduced rounds as below target ([Issue 131 §3](https://github.com/servil-software-factory/blincs-paper/issues/131)). That changes the *definition* of a shortcut, not the actual work of an attack: a `2^243` attack is still far harder than `2^128`.

**Editorial check** · [Issue 120 opener](https://github.com/servil-software-factory/blincs-paper/issues/120) → [qualification](https://github.com/servil-software-factory/blincs-paper/issues/120#issuecomment-7624387036) → [Design’s narrower claim](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L79-L85). Keep unlike games apart. In particular, slower verification is a deployment cost, not evidence of weaker cryptography. [What the white-box study actually changed](#decisions)

<a id="century"></a>

### What would a 50% chance cost by 2126?

**Reference question, not a BLINCS forgery estimate** · One fixed, uniformly random 128-bit key; exactly one identifiable answer. No shortcut or reusable work. For `Q` distinct classical tests, success `Q/2¹²⁸` up to exhaustion. One test includes everything needed to recognize an answer, not one logic gate.

- **50% by the deadline** · provision for `2¹²⁷ ≈ 1.70 × 10³⁸` tests, or **5.39 × 10²⁸ complete tests/s** nonstop over 100 Julian years (3,155,760,000 s). This is the work cap, not the average bill if work stops on success.
- **Different questions** · independent random trials for a specified 128-bit hash output: median ≈ `ln(2) × 2¹²⁸` tests. *Any* colliding pair in an ideal 128-bit hash: order `2⁶⁴` classical samples. Neither experiment is the [signature game](#game).
- **Price assumption** · constant $45/MWh, no discounting. Cambridge’s survey median direct electricity price, **not** a century forecast. No capital, maintenance, cooling or delivery charges in the electricity-only comparison. [Cambridge, April 2025, pp. 9, 59, 86–87](https://www.jbs.cam.ac.uk/wp-content/uploads/2025/04/2025-04-cambridge-digital-mining-industry-report.pdf#page=59)

**Break-even test** · At this price, **$1 trillion** buys `8 × 10¹⁹ J` (25.4 GW for a century). Divide by `2¹²⁷`: at most **0.470 attojoules per complete test**. Even free hardware must meet that average. An attojoule (aJ) is `10⁻¹⁸ J`.

| Assumed joules per test | Mean power, 100 years | Multiple of 2025 world electricity per year | Electricity bill for 50% |
|---|---|---|---|
| 1 picojoule (10⁻¹² J) | 53.9 PW | 14,875 × | $2.13 × 10¹⁸ |
| 1 femtojoule (10⁻¹⁵ J) | 53.9 TW | 14.9 × | $2.13 × 10¹⁵ |
| 1 attojoule | 53.9 GW | 0.0149 × | $2.13 trillion |
| 0.1 attojoule | 5.39 GW | 0.00149 × | $213 billion |

- **Observed scales, not equivalents** · [Shan et al. 2019](https://doi.org/10.23919/VLSIC.2019.8778189) report 923 Gbit/s/W for an AES accelerator, about **139 pJ per 128 bits** of encryption. Cambridge Fig. 26a: hash-rate-weighted mining hardware estimate **28.2 J/TH = 28.2 pJ per mining hash**. Neither measures a complete search trial or sets a lower bound. Even the first row grants a much smaller energy cost than either example.
- **Electricity denominator** · 31,772.35 TWh generated worldwide in 2025. All of that every year for a century would allow **67.2 aJ/test**. A scale comparison, not a prediction of supply or the share anyone could command. [Ember via OWID, World row · CSV](https://ourworldindata.org/grapher/electricity-generation.csv?country=~OWID_WRL) · [metadata, June 2026](https://ourworldindata.org/grapher/electricity-generation.metadata.json)
- **Arithmetic** · For energy `e` joules/test, bill `Q × e × 45 / (3.6 × 10⁹)` dollars. Ratios use `Q × e / (100 × 31,772.35 × 3.6 × 10¹⁵)`. Impossible-to-supply quantities priced at the same unit rate for comparison only.

**Whose budget, and what counts as success?**

| Change one assumption | Consequence |
|---|---|
| Accept lower odds | At 1 fJ/test, **1%** costs $42.5 trillion in electricity; **one chance in a million** costs $4.25 billion. Neither is a reliable result. A very valuable target can make even a small probability matter. |
| Drop single-target isolation (`10¹⁵` keys) | If one paid trial could test all `10¹⁵` keys at once (`≈ 49.8` bits), the 50% electricity bill at 1 pJ/test would collapse from `$2.13 × 10¹⁸` to **`$2,127`** (`1.70 × 10²³` tests). **Not** a BLINCS forgery cost — this extreme shows why per-user 256-bit `P` and tweaks carry the single-target assumption. |
| Change the purse or tariff | At $45/MWh, a $1 billion electricity budget permits 0.000470 aJ/test for 50%; $100 trillion permits 47.0 aJ. At **$1/MWh**, $1 trillion permits 21.2 aJ. Cheaper power does not manufacture capacity. |
| Charge for equipment | Split $1 trillion equally between power and hardware. Energy allowance **0.235 aJ/test**. At steady throughput and five-year replacement, 20 purchases: at most **$0.000000464 per trillion tests/s of installed capacity** per purchase. No allowance left for downtime or other costs. |

**A case that fits on paper** · Grant 0.1 aJ/test for the whole century **and** future capacity as cheap per megawatt as Cambridge’s mining comparison ($0.24–1.2 million/MW, Fig. 60a notes, p. 112). At 5,391 MW, buying everything anew every five years adds $26–129 billion. With electricity: **$239–342 billion** before other costs. Holding cost per watt fixed while getting vastly more work per watt is itself a huge concession. Neither input is evidence of a machine that can do it.

<a id="growth"></a>

### What could change in a century?

**Sensitivity, not a trend line** · Start at a hypothetical **1 pJ/test**. Spend $1 trillion evenly on electricity. Hold power and tariff constant; allow free, instant replacement. Double complete tests per joule every `d` years, continuously. Required average improvement: **2.13 million-fold**. With `x = 100 ln(2)/d`, average gain over the century is `(exp(x) − 1)/x`, not the final gain `exp(x)`.

| Assumed doubling time | Century-average gain | Final cost in aJ/test | Chance by 2126 |
|---|---|---|---|
| 5 years | 75,639 × | 0.954 | 1.78% |
| 4 years | 1,936,352 × | 0.0298 | 45.5% |
| 3.9 years | 2,944,130 × | 0.0191 | 69.2% |

- **Why test those rates?** They bracket the electricity threshold, not an estimate of progress. In a *different* industry Cambridge’s mining index modeled 41.8 → 25.3 J/TH from June 2022 to June 2024 (Fig. 26b): 1.65 times as many hashes per joule, a **2.76-year** doubling pace over those two years. Fast gains over two years are possible; sustaining them for a century is another matter.
- **Starting point matters** · With an initial 100 pJ instead of 1 pJ per test, even the four-year curve gives **0.455%** instead of 45.5%. No trend for complete tests inferred from mining or encryption throughput.
- **Late spending** · Same four-year curve, but use only the final decade: about **$133 billion** in electricity for 50%, at 33.8 GW. Now need ten times the century’s average test rate. A smaller energy bill is not an assurance of affordable machines. [NISTIR 8319 §3.3, timing of expenditure](https://nvlpubs.nist.gov/nistpubs/ir/2021/NIST.IR.8319.pdf#page=11)
- **Why doubt an uninterrupted curve?** At 300 K, `k_B T ln(2) ≈ 0.00287 aJ` per independent unbiased bit irreversibly erased in the ideal slow limit. Independent of any growth curve, the $1 trillion break-even of **0.470 aJ/test** is only **164** such erasures per whole test; the four-year curve ends at just **10**. **Not** one unavoidable erasure per gate, bit of key, or trial. Reversible computing changes the accounting; speed, memory and cooling still matter. [NIST, SI constant](https://www.nist.gov/si-redefinition/kelvin/kelvin-boltzmann-constant) · [Bérut et al., one-bit experiment](https://www.nature.com/articles/nature10872) · [Perlner & Liu §§8–9, reversible models](https://arxiv.org/pdf/1709.10510#page=15)
- **Judgment** · No demonstrated route here to high-probability classical search at this budget. Yet the 4-year (45.5%) vs 3.9-year (69.2%) bracket shows why “physics forbids it for 100 years” is too strong: crossing the electricity threshold is sensitive to sustained improvement, provided late-century hardware reaches the tens-of-erasures regime *and* stays affordable to build. The decisive missing measurement is *sustained complete tests per all-in dollar* at scale, not chip density or a peak clock rate.

<a id="quantum"></a>

### Does quantum search make it affordable?

**Same one-answer question, same 50% chance** · An ideal Grover search needs roughly `(π/8) × 2⁶⁴ ≈ 7.24 × 10¹⁸` sequential iterations, or **2.30 billion coherent iterations per second** for the full century. Each includes a reversible test and a reflection. A count of queries is not a count of elementary gates, classical trials or dollars. [Zalka, Eq. 6 and §4](https://arxiv.org/pdf/quant-ph/9711070#page=3)

**One published circuit as a scale check** · [Jaques et al., Table 8 and Eqs. 5–8](https://arxiv.org/pdf/1910.01700#page=24): AES-128 logical oracle, M’s MC, `r = 2`, width **5,633** qubits and full depth **2,096** layers. Oracle alone at the serial rate: **4.81 × 10¹² logical layers/s**. No transfer to the BLINCS verifier.

| Assumed time per logical layer | Serial duration in centuries | Aggregate logical qubit-years to fit one century | All-in ceiling per logical qubit-year for $1 trillion |
|---|---|---|---|
| 1 nanosecond | 4,811 | 1.30 × 10¹³ | $0.077 |
| 10 picoseconds | 48.1 | 1.30 × 10⁹ | $767 |

- **How to read this** · ideal parallel speedup proportional to the **square root** of parallel capacity. For serial time `s` centuries here, charge `s² × 5,633 × 100` logical qubit-years. Fixed circuit, continuous approximation. The 100-fold change in layer time moves the price threshold by 10,000-fold. Neither speed is a forecast: for scale, Jonte’s 2D surface-code model assumes **1 μs (1,000 ns) per physical cycle** and `d` cycles per logical tock ([White-box](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L531)), so even the **1 ns** logical-layer row is orders of magnitude faster than current fault-tolerant estimates.
- **What the ceiling must cover** · physical hardware and replacement, error correction over the full computation, routing, cooling, power and control. No extra depth charged for reflection or these overheads. Keep assumed logical clock speed separate from an affordable physical machine. Neither a price quote nor a universal lower bound on future circuits.
- **Disagreement to preserve** · [NIST’s AES FAQ](https://csrc.nist.gov/projects/post-quantum-cryptography/faqs) expects decades of AES-128 security absent new weaknesses. [Perlner & Liu](https://arxiv.org/pdf/1709.10510#page=15) compare relative costs for one year, including possible advances in *classical* reversible computing. [Riedinger, 2026 preprint §§V–VI](https://arxiv.org/pdf/2603.13654#page=4) considers far more optimistic ideal autonomous quantum dynamics. A thermodynamic allowance does not supply a realizable cipher circuit. None prices a 2126 machine.
- **Separate project question** · [Jonte’s routed reversible models](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L494-L571) concern particular primitive computations. [Reduction, quantum scope](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L544-L552): classical game interfaces and conditional quantum applicability; no concrete quantum forgery budget from classical occupancy. [Study limits](#study)
- **Judgment** · On current fault-tolerant models, affordable high-probability quantum search against one ideal 128-bit target also looks unlikely within this budget: even at a generous 1 ns logical layer, `$1 trillion` leaves under `$0.08` per logical qubit-year. A century allows dramatic hardware surprises, however, and an assumed 100-fold jump in logical speed changes the break-even by 10,000-fold — so again, unlikely on present evidence, not ruled out through 2126.

<a id="allocation"></a>

### What should SLINCS spend bits on?

1. **Name the target.** Classical 128-bit *design goal* against a fresh forgery under any eligible key: roughly, no classical attack should achieve substantially better work-to-success scaling than `Q/2¹²⁸` in the multi-user forgery game (formalized across nine reduction terms in [II.A](#game), not the one-key 50% calculation above). Not a 128-bit secret key, an unconditional lower bound, 128 quantum bits, or a NIST category assignment. NIST’s Category 1 compares resources to an AES-128-like key search. [Priorities](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L52-L70) · [NIST §4.A.5](https://csrc.nist.gov/CSRC/media/Projects/Post-Quantum-Cryptography/documents/call-for-proposals-final-dec-2016.pdf#page=16)
2. **Count the right opportunities.** Up to 10¹⁵ independent keys and 10⁹ signatures per key across all copies. As the `$2,127` reusable-trial extreme above shows, sharing one test across all keys would destroy a 128-bit margin; distinct contexts can force separate work. Neither pretend there is one user nor subtract `log₂ U` mechanically. The bound already counts users, requests, seed events and primitive games. The 133.21 figure concerns idealized worst-user coverage, not overall strength. [Theorem 1](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L381-L398) · [Budgets and overuse](#budgets)
3. **Widen where it helps.** Separate 256-bit secret seed and 256-bit **public** seed `P`. At this population, changing `P` from 128 to 256 bits moves the pair-collision union bound from about `2^−29.34` to `2^−157.34`. Not forgery probabilities. Keep this benefit separate from the 128-bit nodes. [Seed format](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L422) · [Spec security summary](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L547-L564)
4. **Price the alternatives.** If the relevant generic search exponent really rose by 16 or 32 bits, classical work would multiply by **65,536** or **4.29 billion** — and under a fixed serial quantum depth cap (`D_max`, [Jaques et al. Eq. 9](https://arxiv.org/pdf/1910.01700#page=24)), total quantum gate work scales by the same **65,536** or **4.29 billion** (whereas ideal unbounded-depth serial queries scale by **256** or **65,536**). Not automatic for SLINCS-144/160. Four 16-byte nodes fit a block; four 18-byte nodes do not, though 144/160-bit `TriFold` stays single-block at 8,348 or 10,172 signature bytes vs 6,656 for BLINCS, plus `u128` CNS arithmetic and split audit focus ([Issue 131 §§4, 6](https://github.com/servil-software-factory/blincs-paper/issues/131)). No evidence here that either sibling is weaker cryptographically, though [Issue 131 addendum](https://github.com/servil-software-factory/blincs-paper/issues/131#issuecomment-7718694924) notes that if extra margin is wanted against *novel cryptanalysis* rather than generic search, more primitive rounds (e.g., a deeper-round standard primitive) preserve 128-bit `QuadFold`/`u64` and wire size without widening `N`. [Profile costs and scope](#binding) · [Checks specific to 128](#kernels)
5. **Revisit before commitment.** Favor extra margin when replacement is infeasible, acceptance lasts generations, or even low odds are intolerable. For an updatable fleet: record the acceptance window, retirement procedure and authenticated migration path. Reassess if trial economics, credible fault-tolerant resource estimates, deployment volume or evidence on the actual primitives changes. Retiring a signer alone does not make an old signature unacceptable. [Policy](#identity) · [Implementation risks](#release)

**Check the estimates** · [Inputs and results](checks/security-cost.txt) · [standalone Python arithmetic](checks/security_cost.py) · [source locations and retrieval hashes](checks/target-sources.json). Scenario choices and derived figures are notebook calculations, not findings attributed to the cited authors.

<a id="game"></a>

## II.A · Black-box reduction

**Start with a challenge, not the tree.**

- Generate independent, honest signing keys. Show every verifying key. Allow interleaved requests, chosen after observing earlier answers. Forger chooses the target user at the end. Win: accepted signature on a message not requested **under that user’s key**. Same message signed for someone else: still eligible. [Definition 1](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L295-L300)
- **MU-EUF-CMA**. `U` counts keypairs, not people, devices, replicas, FORS instances or a PKI register. Query allowance per key and total. No malicious key enrollment, compromise model or identity check in this experiment. [Theorem 1](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L381-L398)

<a id="inherited"></a>

### One verification before the changes

1. **Start with the expected key and candidate signature.** Combine the public seed, salt from the signature and message to determine what the verifier must check and where.
2. **Few-time layer.** Recompute the forest public value (FORS) from the indicated leaf disclosures and paths. The same position can be selected more than once.
3. **Certify that value.** A Winternitz one-time signature authenticates the forest value. Its public value and a path give a subtree root. Repeat with that root as the next value to authenticate.
4. **Finish at the key.** Compare the last root with the root in the already trusted key. No certificate lookup inside this computation. [Spec 494–510](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L494-L510)

**Inheritance, not novelty** · SPHINCS+ already stateless, addressed and target-oriented. FIPS 205 = standardized SLH-DSA, not every version of SPHINCS+. [SPHINCS+ Definition 2](https://eprint.iacr.org/2019/1086) [FIPS 205 §§5–9](https://doi.org/10.6028/NIST.FIPS.205)

<a id="plugins"></a>

### Contracts of the three plugins

**Construction:** `SLINCS-N[Π_PRF, Π_THF, Π_msg]`. **Profile below:** N = 128. Each primitive’s key is 32 B; the verifying key is a separate 48 B object. Actual input lengths below, not every length an interface could support. [Spec, P1–P5](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L140-L165) [Reduction §2](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L128-L162)

| Role | What the implementation supplies | What the argument requires |
|---|---|---|
| `Π_PRF` · tweakable PRF | Secret key, oracle access only. Empty or 32 B input, 58-bit tweak, 32 B output. Seeds for secrets, salt subkeys. KeyGen/Sign only; never Verify. | **P2** · multi-user pseudorandomness of secret generation even with shared public tweaks. Salt pipeline separately in P4. |
| `Π_THF` · fixed-length tweakable hash | Public seed `P`; 16, 32 or 64 B data; 58-bit tweak. 16 B tree/chain outputs; 32 B for digest binding. | **P3** · four games for the 16 B tree role: two-phase target collision (`SM-TCR`), undetectability (`SM-UD`), preimage (`SM-PRE`), preimage with adaptive openings (`SM-oPRE`). Seed disclosure delayed only for TCR registration. |
| `Π_msg` · variable-length keyed hash | Raw message below 2⁶⁴ bytes → 32 B. Only the salt and digest passes read raw messages. Short messages, including empty, fit one block. | **P4** · with `Π_PRF`: `PRF_msg` for the *whole salt generator*. With `Π_THF`: one-stage interleaved target-subset resilience (`ITSR`) for the *whole selector*. Neither property a standalone claim about unkeyed hashing. |

- **P1 across roles** · deterministic, total, faithful encoding of key, length, bytes and tweak. No forced input aliases. Distinct domain tags when sharing a core. Different encoded inputs need not have different outputs. **P5** · implementation behavior on secrets, not a tenth term. [II.E](#side)
- **At most one short role in each primitive game.** No requirement that a single primitive satisfy both roles unless actually reused; address partition then essential. [Reduction 293–310](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L293-L310) [Original proposal](https://github.com/servil-software-factory/blincs-paper/issues/125) → [decision to drop “TSF”](https://github.com/servil-software-factory/blincs-paper/issues/125#issuecomment-7659487327) → [merged interface](https://github.com/servil-software-factory/blincs-paper/pull/129).
- **Message path** · `P, R → K_msg`; `K_msg, M → D_msg`; `P, D_msg → X`. Only the middle call reads the message. No root needed in `H_MSG`; root still indispensable at verification. One-stage ITSR registration without generating hypertrees. Contrast with *FIPS 205*, not a claimed improvement over the abstract two-input model in EasyCrypt. [Spec 248–277](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L248-L277) [Reduction 306–309](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L306-L309) [Reduction 755–778](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L755-L778)

<a id="contrast"></a>

### Which changes are improvements, and of what kind?

| Axis | Comparison to make | Limit on the inference |
|---|---|---|
| Direct many-key theorem | Compare [HK22 Thm. 3](https://doi.org/10.1007/978-3-031-22972-5_1) and [Barbosa et al. 2024, Thm. 4 & Listing 6](https://doi.org/10.1007/978-981-96-0894-2_2): one verifying key, even with many FORS instances. Here: all users in the same experiment. | No guessing the final user and multiplying an already single-key theorem by `U`. Still pay for users in the primitive games, seed term and simulation. No priority claim over all literature. |
| Internal hashing | Changed list, same final fold value → locate one addressed call with a different block and the same result as its honest target. Structured data ≤64 B, key and address separate. | Target collision, not arbitrary collision. Applies at a specific proof step, not to every real-world forgery. One *native compression* is a fact about BLINCS, not a free property of all wrappers. [Reduction 325–345](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L325-L345) [Comparison 895–922](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L895-L922) |
| Chain length | `w=5`: four links; three undetectability transitions. At `w=16` in the cited EasyCrypt proof: fourteen. | Proof steps, not a ratio of security levels. HK22 §5 Claim 2 permits this counting; its printed bound uses `w`. Cite [2023 Thm. 1](https://doi.org/10.1007/978-3-031-38554-4_14) and [EasyCrypt 4338–4363](https://github.com/MM45/FV-SPHINCSPLUS-EC/blob/a28e4c53897a4bb57b575a177225862d48f824b7/proofs/SPHINCS_PLUS.ec#L4338-L4363) for the explicit `w−2`. |
| FORS | [2024 Thm. 1](https://doi.org/10.1007/978-981-96-0894-2_2) already isolates OpenPRE. Thm. 2 then bounds it via DSPR and three TCR terms. Here stop at a direct many-key, capped `SM-oPRE` assumption. | A purported win checkable with the log and one hash, not a proof wins are rare or that this assumption is weaker. Both allow adaptive openings. [Earlier game](https://github.com/MM45/FV-SPHINCSPLUS-EC/blob/a28e4c53897a4bb57b575a177225862d48f824b7/proofs/TweakableHashFunctions.eca#L224-L251) fixes addresses before public-parameter disclosure; here the game permits later choice, although the reduction uses a fixed list. Also available as a proof choice elsewhere. [Reduction 301–308](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L301-L308) [Comparison 872–902](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L872-L902) |

**Bound card** · [Game table and theorem](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L347-L398) [Order and final cases](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L449-L501)

- Public-seed excess multiplicity + **nine** straight-line reductions: 2 PRF + 1 TCR + 3 UD + 1 ITSR + 1 oPRE + 1 PRE. No separate collision-resistance premise on the raw-message hash. No rewinding or programmable random oracle.
- First two games use the original seed distribution; remaining seven conditioned on the multiplicity cap. Record honest targets bottom-up before revealing the seeds. Charge the observable collision event before changing chain distributions. **Proof technique**, never a step for the key owner.
- Terminal game, outside that event: changed Winternitz target → chain preimage; all targets match and all selected leaves previously opened for this user/slot → ITSR; otherwise → unopened-leaf preimage. [III: the machine-checked correspondence](#kernels).
- **Cost still visible.** At 10¹⁵ keys, full virtual setup ≈`2^96.16` calls vs ≈`2^130.23` for 128s under this project's accounting, not earlier authors’ figures. The first two reductions can construct lower subtrees lazily; the current later steps still charge full trees. The six-term setup contribution alone: ≈`2^−29.26` in the unit-coefficient, cap-one illustration. Reason not to equate the target with a tight numeric guarantee. Not deployed KeyGen, signer memory or work of a forger. [Design 89](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L89) [Reduction 502–541](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L502-L541) [Comparison 1030–1036](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L1030-L1036)
- **Scope.** Conditional probability statement in the standard model. Classical games mechanized. Separate argument for a quantum subroutine with classical game interfaces **if** the assumptions extend; no kernel proof for superposition access. [Reduction 544–552](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L544-L552)

**Detail to defer** · SHA2-128s: 35 endpoints × 16 B + 22 B compressed address = 582 B *after* padded public seed; ten further SHA-256 blocks including padding. FORS: 246 B there. [FIPS 205 Table 2, §§5, 8, 11, App. A](https://doi.org/10.6028/NIST.FIPS.205). [Perlner, Kelsey & Cooper 2022](https://doi.org/10.1007/978-3-031-17234-2_23): motivation from an earlier round-three **Category 5** SHA-256 construction, theoretical cost; not this Category 1 example, not FIPS 205. Keep with the call-shape comparison, not on page one.

<a id="decisions"></a>

## II.B · White-box cryptanalysis and hardening

**Question for this section** · What could look identical in an abstract interface but differ when the actual calls are laid out? **Original study and experiments: Devon Jonte (Shielded Labs).** Distinguish the design decision, initial evidence and later corroboration. Cross-check [study cited by main](https://github.com/devonjonte/blincs-paper/blob/e51e37878b46b23eed3fb8a9917585ba03c37cda/BLINCS_WHITEBOX.tex) against the later [open PR 119](https://github.com/servil-software-factory/blincs-paper/pull/119) · [call map](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L81-L109) · [decision table](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L426-L459).

### Three decision records

1. **A change to SLINCS itself: two secrets rather than four.**
    - Candidate `r1` · take 64 B at a time from the BLAKE3 keyed extendable output for FORS and Winternitz secret generation. Different output structure in the second half, invisible to a model of uniformly random strings.
    - Review record · [candidate](https://github.com/servil-software-factory/blincs-paper/issues/115#issuecomment-7598229333) → [Jonte’s review](https://github.com/servil-software-factory/blincs-paper/issues/116) → [decision and regenerated vectors](https://github.com/servil-software-factory/blincs-paper/issues/115#issuecomment-7599811035) → [adopted spec](https://github.com/servil-software-factory/blincs-paper/commit/e32ad0fd1b9b8abb414556e160a8bdde5bc342a7). Later [#120 follow-up](https://github.com/servil-software-factory/blincs-paper/issues/120#issuecomment-7633105324) and [Study V8](https://github.com/devonjonte/bench-hashes/tree/1ed24df5e6907334f9bbdaa2338242aff0ac5fe0/2026-12-10-blincs-r2-breakthrough-v8) are not the original reason for adoption.
    - `r2` · read **only folded bytes 0–31 of the selected output block**. Two 16 B secrets per derivation; ordinary nodes 16 B. One half-output admits many state completions; counting them is not a lower bound on work. [Spec 143–152](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L143-L152) [White-box 318–321](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L318-L321)
    - **Cost of the precaution**, relative to four per call · `513 × (32−16) + 16 × (1024−512) = 16,400` extra compressions per full-cache signature; `16,384 × 16 = 262,144` extra at setup. No extra verification call, wire byte or verifier hash core. **Not** byte-identical signatures: test vectors changed. [Design 165–168](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L165-L168) [Spec 512–537](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L512-L537)
    - **Evidence limit** · observations at reduced rounds of the rejected wider-output variant; no demonstrated full seven-round signature failure. Separate direct measurements from inferred work. No inference that 32 bytes make every other line of inquiry disappear.
2. **A trade kept: four children where all four are already known.**
    - Inputs here, not outputs. Wide list folds on 64 B; binary authentication paths on 32 B, where wider branching would require sending more siblings. [Design 158–163](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L158-L163) [Spec 294–308](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L294-L308)
    - Some reduced-round signals persisted a half-round longer in the wide-input tests; accept the trade for **68** list-combining calls in a 560-compression short verification. Three-child alternative: no comparable observed advantage in that comparison. [earlier matrix](https://github.com/servil-software-factory/blincs-paper/issues/115#issuecomment-7597117718) [White-box 441–459](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L441-L459)
    - Count from the specification: WOTS endpoints `64 → 16 → 4 → 1` = 21, FORS roots `16 → 4 → 1` = 5. Binary instead: 63 and 15. **126** fewer calls = three WOTS lists only. **136** fewer = `3 × (63−21) + (15−5)` for both kinds. Do not borrow a percentage with the wrong denominator. [Reduction 247](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L247) [R3 comparison](https://jasonhadler25.github.io/blincs-drafts/slincs-review-3/SLINCS_DESIGN_AND_MOTIVATION.pdf#page=4)
3. **One more call worth making: `H_MSG_FIN`.**
    - Preserve a dedicated short, addressed finalization between a variable-length digest and the 206 selector bits. Last input fixed at 32 B. +1 compression vs parsing the digest directly; **not** another pass through the message. [design decision](https://github.com/servil-software-factory/blincs-paper/issues/115#issuecomment-7594517085) [Design 173–183](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L173-L183)
    - Separate motives: final-stage isolation (white box), no root in the digest game (proof), cheap circuit cost (implementation). No generic conversion of this design choice into extra secure rounds.

<a id="wrappers"></a>

### Wrapper checks for candidate plugins

**P1–P5** in [Spec §1](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L154-L165) vs **informative** scaled-margin guidance. Criterion: at comparable reduced strength, does wrapping consume margin unusually early? Fix key/word widths, actual tweak freedom, query regime, output length and reference task first. Not a universal yardstick or a sufficient condition for the theorem.

| Diagnostic | What to record before choosing a primitive |
|---|---|
| **W1 · Output exposure** | Which state information becomes visible? Study’s design targets: at least 128 bits hidden; ≥256-bit capacity for multi-block sponges. For BLINCS: output restriction above, not a blanket restriction on BLAKE3. |
| **W2 · Nonlinear coupling from the first round** | Does **each** tweak bit mix nonlinearly with keyed or input state from the start? Early placement alone is not the test. BLINCS uses the native counter outside the data block. Distinguish short data from full-block folds. |
| **W3 · Key independence** | For block-cipher wrappers, keep data and tweaks out of the key schedule. Not another prescribed BLAKE3 key. |

**Where the labels come from** · [division of obligations](https://github.com/servil-software-factory/blincs-paper/issues/125#issuecomment-7659487327) · [Jonte’s three checks](https://github.com/servil-software-factory/blincs-paper/issues/125#issuecomment-7675661179) · [open PR 128 §6, W1–W3](https://github.com/devonjonte/blincs-paper/blob/223129fb043e487c0021f071d6f803c03c8b6b48/SLINCS_DESIGN_AND_MOTIVATION.tex#L241-L264) · [pinned chart source](https://github.com/devonjonte/blincs-paper/blob/5818d08ed8e0e1d93093c7b7ba37504d13af2c90/docs/slincs-sufficiency.html#L205-L249) · [live companion](https://devonjonte.github.io/blincs-paper/slincs-sufficiency.html#requirements). Match by meaning: the numbered examples (ii) and (iii) in the **published** Spec are in the reverse order from W2 and W3. Do not import the early 12-family count as the denominator for the later 13-family table.

**Latest change checked** · [00334edc](https://github.com/devonjonte/blincs-paper/blob/00334edc2c11206c04722dfad22fd5a5d67f014d/SLINCS_DESIGN_AND_MOTIVATION.tex#L253) → [Jonte, 13 Dec](https://github.com/servil-software-factory/blincs-paper/pull/128#issuecomment-7678703762) → [223129fb](https://github.com/devonjonte/blincs-paper/blob/223129fb043e487c0021f071d6f803c03c8b6b48/BLINCS_SPEC.tex#L164-L170). Stronger proposed W2: coupling to the key or input state, not just early absorption. Chart pin `5818d08e` separate from PR head. Research guidance, not a new rule in the published specification or a new hardness theorem.

<a id="study"></a>

### Technical notes to keep with II.B

| Material to retain | Kind of evidence and limit | Sources |
|---|---|---|
| Call inventory, key visibility, exposed lengths; which assumption each call serves | Interface facts. Conditional impact checklist by role, not a ranking of weaknesses. | [White-box 95–137](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L95-L137) [White-box 184–253](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L184-L253) |
| Salt composition, digest, public-seed accounting | Paper arguments and alternative models. The fresh-randomizer sketch is not the cached-input theorem; keep its extra hypotheses visible. | [White-box 138–183](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L138-L183) [Reduction 299–309](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L299-L309) |
| Study of actual call shapes and controls | Experiments with truncated rounds. Preserve tested versions, thresholds, sample sizes and negative results alongside decisions. A null result is not an exclusion theorem. | [White-box 254–317](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L254-L317) [Study V8](https://github.com/devonjonte/bench-hashes/tree/1ed24df5e6907334f9bbdaa2338242aff0ac5fe0/2026-12-10-blincs-r2-breakthrough-v8) |
| Structural bounds and their external certificates | Individual-trail bounds in stated models, not all trails together. Identify separately what the solver reported, what was certificate-checked, and what the theorem prover assumed. | [White-box 350–384](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L350-L384) [Study V9](https://github.com/devonjonte/bench-hashes/tree/1ed24df5e6907334f9bbdaa2338242aff0ac5fe0/2026-12-11-blincs-r2-whitebox-formal-v9) [III](#objects) |
| Signed sums of trails | Separate companion *When Trails Align*. Evidence for reinforcement and cancellation in selected settings; no transfer of a single-trail bound to an entire hull or a forgery. | [Trails 83–127](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/WHEN_TRAILS_ALIGN.tex#L83-L127) [Trails 474–490](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/WHEN_TRAILS_ALIGN.tex#L474-L490) [Hulls & layouts](https://github.com/devonjonte/bench-hashes/tree/bdecb3c154d4eb04fa50541ce6d86fb236a388b0/2026-12-11-blincs-breakthroughs-hulls-2d-quantum-at) |
| Quantum-cost comparison | [Century scenarios](#quantum): query model → logical circuit → depth and routing → physical assumptions. Label the specific task, deadline, error model and units. Inversion of one target ≠ signing-key recovery. Cost estimates, not actual hardware runs. | [Reduction 544–552](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L544-L552) [White-box 494–571](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L494-L571) [Layout log](https://github.com/devonjonte/bench-hashes/blob/bdecb3c154d4eb04fa50541ce6d86fb236a388b0/2026-12-11-blincs-breakthroughs-hulls-2d-quantum-at/bt2_2d_quantum_at/bt2_pareto_sweep.log) |
| Fault model and reproducibility | Reuse diagnostics → II.E. Keep study receipts and parameter notes next to the technical tables, not in the opening. | [White-box 572–591](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L572-L591) [White-box 608–626](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L608-L626) [Archive checks](https://jasonhadler25.github.io/blincs-drafts/slincs-review-2/evidence.html#study) |

**Park pending confirmation** · one-round floor 11 vs 13 in different tables; conditions for the fresh-randomizer sketch including empty input; work estimates vs measured biases; 400 routed configurations with 12 BLAKE3 netlists plus AES in the archived sweep vs a larger count elsewhere. [Study questions](https://jasonhadler25.github.io/blincs-drafts/slincs-review-2/editors.html#confirm) [Archive checks](https://jasonhadler25.github.io/blincs-drafts/slincs-review-2/evidence.html#study) No need to adjudicate any of these to explain the three choices.

<a id="choice"></a>

## II.C · Choice of primitives

**Separate two questions** · What made the family worth investigating? What convinced the designers to use this particular interface? [Original rationale](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/docs/history/manifesto.md?plain=1#L15-L25) · [later design rationale](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L38-L47) · [BLAKE3, §§2, 4–7](https://github.com/BLAKE3-team/BLAKE3-specs/blob/ac78a717924dd9e6f16f547baa916c6f71470b1a/blake3.pdf).

| Selection criterion | Evidence for this choice | Comparison to retain |
|---|---|---|
| Familiar design, compact operations | Salsa20 → ChaCha → BLAKE → BLAKE2 → BLAKE3. Addition, rotation, XOR; 32-bit words; seven rounds in BLAKE3. [BLAKE2 §3](https://www.rfc-editor.org/rfc/rfc7693.html#section-3.2) [§§4.2–4.4, 7.2–7.3](https://github.com/BLAKE3-team/BLAKE3-specs/blob/ac78a717924dd9e6f16f547baa916c6f71470b1a/blake3.pdf) | Pedigree and a body of analysis, not inherited security proofs. BLAKE3 is not the full BLAKE2s compression schedule. |
| Many independent small jobs | A native 256-bit key, length and counter leave a complete 64 B data block. A default 32 B output suffices. Direct short calls, counter ranges, strided chains and batches. [Core API 231–247](https://github.com/servil-software-factory/BLAKE3/blob/e312713f1377cb7fbcfaa8edfc3a3612133d3bf8/docs/core-api.md?plain=1#L231-L247) | Benchmark the actual shapes, not just throughput on long strings. SIMD across unrelated calls vs SIMD *inside* one compression. |
| Both tiny and large messages | Keyed hashing with incremental processing for the long part, the same core for the short part. [§§2.1–2.6, 5.1, 5.3, 6.1](https://github.com/BLAKE3-team/BLAKE3-specs/blob/ac78a717924dd9e6f16f547baa916c6f71470b1a/blake3.pdf) | A 64 B digest workload in a proof system and a streamed software image are different. SLINCS's tree authenticating keys is not BLAKE3's message tree. |
| Cost on small machines and in circuits | 32-bit arithmetic; binary-field compression relation with a public cost record. [Device evidence](#mcu) · [circuit evidence](#circuit) | Do not infer prime-field cost, actual energy, or universal speed. Fixed-function hardware may change the ranking. |
| Concentration of trust | One core to implement, scrutinize, test and compare with independent vectors. | A shared weakness could affect multiple roles. Domain separation avoids input confusion, not common-mode failures. A different binding must meet [A](#plugins), [B](#wrappers) and [E](#side) afresh. |

<a id="binding"></a>

### The concrete binding

- **BLINCS** = `SLINCS-128[BLAKE3f, BLAKE3f, BLAKE3]`. Both short roles: a keyed, single-block BLAKE3 output at block counter `t`, flags `0x1B`, actual input length retained, zero pad as needed. Equivalent to seeking to byte `64t` in the standard keyed XOF and reading 16 or 32 B. No altered round function. [Spec 140–152](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L140-L152) [§§2.2, 2.3, 2.6](https://github.com/BLAKE3-team/BLAKE3-specs/blob/ac78a717924dd9e6f16f547baa916c6f71470b1a/blake3.pdf)
- **Address budget** · four-bit tag in bits 57–54; twelve structured domains. `2⁵⁴ ≤ t < 2⁵⁸`; `64t < 2⁶⁴`. Raw keyed messages under 2⁶⁴ B have chunk counters below 2⁵⁴; one-block raw message uses zero. Distinct structured *positions* within a user, not unique invocation IDs. Recomputations legitimate. [Spec 170–221](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L170-L221) [S1_Formal.lean 646–744](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/S1_Formal.lean#L646-L744)
- **[Which width?](#strength)** Node length, public-seed length, internal word size, block size and SIMD register width are different choices. `4 × 16 = 64`; even `4 × 18` no longer fits. At 18 or 20 B, only one full secret fits in a 32 B output. Retain `P` at 32 B for the many-key reason in [D](#budgets), independent of that packing decision.

| Profile | Node / verifying key / signature, bytes | Short Verify / full-cache Sign, pre-C3 | Status |
|---|---|---|---|
| BLINCS | 16 / 48 / 6,656 | 560 / 240,832 | Specified profile; four-way list fold; two secrets per call. |
| SLINCS-144 | 18 / 50 / 8,348 | 663 / 314,112 | Informative; three-way folds; one secret per call. |
| SLINCS-160 | 20 / 52 / 10,172 | 711 / 449,831 | Informative; same qualifications. |

**Source** · [Spec appendix](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L807-L829), [profile table](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L245-L269). Same short-call accounting with the BLAKE3 binding. [Generic margin vs system strength](#allocation): wider nodes cost bytes and calls; neither cost is itself a security loss. No corresponding complete byte-level theorem for both siblings. [Reduction 750–751](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L750-L751)

<a id="alternatives"></a>

### Alternatives and controls

- **First hold the construction fixed.** What would each short role cost if realized with SHA-256, SHAKE, BLAKE2s/b or another family? Account for key, domain/address, padding, state preparation and finalization, not just payload. Thirty-two bytes of data plus a key do not specify a secure wrapper.
- **Then hold the primitive fixed.** Which differences survive between architectures? [#117 · early matched models](https://github.com/servil-software-factory/blincs-paper/issues/117) is a useful experimental design, not measured timings or a current theorem inventory. Compare cache, message size, budget, width and fixed vs provisioned work separately. [Comparison, qualifications and budget sweep](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L1198-L1247)
- **Keep evidence in proportion.** [Survey’s historical question](https://github.com/servil-software-factory/symmetric-cryptography-survey/blob/0b4e0cb600beedc5d8f15ed73f4f2999912acd34/content/essay.md?plain=1#L1-L20) · [single vs multiple blocks](https://github.com/servil-software-factory/symmetric-cryptography-survey/blob/0b4e0cb600beedc5d8f15ed73f4f2999912acd34/content/essay.md?plain=1#L180-L201) · [draft status](https://github.com/servil-software-factory/symmetric-cryptography-survey/blob/0b4e0cb600beedc5d8f15ed73f4f2999912acd34/README.md?plain=1#L3-L9). Evidence about collision history ≠ evidence for every keyed game. Avoid “never” claims. Word-width findings vary by phenomenon and reference design; [PR 128 width comparisons](https://github.com/devonjonte/blincs-paper/blob/223129fb043e487c0021f071d6f803c03c8b6b48/SLINCS_DESIGN_AND_MOTIVATION.tex#L85-L140) as research, not a law that smaller words are safer.
- **Fixed profile vs experiments.** Other wrappers or split roles: research candidates only. In particular the verifier needs `Π_msg` *as well as* `Π_THF`; changing only the tree primitive need not remove the raw-message primitive from a circuit. [Verify](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L498-L510)

<a id="budgets"></a>

## II.D · Implementation and deployment budgets

### D1. Two budgets with different jobs

| Decision | Reason and consequence | Limit |
|---|---|---|
| **Per signing key** · `q_s ≤ 10⁹` | One allowance across **all** copies, backups in service, replicas and retries. Ten signatures/s for three years including one leap day = 946,944,000. At 1,000/s the same allowance lasts only 11.57 days. | Operator obligation; use a conservative aggregate rate × lifetime where feasible. Not the number of leaf positions, a local counter enforced by the library, or an empirical percentile of workloads. [R1](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L575) [SECURITY.md 11–14](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/SECURITY.md?plain=1#L11-L14) |
| **Many keys** · `U ≤ 10¹⁵` | One quadrillion independently generated keypairs. Attack may end on any one. At saturation `Uq_s = 10²⁴` requests; count affects targets, seed multiplicities and proof work even with no explicit guessing loss. | Design envelope, not a prediction of adoption, people, devices, or managed identities. Earliest explicit goal located in the Spec history: [e266907](https://github.com/servil-software-factory/blincs-paper/commit/e266907f5c1a3cffa1b89722cc2bbcd6150ed829) · [prior profile](https://github.com/servil-software-factory/blincs-paper/blob/e266907f5c1a3cffa1b89722cc2bbcd6150ed829/BLINCS_SPEC.tex#L499-L514). No population study located. |

**Scale across keys → seed and verifying key** · Not the [one-key price comparison](#century). [Design 199–200](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L199-L200) [Reduction 381–397](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L381-L397) [Comparison 1211–1213](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L1211-L1213)

- Independent `b`-bit public seeds: pair union bound `U(U−1)/2^(b+1)`. At this `U`: ≈`2^−29.34` for 128 bits, ≈`2^−157.34` for 256. A repeat is not a forgery. The cap-two experiment instead allows pairs and charges triples, with multiplicities still inside the games.
- Keep all 32 B of `P` and the 16 B root in the 48 B verifying key. No verifying-key expansion on each verification. Different decision from the 16 B node width. Heuristic cross-key preprocessing scale, if retained, separate from the seed probability and the theorem.

**Volume under one key → reuse and size** · [Design 77–90](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L77-L90) [Theorem 2](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L554-L588) [Spec 555–564](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L555-L564)

- FIPS 205 allowance: 2⁶⁴ messages. A billion: well below it, above the bounded-volume examples in [Comparison, each at its own cap](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L1221-L1247). Useful comparison of workloads, not a security ranking. A billion is **not** the limit of how many independent keys exist.
- 2³⁰ slots, selected with replacement. At the cap: ≈0.931 signatures per slot **on average**, not “one signature per slot.” Repeated selections intended. Budget buys fewer authenticating layers; some savings spent on a forest of 16 trees × 2,048 leaves per slot.
- What coverage means: would a *fresh independent digest* select only leaves already opened for this user and slot? Classical idealization of the complete `H_MSG`, not a claim about arbitrary BLAKE3 outputs. One key: finite binomial calculation. Many: upper bound on **expected maximum** conditional coverage among the users, via negative association of multinomial cell counts, not a guarantee for every possible transcript.

| Signatures per key | One key | Bound at 10¹⁵ keys | How to use |
|---|---:|---:|---|
| 10⁹ | 143.45 | 133.21 | Design point. |
| 10¹⁰ | 114.01 | 112.38 | Overrun illustration only. |
| 10¹¹ | 70.25 | 69.65 | Overrun illustration only. |

- **Units** · rounded negative base-two logarithms of coverage or its bound. Not lifetime forgery odds, a guaranteed bit level or a quantum cost. Extra steps for adaptive trials, the final candidate, salts and shared seeds. [Reduction 630–647](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L630-L647) [integer check](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/check_fors_bounds.py#L1-L23) [Local replay](#replay)
- **Version check** · prefer 133.21 from the reduction, its integer enclosures and Spec over the older 133.05 in a [Rust source comment](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/params.rs#L6-L11). Neither number is the security level of the implementation.
- **History** · not a monotone increase in `q_s`. Older profiles tried larger allowances; others in the literature target much smaller ones. Ask which comparison the phrase “raising the signature budget” in [#120](https://github.com/servil-software-factory/blincs-paper/issues/120#issuecomment-7625638191) intends. [Timeline](#history)

<a id="geometry"></a>

### D2. How the budgets became a layout

- **Only now: tree shape.** `[8,8,14]` bottom to top vs seven height-9 layers for 128s. Large fixed top: build once, retain all or an upper slice. Two changing lower subtrees: 256 leaves each, 79,359 calls each. [Design 87–90](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L87-L90) [Spec 370–385](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L370-L385)
- **Counterfactuals at the same 30-bit height** · `[10,10,10]`: 317,439 calls per lower subtree. `[7,7,16]`: 20,316,159 for setup vs 5,079,039. One complete WOTS public leaf `32 + 256 + 21 = 309` calls; whole height-`h` tree `310 × 2^h − 1`. A trade between startup and repeated work, not a global optimum.
- **Wire ledger** · `32` salt + `16 × 192` FORS records + `3 × 1,024` Winternitz + `30 × 16` path = **6,656 B**. Relative to 7,856 B in 128s: save 848 B on Winternitz layers and 528 B on paths; spend 160 B more on FORS and 16 B more on the salt. Net −1,200 B at different lifetimes; the verifying key is **16 B larger**. [Spec 389–416](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L389-L416) [Design 89–113](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L89-L113) [FIPS 205 §11](https://doi.org/10.6028/NIST.FIPS.205)

<a id="wots"></a>

### D3. A circuit constraint upstream of the signature

**Credit** · Joseph Johnston (Shielded Labs), routing and pooling insight. [Design 133–150](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L133-L150) [Spec 803–804](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L803-L804)

| Alternative | What it fixes | Why move on? |
|---|---|---|
| WOTS+ checksum | Prevents a distinct target reachable solely by moving every chain forward. | Verification work varies. **No** counter search in FIPS 205. |
| Counter-searched constant sum | Fixed total verification steps. | Retry work and a counter to check; a fixed sum alone need not fix the number of chains of each length. [SPHINCS+C](https://eprint.iacr.org/2022/778) [earlier WOTS+C](https://github.com/servil-software-factory/blincs-paper/blob/93af715583d9a85303744dddccfe289cf985996c/BLINCS_SPEC.tex#L250-L261) |
| Retry-free constant-sum encodings | Avoid the search. | Earlier enumerations also involved table or arithmetic cost. Distinguish the broader predecessor idea from the specific new construction. [Hypercube](https://eprint.iacr.org/2025/889) [earlier HC16](https://github.com/servil-software-factory/blincs-paper/blob/b580cdb1a4035dc65b4cfc9a62c2201d55825df4/BLINCS_SPEC.tex#L277-L294) |
| **Fixed-type WOTS-MT** | Exact number of chains in each length bucket. | More chain values to transmit per layer; compensated by fewer layers. Fixed routing capacity, but still need to route. |

- **One worked invariant** · 64 positions, verification steps `0,1,2,3,4` with counts `23,14,12,9,6`. Total `14+24+27+24 = 89`. Signer’s cuts sum to `256−89 = 167`. This is **not** the total number of hashes to sign: building a full public leaf also finishes its chains.
- **Encoding** · split a 128-bit target into `57,35,24,12` bits. Unrank subsets in `C(64,23)`, `C(41,14)`, `C(27,12)`, `C(15,9)`; last six positions forced. Each slice fits strictly; an injection into the type, not a bijection onto the full type. [Spec 309–366](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L309-L366) [S1_Formal.lean 393–442](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/S1_Formal.lean#L393-L442)
- **Consequences** · distinct equal-sum vectors incomparable coordinatewise (antichain) → [A](#contrast). Fixed histogram → [SIMD waves](#layout) and [static pooling](#circuit). No grinding retry or counter → [E](#release). Exact rank and antichain → [III](#kernels).

<a id="circuit"></a>

### D4. Binary-field R1CS

- **Problem** · a static rank-1 constraint system has to provision gates before the particular signature is known. Circuit target here: short signed bytes (≤64 B), binary field `𝔽₂`, not arbitrary-length streaming. Historical packed-word/Ironwood objective in [#115](https://github.com/servil-software-factory/blincs-paper/issues/115), routing credit in [Design 133](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L133) and [Spec 804](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L804).
- **Controlled comparison** · same verifier, same digest, two ways to provision its chain work. Non-chain calls `3 + 197 + 3 × 21 + 30 = 293`. The 89-step histogram is known *per layer*, but the identities in each bucket depend on the target. [Comparison §2.3](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L483-L524)

| Provisioning | Compression relations | Constraints at 10,298 each |
|---|---:|---:|
| Four positions for every chain | `293 + 3 × 64 × 4 = 1,061` | 10,926,178 |
| Pool by required work | `293 + 3 × 89 = 560` | 5,766,880 |
| Difference, before routing | 501 | 5,159,298 |

- **Price source independently checked** · [zkGolf verified entry, sleepdefic1t](https://zk.golf/api/agent/v1/submissions/86e6227e-a1de-44d1-a9a2-ff14c30fc3ee): **10,298 constraints** and **10,298 allocations**. Score 20,596, not the multiplier. [GF(2) canonical challenge](https://zk.golf/api/agent/v1/challenges/gf2-blake3-compress-canonical) · [Lean interface](https://github.com/zksecurity/zk-golf-challenges/blob/482bf6d858ead205637657dff025e11748b29c2b/Challenge/Instances/Blake3CompressGF2Canonical/Spec.lean): one generic compression, 896 input bits including counter, length and flags; all 512 output bits. The protocol consuming fewer bits does not make this generic proxy an optimized BLINCS circuit.
- **Opportunity, not a delivered circuit** · 5.77M vs 10.93M is hash cores only. Need routing/permutation, rank or digit checks, construction of counters and flags, input/output and any midstate binding, equality/control constraints. The difference is headroom against **incremental** overhead, not total savings. No end-to-end Ironwood constraint count, prover time, memory or proof size established by these products. No transfer to prime-field R1CS.
- [Earlier circuit study](https://github.com/servil-software-factory/blincs-paper/issues/105) · different WOTS+C construction, lengths and work. Keep for provenance, do not use its headline total.

<a id="layout"></a>

### D5. SIMD and memory layout

**Code evidence throughout D5** · Public [Rust PR 33](https://github.com/servil-software-factory/blincs/pull/33) at [5bf5d187](https://github.com/servil-software-factory/blincs/tree/5bf5d1876871a5e51c399635317f88bee778d08a), **not** the benchmark build. One caller thread; “wave” = independent inputs scheduled together, not a claim about the physical register or core count.

| Task | Implementation detail worth keeping | Design effect |
|---|---|---|
| Schedule the work | `Bulk` for large signing/setup batches, `OnCore` for smaller work; architecture-specific AVX-512 / SME2 / NEON dispatch, where available. Apple change motivated by frequency and transition costs. [engine.rs 9–25](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/engine.rs#L9-L25) [engine.rs 85–138](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/engine.rs#L85-L138) [99b5a19](https://github.com/servil-software-factory/blincs/commit/99b5a194039ebf5abdb48a085d5bd97db8f2b6a5) | Not “use the widest unit everywhere.” Too little work to amortize a transition can invert a speed comparison. |
| Feed the batches | Signer: FORS in chunks of four trees; raw and current buffers of 128 KiB **each**, then reduction across sixteen trees. WOTS: 256-leaf tiles, capture the active chain values while building public leaves. [few_time.rs 35–98](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/few_time.rs#L35-L98) [few_time.rs 132–173](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/few_time.rs#L132-L173) [one_time.rs 29–62](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/one_time.rs#L29-L62) [one_time.rs 104–163](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/one_time.rs#L104-L163) | Arrange contiguous inputs, reuse scratch; fewer narrow end batches. WOTS scratch arrays alone: 624 KiB of element payload, derived from their lengths. The 512 KiB top cache is **not** total signer memory. |
| Check a complete slice | Sixteen FORS records in a fused path walk. WOTS: 41 of 64 chains have work left. AArch64 batches `22+22+22+23`; x86-64 `32+32+16+9`. Both = 89. [verify/lib.rs 602–648](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/crates/blincs-verify/src/lib.rs#L602-L648) [verify/lib.rs 690–815](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/crates/blincs-verify/src/lib.rs#L690-L815) [one_time.rs 568–725](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/one_time.rs#L568-L725) | Same fixed histogram as the circuit. Different balance and scratch capacity; no change in wire order. |
| Stream instead | Salt first, then message callback, 16 records, then a WOTS vector and authentication path per layer. Stream WOTS in four groups of 16 elements (256 B each); separate 32-bit Arm low-stack slice path. [verify/lib.rs 181–215](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/crates/blincs-verify/src/lib.rs#L181-L215) [verify/lib.rs 495–581](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/crates/blincs-verify/src/lib.rs#L495-L581) [verify/lib.rs 840–886](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/crates/blincs-verify/src/lib.rs#L840-L886) | No entire signature buffer required for streaming verification. Distinct from the signer's two message reads. |
| Unrank | Table-free method; standalone verifier and Arm path. Root crate’s non-`arm` fast *active-bucket* path uses 12 + 8 + 2 KiB of tables. [coding.rs 181–208](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/coding.rs#L181-L208) [coding.rs 246–314](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/coding.rs#L246-L314) [one_time.rs 568–573](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/one_time.rs#L568-L573) [verify/lib.rs 324–446](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/crates/blincs-verify/src/lib.rs#L324-L446) | “No table required” ≠ “no implementation uses tables.” `target_arch="arm"` does not include AArch64. [Side-channel boundary](#side). |

**Implementation archaeology** · [balanced-wave commit](https://github.com/servil-software-factory/blincs/commit/c68fbfd14fbb8bfe5f0cf0c5db6e5ce5c46357c0) · [four-tree change](https://github.com/servil-software-factory/blincs/commit/874d74e0fe97c961956308be5c426bb88c7613b8) · [Dual PRF as executed](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/params.rs#L295-L320). Use the current loop and buffer sizes, not an older file-header comment or a benchmark for the discarded four-secret design.

<a id="work"></a>

### D6. What is recomputed?

**Cost unit:** one BLAKE3 compression. **Assumptions:** 0–64 B message, canonical signing algorithm, no saved `sk_prf`, cached rows **before** mandatory path check C3. [Spec §4.4](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L512-L537) [checked identities](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/S1_Formal.lean#L788-L800)

| Operation | Account | Total |
|---|---|---:|
| Verify | `3 + 16 × 12 + 5 + 3 × (89 + 21) + 30` | 560 |
| KeyGen | `16,384 × 309 + 16,383` | 5,079,039 |
| Sign, full cache | `6 + 81,909 + 2 × 79,359 + 199` (salt/digest, FORS, lower layers, top signer) | 240,832 |
| Sign, no cache | Full cache + complete top rebuild less the reused active work | 5,319,672 |

- For general messages: `c_M` = cost of one message hash (at least one block, plus BLAKE3 parent work). Verify: `559 + c_M`; full-cache Sign: `240,830 + 2c_M` before checks. Subtract one if retaining `sk_prf`. Stable-stream checks and redundant executions are additional. Fixed primitive count does **not** imply equal wall times.
- **Heap layout** · a node `(h,u)` → `s = 2^(14−h) + u`. Retain heights `h_min…14`. Serialize at byte `16(s−1)`; one-based Rust arrays can reserve slot zero. Tree *layer 2*, not CPU L2. [Spec 418–453](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L418-L453) [params.rs 35–51](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/params.rs#L35-L51) [Keal pilot](#pilot)

| Nominal cache | Minimum height | Stored bytes without slot 0 | Short Sign pre-C3 | Standalone C3 |
|---|---:|---:|---:|---:|
| 512 KiB | 0 | 524,272 | 240,832 | +14 |
| 256 KiB | 1 | 262,128 | 241,252 | +13 |
| 16 KiB | 5 | 16,368 | 250,552 | +9 |
| 4 KiB | 7 | 4,080 | 280,312 | +7 |

- **What buys the space saving** · for a nonzero cutoff the signer rebuilds the selected lower subtree and checks its root (C2). At cutoff 7: 128 leaves there, 255 retained upper nodes. Indexed buffer 4,096 B vs serialized 4,080 B. Host `Signet` and `CompactSignet` illustrate the extreme rows, not four API switches. [compact.rs 18–31](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/compact.rs#L18-L31) [compact.rs 220–249](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/compact.rs#L220-L249)
- **Release work** · C3 obligatory for cached signatures. In the model `VerifyCore` (+557, about 0.23% of 240,832) can satisfy it instead. Do not blindly add the two, or assume the Rust implementation removed a separately coded C3. [Spec 449–451](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L449-L451) [Actual paths](#release)

<a id="mcu"></a>

### D7. Embedded microcontrollers

| **Analytical**, short message | KeyGen | Sign, 16 / 4 KiB | Verify |
|---|---:|---:|---:|
| Cortex-M33, 100 MHz | 38.5 s | 1.90 / 2.12 s | 4.39 ms |
| Cortex-M55 + 4-way Helium MVE, 400 MHz | 8.25 s | 0.41 / 0.46 s | 0.94 ms |

- [Comparison §2.2](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L436-L481) · pre-C3 counts for the Sign model. M33 goals <60 s setup, <10 s Sign. Sensitivity only: ×2.8 would move setup to ≈108 s, outside the goal. Factor from a **different**, earlier SHA-2 wallet comparison; not a measured BLINCS slowdown or an error bar.
- **Four quantities not to mix:** [≈1 KiB algorithmic verifier state](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L389-L393); [224 B stack of Merkle nodes during compact setup](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/compact.rs#L22-L29); compiled image and stack; on-chip cycles. No heap in the standalone verifier ≠ no working memory.
- **Older compiled build** · [54f5d4d6, earlier 0x63 profile](https://github.com/servil-software-factory/blincs/commit/54f5d4d6967d558b13bb0b049ad754b5d225e58e): 38.1 / 65.9 KiB M33/M55 Flash; ≈3.2 KiB M33 total streaming stack as cited in [Comparison 440–441](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L440-L441) [Comparison 1297–1299](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L1297-L1299). Not a current build of the 6,656 B format.
- **Emulated, separately reported** · [PR 33 description](https://github.com/servil-software-factory/blincs/pull/33), KAT workload on QEMU: M33 slice/stream peaks 7,896 / 8,752 B; M55 8,320 / 12,624 B. No common pinned build, stack definition or matching harness located for a direct comparison. Do not turn this into a regression claim. No BLINCS device timing inferred.
- **Needed to settle feasibility** · board, ISA/clock, Flash wait states and cache location; release flags and linker map; input buffering, startup vs warm operation, stack high-water method, interrupt allowance, RNG, enabled checks, physical latency and energy. Same workload and source pin for each row.

<a id="measure"></a>

### D8. Native performance: two snapshots, one provenance discrepancy

**Measured** · single-core runs on seven hosts, including one cloud VM. 64 B, warm Sign with top cache resident and default self-check. `KeyGen` here is expansion **from supplied seed**. Timed Sign uses host randomness; timed Verify uses standalone `blincs-verify`. Median of per-sample wall time divided by calls, 32 timing observations per sign/verify cell. [pinned harness](https://github.com/servil-software-factory/bench-sigs/blob/260838c45eb2b8885c07d6bbb4c564ca6cc9f907/src/main.rs#L962-L1009) [Comparison 529–546](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L529-L546) [all seven hosts](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L1250-L1282)

| Host | Paper KeyGen, ms | Paper Sign, µs | Paper Verify, µs | Later Sign, µs | Later Verify, µs |
|---|---:|---:|---:|---:|---:|
| Ryzen 7 9700X | 13.725 | 677.100 | 5.397 | 674.279 | 4.909 |
| EPYC 9255 | 17.205 | 843.737 | 6.826 | 842.398 | 6.444 |
| Xeon Gold 6330 | 57.434 | 2,803.598 | 16.416 | 2,801.140 | 15.404 |
| 2 × EPYC 7443 | 55.578 | 2,702.609 | 12.145 | 2,689.972 | 11.270 |
| Apple M6 | 34.759 | 1,730.017 | 10.254 | 1,625.816 | 9.068 |
| Apple M4 | 39.711 | 2,003.358 | 11.531 | 1,921.440 | 10.360 |
| AmpereOne VM | 154.865 | 7,503.895 | 29.860 | 7,537.636 | 26.494 |

**Recomputed from the deposited samples**, not new benchmarks. Digits for matching sources, not uncertainty estimates. Do not assume every host improved or infer the cause from two medians. Include one long-message comparison as a check on generalization: M6 Verify, 1 MiB, 147.739 vs 147.708 µs; different proportion of time in message hashing. [M6 · 260838c](https://github.com/servil-software-factory/bench-sigs/blob/260838c45eb2b8885c07d6bbb4c564ca6cc9f907/results/2026-12-10-blincs-128/raw/apple-m6.tsv) [M6 · ec421ce](https://github.com/servil-software-factory/bench-sigs/blob/ec421cee4e87e9ee9135906070637517b4954e94/results/2026-12-11-blincs-128-0180/raw/apple-m6.tsv)

| Snapshot | Evidence for attribution | Use |
|---|---|---|
| `2026-12-10-blincs-128` | `bench-sigs` **260838c4** → Rust **5b6e809b**, core **06050b98**. [7 hosts · 260838c](https://github.com/servil-software-factory/bench-sigs/blob/260838c45eb2b8885c07d6bbb4c564ca6cc9f907/results/2026-12-10-blincs-128/SHA256SUMS) [M6 · 260838c 187–208](https://github.com/servil-software-factory/bench-sigs/blob/260838c45eb2b8885c07d6bbb4c564ca6cc9f907/results/2026-12-10-blincs-128/raw/apple-m6.tsv#L187-L208) [Comparison 1297–1304](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L1297-L1304) | Paper baseline. Keep this pin for claims about that paper. |
| `2026-12-11-blincs-128-0180` | At **ec421cee** and parent [20e0d74](https://github.com/servil-software-factory/bench-sigs/commit/20e0d743e38614c07b7c7e5d709020b846e912af) of [6264835](https://github.com/servil-software-factory/bench-sigs/commit/626483517de0b81e05a92555c155f16ea91d6112), the raw metadata and [metrics](https://github.com/servil-software-factory/bench-sigs/blob/ec421cee4e87e9ee9135906070637517b4954e94/docs/metrics.json) identify **99b5a194**, core **0.18.0**. [7 hosts · ec421ce](https://github.com/servil-software-factory/bench-sigs/blob/ec421cee4e87e9ee9135906070637517b4954e94/results/2026-12-11-blincs-128-0180/SHA256SUMS) [M6 · ec421ce](https://github.com/servil-software-factory/bench-sigs/blob/ec421cee4e87e9ee9135906070637517b4954e94/results/2026-12-11-blincs-128-0180/raw/apple-m6.tsv) | Later measurements. Cite this version with its original attribution, not a mutable page. |
| Same directory at **6264835** and **393cc41f** | [M6 metadata](https://github.com/servil-software-factory/bench-sigs/blob/393cc41f49db5147eeab16b9c47540fdabc51cfc/results/2026-12-11-blincs-128-0180/raw/apple-m6.tsv#L648-L660) and [metrics](https://github.com/servil-software-factory/bench-sigs/blob/393cc41f49db5147eeab16b9c47540fdabc51cfc/docs/metrics.json) instead say **106ddb90** / Wave 2 / **b7a00d35**. All 3,136 BLINCS data lines still match the earlier 0.18.0 deposit in order. None of the seven host sets matches the separate [Wave 2 deposit](https://github.com/servil-software-factory/bench-sigs/blob/764c00d6f513e4beb05327a8c9808acd6e5da740/results/2026-12-11-blincs-128-wave2/SHA256SUMS). | **Open**: confirm provenance with original run records before reattributing. Checksums establish file identity, not which binary ran. |
| [PR 33, 5bf5d187](https://github.com/servil-software-factory/blincs/tree/5bf5d1876871a5e51c399635317f88bee778d08a) | [Cargo.lock 5–17](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/Cargo.lock#L5-L17) pins **0.19.0** (`e312713f…`); [dependency change](https://github.com/servil-software-factory/blincs/commit/f9cfb5e69d7b6621a30b0281335bb6d2525f88c7). | Implementation notes, **neither** timing column. Core main is a different moving reference. |

**Reproduction** · [median definition](https://github.com/servil-software-factory/bench-sigs/blob/393cc41f49db5147eeab16b9c47540fdabc51cfc/tools/sync_perf_views.py#L58-L85) · [local recalculation](#receipts). For each snapshot of the 0.18.0 directory all 91 BLINCS median cells matched its JSON. The seven raw files matched each snapshot’s checksum list. Separate from code proofs, source version claims, cold-start behavior and cache-free signing. Avoid changing the locked Comparison performance summary.

<a id="identity"></a>

## II.E · Practical security engineering

**Reading key** · [Spec §5.2, R1–R5](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L571-L588) and [cache C1–C3](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L447-L451) control. [§7.1–7.3](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L756-L801) is informative. [Rust operator obligations](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/SECURITY.md?plain=1#L7-L24) describe a particular implementation. Keep “must,” “should,” available options and actual defaults distinct.

### E1. Trust without a required PKI

- **Inputs to verification** · expected 48 B `SignetId` (`P` and root), exact message bytes, 6,656 B signature. No certificate authority, directory, online enrollment or proof-of-possession service required by the core. Derive this from the interface, not a separate “no PKI” theorem. [Spec 421–423](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L421-L423) [Spec 494–510](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L494-L510)
- **Trust still needed** · which publisher's key? Pin it in the device configuration or authenticate it through another channel. A key received next to an update cannot by itself identify its publisher. A PKI is possible, not compulsory. [SECURITY.md 11](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/SECURITY.md?plain=1#L11) [README.md 34–51](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/README.md?plain=1#L34-L51) [earlier Signet note, old key width](https://github.com/servil-software-factory/blincs/blob/8a04f271bb32b7d65deadc72de1e371d3c369c7c/README.md?plain=1#L208)
- **Application responsibility** · which operation, product, version, message type and encoding? Include a distinct, unambiguous tag inside `M` when sharing a key across uses; bind the prehash mode if the application signs a digest. Verification alone does not enforce freshness, revocation or software rollback policy. [Spec 167–168](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L167-L168)
- **Key lifetime** · sharing/restoring a signing key does not reset the [budget](#budgets). Allocate across instances, count retries, plan authenticated replacement before exhaustion. Keep old verification policy explicit; replacement may be costly with a pinned fleet. [SECURITY.md 12](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/SECURITY.md?plain=1#L12) [history of rekeying guidance](https://github.com/servil-software-factory/blincs-paper/pull/62)
- **Do not conflate** · an external trust decision about `SignetId`, the `U` honestly generated keys in the security game, and the *reduction’s* internal registration of honest hash targets.

<a id="hedge"></a>

### E2. Hedged signing and a supplemental source or state

| Layer | What has to happen | What that does not solve |
|---|---|---|
| **KeyGen · R2** | Indivisible 64 B `sk_seed ∥ P`; independent uniform bytes from a generator of ≥256-bit strength. A seed-expansion API relies on its caller. [Spec 577](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L577) [SECURITY.md 17](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/SECURITY.md?plain=1#L17) | Hedging signatures cannot repair bad key generation. `P` is eventually public, the seed object private. |
| **Production Sign · R2** | Fresh 32 B `opt_rand` every call despite the name. Same strength. Mix with a derived secret bound to this key and then the actual message. `R` is the resulting public salt, **not** the raw draw. [Spec 248–260](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L248-L260) [Spec 761–774](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L761-L774) | Not encryption or a deterministic fallback. Fixed test inputs for conformance only. |
| **Reported failure** | Abort on generator error or incomplete fill in either operation. No substitute fixed bytes. In the Rust host, keygen propagates error, signing fails stop. [randomness.rs 369–388](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/randomness.rs#L369-L388) | A continuing process or a second source is not permission to ignore an error. |
| **Silent repetition** | With healthy draws, diversify repeat messages and avoid routine equality leakage. With a repeated draw, the salt still depends on secret and message. Same key, message **and** draw give the same salt and signature. | §7's resilience rationale is broader than the stated fresh-draw sampler. Cached random-function replies for identical inputs in the games ≠ a proof covering arbitrary host failures. [Reduction 250](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L250) [Reduction 299–308](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L299-L308) [Reduction 638–644](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L638-L644) |

**RNG design choices, not changes to the wire** · [Spec 776–789](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L776-L789) [hedging decision](https://github.com/servil-software-factory/blincs-paper/pull/64) [early host/API split](https://github.com/servil-software-factory/blincs/issues/1) [state durability](https://github.com/servil-software-factory/blincs/pull/24) [NDSS 2010, Ristenpart & Yilek](https://www.ndss-symposium.org/ndss2010/accepted-papers/)

- **Baseline** · qualifying OS or hardware-backed generator. **Optional supplement** · independent second source or retained private state in addition to fresh input. Redundancy depends on one input still having uncompromised entropy and an appropriate combiner. Not necessarily two independent hardware sources.
- **Host path at the Rust pin** · Linux `getrandom` / macOS `getentropy`. Rotate a separate private 32 B state file on startup, with synced replacement; mix prior state and fresh OS input. Process ID and clock as diversification, not entropy claims. Distinct in-memory generator keys for signing and key generation. Fresh OS input plus per-draw ratcheting under a process mutex; persistent rotation at startup, **not** every signature. [randomness.rs 13–63](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/randomness.rs#L13-L63) [randomness.rs 86–104](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/randomness.rs#L86-L104) [randomness.rs 252–387](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/randomness.rs#L252-L387)
- **Lifecycle** · private directory and file, local durability assumptions, concurrent startups with last writer winning, reinitialize in children after `fork()` or after live VM restore. Can't bootstrap a new machine from nonexistent prior entropy or count on protection against joint rollback. Advancing an in-memory key is not evidence of actual erasure. [SECURITY.md 13–20](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/SECURITY.md?plain=1#L13-L20) [randomness.rs 301–332](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/randomness.rs#L301-L332)
- **Compact path** · caller supplies the fresh draw and guarantees the RBG and abort policy. No filesystem requirement. Windows support in [separate PR 35](https://github.com/servil-software-factory/blincs/pull/35), not established by this Rust pin. The host generator’s own XOF expansion is outside the 32 B **signature-protocol** output rule. [compact.rs 130–160](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/compact.rs#L130-L160) [randomness.rs 339–367](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/randomness.rs#L339-L367)
- **Inventory after restore** · private signing seed (retain); public key (authenticate); public top cache (rebuildable, validate); local RNG state (private, rotate); lifetime allowance (aggregate). No counter to reserve the next unused one-time signing key.

<a id="release"></a>

### E3. What happens before any signature leaves?

| Boundary | Requirement, recommendation or implementation | Residual question |
|---|---|---|
| Input stability | **R3** · same complete `M` and key through all passes; `< 2⁶⁴` B, abort on errors, wrap or declared-length mismatch. Immutable buffer or check across reads. Rust stream: two reads, **three** full-message hash computations (pass 2 does digest and salt recheck concurrently), compare counts and salt. [Spec 579–583](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L579-L583) [content.rs 149–201](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/content.rs#L149-L201) | Distinguish rereading the message from repeating the tree computation. Caller responsible for correct producer and framing. |
| Public cache | **R4** · C1: bind stored root to expected key. C2 for pruned caches: compare rebuilt subtree root. C3: verify extracted path back to expected root on **each** cached signature. [Spec 447–451](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L447-L451) [one_time.rs 86–100](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/one_time.rs#L86-L100) [compact.rs 182–185](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/compact.rs#L182-L185) [compact.rs 220–249](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/compact.rs#L220-L249) | Not every cache byte checked on every call. Uncached: rebuild the top tree and check the result against the expected root before release. [Spec 489](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L489) |
| Output check | `VerifyCore` **SHOULD**, default on in Rust. Retain the private output until it passes. Reuse `X` (+557 calls) vs full standalone Verify from `M` (+560 on short input, another read). [Spec 489–490](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L489-L490) [Spec 797–799](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L797-L799) [QUALITY.md 13](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/QUALITY.md?plain=1#L13) | Internal check reuses the digest; cannot attest to an independent reading of `M`. Treat the exact coverage as part of the cost claim. |
| Optional glitch resistance | For physically exposed signers: redundant computations inside **one** logical signing operation, one fresh draw, comparison and self-check before release. No grinding counter. [Spec 800–801](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L800-L801) [earlier review](https://github.com/servil-software-factory/blincs-paper/issues/109) | Different redundancy boundaries below. No general immunity to common-mode faults. |
| Failure handling | Rust fail-stop guidance: abort on integrity failure; do not publish, salvage or inspect an incomplete output. Producer failure remains distinct from cryptographic rejection. [SECURITY.md 18–20](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/SECURITY.md?plain=1#L18-L20) [blincs/lib.rs 392–432](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/lib.rs#L392-L432) | Responsibility for buffering until success, crash policy and atomic external publication. |

**Important scope difference** · optional Spec §7.3 illustration re-derives `(R,X)` on pass two and compares 32 B digests. Rust [blincs/lib.rs 404–430](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/lib.rs#L404-L430) and [compact.rs 145–179](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/compact.rs#L145-L179) derive `(R,X)` **once**, then the optional feature repeats `sign_once`, compares full candidate outputs and runs `verify_core`. Record what is repeated and what is shared. Informative guidance, not an allegation of nonconformance. [Explicit implementation boundary](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/QUALITY.md?plain=1#L13)

<a id="side"></a>

### E4. Side channels, faults and scope

- **P5 and R5** · secret keys, derived salt key, unpublished leaves and unrevealed chain elements: no secret-dependent branches, timing or memory patterns. Final root check included. Reconstructible selectors, cuts and path directions treated as public once computed. A different application confidentiality model may need more. [Spec 161](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L161) [Spec 587](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L587)
- **Check claims separately** · constant *hash count*; availability of table-free arithmetic; use of lookup tables with public data on a particular path; control-flow and address checks on particular assembly; timing of a compiled program; physical leakage. No one of these proves the others. [coding.rs 181–204](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/coding.rs#L181-L204) [Kernel checks 85–128](https://github.com/servil-software-factory/BLAKE3/blob/e312713f1377cb7fbcfaa8edfc3a3612133d3bf8/tools/verify/README.md?plain=1#L85-L128)
- **Fault evidence** · distinguish structural absence of retry-counter logic, modeled random-target reuse, planted implementation controls, and tests on physical devices. Full multinomial type vs actual encoder image (about 75.6% of that type); uniform pairs not a model of every physical fault. Do not promote a diagnostic to “bits of glitch resistance.” [Comparison 261–294](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L261-L294) [White-box 572–582](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L572-L582) [QUALITY.md 11–14](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/QUALITY.md?plain=1#L11-L14)
- **Still outside** · process memory retention, safe destruction of old copies, system integration and compiler behavior, platform entropy, power/EM and physical testing. [SECURITY.md 19–24](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/SECURITY.md?plain=1#L19-L24) [III](#objects)

<a id="objects"></a>

## III · Formal verification

**Different question from II.A.** There: what assumptions would suffice? Here: *which mathematical statement did a checker accept, and how far is it from the bytes a device actually checks?* Organize by the object under examination, not by proof-tool names or a sum of theorem counts.

### III.1. Evidence by object

| Object | Checked relation | Where the claim stops |
|---|---|---|
| SLINCS construction | Honest signing and verification agree; lazy and full trees agree in specified games; addresses, folds, chain encoding and wire representations. [M1–M18](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L695-L712) | A formal implementation of definitions, not the production signer. |
| Classical probability argument | Adaptive strategies, sampling, indexed targets, capped public-seed distribution, nine reductions, packed byte-game inequality at N = 128. [M21–M32](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L715-L727) | Primitive advantages remain. An inequality is not a measured work factor or a proof of BLAKE3 hardness. |
| Coverage estimates | Exact single-key binomial reasoning and certificates; many-key negative-association argument. [Reduction 560–588](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L560-L588) | Starts from a particular occupancy model. Adaptive ideal-hash coupling and decimal enclosures require separate work. |
| White-box mathematics | Specific permutation identities and arithmetic combining assumed sub-block bounds. [BlincsWhitebox.lean 272–288](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/lean/BlincsWhitebox.lean#L272-L288) [BlincsWhitebox.lean 649–685](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/lean/BlincsWhitebox.lean#L649-L685) [blincs_whitebox.ml 497–539](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/lean/blincs_whitebox.ml#L497-L539) | Not verification of the external encoding or of every measurement. Lean and HOL inventories differ. |
| Verifier model | Manual Lean model of selected Rust behavior, including four WOTS schedules with premises on partition and hash functions. [BlincsVerifyImpl.lean 1–34](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/lean/BlincsVerifyImpl.lean#L1-L34) [BlincsVerifyImpl.lean 1805–1825](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/lean/BlincsVerifyImpl.lean#L1805-L1825) | Not automatically extracted code, current-build equivalence or verification of the dependency. |
| Implementation | A refinement theorem needs the same keys, signing outputs and acceptance decisions for **all** relevant inputs, including invalid encodings. [Implementation notes](#refinement) | Name the language, revision, features and unresolved contracts. Tests alone do not give this implication. |
| Selected BLAKE3 kernels | Project’s symbolic comparison of selected disassembled instructions against the compression specification plus regions, trace assumptions and ABI checks. [Kernel checks 85–144](https://github.com/servil-software-factory/BLAKE3/blob/e312713f1377cb7fbcfaa8edfc3a3612133d3bf8/tools/verify/README.md?plain=1#L85-L144) [Core QA 16–31](https://github.com/servil-software-factory/BLAKE3/blob/e312713f1377cb7fbcfaa8edfc3a3612133d3bf8/QUALITY.md?plain=1#L16-L31) | Depends on contract, decoder/instruction model, symbolic tooling, public-parameter assumptions and dispatch. Not a whole-program timing, integration or fault proof. |

<a id="kernels"></a>

### III.2. A route through the two formalizations

**Candidate walk-through** · start at a message, a 48-byte verifying key and a 6,656-byte candidate, not at proof counts. Follow one accepted event back through parsing, the honest tree and the joint transcript.

1. **Bytes** · exact length and order, round trips and honest acceptance. Injectivity of the actual four-slice encoder → fixed counts and antichain, not merely an assumed encoding. [Wire.lean 78–105](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Wire.lean#L78-L105) [S1_Formal.lean 427–501](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/S1_Formal.lean#L427-L501) [M16–17](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L710-L711)
2. **Positions** · packed counter ranges and injectivity per registered position. Lean’s 21-stage registration builds only from completed answers; HOL’s next target depends only on local information and the issued prefix. Evidence that the proof does not use future replies. [Registration.lean 286–335](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Registration.lean#L286-L335) [Wire.lean 159–211](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Wire.lean#L159-L211) [M31–32 comparison](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L742-L748)
3. **Randomness** · a uniform 32 B reply splits into two uniform 16 B secrets. Repeated random-function inputs get cached replies, not newly independent ones. Preserve joint adaptive views through the game transitions. [Sampling.lean 207–221](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Sampling.lean#L207-L221) [Sampling.lean 367–385](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Sampling.lean#L367-L385) [Views.lean 329–352](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Views.lean#L329-L352) [M25–31](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L720-L726)
4. **Target selected after the transcript** · per-user and total limits on every branch; adversary coins averaged before taking absolute differences. Lean: finite interaction trees, early stopping, denominator-cleared inequalities. HOL Light: state machines, finite message list, early-stop padding with freshness preserved, real probabilities. Same objective, different formulations. [§5.1](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L733-L751)
5. **End points** · [Lean packed bound](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Capped.lean#L508-L520) · [HOL packed bound](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/slincs_v2_packed.ml#L251-L270) · [HOL early stopping](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/slincs_v2_early.ml#L149-L163). Use the authors’ [Remark 2](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L401-L404) for the relation to the advertised MU-EUF-CMA target; no new design goal. Formal source names are not the design vocabulary.
6. **Specialization boundary** · abstract roles separable; concrete packed theorem uses a common unspecified short-input function plus a message function. Not a proof of arbitrary implementations of three independent plugins. Full byte argument for N = 128, not both wider siblings. Simulator efficiency, quantum extension and the adaptive coverage coupling remain paper arguments. [Capped.lean 456–507](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Capped.lean#L456-L507) [Reduction 750–753](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L750-L753)

**Two examples of numbers with different status**

- `143.45` · rounded one-key coverage margin at the cap; also a kernel-certified strict floor there. `70.25` at 100× · rounded value, distinct from the looser certified one-key floor `>69.64`. `133.21` · many-key bound, rounded separately. [Fors.lean 830–891](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Fors.lean#L830-L891) [MuNa.lean 402–417](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2MuNa.lean#L402-L417) [Enclosures](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/check_fors_bounds.py)
- `117` · the companion inventory: 46 Lean + 31 HOL white-box statements and 40 public Lean verifier-model statements. Not 117 results each checked twice, nor additions to the 32 items in the reduction. [White-box 461–493](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L461-L493) [V9 inventory](https://github.com/devonjonte/bench-hashes/blob/1ed24df5e6907334f9bbdaa2338242aff0ac5fe0/2026-12-11-blincs-r2-whitebox-formal-v9/README.md?plain=1#L27-L39) [Archive checks](https://jasonhadler25.github.io/blincs-drafts/slincs-review-2/evidence.html#study)

<a id="refinement"></a>

### III.3. What would connect the implementation?

**Progression to explain**

- **Algorithm → byte game.** Encoding and parsing, all-input validity, early exits and rejection. An honest round trip is necessary but cannot rule out extra accepting inputs.
- **Byte game → program.** Given the same legal seed, draws and requests: equal key and signature bytes; equal acceptance on arbitrary candidates. Carry the relation through adaptive histories. Do not silently replace the real signer or verifier with a model that merely passes the vectors.
- **Avoid adding partial results together.** A proof of a schedule *assuming* correctly grouped inputs; a proof that extracted code produces the groups; correctness of the actual vectorized loop; correctness of the called kernels. Each link needs a common interface, version and conditions. [BlincsVerifyImpl.lean 1817–1825](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/lean/BlincsVerifyImpl.lean#L1817-L1825) [verify/lib.rs 395–445](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/crates/blincs-verify/src/lib.rs#L395-L445) [verify/lib.rs 690–835](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/crates/blincs-verify/src/lib.rs#L690-L835)
- **Separate artifacts** · public manual verifier model at an earlier revision; conditional proofs of extracted Rust; an executable Lean reference with its own BLAKE3 correspondence; object-level checks for certain instructions. The latter three do not combine by transitivity without proofs at their seams. Keep unpublished local implementation-proof experiments separate from citable public references; see [verification receipts](#receipts).
- **Publisher/device example** · which bytes were verified? Was this the intended key? Did the platform load the intended code? Which entropy, fault and leakage conditions hold? Mathematical acceptance alone settles only the first kind of question.

<a id="pilot"></a>

### III.4. Worked check: a cache has two “sizes”

**Local Keal experiment · public Rust input, not a published result.** The Spec omits slot zero from the serialized heap. Rust’s sizing constants reserve space for it. Why the 16 B difference? [Spec §4.2](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L424-L447) → [mathematical heap lemma](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/S1_Formal.lean#L748-L783) → [actual Rust](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/src/params.rs#L35-L51) → Keal extraction → Lean proof (kept in the private research archive).

**Checked** · all legal `(h,u)` with `0 ≤ h ≤ 14` and `0 ≤ u < 2^(14−h)`. For any retained cutoff `c` from 0 to 14, restrict to `c ≤ h`.

| Lean result | Claim about the extracted declarations |
|---|---|
| `slot_exact` | Successful evaluation with `s = 2^(14−h) + u`, not wrapped arithmetic. |
| `fits` | `1 ≤ s < 2^(15−c)`; the whole 16-byte interval starting at `16(s−1)` fits the serialized length. |
| `no_alias` | Equal returned index values force equal height and node number, including comparisons across heights. |
| `covers` | Every index in that stored range is returned for some valid inputs. No holes. |
| `host_size` | Host: 32,768 slots including zero; 524,288 B indexed vs 524,272 B serialized. |
| `compact_size` | Compact: **4,096 B indexed vs 4,080 B serialized** at `c=7`. One unused 16 B slot. |

- **How** · [QED-it/Keal v0.1.0](https://github.com/QED-it/keal/blob/be641c2ec1482719a55d2fadd6da37b5f1e7fa93/README.md?plain=1) orchestrating [Charon](https://github.com/AeneasVerif/charon/tree/a58d159210b3a36fedeaba4437bda896a8b12f0d) and [Aeneas](https://github.com/AeneasVerif/aeneas/tree/c2d234386474622b6aeda5add0e95ff995f49210) → Lean 4.35.0. Source [5bf5d187](https://github.com/servil-software-factory/blincs/tree/5bf5d1876871a5e51c399635317f88bee778d08a), locked dependencies, default features, `aarch64-apple-darwin`. Prebuilt official translator binaries at Keal's pins, not a test of Keal's system bootstrap. No Rust patches, Lean model patches, external fills or user axioms. Two files regenerated identically. Six Lean theorem dependency reports, only `propext`, `Classical.choice`, `Quot.sound`. Extraction logs, gap report, and replay transcript are kept in the private research archive.
- **Scope** · arithmetic of the translated helper and constants; not a proof that callers supply valid arguments, write the right nodes, validate C1–C3, survive power loss or execute faithfully on Arm firmware. Trust the Rust front end and translators, imported libraries and proof kernel. No proof of the compiled code.
- **Contrast trial** · four larger targets (separate private inventory): compact cache writer, compact FORS signer, WOTS capture, standalone wide WOTS verifier. Charon returned success on four; Aeneas produced no model on three and a partial one with a proof hole on the fourth. **None used.** This configuration only; no conclusion that those functions are incorrect or impossible to translate.
- **Tool decision** · useful for locking sources, exposing gaps and recording exact runs. Keal manages extraction; the six proofs were written separately. Require an explicit target list, clean translation, re-extraction comparison, actual build and theorem/axiom audit. The top-level command returned success even on the blocked trial. `proves` is a mapping, not itself a proof. [extract.py 301–331](https://github.com/QED-it/keal/blob/be641c2ec1482719a55d2fadd6da37b5f1e7fa93/src/keal/extract.py#L301-L331) [extract.py 411–429](https://github.com/QED-it/keal/blob/be641c2ec1482719a55d2fadd6da37b5f1e7fa93/src/keal/extract.py#L411-L429) [ci_checks.py 87–134](https://github.com/QED-it/keal/blob/be641c2ec1482719a55d2fadd6da37b5f1e7fa93/src/keal/ci_checks.py#L87-L134) [pins 186–215](https://github.com/QED-it/keal/blob/be641c2ec1482719a55d2fadd6da37b5f1e7fa93/src/keal/template/README.md?plain=1#L186-L215)

<a id="replay"></a>

### III.5. Reproduction record

- **Core pin** · [7532a57f, active proof tree](https://github.com/servil-software-factory/blincs-paper/tree/7532a57fda904a043bc89aeafcef0cafe9965acd/lean); only the `lean/README.md` differs under `lean/` at paper pin `6cbeca0d`. [Proof index](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/lean/README.md?plain=1) identifies entry points; `Blincs128/` and `VerifyKat.lean` are archival. [check_suite.sh](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/check_suite.sh#L1-L78) uses fresh builds, warning and axiom checks, plus success markers for HOL Light.
- **Fresh replay passed in stages.** Lean 4.36.0 · 13 modules, 221 axiom reports, no Mathlib for the published reduction. HOL Light 3.2.0 / OCaml 5.2.1 · 25 + 47 + 147 main, 12 appendix, 20 binomial = **251** audit entries. Binomial group completed separately (13 min 45 s) after shorter time limits. The common index is 32 results, not 472 independent security claims. [Replay receipts](#receipts)
- **Numerics** · separate run of [check_fors_bounds.py](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/check_fors_bounds.py) on all nine profile/volume rows. The 100× one-user certificate states `< 6376/(10000 × 2^69)`, corresponding to about **69.64928** bits at that threshold, not a strict `>69.65` despite the identifier. [Fors.lean 840–849](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/SlincsV2Fors.lean#L840-L849) [slincs_v2_fors.ml 855–864](https://github.com/servil-software-factory/blincs-paper/blob/7532a57fda904a043bc89aeafcef0cafe9965acd/lean/slincs_v2_fors.ml#L855-L864) [Spec’s safe floor](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L562)
- **Conformance, not universal equivalence** · [C11 generator](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/gen_kat_v2.c#L535-L557) reproduced [canonical vectors](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/blincs_v2_kat.json) byte-for-byte including the copy in the Rust tree. [Python reference](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/blincs_ref.py#L433-L473) passed 14 domain cases (12 structured + `H_SALT`, `H_MSG`), 5 chunk, one WOTS-MT, 3 complete transcripts and 87 negative cases. [Spec 590–597](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L590-L597) [QUALITY.md 9–13](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/QUALITY.md?plain=1#L9-L13)
- **Not rerun here** · Jonte’s experiments, external solver certificates, quantum layout simulations, assembly verification suites, device tests or native benchmark jobs. Distinguish cited reports, independent recomputation and actual kernel runs.

<a id="history"></a>

## Research index · chronology and placement

### Decision trail, not a sequence of current specifications

| When · 2026 | Evidence | What changed or survived |
|---|---|---|
| November | [Owner’s strategy](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/docs/history/manifesto.md?plain=1#L5-L36) · [Project 11 credit](https://github.com/servil-software-factory/blincs/blob/a94e606248d90e1e66ad702608f74623393ca682/DESIGN.md?plain=1#L1-L10) · [sizing method](https://github.com/servil-software-factory/blincs/blob/a94e606248d90e1e66ad702608f74623393ca682/DESIGN.md?plain=1#L27-L53) · [Signet operating model](https://github.com/servil-software-factory/blincs/blob/8a04f271bb32b7d65deadc72de1e371d3c369c7c/README.md?plain=1#L198-L208) | Motivation, rate × lifespan, minimax, recovery and authentic IDs predate the current parameters. Earlier 10/s for **20** years and 32 B identifier not current. |
| Dec 2–5 | [early Spec](https://github.com/servil-software-factory/blincs-paper/blob/3c69c9eb8c7a426eb0a425f436eda631cabd6d62/BLINCS_SPEC.tex#L88-L102) · [early proof decision](https://github.com/servil-software-factory/blincs-paper/commit/3c69c9eb8c7a426eb0a425f436eda631cabd6d62) · [HC16 110–121](https://github.com/servil-software-factory/blincs-paper/blob/b580cdb1a4035dc65b4cfc9a62c2201d55825df4/BLINCS_SPEC.tex#L110-L121) · [Paper #62](https://github.com/servil-software-factory/blincs-paper/pull/62) · [Dec 5 110–121](https://github.com/servil-software-factory/blincs-paper/blob/46097340d91ffad64ab92797571aef5cf205350a/BLINCS_SPEC.tex#L110-L121) | Budget 2⁴⁰ → 10¹² as a decimal rebase, no wire redesign at that step. Direct opening-game idea predates today’s encoding. |
| Dec 3–6 | [Paper #4](https://github.com/servil-software-factory/blincs-paper/pull/4) · [Paper #26](https://github.com/servil-software-factory/blincs-paper/issues/26) · [Paper #64](https://github.com/servil-software-factory/blincs-paper/pull/64) · [Paper #65](https://github.com/servil-software-factory/blincs-paper/pull/65) · [early hedging rationale](https://github.com/servil-software-factory/blincs-paper/blob/46097340d91ffad64ab92797571aef5cf205350a/BLINCS_SPEC.tex#L645-L669) | From operational advice to mandatory production randomness. Keep distinct from **optional** supplemental state. Superseded context strings stay out of the core. |
| Dec 6–7 | [0x5F](https://github.com/servil-software-factory/blincs-paper/blob/548c980092b580ef2e1fdaa225b8d1a9d0ec9a7e/BLINCS_SPEC.tex#L98-L116) · [0x60](https://github.com/servil-software-factory/blincs-paper/blob/93af715583d9a85303744dddccfe289cf985996c/BLINCS_SPEC.tex#L96-L109) · [Rust #17](https://github.com/servil-software-factory/blincs/issues/17) · [Paper #105](https://github.com/servil-software-factory/blincs-paper/issues/105) | 10¹⁰, four layers, 6,480 B → 10⁹, three layers, 6,240 B. Earlier constant-sum, counter search and circuit studies. Not the current 560-call verifier. |
| Dec 7–9 | [e266907](https://github.com/servil-software-factory/blincs-paper/commit/e266907f5c1a3cffa1b89722cc2bbcd6150ed829) · [U goal 499–514](https://github.com/servil-software-factory/blincs-paper/blob/e266907f5c1a3cffa1b89722cc2bbcd6150ed829/BLINCS_SPEC.tex#L499-L514) · [Rust #22](https://github.com/servil-software-factory/blincs/issues/22) · [0x62 98–108](https://github.com/servil-software-factory/blincs-paper/blob/b4ebe6927f532c99660ed956de723b3bd913543e/BLINCS_SPEC.tex#L98-L108) · [overrun discussion](https://github.com/servil-software-factory/blincs/issues/22#issuecomment-7528112505) · [0x63 98–108](https://github.com/servil-software-factory/blincs-paper/blob/e8c250bfb99d6454349ad37a89c88e5ff6ccc1fe/BLINCS_SPEC.tex#L98-L108) | Explicit 10¹⁵ goal first applied to the older profile. Follow the changes to public-seed placement, FORS and overrun margins. 0x62 and 0x63 had 24 B seed material in the signature; current key carries 32 B `P`. |
| Dec 10 | [priorities](https://github.com/servil-software-factory/blincs-paper/issues/115) · [trade-offs](https://github.com/servil-software-factory/blincs-paper/issues/115#issuecomment-7594517085) · [white-box report](https://github.com/servil-software-factory/blincs-paper/issues/116) · [adoption](https://github.com/servil-software-factory/blincs-paper/issues/115#issuecomment-7599811035) · [r2 parameters](https://github.com/servil-software-factory/blincs-paper/blob/e32ad0fd1b9b8abb414556e160a8bdde5bc342a7/BLINCS_SPEC.tex#L100-L110) | Fixed-type WOTS-MT; separate public seed and root; no grinding; folded output restriction, regenerated conformance vectors, mandatory C3. Initial proposal to separate high- and low-level accounts superseded. |
| Dec 10–11 | [a1beee9](https://github.com/servil-software-factory/blincs-paper/commit/a1beee9a24224a7db9bbea89af251c865bc94f90) · [e07178d](https://github.com/servil-software-factory/blincs-paper/commit/e07178d25e85a56587454992a19b17ef7f1b9f7c) · [7532a57](https://github.com/servil-software-factory/blincs-paper/commit/7532a57fda904a043bc89aeafcef0cafe9965acd) · [first Design](https://github.com/servil-software-factory/blincs-paper/blob/ef0551b9205f866773275458f7320f1dadd371f3/SLINCS_DESIGN_AND_MOTIVATION.tex#L22-L32) · [reframe](https://github.com/servil-software-factory/blincs-paper/blob/0429fe1813246c69b14e1de4e3d9b7f85f6e2c09/SLINCS_DESIGN_AND_MOTIVATION.tex#L22-L41) · [whole-system pass](https://github.com/servil-software-factory/blincs-paper/blob/2dc89f03ebaa3e8a7f69304ddd6f576f81a466c6/SLINCS_DESIGN_AND_MOTIVATION.tex#L31-L54) | From architecture/pointwise arguments to capped probability and concrete byte experiments. Early Design led with a cap; later versions added origins and priorities. Do not carry over old theorem inventories or ideal-model claims. |
| Dec 11–13 | [integrated strategy](https://github.com/servil-software-factory/blincs-paper/issues/120#issuecomment-7625638191) · [three roles](https://github.com/servil-software-factory/blincs-paper/issues/125#issuecomment-7659487327) · [merged harmonization](https://github.com/servil-software-factory/blincs-paper/pull/129) · [PR 119](https://github.com/servil-software-factory/blincs-paper/pull/119) · [PR 128](https://github.com/servil-software-factory/blincs-paper/pull/128) · [Dec 13 update](https://github.com/servil-software-factory/blincs-paper/pull/128#issuecomment-7678703762) | Main paper/Spec use three roles and the ordinary multi-user forgery target. White-box and wrapper studies in review, not merged into main. New W2 wording noted [above](#wrappers). |

**14 December · notebook only** · Revisit [Design’s margin question](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L79-L85) in [I](#target-outline). Additional literature, break-even calculations, counterexamples and [Jonte’s Issue 131 white-box trade-offs note](https://github.com/servil-software-factory/blincs-paper/issues/131); no change to project pins, parameters or review 3.

<a id="route"></a>

### Where the material from review 3 goes

| Review pages | Home in this outline |
|---|---|
| [1–2 · §§1–2](https://jasonhadler25.github.io/blincs-drafts/slincs-review-3/SLINCS_DESIGN_AND_MOTIVATION.pdf#page=1) | I: keep the two opening paragraphs and ranked priorities. Move named technical results into the question they answer. |
| [2–5 · §§3–5](https://jasonhadler25.github.io/blincs-drafts/slincs-review-3/SLINCS_DESIGN_AND_MOTIVATION.pdf#page=2) | II.D: defer the billion-signature calculation, tree dimensions and chain arithmetic. II.A: proof role of an addressed fold. II.B: white-box decisions. II.C: how they fit BLAKE3. |
| [5–8 · §§6–10](https://jasonhadler25.github.io/blincs-drafts/slincs-review-3/SLINCS_DESIGN_AND_MOTIVATION.pdf#page=5) | II.A: plugin contracts. II.B: wrapper checks. II.C: widths. II.E: failures. Non-goals as an index tied to choices, suite map for navigation. Keep [non-goal 13](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L273) and [Remark 2](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L401-L404) in their existing roles. |
| [9–14 · §§11–14](https://jasonhadler25.github.io/blincs-drafts/slincs-review-3/SLINCS_DESIGN_AND_MOTIVATION.pdf#page=9) | Join the old second opening to A → B. Public key discussion in D/E. Preserve call map, assumptions and impact checklist in technical notes to B. |
| [14–20 · §15](https://jasonhadler25.github.io/blincs-drafts/slincs-review-3/SLINCS_DESIGN_AND_MOTIVATION.pdf#page=14) | Lead B with decisions from §§15.5 and 15.8. Keep experimental conditions, evidence and contrary results in associated tables. Move verification scope in §15.9 to III. |
| [20–24 · §§16–18 and App. A](https://jasonhadler25.github.io/blincs-drafts/slincs-review-3/SLINCS_DESIGN_AND_MOTIVATION.pdf#page=20) | Cost model and data attached to B, practical reliability in E. Revisit the two opening questions at the end of III. |

**Attribution record** · one document byline: **Zooko Wilcox (Shielded Labs) with extensive use of AI**. Devon Jonte (Shielded Labs): original white-box study, experiments and quantum-cost modeling; cite beside results. Joseph Johnston (Shielded Labs): binary-field routing insight. Earlier contributions: [acknowledgments](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L292) · [Spec 804](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L804).

<a id="references"></a>

### References by purpose

- **Baseline, `6cbeca0d`** · [Suite](https://github.com/servil-software-factory/blincs-paper/tree/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427) · [Design & Motivation](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex) for intent, [Specification](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex) for requirements and vectors, [Security Reduction](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex) for games and proof scope, [Comparison](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex) for benchmark definitions and models. [Third reading](https://jasonhadler25.github.io/blincs-drafts/slincs-review-3/SLINCS_DESIGN_AND_MOTIVATION.pdf) = placement reference, not a replacement for the published set.
- **State and standards** · [RFC 8391 · XMSS](https://www.rfc-editor.org/rfc/rfc8391.html#section-9) · [RFC 8554 · LMS](https://www.rfc-editor.org/rfc/rfc8554.html#section-9.2) · [Cooper et al., SP 800-208](https://doi.org/10.6028/NIST.SP.800-208) · [FIPS 205 · SLH-DSA](https://doi.org/10.6028/NIST.FIPS.205) · [Ristenpart & Yilek · VM resets, NDSS 2010](https://www.ndss-symposium.org/ndss2010/accepted-papers/).
- **Security targets** · [Gilboa & Gueron · truncated permutations](https://arxiv.org/pdf/1610.02518v5#page=4) · [Mouha · NISTIR 8319](https://nvlpubs.nist.gov/nistpubs/ir/2021/NIST.IR.8319.pdf#page=11) · [NIST · AES and Grover](https://csrc.nist.gov/projects/post-quantum-cryptography/faqs) · [Zalka · search optimality](https://arxiv.org/pdf/quant-ph/9711070#page=3) · [Jaques et al. · logical resources](https://arxiv.org/pdf/1910.01700#page=24) · [Jonte · Issue 131, 14 Dec](https://github.com/servil-software-factory/blincs-paper/issues/131). [Complete target source list and data receipts](checks/target-sources.json) · [standalone notes](SECURITY-TARGETS.md).
- **Proof lineage** · [Bernstein et al. 2019](https://eprint.iacr.org/2019/1086) · [Hülsing & Kudinov 2022](https://doi.org/10.1007/978-3-031-22972-5_1) · [Barbosa et al. 2023](https://doi.org/10.1007/978-3-031-38554-4_14) · [Barbosa et al. 2024](https://doi.org/10.1007/978-981-96-0894-2_2) · [EasyCrypt theorem](https://github.com/MM45/FV-SPHINCSPLUS-EC/blob/a28e4c53897a4bb57b575a177225862d48f824b7/proofs/SPHINCS_PLUS.ec#L4338-L4363) · [earlier opening game](https://github.com/MM45/FV-SPHINCSPLUS-EC/blob/a28e4c53897a4bb57b575a177225862d48f824b7/proofs/TweakableHashFunctions.eca#L224-L251) · [Lean/HOL pin 7532a57f](https://github.com/servil-software-factory/blincs-paper/tree/7532a57fda904a043bc89aeafcef0cafe9965acd/lean).
- **Encoding and engineering** · [Hülsing et al. · SPHINCS+C](https://eprint.iacr.org/2022/778) · [Khovratovich et al. · At the Top of the Hypercube](https://eprint.iacr.org/2025/889) · [Li et al. · countermeasures](https://tches.iacr.org/index.php/TCHES/article/view/13073) · [Comparison bibliography](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_COMPARISON.tex#L1355-L1362).
- **Primitive evidence** · [O’Connor et al. · BLAKE3, 2021-11-02](https://github.com/BLAKE3-team/BLAKE3-specs/blob/ac78a717924dd9e6f16f547baa916c6f71470b1a/blake3.pdf) · [BLAKE2](https://www.rfc-editor.org/rfc/rfc7693.html#section-3.2) · [Jonte, White-box at 5f049520](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex) · [When Trails Align at the same revision](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/WHEN_TRAILS_ALIGN.tex) · [Study V8](https://github.com/devonjonte/bench-hashes/tree/1ed24df5e6907334f9bbdaa2338242aff0ac5fe0/2026-12-10-blincs-r2-breakthrough-v8) · [Study V9](https://github.com/devonjonte/bench-hashes/tree/1ed24df5e6907334f9bbdaa2338242aff0ac5fe0/2026-12-11-blincs-r2-whitebox-formal-v9) · [Hulls & layouts](https://github.com/devonjonte/bench-hashes/tree/bdecb3c154d4eb04fa50541ce6d86fb236a388b0/2026-12-11-blincs-breakthroughs-hulls-2d-quantum-at) · [wrapper study at 223129fb](https://github.com/devonjonte/blincs-paper/blob/223129fb043e487c0021f071d6f803c03c8b6b48/SLINCS_DESIGN_AND_MOTIVATION.tex).
- **Code and costs** · [Rust 5bf5d187](https://github.com/servil-software-factory/blincs/tree/5bf5d1876871a5e51c399635317f88bee778d08a) · [lockfile](https://github.com/servil-software-factory/blincs/blob/5bf5d1876871a5e51c399635317f88bee778d08a/Cargo.lock) · [BLAKE3 kernel methodology at e312713f](https://github.com/servil-software-factory/BLAKE3/blob/e312713f1377cb7fbcfaa8edfc3a3612133d3bf8/tools/verify/README.md?plain=1) · [bench-sigs harness at 260838c4](https://github.com/servil-software-factory/bench-sigs/blob/260838c45eb2b8885c07d6bbb4c564ca6cc9f907/src/main.rs) · [zkGolf task](https://zk.golf/api/agent/v1/challenges/gf2-blake3-compress-canonical) · [verified submission](https://zk.golf/api/agent/v1/submissions/86e6227e-a1de-44d1-a9a2-ff14c30fc3ee). For every numeric claim: version, operation, message length, cache, enabled checks and unit.

<a id="questions"></a>

### Remaining questions for the research file

1. **Workloads** · What motivated exactly 10¹⁵ rather than another conservative envelope? What comparison did “raising” the per-key allowance refer to? No need to block the outline on either.
2. **White-box** · Which input classes and supporting records justify each disputed row? Which study and wrapper revisions should the eventual bibliography freeze? [Specific items](#study)
3. **Deployment** · Which audience should anchor the example? For a pinned fleet, what authenticated replacement process exists? What guarantees are needed if the message must stay confidential?
4. **Implementation** · Compare like-for-like firmware builds, including stack high-water measurements, and obtain physical board data. Price a complete circuit with routing. Confirm the [second dataset’s provenance](#measure). Do not project either set of medians to the unmeasured Rust pin.
5. **Target selection** · Which odds, acceptance window and resource budget matter to a relying party? What evidence would justify re-evaluating a profile? [Break-even tests](#century) · [Decision](#allocation)
6. **Assurance** · Separate fault model for silent repetition? Desired coverage for the optional redundant execution? Which implementation receipts can become independently available before any future public claims?

<a id="receipts"></a>

## Public recalculation and replay files

**Public-source editorial copy.** Private exploratory implementation-proof archives and local file paths are intentionally omitted from this hosted view.

- **14 December · security targets** · [Calculations output](checks/security-cost.txt) · [Python 3 script, stdlib only](checks/security_cost.py) · [18 primary source receipts](checks/target-sources.json) · [two independent readings of the targets cards](checks/target-readers.md).
- **13 December snapshot** · Replays, readings and benchmark records below predate the targets section; no new proof run implied.
- **Recomputed** · [work, wire, budgets, seed and circuit arithmetic](checks/arithmetic.txt) · [script](checks/arithmetic.py) · [integer FORS enclosures](checks/fors.txt).
- **Read deposited data (not remeasured)** · [six benchmark snapshots](checks/medians.txt) · [independent parser](checks/reconcile.py).
- **Checked again** · [C conformance](checks/kat-c.txt) · [Python conformance](checks/kat-py.txt) · [dual-kernel run record](checks/dual.txt).
- **Outline review** · [two independent outline readings and decisions](checks/readers.md); not manuscript approval.
- **Locator index** · [source files, revisions, SHA-256 values and citation URLs](checks/sources.json).
