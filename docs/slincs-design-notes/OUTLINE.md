# SLINCS and BLINCS · Working outline

[Review hub](../index.html) · [All notes](DESIGN-NOTES.md) · [Reading view](index.html)

<a id="i"></a>

## I. Motivations

1. **People relying on a signature.** The two existing opening paragraphs, unchanged. Confidence despite quantum advances or unexpected classical discoveries; efficiency sufficient for adoption. [Opening](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L34-L36)
2. [A publisher restores a backup](DESIGN-NOTES.md#example) · a device checks an update against a key it already trusts. Why avoid having to remember which signing step came last? Statelessness, not freedom from operational limits.
3. [Why hash-based? Why another scheme?](DESIGN-NOTES.md#why) · Daira-Emma Hopwood’s point about assumptions users already make. SPHINCS+ and its standardized descendant SLH-DSA already permit stateless signing. The new bargain: less lifetime capacity per key in exchange for smaller signatures and cheaper verification, with costs at setup and in operation.
4. [Why design the parts together?](DESIGN-NOTES.md#links) · a second setting, checking a signature inside a proof. Having to reserve work in advance changed the signature encoding, the security argument and ordinary CPU execution. [Strategy note](https://github.com/servil-software-factory/blincs-paper/issues/120#issuecomment-7625638191)
5. [Priorities when goals conflict](DESIGN-NOTES.md#priorities) · prevent a forgery against any of many keys; scrutinize assumptions and actual primitives; make the reasoning checkable; withstand failures; fit small devices; then optimize costs. Priority order, not reading order.

<a id="target-outline"></a>

### Security level targets: why 128 bits?

1. [What must remain trustworthy, and for how long?](DESIGN-NOTES.md#targets) · an unauthorized update under any eligible key. A classical design goal, not a promise of a century’s safety.
2. [Can aiming higher weaken a design?](DESIGN-NOTES.md#strength) · a proved trade-off in output exposure; related-key vs single-key AES; wider words and single-block limits. Longer independent keys still buy generic margin.
3. [Could someone afford brute force by 2126?](DESIGN-NOTES.md#century) · one chance in two against one ideal target. Smaller chances, [cheap future electricity and hardware](DESIGN-NOTES.md#growth), [quantum costs](DESIGN-NOTES.md#quantum). Distinguish assumptions from evidence.
4. [Where to spend extra bits](DESIGN-NOTES.md#allocation) · many users, even if each signs relatively little. When to reconsider the target. Next: the actual forgery question, not generic key search.

<a id="ii"></a>

## II. Integrated design and engineering

**Decision pattern** · need → alternatives → evidence that changed the choice → price paid → what remains to check. BLAKE3 as a starting point, not an afterthought. [Original hypotheses](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L38-L49)

<a id="iia"></a>

### A. Black-box reductions: from SPHINCS+ to SLINCS

1. [The forgery to be ruled out](DESIGN-NOTES.md#game) · adaptive requests, target chosen last; count keys, not people or replicas.
2. [One verification, without dimensions](DESIGN-NOTES.md#inherited) · message → few-time signature → one-time signatures on roots → expected root. What SLINCS inherits.
3. [Three plugin contracts](DESIGN-NOTES.md#plugins) · `SLINCS-N[Π_PRF, Π_THF, Π_msg]`; who sees each key, which properties belong to a composition.
4. [Changes to scheme vs proof](DESIGN-NOTES.md#contrast) · direct multi-user bound, addressed short calls, shorter chains, adaptive openings, costs still paid. Hardness of actual calls → B. Packed proof at N = 128 with shared short function → III.

<a id="iib"></a>

### B. White-box cryptanalysis and hardening

**Original study and experiments: Devon Jonte (Shielded Labs).**

1. [Decisions from the study](DESIGN-NOTES.md#decisions) · BLAKE3: keep four known nodes per input; reject four secrets per output; keep finalization. Initial evidence vs later corroboration.
2. [Requirements for a wrapper](DESIGN-NOTES.md#wrappers) · P1–P5 in the Spec vs W1–W3 as proposed research guidance.
3. [Evidence by question](DESIGN-NOTES.md#study) · structural results, experiments, quantum resource models, open margins. Technical detail with the decision it informs, not a second introduction.

<a id="iic"></a>

### C. Choice of primitives

1. [Why BLAKE3 here?](DESIGN-NOTES.md#choice) · alternatives, shared assumptions, fit to the work, cost of concentrating trust.
2. [One interoperable BLINCS](DESIGN-NOTES.md#binding) · three roles, one binding; separation, widths and limits on substitutions.

<a id="iid"></a>

### D. Optimized implementation and deployment budgets

1. [Two budgets](DESIGN-NOTES.md#budgets) · 10⁹ signatures per key across all copies; 10¹⁵ independent keys. Reuse, overrun, seed length and [consequences for shape, setup and bytes](DESIGN-NOTES.md#geometry).
2. [The circuit requirement that changed the signature](DESIGN-NOTES.md#wots) · Joseph Johnston’s routing insight. Fixed chain populations, no search. [Binary-field R1CS](DESIGN-NOTES.md#circuit): pooled vs per-chain hash cores; unpriced routing and checks.
3. [SIMD and memory layout](DESIGN-NOTES.md#layout) · one encoding, different vector batches. Streaming, [cache sizes and recomputation](DESIGN-NOTES.md#work).
4. [Microcontrollers](DESIGN-NOTES.md#mcu) · RAM, Flash and stack. Separate analytical timings, compiled footprints, emulation and missing board measurements.
5. [Native timings](DESIGN-NOTES.md#measure) · pinned workloads and open provenance question on the later dataset.

<a id="iie"></a>

### E. Practical security engineering

1. [Trust without a required PKI](DESIGN-NOTES.md#identity) · authentic keys, message framing, backup, replacement and exhaustion.
2. [Key generation and hedged signing](DESIGN-NOTES.md#hedge) · fresh draws, silent repetition vs signaled failure, supplemental CSPRNG state or source and its limits.
3. [Before release](DESIGN-NOTES.md#release) · immutable input, cache checks, self-verification and fault tolerance. Required vs recommended vs Rust defaults; what the optional glitch check actually repeats.
4. [Side channels and residual state](DESIGN-NOTES.md#side) · secrets vs public values; what the signer, library, compiler and operator must each do.

<a id="iii"></a>

## III. Formal verification

**Start at the device’s answer.** Which bytes did it accept? Would it reject everything the specification rejects? What exactly did a proof checker establish?

1. [Objects of proof](DESIGN-NOTES.md#objects) · canonical byte verifier, probability bound, white-box lemmas and certificates, source functions, assembly kernels. One claim and one boundary per object.
2. [Lean and HOL Light](DESIGN-NOTES.md#kernels) · two formulations of the same objective. What the packed proof covers; what remains a paper argument.
3. [From model to implementation](DESIGN-NOTES.md#refinement) · manual models vs Rust extraction vs executable Lean; accounting for external calls. [Cache example](DESIGN-NOTES.md#pilot)
4. [How a reader can check](DESIGN-NOTES.md#replay) · source pins, theorem names, assumptions, replay and tests; the remaining trust between proof and deployed binary. Return to the publisher and the device.
