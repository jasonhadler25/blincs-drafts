# SLINCS and BLINCS · Security level targets

**14 December 2026 · Working outline, notes and references** · Public-source editorial view (not proposed manuscript prose).

[Review hub](../index.html) · [Full outline](OUTLINE.md) · [All notes](DESIGN-NOTES.md) · [Reading view](index.html)

<a id="targets"></a>

## I · Security level targets

**Decision for the publisher’s device** · How long will it accept this key? How much would one unauthorized update be worth? Could the device change what it trusts before that judgment changes? [Example](DESIGN-NOTES.md#example) · [Replacement](DESIGN-NOTES.md#identity)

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

**Editorial check** · [Issue 120 opener](https://github.com/servil-software-factory/blincs-paper/issues/120) → [qualification](https://github.com/servil-software-factory/blincs-paper/issues/120#issuecomment-7624387036) → [Design’s narrower claim](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L79-L85). Keep unlike games apart. In particular, slower verification is a deployment cost, not evidence of weaker cryptography. [What the white-box study actually changed](DESIGN-NOTES.md#decisions)

<a id="century"></a>

### What would a 50% chance cost by 2126?

**Reference question, not a BLINCS forgery estimate** · One fixed, uniformly random 128-bit key; exactly one identifiable answer. No shortcut or reusable work. For `Q` distinct classical tests, success `Q/2¹²⁸` up to exhaustion. One test includes everything needed to recognize an answer, not one logic gate.

- **50% by the deadline** · provision for `2¹²⁷ ≈ 1.70 × 10³⁸` tests, or **5.39 × 10²⁸ complete tests/s** nonstop over 100 Julian years (3,155,760,000 s). This is the work cap, not the average bill if work stops on success.
- **Different questions** · independent random trials for a specified 128-bit hash output: median ≈ `ln(2) × 2¹²⁸` tests. *Any* colliding pair in an ideal 128-bit hash: order `2⁶⁴` classical samples. Neither experiment is the [signature game](DESIGN-NOTES.md#game).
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
- **Separate project question** · [Jonte’s routed reversible models](https://github.com/devonjonte/blincs-paper/blob/5f0495206f889483e5bf000fb05589b3d966d4fe/BLINCS_WHITEBOX.tex#L494-L571) concern particular primitive computations. [Reduction, quantum scope](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L544-L552): classical game interfaces and conditional quantum applicability; no concrete quantum forgery budget from classical occupancy. [Study limits](DESIGN-NOTES.md#study)
- **Judgment** · On current fault-tolerant models, affordable high-probability quantum search against one ideal 128-bit target also looks unlikely within this budget: even at a generous 1 ns logical layer, `$1 trillion` leaves under `$0.08` per logical qubit-year. A century allows dramatic hardware surprises, however, and an assumed 100-fold jump in logical speed changes the break-even by 10,000-fold — so again, unlikely on present evidence, not ruled out through 2126.

<a id="allocation"></a>

### What should SLINCS spend bits on?

1. **Name the target.** Classical 128-bit *design goal* against a fresh forgery under any eligible key: roughly, no classical attack should achieve substantially better work-to-success scaling than `Q/2¹²⁸` in the multi-user forgery game (formalized across nine reduction terms in [II.A](DESIGN-NOTES.md#game), not the one-key 50% calculation above). Not a 128-bit secret key, an unconditional lower bound, 128 quantum bits, or a NIST category assignment. NIST’s Category 1 compares resources to an AES-128-like key search. [Priorities](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/SLINCS_DESIGN_AND_MOTIVATION.tex#L52-L70) · [NIST §4.A.5](https://csrc.nist.gov/CSRC/media/Projects/Post-Quantum-Cryptography/documents/call-for-proposals-final-dec-2016.pdf#page=16)
2. **Count the right opportunities.** Up to 10¹⁵ independent keys and 10⁹ signatures per key across all copies. As the `$2,127` reusable-trial extreme above shows, sharing one test across all keys would destroy a 128-bit margin; distinct contexts can force separate work. Neither pretend there is one user nor subtract `log₂ U` mechanically. The bound already counts users, requests, seed events and primitive games. The 133.21 figure concerns idealized worst-user coverage, not overall strength. [Theorem 1](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SECURITY_REDUCTION.tex#L381-L398) · [Budgets and overuse](DESIGN-NOTES.md#budgets)
3. **Widen where it helps.** Separate 256-bit secret seed and 256-bit **public** seed `P`. At this population, changing `P` from 128 to 256 bits moves the pair-collision union bound from about `2^−29.34` to `2^−157.34`. Not forgery probabilities. Keep this benefit separate from the 128-bit nodes. [Seed format](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L422) · [Spec security summary](https://github.com/servil-software-factory/blincs-paper/blob/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427/BLINCS_SPEC.tex#L547-L564)
4. **Price the alternatives.** If the relevant generic search exponent really rose by 16 or 32 bits, classical work would multiply by **65,536** or **4.29 billion** — and under a fixed serial quantum depth cap (`D_max`, [Jaques et al. Eq. 9](https://arxiv.org/pdf/1910.01700#page=24)), total quantum gate work scales by the same **65,536** or **4.29 billion** (whereas ideal unbounded-depth serial queries scale by **256** or **65,536**). Not automatic for SLINCS-144/160. Four 16-byte nodes fit a block; four 18-byte nodes do not, though 144/160-bit `TriFold` stays single-block at 8,348 or 10,172 signature bytes vs 6,656 for BLINCS, plus `u128` CNS arithmetic and split audit focus ([Issue 131 §§4, 6](https://github.com/servil-software-factory/blincs-paper/issues/131)). No evidence here that either sibling is weaker cryptographically, though [Issue 131 addendum](https://github.com/servil-software-factory/blincs-paper/issues/131#issuecomment-7718694924) notes that if extra margin is wanted against *novel cryptanalysis* rather than generic search, more primitive rounds (e.g., a deeper-round standard primitive) preserve 128-bit `QuadFold`/`u64` and wire size without widening `N`. [Profile costs and scope](DESIGN-NOTES.md#binding) · [Checks specific to 128](DESIGN-NOTES.md#kernels)
5. **Revisit before commitment.** Favor extra margin when replacement is infeasible, acceptance lasts generations, or even low odds are intolerable. For an updatable fleet: record the acceptance window, retirement procedure and authenticated migration path. Reassess if trial economics, credible fault-tolerant resource estimates, deployment volume or evidence on the actual primitives changes. Retiring a signer alone does not make an old signature unacceptable. [Policy](DESIGN-NOTES.md#identity) · [Implementation risks](DESIGN-NOTES.md#release)

**Check the estimates** · [Inputs and results](checks/security-cost.txt) · [standalone Python arithmetic](checks/security_cost.py) · [source locations and retrieval hashes](checks/target-sources.json). Scenario choices and derived figures are notebook calculations, not findings attributed to the cited authors.
