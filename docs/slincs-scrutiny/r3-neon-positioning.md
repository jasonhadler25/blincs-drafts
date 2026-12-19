### Referee Report: *SLINCS: Stateless Digital Signatures from Symmetric Primitives*

#### Overall Assessment & Novelty
SLINCS is a carefully engineered SPHINCS$^+$-lineage stateless hash-based signature framework featuring single-block internal tree folding (`QuadFold`/`TriFold`), constant-sum fixed-type Winternitz (`WOTS-MT`, $w=5$), a three-role primitive interface ($\Piprf, \Pithf, \Pimsg$), profile-parameterized signature budgets ($\qdes \in [1, 3.2\times 10^{10}]$), wider generator bindings ($\beta \ge 1$), and a single-block variant (`SLINCS-s`).

**What is genuinely strong and novel:**
1. **Dual-kernel byte-level mechanization (Sec. 5, Tables `tab:audit_counts`–`tab:mech_index`):** Connecting concrete 48\,B keys, 6,656\,B signatures, four-slice CNS encoding, adaptive transcript sampling, and blind target registration to a multi-user ($U \le 10^{15}$) security bound in both Lean~4 and HOL~Light is a substantial formal-verification achievement, going beyond BDHMS24's single-key abstract EasyCrypt proof.
2. **Multi-user FORS analysis (Sec. 4, Thm. 2, Eq. (2)–(3)):** Mechanizing multinomial negative association for worst-user FORS coverage across $10^{15}$ keys and coupling it cleanly to adaptive `ITSR` (Eq. (3)) is technically crisp and useful.
3. **Explicit role separation and fixed-list $\mathrm{PRG}_S$ (Sec. 2, Def. 1(2a)):** Isolating $\Piprf, \Pithf, \Pimsg$ and weakening the secret-derivation assumption from a chosen-input PRF to a fixed-coordinate generator $\mathrm{PRG}_S$ is clean standard-model hygiene.

**Where the paper falls short of flagship-journal standards:**
The scientific positioning, prior-art comparisons (especially against SLH-DSA / FIPS 205, HK22, and BDHMS24), and several design claims suffer from serious apples-to-oranges framing, an unacknowledged reduction-tightness/quantum-vacuity problem, and at least one cryptographically unsound parameter heuristic.

---

### CRITICAL / BLOCKING ISSUES

#### C1. Full-tree setup ($U \cdot C_{\mathrm{all}} \approx 2^{96.16}$) undermines the multi-user headline, renders the quantum reduction vacuous, and makes the SLH-DSA comparison in Fig. 3(a) deeply unfair
- **Locations:** Lines 125, 354, 482, 495, 603–615 (Cor. 1), 632–634 (`tab:concrete`), 640–645 (Rem. 2), 647–650 (Rem. 3), 909–934 (Fig. 3(a)), 1001 (`tab:metrics_compare`).
- **Issue 1 (Tightness loss):** Line 125 claims Theorem 1 proves `MU-EUF-CMA` across $U = 10^{15}$ keys *"without multiplying a single-key bound by $U$."* While the adversary's own runtime $t_{\mathcal{A}}$ is not multiplied by $U$, reductions $\mathcal{B}_3, \mathcal{B}_{4,t}, \mathcal{B}_5$–$\mathcal{B}_7$ all require **full-tree setup of $U \cdot C_{\mathrm{all}} \approx 2^{96.16}$ calls** and $\sim 2^{100}$\,B of storage (Rem. 2, line 642). Under Corollary 1's unit-slope classical accounting ($6\omega S_0/2^{128}$, line 613), even a trivial adversary ($t_{\mathcal{A}} = 1$) only gets a proven bound of **$2^{-29.26}$** at $U = 10^{15}$, $N=128$—losing **96+ bits** of the 128-bit target (the exact same setup loss as a naive $U$-user hybrid over single-key full-tree setup $C_{\mathrm{all}} = 2^{46.33}$!).
- **Issue 2 (Quantum vacuity):** Remark 3 (lines 647–650) asserts that Theorem 1 lifts straight-line to quantum adversaries. However, Definition 1 (line 382) and Theorem 1 (line 482) parameterize primitive security by a **single** time budget $t$, not separate classical and quantum query budgets. Because $U \cdot C_{\mathrm{all}} \in \{2^{96.16}, 2^{96.59}, 2^{97.59}\}$ strictly exceeds the quantum search threshold $2^{N/2} \in \{2^{64}, 2^{72}, 2^{80}\}$ for **all three profiles** ($N \in \{128, 144, 160\}$), any $T \ge U \cdot C_{\mathrm{all}}$ quantum reduction is completely vacuous at $U = 10^{15}$ (and already exceeds $2^{64}$ at $N=128$ for $U \ge 2^{18}$). Even if classical and quantum queries are separated (which Remark 3 does not formalize), the classical term still caps proven security at $\sim 29$ bits.
- **Issue 3 (Unfair prior-art comparison):** Lines 354, 637, 1001, and **Figure 3(a)** (lines 909–934) plot SLH-DSA-128s's full-tree setup as $2^{130.2} > 2^{128}$ against SLINCS-128's $2^{96.2} < 2^{128}$. This is fundamentally unfair: neither HK22 nor BDHMS24 materializes the full $2^{63}$-slot hypertree in their reductions (their reductions simulate visited subtrees lazily in $O(q_s \cdot \text{subtree})$). Full-tree materialization is an artifact of SLINCS's own proof technique (registering all unvisited subtrees in Phase 1 of two-phase `SM-TCR` and defining $G_{2.t}$ over the entire tree, line 644). Penalizing SLH-DSA in a headline figure using SLINCS's unoptimized proof-accounting—even with the fine-print disclaimer at lines 637/894—will be rejected out of hand by SPHINCS$^+$ authors.

#### C2. Apples-to-oranges efficiency comparison with SLH-DSA-128s ($\qdes = 10^9$ vs. $2^{64}$) without a budget-matched ablation
- **Locations:** Lines 66, 94, 98–119 (`tab:tensions`), 356, 940–954 (Fig. 3(b)), 961, 984–1007 (`tab:metrics_compare`).
- The paper repeatedly headlines that BLINCS-128 saves 1,200\,B ($15.3\%$) on signatures, cuts short-message verification calls by $3.79\times$, and cuts cached signing calls by $7.88\times$ relative to SLH-DSA-SHA2-128s.
- Yet SLH-DSA-128s supports **$2^{64}$ signatures** ($H=63$, $d=7$), which is **$1.84 \times 10^{10}$ times larger** than SLINCS-128's reference budget of $10^9$ ($H=30$, $d=3$).
- **Budget-matched baseline:** If one parameterizes ordinary SPHINCS$^+$ ($w=16$, $L=35$, $n=16$, FORS $14\times 2^{12}$) at the *same* $H=30, d=3$ ($\qdes = 10^9$), its signature size is $2{,}928 + 3(35\times 16) + 30\times 16 = \mathbf{5{,}088\,\mathrm{B}}$—which is **1,568\,B (23.6%) smaller** than SLINCS-128's 6,656\,B! Its verification call count drops to $\sim 1{,}000$ (only $\sim 1.8\times$ SLINCS's 560, not $3.79\times$).
- Thus, the entire signature-size advantage and most of the verification advantage over SLH-DSA-128s come **from cutting the signature budget by 10 orders of magnitude**, not from `QuadFold` or `WOTS-MT` ($w=5$). Line 961's remark that *"the two families share no common maximum design budget"* sidesteps the real scientific question: a journal paper must include a **budget-matched ablation** (e.g., SPHINCS$^+$ at $H=30, d=3$) to disentangle budget reduction from architectural changes.

#### C3. One-sided framing of `SM-oPRE` vs. `SM-DSPR` + $3\cdot\mathrm{TCR}$
- **Locations:** Lines 68, 129–132, 402, 408, 411–421 (Rem. 1), 1020–1045 (App. A).
- The critique that `SM-DSPR`'s function-dependent baseline $\Pr[\mathrm{SP}=1]$ lacks an efficient black-box test is valid. However, the paper fails to state the **actual cryptographic trade-off** honestly:
  - BH19, HK22, and BDHMS24 did not introduce `SM-DSPR` arbitrarily; they reduced `OpenPRE` to `SM-DSPR` + `3*TCR` specifically to eliminate an **interactive, adaptive-opening assumption** (`SM-oPRE`, where the adversary adaptively opens up to $q_{\mathrm{open}} = k Q_s$ of $p_{\mathrm{fors}}$ targets after seeing all images).
  - SLINCS makes the opposite trade: it accepts a stronger, interactive, stateful-oracle assumption (`SM-oPRE`) to avoid a non-falsifiable baseline. That is a defensible design choice, **not** a strict dominance over BH19/HK22/BDHMS24.
- Furthermore, Appendix A's sharpness counterexample (Prop. A.1(3), line 1036) only breaks factor 2 for the *signed* gap ($-1/4$) and, as Remark 4 admits (line 1044), *"does not prove optimality of the factor in the EasyCrypt bound [BDHMS24]"* (which truncates at zero). Presenting Appendix A as a "Tight factor-3 bridge" / "factor 2 fails" against the SPHINCS$^+$ literature overstates what is actually proved.

---

### MAJOR ISSUES

#### M1. Unsound $L_{\mathrm{out}} \le W - 128$ output-width heuristic for wider generator bindings ($\beta > 1$)
- **Locations:** Lines 154, 268, 605.
- Line 154 states: *"when outputting a slice of a $W$-bit internal state, capping $L_{\mathrm{out}} \le W - 128$ leaves at least 128 state bits outside the slice."*
- This is **cryptographically dangerous** in SLINCS:
  1. Every signature directly exposes **16 raw `FORS_PRF` secrets** and, because `WOTS-MT` has bucket $b_4 = 6$ ($v_c = 4 \implies d_c = 0$, line 268), **6 raw `WOTS_PRF` secrets per layer** (18 per signature at $d=3$).
  2. In a multi-user deployment ($U = 10^{15}$) or even a single-user deployment with $q_s = 10^9$ signatures, an adversary sees billions of raw generator outputs. Leaving only **128 bits** of hidden state allows generic multi-target state recovery in $2^{128}/Q$ classical work (and $2^{64}$ quantum work), and for sponge/permutation constructions only provides 64-bit generic collision/capacity security—directly contradicting Corollary 1's assumption (line 605) that the $\mathrm{PRG}_S$ gap scales as $U T / 2^{256}$!
  3. While the Keccak-$f[1600]$ example happens to have 512 hidden bits, the stated general rule $L_{\mathrm{out}} \le W - 128$ should be tightened to at least $W - 256$ (or dropped in favor of standard sponge/PRF capacity requirements). Additionally, Table `tab:profiles` (lines 326–332) shows $\beta = 4$ saves only ~10% of signing calls while falling outside the mechanized proof (line 894); the cost/benefit of introducing $\beta > 1$ is questionable.

#### M2. Overstated multi-block attack narrative (MD5/SHA-1/PKC22 vs. `QuadFold`)
- **Locations:** Lines 66, 78–89, 345, 1013.
- The paper motivates single-block internal hashing (`QuadFold`) using MD5 [Wang05], SHA-1 [SBKAM17], and Perlner–Kelsey–Cooper [PKC22]. A hash-based signatures referee will push back on two fronts:
  1. MD5/SHA-1 attacks are *unchosen-target collisions* on broken hashes, not tweaked second-preimage attacks.
  2. [PKC22] broke round-3 SPHINCS$^+$-SHA-256 **Category 5** ($N=256$) by exploiting the 256-bit Merkle–Damgård chaining width against a 256-bit security target; FIPS 205 fixed this via SHA-512, and **Category 1 SLH-DSA-SHA2-128s already has a 256-bit internal chaining state** (twice $N=128$).
  3. Conversely, `QuadFold` truncates every one of its 21 intermediate tree nodes to **$N=128$ bits** (16\,B), whereas SLH-DSA-SHA2-128s's 10-block $T_{\mathrm{len}}$ maintains a **256-bit** internal state throughout and truncates to 128 bits only at the final output. Single-block folding is a valid white-box defense against *multi-block differential cryptanalysis* of a weakened compression function, not a free lunch against generic chaining-state attacks. The narrative should be calibrated accordingly.

#### M3. Operational tension of low signature budgets in a stateless scheme, and suboptimal fixed geometry
- **Locations:** Lines 92, 218, 296–336 (`tab:profiles`), 354.
- **Statelessness vs. quota enforcement:** The core value proposition of *stateless* hash-based signatures is eliminating cross-replica state synchronization. At $2^{64}$ signatures, no operator ever needs to count signatures. At $\qdes = 10^3, 10^6$, or even $10^9$, requiring operators to *"enforce their profile's ceiling across replicas of a key"* (line 92) reintroduces distributed quota tracking—raising the obvious question of why an operator who can track a $10^3$–$10^6$ budget would not use stateful XMSS/LMS (much smaller signatures and $100\times$ faster signing). This trade-off deserves an honest discussion.
- **Suboptimal fixed geometry:** Fixing $h_{d-1} = 14$ across all budgets forces $\qdes = 1{,}000$ ($H=14$) to pay 5.08M KeyGen calls and a 512\,KiB cache, creates a brutal $+1{,}040$\,B ($+24\%$) cliff at $H=15$, and leaves FORS at 70.6% of the signature. At the top end ($H=35$, `[13,8,14]`), freezing the middle layer at 8 causes signing to explode to 2.70M calls, whereas `[11,10,14]` fits the same `leaf_l < 2^{14}` bound and cuts signing work by $2.75\times$ at identical signature size and verify cost.

#### M4. Post-quantum positioning gaps in FORS overuse claims
- **Locations:** Lines 70, 94, 707–725 (`tab:fors`), 763–772 (Prop. 4.1), 894.
- The Abstract (line 70) claims FORS occupancy floors of *"$>143.45$\,bits at $10^9$ signatures and $>69.64$\,bits at $100\times$ overuse"* without qualifying them as **classical** (unlike line 94).
- Against a quantum adversary making superposition queries to $\tgu{H_msg}$ (QROM), Grover's algorithm halves these exponents: $69.64$ classical bits at $100\times$ overuse drops to **$< 35$ quantum bits** ($\approx 3 \times 10^{10}$ queries), and $112.38$ bits at $10\times$ overuse drops to **$56.2$ quantum bits**. In a post-quantum signature paper, advertising $100\times$ overuse survival based on classical fresh-digest probabilities without explicitly stating the square-root quantum degradation is misleading.

---

### MINOR ISSUES

1. **`SLINCS-s` interface inconsistency & Corollary 2 scope (Lines 148, 366–373, 667):** Section 2 (line 148) defines $\Piprf$ on inputs $|X| \in \{0, 32\}$\,B, yet `SLINCS-s` (line 371) extends $\Piprf$ at tweak 0 to all 65 byte lengths $\{0, \dots, 64\}$\,B with explicit length encoding (not zero-padding)—a BLAKE3-specific feature that most raw compression functions do not expose. Also, clarify right after line 667 that Corollary 2 does *not* cover short-message forgeries ($M^* \in \Ms$) if the signer also signed any message longer than 64\,B.
2. **Incomplete standalone specification of sibling profiles $N \in \{144, 160\}$ (Lines 143, 218, 267, 290):** Theorem 1 quantifies over $N \in \{128, 144, 160\}$, yet the exact counter bit-shifts for $N \in \{144, 160\}$ are omitted (Table 3 footnote only gives rough field widths) and the CNS bucket/slice tables cite an external preprint `[blincs_spec]`. Either make $N \in \{144, 160\}$ self-contained or clearly scope Theorem 1's concrete specification to $N=128$.
3. **Under-explained `WOTS-MT` ($w=5$) trade-off (Lines 92, 268, 356, 999):** The paper emphasizes cutting `SM-UD` hops from 14 to 3 ($\sim 2.2$\,bits) and random-map chain loss from $3.64$\,b to $2.03$\,b ($1.61$\,bits), while downplaying that $w=5, L=64$ costs $+1{,}392$\,B per 3-layer signature over $w=16, L=35$—and conversely under-emphasizing its main practical win ($2\times$ faster WOTS leaf generation: 256 vs. 525 chain steps).
4. **Falsifiability terminology (Line 408):** Stating that every game in Def. 1(1)–(7) is falsifiable in Naor's sense [Nao03] should note that this refers to asymptotic polynomial-time challengers (with $p$ polynomial), since at concrete $p_{\mathrm{fors}} \approx 2^{95}$ the challenger itself is not concretely runnable.
5. **Editorial polish:** Line 70 should insert "classical" before "single-user FORS occupancy floors"; line 76 mixes an inline GitHub Pages URL with `\cite{blincs_design}` for the same document.

---

### Sharpest Unaddressed Referee Questions

1. **Lazy vs. full-tree simulation:** Can your multi-user reduction (or at least $\mathcal{B}_3, \mathcal{B}_{4,t}, \mathcal{B}_6, \mathcal{B}_7$) be refactored to simulate visited subtrees lazily as in HK22/BDHMS24, eliminating the $U \cdot C_{\mathrm{all}} \approx 2^{96.16}$ setup barrier that currently caps proven classical security at $\sim 29$ bits and breaks the quantum lift at $U = 10^{15}$? If not, why is Figure 3(a)'s comparison against SLH-DSA-128s valid?
2. **Budget-matched ablation:** How does SLINCS-128 ($H=30, d=3, \qdes=10^9$) compare in signature size, verification calls, and signing calls against an apples-to-apples SPHINCS$^+$ ($w=16, L=35$) parameterized at the *same* $H=30, d=3, \qdes=10^9$?
3. **Interactive vs. non-falsifiable assumptions:** Why should cryptanalysts prefer an interactive adaptive-opening assumption (`SM-oPRE` with $2^{95}$ targets and $2^{84}$ adaptive openings) over `SM-DSPR` + `3*TCR`, and is there any evidence that `SM-oPRE` is easier to analyze concretely on real symmetric primitives?
4. **Capacity of $\beta > 1$ bindings:** Given that every signature exposes 16 raw FORS secrets and 18 raw WOTS secrets ($b_4 = 6, d_c = 0$), how can the $L_{\mathrm{out}} \le W - 128$ heuristic resist multi-target state recovery or meet Corollary 1's $2^{-256}$ generator-gap scaling?

---

### Editorial Recommendation: **Major Revision**
The dual-kernel byte-level mechanization (Lean~4 + HOL~Light) and the multi-user multinomial-NA FORS analysis are strong, publishable contributions. However, publication in a flagship cryptography journal requires resolving **C1–C3** and **M1–M4**: (i) removing or reframing the unfair $U \cdot C_{\mathrm{all}}$ comparison in Fig. 3(a) and explicitly addressing the 96-bit setup tightness loss and quantum-budget vacuity; (ii) adding a budget-matched SPHINCS$^+$ ablation at $H=30, d=3$; (iii) presenting a balanced, accurate account of `SM-oPRE` vs. `SM-DSPR` and of single-block vs. 256-bit multi-block chaining; (iv) fixing the $L_{\mathrm{out}} \le W - 128$ heuristic; and (v) explicitly qualifying classical vs. quantum FORS overuse bounds.
