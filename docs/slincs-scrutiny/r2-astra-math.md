# Independent referee report — SLINCS

**Manuscript:** `SLINCS_NEW.tex`  
**Review scope:** Mathematical precision, arithmetic consistency, parameter boundaries, proof completeness, and formal-verification scope.

I read the complete manuscript, **lines 1–1073**, including the tables, figure source, mechanization index, Appendix A, and bibliography.

**Overall assessment: Major Revision.** The parameterization and structural accounting are substantially internally consistent. I found no blocking contradiction in the principal reduction as presented. The main outstanding issues concern the reproducibility and interpretation of numerical claims, discrepancies in comparative operation counts, and several places where the stated verification scope needs greater precision.

### Audit limitations

This is an independent manuscript audit, not a replay of the formal developments. The available tool permits file reading but not executing arithmetic scripts or proof kernels. The referenced `check_fors_bounds.py` and Lean sources were not present alongside the supplied manuscript. Consequently, I distinguish between:

- **Recomputed:** arithmetic independently evaluated from the manuscript.
- **Analytically checked:** derivations checked mathematically without executing numerical certificates.
- **Not independently reproduced:** numerical sweeps, external source declarations, and kernel audit reports requiring the missing artifacts.

In particular, I do **not** certify that all 66 height/multiplier evaluations or all 472 reported prover statements have independently passed.

---

# 1. CRITICAL / BLOCKING

**No confirmed critical or blocking mathematical error identified in the supplied manuscript.**

The following central consistency checks pass:

- The height-selection function covers the entire stated design-budget interval.
- All three layer partitions have the required total height.
- The four-chain-step WOTS accounting is consistent with the stated bucket multiplicities.
- The signature sizes and SLINCS operation counts agree with their defining formulas.
- Theorem 1 contains exactly nine reduction advantages plus one seed term.
- The distinction between the design budget and the experiment's signing-query bound is maintained.
- Appendix A's signed-gap factor-3 calculation is correct.

This assessment is conditional on the mathematical games and primitive interfaces actually corresponding to their descriptions in the manuscript. The separate question of whether the pinned formal developments establish precisely those statements requires artifact inspection.

---

# 2. MAJOR findings

## M1. Proposition 4.1's 22-height numerical sweep is insufficiently auditable

**Lines:** 762–786  
**Related:** 718–724, 894  
**Severity:** MAJOR — numerical reproducibility.

Proposition 4.1 establishes three quantitative assertions across 22 heights:

| Multiplier | Claimed minimum | Claimed minimizing height |
|---:|---:|---:|
| \(1\times\) | 133.21 bits | 30 |
| \(10\times\) | 112.38 bits | 30 |
| \(100\times\) | 69.65 bits | 31 |

The monotonicity argument at line 774 is mathematically appropriate: for fixed witnesses, both the clipped exponential moment and the tail contribution are nondecreasing under the prefix coupling.

The problem is the subsequent transition from that argument to the concrete numerical theorem.

The proof states that outward-rounded integer enclosures establish the minima, but the manuscript does not supply:

1. The resulting 66 numerical intervals.
2. The complete set of 66 integer witness pairs.
3. A table of the selected \(q_{\max}(H)\), cutoffs, and resulting enclosures.
4. A clearly identified, independently runnable artifact explicitly covering the complete 22-height sweep.

Line 778 identifies `check_fors_bounds.py` as recording the witnesses for the columns of the reference-height table. It then describes how to extend the calculation to the other heights. That is not as strong as demonstrating that the pinned artifact actually performs and validates all 66 computations.

This matters especially because the claimed \(100\times\) minimum is separated from the reference value by only approximately **0.0006 bits**:

\[
69.6481\quad\text{versus}\quad69.6487.
\]

That distinction cannot be established from the rounded table entries.

**Required revision:** Supply a generated supplementary table or machine-readable certificate containing, for every case,

\[
(H,m,q_{\max},q_s,r_0,R,
  \text{lower bit bound},\text{upper bit bound}).
\]

The checker should explicitly assert the three strict inequalities and the identity of each minimizing height. The paper should link to the exact pinned file and command that validate the assertions.

**Status:** The analytic reduction to finitely many computations checks out. The numerical sweep is not independently reproduced.

---

## M2. Apparent systematic one-call discrepancy in the SLH-DSA cached-signing comparison

**Lines:** 995–996, 1006  
**Related:** 356, 951–952  
**Severity:** MAJOR — comparative quantitative accuracy.

The SLH-DSA cached-signing row appears to include one additional primitive invocation beyond what follows from the counting convention described in the footnote.

Under the stated convention, using one call for secret derivation per FORS leaf, one for hashing each FORS leaf, one for each binary merge, one for FORS-root compression, and two message-related calls, the comparison count is

\[
C_{\mathrm{sign}}
=
3+k(3\cdot2^a-1)
+(d-1)C_{\mathrm{top}}
+C_{\mathrm{WOTS,top}}.
\]

Using the manuscript's own KeyGen counts and top-layer signing means:

| Scheme | Reconstructed cached-signing count | Printed count |
|---|---:|---:|
| SLH-128s | \(3+14(12287)+6(287743)+292.9=1,898,771.9\) | 1,898,773 |
| SLH-128f | \(3+33(191)+21(4495)+292.9=100,993.9\) | 100,995 |
| SLH-192s | \(3+17(49151)+6(418815)+425.5=3,348,885.5\) | 3,348,887 |

For the first two entries, rounding the reconstructed values gives **1,898,772** and **100,994**.

The discrepancy is systematic, suggesting a common additional invocation rather than three unrelated transcription errors.

It is possible that the intended accounting includes another operation that the footnote does not identify. If so, the table must name that operation and explain its treatment on both sides of the comparison.

The discrepancy is too small to meaningfully affect the advertised \(7.88\times\) ratio. Nevertheless, a paper emphasizing exact primitive-call counts must account for it.

**Required revision:** Publish the operation-count formulas behind all three SLH-DSA signing entries, including the precise treatment of the top WOTS key, FORS-root compression, and message-related operations. Correct the entries or identify the missing term.

---

## M3. The 133.73-bit SLH-128s NA “floor” requires a precise rounding qualification

**Lines:** 1002–1003, 1006  
**Related:** 986  
**Severity:** MAJOR — strict bound versus rounded estimate.

The comparison-table footnote says:

> SLH-128s holds a 133.73 b worst-user NA FORS floor.

The caption separately describes nearest rounding. Those are not interchangeable statements.

A rounded result of \(133.73\) can represent an underlying value anywhere in approximately

\[
[133.725,133.735).
\]

It does not establish a lower bound of \(133.73\).

This distinction is consequential because the rest of the manuscript is appropriately careful to distinguish strict rational floors from decimal approximations—for example, lines 719–724.

The comparison footnote also supplies no specific NA witnesses or interval certificate for the SLH-128s evaluation, unlike the SLINCS reference-height calculation.

**Required revision:**

- Replace “a 133.73 b ... floor” with “an approximately 133.73-bit ... bound” unless a strict lower enclosure establishes that number.
- Supply the comparison calculation's witnesses, rounding direction, and reproducible numerical enclosure.
- Use the same distinction between rounded values and certified lower bounds for both families.

This is a claim-precision issue, not a finding that the overall comparison ordering is reversed.

---

## M4. The formalization summaries should distinguish the abstract three-role theorem from the packed specialization everywhere

**Lines:** 68–70, 135, 459, 497, 877, 892–894  
**Related:** 1017  
**Severity:** MAJOR — formal-verification scope integrity.

Section 5 makes an important qualification at line 892:

> The abstract capped byte-game theorem separates all three primitive roles; the packed specialization ... instantiates both short-input roles with one unspecified tag-separated function and a second unspecified message hash.

This is a useful and necessary disclosure.

However, the earlier presentation repeatedly places the three-role abstraction and the packed byte-level result alongside each other without consistently repeating that qualification.

There are at least three distinct statements here:

1. An abstract theorem with separately supplied primitive roles.
2. A packed-counter specialization with a shared short-input family.
3. The concrete BLINCS binding using keyed BLAKE3.

These are not identical formal statements.

The abstract and introduction do not explicitly claim that BLAKE3 itself has been verified, which is good. Nevertheless, a reader could reasonably interpret line 135 and the caption at line 459 as saying that the complete packed experiment has already been checked for arbitrary independent short-input implementations.

The pinned theorem signatures need to establish whether that interpretation is warranted.

**Required revision:** Add a sentence immediately adjacent to the main mechanization claim, preferably at both lines 135 and 497:

> The abstract theorem separates the three roles. The packed-counter specialization at the pinned commit uses a single unspecified domain-separated short-input function and a separate unspecified message function; it does not verify a concrete primitive implementation.

If a formal equivalence theorem transfers the packed specialization to arbitrary independent short-input functions, cite it explicitly.

**Assessment:** The trust-boundary section is significantly better qualified than the introductory summary. This looks fixable without changing the mathematical reduction.

---

## M5. Reference-profile byte identity is stronger than the standalone specification provided here

**Lines:** 143, 267–272, 290, 339, 374, 896  
**Severity:** MAJOR — specification and verification boundary.

Line 339 claims that every primitive input, address, and output slice agrees with BLINCS and therefore identical seeds, messages, and coins produce byte-for-byte identical keys and signatures.

The dimensions and arithmetic support compatibility. But several conventions affecting actual byte equality are not completely defined within this manuscript:

- The exact ordering convention for CNS unranking.
- The ordering and endianness of the CNS slices.
- The precise child-order and authentication-path serialization conventions.
- The complete binding-specific interpretation of primitive output slices and flags.
- The exact relation between logical generator coordinates and the concrete primitive interface.

For example, knowing that the bucket capacities accommodate the four bit slices establishes the existence of injective encodings. It does not uniquely determine the encoder's byte-level behavior.

The companion specification may supply all of these details. The issue is that the manuscript presents the byte-identity conclusion as though it follows from the displayed arithmetic alone.

**Required revision:** Make the reference profile explicitly import the relevant normative conventions from the pinned BLINCS specification, or provide a compact normative subsection defining them.

The manuscript should distinguish:

- equality of dimensions;
- equality of mathematical algorithms under specified conventions;
- empirical agreement on test vectors; and
- formally proved equivalence of concrete implementations.

The last of these is not established by the manuscript's mechanization summary.

---

# 3. MINOR findings

## m1. Corollary numbering differs from the review request

**Lines:** 49–53, 603–615, 653–667.

The manuscript declares an independent corollary counter:

```tex
\newtheorem{corollary}{Corollary}
```

Consequently:

- **Corollary 1** is “Conditional classical accounting.”
- **Corollary 2** is “Unforgeability of SLINCS-s.”

The concrete simulator numbers are in Corollary 1 in this version. This is not itself a manuscript error, but reviewers should use the current numbering.

---

## m2. A mathematical type should distinguish the logical PRF from a width-\(\beta\) underlying invocation

**Lines:** 148, 154, 204, 208, 218, 392–396, 549.

The declared logical interface returns 256 bits:

\[
\Pi_{\mathrm{PRF}}:\cdots\to\{0,1\}^{256}.
\]

The subsequent binding description permits an underlying invocation to supply \(\beta\) whole 256-bit blocks.

The prose is understandable, but the distinction would be clearer if the paper used separate notation for the underlying wide-output invocation and the logical block interface. In particular, the logical pair coordinate \(p\) is not generally the physical tweak's group coordinate \(g\).

Line 549's “immediately implies” statement should explicitly refer to the logical interface or state the relevant whole-group interpretation.

Also specify that a usable binding has \(L_{\mathrm{out}}\ge256\); otherwise \(\lfloor L_{\mathrm{out}}/256\rfloor\) could be zero.

**Arithmetic status:** The grouping and ceiling formulas themselves are correct.

---

## m3. “Injective across every supported profile” is ambiguous

**Lines:** 143, 218, 546.

The packing is required to be injective **within each fixed supported profile**, not jointly injective over the disjoint union of all profiles.

For example, the same packed coordinate may occur under two different height selections. The single-profile experiment fixes the profile in advance, so no joint-profile injectivity is needed.

Replace the wording at line 546 with:

> For each supported profile separately, the coordinate packing is injective on its valid coordinate set.

---

## m4. The height-35 limit is specific to the adopted packing

**Lines:** 218, 303, 961.

The displayed field arithmetic establishes

\[
H+19\le54
\]

for the chosen `FORS_NODE` layout.

Accordingly, \(H=35\) is the maximum height **under this fixed layout**. It should not be presented as an inherent mathematical limit of every possible allocation of a 54-bit coordinate field.

---

## m5. The Binomial certificate derivation needs explicit applicability conditions

**Lines:** 731–735.

The certificate argument introduces

\[
m=\left\lfloor
\frac{q_s-r_{\max}}{S_{\mathrm{ch}}}
\right\rfloor
\]

and a geometric tail ratio

\[
\rho=
\frac{q_s}{(r_{\max}+1)(B-1)}.
\]

The proof should explicitly state the conditions under which this particular certificate construction is applied:

\[
S_{\mathrm{ch}}\ge1,\qquad
r_{\max}\le q_s,\qquad
K\ge0,\qquad
\rho<1.
\]

These hold for the listed reference cases. They do not hold automatically for the full \(H\ge1,\ q_s\ge1\) quantification in Theorem 2.

The exact Binomial identity remains valid independently of the certificate construction.

---

## m6. The geometric supporting-line inequality requires integer parameters

**Line:** 778.

The expression

\[
y\le T-R+Rz^{y-T},
\qquad z=1+1/R,
\]

is described as the discrete supporting line.

Because its validity relies on the discrete exponent difference, introduce **integer \(T\)** in the first statement, not only in the following sentence.

This is a minor precision improvement rather than a problem with the stated numerical witnesses.

---

## m7. “Every per-user signing history” should not suggest a pointwise occupancy guarantee

**Lines:** 686–701, 743, 765–774.

The quantity controlled by Equation (2) is an expectation of a maximum over random user arrays. It is not a deterministic upper bound on coverage for every possible realized signing history.

At line 765, replace:

> for every per-user signing history \(q_s\le\cdots\)

with:

> for every integer per-user signing count \(1\le q_s\le\cdots\), under the independent idealized-digest experiment.

The proof already uses the latter interpretation.

---

## m8. The advertised percentages and ratios should consistently say “on average”

**Lines:** 94, 356, 951–952, 995, 1006.

The SLINCS verification counts are fixed for the stated message lengths, whereas the SLH-DSA counts are means.

Line 952 properly says “on average.” Use the same qualification in the introduction and explanatory comparison prose.

Also avoid calling displayed decimal means such as \(257.9\) and \(374.5\) **exact means** unless the underlying rational expectations genuinely equal those terminating decimals.

“Mean, rounded to one decimal place” would be preferable.

---

## m9. The SLINCS-128 100× single-user value requires a rounding clarification

**Lines:** 719, 986, 1002.

The detailed table prints **70.25 bits**, while the comparison table prints **70.2 bits**.

This is not necessarily an error. Both can be correct if the unrounded value lies in

\[
[70.245,70.250).
\]

The manuscript should make explicit that the one-decimal table rounds the original enclosure rather than the previously rounded two-decimal display.

This is particularly important because the caption specifies half-up rounding.

**Status:** Potential double-rounding confusion, not a confirmed numerical inconsistency.

---

## m10. The exact structural-count table mixes a count with a derived probability diagnostic

**Line:** 632.

The row labeled

\[
C_{\mathrm{all}}\quad(U=1)
\]

contains setup-count exponents, while its notes column introduces

\[
12\omega C_{\mathrm{all}}/2^N.
\]

These are different quantities with different units.

Split the row or move the derived expression into a separate note with an explicit explanation that the displayed cells give \(C_{\mathrm{all}}\), not that derived quantity.

---

## m11. The cache-size accounting needs a representation convention

**Lines:** 276, 285–287, 310, 642.

A binary tree of height 14 has:

- \(2^{14}\) leaves;
- \(2^{14}-1\) internal nodes;
- \(2^{15}-1\) total nodes.

At \(n=16\), storing exactly the nodes gives

\[
(2^{15}-1)16=524,272\text{ bytes},
\]

rather than exactly 524,288 bytes.

Likewise, the internal-node cache contains 262,128 bytes of node data rather than exactly 262,144 bytes.

The stated 512 KiB and 256 KiB are correct for rounded capacities or a power-of-two heap allocation with an unused entry. The sibling cases have the analogous distinction.

State whether these are allocated capacities or rounded node-storage requirements. Define “embedded” as well.

---

## m12. Several notation collisions make the proof harder to audit

**Lines:** 35–46, 164–178, 446–455, 574–580, 685–701, 747–778, 877.

The most significant overloads are:

| Symbol | Uses |
|---|---|
| \(t\) | Packed tweak counter; computational time; hybrid index |
| \(G\) | Good-seed event; weight of good seeds; game notation \(G_i\) |
| \(R\) | Signature salt; integer exponential-moment witness |
| \(M\) | Message; clipped exponential moment |
| \(T\) | Resource bound; supporting-line threshold; total formal weight |
| \(m\) | Output truncation; certificate chunk exponent; multiplier; seed multiplicity |
| \(p_{\mathrm{fors}}\), \(p_{\mathrm{FORS}}\) | Number of targets versus coverage probability |
| \(u\) | User index; horizontal Merkle-node index |

None necessarily invalidates an equation, but the lowercase/uppercase FORS distinction is particularly error-prone because one denotes a potentially enormous integer and the other a probability.

I recommend reserving \(\tau\) for tweaks and using separate count and probability prefixes.

---

## m13. The conclusion overgeneralizes the root-preserving alteration statement

**Lines:** 84, 426–442, 563–569, 1013.

Line 1013 states that *any root-preserving alteration* yields a single-block honest-target collision.

The extraction lemmas establish this for the relevant altered folding vectors and Merkle leaf/path pairs. The complete signature argument additionally uses the WOTS antichain, chain-suffix dichotomy, and FORS cases.

The conclusion should retain the narrower premise:

> Any alteration of a folding input vector or authenticated leaf/path pair that preserves its corresponding root yields a single-block honest-target collision.

This avoids suggesting that the collision lemma alone exhausts all signature-level cases.

---

## m14. The assertion about all 32 checked results needs slightly more precise grammar

**Lines:** 70, 135, 791, 795, 818, 833–866.

M1–M32 are **32 indexed result families**, not literally 32 individual prover declarations. Their coverage also spans multiple topics, including:

- reference-profile reductions;
- sibling folding and arithmetic;
- probabilistic inequalities;
- Appendix A's comparative algebra.

The wording at line 70 could be interpreted as saying all 32 results exclusively concern the reference profile.

Suggested replacement:

> The two formal developments cover 32 indexed result families, including the reference-profile adaptive byte-level reduction, multinomial negative association, and single-user FORS occupancy certificates.

---

# 4. Independent profile and arithmetic audit

## 4.1 Height-selection rule

**Lines:** 296–307.

The rule is

\[
q_{\max}(H)=
\begin{cases}
\lfloor10^{3(H-6)/8}\rfloor,&14\le H\le30,\\
10^9 2^{H-30},&30<H\le35.
\end{cases}
\]

It is strictly increasing over the permitted integer heights.

The anchor evaluations check:

\[
\begin{aligned}
q_{\max}(14)&=10^3,\\
q_{\max}(22)&=10^6,\\
q_{\max}(30)&=10^9,\\
q_{\max}(35)&=32\cdot10^9.
\end{aligned}
\]

For integer \(\hat q\), the proposed test

\[
\hat q^8\le10^{3(H-6)}
\]

is equivalent to membership under the first branch, including its floor.

### Boundary cases

| \(\hat q\) | Selected \(H\) | \(d\) | Heights | Assessment |
|---:|---:|---:|---|---|
| 1 | 14 | 1 | [14] | Pass |
| 1,000 | 14 | 1 | [14] | Pass |
| 1,001 | 15 | 2 | [1,14] | Pass |
| 2,000 | 15 | 2 | [1,14] | Pass |
| \(10^6\) | 22 | 2 | [8,14] | Pass |
| \(10^6+1\) | 23 | 3 | [1,8,14] | Pass |
| \(10^8\) | 28 | 3 | [6,8,14] | Pass |
| \(10^9\) | 30 | 3 | [8,8,14] | Pass |
| \(10^9+1\) | 31 | 3 | [9,8,14] | Pass |
| \(3.2\times10^{10}\) | 35 | 3 | [13,8,14] | Pass |

All partitions sum to \(H\), and no admitted layer has height zero.

The first layer's largest possible height is 13 in the three-layer family. The top layer always has height 14.

The mean slot loads stated at line 303 also check:

\[
10^9/2^{30}\approx0.931323,
\]

\[
10^6/2^{22}\approx0.238419.
\]

---

## 4.2 Signature sizes and verification counts

**Lines:** 267–272, 310–313.

The general signature size is

\[
|\sigma|=32+n\bigl(k(1+a)+dL+H\bigr).
\]

For the 128-bit family:

\[
|\sigma|=32+16(192+64d+H).
\]

The general verification count is

\[
C_{\mathrm{ver}}
=3+k(1+a)+q_F+d(S+q_W)+H.
\]

At \(N=128\), this gives

\[
3+192+5+d(89+21)+H
=200+110d+H.
\]

Both formulas agree with the seven profile-table rows.

### Complete representative-profile table check

**Lines:** 326–332.

| \(H\) | Signature bytes | Verify | Sign \(\beta=1\) | Sign \(\beta=4\) | Result |
|---:|---:|---:|---:|---:|---|
| 14 | 4,352 | 324 | 82,114 | 69,802 | Pass |
| 15 | 5,392 | 435 | 82,733 | 70,373 | Pass |
| 22 | 5,504 | 442 | 161,473 | 143,017 | Pass |
| 28 | 6,624 | 558 | 181,312 | 161,320 | Pass |
| 30 | 6,656 | 560 | 240,832 | 216,232 | Pass |
| 31 | 6,672 | 561 | 320,192 | 289,448 | Pass |
| 35 | 6,736 | 565 | 2,700,992 | 2,485,928 | Pass |

The discontinuities at \(H=14\to15\) and \(H=22\to23\) both add

\[
16(64+1)=1,040\text{ bytes}
\]

and

\[
110+1=111
\]

verification calls.

Thus the statement that signature length is strictly increasing in \(H\) at fixed \(N=128\) is correct. It identifies the geometry, not the original numerical value of \(\hat q\), because multiple budgets select the same height.

---

## 4.3 Generator width and unused blocks

**Lines:** 154, 218, 310–313, 455, 549.

The relevant counts are

\[
c_\beta=\left\lceil\frac{32}{\beta}\right\rceil,
\qquad
f_\beta=\left\lceil\frac{1024}{\beta}\right\rceil.
\]

These must be evaluated **per Winternitz key** and **per FORS tree**, respectively.

The manuscript correctly avoids grouping across separate keys or trees.

For a groupable sequence of \(A\) logical blocks, the number of unused blocks is

\[
u_A=\beta\left\lceil A/\beta\right\rceil-A,
\qquad 0\le u_A<\beta.
\]

Representative non-divisibility checks:

| \(\beta\) | FORS calls/tree | Unused FORS blocks | WOTS calls/key | Unused WOTS blocks |
|---:|---:|---:|---:|---:|
| 1 | 1,024 | 0 | 32 | 0 |
| 3 | 342 | 2 | 11 | 1 |
| 4 | 256 | 0 | 8 | 0 |
| 5 | 205 | 1 | 7 | 3 |
| 32 | 32 | 0 | 1 | 0 |
| 33 | 32 | 32 | 1 | 1 |
| 1,024 | 1 | 0 | 1 | 992 |
| 1,025 | 1 | 1 | 1 | 993 |

All are consistent with the stated ceiling formulas.

The total full-vector physical invocation count is correctly given by

\[
1+16Bf_\beta+N_Wc_\beta.
\]

The logical generator length remains unchanged by \(\beta\).

**Finding:** No divisibility or tail-block arithmetic error.

---

## 4.4 Key generation and cached signing

**Lines:** 310–313.

The subtree count simplifies to

\[
K_\beta(h)=2^h(c_\beta+278)-1.
\]

At the top layer,

\[
K_1(14)=2^{14}(310)-1=5,079,039,
\]

\[
K_4(14)=2^{14}(286)-1=4,685,823.
\]

For the reference profile, the signing count at \(\beta=1\) is

\[
6+16(1024+4095)+5
+2(256\cdot310-1)+32+167
=240,832.
\]

At \(\beta=4\),

\[
6+16(256+4095)+5
+2(256\cdot286-1)+8+167
=216,232.
\]

For \(H=14\), the lower-layer summation is empty, as required. There is no phantom layer or negative index.

**Finding:** Correct.

---

## 4.5 SLINCS-128, SLINCS-144, and SLINCS-160

**Lines:** 267–290.

I obtain the following independent reconstruction:

| Quantity | 128 | 144 | 160 |
|---|---:|---:|---:|
| Node bytes | 16 | 18 | 20 |
| WOTS chains \(L\) | 64 | 72 | 81 |
| Verifier steps \(S\) | 89 | 99 | 105 |
| Signer steps \(4L-S\) | 167 | 189 | 219 |
| FORS folding calls | 5 | 9 | 9 |
| WOTS folding calls | 21 | 36 | 40 |
| Signature bytes | 6,656 | 8,348 | 10,172 |
| Verifying-key bytes | 48 | 50 | 52 |
| Verification calls | 560 | 663 | 711 |
| Cached signing calls | 240,832 | 314,112 | 449,831 |
| KeyGen calls | 5,079,039 | 6,504,447 | 7,307,263 |

All agree with lines 285–287.

The bucket multiplicities satisfy:

\[
23+14+12+9+6=64,
\]

\[
14+2(12)+3(9)+4(6)=89,
\]

and analogously give 72/99 and 81/105 for the siblings.

The respective slice widths sum to 128, 144, and 160.

The folding sequences are consistent:

- \(16\to4\to1\): \(4+1=5\).
- \(64\to16\to4\to1\): \(16+4+1=21\).
- \(18\to6\to2\to1\): \(6+2+1=9\).
- \(72\to24\to8\to3\to1\): \(24+8+3+1=36\).
- \(81\to27\to9\to3\to1\): \(27+9+3+1=40\).

The ternary input lengths of 54 and 60 bytes stay within the 64-byte interface.

The digest allocations also fit:

| Profile | Largest required \(ka+H\) |
|---|---:|
| 128 | \(176+35=211\) |
| 144 | \(198+30=228\) |
| 160 | \(216+30=246\) |

The reference 128-bit slot occupies bits 176 through 205 inclusive, exactly 30 bits.

---

## 4.6 Counter-width audit

**Lines:** 201–218.

The fixed-width coordinate layout is consistent with the declared ranges.

For \(N=128\):

- FORS tree number: 4 bits.
- FORS leaf: 11 bits.
- FORS pair: 10 bits.
- WOTS pair: 5 bits.
- WOTS chain: 6 bits.
- WOTS step: 2 bits.
- Layer: at most 2 bits.
- Hypertree leaf: at most 14 bits.
- Subtree number: at most 22 bits.

The largest packed-field expression is

\[
H+4+4+11=H+19,
\]

which reaches exactly 54 at \(H=35\).

The sibling profile bound

\[
30+5+4+12=51
\]

also checks.

The widened generator mapping never increases the number of bits needed for the pair/group field.

**Finding:** No confirmed coordinate overflow or off-by-one error.

---

# 5. Structural counts and quantitative theorem accounting

## 5.1 Full-tree structural counts

**Lines:** 446–455.

The correct number of Winternitz keys is

\[
N_W=\sum_{\ell=0}^{d-1}
2^{H-\sum_{i<\ell}h_i}.
\]

At the reference geometry,

\[
N_W=2^{30}+2^{22}+2^{14}
=1,077,952,512.
\]

The hypertree merge count telescopes to

\[
N_{\mathrm{HT}}=2^H-1
=1,073,741,823.
\]

Both printed integers are correct.

Substituting \(B=2^{30}\) and the above \(N_W\) into the structural formulas yields:

| Profile | Exact \(C_{\mathrm{all}}\) | \(\log_2 C_{\mathrm{all}}\), rounded |
|---|---:|---:|
| 128 | 88,283,280,130,048 | 46.33 |
| 144 | 119,165,535,059,968 | 46.76 |
| 160 | 237,965,610,532,864 | 47.76 |

The corresponding scaled exponents at \(U=10^{15}\) agree with 96.16, 96.59, and 97.59.

For \(N=128\), the decomposition additionally gives

\[
q_{\mathrm{sk}}=17,626,680,524,801,
\]

\[
C_{\mathrm{pub}}=70,656,599,605,247.
\]

Their sum equals the independently calculated \(C_{\mathrm{all}}\).

The cancellation of the generator's final \(+1\) against the hypertree merge count's \(-1\) is accounted for correctly.

---

## 5.2 Theorem 1: term count and algebra

**Lines:** 482–497, 542–600.

The nine terms are:

| Reduction | Primitive game | Multiplicity |
|---|---|---:|
| \(\mathcal B_1\) | \(\mathrm{PRG}_S\) | 1 |
| \(\mathcal B_2\) | \(\mathrm{PRF}_{\mathrm{msg}}\) | 1 |
| \(\mathcal B_3\) | SM-TCR | 1 |
| \(\mathcal B_{4,t}\) | SM-UD | 3 |
| \(\mathcal B_5\) | ITSR | 1 |
| \(\mathcal B_6\) | SM-oPRE | 1 |
| \(\mathcal B_7\) | SM-PRE | 1 |
| **Total** | | **9** |

The extra seed term is separate.

The structural budgets match the displayed full-tree counts:

\[
\begin{aligned}
p_{\mathrm{tcr}}&=UC_{\mathrm{pub}},\\
p_{\mathrm{fors}}&=UBk2^a,\\
p_{\mathrm{wots}}=p_{\mathrm{ud}}&=UN_WL,\\
q_{\mathrm{open}}&=kQ_s.
\end{aligned}
\]

The pair and triple seed expressions are consistent with the multiplicity conventions:

\[
\varepsilon_{\mathrm{seed}}(U,1)
=\binom U2 2^{-256},
\]

\[
\varepsilon_{\mathrm{seed}}(U,2)
=\binom U3 2^{-512}.
\]

At \(U=10^{15}\), these round to exponents approximately \(-157.34\) and \(-365.10\).

The special cases \(U=1\) and \(U=2\) behave properly: impossible pair/triple events receive zero combinatorial count where appropriate.

### Conditioning

Lines 556–561 correctly distinguish the original public-seed law from the conditional good-seed law.

The displayed inequality

\[
\Pr[W_{2^-}]
\le
\varepsilon_{\mathrm{seed}}+\Pr[G]\Pr_G[W_2]
\le
\varepsilon_{\mathrm{seed}}+\Pr_G[W_2]
\]

does not equate abort and conditioning.

### Over-budget signing

The quantifiers at lines 382–390 and 482–495 correctly permit an experiment with \(q_s\gg\hat q\) while holding the profile fixed.

This means the reduction remains a mathematical probability inequality. It does **not** mean the resulting quantitative guarantee remains equally informative, or that Proposition 4.1 supplies a fresh-digest floor outside its stated ranges.

The distinction is handled correctly overall.

---

## 5.3 Conditional classical accounting

**Lines:** 603–615, 627–637.

The reduction has six terms subject to the first conditional slope hypothesis:

\[
1+3+1+1=6.
\]

Substitution gives

\[
\varepsilon_{\mathrm{seed}}
+\frac{6c\omega T}{2^N}
+\frac{2c_{\mathrm{prf}}UT}{2^{256}}
+\operatorname{Adv}^{\mathrm{ITSR}}.
\]

For \(T\le2t_{\mathcal A}\), the coefficient becomes \(12c\omega\).

The stated logarithmic coefficients check:

\[
\log_2 12\approx3.58496,
\qquad
\log_2 24\approx4.58496.
\]

The reference setup diagnostics also agree with the structural counts:

| Profile | Printed setup diagnostic | Arithmetic |
|---|---:|---|
| 128 | \(2^{-29.26}\) | Pass |
| 144 | \(2^{-44.83}\) | Pass |
| 160 | \(2^{-58.83}\) | Pass |

At \(U=1,N=128\), the corresponding exponents \(-79.09\) and \(-78.09\) are consistent with the printed \(C_{\mathrm{all}}\).

The manuscript deserves credit for explicitly identifying these as **conditional simulator-overhead diagnostics**, not unconditional consequences of the main theorem.

---

# 6. FORS probability analysis

## 6.1 Theorem 2: single-user expression

**Lines:** 677–685, 728–735.

The displayed Binomial expectation is mathematically consistent with the specified complete independent array.

For a fixed slot and \(r\) hits, the per-coordinate coverage probability is

\[
1-(1-2^{-a})^r.
\]

Independence of the \(k\) selections conditional on the hit count gives its \(k\)-th power. Averaging over the Binomial distribution gives the displayed formula.

The \(r=0\) term vanishes for positive \(k\).

The boundary \(q_s=1\) is also consistent with the expression.

The certificate construction is a separate upper-bound computation, not an exact evaluation of the entire finite sum. The manuscript generally maintains that distinction.

---

## 6.2 Worst-user negative association

**Lines:** 686–701, 737–744.

The proof has the correct structure:

1. Bound the number of distinct opened leaves by occupancy.
2. Clip the increasing occupancy function.
3. Bound the discarded part separately.
4. Apply negative association to products of nonnegative increasing tests.
5. Apply the log-sum-exp inequality and Jensen's inequality.

The normalization by \(2^H\) is correctly present in the logarithmic term.

The tail term carries a factor \(U\), not an additional factor \(U2^H\), because the averaging over slots cancels the slot count.

The negative-association argument for a single throw and closure under sums of independent vectors is sufficiently explained at the manuscript level.

The formalization index correctly distinguishes the Lean geometric formulation from the HOL real-logarithmic formulation.

---

## 6.3 Adaptive ideal-hash coupling

**Lines:** 747–760.

The manuscript explicitly separates the following quantities:

- independent complete signing arrays;
- adaptive requests to the signing-digest oracle;
- direct classical evaluations;
- a possibly unqueried final output;
- repeated signing-digest inputs;
- conditional public-seed multiplicities.

The main presentation advantage is that the paper does not simply identify a fresh-digest occupancy probability with adaptive ITSR advantage.

For formal-scope purposes, the important statement is at line 894: the adaptive ideal-hash coupling is **proved on paper**, not claimed as a checked result of M28.

That qualification should remain prominent wherever Equation (3) is used.

---

## 6.4 Numerical FORS tables

**Lines:** 627–630, 704, 718–724, 765–786, 1002–1003.

The following are the reported single-user values:

| Profile | \(10^9\) | \(10^{10}\) | \(10^{11}\) |
|---|---:|---:|---:|
| 128 | 143.45 | 114.01 | 70.25 |
| 144 | 159.50 | 127.27 | 78.81 |
| 160 | 177.48 | 145.21 | 96.47 |

And the reported worst-user values:

| Profile | \(10^9\) | \(10^{10}\) | \(10^{11}\) |
|---|---:|---:|---:|
| 128 | 133.21 | 112.38 | 69.65 |
| 144 | 146.14 | 123.27 | 78.13 |
| 160 | 164.14 | 141.27 | 96.13 |

These tables are internally consistent with the corresponding entries elsewhere in the manuscript, subject to the rounding qualifications above.

The strict certificate quoted at line 724,

\[
p<\frac{6376}{10000\cdot2^{69}},
\]

corresponds to

\[
-\log_2p>
69-\log_2(0.6376)>69.649.
\]

It therefore supports the weaker abstract statement of \(>69.64\) bits.

**Important limitation:** I have not independently recomputed all 18 displayed decimal evaluations or the 66 Proposition 4.1 enclosures. Those remain outstanding numerical verification obligations.

---

# 7. Formal-verification scope audit

## 7.1 What the manuscript claims is mechanized

**Lines:** 791–818, 833–866, 876–896.

The most defensible reading of Section 5 is:

| Claim | Lean 4 | HOL Light | Assessment of manuscript wording |
|---|---|---|---|
| Reference \(N=128,H=30,\beta=1\) byte-level reduction | Claimed | Claimed | Explicit |
| Canonical 48-byte VK, 6,656-byte signature | Claimed | Claimed | Explicit |
| Concrete four-slice CNS | Claimed | Claimed | Explicit |
| Adaptive classical strategies | Claimed | Claimed | Different representations disclosed |
| Conditional seed-cap accounting | Claimed | Claimed | Explicit |
| Blind target registration | Claimed | Claimed | Different constructions disclosed |
| Indexed preimage targets | Claimed | Claimed | Explicit |
| Multinomial negative association | Claimed | Claimed | Explicit |
| Worst-user bound | Geometric version | Real-log-MGF version | Correctly distinguished |
| Six reference-height rational certificates | Claimed | Claimed | Explicit |
| Sibling folding extraction | Claimed | Claimed | Limited scope disclosed |
| Sibling structural counts | Claimed | Claimed | Limited scope disclosed |
| Appendix A algebra | Claimed | Claimed | Fiber-count premise disclosed |

This is a scope audit of the manuscript's assertions, **not independent confirmation of source-level theorem signatures**.

---

## 7.2 What is expressly paper-only

**Lines:** 497, 702, 892–896.

The following are appropriately identified as outside the complete dual-prover development:

| Item | Manuscript scope |
|---|---|
| \(H\ne30\) full reductions | Paper |
| \(\beta>1\) full reductions | Paper |
| \(N=144,160\) full reductions | Paper |
| SLINCS-s | Paper |
| Proposition 4.1, all 22 heights | Paper |
| Adaptive idealized ITSR coupling | Paper |
| Decimal enclosures | External numerical calculation |
| Efficient runtime and memoization | Paper |
| Quantum applicability argument | Paper |
| Concrete primitive security | Outside the formal theorem |
| Imperative implementation correctness | Separate work |

**Positive finding:** I did not find an explicit assertion in Section 5 that the entire non-reference family, adaptive idealized ITSR analysis, or concrete BLAKE3 implementation is machine-verified.

The main remaining ambiguity is the packed-specialization issue in M4.

---

## 7.3 Audit-count arithmetic

**Lines:** 805–818.

The Lean counts sum correctly:

\[
29+18+12+52+39+9+13+10+11+8+20=221.
\]

The HOL counts also sum correctly:

\[
25+20+12+47+38+10+19+11+11+14+44=251.
\]

There are 32 indexed result identifiers, M1 through M32.

The listed module groupings are consistent with the stated 28 proof files, treating the additional audit driver separately.

However, the stronger assertions concerning axiom dependencies, empty hypothesis lists, absence of evaluation shortcuts, and actual replay success require examination of the pinned artifacts.

---

# 8. Logical-completeness audit

The following table separates routine omitted derivations from matters needing stronger documentation.

| Lines | Omitted or abbreviated step | Assessment |
|---|---|---|
| 267–268 | Folding-call counts | Routine; checked |
| 290 | CNS capacities and inverse ranking | Routine finite arithmetic; encoding convention needs clarification |
| 303 | Integer interpolation test | Routine; correct |
| 310–313 | Signing-cost decomposition | Routine; checked |
| 339 | Byte-for-byte BLINCS identity | Requires explicit normative conventions; M5 |
| 372–374 | SLINCS-s agreement under function equality | Routine mathematical substitution |
| 426–433 | Folding/Merkle descent lemma | Standard finite-tree induction; adequate at paper level |
| 435–442 | Constant-sum antichain and suffix dichotomy | Routine finite-vector and chain arguments |
| 446–455 | Telescoping and target counts | Routine; checked |
| 502 | Strong freshness implies ordinary EUF freshness | Immediate and correct |
| 546 | Profile-generic coordinate injectivity | Routine once valid coordinate ranges are fixed |
| 549 | Ordinary PRF implication | Clarify logical versus physical interface |
| 551 | Cached random-function sampling | Standard finite sampling equivalence |
| 556–561 | Conditioning | Correct elementary probability manipulation |
| 571 | Bottom-up unique-position induction | Adequately described |
| 574–580 | Grid resampling | Substantive argument supplied; not merely asserted analogous |
| 585–600 | Extension of descent to arbitrary layer count | Routine finite induction given the displayed structural lemmas |
| 610–613 | Conditional slope substitution | Correct arithmetic |
| 642–644 | Runtime of memoized implementation versus formal registration | Paper engineering argument, not a kernel result |
| 649 | Quantum applicability | Correctly identified as a separate paper claim |
| 655–667 | SLINCS-s substitutions | Routine at stated message-space restriction |
| 729 | Exact Binomial conditional expectation | Routine; correct |
| 731–735 | Certificate inequality and geometric tail | Add explicit applicability conditions |
| 743 | Multinomial negative association | Adequate argument given |
| 754–758 | Adaptive-versus-complete-array relationship | Substantive paper argument; not a mechanized coverage theorem |
| 774–786 | All 66 numerical enclosures | Not routine as an audit matter; M1 |
| 877 | Lean denominator clearing | Requires inspecting actual theorem and normalization definitions |
| 881 | HOL early-halt padding | Plausible under the stated finite-alphabet and legal-budget assumptions |
| 896 | C/Python empirical conformance | External evidence, not kernel verification |
| 959 | Poisson generating-function numerical evaluation | Missing numerical evaluation details |
| 1045 | Fiber-count inequality | Correct elementary counting argument |

The manuscript does not rely heavily on unexplained “analogous” language. Its more important omitted obligations arise at the boundary between a mathematical formula and an asserted completed external computation.

---

# 9. Comparison tables and figures

## 9.1 Signature-byte decomposition

**Lines:** 99–117, 961.

The comparison between SLH-128s and SLINCS-128 is arithmetically correct:

| Component | SLH-128s | SLINCS-128 | Saving |
|---|---:|---:|---:|
| WOTS | 3,920 | 3,072 | 848 |
| Authentication paths | 1,008 | 480 | 528 |
| FORS and salt | 2,928 | 3,104 | −176 |
| **Total** | **7,856** | **6,656** | **1,200** |

\[
848+528-176=1,200.
\]

The relative reduction is approximately

\[
1,200/7,856=15.275\%,
\]

which correctly rounds to 15.3%.

---

## 9.2 Verification ratios and figure coordinates

**Lines:** 910–952, 994–1006.

The advertised ratios follow from the displayed operation counts:

\[
2123.9/560\approx3.79,
\]

\[
6197.7/560\approx11.1,
\]

\[
3060.2/711\approx4.30.
\]

The comparison between SLH-192s and SLINCS-160 signature lengths also checks:

\[
16224/10172\approx1.595,
\]

which rounds to 1.59 at the manuscript's precision using the underlying ratio.

The plotted full-tree setup coordinates use the stated transformation

\[
x=0.1(\text{exponent}-90),
\]

giving 4.023, 0.759, and 0.616 for the three labeled exponents. The plotted coordinates are consistent.

---

## 9.3 Internal input lengths

**Lines:** 80–82, 345, 998, 1006.

The SLH-128s length calculation is consistent:

\[
35\cdot16+22=582\text{ bytes}.
\]

The SHA-256 padding requirement brings that to ten 64-byte blocks after the seed block.

For the larger SHA-2 cases:

\[
51\cdot24+22=1,246,
\]

\[
67\cdot32+22=2,166.
\]

Including the SHA-512 padding convention gives ten and eighteen 128-byte blocks respectively.

The manuscript correctly distinguishes SLINCS data-block counts from padded SHA-2 compression-block counts in the comparison footnote.

These should not be interpreted as equivalent cycle counts or timings.

---

## 9.4 Chain-loss generating-function footnote

**Lines:** 959, 999.

The footnote states a limiting random-map model, not a theorem about the concrete primitive. That qualification is appropriate.

The numerical row is presented as an estimate, but the manuscript does not provide the numerical summation convention, truncation method, or residual-error bound for the displayed 2.03- and 3.64-bit values.

For reproducibility, these numbers should be accompanied by the evaluation artifact and its numerical precision statement. They should remain clearly separated from the formal reduction's three versus fourteen hybrid-transition counts.

**Status:** Model interpretation reviewed; the two numerical estimates were not independently reproduced in this audit.

---

# 10. Appendix A — factor-3 bridge

**Lines:** 1025–1046.

The algebra is correct.

Write

\[
a=\Pr[W_2],\qquad
b=\Pr[W_2^{=}],\qquad
c=\Pr[W_3].
\]

The events partition the successful preimage event:

\[
\Pr[W_1]=a+b+c.
\]

The exact identity at line 1034 gives the signed gap

\[
\Delta=
\Pr[D_A=\mathrm{SP}]-\Pr[\mathrm{SP}=1]
=c-b.
\]

Therefore

\[
\Pr[W_1]=a+2b+\Delta.
\]

The fiber-count argument proves \(b\le a\), hence

\[
\Pr[W_1]\le3a+\Delta.
\]

For the four-element example,

\[
a=\frac14,\qquad
b=\frac14,\qquad
c=0,\qquad
\Delta=-\frac14.
\]

Thus

\[
\frac12
=3\left(\frac14\right)-\frac14,
\]

while the factor-2 expression is

\[
2\left(\frac14\right)-\frac14
=\frac14<\frac12.
\]

The example correctly establishes the stated signed-gap sharpness.

The qualification at line 1045 that this does **not** establish optimality for the positive-part formulation is essential and correctly retained.

The mechanization annotation at line 1039 also properly identifies the fiber-count inequality as an explicit premise of the mechanized algebra, discharged separately in the paper.

**Minor technical suggestion:** State that \(\Omega\) is finite and nonempty, since the uniform sampling notation otherwise lacks a distribution in the empty-set case.

---

# 11. Verification checklist for the next revision

## Required before acceptance

- [ ] **Publish a complete 66-case certificate** for Proposition 4.1.
- [ ] Include explicit interval evidence distinguishing the \(H=30\) and \(H=31\) minima at \(100\times\).
- [ ] Reconcile the apparent additional invocation in all three SLH-DSA cached-signing entries.
- [ ] Supply the numerical witnesses and precise rounding interpretation for the SLH-128s NA comparison.
- [ ] Clarify the distinction between the abstract three-role theorem and its packed specialization.
- [ ] Pin the exact conventions needed for the reference-profile byte-identity claim.
- [ ] Independently replay `sh lean/check_suite.sh all` at the pinned commit.
- [ ] Inspect the actual M27 packed theorem signatures and the M25–M32 bridge obligations, rather than relying on declaration names.
- [ ] Confirm the stated 221 Lean and 251 HOL audit results against generated logs.

## Mathematical and numerical cleanup

- [ ] Add the certificate-construction preconditions at lines 731–735.
- [ ] State the integer requirement on the supporting-line threshold.
- [ ] Distinguish signing counts from realized signing histories in Proposition 4.1.
- [ ] Clarify allocation capacity versus actual node-storage bytes.
- [ ] Standardize the notation for logical and physical generator invocations.
- [ ] Remove the principal notation collisions.
- [ ] Explain the 70.25 versus 70.2 rounding convention.
- [ ] Publish the numerical evaluation details for the chain-loss comparison.
- [ ] Qualify every mean-versus-fixed comparison consistently.
- [ ] Narrow the conclusion's root-preserving-alteration statement to the proven extraction premises.

---

# Overall verdict

## **MAJOR REVISION**

The paper's core parameter arithmetic is considerably stronger than its presentation of the external numerical evidence.

The height rule, layer allocation, reference and sibling signature dimensions, verification counts, cached SLINCS signing counts, generator ceilings, structural tree counts, theorem-term accounting, conditional accounting arithmetic, and Appendix A algebra are mutually consistent in the checks performed here.

The formal-verification scope is also substantially disciplined, particularly in Section 5. The manuscript explicitly acknowledges that non-reference heights, wider generator bindings, complete sibling reductions, SLINCS-s, adaptive idealized ITSR coupling, and decimal sweeps are outside the full dual-prover result.

The outstanding issues are principally **scientific auditability and exact claim boundaries**. A manuscript making unusually precise quantitative and formal-verification claims should make it possible to independently establish every reported numerical enclosure, every comparative-count convention, and the exact relationship between its packed theorem and its advertised family.

I would support reconsideration after those revisions and independent artifact replay. I do not see grounds in the supplied manuscript alone for outright rejection.
