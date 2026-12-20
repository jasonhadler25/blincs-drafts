Round-2 audit of the five patches against `baseline.tex`:

---

### PR #2 (`pr-02-proof-and-scope-precisions.patch`): **Minor Fix**
All Round-1 issues are fixed:
- Definition 1's rejection-sampling bound $1/\Pr[G] \le 1/(1-\varepsilon_{\mathrm{seed}})$, expected $O(U)$ RAM setup, lazy oracle answering, and the 4-search / 5-distinguishing / 7-capped counts all match Table 4 and Theorem 1.
- Lemma 1(2)'s clarification $h_{\mathrm{addr}} = h'+1 \in [1,h]$ matches Table 2's 1-indexed Merkle heights.
- Remark 2's switch from `[M13]` to `[M12]` accurately points to the hybrid-tree formalization.

**One remaining slip:** Theorem 1's new space sentence writes `O(U C_{\mathrm{top}}+C_{\mathrm{sign}}+Q_s+L_M+1)` for lazy $\mathcal{B}_1, \mathcal{B}_2$, but $C_{\mathrm{sign}}$ is neither in Table 1 nor defined before Remark 2 (where it is only given as a three-element set for the reference profiles). Worse, the sentence explicitly says "for fixed profiles", under which $C_{\mathrm{sign}} = O(1)$ is already absorbed by $+1$. Drop $C_{\mathrm{sign}}$ from that `O(...)` expression (or define it beforehand).

---

### PR #3 (`pr-03-quantum-cost-framing.patch`): **Accept**
The misattributed citations and slogans are gone, and the quantitative framing is now honest:
- Zalka (1999)'s parallel depth-bounded bound $O(P_q D_{\max}^2 / 2^N)$ forcing work $\Omega(2^N / D_{\max})$ for $D_{\max} \le 2^{N/2}$ is stated accurately, including the explicit admission that $D_{\max} = 2^{64}$ gives $2^{64}$ queries at $N=128$.
- Wiener (2004) is cited cleanly and honestly noted to penalize high-memory proof simulators as well as attackers.
- Item 2 cleanly scopes Section 4 as classical-only and states the $100\times$-overuse heuristic Grover cost ($\approx 2^{35}$, below every NIST `MAXDEPTH`).

*Optional 3-word polish:* insert "at $N=128$" before "roughly $2^{72}$ at $10^9$ signatures and $2^{35}$ at $100\times$ overuse" so the numbers aren't read as applying to $N \in \{144, 160\}$.

---

### PR #4 (`pr-04-parameter-and-spec-fixes.patch`): **Accept**
Every hunk checks out:
- Hidden-state output width is cleanly delegated to Requirement P6(b) of `blincs_spec` ($\ge N$ concealed bits for folded/truncated single-block compression; $\ge 2N$ capacity for iterated sponges), and Keccak-$f[1600]$'s 512-bit capacity $\ge 256$ at $N=128$ with $\beta = \lfloor 1088/256 \rfloor = 4$ is consistent.
- Table 2's 22-bit $\mathrm{tree}_0$ field (`bits [43:22]` in `WOTS_CH`, and likewise in `0x8`/`0xA`/`0xB`) indeed forces $H - h_0 \le 22$, hence $h_0 \ge 13$ at $H=35$, fixing $[13,8,14]$.
- Table 3's Top Cache arithmetic is exact: internal cache omits height-0 leaves ($+309 = 32+256+21$ calls for one sibling leaf); embedded cache (heights $5..14$, 16 KiB) rebuilds a height-5 subtree ($31 \cdot 309 + (89+21) + 31 = 9{,}720$ net calls).
- FIPS 205 `PK.root` contrast is accurate, and the $-1$ fix to cached SLH-DSA Sign calls leaves the $7.88\times$ ratio in Section 2.2 intact ($1{,}898{,}772 / 240{,}832 = 7.884$).

---

### PR #6 (`pr-06-appendix-a-mu-dspr-corollary.patch`): **Accept**
This is mathematically tight and properly framed:
- Remark 4's positive-gap counterexample ($f(1)=0$, $f(x)=x$ else on $\{0,1,2,3\}$, $A(y)=y$) checks out: $\Pr[W_1]=1$, $\Pr[x^*=x]=3/4$, $\Pr[W_2]=1/4$, $\Pr[D_A=\mathrm{SP}]=3/4$, $\Pr[\mathrm{SP}=1]=1/2$, so $\Delta = +1/4 > 0$ attains equality in both $\Delta + 3\Pr[W_2] = 1$ and $\Delta + 2\Pr[W_2] = 3/4$ even after positive-part truncation.
- Definition 2 honestly flags the $\bot$/$\mathrm{val}$-weighted baseline and the vacuity of `SM-DSPR` on length-preserving near-permutations ($\Pr[\mathrm{SP}_j=1] \approx 0 \implies$ trivial advantage $\approx 1$).
- Corollary~\ref{cor:mu_dspr}'s proof is sound: the three-way partition of $\mathrm{val}$ gives $A_{\mathrm{same}} + A_{\mathrm{base}} = A_{\mathrm{corr}} + 2A_{\mathrm{many}}$, and conditioning on $Z = (P, \mathrm{coins}_{\mathcal{B}}, (y_j)_j, (x_j)_{j \neq j_0})$ works because whether $\mathcal{B}$ ever queries $\mathcal{O}_{\mathrm{open}}(j_0)$—and its entire output $(j^*, x')$ when it does not—is a deterministic function of $Z$, leaving $x_{j_0}$ uniform over its fiber and yielding $A_{\mathrm{many}} \le A_{\mathrm{other}}$.

*Optional 1-line polish:* explicitly write $f_{j_0}(\cdot) := C_1(P_{u_{j_0}}, \cdot, \addr_{j_0})$ before using $f_{j_0}^{-1}(y_{j_0})$.

---

### PR #7 (`pr-07-appendix-b-66case-certifier.patch` + `certify_prop2_66cases.py`): **Accept**
The Appendix B framing is honest (explicitly calling out that the $0.0002$--$0.0006$-bit differences at $100\times$ are witness artifacts), and every mathematical step in `certify_prop2_66cases.py` is sound:
- `exp_neg_invB_bounds`, `pow_rat_lo`/`hi`, `ln_1p_invR_lo` (alternating 4-term lower bound), and `verify_lnU_bounds` (positive Taylor sum + geometric remainder bound on $\exp(x/15)$) all round in the strictly safe direction.
- `lnM_hi` uses $\ln(1+x) \le x - x^2/2 + x^3/3$ and `lnM_lo` uses $\ln(1+x) \ge x - x^2/2$ (both valid for all $x \ge 0$), while `p_lo_num` uses $1/\ln(1+1/R) > R$; combined with `check_pow_gt_2b` and `check_pow_lt_2b` (256-bit directed mantissas with explicit `require` invariants), the 1-ulp bounds `b4_lo/10000 < -log2(p_NA) < b4_hi/10000` and the minimizer check `hi_min <= comp_lo` are strictly sound.
- The table regex captures all 22 unique heights $14..35$ across the two-column layout and re-verifies $q_{\max}(H)$ and all 63 non-$H=30$ least-$c$ cutoffs.

*(Note: this was a cold code/patch inspection without shell execution, so I did not run `certify_prop2_66cases.py` or independently recompute its pinned SHA-256 `cf0fa1cbcfdd...`.)*

---

### Summary
- **Accept:** PR #3, PR #4, PR #6, PR #7.
- **Minor Fix:** PR #2 (drop or define $C_{\mathrm{sign}}$ in Theorem 1).
