# Breaking Down BLINCS-128 Forgery Resistance to Exact Single-Call Weaknesses of the BLAKE3 Compression Function

**Status:** Internal rigorous research draft & proof audit (prior to presenting to Zooko / integrating into `BLINCS_SECURITY_REDUCTION.tex`).
**Target primitive:** Unmodified 7-round BLAKE3 compression function
$$f_{\mathrm{B3}}^{64}(h, m, t, b, d) = \bigl(\underbrace{s[0..7] \oplus s[8..15]}_{f_{\mathrm{B3}}(h,m,t,b,d) \in \{0,1\}^{256}},\; \underbrace{s[8..15] \oplus h[0..7]}_{f_{\mathrm{B3}}^{\mathrm{hi}}(h,m,t,b,d) \in \{0,1\}^{256}}\bigr), \quad s = R^7(\mathrm{init}(h, t, b, d), m),$$
where $h \in \{0,1\}^{256}$ (8 words `v[0..7]`), $m \in \{0,1\}^{512}$ (16 words `m[0..15]`), $t \in [0, 2^{64})$ (`v[12] = t_lo, v[13] = t_hi`), $b \in [0, 64]$ (`v[14]`), $d \in [0, 255]$ (`v[15]`), and `v[8..11] = IV[0..3]`.

---

## Executive Summary of the Five New Standard-Model Theorems (Zero ROM)

Our existing standard-model Theorem 1 in `BLINCS_SECURITY_REDUCTION.tex` already avoids the random oracle model, but still stops short of the raw single-call compression function $f_{\mathrm{B3}}$ in **five concrete places**:
1. `PRF_salt` (`H_SALT`) is an arbitrary-length **multi-block binary tree** PRF assumption.
2. `m-etcr(H_MSG)` (inside `ITSR`) is an arbitrary-length **multi-block binary tree** target-collision assumption.
3. `ITSR-fresh-mu` is treated as an opaque scheme-level black box.
4. `S-TCR(+C)` (`0xC H_WOTS`) uses a bespoke **grinding oracle $\mathcal{O}^{+C}$** coupled with an auxiliary oracle `Th`.
5. `Claim 5` relies on **decisional `sm-ud`** on `0x9 WOTS_CHAIN`, which becomes vacuous if `0x9` has any high-advantage statistical distinguisher even when chains remain impossible to invert. Furthermore, Appendix E's fast visited-only reduction uses scheme-shaped `SignKey` and `Open` oracles.

We eliminate **all five barriers** in the strict standard model (zero ROM, zero indifferentiability) via five theorems:

- **Theorem A (Constant-Depth BLAKE3 Tree-PRF Reduction):** Eliminates multi-block `PRF_salt` (`H_SALT`) completely, reducing it to **at most 16 hops** of **single-call 32-byte $f_{\mathrm{B3}}$ keyed-CV `mu-PRF`** regardless of message length $|M| < 2^{64}$ (16 exabytes), plus a pure information-theoretic tree collision term $\binom{q_s(2 C_{\max} - 2)}{2}/2^{256}$ (identically $0$ for $|M| \le 1024$\,B; only 1 hop for $|M| \le 64$\,B).
- **Theorem B (Deterministic BLAKE3 Tree Collision-Extraction):** Eliminates multi-block `m-etcr(H_MSG)` completely at factor 1 (zero loss, $O(|M_i| + |M^*|)$ extraction time, covering both EUF-CMA and SUF-CMA), deterministically extracting a **single-call 256-bit collision on $f_{\mathrm{B3}}$** (either on `0x2 K_1` with fixed key $K_v$ or on an honest compression tuple of `B3Keyed(K_{1,i}, M_i)`). Mechanized in Lean 4.
- **Theorem C (Empirical-Density Dichotomy for `ITSR-fresh-mu` on `0x3 H_SUBSET`):** Replaces black-box `ITSR-fresh-mu` at any density threshold $\tau \in (0, 1)$ with an explicit two-way dichotomy: either an **$O(q_s)$-time publicly testable clustering anomaly** ($\rho_{\mathrm{emp}}(S_{\mathrm{opened}}) > \tau$, whose exact-rational uniform tail is $\le 2^{-134.68}$ at $\tau = 2^{-118}$ and $\le 2^{-63.76}$ at $\tau = 2^{-128}$), or a **single-call `0x3 H_SUBSET` sparse-target hitting break** finding a fresh $(\mu^*, \mathrm{ctr}_f^*)$ whose single compression call $f_{\mathrm{B3}}(K_v, \mathrm{pad}(\mu^*), t(\mathtt{0x3}, \mathrm{ctr}_f^*), 32, 27)$ lands inside an explicit subset $W \subseteq \{0,1\}^{199}$ of density $\le \tau$.
- **Theorem D (Pure-Search Single-Call Reduction — Eliminating `S-TCR(+C)` AND Decisional `sm-ud`):**
  1. Eliminates `S-TCR(+C)`'s grinding oracle $\mathcal{O}^{+C}$ and auxiliary `Th` oracle at factor 1 via plain non-grinding single-call counter-extended target collision resistance **`sm-ctcr`** on $f_{\mathrm{B3}}(P, \cdot)[0:16)$ (preserving full 128-bit ideal hardness $(q+1)/2^{128}$), and splits `Th` + `H_wots` into 4 exact input-width profiles ($b = 16, 32, 64$, and $b = 16$ with 21-bit counter shift).
  2. **Completely eliminates decisional `sm-ud`** on `0x9 WOTS_CHAIN`, replacing `2 * sm-ud + sm-ow` with pure-search non-interactive $r$-step chain one-wayness $\sum_{r=1}^3 \mathrm{InSec}^{\mathrm{sm\text{-}ow}^{(r)}}(f_{\mathrm{B3}})$ (factor 1, zero opening oracle, full 128-bit ideal hardness $\le 2(q+1)/2^{128}$ for $r=1,2,3$). We prove this is **strictly stronger** than SPHINCS+ Theorem 17 / prior Theorem 1 via an explicit separation ($f'_{\mathrm{B3}}$ fixing 8 output bits of `0x9` breaks `sm-ud` with advantage $0.996$, making SPHINCS+ Theorem 17 vacuous $> 1$, while Theorem D still certifies $\approx 120$-bit unforgeability).
  3. Upgrades Appendix E's fast visited-only reduction ($O(1.51\times 10^7 + 1.28\times 10^5 q_s)$ simulator time, zero $2^{46}$ virtual tree) to eliminate both `SignKey` (via Bernoulli chain marking with exact WOTS+C cut caps $K_1 = 72 q_s, K_2 = 108 q_s, K_3 = 192 q_s$) and `Open` ($16 q_s$).
- **Theorem E (Unified Necessary-Weakness Theorem & Provably Harmless $f_{\mathrm{B3}}$ Immunity Theorem):** Combines Theorems A–D into a single-call-only standard-model EUF-CMA/SUF-CMA reduction mapped directly to the exact input/output registers of $f_{\mathrm{B3}}$, paired with an Immunity Theorem proving 8 concrete catastrophic breaks of $f_{\mathrm{B3}}$ cannot break BLINCS-128.

---

## Theorem A: Standard-Model Constant-Depth Single-Call PRF Reduction for `PRF_salt` (`H_SALT`)

### Exact BLAKE3 Keyed Mode (`B3Keyed(K, M)`)
For a 32-byte key $K \in \{0,1\}^{256}$ and message $M \in (\{0,1\}^8)^*$ with $|M| < 2^{64}$, BLAKE3 splits $M$ into $N = \max(1, \lceil |M|/1024 \rceil)$ chunks $C_0, \dots, C_{N-1}$ (where every $C_j$ for $j < N-1$ has length 1024 bytes, $C_{N-1}$ has length $1..1024$ bytes if $N \ge 2$ or $0..1024$ bytes if $N=1$), and splits each chunk $C_j$ into $r_j = \max(1, \lceil |C_j|/64 \rceil) \in \{1, \dots, 16\}$ blocks $B_{j,0}, \dots, B_{j, r_j - 1}$.

Every compression call in `B3Keyed(K, M)` invokes 32-byte $f_{\mathrm{B3}}(h, m, t, b, d)$ with $t < 2^{54}$ and one of **eight pairwise distinct flag bytes** $d \in \{16, 17, 18, 19, 20, 26, 27, 28\}$:
- **Root-key $K$ calls (`d ∈ {17, 19, 20, 27, 28}`):**
  - $d = 27$ (`KEYED|START|END|ROOT`): single-block message ($N=1, r_0=1$, $t=0$, $b=|M| \in [0, 64]$) -> final output.
  - $d = 17$ (`KEYED|START`): block 0 of a multi-block chunk ($r_j \ge 2$, $t=j$, $b=64$) -> internal CV $cv_{j,1}$.
  - $d = 19$ (`KEYED|START|END`): 1-block chunk of a multi-chunk message ($N \ge 2, r_j=1$, $t=j$, $b=|C_j| \in [1, 64]$) -> chunk CV $cv_j$.
  - $d = 20$ (`KEYED|PARENT`): non-root parent ($N \ge 3$, $t=0$, $b=64$, $m = cv_L \parallel cv_R$) -> internal parent CV.
  - $d = 28$ (`KEYED|PARENT|ROOT`): root parent ($N \ge 2$, $t=0$, $b=64$, $m = cv_L \parallel cv_R$) -> final output.
- **Continuation-CV $cv_{j,k}$ calls ($k \in \{1, \dots, 15\}$, `d ∈ {16, 18, 26}`):**
  - $d = 16$ (`KEYED`): non-final continuation block ($1 \le k \le r_j - 2 \le 14$, $t=j$, $b=64$) -> internal CV $cv_{j, k+1}$.
  - $d = 18$ (`KEYED|END`): final continuation block of a multi-chunk chunk ($N \ge 2, k = r_j - 1$, $t=j$, $b=|B_{j,k}| \in [1, 64]$) -> chunk CV $cv_j$.
  - $d = 26$ (`KEYED|END|ROOT`): final continuation block of a single-chunk message ($N=1, k = r_0 - 1$, $t=0$, $b=|B_{0,k}| \in [1, 64]$) -> final output.

Notice that the 5 key-$K$ flag bytes $\{17, 19, 20, 27, 28\}$ are pairwise distinct, the 3 continuation flag bytes $\{16, 18, 26\}$ are pairwise distinct, and the two sets are disjoint.

### Definition (`mu-prf` of single-call $f_{\mathrm{B3}}$)
Let $\mathrm{InSec}^{\mathrm{mu\text{-}prf}}(f_{\mathrm{B3}}; \xi, U, Q)$ denote the maximum advantage of a time-$\xi$ adversary distinguishing $U$ independent keyed instances $f_{\mathrm{B3}}(K_u, \cdot)$ ($K_1, \dots, K_U \stackrel{\mathrm{iid}}{\leftarrow} \{0,1\}^{256}$, queried on tuples $(m, t, b, d)$ with $t < 2^{54}, b \in [0, 64], d \in \{16, 17, 18, 19, 20, 26, 27, 28\}$, total queries across all users $\le Q$) from $U$ independent random functions $R_1, \dots, R_U$ returning 256-bit outputs. (Note: in the real world, accidental key collisions $K_u = K_{u'}$ naturally occur with their exact i.i.d. probability and share $f_{\mathrm{B3}}(K_u, \cdot)$.)

### Theorem A Statement
For any adversary $\mathcal{A}$ running in time $\xi$ against Definition 7 (`PRF_salt`), making at most $q_s$ adaptive queries $(\mathrm{opt\_rand}_i, M_i)$ with maximum message byte length $L_{\max} < 2^{64}$, chunk cap $C_{\max} := \max(1, \lceil L_{\max}/1024 \rceil)$, and continuation depth $K_{\max} := \min(15, \max(0, \lceil L_{\max}/64 \rceil - 1))$:
$$\mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\mathrm{salt}}; \xi, q_s) \;\le\; \mathrm{InSec}^{\mathrm{mu\text{-}prf}}(f_{\mathrm{B3}}; \xi_{A,0}, q_s, Q_0) \;+\; \sum_{k=1}^{K_{\max}} \mathrm{InSec}^{\mathrm{mu\text{-}prf}}(f_{\mathrm{B3}}; \xi_{A,k}, q_s C_{\max}, q_s C_{\max}) \;+\; \frac{\binom{q_s(2 C_{\max} - 2)}{2}}{2^{256}},$$
where $Q_0 := q_s (2 C_{\max} - 1)$ (if $C_{\max} = 1$, $Q_0 = q_s$ and the final collision term is identically $0$; if $L_{\max} \le 64$, $K_{\max} = 0$ and only the single term $\mathrm{InSec}^{\mathrm{mu\text{-}prf}}(f_{\mathrm{B3}}; \xi_{A,0}, q_s, q_s)$ appears), and every simulator time $\xi_{A,k} = \xi + O(q_s c_{\max})$ adds only normal signing message hashing and lazy-table bookkeeping.

### Proof of Theorem A
Define a sequence of hybrids $H_{-1}, H_0, H_1, \dots, H_{K_{\max}}, H_{\mathrm{ideal}}$:
- **$H_{-1}$ (Real `PRF_salt`):** Each distinct label $L = \mathrm{opt\_rand}$ receives an independent uniform $K_{\mathrm{salt}}(L) \leftarrow_R \{0,1\}^{256}$ and answers queries $(L, M)$ via genuine `B3Keyed(K_salt(L), M)`.
- **$H_0$ (Root-key layer idealized):** Replace $f_{\mathrm{B3}}(K_{\mathrm{salt}}(L), \cdot)$ across all distinct labels $L$ with independent lazy random functions $R_{0, L}(m, t, b, d)$ for all calls keyed by $K_{\mathrm{salt}}(L)$ ($d \in \{17, 19, 20, 27, 28\}$), while continuation blocks ($k \ge 1, d \in \{16, 18, 26\}$) still evaluate concrete $f_{\mathrm{B3}}$.
  - *Hop $H_{-1} \to H_0$:* Direct `mu-prf` distinguisher allocating one user index per distinct label $L$ ($\le q_s$ users). For each query $(L, M)$, query user $L$'s oracle on block-0 calls ($d \in \{17, 19, 27\}$), evaluate continuation blocks $k \ge 1$ locally via concrete $f_{\mathrm{B3}}$ to obtain chunk CVs, and query user $L$'s oracle on parent merges ($d \in \{20, 28\}$; at most $C_{\max} - 1$ parents per query, so $\le q_s(2 C_{\max} - 1) = Q_0$ oracle queries total). In the real `mu-prf` world, accidental key collisions among $K_{\mathrm{salt}}(L)$ match $H_{-1}$ identically; in the ideal `mu-prf` world, we obtain $H_0$ identically. Hence $|\Pr[H_{-1}] - \Pr[H_0]| \le \mathrm{InSec}^{\mathrm{mu\text{-}prf}}(f_{\mathrm{B3}}; \xi_{A,0}, q_s, Q_0)$.
- **$H_k$ for $k = 1, \dots, K_{\max}$ (Continuation layer $k$ idealized):** Identical to $H_{k-1}$, except that for every distinct $k$-block chunk prefix $p = (L, j, B_{j,0} \parallel \dots \parallel B_{j, k-1})$, the block-$k$ compression $f_{\mathrm{B3}}(cv_p, m, j, b, d)$ ($d \in \{16, 18, 26\}$) is replaced by an independent lazy random function $R_{k, p}(m, j, b, d)$.
  - *Hop $H_{k-1} \to H_k$:* Observe that in $H_{k-1}$, for each distinct prefix $p = (L, j, B_{j,0..k-1})$, its chaining input $cv_p$ is produced by a unique query to $R_{k-1}$ at flag $d_{\mathrm{prev}} = 17$ (if $k=1$) or $d_{\mathrm{prev}} = 16$ (if $k \ge 2$). Because $d_{\mathrm{prev}} \in \{16, 17\}$ is disjoint from every output/chunk-CV/parent flag $\{18, 19, 20, 26, 27, 28\}$, the values $\{cv_p\}$ across all distinct $k$-block prefixes $p$ are **exact i.i.d. uniform 256-bit words**, conditionally independent of all other outputs of $R_0, \dots, R_{k-1}$, and never used anywhere except as the chaining key of block $k$ for prefix $p$.
  - Construct a `mu-prf` distinguisher simulating lazy tables $R_0, \dots, R_{k-1}$ locally (including parent calls $R_{0, L}(\cdot, 0, 64, 20/28)$). On each query $(L, M)$ and each chunk $j$ with $r_j \ge k + 1$, assign prefix $p = (L, j, B_{j,0..k-1})$ a unique `mu-prf` user index ($\le q_s C_{\max}$ distinct prefixes across all queries) and query user $p$'s oracle on $(\mathrm{pad}(B_{j,k}), j, |B_{j,k}|, d_k)$ ($d_k \in \{16, 18, 26\}$; at most $q_s C_{\max}$ queries total), computing blocks $> k$ locally via concrete $f_{\mathrm{B3}}$. In the real `mu-prf` world, user $p$'s i.i.d. uniform key matches $cv_p$ in $H_{k-1}$ identically (including accidental key collisions); in the ideal `mu-prf` world, we obtain $H_k$ identically. Hence $|\Pr[H_{k-1}] - \Pr[H_k]| \le \mathrm{InSec}^{\mathrm{mu\text{-}prf}}(f_{\mathrm{B3}}; \xi_{A,k}, q_s C_{\max}, q_s C_{\max})$.
- **Hop $H_{K_{\max}} \to H_{\mathrm{ideal}}$ (Pure Information-Theoretic Tree-Collision Bound):**
  In $H_{K_{\max}}$, every single-chunk message ($N = 1$, $|M| \le 1024$) already evaluates a distinct input to a fresh independent random output table:
  - $|M| \le 64$ ($r_0 = 1$): $R_{0, L}(\mathrm{pad}(M), 0, |M|, 27)$ ($d = 27$ unique; $(\mathrm{pad}(M), |M|)$ determines $M$ uniquely).
  - $64 < |M| \le 1024$ ($r_0 \in \{2, \dots, 16\}$): $R_{r_0 - 1, (L, 0, B_{0..r_0-2})}(\mathrm{pad}(B_{r_0-1}), 0, |B_{r_0-1}|, 26)$ ($d = 26$ unique; index + input uniquely determine $M$).
  Thus all single-chunk messages already receive exact independent uniform 256-bit outputs, disjoint from all multi-chunk messages (which finish at $R_{0, L}(\cdot, 0, 64, 28)$ with $d = 28$).

  If $C_{\max} = 1$, $H_{K_{\max}} \equiv H_{\mathrm{ideal}}$ identically (distance $0$). If $C_{\max} \ge 2$, represent every non-root subtree of any multi-chunk message $M$ by its syntactic binary tree $\tau$: chunk leaves $\mathrm{Leaf}(j, C_j)$ and non-root internal merges $\mathrm{Node}(\tau_L, \tau_R)$. Note that for any two distinct multi-chunk messages $M \neq M'$, their root syntactic trees $\mathrm{Node}(\tau_L, \tau_R) \neq \mathrm{Node}(\tau'_L, \tau'_R)$ are distinct because the left-to-right leaf sequence reconstructs $M$ uniquely. Compare $H_{K_{\max}}$ to $H_{\mathrm{ideal}}^{\mathrm{tree}}$, which assigns an independent uniform 256-bit word $V(L, \tau)$ to every distinct pair $(L, \tau)$ (including all chunk leaves and non-root parents) and answers every multi-chunk query $(L, M)$ with root $\mathrm{Node}(\tau_L, \tau_R)$ by an independent uniform 256-bit word (matching $H_{\mathrm{ideal}}$ identically!). In $H_{K_{\max}}$, chunk leaves already receive independent uniform words from $R_{0,L}(\cdot, 19)$ ($r_j=1$) or $R_{r_j-1, \dots}(\cdot, 18)$ ($r_j \ge 2$), disjoint from $d = 20$ and $d = 28$. Let $E_{\mathrm{coll}}$ be the event in $H_{\mathrm{ideal}}^{\mathrm{tree}}$ that for some label $L$, two distinct evaluated syntactic non-root subtrees $\tau_1 \neq \tau_2$ satisfy $V(L, \tau_1) = V(L, \tau_2)$. Off $E_{\mathrm{coll}}$, every distinct non-root $\mathrm{Node}(\tau_L, \tau_R)$ feeds a distinct 64-byte input $V(L, \tau_L) \parallel V(L, \tau_R)$ into $R_{0, L}(\cdot, 0, 64, 20)$ and every distinct multi-chunk message $M$ feeds a distinct 64-byte input into $R_{0, L}(\cdot, 0, 64, 28)$, so $H_{K_{\max}}$ and $H_{\mathrm{ideal}}^{\mathrm{tree}}$ agree identically up to $E_{\mathrm{coll}}$. Because a message of $C \le C_{\max}$ chunks has $C$ leaves and $C - 2$ non-root parents ($2 C - 2$ non-root subtrees), letting $n_L$ be the number of distinct evaluated non-root subtrees under label $L$ gives $\sum_L n_L \le q_s(2 C_{\max} - 2)$, so
  $$|\Pr[H_{K_{\max}}] - \Pr[H_{\mathrm{ideal}}]| \le \Pr[E_{\mathrm{coll}}] \le \sum_L \frac{\binom{n_L}{2}}{2^{256}} \le \frac{\binom{q_s(2 C_{\max} - 2)}{2}}{2^{256}}. \qquad\square$$

*(Check: For $q_s = 10^9$ and $|M| \le 1$\,MiB ($C_{\max} = 1024$), the tree-collision term is $\le 2^{-175.2}$; even at $|M| \le 16$\,MiB ($C_{\max} = 16{,}384$), it is $\le 2^{-167.2}$. Single-key hybrid gives $\mathrm{InSec}^{\mathrm{mu\text{-}prf}}(f_{\mathrm{B3}}; \xi, U, Q) \le U \cdot \mathrm{InSec}^{\mathrm{1\text{-}prf}}(f_{\mathrm{B3}}; \xi', Q)$ if desired.)*

---

## Theorem B: Deterministic BLAKE3 Tree Collision-Extraction (Eliminating Multi-Block `m-etcr(H_MSG)`)

### Theorem B1 (Deterministic Single-Call Collision Extraction for `B3Keyed`)
For **any** compression function $f : \{0,1\}^{256} \times \{0,1\}^{512} \times [0, 2^{64}) \times [0, 64] \times [0, 255] \to \{0,1\}^{256}$, **any** keys $K_1, K_2 \in \{0,1\}^{256}$, and **any** byte strings $M_1, M_2 \in (\{0,1\}^8)^*$ ($|M_1|, |M_2| < 2^{64}$):
If $\mathrm{B3Keyed}_f(K_1, M_1) = \mathrm{B3Keyed}_f(K_2, M_2)$ and $(K_1, M_1) \neq (K_2, M_2)$:
- There exist two **distinct** compression tuples $x_1 = (h_1, m_1, t_1, b_1, d_1) \neq x_2 = (h_2, m_2, t_2, b_2, d_2)$ — where $x_1$ is an evaluation in $\mathrm{B3Keyed}_f(K_1, M_1)$ and $x_2$ is an evaluation in $\mathrm{B3Keyed}_f(K_2, M_2)$ (both having $t < 2^{54}$ and $d \in \{16, 17, 18, 19, 20, 26, 27, 28\}$) — such that $f(x_1) = f(x_2)$, extractable deterministically in time $O(|M_1| + |M_2|)$.

*(Note the extra strength! Even if $M_1 = M_2$ and ONLY $K_1 \neq K_2$, the theorem STILL extracts a single-call collision $x_1 \neq x_2$ with $f(x_1) = f(x_2)$!)*

### Proof of Theorem B1
Prove by strong induction on tree size for any two valid `evalTree(K_1, j_1, cs_1, r_1)` and `evalTree(K_2, j_2, cs_2, r_2)` (where each `cs_a` is a non-empty list of valid chunks: non-final chunks have length 1024; final chunk has length in $[1, 1024]$, or $[0, 1024]$ when $|cs_a| = 1, j_a = 0, r_a = \text{true}$):
**Inductive Claim:** If `evalTree(K_1, j_1, cs_1, r_1) = evalTree(K_2, j_2, cs_2, r_2)`, then either `(K_1 = K_2 /\ j_1 = j_2 /\ cs_1 = cs_2)` OR there exist $x_1 \in \mathrm{Trace}_1, x_2 \in \mathrm{Trace}_2$ with $x_1 \neq x_2$ and $f(x_1) = f(x_2)$.

1. **Chunk Lemma (`|cs_1| = |cs_2| = 1`):** Let chunk $C_a$ split into $r_a \in \{1..16\}$ blocks $B_{a,0..r_a-1}$ (with $|B_{a,k}| = 64$ for $k < r_a - 1$, and $|B_{a, r_a - 1}| \in [0, 64]$). Compare the final block calls $x_1 = (h_1, \mathrm{pad}(B_{1, r_1-1}), j_1, |B_{1, r_1-1}|, d_1)$ and $x_2 = (h_2, \mathrm{pad}(B_{2, r_2-1}), j_2, |B_{2, r_2-1}|, d_2)$ whose outputs are equal. If $x_1 \neq x_2$, output $(x_1, x_2)$. Otherwise $h_1 = h_2$, $j_1 = j_2$, $|B_{1, r_1-1}| = |B_{2, r_2-1}|$, $B_{1, r_1-1} = B_{2, r_2-1}$ (equal padded blocks and equal lengths), and $d_1 = d_2$.
   - If bit 0 (`CHUNK_START = 1`) is set in $d_1 = d_2$, then $r_1 = r_2 = 1$, so $K_1 = h_1 = h_2 = K_2$, $j_1 = j_2$, and $C_1 = B_{1,0} = B_{2,0} = C_2$.
   - If bit 0 (`CHUNK_START = 1`) is clear in $d_1 = d_2$, then $r_1, r_2 \ge 2$ and their prefix chaining outputs agree ($h_1 = h_2$). By backwards induction on the prefix blocks (where block 0 has `CHUNK_START` set, $d = 17$, and blocks $1..r-2$ have `CHUNK_START` clear, $d = 16$, so mismatched block counts force $d'_1 \neq d'_2$ at the shorter chain's block 0), either some step yields $x'_1 \neq x'_2$ with $f(x'_1) = f(x'_2)$, or all blocks match and at block 0 we get $K_1 = h'_1 = h'_2 = K_2$, $j_1 = j_2$, and $C_1 = C_2$.
2. **Mismatched leaf vs. parent (`|cs_1| >= 2` and `|cs_2| = 1`, or symmetric):** The root call of tree 1 has `PARENT` bit 2 set ($d_1 \in \{20, 28\}$), while the root call of tree 2 is a chunk-end call with `PARENT` bit 2 clear ($d_2 \in \{18, 19, 26, 27\}$). Thus $d_1 \neq d_2$, giving $x_1 \neq x_2$ immediately at the root.
3. **Both parents (`|cs_1| >= 2` and `|cs_2| >= 2`):** The root calls are $x_1 = (K_1, cv_{L,1} \parallel cv_{R,1}, 0, 64, d_1)$ and $x_2 = (K_2, cv_{L,2} \parallel cv_{R,2}, 0, 64, d_2)$. If $x_1 \neq x_2$, output $(x_1, x_2)$. Otherwise $K_1 = K_2$, $cv_{L,1} = cv_{L,2}$, and $cv_{R,1} = cv_{R,2}$. Applying the induction hypothesis to the left subtrees and right subtrees either extracts $(x'_1, x'_2)$ with $x'_1 \neq x'_2$ and $f(x'_1) = f(x'_2)$, or forces $j_1 = j_2$, $cs_{1,L} = cs_{2,L}$, and $cs_{1,R} = cs_{2,R}$, hence $cs_1 = cs_2$.

Applying the claim at $j_1 = j_2 = 0, r_1 = r_2 = \mathrm{true}$: if $(K_1, M_1) \neq (K_2, M_2)$, then $(K_1, \mathrm{splitChunks}(M_1)) \neq (K_2, \mathrm{splitChunks}(M_2))$ (concatenating chunks recovers $M$ uniquely), so a differing pair $(x_1, x_2)$ with $f(x_1) = f(x_2)$ is guaranteed. $\square$

### Corollary B2 (Eliminating Multi-Block `m-etcr(H_MSG)` for BOTH EUF-CMA and SUF-CMA)
In Definition 6 / Proposition 1(3) (and strong `s-msgTarget` in Appendix A), suppose an adversary outputs $(R^*, M^*)$ with $(R^*, M^*) \notin \{(R_i, M_i)\}_{i=1}^{q_s}$ (for EUF-CMA, $M^* \notin \{M_i\}$; for SUF-CMA, $(R^*, M^*) \neq (R_i, M_i)$) such that $H_{\mathrm{msg}}(v, R^*, M^*) = H_{\mathrm{msg}}(v, R_i, M_i)$ for some $i \in [1, q_s]$. Write $K_1^* = \mathtt{0x2\ K\_1}(K_v; R^*)$ and $K_{1,i} = \mathtt{0x2\ K\_1}(K_v; R_i)$. Then in $O(|M^*| + |M_i|)$ deterministic time, **at least one** of two concrete single-call 256-bit collisions on $f_{\mathrm{B3}}$ is extracted at factor 1 (zero probability loss):
1. **Single-call 256-bit fixed-key second preimage on `0x2 K_1`** (only possible in SUF-CMA when $M^* = M_i$ and $R^* \neq R_i$ with $K_1^* = K_{1,i}$): $f_{\mathrm{B3}}(K_v, \mathrm{pad}(R^*), t(\mathtt{0x2}, \mathtt{0x63}), 32, 27) = f_{\mathrm{B3}}(K_v, \mathrm{pad}(R_i), t(\mathtt{0x2}, \mathtt{0x63}), 32, 27)$ for fresh uniform $R_i \leftarrow_R \{0,1\}^{256}$!
2. **Single-call 256-bit free-start target collision on $f_{\mathrm{B3}}$ inside `H_MSG`:** $(K_1^*, M^*) \neq (K_{1,i}, M_i)$ with $\mathrm{B3Keyed}(K_1^*, M^*) = \mathrm{B3Keyed}(K_{1,i}, M_i)$, so Theorem B1 deterministically outputs $x^* \neq x_{\mathrm{hon}}$ ($t < 2^{54}, d \in \{16, 17, 18, 19, 20, 26, 27, 28\}$) with $f_{\mathrm{B3}}(x^*) = f_{\mathrm{B3}}(x_{\mathrm{hon}})$, where $x_{\mathrm{hon}}$ is an honest compression evaluation from $\mathrm{B3Keyed}(K_{1,i}, M_i)$ under fresh post-query random $R_i \leftarrow_R \{0,1\}^{256}$! (For short messages $|M_i| \le 64$\,B, $x_{\mathrm{hon}} = (K_{1,i}, \mathrm{pad}(M_i), 0, |M_i|, 27)$ is literally a single-call extended target second preimage where $M_i$ was committed before $R_i$ was drawn.)

In particular, **single-call 256-bit free-start collision resistance of $f_{\mathrm{B3}}$** (and even more tightly, **honest-tree-targeted single-call 256-bit `m-etcr` of $f_{\mathrm{B3}}$**) implies multi-block `m-etcr(H_MSG)` at factor 1 for **all** message lengths $|M| < 2^{64}$!

---

## Theorem C: Empirical-Density Dichotomy for `ITSR-fresh-mu` on `0x3 H_SUBSET`

After Corollary B2 strips out `m-etcr(H_MSG)` (leaving $\mu^* \notin \{\mu_1, \dots, \mu_{q_s}\}$ for EUF-CMA, or $(\mu^*, \mathrm{ctr}_f^*) \notin \{(\mu_i, \mathrm{ctr}_{f,i})\}$ for SUF-CMA), consider the remaining `ITSR-fresh-mu` event.

For any transcript of $q_s \le 10^9$ honest selector outputs $\{(J_i, X_i)\}_{i=1}^{q_s}$ (with $S_{\mathrm{opened}} := \bigcup_{i=1}^{q_s} \mathrm{SET}(J_i, X_i)$ and opened leaf sets $C_r(J) \subseteq [0, 1024)$ for $r \in [0, 15]$), define the **explicit target subset** $W(S_{\mathrm{opened}}) \subseteq \{0,1\}^{31} \times \{0,1\}^8 \times [0, 1024)^{16}$ and its **$O(q_s)$-time computable empirical density** $\rho_{\mathrm{emp}}(S_{\mathrm{opened}})$:
$$W(S_{\mathrm{opened}}) := \bigl\{(J, 0, x_0, \dots, x_{15}) : \forall r \in \{0..15\},\; (J, r, x_r) \in S_{\mathrm{opened}}\bigr\},$$
$$\rho_{\mathrm{emp}}(S_{\mathrm{opened}}) := \frac{|W(S_{\mathrm{opened}})|}{2^{199}} = \frac{2^{-8}}{2^{31}} \sum_{J=0}^{2^{31}-1} \prod_{r=0}^{15} \frac{|C_r(J)|}{1024}.$$

### Theorem C1 (Exact-Rational Uniform Tail of $\rho_{\mathrm{emp}}$)
For $q_s = 10^9$ i.i.d. uniform draws $(J_i, X_i) \in \{0,1\}^{31} \times [0, 1024)^{16}$ (the ideal conditional distribution of `0x3 H_SUBSET` given $g_f = 0$), coupling $q_s$ slots to $N' \sim \mathrm{Poisson}(q_s + 2^{21})$ ($\Pr[N' < q_s] < 2^{-3160}$) and splitting bins at load cutoff $r_0$ yields for any rational $\theta > 0$ and threshold $\tau > 0$:
$$\Pr_{\mathrm{unif}}\bigl[\rho_{\mathrm{emp}} > \tau\bigr] \;\le\; \Pr[N' < q_s] \;+\; 2^{31} \Pr[\mathrm{Pois}(\lambda') \ge r_0] \;+\; \exp\!\Bigl(2^{31}\sum_{r=1}^{r_0 - 1} \Pr[\mathrm{Pois}(\lambda') = r]\,(e^{\theta (r/1024)^{16}} - 1) - \theta \cdot 2^{39}\tau\Bigr),$$
where $\lambda' = (10^9 + 2^{21}) / 2^{31}$. Exact-rational evaluation (zero floating point) certifies:
- At **$\tau = 2^{-118}$** ($r_0 = 34, \theta = 3 \cdot 2^{84}$): $\Pr_{\mathrm{unif}}[\rho_{\mathrm{emp}} > 2^{-118}] \le \mathbf{2^{-134.68}}$ (below $2^{-128}$!).
- At **$\tau = 2^{-120}$** ($r_0 = 31, \theta = 3 \cdot 2^{86}$): $\Pr_{\mathrm{unif}}[\rho_{\mathrm{emp}} > 2^{-120}] \le \mathbf{2^{-116.40}}$.
- At **$\tau = 2^{-128}$** ($r_0 = 22, \theta = 2^{95}$): $\Pr_{\mathrm{unif}}[\rho_{\mathrm{emp}} > 2^{-128}] \le \mathbf{2^{-63.76}}$.

### Theorem C2 (Two-Way Falsifiable Dichotomy for `ITSR-fresh-mu`)
For **every** density threshold $\tau \in (0, 1)$,
$$\mathrm{InSec}^{\mathrm{itsr\text{-}fresh\text{-}}\mu}(H_{\mathrm{msg}}, H_{\mathrm{sub}}; \xi, q_s) \;\le\; \underbrace{\Pr\bigl[\rho_{\mathrm{emp}}(S_{\mathrm{opened}}) > \tau\bigr]}_{\text{(W5a) } O(q_s)\text{-time clustering anomaly}} \;+\; \underbrace{\mathrm{InSec}^{\mathrm{sparse\text{-}hit}}_{\tau}(\mathtt{0x3\ H\_SUBSET}; \xi, q_s)}_{\text{(W5b) single-call } \mathtt{0x3}\; f_{\mathrm{B3}}\text{ hitting a } (\le \tau)\text{-density set}},$$
where in **W5b** (`sparse-hit` on single-call `0x3 H_SUBSET`), on a transcript satisfying $\rho_{\mathrm{emp}}(S_{\mathrm{opened}}) \le \tau$, the adversary outputs a **fresh** 32-byte input $\mu^* \notin \{\mu_1, \dots, \mu_{q_s}\}$ (or in SUF-CMA, $(\mu^*, \mathrm{ctr}_f^*) \notin \{(\mu_i, \mathrm{ctr}_{f,i})\}$) and 32-bit counter $\mathrm{ctr}_f^* \in [0, 2^{32})$ such that the **single call**
$$X^* = f_{\mathrm{B3}}\!\bigl(K_v,\; \mu^* \parallel 0^{256},\; (\mathtt{0x3}\ll 54) \mid (\mathtt{0x63}\ll 46) \mid \mathrm{ctr}_f^*,\; 32,\; 27\bigr)$$
lands inside the explicit subset $W(S_{\mathrm{opened}}) \subseteq \{0,1\}^{199}$ of **provably tiny density $\le \tau$** (e.g., $\le 2^{-118}$, or $\le 2^{-128}$)!

*Interpretation:*
- If **W5a** happens with probability significantly above $\Pr_{\mathrm{unif}}[\rho_{\mathrm{emp}} > \tau]$ (e.g., $> 2^{-134.68}$ at $\tau = 2^{-118}$), then computing $\rho_{\mathrm{emp}}(S_{\mathrm{opened}})$ directly on the $q_s$ signing transcripts is an explicit, publicly verifiable, $O(q_s)$-time statistical distinguisher proving massive multi-bin clustering in $H_{\mathrm{sel}}(v, U_{256}, M_i)$!
- Otherwise **W5b** happens: a single call to 7-round $f_{\mathrm{B3}}$ under fixed key $K_v$ (varying only `m[0..7]` = $\mu^*$ and `v[12]` = $\mathrm{ctr}_f^*$, with `m[8..15] = 0, b = 32, d = 27` fixed) solves a sparse-target set-hitting problem of provable density $\le \tau$ (generic cost $\ge 1/\tau$ classical or $\ge 1/\sqrt{\tau}$ quantum calls)!
- *(Honesty note on black-box separation:)* As noted in Proposition 1's remark, `R_i` is revealed in signatures, so in the standard model `mu_i = H_msg(v, R_i, M_i)` cannot be replaced by an unrelated uniform string without breaking signature verification. Theorem C2 is the sharpest possible standard-model decomposition respecting that exact barrier.

---

## Theorem D: Pure-Search Single-Call Reduction (Eliminating `S-TCR(+C)`, Decisional `sm-ud`, and Appendix E's `SignKey`/`Open` Oracles)

### Part D1: Eliminating `S-TCR(+C)` Grinding Oracle $\mathcal{O}^{+C}$ and Splitting Target Second Preimages by Exact Input Width
Define the plain, non-grinding single-call oracle $\mathcal{O}_P(t, I) := f_{\mathrm{B3}}(P, \mathrm{pad}(I), t, |I|_{\mathrm{B}}, 27)[0{:}16)$ for hidden $P \leftarrow_R \mathcal{P}$, accepting legal queries on pairwise distinct tweaks $t$ with $t[57{:}54] \in \{\mathtt{0x5}\text{--}\mathtt{0x7}, \mathtt{0x9}\text{--}\mathtt{0xC}\}$ and exact domain byte length $|I|_{\mathrm{B}} \in \{16, 32, 64\}$.

Define **four single-call fixed-key 128-bit target second-preimage games** on $f_{\mathrm{B3}}$, all sharing the **same** plain Stage-1 oracle $\mathcal{O}_P$ (zero grinding oracle $\mathcal{O}^{+C}$, zero auxiliary oracle `Th`, zero constant-sum slice $\mathcal{S}_{64,4,72}$):
- In Stage 1, $\mathcal{B}_1^{\mathcal{O}_P}$ makes at most $p$ queries $Q = \{(t_a, I_a, y_a)\}_{a=1}^p$ on pairwise distinct tweaks $t_a$, and outputs state $S$ (plus, for `sm-ctcr`, a subset of designated target indices $J_{\mathrm{targ}} \subseteq [1, p]$ whose tweaks have $t_j[57{:}54] = \mathtt{0xC}$ and **pairwise distinct upper prefixes $t_j[63{:}21]$**).
- In Stage 2, $\mathcal{B}_2(Q, S, P)$ receives $P$ and outputs $(j, t^*, I^*)$ with $y_j = f_{\mathrm{B3}}(P, \mathrm{pad}(I^*), t^*, |I^*|_{\mathrm{B}}, 27)[0{:}16)$ and **fresh $(t^*, I^*) \notin \{(t_a, I_a)\}_{a=1}^p$**:
  1. **`sm-tcr-16` ($\mathrm{InSec}^{\mathrm{sm\text{-}tcr}}_{16}(f_{\mathrm{B3}}; \xi, q_2)$):** $t^* = t_j$, $|I^*|_{\mathrm{B}} = |I_j|_{\mathrm{B}} = 16$ (`0x9 WOTS_CHAIN`, plus `0x5 FORS_LEAF` in SUF-CMA; $m[4..15] = 0$ fixed, $t$ fixed).
  2. **`sm-tcr-32` ($\mathrm{InSec}^{\mathrm{sm\text{-}tcr}}_{32}(f_{\mathrm{B3}}; \xi, q_2)$):** $t^* = t_j$, $|I^*|_{\mathrm{B}} = |I_j|_{\mathrm{B}} = 32$ (`0x6 FORS_NODE`, `0xB HT_NODE`; $m[8..15] = 0$ fixed, $t$ fixed).
  3. **`sm-tcr-64` ($\mathrm{InSec}^{\mathrm{sm\text{-}tcr}}_{64}(f_{\mathrm{B3}}; \xi, q_2)$):** $t^* = t_j$, $|I^*|_{\mathrm{B}} = |I_j|_{\mathrm{B}} = 64$ (`0x7 H_COMMIT`, `0xA WOTS_OTK`; $t$ fixed).
  4. **`sm-ctcr-16` ($\mathrm{InSec}^{\mathrm{sm\text{-}ctcr}}_{16}(f_{\mathrm{B3}}; \xi, p_{\mathrm{ctcr}}, N_{\mathrm{wots}})$):** $j \in J_{\mathrm{targ}}$, $|I^*|_{\mathrm{B}} = 16$, $t^*[63{:}21] = t_j[63{:}21]$ (`0xC H_WOTS`; only $m[0..3]$ and low 21 bits $t^*[20{:}0]$ vary).

**Proposition D1 (Eliminating `S-TCR(+C)` and Width-Splitting `GAME.3 -> GAME.4b`):**
$$\mathrm{Succ}^{\mathrm{GAME.3}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.4b}}(\mathcal{A}) \;\le\; \mathrm{InSec}^{\mathrm{sm\text{-}tcr}}_{16}(f_{\mathrm{B3}}; \xi_{4a}, q_2) + \mathrm{InSec}^{\mathrm{sm\text{-}tcr}}_{32}(f_{\mathrm{B3}}; \xi_{4b}, q_2) + \mathrm{InSec}^{\mathrm{sm\text{-}tcr}}_{64}(f_{\mathrm{B3}}; \xi_{4c}, q_2) + \mathrm{InSec}^{\mathrm{sm\text{-}ctcr}}_{16}(f_{\mathrm{B3}}; \xi_{4d}, p_{\mathrm{ctcr}}, N_{\mathrm{wots}}),$$
where $p_{\mathrm{ctcr}} \le q_2 + 2^{21} N_{\mathrm{wots}}$ worst-case (expected $q_2 + 829.24 N_{\mathrm{wots}} \approx q_2 + 2^{40.71} \approx 1.025 q_2$ on pseudorandom $f_{\mathrm{B3}}$).

*Proof:*
- For `GAME.3 -> GAME.4`, partition the second-preimage event by byte length $|I_j|_{\mathrm{B}} \in \{16, 32, 64\}$; `M_4` from Theorem 1 queries all $q_2$ tweaks of $\mathcal{T}_F \sqcup \mathcal{T}_H$ via $\mathcal{O}_P$ and outputs the extracted witness $(j, t_j, I^*)$ (which has $I^* \neq I_j$, hence $(t_j, I^*) \notin Q$ since Stage 1 queried each tweak $t_a$ once!).
- For `GAME.4 -> GAME.4b` (`wotsHashColl` on `0xC H_WOTS`), construct $\mathcal{M}_{4d}$ playing `sm-ctcr-16`:
  1. In Stage 1, $\mathcal{M}_{4d}$ builds the virtual tree via $\mathcal{O}_P$ ($q_2$ queries on `0x5..0x7, 0x9..0xB`), obtaining every canonical target $x_{\mathrm{can}}(\ell, i)$. For each of the $N_{\mathrm{wots}}$ keys $(\ell, i)$, $\mathcal{M}_{4d}$ grinds ascending $\mathrm{ctr} = 0, 1, \dots < 2^{21}$ by querying $\mathcal{O}_P(t(\mathtt{0xC}, \ell, i, \mathrm{ctr}), x_{\mathrm{can}}(\ell, i))$ itself until the first $\mathrm{ctr}_w^{\mathrm{hon}}$ whose output $D_{\mathrm{hon}} \in \mathcal{S}_{64,4,72}$ (if any), and adds that winning query's index $j$ to $J_{\mathrm{targ}}$ ($|J_{\mathrm{targ}}| \le N_{\mathrm{wots}}$, pairwise distinct in $t_j[63{:}21]$).
  2. In Stage 2, receive $P$, form $v$, run $\mathcal{A}(v)$, and simulate `GAME.4` identically. Whenever `wotsHashColl` triggers at key $(\ell^*, i^*)$ with verified $(x_S, \mathrm{ctr}_w^*) \neq (x_{\mathrm{can}}, \mathrm{ctr}_w^{\mathrm{hon}})$ and $f_{\mathrm{B3}}(P, \mathrm{pad}(x_S), t^*, 16, 27)[0{:}16) = D_{\mathrm{hon}}$ (where $t^* = t(\mathtt{0xC}, \ell^*, i^*, \mathrm{ctr}_w^*)$), output $(j, t^*, x_S)$.
  3. **Freshness check ($(t^*, x_S) \notin Q$):**
     - If $x_S \neq x_{\mathrm{can}}$: at prefix $t[63{:}21] = (\mathtt{0xC}, \ell^*, i^*)$, Stage 1 ONLY queried payload $x_{\mathrm{can}}$, so $(t^*, x_S) \notin Q$.
     - If $x_S = x_{\mathrm{can}}$ (SUF-CMA): then $\mathrm{ctr}_w^* \neq \mathrm{ctr}_w^{\mathrm{hon}}$. Since $\mathrm{ctr}_w^{\mathrm{hon}}$ is the *smallest* valid counter, every $\mathrm{ctr} < \mathrm{ctr}_w^{\mathrm{hon}}$ queried in Stage 1 had output $\notin \mathcal{S}_{64,4,72}$, hence $\neq D_{\mathrm{hon}} \in \mathcal{S}_{64,4,72}$! Thus $\mathrm{ctr}_w^* > \mathrm{ctr}_w^{\mathrm{hon}}$, which was never queried in Stage 1, so $(t^*, x_S) \notin Q$.
  4. **Ideal hardness check:** In the ideal model, every fresh Stage-2 query $(t', I') \notin Q$ matches at most **one** designated prefix $t_j[63{:}21]$ ($j \in J_{\mathrm{targ}}$), hitting $y_j$ with probability exactly $1/2^{128}$, so `sm-ctcr-16` retains full 128-bit ideal hardness $(q + 1)/2^{128}$ (zero grinding loss, zero birthday penalty). $\square$

---

### Part D2: Completely Eliminating Decisional `sm-ud` via Pure-Search $r$-Step Chain One-Wayness `sm-ow^{(r)}`
**Definition (`sm-ow^{(r)}`, $r \in \{1, 2, 3\}$, non-interactive $r$-step chain multi-target one-wayness of $f_{\mathrm{B3}}$):**
Let $F(P, T, x) := f_{\mathrm{B3}}(P, x \parallel 0^{384}, t(T), 16, 27)[0{:}16)$.
- Stage 1: $\mathcal{A}_1$ outputs $p$ chains $\{(T_{i,0}, \dots, T_{i, r-1})\}_{i=1}^p$ in $\mathcal{T}_F$ (`0x9 WOTS_CHAIN`, all $r \cdot p$ tweaks pairwise distinct) and state $S$.
- Challenger samples $P \leftarrow_R \mathcal{P}$ and independent uniform starts $z_{i,0} \leftarrow_R \{0,1\}^{128}$ ($i \in [1, p]$), computes the $r$-step image
  $$y_i := F(P, T_{i, r-1},\, \dots F(P, T_{i,0}, z_{i,0}) \dots),$$
  and sends $(P, \{y_i\}_{i=1}^p, S)$ to $\mathcal{A}_2$.
- Stage 2: $\mathcal{A}_2$ outputs $(j, x') \in [1, p] \times \{0,1\}^{128}$ and wins iff **$F(P, T_{j, r-1}, x') = y_j$** (inverting ONLY the single final compression call at $T_{j, r-1}$!).
Write $\mathrm{InSec}^{\mathrm{sm\text{-}ow}^{(r)}}(f_{\mathrm{B3}}; \xi, p)$ for the maximum winning probability. Notice $\mathrm{sm\text{-}ow}^{(1)} \equiv \mathrm{sm\text{-}ow}$ (Definition 4).

**Theorem D2 (Pure-Search Residual Bound Directly from `GAME.4b` — ZERO `sm-ud`!):**
Directly from `GAME.4b` (skipping Claim 5 / `GAME.4b(1)` / `GAME.5` entirely, for both EUF-CMA and SUF-CMA):
$$\mathrm{Succ}^{\mathrm{GAME.4b}}(\mathcal{A}) \;\le\; \sum_{r=1}^{3} \mathrm{InSec}^{\mathrm{sm\text{-}ow}^{(r)}}(f_{\mathrm{B3}}; \xi_{5, r}, q_{3, \mathrm{step}}) \;+\; \mathrm{InSec}^{\mathrm{sm\text{-}ow\text{-}open}}(f_{\mathrm{B3}}; \xi_6, q_{3, \mathrm{fors}}, 16 q_s),$$
where $q_{3, \mathrm{step}} = N_{\mathrm{wots}} \cdot 64$ (3x fewer targets per game than $q_{3,\mathrm{wots}}$ in old Claim 6!).

*Proof:*
By Lemma 1 (and Lemma A.1 for SUF-CMA) together with the exclusions of `GAME.2b`–`GAME.4b`, every winning forgery in `GAME.4b` triggers either `E_fors` (unopened FORS leaf preimage) or `E_wots` (WOTS cut-predecessor preimage $F_{P, T_{p_{\mathrm{cut}}-1}}(x') = z_{p_{\mathrm{cut}}}$ at some chain $(\ell^*, i^*, c^*)$ with $p_{\mathrm{cut}} \in \{1, 2, 3\}$, noting $D_{\mathrm{hon}} = \bot$ has $p_{\mathrm{cut}} = 3$). Partition $E_{\mathrm{wots}} = E_{\mathrm{wots}}^{(1)} \sqcup E_{\mathrm{wots}}^{(2)} \sqcup E_{\mathrm{wots}}^{(3)}$ according to the exact cut depth $r = p_{\mathrm{cut}}(\ell^*, i^*, c^*) \in \{1, 2, 3\}$.

1. **For each $r \in \{1, 2, 3\}$, bounding $\Pr[\text{win in GAME.4b} \land E_{\mathrm{wots}}^{(r)}]$ via non-interactive `sm-ow^{(r)}` (zero opening oracle, zero `sm-ud`):**
   Construct $\mathcal{M}_{5, r}^{\mathcal{A}}$:
   - Stage 1: Submit all $q_{3,\mathrm{step}} = N_{\mathrm{wots}} \cdot 64$ chains $\{(T_{\ell, i, c, 0}, \dots, T_{\ell, i, c, r-1})\}$ (all $r \cdot q_{3,\mathrm{step}}$ tweaks are pairwise distinct by Lemma 0). Receive $(P, \{y_{\ell, i, c}\})$.
   - Sample all FORS leaf secrets locally and build all FORS trees and commitments via $P$, fixing every layer-0 canonical target $x_{\mathrm{can}}(0, i)$, digest $D_{\mathrm{hon}}(0, i)$, and cut $p_{\mathrm{cut}}(0, i, c) \in \{0, 1, 2, 3\}$ independently of $\{y_{0, i, c}\}$ given $P$.
   - Inductively for $\ell = 0, 1, 2$: all layer-$\ell$ canonical targets and cuts depend solely on $(P, \text{FORS}, \text{layers} < \ell)$ (hence only on challenge blocks $\{y_{\ell', \cdot, \cdot}\}_{\ell' < \ell}$), so conditional on $(P, \text{layers} < \ell)$ they are independent of layer $\ell$'s challenge block $\{y_{\ell, i, c}\}$. For each chain $(\ell, i, c)$:
     - If $p_{\mathrm{cut}}(\ell, i, c) = r$: set $z_r := y_{\ell, i, c}$ and compute the suffix $z_{r+1}, \dots, z_3$ forward via $P$ (strict prefix states $z_0, \dots, z_{r-1}$ are never needed by signing, verification, or the `GAME.4b` exclusions!).
     - If $p_{\mathrm{cut}}(\ell, i, c) \neq r$: discard $y_{\ell, i, c}$, sample an independent uniform local $z_0 \leftarrow_R \{0,1\}^{128}$, and compute $z_1, z_2, z_3$ honestly via $P$.
     Fold the 64 endpoints (`0xA`) and climb layer $\ell$'s Merkle trees (`0xB`) via $P$ to fix layer $\ell + 1$'s canonical targets and cuts.
   - Form $v = \mathtt{0x1\ K\_V}(P; \mathrm{PK.root})$, run $\mathcal{A}(v)$, and answer every signing query using local FORS secrets and stored cut anchors $z_{p_{\mathrm{cut}}}$. By induction on $\ell$, the joint distribution of the simulated fixture and $\mathcal{A}$'s view is **bit-for-bit identical** to `GAME.4b`!
   - On output $(M^*, \sigma^*)$, run verification and scan every WOTS chain $(\ell, i, c)$ in the verification trace with $p_{\mathrm{cut}}(\ell, i, c) = r$ and $p_S(\ell, i, c) < r$ (so verification computed state $x'$ at position $r - 1$): if $F(P, T_{\ell, i, c, r-1}, x') = z_r = y_{\ell, i, c}$, output $(j(\ell, i, c), x')$. Whenever $\mathcal{A}$ wins `GAME.4b` and triggers $E_{\mathrm{wots}}^{(r)}$, such a chain exists deterministically, so $\mathrm{Succ}^{\mathrm{sm\text{-}ow}^{(r)}}(\mathcal{M}_{5, r}^{\mathcal{A}}) \ge \Pr[\text{win in GAME.4b} \land E_{\mathrm{wots}}^{(r)}]$.
2. **Bounding $\Pr[\text{win in GAME.4b} \land E_{\mathrm{fors}}]$ via `sm-ow-open` (directly in `GAME.4b`):** Identical to Claim 6's $M_{6b}^{\mathcal{A}}$, except all three WOTS layers are built honestly from local uniform $z_0 \leftarrow_R \{0,1\}^{128}$ (simpler than `GAME.5`!). (By Proposition 1(2), this also reduces non-interactively to $\mathrm{sm\text{-}ow}^{(1)}$ at factor $e(16 q_s + 1)$.)

Summing the four union-bound events proves Theorem D2. $\square$

**Proposition D3 (Strict Dominance & Formal Separation from `sm-ud` and SPHINCS+ Theorem 17):**
1. *Strict implication:* For every $r \in \{1, 2, 3\}$, $\mathrm{InSec}^{\mathrm{sm\text{-}ow}^{(r)}}(F; \xi, p) \le (r - 1)\,\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(F; \xi', p) + \mathrm{InSec}^{\mathrm{sm\text{-}ow}}(F; \xi', p)$ (hybridizing the first $r-1$ chain steps to uniform). Thus Theorem D2 is **strictly stronger** than any `sm-ud`-based reduction!
2. *Full 128-bit ideal hardness:* For ideal distinct-row $F$ ($N = 2^{128}$), any $q$-query classical adversary against $\mathrm{sm\text{-}ow}^{(r)}$ ($r \in \{1, 2, 3\}$) wins with probability at most $2(q + 1)/2^{128}$ (since conditional on $F_0, \dots, F_{r-2}$ and $z_0$, the final link input $z_{r-1}$ is fixed independently of $F_{r-1}$, so every query to any link $F_m$ hits $z_{m+1}$ with conditional probability $\le 2/2^{128}$).
3. *Formal separation:* Let $f'_{\mathrm{B3}}$ be obtained from an ideal $f_{\mathrm{B3}}$ by zeroing the top $k = 8$ bits of the 128-bit output on domain `0x9 WOTS_CHAIN` (leaving all other domains untouched). Then:
   - $\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(f'_{\mathrm{B3}}; O(1), 1) = 1 - 2^{-8} = 0.99609375$, so SPHINCS+ Theorem 17 and prior Theorem 1's term $(w-2)\,\mathrm{InSec}^{\mathrm{sm\text{-}ud}} = 1.992 > 1$ becomes **completely vacuous**!
   - Yet for $f'_{\mathrm{B3}}$, every $\mathrm{sm\text{-}ow}^{(r)}$ ($r = 1, 2, 3$) and `sm-tcr-16` remains bounded by $O(q / 2^{120})$, so Theorem D2 still certifies **$\approx 120$-bit standard-model EUF-CMA and SUF-CMA unforgeability** of BLINCS-128!

---

### Part D3: Fast Visited-Only Online Upgrade (Eliminating `SignKey` and `Open` from Appendix E with Zero $2^{46}$ Virtual Tree)
In Appendix E (`Theorem E.1`), every simulator runs in fast practical time $\xi'_i = \xi + O(1.51 \times 10^7 + 1.28 \times 10^5 q_s)$ (zero $2^{46}$ virtual tree), at the cost of three known-$P$ online games: `a-sm-tcr`, `a-sm-wots-ow` (with scheme-shaped `SignKey` oracle), and `a-sm-ow-open` (with `Open` oracle).

Define plain adaptive-tweak $r$-step chain one-wayness **`a-sm-ow^{(r)}`** ($r \in \{1, 2, 3\}$): the challenger gives $P \leftarrow_R \mathcal{P}$ and ONE non-scheme oracle $\mathrm{Chal}(T_0, \dots, T_{r-1})$ (returning $y = F_{P, T_{r-1}}(\cdots F_{P, T_0}(z_0) \cdots)$ for fresh uniform $z_0 \leftarrow_R \{0,1\}^{128}$ on disjoint $r$-tuples); the adversary wins by outputting $(j, x')$ with $F_{P, T_{j, r-1}}(x') = y_j$.

**Proposition D4 (Eliminating `SignKey` and `Open` in Fast Visited-Only Time):**
For any adversary making at most $q_s$ signing queries (hence calling `SignKey` on at most $3 q_s$ distinct WOTS keys and `Open` on at most $16 q_s$ FORS leaves),
1. $\mathrm{InSec}^{\mathrm{a\text{-}sm\text{-}wots\text{-}ow}}(f_{\mathrm{B3}}; \xi, q_{\mathrm{key}}) \;\le\; \sum_{r=1}^{3} e(K_r + 1)\,\mathrm{InSec}^{\mathrm{a\text{-}sm\text{-}ow}^{(r)}}(f_{\mathrm{B3}}; \xi', 64 q_{\mathrm{key}})$,
   where $K_1 = 72 q_s$, $K_2 = 108 q_s$, and $K_3 = 192 q_s$!
2. $\mathrm{InSec}^{\mathrm{a\text{-}sm\text{-}ow\text{-}open}}(f_{\mathrm{B3}}; \xi, q_s, 16 q_s) \;\le\; e(16 q_s + 1)\,\mathrm{InSec}^{\mathrm{a\text{-}sm\text{-}ow}^{(1)}}(f_{\mathrm{B3}}; \xi', 16{,}384 q_s)$.
Both simulators add only $O(q_{\mathrm{key}} + q_s)$ local evaluations (still zero $2^{46}$ virtual tree!).

*Proof:*
1. For any valid WOTS+C digit vector $v \in \mathcal{S}_{64,4,72}$ ($\sum_{c=0}^{63} v_c = 72$) with cut $p_{\mathrm{cut}}(c) = 3 - v_c$:
   - $\#\{c : p_{\mathrm{cut}}(c) < 1\} = \#\{c : v_c = 3\} \le \lfloor 72 / 3 \rfloor = 24$ (so $\le 24 \cdot 3 q_s = 72 q_s = K_1$ chains across all $\le 3 q_s$ signed keys);
   - $\#\{c : p_{\mathrm{cut}}(c) < 2\} = \#\{c : v_c \ge 2\} \le \lfloor 72 / 2 \rfloor = 36$ (so $\le 36 \cdot 3 q_s = 108 q_s = K_2$ chains);
   - $\#\{c : p_{\mathrm{cut}}(c) < 3\} = \#\{c : v_c \ge 1\} \le 64$ (so $\le 64 \cdot 3 q_s = 192 q_s = K_3$ chains).
   Partition `a-sm-wots-ow` winning outputs by $r = p^* + 1 \in \{1, 2, 3\}$ (note unused keys always have $p^* = 2$, i.e., $r = 3$). For fixed $r$, set $\theta_r = 1 / (K_r + 1)$. On each `NewKey(ell, i)` and each chain $c \in [0, 63]$, draw independent $m_{\ell, i, c} \sim \mathrm{Bernoulli}(\theta_r)$: if $m = 1$, set $z_r := \mathrm{Chal}(T_{\ell, i, c, 0}, \dots, T_{\ell, i, c, r-1})$ and advance to $z_3$; if $m = 0$, sample local $z_0 \leftarrow_R \{0,1\}^{128}$ and compute $z_1, z_2, z_3$. On `SignKey(ell, i, y)`, compute $p_{\mathrm{cut}}(c) = 3 - v_c(D)$: if any chain has $m_{\ell, i, c} = 1$ and $p_{\mathrm{cut}}(c) < r$, **abort**; otherwise every $m = 0$ chain has local $z_0$ and every $m = 1$ chain has $p_{\mathrm{cut}} \ge r$ and advances forward from $z_r$ to $z_{p_{\mathrm{cut}}}$. Coupling to an unaborted real run with independent marks $m$, on every winning transcript at depth $p^* = r - 1$ (where the winning chain $(\ell^*, i^*, c^*)$ is either unsigned or has $p_{\mathrm{cut}} = r \ge r$, hence is NEVER among the $\le K_r$ chains with $p_{\mathrm{cut}} < r$), the event $\{m_{\ell^*, i^*, c^*} = 1\} \land \{\forall \text{bad } (\ell, i, c),\; m_{\ell, i, c} = 0\}$ has probability $\ge \theta_r (1 - \theta_r)^{K_r} > \frac{1}{e(K_r + 1)}$, on which the views match identically and the simulator outputs a valid `a-sm-ow^{(r)}` witness!
2. Identical Bernoulli marking with $\theta = 1 / (16 q_s + 1)$ on each leaf of `NewForest(J)`. $\square$

---

## Theorem E: Unified Necessary-Weakness Theorem & Provably Harmless $f_{\mathrm{B3}}$ Immunity Theorem

### Theorem E1 (Unified Pure Single-Call Standard-Model EUF-CMA & SUF-CMA Reduction)
Combining Theorems A, B, C, and D directly yields, for any adversary $\mathcal{A}$ running in time $\xi$, making at most $q_s \le 10^9$ adaptive signing queries on messages of length $\le L_{\max} < 2^{64}$ (chunks $C_{\max} = \max(1, \lceil L_{\max}/1024 \rceil)$, continuation depth $K_{\max} = \min(15, \max(0, \lceil L_{\max}/64 \rceil - 1))$), and any density threshold $\tau \in (0, 1)$:
$$\begin{aligned}
\mathrm{InSec}^{\mathrm{eu\text{-}cma}}(\mathrm{BLINCS\text{-}128}; \xi, q_s) \;\le\;&
  \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\mathtt{0x4/8/D}}; \xi_1, q_1) \\
& + \mathrm{InSec}^{\mathrm{mu\text{-}prf}}(f_{\mathrm{B3}}; \xi_{2,0}, q_s, Q_0)
  + \sum_{k=1}^{K_{\max}} \mathrm{InSec}^{\mathrm{mu\text{-}prf}}(f_{\mathrm{B3}}; \xi_{2,k}, q_s C_{\max}, q_s C_{\max})
  + \frac{\binom{q_s(2 C_{\max} - 2)}{2}}{2^{256}} \\
& + \mathrm{InSec}^{\mathrm{tcr}}(\mathtt{0x1\ K\_V}; \xi_{\mathrm{kv}})
  + \mathrm{InSec}^{\mathrm{sc\text{-}etcr}}(\mathrm{H\_MSG\text{-}tree} \to f_{\mathrm{B3}}; \xi_{3a}, q_s) \\
& + \Pr[\rho_{\mathrm{emp}}(S_{\mathrm{opened}}) > \tau]
  + \mathrm{InSec}^{\mathrm{sparse\text{-}hit}}_{\tau}(\mathtt{0x3\ H\_SUBSET}; \xi_{3b}, q_s) \\
& + \sum_{b \in \{16, 32, 64\}} \mathrm{InSec}^{\mathrm{sm\text{-}tcr}}_{b}(f_{\mathrm{B3}}; \xi_{4, b}, q_2)
  + \mathrm{InSec}^{\mathrm{sm\text{-}ctcr}}_{16}(f_{\mathrm{B3}}; \xi_{4d}, p_{\mathrm{ctcr}}, N_{\mathrm{wots}}) \\
& + \sum_{r=1}^{3} \mathrm{InSec}^{\mathrm{sm\text{-}ow}^{(r)}}(f_{\mathrm{B3}}; \xi_{5, r}, q_{3,\mathrm{step}})
  + \mathrm{InSec}^{\mathrm{sm\text{-}ow\text{-}open}}(f_{\mathrm{B3}}; \xi_6, q_{3,\mathrm{fors}}, 16 q_s).
\end{aligned}$$
(For SUF-CMA, add the single-call `0x2 K_1` 256-bit fixed-key second-preimage term from Corollary B2, include `0x5 FORS_LEAF` in `sm-tcr-16`, and allow $(\mu^*, \mathrm{ctr}_f^*) \notin \{(\mu_i, \mathrm{ctr}_{f,i})\}$ in `sparse-hit`.)

### Exact $f_{\mathrm{B3}}$ Register-Level Necessity Matrix
Every single term in Theorem E1 targets an exact, narrow slice of $f_{\mathrm{B3}}^{64}(h, m, t, b, d) = (s[0..7]\oplus s[8..15],\; s[8..15]\oplus h)$:

| Class | Weakened Slice of $f_{\mathrm{B3}}^{64}$ | Key $h$ (`v[0..7]`) | Message `m[0..15]` & $b$ | Counter $t$ & Flags $d$ | Output Bits Used | Type of Break Required |
|---|---|---|---|---|---|---|
| **W1a** | `0x4`/`0x8`/`0xD` | Secret $S$ | `m=0, b=0` (`0x4/8`); `v\|\|opt, b=64` (`0xD`) | $t[57{:}54] \in \{\mathtt{4,8,D}\}$, $d=27$ | **64 B** (`0x4/8`), 32 B (`0xD`) | 1-key PRF (only slice reading `s[8..15]^h`!) |
| **W1b** | `H_SALT` (Tree-PRF, $\le 16$ hops) | Secret $K_{\mathrm{salt}}$ / $cv_{j,k}$ | Arbitrary block, $b \in [0, 64]$ | $t < 2^{54}$, $d \in \{16..20, 26..28\}$ | 32 B (`s[0..7]^s[8..15]`) | Single-call `mu-PRF` |
| **W2a** | `0x1 K_V` | Semi-free $P^*$ (last 8 B fixed) | `m[0..3]` (`root`), `m[4..15]=0`, $b=16$ | Fixed $t_{\mathrm{KV}}$, $d=27$ | 32 B (`s[0..7]^s[8..15]`) | 256-b semi-free-start 2nd preimage |
| **W2b** | `H_MSG` (Tree Extraction) + `0x2` | Free-start $h^*$ (or fixed $K_v$ on `0x2`) | Message/parent block, $b \in [0, 64]$ | $t < 2^{54}$ (`0x0`) or $t_{\mathrm{K1}}$, $d \in \{16..20,26..28\}$ | 32 B (`s[0..7]^s[8..15]`) | 256-b single-call collision vs honest tree call |
| **W3a** | `0x9` (+ `0x5` SUF) | Fixed $P$ | `m[0..3]`, `m[4..15]=0`, $b=16$ | Fixed $t$, $d=27$ | **16 B** (`s[0..3]^s[8..11]`) | 128-b fixed-key, fixed-tweak 2nd preimage |
| **W3b** | `0x6`, `0xB` | Fixed $P$ | `m[0..7]`, `m[8..15]=0`, $b=32$ | Fixed $t$, $d=27$ | **16 B** (`s[0..3]^s[8..11]`) | 128-b fixed-key, fixed-tweak 2nd preimage |
| **W3c** | `0x7`, `0xA` | Fixed $P$ | Full `m[0..15]`, $b=64$ | Fixed $t$, $d=27$ | **16 B** (`s[0..3]^s[8..11]`) | 128-b fixed-key, fixed-tweak 2nd preimage |
| **W3d** | `0xC H_WOTS` | Fixed $P$ | `m[0..3]`, `m[4..15]=0`, $b=16$ | $t[63{:}21]$ fixed, $t[20{:}0]$ varies, $d=27$ | **16 B** (`s[0..3]^s[8..11]`) | 128-b fresh 21-bit counter-shifted 2nd preimage |
| **W4a** | `0x9 WOTS_CHAIN` ($r \in \{1,2,3\}$) | Fixed $P$ | `m[0..3]`, `m[4..15]=0`, $b=16$ | Sequential $t + 0,1,2$, $d=27$ | **16 B** (`s[0..3]^s[8..11]`) | **Pure-search** 1-, 2-, or 3-step chain inversion (NO `sm-ud`!) |
| **W4b** | `0x5 FORS_LEAF` | Fixed $P$ | `m[0..3]`, `m[4..15]=0`, $b=16$ | Fixed $t$, $d=27$ | **16 B** (`s[0..3]^s[8..11]`) | **Pure-search** 1-step preimage |
| **W5a/b** | `0x3 H_SUBSET` | Fixed $K_v$ | `m[0..7]` ($\mu^*$), `m[8..15]=0`, $b=32$ | $t[63{:}32]$ fixed, `v[12]`=$\mathrm{ctr}_f^*$, $d=27$ | **199 bits** (bytes `0..4, 12..31`, bit 31 ignored) | $O(q_s)$ clustering ($\rho_{\mathrm{emp}} > \tau$) OR single-call ($\le \tau$)-density target hitting |

---

### Theorem E2 (Provably Harmless Weaknesses of $f_{\mathrm{B3}}$ — Immunity & Separation Theorem)
Starting from any compression function $f_{\mathrm{B3}}^{64}$ (ideal or Theorem-E1-secure), each of the following **eight concrete catastrophic modifications** producing a completely broken compression function $\tilde{f}_{\mathrm{B3}}^{64}$ leaves BLINCS-128 EUF-CMA and SUF-CMA security **provably intact**:

1. **Total collapse of unkeyed BLAKE3 (`d < 16`, `KEYED_HASH = 0`):** Setting $\tilde{f}_{\mathrm{B3}}^{64}(h, m, t, b, d) := 0^{512}$ for all $d < 16$ destroys standard unkeyed BLAKE3 (0-query collisions/preimages), yet changes core BLINCS-128 `KeyGen`/`Sign`/`Verify` outputs by **exact $\Delta = 0$** (every core call has bit 4 of $d$ set: $d \ge 16$).
2. **Total collapse on $98.4\%$ of the counter space (`t >= 2^{58}`, plus `t[57:54] ∈ {0xE, 0xF}` and `t ∈ [2^{54}, 2^{58})` with `d ≠ 27`):** Setting $\tilde{f}_{\mathrm{B3}}^{64} := 0^{512}$ on all such inputs yields **exact $\Delta = 0$**.
3. **Total collapse of fixed-IV hashing (`h = IV_B3`):** Since $P[24..32) = \texttt{"BLINCS\textbackslash 0\textbackslash x63"} \neq \mathrm{IV}_{\mathrm{B3}}[24..32)$, $P \neq \mathrm{IV}_{\mathrm{B3}}$ deterministically; setting $\tilde{f}_{\mathrm{B3}}^{64}(\mathrm{IV}_{\mathrm{B3}}, \cdot) := 0^{512}$ changes BLINCS-128 security by at most $O(R_1 / 2^{256}) < 2^{-200}$ (exact $0$ on all $P$-keyed calls).
4. **Total collapse of the XOF second half `s[8..15] ^ h` everywhere outside `0x4`/`0x8`:** Setting $\tilde{f}_{\mathrm{B3}}^{\mathrm{hi}} := 0^{256}$ on every call with $m \neq 0$ or $b \neq 0$ or $t[57{:}54] \notin \{\mathtt{0x4}, \mathtt{0x8}\}$ yields **exact $\Delta = 0$**.
5. **Total collapse of bytes `16..31` (`s[4..7] ^ s[12..15]`) on all 7 public tree/WOTS domains `0x5..0x7, 0x9..0xC`:** Setting bytes `16..31` to $0^{128}$ on those domains yields **exact $\Delta = 0$**.
6. **Total collapse of 57 output bits (bit 31 and bytes `5..11`) on `0x3 H_SUBSET`:** Zeroing all 57 bits yields **exact $\Delta = 0$**.
7. **99.6%-advantage break of decisional `sm-ud` on `0x9 WOTS_CHAIN`:** Zeroing the top 8 bits of `0x9 WOTS_CHAIN`'s 128-bit output breaks `sm-ud` with advantage $1 - 2^{-8} = 0.996$ (vacating SPHINCS+ Theorem 17), yet by Theorem D2 BLINCS-128 retains **$\approx 120$-bit** standard-model EUF-CMA/SUF-CMA security!
8. **1-query known-message collision break on all 7 public tree/WOTS domains:** Planting $\tilde{f}_{\mathrm{B3}}(h, 0^{512}, t, b, 27) := \tilde{f}_{\mathrm{B3}}(h, 1^{8b} \parallel 0^{512-8b}, t, b, 27)$ breaks free collision resistance in 1 query on every public tree domain (`0x5..0x7, 0x9..0xC`), yet changes BLINCS-128 EUF-CMA/SUF-CMA security by at most $O(q_2 / 2^{128})$ (honest tree inputs hit $0^b$ or $1^b$ with probability $2/2^{8b} \le 2^{-127}$ per node)!
