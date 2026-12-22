# Blind Cryptographer Pre-Review Triage Memo (Claude Fable 5.2 Cold Read)

**Audit date:** 2026-12-22 (15m53s blind read-only cold review, `--no-extensions`)
**Scope audited:** `BLINCS_SECURITY_REDUCTION.tex` (PR `#15` head `2ebac26`), `BLINCS_VNEXT_SPEC.tex`, and `ANTI_REQUIREMENTS.md`.
**Note:** PRs `#13`–`#15` were **NOT modified**; all spec-only typos were fixed in `BLINCS_VNEXT_SPEC.tex` (0 Overfull / 0 Undefined), and the reduction-paper items below are staged strictly for user review & opt-in (candidate Diff #4 once PRs `#13`–`#15` are reviewed).

---

## 1. Objective Spec Typos Fixed Directly in `BLINCS_VNEXT_SPEC.tex`
All five factual errata caught by Fable 5.2's clean-room reimplementation are now fixed in `BLINCS_VNEXT_SPEC.pdf`:
1. Table 1 (`raw keyed_hash` selector): `0xxxx` → `00xxx`, and caption `[53:51]` → `[55:51]`.
2. Table 1 (`K_MSG` row): added missing `→ Mix64*` (matching all 5 implementations and KATs).
3. Table 3 (`[8], a=9` per-UTXO profile): Verify count `279` → `286` (`3 + 165 + 110 + 8 = 286`).
4. Section 4 KAT caption: documented `ctx = "blincs-vnext-kat-v1"` for Vectors 4–6 and `device_id = 0x123456 (1,193,046), count = 7` for Vector 6 so all 7/7 KATs reproduce from PDF text alone.
5. Removed legacy `(\texttt{0x4}, \texttt{0x8})` residue → `(\texttt{WOTS\_PRF}, \texttt{FORS\_PRF})`, replaced `"Unconditional 128-bit"` with `"Stateless 128-bit"`, and stated fail-closed OS RNG requirement (`ANTI_REQUIREMENTS.md #5`).

---

## 2. Candidate Opt-In Diff #4 Checklist for `BLINCS_SECURITY_REDUCTION.tex` (Awaiting User Approval)

### High-Value Mathematical Fixes (Surgical, ~1–2 sentences each)
1. **SM-TCR zero-padding typing clause (`R:617`):**
   - *Catch:* `Π_THF` accepts `{0,1}^{≤64 B}` and zero-pads with `block_len = 64`, so without requiring `|x'| = |x_i|` (or fixed per-domain input length), `x' = x || 0x00` trivially wins SM-TCR.
   - *Surgical fix (1 clause):* Add *"and `|x'| = |x_i|`"* at `R:617` (and note at `R:149` that each domain role has a single fixed input length).
2. **Sibling `N ∈ {144, 160}` `H_MSG` salt width (`R:351`):**
   - *Catch:* `R:351` mentioned `|R| ∈ {36, 40}` and an undefined pre-fold, contradicting `0x2:0 → 32 B`, wire formula `32 + n(...)`, and sizes `8,348 / 10,172 B`. With `|R| = 32 B` across all `N ∈ {128, 144, 160}`, `D || R` is `64 B` (`32 + 32 B`) for `N=128` (`|D| = 32 B`); for `N ∈ {144, 160}` where `|D| = 36/40 B`, either explicitly state the `0x1` single-call XOF / `cv_mid` tweak row OR clarify `|D| = 32 B` vs `|D| = 2n`. (Needs user decision on `N ∈ {144, 160}` `H_MSG` exact bytes!)
3. **Definition 1(1) context freshness (`R:600–606`):**
   - *Catch:* Def 1(1) writes `(u, M)` without `ctx`, whereas ITSR (`R:623–624`) distinguishes `(ctx, M)`. Add `ctx` so freshness is over `(u, ctx, M)`.
4. **HPRF (`PRF_msg`) assumption tightening (`R:765`):**
   - *Catch:* Under `(S3)` (fresh `ρ`), the salt hop only requires PRF security of `Π_PRF` + collision bound `U·C(q_s, 2)·2^{-256}` (weaker than requiring secret-key CR of `Π_msg`).
5. **Stale pre-vNext constants in untouched sections (§1, §4, §5, Tables 5–6):**
   - `48 B` VK (`R:116, 135, 1065, 1103, 1223`) → `52 B` (`52/54/56 B`).
   - `q_sk = 1 + |T|` (`R:598`) → `3 + |T|` (or `2 + |T|` matching actual `PRG_S` tuple count — verify exact count!).
   - Legacy nibble tags `0x4..0xB` (`R:154, 221, 240, 343–344, 526, 618–620, 685, 779–781, 804, 858, 1054, 1283`) → vNext role names (`WOTS_CH`, `WOTS_PRF`, `0xE`, etc.).
   - Stale `H ≤ 35` / `54-bit` (`R:512–519, 548, 856, 979–996, 1121, 1190`) → align with `H ≤ 40` / `56-bit` (or explicitly scope Theorem 1 to Core `H ≤ 35` and Annex A separately).
   - Stale `2026-12-10-r2` / `blincs_v2_kat.json` / `221 reports` (`R:61, 1010, 1034, 1122, 1311`) → vNext 22-module Lean core & 7-vector KATs.
   - `≤ 64 B` single-block message note (`R:66, 493, 572, 880, 1166, 1224, 1242`): note the 2-byte `ctxFrame` overhead (`|M| ≤ 62 - |ctx|`).

### Scope Question Requiring Explicit User Decision
- **Pre-existing `rem:suf` (`R:715–717`, `sEUF-CMA`):** Fable 5.2 confirmed **ZERO** `BUFF`, **ZERO** "stateful"/"Stateless-Safe", and **ZERO** `Hedged-1-NMAC` anywhere in PR `#15`. However, the pre-existing `BLINCS_SECURITY_REDUCTION.tex` base (PR `#12`) still contained `rem:suf` (`R:715–717`) and `MU-SUF-CMA` / Lemma 2(3) / Case 2b / `*_mu_suf_cma` Lean identifiers (`R:659, 685, 711, 746, 780–783, 1066–1079`). Because `ANTI_REQUIREMENTS.md #13` excludes `sEUF-CMA` from the main paper, user can choose either:
  - **Minimal quarantine:** Move `rem:suf` (`R:715–717`) to an appendix and add a 1-sentence footnote explaining legacy `*_suf` Lean symbol names; OR
  - **Full EUF-CMA simplification:** Drop Case 2b / Lemma 2(3) / opened-leaf `BadCol` (also halving `p_tcr`!) and re-check the Lean/HOL statements.
