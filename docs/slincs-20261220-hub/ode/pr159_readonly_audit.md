# Read-Only Technical Audit: `servil-software-factory/blincs-paper#159` (`970f01c`)

- **Target:** `servil-software-factory/blincs-paper#159` (`docs(design): sync SLINCS_DESIGN_AND_MOTIVATION to locked zero-Double BLINCS-128 vNext`)
- **Pinned Head SHA:** `970f01c064889d7d7e5cd4eb4f355b73db82ce7a`
- **File Audited:** `SLINCS_DESIGN_AND_MOTIVATION.tex` (464 lines)
- **Mode:** Strictly read-only (zero upstream comments, reviews, or mutations).

---

## Summary Verdict

`#159` (`970f01c`) is in strong shape overall: it cleanly incorporates the Default-First Core (`[8,8,14](16,11)`, `6,656 B`, `560` Verify, `52 B` VK) + Annexes A–C, removes `BUFF` / `sEUF-CMA` / `SUF-CMA`, preserves `tab:width_law` and `WOTS-MT`/CNS, and gets Core `[8,8,14]` (`240,832` Sign, `5,079,039` KG, `560` Ver) and Annex B `[19,11](16,8)` (`4,864 B`, `402` Ver, `634,879` KG) counts exact to the single compression call.

However, independent programmatic cross-checking found **2 mathematical/factual errors**, **1 terminology lock drift**, and **2 subtle precision clarifications**:

---

## Findings (Ordered by Severity)

### 1. [Factual Error] Table 3 (`SLINCS-144` / `SLINCS-160`) Signature Sizes Contradict Section 6 Prose (`+4 B` / `+8 B`)
- **Location:** `SLINCS_DESIGN_AND_MOTIVATION.tex`, line 290 vs. Table 3 lines 300–302.
- **What the prose says (line 290):** *"keeping `nonce = 20/24/28 B` gives `R = 32/36/40 B`, so `D(32 B) || R` is `64/68/72 B`."*
- **What Table 3 prints (lines 300–302):** `SLINCS-144` Sig = `8,348 B` and `SLINCS-160` Sig = `10,172 B`.
- **Exact arithmetic:**
  - `SLINCS-144` ($n=18$, $k=18$, $a=11$, $d=3$, $L=72$, $H=30$): $\text{FORS} + \text{WOTS} + \text{HT} = 18 \cdot 12 \cdot 18 + 3 \cdot 72 \cdot 18 + 30 \cdot 18 = 3{,}888 + 3{,}888 + 540 = 8{,}316\text{ B}$.
    - With stale $R = 32\text{ B}$: $8{,}316 + 32 = 8{,}348\text{ B}$.
    - With line 290's $R = 36\text{ B}$: $8{,}316 + 36 = \mathbf{8{,}352\text{ B}}$.
  - `SLINCS-160` ($n=20$, $k=18$, $a=12$, $d=3$, $L=81$, $H=30$): $\text{FORS} + \text{WOTS} + \text{HT} = 18 \cdot 13 \cdot 20 + 3 \cdot 81 \cdot 20 + 30 \cdot 20 = 4{,}680 + 4{,}860 + 600 = 10{,}140\text{ B}$.
    - With stale $R = 32\text{ B}$: $10{,}140 + 32 = 10{,}172\text{ B}$.
    - With line 290's $R = 40\text{ B}$: $10{,}140 + 40 = \mathbf{10{,}180\text{ B}}$.
- **Fix:** Update Table 3 `Sig` column to `8,352 B` and `10,180 B` (to match `R = 36 / 40 B` stated eight lines above).

### 2. [Factual Error] Single-Layer `[8](16,8)` Cannot Achieve `10,548` Sign Compressions with `"zero cache"`
- **Location:** `SLINCS_DESIGN_AND_MOTIVATION.tex`, line 146.
- **Text:** *"Single-layer per-UTXO / multisig (`[8](16,8)` and `[8](16,9)`): `3,488 B` (`270` Ver, `79,359` KG, `10,548` Sign, zero cache) or `3,744 B` (`286` Ver, `20,788` Sign)"*.
- **Exact arithmetic:**
  - `FORS(a=8)` = $16 \cdot (128 + 256 + 255) + 5 = 10{,}229$ compressions; `FORS(a=9)` = $20{,}469$.
  - With **zero cache**, signing `[8](16,8)` must recompute the entire $h_0 = 8$ Merkle tree (`256 × 309 + 255 = 79,359` compressions) to produce the 8-node authentication path, totaling `79,359 + 10,229 + 6 = 89,594` compressions (~8.5× higher than `10,548`).
  - Achieving `~10.4k–10.5k` Sign compressions (`10,229 + 199 + 6 = 10,434` bare, or `10,552` with path check) requires caching the tiny **8 KiB** (`511 × 16 B`) layer-0 Merkle tree (`SubtreeCache`), NOT `"zero cache"`.
- **Fix:** Replace `"zero cache"` with `"8 KiB layer-0 cache"` (and reconcile `10,548` vs. `10,434`/`10,552` and `20,788` vs. `20,674`/`20,792` depending on whether the WOTS leaf/path check is included).

### 3. [Locked Terminology Drift] `Hedged-1-NMAC` Used 7 Times Instead of Locked `HedgedPRF` (`HPRF`)
- **Location:** `SLINCS_DESIGN_AND_MOTIVATION.tex`, lines `25`, `60`, `61`, `167`, `239`, `248`, `362` (plus PR body).
- **Issue:** Locked terminology (`ANTI_REQUIREMENTS.md`, `BLINCS_VNEXT_SPEC.pdf`) replaces `Hedged-1-NMAC` with `HedgedPRF` (`HPRF`).
- **Fix:** Replace all 7 occurrences of `Hedged-1-NMAC` with `HedgedPRF` (`HPRF`), except if explicitly citing the historical title/section of `[three_rule]`.

### 4. [Minor Precision] `Epoch-Pinned` `R_slot` Grinding Expected Tries (`2,048` Empty vs. `2,839` Average Across 0%–50% Fill)
- **Location:** `SLINCS_DESIGN_AND_MOTIVATION.tex`, line 147.
- **Text:** *"grinding a 32-bit `R_slot` at strictly 1 compression/try (`~2,048` expected tries, `~16 us`) to pick an unused slot in `active_epoch`."*
- **Math:** At $h_1 = 11$, landing in `active_epoch` takes $2^{11} = 2{,}048$ expected tries only when the epoch is empty. Across the `0%–50%` fill window before epoch rotation, finding an *unused* slot takes $2^{11} \cdot \frac{\ln 2}{0.5} \approx \mathbf{2{,}839}$ average tries (rising from `2,048` at 0% fill to `4,096` just before 50% rotation).
- **Fix:** Clarify `"~2,048–4,096 expected tries (~2,839 average across 0%–50% fill)"`.

### 5. [Minor Precision] Table 3 `SLINCS-144` / `SLINCS-160` Ver & Sign Counts Assume 3-Call `H_MSG` ($B \ge 128\text{ B}$)
- **Location:** `SLINCS_DESIGN_AND_MOTIVATION.tex`, lines 290 and 300–302.
- **Math:** Table 3's `Ver = 663 / 711` and `Sign = 314,112 / 449,831` are exact for 3-call $H_{\text{MSG}}$ (native on $B \ge 128\text{ B}$ backends). On 64-byte backends using the `cv_mid` pre-fold explicitly introduced on line 290, $H_{\text{MSG}}$ adds `+1` compression (`Ver = 664 / 712`, `Sign = 314,113 / 449,832`). Worth a 6-word parenthetical in Table 3's footnote (`"+1 call on 64 B backends via cv_mid"`).

---

## Verified Clean in `#159` (`970f01c`)
- **Zero** `BUFF` / exclusive-ownership / `sEUF-CMA` / `SUF-CMA` leaks.
- **Exact** Core `[8,8,14](16,11)`: `52 B` VK, `6,656 B` Sig, `560` Ver, `5,079,039` KG, `240,832` Sign.
- **Exact** Annex B `[19,11](16,8)`: `52 B` VK, `4,864 B` Sig, `402` Ver, `634,879` KG, `128.0 b` warm / `95.72 b` fail-soft floor.
- **Exact** Annex A `[8,8,10,14](16,11)`: `7,840 B` Sig, `680` Ver.
- **Exact** `K_msg` input lengths (`48/54/60 B` for $N=128/144/160$).
- **Exact** `Epoch-Pinned`, `SubtreeCache`, `SlotFilter`, `AuditKey` (`AK`), `thash_block`, `keyed_hash`, `Mix64*` naming.
