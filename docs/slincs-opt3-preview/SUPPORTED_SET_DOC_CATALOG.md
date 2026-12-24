# SLINCS / BLINCS Supported Set of Docs — Staged Update & Zombie / Unclassified Catalog (2026-12-24)

> **Staging Guarantee:** Zero mutations have been made to official `servil-software-factory/blincs-paper` (`main` @ `196261e6` or `staging` @ `9860c147`), `ShieldedLabs/blincs-paper`, or `servil-software-factory/{blincs,bench-sigs,bench-hashes}`. All updates below are staged locally for human sign-off and mirrored as interactive review previews on `jasonhadler25/blincs-drafts`.

---

## 1. The Supported Set of Docs (Defined by PR #129 & Issue #130)

The canonical Supported Set comprises **10 tracked files** in `servil-software-factory/blincs-paper` plus **2 white-box companion artifacts** aligned in Issue `#130` (with `BLINCS_WHITEBOX` now upgraded to **v4.0** in PR `#167`):

| # | Document / File | Official `main` (`196261e6`) | Official `staging` (`9860c147`) | Staged Option 3 + Design X Status (Local Preview) | Key Changes Staged |
|---|---|---|---|---|---|
| 1 | `SLINCS_DESIGN_AND_MOTIVATION.{tex,pdf}` | `v2.5` (`[8,8,14]`, 48 B VK) | `rev 2026-12-23` | **STAGED & RECOMPILED** | Option 3 + Design X (`24 B` VK, binary FORS `11×2¹²`, `Fold11`, `QuadFold64`, `H≤46`, Volatile/Persistent modes, `BLINCS_WHITEBOX v4.0` sync) |
| 2 | `BLINCS_SPEC.{tex,pdf}` | `v2.5` (`[8,8,14]`, 48 B VK) | `rev 2026-12-23` | **STAGED & RECOMPILED** | Locked Option 3 + Design X wire spec, `shape4` (`ver=1`, `has_e_hi`, `H≤46`), Carry-Forward `#3–#9`, normative `P6(a)` generic-SLINCS Keccak-1600 `Π_VK` 2-block (`≤ 40 B`) Door 3 rule, `BLINCS_WHITEBOX v4.0` cite |
| 3 | `BLINCS_SECURITY_REDUCTION.{tex,pdf}` | `v2.5` (`7532a57` Lean/HOL) | `rev 2026-12-23` + Note `000012` | **STAGED & RECOMPILED** | Explicit `v2.5` (`7532a57`) vs. Option 3 proof-scope boundary, `Π_VK` `M-SPR`, `Fold11` extraction, Three-Case Signature Exclusivity, `BLINCS_WHITEBOX v4.0` cite |
| 4 | `BLINCS_COMPARISON.{tex,pdf}` | `v2.5` (7-host `bench-sigs`) | `rev 2026-12-23` + Note `000012` | **STAGED & RECOMPILED** | Option 3 + Design X Volatile `[10,10,14]` (`5,972 B` / `515 Ver`) & Persistent `[18,13]` (`4,900 B` / `402 Ver`) counts, Apple M6 SME2 timings, R1CS `4.14M`/`5.30M` uniform (`3.36M`/`4.29M` sparse), `BLINCS_WHITEBOX v4.0` cite |
| 5 | `BLINCS_WHITEBOX.{tex,pdf}` | External link (`e51e378` v2.2) / PR `#119` (v2.1) | **Open PR `#167` (`v4.0`, Devon)** | **STAGED IN PR `#167`** (33 pp.) | Option 3 + Design X 15-row invocation map, 64-core Kissat SAT (`15/56–20/56` active G) & DL noise (`1.5–2.5r`), generic-SLINCS Keccak `Π_VK` 2-block Door 3 fix; supersedes PR `#119` & `e51e378` |
| 6 | `README.md` | Stale (`48 B`, `6,656 B`, `560 Ver`, `e51e378`) | Stale (same as `main`) | **STAGED LOCALLY** | Updated to Option 3 + Design X Volatile/Persistent metrics, Supported Set table, `BLINCS_WHITEBOX v4.0`, `slincs-sufficiency.html` |
| 7 | `docs/index.html` | Stale (`48 B`, `6,656 B`, `560 Ver`, `e51e378`) | Stale (same as `main`) | **STAGED LOCALLY** | Updated hero, summary box, 4-primitive proof details, Volatile/Persistent failure-mode bullets, Pareto `SCHEME_META`, and `BLINCS_WHITEBOX v4.0` link |
| 8 | `docs/margins.html` | Current (46 primitives, 2D AT) | Current | **VERIFIED CLEAN (NO EDIT NEEDED)** | Zero stale `48 B` / `6,656 B` / `560` / `BLINCS-128` / `e51e378` strings |
| 9 | `lean/README.md` | Stale (`e51e378` link, no Option 3 notes) | Stale | **STAGED LOCALLY** | Documents `v2.5` (`7532a57`) vs. Option 3 `BlincsVNext.lean` + Z3/Lean Volatile executable verification, updates `BLINCS_WHITEBOX v4.0` link |
| 10 | `RECEIPTS.tsv` | Anchored to `main` (`196261e6`) | Stale (pre-Option-3) | **STAGED & RECOMPUTED** | Refreshed byte lengths, SHA-256, and BLAKE3 digests across all staged files |
| 11 | `WHEN_TRAILS_ALIGN.{tex,pdf}` | PR `#119` + `devonjonte` fork (`docs/`) | Not merged | **COMPANION (CLEAN)** | 9-family signed-hull study aligned in `#130`; no Option 3 breakage |
| 12 | `docs/slincs-sufficiency.html` | `devonjonte` fork (`feat/site-m6-sign-verify`) | External link | **COMPANION (MINOR SYNC NOTE)** | Updated to 15-family 2D planar A×T reference by Devon; suggest adding 1-sentence Keccak `Π_VK` 2-block `≤ 40 B` Door 3 note |

---

## 2. Docs Outside the Supported Set — Classification Catalog

Every document outside the Supported Set across `servil-software-factory/blincs-paper` (all branches & open PRs), `ShieldedLabs/blincs-paper`, `devonjonte/blincs-paper`, `jasonhadler25/blincs-drafts`, and sibling repos is classified below as either:
- **ZOMBIE (Zombied-Back Explicitly-Deleted / Superseded Unsupported Doc)** — files previously deleted on `main` (`c7ab192`, `74d2cbe`, `05df6a6`, `32dac9c`, `709e3e4`, `2163a2e`, `1d4e397`, `18aa005`) that re-appeared on branches/forks or remain lingering as superseded legacy artifacts; or
- **NEW UNCLASSIFIED** — genuinely new documents created after PR `#129` / Issue `#130` that have never been triaged into Supported Set vs. Companion Research vs. Archive.

### A. Zombied-Back Explicitly-Deleted / Superseded Unsupported Docs

| Artifact / Path | Location | Prior Deletion / Superseding Commit | Classification & Recommended Disposition |
|---|---|---|---|
| `BLINCS144_{SPEC,SECURITY_REDUCTION}.{tex,pdf}`, `BLINCS160_{SPEC,SECURITY_REDUCTION}.{tex,pdf}`, `0x5B/0x5C/0x5D` KATs & checkers | `servil-software-factory/blincs-paper` branch `blincs-144-spec-proofs` | Explicitly deleted in `c7ab192` ("Remove obsolete 0x5B, BLINCS-144 (0x5C), and BLINCS-160 (0x5D) artifacts") | **ZOMBIE (deleted branch remnant)** — Delete stale branch after sign-off |
| `reviews/blincs_0x67_whitebox/r{1,2,3}_{editorial,scientific}_*.md` (6 files) | `devonjonte/blincs-paper` branch `feat/paper-blincs-0x67-whitebox` | `reviews/*` explicitly deleted in `74d2cbe` | **ZOMBIE (re-introduced `reviews/` tree on stale branch)** — Keep off `main`/`staging`; archive or delete branch |
| `docs/BLINCS_WHITEBOX.pdf`, `docs/WHEN_TRAILS_ALIGN.pdf` (duplicate PDFs under `docs/`) | `devonjonte/blincs-paper` branch `feat/site-m6-sign-verify` | Duplicate `docs/*.pdf` explicitly deleted in `05df6a6` (`pages.yml` copies root PDFs) | **ZOMBIE-PATTERN (fork Pages artifact)** — Acceptable on Devon's fork Pages site, MUST NOT merge into `servil-software-factory/blincs-paper/docs/` |
| `BLINCS_WHITEBOX_AND_RATIONALE.{tex,pdf}`, `BLINCS_NEXTGEN_WHITEBOX.{tex,pdf}` | `devonjonte/blincs-paper` branches `feat/paper-blincs-0x67-whitebox` & `feat/paper-blincs-nextgen-whitebox` | Superseded by `BLINCS_WHITEBOX.{tex,pdf}` v4.0 (PR `#167`) | **SUPERSEDED DRAFT** — Do not merge; delete branches once PR `#167` lands |
| `BLINCS_WHITEBOX.{tex,pdf}` v2.1 (PR `#119`) | `servil-software-factory/blincs-paper` open PR `#119` (`feat/whitebox-r2`) | Superseded by PR `#167` (`BLINCS_WHITEBOX` v4.0, Option 3 + Design X) | **SUPERSEDED OPEN PR** — Close `#119` once `#167` (and `WHEN_TRAILS_ALIGN` home) is decided |
| `blincs_0x63_kat.json`, `verify_blincs128_0x63_math.py`, `check_qrom_ledger_0x63.py`, `gen_kat.c` | `servil-software-factory/blincs-paper` (`main` & `staging`) | Superseded by `v2` (`blincs_v2_kat.json`) & Option 3 (`blincs_opt3_designx_kat.json`) | **LINGERING LEGACY (not yet deleted)** — Remove on Option 3 promotion (like `0x5F`/`0x60` in `1d4e397`/`18aa005`) |
| `blincs_kat.json`, `gen_kats_20261223.py`, `check_fors_20261223.py`, `lean/Blincs20261223/*` | `servil-software-factory/blincs-paper` (`staging` @ `9860c147`) | Pre-Option-3 `rev 2026-12-23` staging snapshot (`[8,8,14]`, 48 B VK) | **SUPERSEDED STAGING ARTIFACT** — Replace with Option 3 + Design X KATs & proofs when promoting |
| `BLINCS_0x66_BLAKE3_WHITEBOX.pdf`, `BLINCS_0x66_GENERIC_REDUCTION.pdf` | `jasonhadler25/blincs-drafts/docs/` | Superseded `0x66` pre-Option-3 drafts | **SUPERSEDED DRAFT** — Mark archival on drafts index |
| `ShieldedLabs/blincs-paper:main` (`9823330c`, 245 commits behind) | `ShieldedLabs/blincs-paper` | Diverged from `servil-software-factory/blincs-paper` (`196261e6`) | **STALE MIRROR (DO NOT MUTATE)** — Flag to user whether to fast-forward or archive |
| `servil-software-factory/blincs-48x-reference` & `servil-software-factory/bonsaix` | Standalone repos | Earlier U-FORS (`BLINCS-128-7x5`) and 160-bit `PID=0x61` BonsaiX | **ARCHIVAL SEPARATE REPOS** — Outside Supported Set |

### B. New Unclassified Docs (Created After PR #129 / Issue #130 — Need Triage)

| # | Document / Site | Location | Size / Scope | Recommended Classification |
|---|---|---|---|---|
| 1 | **`THREE_RULE_SYMMETRIC_INTERFACE.{tex,pdf}`** | `devonjonte/blincs-paper:feat/site-m6-sign-verify` (`docs/`) | 18 pp. (Dec 21): Wave 3 `(PRG, Th, MAC)`, Mix64*, rotated Keccak Door 3, 3-call Hedged-NMAC, 15-family 2D A×T | **NEW RESEARCH PAPER** — Classify: Companion Science Shelf (or merge into formal papers repo) |
| 2 | **`WHEN_WEAKER_BREAKS_FIRST.{tex,pdf}`** | `devonjonte/blincs-paper:feat/site-m6-sign-verify` (`docs/`) | 15 pp. (Dec 21): Black-box reductions vs. white-box cryptanalysis, SLINCS vs. SLH-DSA | **NEW RESEARCH PAPER** — Companion Science Shelf |
| 3 | **`THE_BIG_THREE_SAFETY_AND_SPEED.{tex,pdf}`** | `devonjonte/blincs-paper:feat/site-m6-sign-verify` (`docs/`) | 8 pp. (Dec 20): BLAKE3 vs. SHA-256 vs. SHA-3 safety, speed, RAPL energy | **NEW RESEARCH PAPER** — Companion Science Shelf |
| 4 | **`UNIFIED_CRYPTANALYSIS_THEORY.{tex,pdf}`** | `devonjonte/blincs-paper:feat/site-m6-sign-verify` (`docs/`) | 8 pp. (Dec 21): 3-mechanism symmetric hash cryptanalysis monograph + 31 Lean modules | **NEW RESEARCH PAPER** — Companion Science Shelf |
| 5 | **`SYMMETRIC_FRONTIER_CRYPTO.{tex,pdf}`** | `devonjonte/blincs-paper:feat/site-m6-sign-verify` (`docs/`) | Width law & exact algebraic structure at the symmetric frontier | **NEW RESEARCH PAPER** — Companion Science Shelf (cited by `SLINCS_DESIGN_AND_MOTIVATION`) |
| 6 | **`SLINCS_PROFILES.pdf`** | `devonjonte/blincs-paper:feat/site-m6-sign-verify` (`docs/`) | Profile sheet outside the 4-paper suite | **NEW UNCLASSIFIED** — Check if superseded by Option 3 self-describing `shape4` |
| 7 | **`docs/papers.html`**, **`docs/blincs-architecture{,-option-b}.html`**, **`docs/figures/blincs_verification_architecture*.{tex,pdf}`** | `devonjonte/blincs-paper:feat/site-m6-sign-verify` | Paper shelf index + interactive verification architecture diagrams | **NEW WEB COMPANION** — Decide whether to promote `papers.html` / architecture diagram to canonical portal |
| 8 | **17 Primitive Deep-Dive Pages (`docs/slincs-*-{attacks,stop}.html`)** | `devonjonte/blincs-paper:feat/site-m6-sign-verify` | Per-primitive attack & stop-bound drill-downs backing `slincs-sufficiency.html` | **NEW WEB COMPANION** — Group under `slincs-sufficiency.html` companion set |
| 9 | **`HEDGED_2_NMAC_ANALYSIS.{pdf,html}`** | `jasonhadler25/blincs-drafts/docs/slincs-20261220-hub/` | 7 pp. (Dec 21): 3-call vs. 4-call Hedged-NMAC black-box separations & BLAKE3 ablation | **NEW RESEARCH PAPER** — Companion Science Shelf (directly justifies Carry-Forward `#7`) |
| 10 | **`blincs-keygen-explorer/`** | `jasonhadler25/blincs-drafts/docs/` | Interactive Option 3 + Design X KeyGen / `shape4` / Volatile vs. Persistent explorer | **NEW INTERACTIVE TOOL** — Candidate to promote to official `blincs-paper` portal |
| 11 | **`blincs-pareto-explorer/`** | `jasonhadler25/blincs-drafts/docs/` | Interactive 3-way Pareto explorer | **NEW INTERACTIVE TOOL** — Candidate to consolidate with `bench-sigs` |
| 12 | **`blincs-verified-opt3-volatile/`** | `jasonhadler25/blincs-drafts/docs/` | End-to-end Z3 + Lean 4.36.0 formally verified Option 3 Volatile-only executable + release kit | **NEW FORMAL VERIFICATION RELEASE** — Candidate to link from `README.md` & `lean/README.md` |
| 13 | **`bench-sigs-opt3/`**, **`bench-hashes-20261224/`**, **`bench-sigs-20261224/`** | `jasonhadler25/blincs-drafts/docs/` | Apple M6 Option 3 + Commonware + `verified-garbage` benchmark previews | **NEW BENCHMARK PREVIEWS** — Review previews pending Devon/user decision on frozen `bench-hashes`/`bench-sigs` |
| 14 | **Open stacked reduction PRs `#142`, `#145`, `#146` & `#136`** | `servil-software-factory/blincs-paper` | Pre-Option-3 `SLINCS-s`, Master-PRG, Budget/Width reduction drafts + README link PR | **OPEN DRAFT PRs** — Triage against Option 3 + Design X unified staging branch |
| 15 | **Dec 19–23 scratch review hubs (`slincs-review*`, `pr145-146-review`, `pr146-*`, `djb-review-2367`, `dspr-review`, `reduction-*`, `slincs-scrutiny`, `slincs-20261220-hub`, `blincs-spec-2026-12-22`, `blincs-verified-lean-z3`)** | `jasonhadler25/blincs-drafts/docs/` | 16 historical draft/review hubs | **SCRATCH REVIEW ARCHIVE** — Keep strictly on `jasonhadler25/blincs-drafts` as historical provenance; never promote |
| 16 | **`servil-software-factory/blincs/docs/history/manifesto.md`** & **`audits/*`** | `servil-software-factory/blincs` | Implementation repo audit reports & history manifesto (`README.md` still `v2.5`) | **IMPL REPO DOCS** — Separate repo; update `blincs/README.md` when Option 3 Rust lands |
