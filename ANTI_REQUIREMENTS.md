# SLINCS & BLINCS — Catalog of Non-Goals and Anti-Requirements

Explicit scope boundaries for **SLINCS** (the generic stateless hash-based signature family) and **BLINCS-128** (the keyed-BLAKE3 instantiation, locked pre-freeze target `blincs-128-vnext-2026-12-21-final`). Items on this list are intentionally ruled out so they cannot bloat the specification, distort security/efficiency trade-offs, or complicate formal verification.

> **Guiding Default-First Principle:** The default profile (`BLINCS-128`, `[8,8,14]`, `a = 11`, `q = 10⁹` signatures/key, `6,656 B` signature, `52 B` VK, unconditional 128-bit stateless security) must be safe and obvious to use without learning or implementing any optional annex. Security and usability come before standards-body bureaucracy.

---

## Explicit Anti-Requirements (DO NOT target, optimize for, or complicate Core around)

| # | Non-Goal / Anti-Requirement | Engineering and Security Rationale |
|---|---|---|
| **1** | **Legacy wire or migration compatibility** | Clean-slate architecture; zero complexity spent supporting deprecated revisions (`0x5F`–`0x67`, `r2`) or carrying version-migration bridges. |
| **2** | **Penalizing `SLINCS-128` for sibling profiles or alternate hash primitives** | `SLINCS-144` and `SLINCS-160` are defined cleanly, but nothing in `SLINCS-128` / `BLINCS-128` may be enlarged, slowed, or parameterized to accommodate wider nodes, SHA-2 / SHAKE / BLAKE2b, or variable Winternitz `w` / tree arity. |
| **3** | **Squeezing verifying keys below their natural size** | Carrying the 32-byte public seed `P` directly in `VK = P \|\| root \|\| shape4` (`52 B` at `N = 128`) eliminates a verifying-key KDF call on every Verify and R1CS proof while keeping `U = 10¹⁵` public-seed collisions `< 2⁻¹⁵⁷·³⁴`. |
| **4** | **Requiring optional annexes in the Core default API or catering to standards-body bureaucracy** | Minimal pure-mode context framing (`0x00 \|\| u8(\|ctx\|) \|\| ctx \|\| M`, default `ctx = ""`) is included for clean domain separation, but Core default callers must never need to understand, configure, or implement optional Annex A (custom `shape4`), Annex B (`Epoch-Pinned` `SubtreeCache` / `SlotFilter`), or Annex C (`AuditKey`). Prioritize real security and usability over committee check-boxes. |
| **5** | **Deterministic production signing or unverifiable compiler-level zeroization mandates** | Production signing is hedged-only via the three-call `HedgedPRF` (`HPRF`) with fail-closed OS RNG abort (test vectors supply explicit `opt_rand` without shipping a deterministic production mode). Avoid unverifiable compiler-level zeroization `MUST`s. |
| **6** | **Adaptive user-corruption (`MU-Corr`) reduction machinery** | Every user draws an independent random keypair; generic adaptive-corruption reductions across `U` users incur a factor-`U` (`≈ 2⁴⁹·⁸`) guessing loss and proof bloat. State static multi-user security plainly. |
| **7** | **Monolithic full-scheme random-oracle / QROM tree proofs** | The standard-model reduction uses zero rewinding and zero random-oracle programming, so it already holds directly against quantum adversaries. Pair it cleanly with white-box quantum circuit costing (`BLINCS_WHITEBOX`) and keep classical ideal-hash FORS occupancy analysis separate. |
| **8** | **Heavy formal non-uniform presampling (`AI-QROM`) appendices** | A fresh 256-bit uniform `P` per user yields a cross-key precomputation scale of `2²⁰⁶·²` at `U = 10¹⁵`; state this simple bound plainly rather than carrying a heavy presampling appendix. |
| **9** | **Optimizing R1CS circuits for `\|M\| > 64 B`** | SNARK / R1CS verification targets short fixed digests (`≤ 64 B`); do not complicate circuit designs for multi-megabyte streaming inputs. |
| **10** | **Prime-field SNARK, word-shift, or microsecond CPU-verify trade-offs** | Prioritize packed 64-bit binary-field ($\mathbb{F}_2$) R1CS verification and flat signing over prime-field algebraic hashes, Binius64-specific word shifts, or desktop CPU-verify tweaks that hurt wire size or simplicity. |
| **11** | **`2⁶⁴` per-key signing lifetime in the Core default** | Eliminate unused `2⁶⁴` overhead while keeping generous `10×` / `100×` overrun headroom past `q = 10⁹` (`> 64` bits classical idealized FORS coverage at `10¹¹` signatures). Optional Annex A `shape4` supports up to `H = 40` (`~1.1 × 10¹²` signatures/key); deployments needing `2⁶⁴` signatures/key without key rotation should use FIPS 205 SLH-DSA. |
| **12** | **Lookup / ROM tables (`0 B` tables), mandatory Core grinding retries, or verifier security-floor inference** | On-the-fly Combinatorial Number System (CNS) arithmetic keeps verifiers table-free and constant-work (`560` calls in Core). Core default signing is flat (`ctr = 0`, zero grinding). Inferring a signer's security floor on the verifier side is impractical and meaningless (outside observing an explicit signature-budget exceedance). |
| **13** | **Strong unforgeability (`sEUF-CMA`) and `BUFF` properties in the main paper** | `MU-EUF-CMA` is the sole security target of the main reduction. Neither `sEUF-CMA` (non-malleability) nor `BUFF` (exclusive ownership / message-bound / non-resignability) may appear in or burden the main paper — if analyzed at all, they belong strictly in an optional appendix. Protocols needing unique identifiers derive them from the signed message, never from signature bytes. |
| **14** | **Multi-core / batch-verify wire compromises or non-crash-only shutdown machinery** | Keep wire formats simple and implementations crash-only. Optional Annex B caches (`SubtreeCache` / `SlotFilter`) live strictly in volatile RAM and wipe-and-resample fresh OS entropy on startup or `fork()` / VM-snapshot events (never persisted to disk). |

---

## Clarifications: Explicitly Kept IN Scope (Not Anti-Requirements)

- **Default unconditional 128-bit stateless security** at `q = 10⁹` signatures/key across `U = 10¹⁵` users (`[8,8,14]`, `a = 11`, `6,656 B`), with `≥ 64`-bit idealized FORS coverage at `100×` overrun (`10¹¹`).
- **Generic `SLINCS-N`** (`N ∈ {128, 144, 160}`) standard-model reduction (`SM-DSPR`-free, CR-free) over generic `(Π_PRF, Π_THF, Π_msg)`, plus the `BLINCS-128` concrete keyed-BLAKE3 + `Mix64*` instantiation.
- **Both short-message (`SLINCS-s`) and arbitrary-length messages**, via 3-call `HedgedPRF` (`HPRF`) and 3-step `H_MSG` (`0xC:0 → D → 0x1:0`, zero collision resistance on `Π_msg`).
- **Optional Annexes A–C** (custom self-describing `shape4`, volatile-RAM `Epoch-Pinned` signing, and read-only `AuditKey` viewing key), quarantined outside the Core default API.
- **Machine-checked formal verification** (Mathlib-free Lean 4 + HOL Light for security proofs/invariants, and Aeneas/Lean 4 refinement proofs for production Rust).
- **White-box `BLAKE3f` cryptanalysis & physical CRQC costing** (`drat-trim` SAT bounds and Bernstein–Lange `AT` quantum gate/surface-code costing in `BLINCS_WHITEBOX`).

---

*See also: [`SUPPORTED_DOCUMENTS.md`](SUPPORTED_DOCUMENTS.md) for the complete inventory of supported papers, review PRs, proofs, and reference implementations.*
