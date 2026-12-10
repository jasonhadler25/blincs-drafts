Audit result: **FIX-FIRST**

I did **not** find a concrete forgery/collision bug in the **reference Python logic** for the specific hotspots you named (`K_msg/H_msg`, `v47`, `C_2` Call 2, `top_mid`, FORS width bound, `t` packing). The **main problems are spec/proof drift, unresolved wire-format details, and stale numbers/comments**.

## CRITICAL
- **None found** in the reviewed reference code.

## MAJOR

1. **`blincs_0x67_ref.py` top-level profile sizes are wrong**
   - **Location:** `/Users/jasonhadler/tmp/blincs-0x64-research/blincs_0x67_ref.py`, module docstring `Profiles:`
   - **Problem:** Docstring says:
     - B = **5,904 B**
     - F = **5,296 B**
     - S = **5,344 B**
     but `Profile.sig_bytes`, the proposal, and the KAT JSON all use:
     - B = **5,920 B**
     - F = **5,312 B**
     - S = **5,360 B**
   - **Cause:** stale pre-`top_mid` numbers; each is short by **16 B**.
   - **Fix:** update the docstring or derive sizes from `Profile.sig_bytes`.

2. **Lean/HOL proofs are not faithful to the current 0x67 spec; they still contain stale v1/0x66-era formulas**
   - **Locations:**
     - Lean: `/Users/jasonhadler/tmp/breakthrough-fB3/lean-check/Blincs128/Blincs0x67Whitebox.lean`
       - module header
       - `sigBytes0x67w16`
       - `sigBytes0x67w8`
       - `hsubset0x67_fits_256`
       - `dom0x1_payload_single_block`
       - `lazyFalsifiableBound`
     - HOL: `/Users/jasonhadler/tmp/breakthrough-fB3/hol_light/blincs_0x67_whitebox.ml`
       - `SIG_BYTES_0X67_EXACT`
       - `LAZY_FALSIFIABLE_BOUND`
   - **Problem:** these still prove/comment on obsolete facts such as:
     - `24 B pk_seed` inside the signature
     - `k = 15`
     - old `5560 B` / `6264 B` signature formulas
     - `0x1` payload = **40 B** single-block
     - `14 * ud` as the generic lazy bound
   - **Why this matters:** proposal claims “exact specification” and “formal proofs already passing”; these files are not exact for current B/F/S.
   - **Fix:** remove stale lemmas or clearly mark them historical; replace with only current B/F/S statements.

3. **The `0x1 K_msg` modeling in the proof files is plainly wrong**
   - **Locations:**
     - Lean: `dom0x1_payload_single_block`
     - HOL: `SIG_BYTES_0X67_EXACT` conjunct `24 + 16 = 40 /\ 40 <= 64`
   - **Problem:** proofs assume `0x1` hashes `pk_seed_24 || root_16` = **40 B** in one compression.
   - **Actual code/spec:** `K_msg = BLAKE3_keyed(SUITE_ID_32, R || VK)` with `R` 32 B and `VK` 64 B, so payload is **96 B** and uses **2 compressions**.
   - **Fix:** formalize the actual `R || VK` 96-byte payload and 2-compression behavior.

4. **`simd_fold_m0` is not actually proved; only a generic single linear fold is**
   - **Locations:**
     - Python: `simd_fold_m0`
     - Lean: `m0Fold_collision_witness`
     - HOL: `M0_FOLD_COLLISION_WITNESS`
   - **Problem:** the proofs cover an abstract sequential fold, but the real code is a **two-phase construction**:
     - Phase 0: per-lane folds
     - Phase 1: fold of lane outputs
   - **Gap:** no theorem composes Phase 0 + Phase 1 for the exact `simd_fold_m0` structure, counter schedule, or lane partitioning.
   - **Fix:** define the concrete `simd_fold_m0` in Lean/HOL and prove the exact collision-witness theorem for that function, not just `m0Fold`.

5. **The proof files do not formalize several spec-critical behaviors they claim to cover**
   - **Missing exact formalization of:**
     - `h_msg_0x67` bit slicing (`digest` little-endian, `J`, then `x_j`)
     - `wots_digits` ordering
     - `top_mid` split verification
     - serialization order of signature fields
   - **Locations:** same Lean/HOL files; these functions do not appear as exact models.
   - **Why this matters:** the theorems are not refinement proofs of `/Users/jasonhadler/tmp/blincs-0x64-research/blincs_0x67_ref.py`.
   - **Fix:** add formal definitions matching the Python exactly and prove equivalence/relevant invariants.

6. **Spec is not frozen enough for a bit-exact Rust/asm implementation**
   - **Location:** `/Users/jasonhadler/tmp/blincs-0x64-research/BLINCS_0x67_GITHUB_PROPOSAL.md`, Section 4 “Open Questions”
   - **Problem:**
     - canonical profile is still open (`0x67-B` vs `0x67-F` vs `0x67-S`)
     - auth-path wire order is still open (“tree-major” now, maybe “wave-major” later)
   - **Why this matters:** Section 3 says “Exact Wire Layout”, but Section 4 says key layout choices are not final.
   - **Fix:** freeze one canonical profile and one canonical auth-path order before posting as implementation-ready.

7. **The proposal does not explicitly specify the bit/byte ordering needed for independent implementations**
   - **Location:** proposal spec prose around `H_msg`, wire layout, and WOTS/FORS; code behavior is in:
     - `h_msg_0x67`
     - `wots_digits`
   - **Problem:** the code uses:
     - `digest` interpreted as **little-endian**
     - `J` = **least-significant H bits**
     - FORS indices from the next `a`-bit slices, low to high
     - WOTS message digits = **LSB-first**
     - WOTS checksum digits = **MSB-first**
   - **This is not stated clearly enough in the proposal.**
   - **Fix:** add exact pseudocode or bit diagrams matching the Python.

8. **White-box theorem commentary still mixes old state-difference stories with `v47`**
   - **Locations:**
     - Lean: `wb0x67_row0_diff_ge_130`, `wb0x67_prf_diff_ge_127`
     - HOL: `WB0X67_COMPOSITIONS`
   - **Problem:** comments still talk about old-style `Δv[0..3]` / `0x4 / 0x8 PRF` style claims, while current code’s `c1_m0` puts the varying `x`/`sk` half in **`v[4..7]`** via `P_L || (x ^ P_R)`.
   - **Fix:** purge or relabel stale lemmas/comments; keep only claims matching current `v47` placement and current domain mapping.

## MINOR

1. **KAT JSON mixes toy and production data ambiguously**
   - **Location:** `/Users/jasonhadler/tmp/blincs-0x64-research/blincs_0x67_kat.json`
   - **Problem:** `verify_comps_prod` is production-adjusted, but `verify_breakdown` is toy-top-height-3 data.
   - **Fix:** rename to `verify_breakdown_toy` or add real production per-domain breakdowns.

2. **KATs are not self-contained enough for third-party interop**
   - **Location:** same JSON
   - **Problem:** JSON gives `sig_sha256`, `R_hex`, sizes, and toy VK, but not full `sig_hex`, full messages, or explicit seed material.
   - **Fix:** include `msg_hex`, `vk_hex`, `sig_hex`, and deterministic seeds or a complete generation recipe in the JSON.

3. **Cache theorem in the proofs undercounts the root by 16 B**
   - **Locations:**
     - Lean: `cache0x67_unpruned_lt_512KiB`
     - HOL: `SIG_BYTES_0X67_EXACT` cache conjunct
   - **Problem:** `(2^15 - 1) * 16 = 524272` excludes the extra 16 B from the 32-byte root replacing a 16-byte node.
   - **Actual B internal-node cache:** **524288 B exactly** if root32 is included.
   - **Fix:** either state root excluded, or use the exact byte formula.

4. **Proposal does not enumerate the exact suite-ID constants**
   - **Location:** proposal
   - **Problem:** actual per-profile 32-byte `suite_id` values only appear in Python/JSON.
   - **Fix:** print exact constants in the spec.

5. **Silicon projections are not reproducible from the five reviewed files alone**
   - **Location:** proposal performance table
   - **Problem:** no derivation sheet/raw benchmark mapping is included in these artifacts.
   - **Fix:** publish the count-to-time derivation or benchmark appendix.

## NIT

1. **Obsolete suite-ID string in Lean**
   - **Location:** `suiteId32Len`
   - **Problem:** proves length of `"BLINCS-0x67-SUITE-ID-V1-00000000"`, not the actual B/F/S suite IDs.
   - **Fix:** replace with actual constants or remove.

2. **Proof comments still frame domain 1 as a packed-counter structured domain**
   - **Locations:** Lean/HOL comments around `packCounter64`
   - **Problem:** current code uses standard keyed BLAKE3 for `0x1/0x2`, not packed `t`.
   - **Fix:** update comments.

## Direct answers to your four checks

1. **Crypto flaws / edge cases / reduction gaps**
   - **Reference code:** no concrete break found in `K_msg/H_msg`, `v47`, `C_2` Call 2, `top_mid`, FORS width bound, or `t` packing.
   - **Formal/reduction side:** **yes, major gaps**:
     - `simd_fold_m0` two-phase composition not proved
     - `top_mid` not proved
     - `H_msg` bit slicing / WOTS checksum ordering not proved
     - several proof statements are stale/wrong for current 0x67

2. **Proposal numbers vs ref/KAT**
   - **Proposal ↔ code/KAT:** mostly consistent on current B/F/S sizes and profile parameters.
   - **Mismatch found:** `blincs_0x67_ref.py` docstring sizes are stale.
   - **Proof files:** contain multiple stale numbers/formulas.

3. **Lean/HOL faithfulness**
   - **No.** They are not faithful end-to-end to `blincs_0x67_ref.py`; they contain stale formulas and do not model several critical functions.

4. **Implementer clarity**
   - **Not yet sufficient** for a fully independent bit-exact Rust/asm implementation:
     - canonical profile unresolved
     - auth-path wire order unresolved
     - H_msg/FORS/WOTS bit ordering not explicit enough
     - KATs not self-contained

**Verdict: FIX-FIRST**
