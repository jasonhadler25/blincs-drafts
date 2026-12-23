# BLINCS — Zero-Ode End-to-End Formally Verified Implementation & Executable

A standalone, zero-dependency Rust + ARM64 NEON implementation and CLI executable (`blincs`) for the locked **BLINCS** profile (**pure unmodified stock BLAKE3** + **21-call 3-level 4-ary `QuadFold64` `WOTS_FOLD`** + **32 B folded `FORS_PRF`/`WOTS_PRF`** + **3-call `HPRF`**), verifiable end-to-end on a local machine using **only trusted open-source tools**:

- **Lean 4.36.0 + independent `leanchecker` (+ Charon/Aeneas)** — zero-oracle formal proof of the Rust verifier and primitives all the way down to 7-round stock `BLAKE3f` (`0` axioms in extracted Rust, `0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`).
- **Z3** — direct machine-code verification of all **9** linked ARM64 NEON kernels inside the compiled `target/release/blincs` executable (`5,770` ARM64 instructions, `0` branches, `8,135` Z3 `UNSAT` obligations) plus **4** tampered-executable negative controls.
- **Standard Rust (`cargo`/`rustc`), C/NEON (`clang`), Python 3, and C++17** — zero third-party Cargo `[dependencies]`.

---

## Architecture & What Is Formally Proved

### 1. Lean 4.36.0 + `leanchecker` Zero-Oracle Source Proof (`verify/lean/`)
| Module | Role | Verification Status |
|---|---|---|
| `BlincsVerified.lean` | **81/81** transparent Rust functions extracted directly from `blincs-rs/src/` via Charon + Aeneas | **0 axioms**, passes `leanchecker BlincsVerified` |
| `BlincsSpec.lean` | Pure mathematical specification: 7-round stock `BLAKE3f`, `thash16`/`32`/`Raw32`, 9 `< 2^58` pairwise-disjoint tweak domains, 26-bit `shape4` validator, 5-call `QuadFold16`, 21-call `QuadFold64` `WOTS_FOLD` | `-DwarningAsError=true`, passes `leanchecker BlincsSpec` |
| `PrimitivesProof.lean` | Unconditional functional equivalence of extracted Rust `blake3_compress`, `thash_16`, `thash_32`, `thash_block_raw32`, `ct_eq16`, `ct_eq_bytes` (`glitch_compare_sig`), `validate_shape4_u32` (all $2^{32}$ headers), all 9 `t_*` tweaks, `pack_audit_meta`/`unpack_audit_meta` roundtrip, and 6-way `classify_audit` | `-DwarningAsError=true`, passes `leanchecker PrimitivesProof` |
| `EndToEndVerifierProof.lean` | Unconditional equivalence of `pack_quad16`, `quad_fold16` (scalar & SIMD, plus `SIMD == scalar`), 21-call `wots_fold` (scalar & SIMD, plus `SIMD == scalar`), `parse_digest` ($H \le 40$), `parse_vk_core`, mandatory `release_sig_if_verified` barrier, and fail-closed framing rejections (`verify_core_pure`, `verify_raw_with`) | `-DwarningAsError=true`, passes `leanchecker EndToEndVerifierProof` |
| `check_axioms.lean` | Prints axioms for all **40** target theorems across all proof modules | **40/40** depend ONLY on `[propext, Classical.choice, Quot.sound]` |
| `run_rust_controls.sh` | **4 planted Rust source fault controls** (BLAKE3 rot `16→15`, `ct_eq_bytes` skip last byte, `shape4` `H≤40→41`, `wots_fold` tip tweak `20→21`) | **4/4** extract cleanly and are **REJECTED** by Lean 4.36.0 |

### 2. Z3 Direct Executable Binary Verification (`verify/z3/`)
`verify/z3/z3_verify_binary.py` disassembles the actual linked `target/release/blincs` executable (`objdump`), symbolically executes its ARM64 + NEON machine code (`arm64_sym.py`), enforces straight-line constant-time execution (`0` branches, `0` external calls, AAPCS64 callee-saved register preservation), and proves functional equivalence via Z3 `UNSAT`:

| Linked ARM64 Kernel | Insns | Branches | Z3 `UNSAT` | Property Proved |
|---|---:|---:|---:|---|
| `blincs_ct_eq16` | 6 | 0 | 1 | Exact 128-bit equality, constant-time |
| `blincs_validate_shape4` | 38 | 0 | 1 | Exact 26-bit `shape4` acceptance across all $2^{32}$ words |
| `blincs_parse_x32` | 7 | 0 | 17 | Exact 16-index FORS + 40-bit hypertree position parsing |
| `blincs_thash_raw32` | 748 | 0 | 900 | 7-round stock `BLAKE3f` empty-block `32 B` output |
| `blincs_thash_16` | 906 | 0 | 892 | 7-round stock `BLAKE3f` `16 B` output, symbolic `block_len` |
| `blincs_thash_32` | 951 | 0 | 900 | 7-round stock `BLAKE3f` `32 B` output, symbolic `block_len` |
| `blincs_thash_raw32_x4` | 896 | 0 | 1,840 | 4-way NEON parallel `BLAKE3f` empty-block `32 B` |
| `blincs_thash_16_x4` | 1,099 | 0 | 1,792 | 4-way NEON parallel stock `BLAKE3f`, symbolic `block_len` |
| `blincs_thash_16_x4_mk` | 1,119 | 0 | 1,792 | 4-way NEON multi-key stock `BLAKE3f` (Crosslink batch verify) |
| **Total** | **5,770** | **0** | **8,135** | **+ 9/9 tweaks `< 2^58` & 36/36 disjoint + 4/4 tamper controls rejected** |

### 3. Independent Reference Parity & Measured Apple M6 Performance
- **100% parity** across `ref/blincs_ref.py`, `ref/blincs_ref.cpp`, `PureRustBackend`, and `NeonBackend` on `blincs-rs/tests/blincs_kat_stockb3.json`: 20 domain KATs, 5 chunk KATs, WOTS-MT CNS, 3 Core E2E (+4 subtree caches & C3 abort), 7 Annex A–C (`shape4`, `SubtreeCache`, `SlotFilter`, `AuditKey`), 6 reject shapes, and 102 negative tests (Core VK `e31a34b7...268a0300`).
- **Apple M6 (`cargo build --release --features full`, `blincs bench`):**
  - Core `[9,10,14]` KeyGen: **122.65 ms**
  - Core `[9,10,14]` Sign (cached + mandatory self-verify): **23.55 ms**
  - Core `[9,10,14]` Verify (single): **14.59 µs**
  - Core `[9,10,14]` BatchVerify (1,024 signers, 4-way multi-key NEON): **14.47 ms** (**14.13 µs/sig**)

---

## Quick Start: Local Verification & CLI Usage

### One-Command Full Verification
```bash
# Verify all 4 layers (Python+C++17 parity, Rust+CLI, Z3 binary, Lean+leanchecker)
AENEAS_LP=/path/to/aeneas-lean-path ./verify_local.sh

# Include live Charon+Aeneas re-extraction + 4 planted Rust source fault controls:
CHARON=/path/to/charon AENEAS=/path/to/aeneas AENEAS_LP=/path/to/aeneas-lean-path \
  ./verify_local.sh --controls
```

### Standalone CLI Executable (`blincs-rs/target/release/blincs`)
```bash
cd blincs-rs && cargo build --release --features full
./target/release/blincs self-test
./target/release/blincs bench
VK=$(./target/release/blincs keygen 2a2b2c2d2e2f303132333435363738393a3b3c3d3e3f40414243444546474849)
./target/release/blincs sign 2a2b2c2d2e2f303132333435363738393a3b3c3d3e3f40414243444546474849 "ctx" msg.bin msg.sig
./target/release/blincs verify "$VK" "ctx" msg.bin msg.sig
```
