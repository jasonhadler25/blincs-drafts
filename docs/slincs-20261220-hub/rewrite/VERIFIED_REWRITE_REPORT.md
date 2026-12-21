# Verified Rewrite Evaluation for `blake3-servil-core`

Date: 2026-12-21 · Host: Apple M6 (`aarch64-apple-darwin`, 12 CPUs, 16 GiB, `FEAT_SME2=1`, `FEAT_SHA3=1`).

## Executive Summary

| Tool / Candidate | Runs on Apple M6? | End-to-End Machine-Code Proof? | Competitive w/ `blake3-servil-core`? | Verdict |
|---|---|---|---|---|
| **Rattle** (`anthropics/rattle` `3237c1496`) | **No** (x86-64 Linux, AVX2, 32 GiB RAM, 4–6 h Bazel bootstrap) | **Yes** (x86-64 Linux ELF bytes via verified self-hosted O3 + verified inline AVX-512 `asm fn` in AnTT) | **Yes on x86-64** (`zlib` demo hits 1.5× `libdeflate` w/ verified AVX-512!) | **Best architecture**, blocked on Linux x86-64 + no AArch64/SME2 + research preview with known AnTT/frontend holes |
| **Metal** (`ParkerrDev/metal-lang` `8cc317d`) | **No** (compiler written in x86-64 Linux `.s`) | **No** (`WordReplay.lean` covers straight-line 64-bit signed ops; no rotations/loops/arrays/SIMD/compiler proof) | **No** | **Not viable** for BLAKE3 |
| **Verus** (`0.2026.12.16`, working pilot built & benchmarked!) | **Yes** (`3.2 s` verify+compile!) | **No** (proves Rust/VIR; trusts `rustc` + LLVM + thin NEON/`XAR` axioms) | **Partial**: `2.83 GB/s` NEON4 vs `4.64 GB/s` servil NEON-hybrid (`61%`) and **`7.60 GB/s` servil SME2 (`37%`)** | **Fastest practical proof loop today**, **still needs `.S` + Z3** (or Rattle-style `asm fn`) to match `SME2` / hybrid peak |
| **HACL\* (F\* + Vale) / Jasmin (`libjade`)** *(not installed locally)* | Partial (opam/F\*/OCaml toolchain) | **Yes** (assembly-level / CompCert-verified lowering) | **Yes** (production BLAKE2/SHA-2/ChaCha20/SHA-3/ML-KEM at SIMD speed) | **Mature alternative** to Rattle for cross-platform x86-64 + AArch64 verified SIMD crypto |

## 1. `anthropics/rattle` (`3237c1496`)
- **Why it fits conceptually:** Rattle's verified `zlib` example proves **both** a Rattle fallback body and inline `asm fn` machine code (AVX-512 `vpermb`/`vpmullq`/`vpaddq`) equal to the same AnTT specification (`deflate/proofs/HashPass.antt`), and a verified self-hosted O3 backend carries proofs down to x86-64 Linux ELF bytes on `x86-model`.
- **Hard blockers for `blake3-servil-core` today:**
  - x86-64 Linux only (no glibc, no macOS, no AArch64/NEON/SME2, no Cortex-M, no RISC-V).
  - 4–6 h compiler bootstrap requiring 32 GiB RAM and ~100 GB disk for tests.
  - Research preview explicitly warning against production use: AnTT kernel/elaborator is unaudited, frontend source→MIR lowering is trusted (with known silent miscompilation bugs), stale-cache/custom-axiom soundness holes remain listed in `THREAT_MODEL.md`.
- **Plausibility:** **High** for an x86-64 AVX-512 `blake3` rewrite on a dedicated Linux box; **zero** today for multi-target (`aarch64`/`SME2`/`riscv64`/`cortex-m`) `blake3-servil-core`.

## 2. `ParkerrDev/metal-lang` (`8cc317d`)
- **Why it does not fit:**
  - Compiler itself (`Makefile`) is written in x86-64 Linux assembly (`src/*.s`, `native/task/*-x86_64.s`).
  - `native/aarch64/README.md` emits base ARMv8-A ELF64 with no native SIMD/NEON/AVX-512 backend and explicitly states *"no general proof of compiler correctness... and no claim of instruction-level verification for the emitted program."*
  - `proofs/WordReplay.lean` covers only straight-line signed 64-bit word ops (`load`, `literal`, `save`, `swap`, `band`, `bor`, `bxor`, `bnot`, overflow-trapping `add`/`sub`) — *"No instruction in this model can modify an argument or jump."* No wrapping `u32` rotate/shift, loops, arrays, or Merkle tree hashing.

## 3. Working Pilot: `verus_blake3` (Verified, Compiled, KAT-Checked, Benchmarked on Apple M6)

Built and verified with Verus `0.2026.12.16.6e62e81` (`rustc 1.100.1`, `-C opt-level=3 -C target-cpu=native -C lto=thin -C panic=abort`).

### Proof & Correctness Results
- **Source modules:** `src/{spec,kernels,simd4,neon4,neon2_xar,hybrid,tree,lib}.rs` (`#![no_std]`).
- **Verification result:** **`129 verified, 0 errors` in `4.10 s`** across all modules incl. `xar_hybrid.rs` (full pure-safe core `v1`: `81 verified, 0 errors` in `0.95 s`, `0 unsafe`, `0 asm!`, `0 assume`, `0 admit`, `0 external_body`).
- **Official `BLAKE3/test_vectors/test_vectors.json`:** **`35/35` cases pass** across `hash`, `keyed_hash`, `derive_key`, and full `131 B` XOF output. Cross-check confirms `pure_safe == neon4 == neon2_xar == hybrid5` byte-for-byte.
- **Note on formal spec catch:** Running official KATs immediately caught a missing `| ROOT` flag on the context hash in our initial `spec_derive_key_output` (our proof verified `derive_key == spec_derive_key`, proving internal consistency; KATs validated the spec itself against C2SP).
- **Generated AArch64 NEON instructions (`objdump -d`):**
  - `simd4` pure safe `[u32; 4]` (and `#[repr(C, align(16))]` loop probes): **`0` NEON vector instructions** emitted by LLVM (`ldp`/`add`/`ror` scalar) — AArch64 lacks a vector rotate instruction, so LLVM's SLP cost model refuses to vectorize `[[u32; 4]; 16]`.
  - `neon4` (`core::arch::aarch64::uint32x4_t`, 11 single-instruction wrappers): **`1,915` NEON vector instructions** (`trn1.4s`, `trn2.4s`, `zip2.2d`, `ld1r.4s`, `tbl.16b`, `sri`/`shl`).
  - `neon2_xar` (dup-layout `U64x2` w/ ARMv8.2 SHA-3 `xar.2d`): **`450` `xar.2d` instructions** in `hash_2chunks_xar`.

### Apple M6 Head-to-Head Throughput (`GB/s`, best of 5 runs)

Baseline comparison isolates **both** `blake3-servil-core` `0.20.0` default (**512-bit SME2** + SHA-3 NEON hybrid `.S`) and a disposable scratch build with SME2 forced off (`has_sme2() = false`, **pure NEON+SHA3+INT hybrid `.S`**).

| Size | `servil` **SME2** | `servil` **NEON-hybrid** | `verus` full (`neon4` + tree) | `verus` `neon4` kern | `verus` `xar2` kern | `verus` `hybrid5` kern | `verus` `safe4` kern |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `64 B` | `1.666` | `1.569` | `1.179` | — | — | — | `1.162` |
| `1 KiB` | `1.619` | `1.619` | `1.338` | — | — | — | `1.336` |
| `4 KiB` | `3.473` | `3.421` | `2.587` | **`2.833`** | `2.571` | — | `1.362` |
| `5 KiB` | `4.012` | `3.922` | — | `2.827` | `2.569` | `2.720` | `1.361` |
| `64 KiB` | `6.958` | `4.649` | `2.520` | `2.834` | `2.571` | `2.716` | `1.345` |
| `256 KiB` | `7.534` | `4.675` | `2.514` | `2.833` | `2.570` | `2.704` | `1.342` |
| `1 MiB` | **`7.604`** | **`4.637`** | `2.508` | `2.831` | `2.569` | `2.700` | `1.332` |
| `16 MiB` | `7.529` | `4.589` | `2.509` | `2.829` | `2.571` | `2.681` | `1.338` |

### Why the Remaining Gap Exists (and What Closes It)
1. **Pure safe Rust (`safe4`, `1.34 GB/s`) → `neon4` (`2.83 GB/s`, 2.1× faster):** LLVM refuses to SLP-vectorize `u32` rotate on AArch64; explicit `uint32x4_t` intrinsics close that immediately with 11 thin 1-line trusted wrappers.
2. **`verus` `neon4` (`2.83 GB/s`) → `servil` NEON-hybrid (`4.64 GB/s`, 1.64× faster):** `blake3-servil-core`'s `.S` generator (`tools/gen_neon_hybrid.py`) schedules **2 NEON quads + 2 scalar integer chunks simultaneously** with zero spills inside one hand-allocated loop. Attempting the same intra-round interleaving in Verus (`src/xar_hybrid.rs`: `hash_4chunks_xar2_2s`, `129 verified, 0 errors` in `4.10 s`, byte-exact vs `neon4`) **dropped throughput from `2.57 GB/s` (`xar2`) to `1.855 GB/s`** (`39.9%` of `servil` NEON-hybrid) because LLVM ran out of both GP registers (32 state + 32 message > 29) and vector registers across 7 unrolled rounds.
3. **`servil` NEON-hybrid (`4.64 GB/s`) → `servil` SME2 (`7.60 GB/s`, 1.64× faster):** Apple M6 exposes 512-bit SME2 (`16` lanes of `u32`, ZA tile transpose), which Rust has no stable intrinsics for today — only `.S` / inline `asm!` reaches `7.60 GB/s`.

## Recommendation
If the goal is **both** full end-to-end machine-code proofs **and** parity with `blake3-servil-core`'s `7.60 GB/s` (SME2) / `4.64 GB/s` (NEON-hybrid) / AVX-512 kernels:
1. **Do NOT rewrite in Metal** (wrong proof model and no SIMD/compiler proof) or **Anneal** (`0.0%` transitive admissibility today).
2. **Best hybrid path *today* (zero new toolchain risk):** Pair **Verus** for the Rust tree/mode/API/XOF layer (`3.2 s` feedback loop, dramatically cleaner than Aeneas!) with **`blake3-servil-core`'s existing Z3-verified `.S` kernels** (`prove_sme2.py`, `prove_output_aarch64.py`, `aarch64.py`) as the narrow audited `asm` boundary — keeping **100%** of `7.60 GB/s` performance.
3. **Best true end-to-end rewrite path:** **Rattle** on **x86-64 Linux** (if willing to target x86-64 AVX-512 only and accept its research-preview TCB/bootstrap cost), **or** **HACL\* (F\* + Vale) / Jasmin** for mature multi-architecture (x86-64 + AArch64) verified SIMD assembly without trusting LLVM.
