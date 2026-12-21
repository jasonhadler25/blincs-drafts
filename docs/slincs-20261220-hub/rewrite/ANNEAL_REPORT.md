# `google/anneal` Empirical Feasibility Report

Date: 2026-12-21 · Anneal commit: `694bbfa` (v0.2.0-alpha.19 line, pinned `rustc nightly-2026-05-31` `f8a08b688`, Lean `v4.35.0`) · Host: Apple M6 (`aarch64-apple-darwin`, 12 CPUs, 16 GiB).

## Verdict: **Not usable today** for `blake3-servil-core`, `b3sum`, `blincs`, or `blincs-verify`

- **`0.0%` transitively admissible functions** on every real crate scanned with Anneal's own `anneal-corpus-scan-driver` (built cleanly from source on macOS arm64 in 6.8 s).
- **`cargo-anneal verify --manifest-path`** immediately rejects both `blincs-verify/Cargo.toml` (`table [lints]`) and `BLAKE3/Cargo.toml` (`table [workspace.lints]`) before parsing any Rust code.
- **No Tree Borrows / Stacked Borrows aliasing tracker yet** in experimental Profile v2 (`borrowTracker := none`), single-threaded, infallible allocator, no SIMD/asm/FFI, and macOS runs require `--allow-unsandboxed-elaboration` (marking any result `TAINTED`).

## `anneal-corpus-scan` Results (Real Upstream Heads)

| Crate (rev) | Type | `rustc` exit | Scanned LOC | Functions | `direct_admissible` | **`transitive_admissible`** | Unit-level hard blockers |
|---|---|---:|---:|---:|---:|---:|---|
| `blake3_servil_core` (`35d1742`) | `rlib` | `0` | `6,534` | `635` | `240` (`37.8%`, `864` LOC) | **`0` (`0.0%`)** | `crate_gate_external_deps_proc_macro`, `crate_gate_native_libs` |
| `blincs_verify` (`27445c6`, `no_std`, `0 unsafe`) | `rlib` | `0` | `720` | `85` | `37` (`43.5%`, `125` LOC) | **`0` (`0.0%`)** | `crate_gate_external_deps_proc_macro` |
| `blincs` (`27445c6`) | `rlib` | `0` | `1,306` | `159` | `35` (`22.0%`, `87` LOC) | **`0` (`0.0%`)** | `crate_gate_external_deps_proc_macro` |
| `b3sum` (`31243e6`) | `bin` | `1`* | `2,819` | `346` | `0` (`0.0%`) | **`0` (`0.0%`)** | `crate_gate_external_deps_proc_macro`, `crate_tainted_errors_and_mir_phase` |

\*`b3sum` hit `exit=1` under `RUSTC_WRAPPER` because `blake3_servil_core` lacked optimized MIR when pre-built for checking; its direct blocker counts still expose the structural mismatch: `ty_struct_packed_simd_unsafecell_ref_fields_drop` (`280`), `term_call_external_crate` (`229`), `ty_enum_with_payload_or_uninhabited_or_overaligned` (`146`), `ty_closure_or_fnptr` (`90`), `term_drop_user_impl_manually_drop_async` (`75`), `ty_param_const_generic` (`65`), `std_atomics_and_threads` (`32`).

### Top Direct Blockers on `blake3_servil_core` (635 fns) & `blincs_verify` (85 fns)
- **`blake3_servil_core`:** `term_call_external_crate` (`274`), `ty_struct_packed_simd_unsafecell_ref_fields_drop` (`251`), `ty_nested_ref_or_ref_in_pointee` (`126`), `term_call_track_caller` (`122`), `term_call_diverging_other_unsupported` (`115`), `ty_param_const_generic` (`107`), `ty_enum_with_payload_or_uninhabited_or_overaligned` (`98`), `term_call_generic_callee` (`85`), `ty_closure_or_fnptr` (`72`). Crate-level: `item_extern_ffi_and_non_rust_abi`, `item_global_asm`, `item_statics_and_static_mut`, `item_unsafe_trait_or_impl`.
- **`blincs_verify`:** Even though `blincs-verify` is `#![no_std]`, zero-alloc, and `0 unsafe`, its single dependency (`blake3-servil-core`) triggers `crate_gate_external_deps_proc_macro` on every function (including leaves like `SignetId::as_bytes`, `ct_eq_16`, `ct_eq_48`, `odd_inv_u64`, `t_fors_leaf`). Non-derive `direct_admissible`: `29/85`.

## Single-Leaf End-to-End Check (`odd_inv_u64`, 12-line `#![no_std]`)
`anneal-rustc-capture` and `cargo-anneal` built cleanly on macOS arm64 in `28.0 s`, but invoking `cargo-anneal verify` failed at phase `capture`:
1. Without rpath: `dyld: Library not loaded: @rpath/librustc_driver-c20cab87d43f5461.dylib — Reason: no LC_RPATH's found` (`install_name_tool` fails due to insufficient headerpad; requires relinking with `RUSTFLAGS="-C link-arg=-Wl,-rpath,<toolchain>/lib"`).
2. After relinking with `LC_RPATH`: `packaged Rust sysroot is missing at .../target-anneal/rust; pass --sysroot for an unbundled binary`.

## Comparison vs. Prior Aeneas Attempts
- **Aeneas** already reached production-grade proofs on real slices of `BLAKE3`, `b3sum`, `blincs`, and `git-bolt` (including dev+release MIR, generic callers, and Z3-bridged `.S` kernels), at the cost of heavy borrow-checker/iterator adaptation.
- **Anneal (today)** offers a stronger Profile v1 correspondence story (`lean-miri`-locked, scalar-only) and a Linux sandbox, but cannot admit any cross-crate call, workspace lints, global asm, SIMD, atomics, or unbundled macOS workflows — so it covers **`0.0%`** transitively on all four target crates. Revisit only after Profile v2/v3 lands Tree Borrows, multi-crate dependencies, and FFI/asm contracts.
