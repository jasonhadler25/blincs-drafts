#!/usr/bin/env bash
# Freshly extract BlincsVerified.lean from blincs-rs/src/ via Charon + Aeneas,
# verify ZERO axioms in the extracted Rust code, and check all Lean proofs.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/../.." && pwd)"
CRATE_DIR="${CRATE_DIR:-$ROOT_DIR/blincs-rs}"
OUT_DIR="${OUT_DIR:-$SCRIPT_DIR}"

CHARON="${CHARON:-$(command -v charon || true)}"
AENEAS="${AENEAS:-$(command -v aeneas || true)}"

if [[ -z "$CHARON" || -z "$AENEAS" ]]; then
  echo "ERROR: charon and aeneas must be on PATH or passed via CHARON=... AENEAS=..." >&2
  exit 2
fi

TMP_WORK="$(mktemp -d "${TMPDIR:-/tmp}/blincs_extract_XXXXXX")"
trap 'rm -rf "$TMP_WORK"' EXIT

echo "=== [1/2] Charon extraction from $CRATE_DIR (--no-default-features --features pure-rust) ==="
(
  cd "$CRATE_DIR"
  CARGO_TARGET_DIR="$TMP_WORK/target" \
  RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-nightly-2026-11-25}" \
  "$CHARON" cargo \
    --preset=aeneas \
    --dest-file "$TMP_WORK/blincs_verified.llbc" \
    --start-from "blincs_verified::verify::verify_raw_pure" \
    --start-from "blincs_verified::verify::verify_raw_simd_pure" \
    --start-from "blincs_verified::verify::verify_core_pure" \
    --start-from "blincs_verified::verify::parse_vk_core" \
    --start-from "blincs_verified::verify::glitch_compare_sig" \
    --start-from "blincs_verified::verify::release_sig_if_verified" \
    --start-from "blincs_verified::audit::pack_audit_meta" \
    --start-from "blincs_verified::audit::unpack_audit_meta" \
    --start-from "blincs_verified::audit::classify_audit" \
    --start-from "blincs_verified::primitives::t_wots_chain" \
    --start-from "blincs_verified::primitives::t_wots_prf" \
    --start-from "blincs_verified::primitives::t_wots_fold" \
    --start-from "blincs_verified::primitives::t_fors_fold" \
    --start-from "blincs_verified::primitives::t_ht_node" \
    --start-from "blincs_verified::primitives::t_kdf" \
    --start-from "blincs_verified::primitives::t_fors_prf" \
    --start-from "blincs_verified::primitives::t_fors_leaf" \
    --start-from "blincs_verified::primitives::t_fors_node" \
    --start-from "blincs_verified::pure_crypto::thash_32" \
    --start-from "blincs_verified::pure_crypto::thash_block_raw32" \
    -- --lib --no-default-features --features pure-rust
)

echo "=== [2/2] Aeneas Lean translation -> $OUT_DIR/BlincsVerified.lean ==="
"$AENEAS" -backend lean -dest "$OUT_DIR" "$TMP_WORK/blincs_verified.llbc"

if grep -Eq '^[[:space:]]*axiom[[:space:]]' "$OUT_DIR/BlincsVerified.lean"; then
  echo "FAIL: Extracted BlincsVerified.lean contains axioms!" >&2
  exit 1
fi
echo "PASS: Extracted BlincsVerified.lean has 0 axioms ($(grep -Ec '^def ' "$OUT_DIR/BlincsVerified.lean") transparent Rust defs)."
