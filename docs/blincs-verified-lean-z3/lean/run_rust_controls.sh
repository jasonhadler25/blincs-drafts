#!/usr/bin/env bash
# 4 Planted Rust Source Fault Controls (Zero-Ode Lean 4.36.0 + Charon/Aeneas).
# Each mutant modifies a disposable copy of blincs-rs/src/, re-extracts BlincsVerified.lean
# via Charon + Aeneas, confirms the mutant BlincsVerified.lean itself compiles, and proves
# that PrimitivesProof.lean or EndToEndVerifierProof.lean REJECTS the faulty Rust code.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/../.." && pwd)"

CHARON="${CHARON:-$(command -v charon || true)}"
AENEAS="${AENEAS:-$(command -v aeneas || true)}"
LEAN="${LEAN:-$(command -v lean || true)}"
AENEAS_LP="${AENEAS_LP:-}"

if [[ -z "$CHARON" || -z "$AENEAS" || -z "$LEAN" || -z "$AENEAS_LP" ]]; then
  echo "ERROR: CHARON, AENEAS, LEAN, and AENEAS_LP must be set." >&2
  exit 2
fi

WORK_BASE="$(mktemp -d "${TMPDIR:-/tmp}/blincs_rust_controls_XXXXXX")"
trap 'rm -rf "$WORK_BASE"' EXIT

run_one_control() {
  local name="$1"
  local rel_file="$2"
  local old_str="$3"
  local new_str="$4"
  local target_proof="$5"

  local wdir="$WORK_BASE/$name"
  mkdir -p "$wdir/crate" "$wdir/lean"
  cp -R "$ROOT_DIR/blincs-rs/Cargo.toml" "$ROOT_DIR/blincs-rs/build.rs" \
        "$ROOT_DIR/blincs-rs/src" "$ROOT_DIR/blincs-rs/kernels" "$wdir/crate/"
  [[ -f "$ROOT_DIR/blincs-rs/Cargo.lock" ]] && cp "$ROOT_DIR/blincs-rs/Cargo.lock" "$wdir/crate/"

  python3 - "$wdir/crate/$rel_file" "$old_str" "$new_str" <<'PY'
import sys
path, old, new = sys.argv[1], sys.argv[2], sys.argv[3]
src = open(path, "r", encoding="utf-8").read()
assert old in src, f"Pattern not found in {path}: {old!r}"
open(path, "w", encoding="utf-8").write(src.replace(old, new, 1))
PY

  # Re-extract BlincsVerified.lean from the mutated Rust crate
  if ! CRATE_DIR="$wdir/crate" OUT_DIR="$wdir/lean" CHARON="$CHARON" AENEAS="$AENEAS" \
      "$SCRIPT_DIR/extract_rust.sh" >"$wdir/extract.log" 2>&1; then
    echo "ERROR [$name]: extract_rust.sh failed:" >&2
    cat "$wdir/extract.log" >&2
    return 1
  fi

  cp "$SCRIPT_DIR/BlincsSpec.lean" "$SCRIPT_DIR/PrimitivesProof.lean" \
     "$SCRIPT_DIR/EndToEndVerifierProof.lean" "$wdir/lean/"
  cp "$SCRIPT_DIR/BlincsSpec.olean" "$wdir/lean/"

  # 1) Mutant BlincsVerified.lean MUST elaborate cleanly (proving rejection is semantic, not syntax!)
  if ! (cd "$wdir/lean" && LEAN_PATH="$AENEAS_LP:$wdir/lean" "$LEAN" -o BlincsVerified.olean BlincsVerified.lean) \
      >"$wdir/bv.log" 2>&1; then
    echo "ERROR [$name]: mutant BlincsVerified.lean failed to elaborate:" >&2
    cat "$wdir/bv.log" >&2
    return 1
  fi

  # 2) Target proof MUST FAIL on the mutant!
  if [[ "$target_proof" == "PrimitivesProof.lean" ]]; then
    if (cd "$wdir/lean" && LEAN_PATH="$AENEAS_LP:$wdir/lean" "$LEAN" -DwarningAsError=true \
         -o PrimitivesProof.olean PrimitivesProof.lean) >"$wdir/proof.log" 2>&1; then
      echo "FAIL [$name]: PrimitivesProof.lean ACCEPTED mutant Rust code!" >&2
      return 1
    fi
  else
    if ! (cd "$wdir/lean" && LEAN_PATH="$AENEAS_LP:$wdir/lean" "$LEAN" -DwarningAsError=true \
        -o PrimitivesProof.olean PrimitivesProof.lean) >"$wdir/prim.log" 2>&1; then
      echo "ERROR [$name]: PrimitivesProof.lean failed unexpectedly before EndToEndVerifierProof:" >&2
      cat "$wdir/prim.log" >&2
      return 1
    fi
    if (cd "$wdir/lean" && LEAN_PATH="$AENEAS_LP:$wdir/lean" "$LEAN" -DwarningAsError=true \
         -o EndToEndVerifierProof.olean EndToEndVerifierProof.lean) >"$wdir/proof.log" 2>&1; then
      echo "FAIL [$name]: EndToEndVerifierProof.lean ACCEPTED mutant Rust code!" >&2
      return 1
    fi
  fi

  local first_err
  first_err="$(grep -m1 "error:" "$wdir/proof.log" || true)"
  echo "  [LEAN-NEG] PASS rejected Rust fault [$name] ($target_proof): ${first_err:-typecheck failed}"
}

echo "=== Running 4 Planted Rust Source Fault Controls (Charon + Aeneas + Lean 4.36.0) ==="
run_one_control "blake3_rot16_to_15" \
  "src/pure_crypto.rs" \
  "s[d] = rotr32(s[d] ^ s[a], 16);" \
  "s[d] = rotr32(s[d] ^ s[a], 15);" \
  "PrimitivesProof.lean"

run_one_control "ct_eq_bytes_skip_last" \
  "src/pure_crypto.rs" \
  "while i < a.len() {" \
  "while i + 1 < a.len() {" \
  "PrimitivesProof.lean"

run_one_control "shape4_max_40_to_41" \
  "src/shape.rs" \
  "sum >= 8 && sum <= 40" \
  "sum >= 8 && sum <= 41" \
  "PrimitivesProof.lean"

run_one_control "wots_fold_tip_20_to_21" \
  "src/primitives.rs" \
  "t_wots_fold(l, pos, 20)" \
  "t_wots_fold(l, pos, 21)" \
  "EndToEndVerifierProof.lean"

echo "=== ALL 4/4 PLANTED RUST SOURCE FAULT CONTROLS REJECTED BY LEAN 4.36.0! ==="
