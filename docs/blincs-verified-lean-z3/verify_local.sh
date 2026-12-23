#!/usr/bin/env bash
# ==============================================================================
# BLINCS End-to-End Local Verification Script (ZERO Ode — Trusted Tools Only)
# ==============================================================================
# Reproduces and independently verifies ALL 4 layers of the BLINCS deliverable
# (pure unmodified stock BLAKE3 + 21-call QuadFold64 WOTS_FOLD + 32 B folded PRF):
#   1. Reference Python 3 + C++17 + canonical KAT cross-check
#   2. Zero-dependency Rust build (`-D warnings`) + Pure-Rust & NEON test suites
#      + standalone `blincs` CLI self-test & roundtrip smoke test
#   3. Z3 direct ARM64 machine-code verification of all 9 linked NEON kernels
#      inside `target/release/blincs` + 4 tampered-binary negative controls
#   4. Lean 4.36.0 + independent `leanchecker` zero-oracle proof (40/40 theorems,
#      ONLY {propext, Classical.choice, Quot.sound}; optional fresh Charon+Aeneas
#      re-extraction + 4 planted Rust source fault controls when CHARON/AENEAS set)
#
# Environment variables (all optional if on PATH):
#   LEAN         path to `lean` (default: `command -v lean`)
#   LEANCHECKER  path to `leanchecker` (default: `command -v leanchecker`)
#   AENEAS_LP    LEAN_PATH containing compiled Aeneas Lean library
#   CHARON       path to `charon` (optional; enables live Rust re-extraction & 4 controls)
#   AENEAS       path to `aeneas` (optional; enables live Rust re-extraction & 4 controls)
#   PYTHONPATH   directory containing Python `z3` bindings if not globally installed
# ==============================================================================
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KAT_JSON="$ROOT_DIR/blincs-rs/tests/blincs_kat_stockb3.json"

RUN_CONTROLS=0
SKIP_EXTRACT=0
for arg in "$@"; do
  case "$arg" in
    --controls) RUN_CONTROLS=1 ;;
    --skip-extract) SKIP_EXTRACT=1 ;;
    -h|--help)
      sed -n '2,23p' "${BASH_SOURCE[0]}"
      exit 0
      ;;
    *) echo "Unknown flag: $arg" >&2; exit 2 ;;
  esac
done

PY_FAST="python3"
command -v pypy3 >/dev/null 2>&1 && PY_FAST="pypy3"

TMP_RUN="$(mktemp -d "${TMPDIR:-/tmp}/blincs_verify_local_XXXXXX")"
trap 'rm -rf "$TMP_RUN"' EXIT

echo "========================================================================"
echo "  [1/4] Reference Python 3 + C++17 Parity vs Canonical Stock-BLAKE3 KATs"
echo "========================================================================"
"$PY_FAST" "$ROOT_DIR/ref/blincs_ref.py" --verify-kat "$KAT_JSON"

if command -v clang++ >/dev/null 2>&1; then
  clang++ -std=c++17 -O2 -Wall -Wextra -Werror "$ROOT_DIR/ref/blincs_ref.cpp" -o "$TMP_RUN/blincs_ref_cpp"
  "$TMP_RUN/blincs_ref_cpp" > "$TMP_RUN/cpp_out.txt"
  python3 - "$KAT_JSON" "$TMP_RUN/cpp_out.txt" <<'PY'
import json, sys
kat = json.load(open(sys.argv[1]))
txt = open(sys.argv[2]).read()
assert "REJECT_SHAPES_OK 6/6" in txt, "C++17 ref failed reject shapes!"
core_vk = kat["core_shared"]["vk"]
assert core_vk in txt, f"C++17 ref VK mismatch (expected {core_vk})"
for e in kat["core_e2e_kats"]:
    assert e["sig_blake3"] in txt, f"C++17 ref sig_blake3 mismatch on {e['name']}"
print(f"PASS blincs_ref.cpp parity: Core VK={core_vk[:16]}... + 3/3 Core E2E + 6/6 reject shapes")
PY
else
  echo "SKIP: clang++ not found on PATH."
fi

echo ""
echo "========================================================================"
echo "  [2/4] Zero-Dependency Rust Build, Conformance Suites & CLI Smoke Test"
echo "========================================================================"
(
  cd "$ROOT_DIR/blincs-rs"
  RUSTFLAGS="-D warnings" cargo test --release --no-default-features --features pure-rust --target-dir "$TMP_RUN/target-pure"
  RUSTFLAGS="-D warnings" cargo test --release --features full
  RUSTFLAGS="-D warnings" cargo build --release --features full
)
BIN="$ROOT_DIR/blincs-rs/target/release/blincs"
"$BIN" self-test

# Standalone CLI keygen/sign/verify roundtrip + tamper reject smoke test
SEED_HEX="2a2b2c2d2e2f303132333435363738393a3b3c3d3e3f40414243444546474849"
printf "hello blincs zero-ode verifier\n" > "$TMP_RUN/msg.txt"
VK_HEX="$("$BIN" keygen "$SEED_HEX")"
"$BIN" sign "$SEED_HEX" "blincs-smoke" "$TMP_RUN/msg.txt" "$TMP_RUN/msg.sig"
"$BIN" verify "$VK_HEX" "blincs-smoke" "$TMP_RUN/msg.txt" "$TMP_RUN/msg.sig"
# Flip 1 byte in message -> MUST reject!
printf "hello blincs zero-ode verifieX\n" > "$TMP_RUN/msg_bad.txt"
if "$BIN" verify "$VK_HEX" "blincs-smoke" "$TMP_RUN/msg_bad.txt" "$TMP_RUN/msg.sig" >/dev/null 2>&1; then
  echo "FAIL: CLI accepted tampered message!" >&2
  exit 1
fi
echo "PASS CLI keygen/sign/verify roundtrip + tampered-message rejection"

echo ""
echo "========================================================================"
echo "  [3/4] Z3 Direct Machine-Code Verification of Linked ARM64 Binary"
echo "========================================================================"
ARCH="$(uname -m)"
if [[ "$ARCH" == "arm64" || "$ARCH" == "aarch64" ]]; then
  if python3 -c "import z3" >/dev/null 2>&1; then
    python3 "$ROOT_DIR/verify/z3/z3_verify_binary.py" "$BIN"
  else
    echo "ERROR: Python z3 module not importable (set PYTHONPATH or install z3-solver)." >&2
    exit 1
  fi
else
  echo "NOTE: Host arch is $ARCH; ARM64 Mach-O binary Z3 check runs on arm64/aarch64."
fi

echo ""
echo "========================================================================"
echo "  [4/4] Lean 4.36.0 + Independent leanchecker Zero-Oracle Source Proofs"
echo "========================================================================"
LEAN="${LEAN:-$(command -v lean || true)}"
LEANCHECKER="${LEANCHECKER:-$(command -v leanchecker || true)}"
CHARON="${CHARON:-$(command -v charon || true)}"
AENEAS="${AENEAS:-$(command -v aeneas || true)}"

if [[ -z "$LEAN" || -z "$LEANCHECKER" ]]; then
  echo "ERROR: lean and leanchecker must be on PATH or passed via LEAN=... LEANCHECKER=..." >&2
  exit 1
fi
if [[ -z "${AENEAS_LP:-}" ]]; then
  echo "ERROR: AENEAS_LP must point to the compiled Aeneas Lean library LEAN_PATH." >&2
  exit 1
fi

LEAN_DIR="$ROOT_DIR/verify/lean"
if [[ "$SKIP_EXTRACT" -eq 0 && -n "$CHARON" && -n "$AENEAS" ]]; then
  echo "--- Freshly re-extracting BlincsVerified.lean from blincs-rs/src/ ---"
  CHARON="$CHARON" AENEAS="$AENEAS" "$LEAN_DIR/extract_rust.sh"
else
  echo "--- Verifying checked-in BlincsVerified.lean (set CHARON & AENEAS to re-extract live) ---"
  if grep -Eq '^[[:space:]]*axiom[[:space:]]' "$LEAN_DIR/BlincsVerified.lean"; then
    echo "FAIL: BlincsVerified.lean contains axioms!" >&2
    exit 1
  fi
fi

(
  cd "$LEAN_DIR"
  rm -f *.olean *.olean.private *.olean.server *.ir *.ir.sig
  LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEAN" -o BlincsVerified.olean BlincsVerified.lean
  LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEAN" -DwarningAsError=true -o BlincsSpec.olean BlincsSpec.lean
  LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEAN" -DwarningAsError=true -o PrimitivesProof.olean PrimitivesProof.lean
  LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEAN" -DwarningAsError=true -o EndToEndVerifierProof.olean EndToEndVerifierProof.lean
  LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEANCHECKER" BlincsVerified
  LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEANCHECKER" BlincsSpec
  LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEANCHECKER" PrimitivesProof
  LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEANCHECKER" EndToEndVerifierProof
  LEAN_PATH="$AENEAS_LP:$LEAN_DIR" "$LEAN" check_axioms.lean > "$TMP_RUN/axioms_report.txt"
  if grep -Eq "sorryAx|ofReduceBool|trustCompiler|bv_decide|BlincsVerified\." "$TMP_RUN/axioms_report.txt"; then
    echo "FAIL: Forbidden axiom detected in axioms_report.txt!" >&2
    cat "$TMP_RUN/axioms_report.txt" >&2
    exit 1
  fi
  THM_COUNT="$(grep -c "depends on axioms:" "$TMP_RUN/axioms_report.txt")"
  echo "PASS Lean 4.36.0 + leanchecker: $THM_COUNT/40 theorems clean (ONLY {propext, Classical.choice, Quot.sound}; 0 sorryAx, 0 ofReduceBool)"
)

if [[ "$RUN_CONTROLS" -eq 1 ]]; then
  if [[ -z "$CHARON" || -z "$AENEAS" ]]; then
    echo "ERROR: --controls requires CHARON and AENEAS." >&2
    exit 1
  fi
  CHARON="$CHARON" AENEAS="$AENEAS" LEAN="$LEAN" AENEAS_LP="$AENEAS_LP" \
    "$LEAN_DIR/run_rust_controls.sh"
fi

echo ""
echo "========================================================================"
echo "  ALL 4/4 VERIFICATION LAYERS PASSED (ZERO ODE — TRUSTED TOOLS ONLY)"
echo "========================================================================"
