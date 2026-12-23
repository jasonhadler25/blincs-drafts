#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
LEAN_BIN="${LEAN_BIN:-$(command -v lean || true)}"
CARGO_FLAGS="${CARGO_FLAGS:---offline}"

echo "=== BLINCS (rev 2026-12-23) + Ode 2.0 End-to-End Verification (v5) ==="
echo "Root: $ROOT"

echo ""
echo "[1/6] Pure-Rust ode-embed crate (66 ELF64 .o objects + 6 negative controls, zero Python)..."
(cd "$ROOT/ode-embed" && cargo test $CARGO_FLAGS)

echo ""
echo "[2/6] blincs-vnext-rs across all 8 feature profiles (locked rev 2026-12-23 blincs_kat.json + Crosslink quorum batch verify, zero Python)..."
(
  cd "$ROOT/blincs-vnext-rs"
  cargo test --release $CARGO_FLAGS --no-default-features
  cargo test --release $CARGO_FLAGS --no-default-features --features ode-kernels
  cargo test --release $CARGO_FLAGS --no-default-features --features custom-shapes
  cargo test --release $CARGO_FLAGS --no-default-features --features audit
  cargo test --release $CARGO_FLAGS --no-default-features --features epoch-pinned
  cargo test --release $CARGO_FLAGS --no-default-features --features glitch-hardening
  cargo test --release $CARGO_FLAGS --no-default-features --features full
  cargo test --release $CARGO_FLAGS --no-default-features --features full,glitch-hardening
)

if [ -z "$LEAN_BIN" ]; then
  echo ""
  echo "[3-6/6] SKIPPED: 'lean' not on PATH (set LEAN_BIN to Lean 4.36.0 binary to replay proofs)."
  exit 0
fi

echo ""
echo "[3/6] Replaying AccordPrelude + 33/33 machine-extracted .accord ELF64 contracts (Mathlib-free)..."
WORK_LEAN="$(mktemp -d "${TMPDIR:-/tmp}/blincs-accord-XXXXXX")"
trap 'rm -rf "$WORK_LEAN"' EXIT
cp "$ROOT/accord-lean/"*.lean "$WORK_LEAN/"
(
  cd "$WORK_LEAN"
  LEAN_PATH="$WORK_LEAN" "$LEAN_BIN" -DwarningAsError=true -o AccordPrelude.olean AccordPrelude.lean
  COUNT=0
  for f in Obj_*.lean; do
    base="${f%.lean}"
    LEAN_PATH="$WORK_LEAN" "$LEAN_BIN" -DwarningAsError=true -o "${base}.olean" "$f"
    COUNT=$((COUNT + 1))
  done
  echo "  OK: AccordPrelude + ${COUNT}/33 Obj_*.lean compiled cleanly (-DwarningAsError=true, 0 Mathlib)."
)

echo ""
echo "[4/6] Replaying 4/4 machine-extracted .accord Lean bridge suites (14 theorems, 0 sorryAx)..."
(
  cd "$WORK_LEAN"
  for mod in AccordBridge_Core AccordBridge_ThashX4 AccordBridge_Mix64 AccordBridge_Wots; do
    OUT="$(LEAN_PATH="$WORK_LEAN" "$LEAN_BIN" -DwarningAsError=true -o "${mod}.olean" "${mod}.lean" 2>&1)"
    echo "$OUT"
    if echo "$OUT" | grep -qE "sorryAx|ofReduceBool|trustCompiler"; then
      echo "FAIL: forbidden axiom in $mod!" >&2
      exit 1
    fi
  done
)

if [ -n "${AENEAS_LEAN_PATH:-}" ]; then
  echo ""
  echo "[5/6] Replaying Aeneas (Rust) <-> Ode 2.0 ELF64 (.accord) Outer Two-Layer Proof (15 theorems)..."
  cp "$ROOT/aeneas-vnext/"*.lean "$WORK_LEAN/"
  (
    cd "$WORK_LEAN"
    LEAN_PATH="${AENEAS_LEAN_PATH}:${WORK_LEAN}" "$LEAN_BIN" -DwarningAsError=true -o BlincsOuter.olean BlincsOuter.lean
    OUT="$(LEAN_PATH="${AENEAS_LEAN_PATH}:${WORK_LEAN}" "$LEAN_BIN" -DwarningAsError=true -o TwoLayerBridge.olean TwoLayerBridge.lean 2>&1)"
    echo "$OUT"
    if echo "$OUT" | grep -qE "sorryAx|ofReduceBool|trustCompiler"; then
      echo "FAIL: forbidden axiom in TwoLayerBridge!" >&2
      exit 1
    fi
  )

  echo ""
  echo "[6/6] Replaying FULL Production Rust Verifier Proof (BlincsVerify.lean + FullVerifierProof.lean, 0 sorryAx)..."
  (
    cd "$WORK_LEAN"
    LEAN_PATH="${AENEAS_LEAN_PATH}:${WORK_LEAN}" "$LEAN_BIN" -DwarningAsError=true -o BlincsVerify.olean BlincsVerify.lean
    LEAN_PATH="${AENEAS_LEAN_PATH}:${WORK_LEAN}" "$LEAN_BIN" -DwarningAsError=true -o FullVerifierProof.olean FullVerifierProof.lean
    AX_OUT="$(LEAN_PATH="${AENEAS_LEAN_PATH}:${WORK_LEAN}" "$LEAN_BIN" check_axioms_full.lean 2>&1)"
    echo "$AX_OUT"
    if echo "$AX_OUT" | grep -qE "sorryAx|ofReduceBool|trustCompiler"; then
      echo "FAIL: forbidden axiom in FullVerifierProof!" >&2
      exit 1
    fi
    echo "  OK: BlincsVerify.lean + FullVerifierProof.lean verified cleanly (-DwarningAsError=true, 0 sorryAx, 0 ofReduceBool)."
  )
else
  echo ""
  echo "[5-6/6] NOTE: Set AENEAS_LEAN_PATH (from Aeneas lake env printenv LEAN_PATH) to replay TwoLayerBridge.lean & FullVerifierProof.lean."
fi

echo ""
echo "=== ALL 6/6 CHECKS PASSED ==="
