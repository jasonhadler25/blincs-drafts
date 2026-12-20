#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p olean tmp
export LEAN_PATH="$PWD/olean" TMPDIR="$PWD/tmp" PATH="${LEANBIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin}:$PATH"
if ! lean -j1 -M 2600 -DwarningAsError=true -o "olean/$1.olean" "proof/$1.lean" >"olean/$1.audit" 2>&1; then
  head -75 "olean/$1.audit"; exit 1
fi
wc -l "olean/$1.audit"
