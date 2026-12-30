#!/usr/bin/env bash
# Compile the given modules in order (default: all). Uses a prebuilt Mathlib read-only; writes only .lake/ here.
# Usage: build.sh [Module ...]   e.g. build.sh Statement Matching
set -eu
cd "$(dirname "$0")"
P=${MATHLIB_PACKAGES:?set this to the packages folder of a built Mathlib at commit d13f23b723}
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean
export PATH=$(dirname "$LEAN"):$PATH
out=$PWD/.lake/build; mkdir -p "$out/CCExt"
LEAN_PATH=$out; for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
[ $# -gt 0 ] || set -- Statement NonVacuous Relations Matching Counting Descent Main Audit
if [ "${RECHECK:-0}" != only ]; then for m in "$@"; do
  echo "== $m $(date -u +%T)"; "$LEAN" -j2 -o "$out/CCExt/$m.olean" -i "$out/CCExt/$m.ilean" "CCExt/$m.lean"
done; fi
# RECHECK=1: build, then replay each module in the kernel with leanchecker. RECHECK=only: skip the build.
# One module per process, to stay under 3 GB of memory.
if [ "${RECHECK:-0}" != 0 ]; then for m in "$@"; do
  echo "== leanchecker $m $(date -u +%T)"; leanchecker "CCExt.$m"
done; fi
echo "ALL OK $(date -u +%T)"
