#!/usr/bin/env bash
# Compile the given modules in order (default: all). Uses a prebuilt Mathlib read-only; writes only .lake/ here.
# Required: MATHLIB_PACKAGES = the "packages" folder that holds the built mathlib and its dependencies.
# Optional: LEAN_TOOLCHAIN_DIR = a Lean 4.34.1 toolchain folder (default: elan's).
# Usage: MATHLIB_PACKAGES=... build.sh [Module ...]   e.g. build.sh NoDiam.Statement
# RECHECK=1: build, then replay each module in the kernel with leanchecker, one process per module.
# RECHECK=only: skip the build.
set -eu
: "${MATHLIB_PACKAGES:?set MATHLIB_PACKAGES to the packages folder of a built Mathlib}"
cd "$(dirname "$0")"
TC=${LEAN_TOOLCHAIN_DIR:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1}
export PATH=$TC/bin:$PATH
lean --version | grep -q 'version 4\.34\.1' || { echo "need Lean 4.34.1"; exit 1; }
out=$PWD/.lake/build; mkdir -p "$out/CCExt" "$out/NoDiam"
LEAN_PATH=$out; for d in "$MATHLIB_PACKAGES"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
[ $# -gt 0 ] || set -- CCExt.Statement CCExt.NonVacuous CCExt.Relations CCExt.Matching CCExt.Counting \
  NoDiam.Statement NoDiam.Descent NoDiam.Core NoDiam.Main NoDiam.Audit
if [ "${RECHECK:-0}" != only ]; then for m in "$@"; do
  f=${m/.//}; echo "== $m $(date -u +%T)"; lean -j2 -o "$out/$f.olean" -i "$out/$f.ilean" "$f.lean"
done; fi
if [ "${RECHECK:-0}" != 0 ]; then for m in "$@"; do
  echo "== leanchecker $m $(date -u +%T)"; leanchecker "$m"
done; fi
echo "ALL OK $(date -u +%T)"
