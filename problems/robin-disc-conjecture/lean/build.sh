#!/usr/bin/env bash
# Compile the given modules in order (default: all). Uses a prebuilt Mathlib read-only; writes only .lake/ here.
# Usage: MATHLIB_PACKAGES=<dir> build.sh [Module ...]   e.g. build.sh Defs Triangle
# MATHLIB_PACKAGES: the packages folder of a built Mathlib at commit d13f23b723 (Lean 4.34.1).
# CLEAN=1: delete earlier output first. RECHECK=1: build, then replay each module in the kernel with
# leanchecker. RECHECK=only: skip the build.
set -eu
cd "$(dirname "$0")"
P=${MATHLIB_PACKAGES:?set this to the packages folder of a built Mathlib at commit d13f23b723}
LEAN=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.34.1/bin/lean
PATH=$(dirname "$LEAN"):$PATH; export PATH
out=$PWD/.lake/build
[ "${CLEAN:-0}" = 0 ] || rm -rf "$out"
mkdir -p "$out/ROBIN"
LEAN_PATH=$out; for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
[ $# -gt 0 ] || set -- Alpha1 Defs Triangle Disc Negative Positive Bessel DiscBessel Theorem2 Main \
  Sobolev Affine Density Dense BoundaryTrace Equal Scale Final
if [ "${RECHECK:-0}" != only ]; then for m in "$@"; do
  echo "== $m $(date -u +%T)"
  "$LEAN" -j2 -o "$out/ROBIN/$m.olean" -i "$out/ROBIN/$m.ilean" "ROBIN/$m.lean"
done; fi
if [ "${RECHECK:-0}" != 0 ]; then for m in "$@"; do
  echo "== leanchecker $m $(date -u +%T)"; leanchecker "ROBIN.$m"
done; fi
echo "ALL OK $(date -u +%T)"
