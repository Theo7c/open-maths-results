#!/usr/bin/env bash
# Compile the given modules in order (default: all). Uses a prebuilt Mathlib read-only; writes only .lake/ here.
# Usage: MATHLIB_PACKAGES=<dir> ./build.sh [Module ...]   e.g. ./build.sh FAlg FPole
# MATHLIB_PACKAGES: the packages folder of a built Mathlib at commit d13f23b723 (Lean 4.34.1).
# RECHECK=1: build, then replay each module in the kernel with leanchecker. RECHECK=only: skip the build.
set -eu
cd "$(dirname "$0")"
P=${MATHLIB_PACKAGES:?set this to the packages folder of a built Mathlib at commit d13f23b723}
LEAN=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.34.1/bin/lean
PATH=$(dirname "$LEAN"):$PATH; export PATH
out=$PWD/.lake/build; mkdir -p "$out/DENSQ2"
LEAN_PATH=$out; for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
[ $# -gt 0 ] || set -- Core Defs Haar Master Count Integers Interval Dedekind SLoc SRing SDefs SMain \
  FAlg FPole FDefs FRing FMain FLine Main
if [ "${RECHECK:-0}" != only ]; then for m in "$@"; do
  echo "== $m $(date -u +%T)"
  "$LEAN" -j2 -o "$out/DENSQ2/$m.olean" -i "$out/DENSQ2/$m.ilean" "DENSQ2/$m.lean"
done; fi
if [ "${RECHECK:-0}" != 0 ]; then for m in "$@"; do
  echo "== leanchecker $m $(date -u +%T)"; leanchecker "DENSQ2.$m"
done; fi
echo "ALL OK $(date -u +%T)"
