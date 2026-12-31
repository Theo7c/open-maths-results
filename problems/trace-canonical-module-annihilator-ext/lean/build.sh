#!/usr/bin/env bash
# Compile the given modules in order (default: all). Uses a prebuilt Mathlib read-only; writes only .lake/ here.
# Usage: MATHLIB_PACKAGES=<dir> ./build.sh [Module ...]   e.g. ./build.sh CRIT.ThmA CRIT.ThmB
# MATHLIB_PACKAGES: the packages folder of a built Mathlib at commit d13f23b723 (Lean 4.34.1).
# RECHECK=1: build, then replay each module in the kernel with leanchecker. RECHECK=only: skip the build.
set -eu
cd "$(dirname "$0")"
P=${MATHLIB_PACKAGES:?set this to the packages folder of a built Mathlib at commit d13f23b723}
LEAN=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.34.1/bin/lean
PATH=$(dirname "$LEAN"):$PATH; export PATH
out=$PWD/.lake/build; mkdir -p "$out/TRACE216" "$out/CRIT"
LEAN_PATH=$out; for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
[ $# -gt 0 ] || set -- TRACE216.Defs TRACE216.ExtLem TRACE216.Dual TRACE216.Canon TRACE216.Canon2 TRACE216.Core1 \
  TRACE216.Gor TRACE216.Ring2 TRACE216.Loc2 TRACE216.Ring1 TRACE216.Part1 TRACE216.Transpose \
  TRACE216.Part2 TRACE216.Main CRIT.ExtTools CRIT.Stable CRIT.Local CRIT.Prime CRIT.Canonical \
  CRIT.ThmA CRIT.LocalSD CRIT.ThmB CRIT.ThmC CRIT.Criterion CRIT.Ser CRIT.ExTools CRIT.ExLem \
  CRIT.Normal CRIT.ExFive CRIT.X2 CRIT.ExFour CRIT.ExOneTwo CRIT.Layers CRIT.ExSix CRIT.ExSixB \
  CRIT.ExThree CRIT.LowDim CRIT.Final
if [ "${RECHECK:-0}" != only ]; then for m in "$@"; do
  f=${m/.//}; echo "== $m $(date -u +%T)"
  "$LEAN" -j2 -o "$out/$f.olean" -i "$out/$f.ilean" "$f.lean"
done; fi
if [ "${RECHECK:-0}" != 0 ]; then for m in "$@"; do
  echo "== leanchecker $m $(date -u +%T)"; leanchecker "$m"
done; fi
echo "ALL OK $(date -u +%T)"
