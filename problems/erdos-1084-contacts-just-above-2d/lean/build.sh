#!/usr/bin/env bash
# Compile the given modules in order (default: all in modules.txt). Uses a prebuilt Mathlib read-only; writes only .lake/ here.
# Usage: MATHLIB_PACKAGES=<dir> build.sh [Module ...]
# MATHLIB_PACKAGES: the packages folder of a built Mathlib at commit d13f23b723 (Lean 4.34.1).
# RECHECK=1: build, then replay each module in the kernel with leanchecker. RECHECK=only: skip the build.
set -eu
cd "$(dirname "$0")"
P=${MATHLIB_PACKAGES:?set this to the packages folder of a built Mathlib at commit d13f23b723}
LEAN=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.34.1/bin/lean
PATH=$(dirname "$LEAN"):$PATH; export PATH
out=$PWD/.lake/build; mkdir -p "$out/CONTACT" "$out/TA"
LEAN_PATH=$out; for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
[ $# -gt 0 ] || set -- $(cat modules.txt)
if [ "${RECHECK:-0}" != only ]; then for m in "$@"; do
  f=${m//.//}
  echo "== $m $(date -u +%T)"
  "$LEAN" -j2 -o "$out/$f.olean" -i "$out/$f.ilean" "$f.lean"
done; fi
if [ "${RECHECK:-0}" != 0 ]; then
  echo "== leanchecker $(date -u +%T)"
  # one at a time; any failure stops the script with an error
  printf '%s\n' "$@" | xargs -P 1 -I{} sh -c 'leanchecker "$1" && echo "leanchecker $1: ok"' _ {}
fi
echo "ALL OK $(date -u +%T)"
