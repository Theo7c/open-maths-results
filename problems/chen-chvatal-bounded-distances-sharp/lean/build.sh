#!/usr/bin/env bash
# Standalone Lean build using this repository's matching lemma and an existing Mathlib build.
# Set MATHLIB_PACKAGES to the directory containing mathlib and its sibling dependencies.
# RECHECK=1 also replays each module with leanchecker. RECHECK=only just replays.
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_PACKAGES:?Point MATHLIB_PACKAGES at a built Mathlib packages directory}"
tc=${LEAN_TOOLCHAIN_DIR:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1}
export PATH="$tc/bin:$PATH"
lean --version | grep -q 'version 4\.34\.1' || { echo 'Expected Lean 4.34.1' >&2; exit 1; }
base=$(cd ../../chen-chvatal-bounded-distances-exponent/lean && pwd)
out=${BUILD_DIR:-$PWD/.lake/build}
export LEAN_NUM_THREADS=1
mkdir -p "$out/CCExt" "$out/Sharp"
LEAN_PATH=$out
for dir in "$MATHLIB_PACKAGES"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$dir; done
export LEAN_PATH
if [ "$#" -eq 0 ]; then
  set -- CCExt.Statement CCExt.NonVacuous CCExt.Relations CCExt.Matching CCExt.Counting \
    Sharp.Basic Sharp.Weight Sharp.Cross Sharp.Short Sharp.Fork Sharp.Aspect Sharp.Local Sharp.Descent Sharp.Main Sharp.Audit
fi
for mod in "$@"; do
  [[ "$mod" =~ ^(Sharp|CCExt)\.[[:alnum:]_]+$ ]] || { echo "Expected a named project module" >&2; exit 2; }
done
if [ "${RECHECK:-0}" != only ]; then
  for mod in "$@"; do
    f=${mod//./\/}
    src=$PWD
    if [[ $mod = CCExt.* ]]; then src=$base; fi
    echo "Compiling $mod"
    lean -j1 --root="$src" -o "$out/$f.olean" "$src/$f.lean"
  done
fi
if [ "${RECHECK:-0}" != 0 ]; then
  for mod in "$@"; do
    echo "Replaying $mod"
    leanchecker -v "$mod"
  done
fi
echo 'All requested checks passed.'
