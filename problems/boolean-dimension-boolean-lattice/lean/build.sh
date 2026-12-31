#!/usr/bin/env bash
# Compile all modules in order. Uses a prebuilt Mathlib read-only; writes only .lake/ and, with
# RECHECK=1, replay-log.txt here.
# Usage: MATHLIB_PACKAGES=<dir> ./build.sh
# MATHLIB_PACKAGES: the packages folder of a built Mathlib at commit d13f23b723 (Lean 4.34.1).
# RECHECK=1: start from an empty .lake/build, build, replay each module in the kernel with
# leanchecker, and save the log with source checksums to replay-log.txt.
set -euo pipefail
cd "$(dirname "$0")"
P=${MATHLIB_PACKAGES:?set this to the packages folder of a built Mathlib at commit d13f23b723}
LEAN=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.34.1/bin/lean
PATH=$(dirname "$LEAN"):$PATH; export PATH
out=$PWD/.lake/build
LEAN_PATH=$out; for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
mods="BDIM.Defs BDIM.Real BDIM.Split BDIM.Area BDIM.Count BDIM.Refine BDIM.Upper BDIM.Main BDIM.Numeric BDIM"
run() {
  for m in $mods; do
    f=${m//.//}; echo "== $m"
    "$LEAN" -j2 -o "$out/$f.olean" -i "$out/$f.ilean" "$f.lean"
  done
  if [ "${RECHECK:-0}" != 0 ]; then for m in $mods; do
    # BDIM holds only imports; as a leanchecker argument it would replay every submodule at once.
    [ "$m" = BDIM ] && continue
    echo "== leanchecker $m"; leanchecker "$m"; echo "passed"
  done; fi
  echo "ALL OK $(date -u +%FT%TZ)"
}
if [ "${RECHECK:-0}" = 0 ]; then mkdir -p "$out/BDIM"; run; else
  rm -rf "$out"; mkdir -p "$out/BDIM"
  { "$LEAN" --version | sed 's/, x86[^,]*//'
    echo "mathlib $(git -C "$P/mathlib" rev-parse HEAD)"
    sha256sum BDIM.lean BDIM/*.lean
    run; } 2>&1 | tee replay-log.txt
fi
