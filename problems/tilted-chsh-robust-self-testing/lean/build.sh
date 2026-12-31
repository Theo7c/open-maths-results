#!/usr/bin/env bash
# Compile every module in dependency order. Uses a prebuilt Mathlib read-only; writes only .lake/ here. Needs make.
# Usage: MATHLIB_PACKAGES=<dir> [RECHECK=1] ./build.sh
# MATHLIB_PACKAGES: the packages folder of a built Mathlib at commit d13f23b723 (Lean 4.34.1).
# RECHECK=1: delete earlier output, build all, then replay each module in the kernel with leanchecker.
# JOBS: modules handled at the same time (default 1; two at once needed more than 3 GB of memory).
set -euo pipefail
cd "$(dirname "$0")"
P=${MATHLIB_PACKAGES:?set this to the packages folder of a built Mathlib at commit d13f23b723}
PATH=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.34.1/bin:$PATH; export PATH
out=$PWD/.lake/build
[ "${RECHECK:-0}" = 0 ] || rm -rf "$out"
mkdir -p "$out/TCHSH"
LEAN_PATH=$out; for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$d; done; export LEAN_PATH
mods=$(for f in TCHSH/*.lean; do basename "$f" .lean; done)
lean --version; echo "$(echo "$mods" | wc -l) modules"
sha256sum TCHSH.lean TCHSH/*.lean

# one step: run a command, print its output in one piece, fail if it fails
step() {
  local name=$1 log rc=0; shift; log=$(mktemp)
  "$@" >"$log" 2>&1 || rc=$?
  { echo "== $name exit $rc $(date -u +%T)"; grep -E "error|depends on axioms|sorry" "$log" || true; } | cut -c1-300
  rm -f "$log"; return $rc
}
export -f step
{
  printf 'SHELL := bash\nall:%s\n' "$(for m in $mods; do printf ' .lake/build/TCHSH/%s.olean' "$m"; done)"
  for m in $mods; do
    deps=$(sed -n 's/^import TCHSH\.\([A-Za-z0-9_]*\).*/.lake\/build\/TCHSH\/\1.olean/p' "TCHSH/$m.lean" | tr '\n' ' ')
    printf '.lake/build/TCHSH/%s.olean: TCHSH/%s.lean %s\n\t@step %s lean -j1 -o $@ TCHSH/%s.lean\n' "$m" "$m" "$deps" "$m" "$m"
  done
} > "$out/Makefile"
make -j"${JOBS:-1}" -f "$out/Makefile" all
if [ "${RECHECK:-0}" != 0 ]; then
  echo "$mods" | xargs -P "${JOBS:-1}" -I{} bash -c 'step "leanchecker {}" leanchecker TCHSH.{}'
fi
echo "ALL OK $(date -u +%T)"
