#!/bin/bash
# Builds this package and checks it. First time only: `lake exe cache get` (downloads a prebuilt Mathlib).
# Usage: bash check.sh [axioms-output-file]
# 1. no forbidden words in the sources, 2. lake build, warnings count as failures,
# 3. every file compiled again with -DwarningAsError=true, two at a time, 4. axiom report.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-final-axioms.txt}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
fail() { echo "FAILED: $*"; exit 1; }
start=$SECONDS
command -v lake > /dev/null || fail "lake not found; add ~/.elan/bin to PATH"
[ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ] || fail "run: lake exe cache get"
if grep -nwE 'sorry|admit|sorryAx|native_decide|unsafe|implemented_by|extern|opaque|skipKernelTC' SSEBand.lean SSEBand/*.lean ||
   grep -nE '^[^#]*\baxiom\b' SSEBand.lean SSEBand/*.lean; then fail "forbidden word"; fi
echo "sources: no forbidden words"
nice -n 19 lake build --wfail
echo "build ok, $((SECONDS - start)) s so far"
printf '%s\n' SSEBand/*.lean SSEBand.lean | nice -n 19 xargs -P 2 -I{} \
  bash -c 'lake env lean -M 4500 -DwarningAsError=true "$1" > /dev/null && echo "strict ok $1" || { echo "strict FAILED $1"; exit 1; }' _ {}
report=$(nice -n 19 lake env lean -M 4500 SSEBand.lean)
[ "$(echo "$report" | grep -c 'depends on axioms')" = 5 ] || fail "axiom report incomplete"
if echo "$report" | sed 's/.*depends on axioms: \[//; s/\]$//' | tr ',' '\n' | tr -d ' ' |
   grep -vxE 'propext|Classical.choice|Quot.sound'; then fail "non-standard axiom"; fi
echo "$report" | tee "$out"
echo "PASSED in $((SECONDS - start)) s"
