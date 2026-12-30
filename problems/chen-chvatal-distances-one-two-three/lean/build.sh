#!/usr/bin/env bash
# Build all modules from scratch and (RECHECK=1) replay each in the kernel with leanchecker.
# Required: MATHLIB_PACKAGES = packages folder of a built Mathlib at commit d13f23b723b8a846827a245b89c10fc7d3f11612. Lean 4.34.1.
set -eu
: "${MATHLIB_PACKAGES:?set MATHLIB_PACKAGES}"
cd "$(dirname "$0")"
export PATH=${LEAN_TOOLCHAIN_DIR:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1}/bin:$PATH
out=$PWD/.lake/build; rm -rf "$out"; mkdir -p "$out/CC123"
LP=$out; for d in "$MATHLIB_PACKAGES"/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
ORDER="Basic Growth Expand Pure Front Cfgs FrontData Table1 Table2 Table3 Table4 Table5 Table6 Table7 Table8 Table9 Table10 Table11 Small7 Small8a Small8b Tree Small Main Statement AxiomCheck"
for m in $ORDER; do echo "== $m $(date -u +%T)"; lean -j2 -o "$out/CC123/$m.olean" -i "$out/CC123/$m.ilean" "CC123/$m.lean"; done
if [ "${RECHECK:-0}" != 0 ]; then for m in $ORDER; do echo "== leanchecker $m"; leanchecker "CC123.$m"; done; fi
echo "ALL OK $(date -u +%T)"
