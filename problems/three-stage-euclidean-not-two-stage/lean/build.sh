#!/usr/bin/env bash
# Compile Statement, Steps, Extend and Proof, then replay them with leanchecker. Writes only .lake/ here.
# MATHLIB_DIR: a built Mathlib checkout at commit 0df444a360eaa60ab8c11dca51a86af692955474 (Lean 4.33.1).
set -eu
cd "$(dirname "$0")"
M=${MATHLIB_DIR:?set this to a built Mathlib checkout at commit 0df444a360}
BIN=$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin
export PATH=$BIN:$PATH
out=$PWD/.lake/build; mkdir -p "$out"
LP=$out:$M/.lake/build/lib/lean
for p in "$M"/.lake/packages/*/; do LP=$LP:${p}.lake/build/lib/lean; done
export LEAN_PATH=$LP
for m in Statement Steps Extend Proof; do echo "== $m"; "$BIN/lean" -j2 -o "$out/$m.olean" "$m.lean"; done
# one module per process, to stay under 3 GB of memory
for m in Statement Steps Extend Proof; do echo "== leanchecker $m"; LEAN_NUM_THREADS=1 "$BIN/leanchecker" "$m"; done
echo "ALL OK"
