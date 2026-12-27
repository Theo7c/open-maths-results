# Sourced by the scripts here. Uses an already built Mathlib read-only; builds and downloads nothing.
PATH="$HOME/.elan/bin:$PATH"; TC=+leanprover/lean4:v4.34.1
PK=${D8_PACKAGES:-$PWD/.lake/packages}
OUT=${D8_OUT:-$HOME/.cache/d8-lean}; mkdir -p "$OUT"   # on disk: /tmp is memory here
LEAN_PATH="$OUT"
for d in "$PK"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_PATH PATH
lc() { nice -n 15 lean $TC "$@"; }
mod() { lc -o "$OUT/$1.olean" "$1.lean"; }      # compile one module of this folder
