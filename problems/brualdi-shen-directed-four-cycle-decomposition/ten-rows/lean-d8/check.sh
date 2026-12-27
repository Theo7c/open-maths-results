#!/bin/sh
# Compile the proof layers against an already built Mathlib (read-only; nothing is downloaded or built there).
# usage: sh check.sh          the proofs only (about a minute)
#        sh check.sh full     also every certificate, then the final theorem (needs a fresh D8_OUT; one compile at a time)
set -eu
cd "$(dirname "$0")"; . ./env.sh
if [ "${1:-}" = full ] && [ -n "$(ls -A "$OUT")" ]; then
  echo "D8_OUT must be empty: $OUT" >&2
  exit 1
fi
for m in Checker Model Lemmas Trees Statement Tiling Matrix Lift; do echo "== $m"; mod $m; done
[ "${1:-}" = full ] || exit 0
C=${D8_CERTS:-$PWD/../certs}; G=$OUT/gen; mkdir -p "$G"
# the converter runs beside the compiler; it writes E<i>.done when entry i is complete
nice -n 15 python3 -I -B gen.py "$G" "$C" table $(seq 0 258) > "$OUT/gen.log" 2>&1 & CONV=$!
trap 'kill $CONV 2>/dev/null || true' EXIT
export LEAN_PATH="$LEAN_PATH:$G"; cd "$G"
one() { lc -o "$1.tmp" "$1.lean" && mv "$1.tmp" "$1.olean"; }
while [ ! -f Table.lean ]; do sleep 1; kill -0 $CONV; done; one Table
for e in $(seq 259 290) $(seq 0 258); do
  while [ ! -f E$e.done ]; do sleep 1; kill -0 $CONV 2>/dev/null || [ -f E$e.done ] || { echo "converter stopped"; exit 1; }; done
  one E${e}L; k=0; while [ $k -lt $(cat E$e.done) ]; do one E${e}P$k; k=$((k+1)); done
  echo "entry $e ok ($k pieces)"
done
wait $CONV; trap - EXIT
cd - >/dev/null; python3 -I -B gen.py final "$G" 291; cd "$G"; lc -o Final.olean Final.lean > "$OUT/final.txt"; cat "$OUT/final.txt"
