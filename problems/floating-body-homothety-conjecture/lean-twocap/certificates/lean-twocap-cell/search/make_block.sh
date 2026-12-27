#!/bin/sh
# One more block: search (saved), cheaper meshes, Lean file. usage: sh search/make_block.sh L0 L1 DLO   (L0 L1 in 1/1000), e.g. 432 436 6/5
# Writes search/cells_L0_L1.jsonl, search/coarse_L0_L1.jsonl, TwoCapBlockL0.lean. Everything written here is untrusted; Lean checks it.
# Each heavy step takes the shared Lean lock itself and releases it: do not wrap.
set -eu
cd "$(dirname "$0")"; a=$1; b=$2; d=$3
run() { flock /tmp/om-lean.lock nice -n 15 node "$@"; }
L="log_${a}_$b.txt"; C="cells_${a}_$b.jsonl"; K="coarse_${a}_$b.jsonl"
run cover2_save.js "$a" "$b" "$d" 170 "$C" > "$L"; grep '^COVERED' "$L"
s=$(date +%s)
# coarsen.js stops if a cell needs a mesh finer than N = 128; then coarsen2.js cuts such cells
if run coarsen.js "$C" "$K" >> "$L" 2>/dev/null; then :; else run coarsen2.js "$C" "$K" >> "$L"; fi
echo "coarsen time $(($(date +%s)-s))s, waiting for the lock included" >> "$L"
node dump_block.js "$K" "Block$a" > "block_$a.tmp"; mv "block_$a.tmp" "../TwoCapBlock$a.lean"; cat "$L"
