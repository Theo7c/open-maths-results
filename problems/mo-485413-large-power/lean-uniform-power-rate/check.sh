#!/bin/bash
# Compiles every file of this folder from source against an already built Mathlib. Downloads nothing.
# Usage: PK=/path/to/project/.lake/packages bash check.sh        (default PK: ./.lake/packages)
# Other settings: OUT (new folder for results, default this folder), LEAN (lean binary), LOCK (lock file).
# Each compile takes LOCK itself, so do not wrap this script in flock. Peak memory about 8 GB.
set -euo pipefail
cd "$(dirname "$0")"
PK=${PK:-$PWD/.lake/packages}; OUT=${OUT:-$PWD}; LOCK=${LOCK:-/tmp/om-lean.lock}
# The real binary, not elan's proxy, because the proxy may download a toolchain.
LEAN=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}
fail() { echo "FAILED: $*"; exit 1; }
[ ! -e "$OUT/oleans" ] && [ ! -e "$OUT/logs" ] || fail "remove $OUT/oleans and $OUT/logs first"
"$LEAN" --version | grep -q 5045d0056413266e57c625dcd7c365b10e377c52 || fail "wrong Lean, need v4.34.1"
"$LEAN" --version

# The nine packages must be at the commits in lake-manifest.json, with no edited tracked files.
pins=$(tr -d ' \n' < lake-manifest.json | grep -oE '"rev":"[0-9a-f]{40}","name":"[^"]+"' | sed -E 's/"rev":"([^"]+)","name":"([^"]+)"/\1 \2/')
[ "$(echo "$pins" | wc -l)" = 9 ] || fail "could not read lake-manifest.json"
LP="$OUT/oleans"
while read -r rev name; do
  [ "$(git -C "$PK/$name" rev-parse HEAD)" = "$rev" ] || fail "$name is not at $rev"
  [ -z "$(git -C "$PK/$name" status --porcelain --untracked-files=no)" ] || fail "$name has edited files"
  [ ! -d "$PK/$name/.lake/build/lib/lean" ] || LP="$LP:$PK/$name/.lake/build/lib/lean"
  echo "package $name $rev"
done <<< "$pins"
[ -f "$PK/mathlib/.lake/build/lib/lean/Mathlib.olean" ] || fail "Mathlib is not built in $PK"

# The sources must be exactly the listed ones, with no way round the kernel.
(cd src && sha256sum --quiet -c ../COMPILE-ORDER.sha256) || fail "source hashes"
[ "$(find src -name '*.lean' | wc -l)" = "$(wc -l < COMPILE-ORDER.sha256)" ] || fail "unlisted source file"
if grep -rnwE 'sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|extern|opaque' src; then fail "forbidden word"; fi
echo "$(wc -l < COMPILE-ORDER.sha256) sources verified"

mkdir -p "$OUT/oleans" "$OUT/logs"; OUT=$(cd "$OUT" && pwd); start=$SECONDS
while read -r _ f; do
  b=${f%.lean}; log="$OUT/logs/$(echo "$b" | tr / .).log"; mkdir -p "$OUT/oleans/$(dirname "$b")"; t=$SECONDS
  (cd src && LEAN_PATH="$LP" flock "$LOCK" nice -n 15 "$LEAN" -M 8000 -Dweak.linter.deprecated=false \
    -Dweak.linter.style.haveILetI=false -Dweak.linter.unusedVariables=false \
    -o "$OUT/oleans/$b.olean" "$f") > "$log" 2>&1 < /dev/null || { cat "$log"; fail "$f"; }
  echo "ok $f $((SECONDS - t))s"
done < COMPILE-ORDER.sha256

# Axiom receipts: every report, one per line. Only the three standard axioms may occur.
while read -r _ f; do tr '\n' ' ' < "$OUT/logs/$(echo "${f%.lean}" | tr / .).log" |
  grep -oE "'[^ ]+' (depends on axioms: +\[[^]]*\]|does not depend on any axioms)" | tr -s ' ' || true
done < COMPILE-ORDER.sha256 > "$OUT/logs/axioms.txt"
bad=$(awk '/does not depend on any axioms$/ { next }
  { sub(/^.*depends on axioms: *\[/, ""); sub(/\]$/, ""); n = split($0, a, /, */)
    for (i = 1; i <= n; i++) if (a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") print a[i] }' "$OUT/logs/axioms.txt")
[ -z "$bad" ] || fail "other axioms: $bad"
raw=$(cat "$OUT"/logs/*.log | grep -cE "depends on axioms|does not depend on any axioms")
[ "$raw" = "$(wc -l < "$OUT/logs/axioms.txt")" ] || fail "an axiom report was not read"
grep -qx "'Verify.uniform_power_rate' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$OUT/logs/axioms.txt" || fail "main theorem not reported"
echo "axiom reports: $raw, standard axioms only"
cat "$OUT/logs/Verify.log"
echo "PASSED in $((SECONDS - start)) s"
