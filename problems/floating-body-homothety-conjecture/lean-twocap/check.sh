#!/bin/bash
# Compiles every Lean file of this folder from source, one at a time, against an already built Mathlib.
# Downloads nothing. Writes only to OUT and LOCK.
#   PK=/path/to/project/.lake/packages bash check.sh        (default PK: ./.lake/packages)
# Other settings: OUT (new folder for results, default ./out), LEAN (lean binary), LOCK (lock file),
#   LEAN_THREADS (default 4), MIN_DISK_GIB (default 5) and MIN_RAM_GIB (default 7): stop if less is free before a file,
#   PACKAGE_COMMIT (written to the log if this folder is not in a git checkout).
# Each compile takes LOCK itself, so do not wrap this script in flock. Peak memory about 7 GB.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
PK=${PK:-$PWD/.lake/packages}; OUT=${OUT:-$PWD/out}; LOCK=${LOCK:-/tmp/om-lean.lock}
THREADS=${LEAN_THREADS:-4}; MIN_DISK_GIB=${MIN_DISK_GIB:-5}; MIN_RAM_GIB=${MIN_RAM_GIB:-7}
# The real binary, not elan's proxy, because the proxy may download a toolchain.
LEAN=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}
fail() { echo "FAILED: $*"; exit 1; }
[ ! -e "$OUT" ] || fail "OUT already exists, choose a new folder"
mkdir -p "$OUT/oleans" "$OUT/logs"; OUT=$(cd "$OUT" && pwd)

disk() { df -Pk "$OUT" | awk 'NR==2 {printf "%.1f", $4/1048576}'; }
ram() { awk '/^MemAvailable:/ {printf "%.1f", $2/1048576}' /proc/meminfo; }
resources() {
  awk -v a="$(disk)" -v b="$MIN_DISK_GIB" 'BEGIN {exit !(a >= b)}' || fail "only $(disk) GiB disk free, limit $MIN_DISK_GIB"
  awk -v a="$(ram)" -v b="$MIN_RAM_GIB" 'BEGIN {exit !(a >= b)}' || fail "only $(ram) GiB RAM available, limit $MIN_RAM_GIB"
}

environment() {
  echo "== environment"
  echo "started (UTC): $(date -u +%FT%TZ)"
  if top=$(git rev-parse --show-toplevel 2>/dev/null) && git ls-files --error-unmatch check.sh >/dev/null 2>&1; then
    echo "package commit: $(git rev-parse HEAD) (read from git; changed files here: $(git status --porcelain . | wc -l))"
  else echo "package commit: ${PACKAGE_COMMIT:-unknown} (stated by the caller; this folder is not a git checkout)"; fi
  echo "sha256 of SHA256SUMS: $(sha256sum < SHA256SUMS | cut -d' ' -f1)"
  echo "machine: $(uname -m), $(uname -sr)"
  echo "processor: $(awk -F': *' '/^model name/ {print $2; exit}' /proc/cpuinfo), $(nproc) logical processors"
  echo "memory: $(awk '/^MemTotal:/ {printf "%.1f", $2/1048576}' /proc/meminfo) GiB total, $(ram) GiB available; disk free: $(disk) GiB"
  cg=/sys/fs/cgroup$(awk -F: '$1 == 0 {print $3}' /proc/self/cgroup)
  echo "memory limit of this process group: $(cat "$cg/memory.max" 2>/dev/null || echo unknown) bytes"
  echo "limits: stop below $MIN_DISK_GIB GiB disk or $MIN_RAM_GIB GiB RAM; Lean threads: $THREADS"
  echo "tools: bash $BASH_VERSION; $(git --version); $(sha256sum --version | head -1)"
  "$LEAN" --version
  echo "sha256 of the lean launcher: $(sha256sum < "$LEAN" | cut -d' ' -f1)"
}

packages() {
  echo "== prebuilt packages (commits checked; the built files themselves are trusted)"
  pins=$(tr -d ' \n' < lake-manifest.json | grep -oE '"rev":"[0-9a-f]{40}","name":"[^"]+"' | sed -E 's/"rev":"([^"]+)","name":"([^"]+)"/\1 \2/')
  [ "$(echo "$pins" | wc -l)" = 9 ] || fail "could not read lake-manifest.json"
  LP="$OUT/oleans"
  while read -r rev name; do
    [ "$(git -C "$PK/$name" rev-parse HEAD)" = "$rev" ] || fail "$name is not at $rev"
    [ -z "$(git -C "$PK/$name" status --porcelain --untracked-files=no)" ] || fail "$name has edited files"
    [ ! -d "$PK/$name/.lake/build/lib/lean" ] || LP="$LP:$PK/$name/.lake/build/lib/lean"
    echo "package $name $rev"
  done <<< "$pins"
  [ -f "$PK/mathlib/.lake/build/lib/lean/Mathlib.olean" ] || fail "Mathlib is not built in PK"
}

sources() {
  echo "== sources"
  sha256sum --quiet -c SHA256SUMS || fail "package hashes"
  echo "$(wc -l < SHA256SUMS) package files match SHA256SUMS"
  (cd src && sha256sum --quiet -c ../COMPILE-ORDER.sha256) || fail "source hashes"
  [ "$(find src -type f | wc -l)" = "$(wc -l < COMPILE-ORDER.sha256)" ] || fail "unlisted source file"
  cat COMPILE-ORDER.sha256
  # The same source guard as in the research folder. native_decide: once in each block file, nowhere else.
  # The axiom receipts below are the real check; this one only catches plain mistakes.
  if grep -nEw 'sorry|admit|axiom|implemented_by|unsafe' src/*.lean; then fail "forbidden word"; fi
  for f in src/*.lean; do
    case "$f" in
      src/TwoCapBlock[0-9]*) [ "$(grep -c 'by native_decide' "$f")" = 1 ] || fail "$f: native_decide not used exactly once";;
      src/TwoCapJoin.lean) if grep -w native_decide "$f" | grep -qvE '^ TwoCap\.Block[0-9]+\.cells\._native\.native_decide\.ax_1_1[],]$'; then fail "native_decide in $f"; fi;;
      *) if grep -qw native_decide "$f"; then fail "native_decide in $f"; fi;;
    esac
  done
  echo "$(wc -l < COMPILE-ORDER.sha256) sources verified"
}

compile() { # one file; the lock is held for this file only
  local b=$1 log=$OUT/logs/$1.log t0=$SECONDS t1
  exec 9>>"$LOCK"; flock 9; t1=$SECONDS; resources
  local free="disk $(disk) GiB, RAM $(ram) GiB before"
  T=(); [ ! -x /usr/bin/time ] || T=(/usr/bin/time -o "$OUT/logs/$b.time" -f "%e s, peak %M KB")
  (cd src && LEAN_PATH="$LP" "${T[@]}" nice -n 15 "$LEAN" "-j$THREADS" -DautoImplicit=false \
    -o "$OUT/oleans/$b.olean" "$b.lean") > "$log" 2>&1 < /dev/null 9>&- || { cat "$log"; fail "$b.lean"; }
  exec 9>&-
  echo "ok $b.lean: $(cat "$OUT/logs/$b.time" 2>/dev/null || echo "$((SECONDS - t1)) s"), lock wait $((t1 - t0)) s, $free"
}

receipts() { # one line per report: theorem, standard axioms, native_decide axioms, other axioms (tab-separated)
  local order; order=$(while read -r _ f; do echo "$OUT/logs/${f%.lean}.log"; done < COMPILE-ORDER.sha256)
  for l in $order; do tr '\n' ' ' < "$l" | grep -oE "'[^ ]+' (depends on axioms: +\[[^]]*\]|does not depend on any axioms)" || true; done |
  awk -v q="'" 'BEGIN {OFS = "\t"} {
    split($0, p, q); s = n = o = ""
    if (match($0, /\[.*\]/)) { k = split(substr($0, RSTART + 1, RLENGTH - 2), a, /, */)
      for (i = 1; i <= k; i++) { gsub(/ /, "", a[i])
        if (a[i] == "propext" || a[i] == "Classical.choice" || a[i] == "Quot.sound") s = s (s ? ", " : "") a[i]
        else if (a[i] ~ /^TwoCap\.Block[0-9]+\.cells\._native\.native_decide\.ax_1_1$/) n = n (n ? ", " : "") a[i]
        else o = o (o ? ", " : "") a[i] } }
    print p[2], "standard: " (s ? s : "none"), "native_decide: " (n ? n : "none"), "other: " (o ? o : "none") }' > "$OUT/logs/axioms.txt"
  # shellcheck disable=SC2086
  raw=$(cat $order | grep -cE "depends on axioms|does not depend on any axioms")
  [ "$raw" = "$(wc -l < "$OUT/logs/axioms.txt")" ] || fail "an axiom report was not read"
  # Rule, independent of AXIOMS.txt: Block<n>.excluded has its own native axiom, the two joined theorems have all 26, the rest none.
  awk -F'\t' '{ k = gsub(/native_decide\.ax_1_1/, "&", $3); want = 0
      if ($1 ~ /^TwoCap\.Block[0-9]+\.excluded$/) { want = 1; b = $1; sub(/excluded$/, "", b); if (!index($3, b "cells.")) exit 1 }
      if ($1 == "TwoCap.Join.excluded" || $1 == "Verify.two_cap_exclusion") { want = 26; seen++ }
      if (k != want || $4 != "other: none") exit 1 }
    END { if (seen != 2) exit 1 }' "$OUT/logs/axioms.txt" || { cat "$OUT/logs/axioms.txt"; fail "unexpected axioms"; }
  diff AXIOMS.txt "$OUT/logs/axioms.txt" || fail "axiom receipts differ from AXIOMS.txt"
  echo "== axiom receipts ($raw reports, identical to AXIOMS.txt)"
  echo "standard axioms only: $(grep -c 'native_decide: none' "$OUT/logs/axioms.txt")"
  echo "standard axioms and native_decide: $(grep -vc 'native_decide: none' "$OUT/logs/axioms.txt")"
  cat "$OUT/logs/axioms.txt"
}

main() {
  environment
  "$LEAN" --version | grep -q 5045d0056413266e57c625dcd7c365b10e377c52 || fail "wrong Lean, need v4.34.1"
  resources; packages; sources
  echo "== compile"; start=$SECONDS
  while read -r _ f <&3; do compile "${f%.lean}"; done 3< COMPILE-ORDER.sha256
  echo "$(find "$OUT/oleans" -name '*.olean' | wc -l) files compiled in $((SECONDS - start)) s, lock waits included"
  receipts
  echo "== output of Verify.lean"; cat "$OUT/logs/Verify.log"
  echo "finished (UTC): $(date -u +%FT%TZ)"
  echo "PASSED"
}
main 2>&1 | tee "$OUT/logs/check.log"
