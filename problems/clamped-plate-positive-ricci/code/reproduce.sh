#!/usr/bin/env bash
# Usage: ./reproduce.sh joins|fast|more
#   joins  check that the stored box logs cover every range with no gap (the programs some of them call are re-used)
#   fast   recompute the certificates that take seconds to a few minutes
#   more   chart C, the two-cap boxes (AT), the n >= 13 boxes (AR), all AS leaves again, G2 at n = 4 (about 5 minutes)
# Everything runs in a scratch copy of this folder (set WORK to choose it), one job at a time.
# Python: set PYTHON (default python3). Needs numpy, scipy, mpmath, python-flint. u-cert also needs rustc.
# Never run the certificates with python -O: it removes their assertions.
set -u
here=$(cd "$(dirname "$0")" && pwd)
mode=${1:-}; case $mode in joins|fast|more) ;; *) sed -n 2,8p "$0"; exit 2;; esac
PY=${PYTHON:-python3}
W=${WORK:-$(mktemp -d)}; mkdir -p "$W/out"; cp "$here"/*.py "$here"/*.rs "$here"/*.txt "$W"/; cd "$W" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bad=0; n=0
run(){ # name command...
  local name=$1; shift; n=$((n+1)); local t0=$SECONDS
  "$@" >"out/$name.txt" 2>&1; local rc=$?
  printf '%-14s exit %d  %4ds  %s\n' "$name" "$rc" $((SECONDS-t0)) "$(tail -n1 "out/$name.txt" | cut -c1-120)"
  [ $rc = 0 ] || bad=$((bad+1)); }
if [ "$mode" = joins ]; then
  run y-check      "$PY" y-check.py join
  run p-check      "$PY" p-check.py
  run w-check      "$PY" w-check.py 6 2.0387 .03
  run aa-check     env AAN=6 "$PY" aa-check.py join
  for k in 7 8 9 10 11 12; do run ag-check-$k "$PY" ag-check.py join $k; done
  run roots-5      "$PY" joints6.py 5 t-log.txt y-log-c.txt
  run roots-6      "$PY" joints6.py 6 aa-log-6-T.txt aa-log-6-c.txt
  for k in 7 8 9 10 11 12; do run roots-$k "$PY" joints6.py $k ag-log-$k-T.txt ag-log-$k-c.txt; done
  run ar-join      "$PY" ar-join.py
  run as-cover     "$PY" as-check.py v as-leaves-1.txt as-leaves-2.txt
elif [ "$mode" = more ]; then
  for k in $(seq 4 20); do run chartC-$k "$PY" d-chartC.py $k $k .05; done
  i=0; for c in '3/100 14/100 0 1/30 40 4' '3/1000 3/100 0 1/30 50 2' '3/100 14/100 1/30 1/7 40 10' '3/1000 3/100 1/30 1/7 50 6' '14/100 16/100 0 1/30 10 6'; do
    i=$((i+1)); run at-$i "$PY" at-cap.py $c; done   # $c unquoted: six arguments
  run ar-1         "$PY" ar-run.py -1.312 -.6 8 0 .077 4 8 3000 new-ar-1.txt
  run ar-2         "$PY" ar-run.py -.6 0 7 0 .077 4 7 3000 new-ar-2.txt
  run ar-3         "$PY" ar-run.py -1.39 -1.312 1 0 .077 4 4 3000 new-ar-3.txt
  run as-again-1   "$PY" as-check.py r as-leaves-1.txt
  run as-again-2   "$PY" as-check.py r as-leaves-2.txt
  run as-controls  "$PY" as-check.py n
  run as-exact     "$PY" as-check.py x
  run m-all-4      "$PY" m-all.py 4 2
else
  run b-n4         "$PY" b-n4-cert.py
  run b-halfcap    "$PY" b-halfcap-cert.py
  run rigour-small "$PY" rigour-small.py
  run d-all-4      "$PY" d-all.py 4 2
  run l-C1a        "$PY" l-cert.py C1 100 0 .25
  run l-C1b        "$PY" l-cert.py C1 100 .25 .5
  run l-C1c        "$PY" l-cert.py C1b 100
  run l-C2         "$PY" l-cert.py C2 900
  run l-C3         "$PY" l-cert.py C3 40
  for e in 1e-6 1.1e-6; do for i in 0 1 2 3 4 5; do run corner-$i-$e "$PY" corner-arb2.py $i $e; done; done
  run n5-cap       "$PY" n5-check.py cap
  run p-end        "$PY" p-end.py .03
  run w-end        "$PY" w-end.py 6 .03
  if command -v rustc >/dev/null; then
    flags=()
    if ! command -v cc >/dev/null; then   # no system C linker: use the musl target and rustc's own linker
      lld=$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin/rust-lld
      flags=(--target x86_64-unknown-linux-musl -C "linker=$lld" -C linker-flavor=ld.lld -C link-self-contained=yes); fi
    run u-compile  rustc -O -C target-cpu=native "${flags[@]}" -o u-cert u-cert.rs
    for c in SC SD VC VD ZA WA WB XA XB ZB; do run u-$c env TH=2 ./u-cert $c 7 7000 3000000; done
  else echo 'u-cert: rustc not found, not run' >&2; bad=$((bad+1)); fi
fi
echo "ran $n, failed or missing $bad, outputs in $W/out"
echo "A zero exit is not enough: read the outputs for OPEN, FAILED or a nonzero 'open' count."
[ $bad = 0 ]
