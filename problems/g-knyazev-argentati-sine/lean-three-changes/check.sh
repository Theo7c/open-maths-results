#!/bin/bash
# Compiles the 57 files in dependency order into ./oleans and stops at the first failure.
# Needs elan, and Mathlib fetched first with: lake exe cache get
set -e; cd "$(dirname "$0")"; [ -e oleans ] && { echo "remove ./oleans first"; exit 1; }
(cd src && sha256sum --quiet -c ../COMPILE-ORDER.sha256); mkdir -p oleans check-logs
LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/oleans"; export LEAN_PATH
while read -r _ F; do B=${F%.lean}; mkdir -p "oleans/$(dirname "$B")"; L=check-logs/$(echo "$B" | tr / .).log
  lean -M 8000 -R "$PWD/src" -o "oleans/$B.olean" "src/$F" > "$L" 2>&1 || { echo "FAILED $F"; cat "$L"; exit 1; }; echo "ok $F"
done < COMPILE-ORDER.sha256
cat check-logs/RitzThree.RegistryThree.log check-logs/RitzThree.Compressed.log
