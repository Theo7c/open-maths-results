#!/bin/sh
# Build the proof modules into an empty folder (aim397-boundary/Audit.lean is not built),
# then compare the proved statements with the fixed ones.
# usage: PK=/path/to/.lake/packages OUT=/new/folder sh build.sh      (LEAN=... to override)
# PK must hold exactly the packages in deps.pins, already built.  After `lake exe cache get` in this
# folder that is .lake/packages.
set -eu
cd "$(dirname "$0")"
H=$PWD
: "${PK:?set PK to the .lake/packages folder}"
: "${OUT:?set OUT to an empty folder}"
LEAN=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd) || exit 2
found=$(ls -A "$OUT") || { echo "cannot inspect OUT"; exit 2; }
[ -z "$found" ] || { echo "OUT is not empty"; exit 2; }
PK=$(cd "$PK" && pwd) || exit 2
sha256sum --quiet -c SHA256SUMS || { echo "source files differ from SHA256SUMS"; exit 1; }
echo "source files match SHA256SUMS"
# Check the pins: Lean commit, package count and revisions, no edits to tracked package files.
# This does not prove the prebuilt .olean files came from those sources.
ver=$("$LEAN" --version); echo "$ver"
case $ver in *"commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,"*) ;; *) echo "wrong Lean"; exit 1;; esac
[ "$(ls "$PK" | wc -l)" = "$(wc -l < deps.pins)" ] || { echo "package set differs from deps.pins"; exit 1; }
while read -r name rev; do
  got=$(git -C "$PK/$name" rev-parse HEAD) || exit 1
  [ "$got" = "$rev" ] || { echo "wrong revision: $name $got"; exit 1; }
  git -C "$PK/$name" diff --quiet HEAD || { echo "edited sources: $name"; exit 1; }
  echo "pinned $name $rev"
done < deps.pins
LP="$OUT"; for d in "$PK"/*/.lake/build/lib/lean; do LP="$LP:$d"; done
mkdir -p "$OUT"/AIM397 "$OUT"/NonrealZero "$OUT"/Kernels "$OUT"/BridgeS4 "$OUT"/S56 "$OUT"/S78 "$OUT"/S9
run() { env LEAN_PATH="$LP" "$LEAN" "$@"; }
# mods <source root> <package> <module>...
mods() {
  root=$1; pkg=$2; shift 2
  for m in "$@"; do
    echo "== $pkg/$m"
    (cd "$root" && run -o "$OUT/$pkg/$m.olean" "$pkg/$m.lean") > "$OUT/log" 2>&1 || { cat "$OUT/log"; exit 1; }
  done
}
mods "$H/aim397-boundary" AIM397 Definitions
mods "$H/aim397-proofs/foundations" AIM397 Foundations
mods "$H/aim397-proofs/isospectral" AIM397 Isospectral
mods "$H/aim397-proofs/nonreal-zero" NonrealZero Defs Symbol GammaLaplace Kernel Rect Phi Strip Sides Contour Numerics Main
mods "$H/aim397-proofs/kernels" Kernels Defs Symbols Stieltjes Mittag NegAxis Asymptotic Line Conv Simplex Series Main
mods "$H/aim397-proofs/assembly" AIM397 Interface Assembly Sanity
mods "$H/aim397-proofs/bridge-s4" BridgeS4 Bridge Basics TBounded Powers Fourier Ell Finite Main
mods "$H/aim397-proofs/s7-s8" S78 Eval
mods "$H/aim397-proofs/s5-s6" S56 Simplex Polar Split Cut Joint Density Laplace Sec5 XSpace Omega EMulti Semigroup Series Fourier Solve HalfPeriod Oper Lemma62 Lemma61 Sec6
mods "$H/aim397-proofs/s7-s8" S78 Fred Dense Trans Ell Compact Main
mods "$H/aim397-proofs/s9" S9 Decay Limits Growth RLaplace NegAxis Compare Main
echo "== Final"
(cd aim397-proofs/final && run -o "$OUT/Final.olean" Final.lean)
echo "== Challenge (statements only, never imported by Final)"
mods "$H/aim397-boundary" AIM397 Challenge
echo "== Match"
(cd aim397-proofs/final && run Match.lean)
echo "== done"
