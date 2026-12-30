#!/usr/bin/env bash
# Builds and kernel-replays the library against an already built Mathlib.
# Usage: MATHLIB_PACKAGES=<dir holding mathlib and its built dependencies> ./build.sh
set -eu
: "${MATHLIB_PACKAGES:?set MATHLIB_PACKAGES to a directory of built Lake packages (with mathlib)}"
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r TorClean TorClean.lean lakefile.toml lake-manifest.json lean-toolchain "$work"/
mkdir -p "$work/.lake"
ln -s "$(cd "$MATHLIB_PACKAGES" && pwd)" "$work/.lake/packages"
cd "$work"
lean --version
echo "mathlib $(git -C .lake/packages/mathlib rev-parse HEAD)"
find . -name '*.lean' -not -path './.lake/*' | sort | xargs sha256sum
lake build
echo "lake build exit 0"
lake env lean TorClean/Axioms.lean
for f in TorClean/{Defs,Exponent,Matrix,Main}.lean; do
  mod=${f%.lean}; mod=${mod//\//.}
  lake env leanchecker "$mod"
  echo "kernel replay $mod exit 0"
done
echo "overall exit 0"
