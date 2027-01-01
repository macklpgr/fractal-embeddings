#!/bin/sh
# Replay against a local, already compiled mathlib. No downloads, no Lake.
set -eu
cd "$(dirname "$0")"
packages=${1:-".lake/packages"}
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Normed/Operator/LinearIsometry.olean" ]; then
  echo 'Expected Lean 4.37.1 and built mathlib packages. See README.md.' >&2
  exit 1
fi
LEAN_PATH=
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$lib"; fi
done
export LEAN_PATH
"$lean" --version
for file in Substitutions.lean Collisions.lean; do
  echo "Checking $file"
  nice -n 10 "$lean" -j1 -DwarningAsError=true "$file"
done
