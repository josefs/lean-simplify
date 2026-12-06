#!/usr/bin/env bash
# Build lean-simplify with another Lean toolchain (projects can only be analyzed by a binary built
# with exactly their toolchain, because `.olean` files are version-specific).
#
#   bench/build-tool.sh leanprover/lean4:v4.36.0     -> prints the path of the built binary
set -euo pipefail
tc=$1
here=$(cd "$(dirname "$0")/.." && pwd)
dir=${LEAN_SIMPLIFY_CACHE:-$HOME/.cache/lean-simplify}/${tc//[:\/]/_}
mkdir -p "$dir"
rsync -a --delete --exclude .lake --exclude lean-toolchain \
  "$here"/{LeanSimplify,LeanSimplify.lean,Main.lean,lakefile.toml,lake-manifest.json} "$dir"/
echo "$tc" >"$dir/lean-toolchain"
(cd "$dir" && lake build >&2)
echo "$dir/.lake/build/bin/lean-simplify"
