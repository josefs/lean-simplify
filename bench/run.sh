#!/usr/bin/env bash
# Benchmark lean-simplify on a Lake project at a given revision.
#
#   bench/run.sh <name> <git-url> <rev> [extra lean-simplify flags...]
#
# Env: JOBS (workers, default 6), WORK (clone dir), SUBDIR (Lake project inside the repo),
# LEAN_SIMPLIFY (prebuilt binary).
#
# Clones into $BENCH_DIR/<name> (default ~/Repos/lean-bench), builds the project (fetching the Mathlib
# cache when available), measures source size, runs `lean-simplify -i`, measures again, re-runs
# `lake build` to confirm the simplified project still compiles, and writes
# bench/results/<name>.{json,diff,log}.
set -euo pipefail

name=$1 url=$2 rev=$3
shift 3
here=$(cd "$(dirname "$0")" && pwd)
tool=${LEAN_SIMPLIFY:-}
jobs=${JOBS:-6}
work=${WORK:-${BENCH_DIR:-$HOME/Repos/lean-bench}/$name}
out=$here/results
mkdir -p "$out" "$(dirname "$work")"

if [ ! -e "$work/.git" ]; then
  git clone -q "$url" "$work"
fi
cd "$work"
git fetch -q origin "$rev" 2>/dev/null || true
git checkout -q --force "$rev"
git clean -qfd -e .lake
commit=$(git rev-parse HEAD)
cd "${SUBDIR:-.}"

have=$(tr -d '[:space:]' <lean-toolchain)
# Use a snapshot build (matching the project's toolchain) so rebuilding the dev tree mid-run is safe.
if [ -z "${LEAN_SIMPLIFY:-}" ]; then
  tool=$("$here/build-tool.sh" "$have")
fi

lake exe cache get >/dev/null 2>&1 || true
lake build >/dev/null
git ls-files '*.lean' >"$out/$name.files"
before=$(python3 "$here/measure.py" size . --files "$out/$name.files")

start=$(date +%s)
"$tool" --project . -i -v -j "$jobs" "$@" >"$out/$name.stdout" 2>"$out/$name.log"
secs=$(($(date +%s) - start))

after=$(python3 "$here/measure.py" size . --files "$out/$name.files")
passes=$(python3 "$here/measure.py" passes "$out/$name.log")
git --no-pager diff >"$out/$name.diff"
shortstat=$(git --no-pager diff --shortstat)
if lake build >"$out/$name.build.log" 2>&1; then builds=true; else builds=false; fi

cat >"$out/$name.json" <<EOF
{"name": "$name", "url": "$url", "commit": "$commit", "toolchain": "$have",
 "flags": "$*", "seconds": $secs, "builds_after": $builds,
 "diffstat": "$shortstat",
 "before": $before, "after": $after, "passes": $passes}
EOF
rm -f "$out/$name.files" "$out/$name.stdout"
cat "$out/$name.json"
