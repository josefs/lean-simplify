#!/usr/bin/env python3
"""Render benchmark result JSONs (from bench/run.sh) as a Markdown table.

Usage: summarize.py bench/results/<name>.json ...
"""
import json
import sys


def pct(before: int, after: int) -> str:
    return f"{(after - before) / before * 100:+.2f}%" if before else "n/a"


def main() -> None:
    print("| Project | Commit | Files changed | Edits | Lines | Code chars | Builds | Tool time |")
    print("|---|---|---:|---:|---:|---:|:-:|---:|")
    for path in sys.argv[1:]:
        r = json.load(open(path))
        b, a = r["before"], r["after"]
        repo = r["url"].removeprefix("https://github.com/")
        files_changed = r["diffstat"].strip().split(" ", 1)[0] if r["diffstat"].strip() else "0"
        edits = sum(r["passes"]["applied"].values())
        print(
            f"| [{repo}]({r['url']}) | `{r['commit'][:7]}` | {files_changed} / {b['files']} | {edits} "
            f"| {a['code_lines'] - b['code_lines']:+d} ({pct(b['code_lines'], a['code_lines'])}) "
            f"| {a['code_chars'] - b['code_chars']:+d} ({pct(b['code_chars'], a['code_chars'])}) "
            f"| {'✅' if r['builds_after'] else '❌'} | {r['seconds'] // 60} min |"
        )


if __name__ == "__main__":
    main()
