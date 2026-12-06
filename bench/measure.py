#!/usr/bin/env python3
"""Size metrics for the Lean sources of a project, optionally restricted to a file list.

Usage:
  measure.py size <repo-dir> [--files FILE_LIST]       -> JSON size metrics of the working tree
  measure.py passes <lean-simplify-stderr-log>        -> JSON per-pass applied/reverted edit counts
"""
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|example|opaque|axiom)\b"
)
PROOF_DECLS = {"theorem", "lemma", "example"}


def strip_comments(src: str) -> str:
    """Remove `--` line comments and (nested) `/- -/` block comments, including doc comments."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i : j + 1])
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def lean_files(repo: Path):
    res = subprocess.run(["git", "ls-files", "*.lean"], cwd=repo, capture_output=True, text=True, check=True)
    return [p for p in res.stdout.split() if not p.startswith(".lake/")]


def size(repo: Path, files):
    m = Counter()
    for rel in files:
        p = repo / rel
        if not p.exists():
            continue
        src = p.read_text(encoding="utf-8")
        code = strip_comments(src)
        code_lines = [l for l in code.splitlines() if l.strip()]
        m["files"] += 1
        m["lines"] += src.count("\n")
        m["bytes"] += len(src.encode())
        m["code_lines"] += len(code_lines)
        m["code_chars"] += sum(len(l.strip()) for l in code_lines)
        for l in code_lines:
            d = DECL_RE.match(l)
            if d:
                m["decls"] += 1
                if d.group(1) in PROOF_DECLS:
                    m["theorems"] += 1
            if l.lstrip().startswith("import "):
                m["imports"] += 1
    return dict(m)


def passes(log: Path):
    applied, reverted = Counter(), Counter()
    pat = re.compile(r"^\s*\[([a-z-]+)\](?: \S+:)? applied (\d+) edit\(s\) \(reverted (\d+)\)")
    for line in log.read_text(errors="replace").splitlines():
        m = pat.match(line)
        if m:
            applied[m.group(1)] += int(m.group(2))
            reverted[m.group(1)] += int(m.group(3))
    return {"applied": dict(applied), "reverted": dict(reverted)}


def main():
    cmd = sys.argv[1]
    if cmd == "size":
        repo = Path(sys.argv[2])
        if len(sys.argv) > 4 and sys.argv[3] == "--files":
            files = Path(sys.argv[4]).read_text().split()
        else:
            files = lean_files(repo)
        print(json.dumps(size(repo, files)))
    elif cmd == "passes":
        print(json.dumps(passes(Path(sys.argv[2]))))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
