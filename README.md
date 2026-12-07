# lean-simplify

A mechanical source-to-source simplifier for Lean 4 proofs, implemented in Lean 4 using the Lean frontend and Lake APIs.

## Features

`lean-simplify` parses and elaborates Lean 4 files (standalone or inside a Lake workspace), applies semantics-preserving mechanical simplifications, verifies edits against the Lean elaborator, and iterates to a two-level fixpoint across files in parallel.

### Simplification Passes

All passes are enabled by default and can be individually toggled via `--<pass>` / `--no-<pass>`, `--all` / `--no-all`, `--enable=...`, or `--disable=...`:

| Pass | Scope | Description |
|---|---|---|
| `reduce-expr` | Local | Beta/iota/delta reduction: `(fun x => e) a`, `⟨a, b⟩.1`, `by exact e`, `by simpa using h` |
| `drop-type-ascriptions` | Local | Drop redundant `(e : T)` ascriptions where no coercion is inserted (and, with `--aggressive`, `: T` annotations on `have`/`let` bindings) |
| `inline-local` | Local | Zeta-reduce single-use local `have`/`let` bindings with short right-hand sides (any length with `--aggressive`) |
| `dead-locals` | Local | Remove unused local `have`/`let`, `have _ := _`, unused `simp` args, and unused `classical` |
| `unused-instances` | Project | Remove unused `[Inst]` typeclass instances (or insert `omit [Inst] in`) |
| `unused-hypotheses` | Project | Delete unused `Prop` hypotheses `(h : P)` and update call sites |
| `unused-args` | Project | Delete unused value/data arguments `(x : α)` / `{x : α}` and update call sites |
| `inline-single-use` | Project | Inline non-recursive definitions/lemmas that are used strictly once |
| `dead-fields` | Project | Remove unread structure fields and their structure-literal initializers |
| `dead-decls` | Project | Remove unreferenced declarations (`private` by default; public with `--roots` / `--allow-dead-public`) |
| `dead-imports` | Local | Remove unused `import` statements based on elaborated environment dependencies |

### Architecture

- **Two-level fixpoint**:
  - **Inner (per-file) fixpoint**: Runs local passes (`reduce-expr`, `drop-type-ascriptions`, `inline-local`, `dead-locals`) to convergence up to `--max-local-iters <N>` (default `3`) while the file's `headerEnv` is hot, staging `.olean`s at most once per outer iteration.
  - **Outer (project-wide) fixpoint**: Runs cross-file passes (`unused-binders`, `inline-single-use`, `dead-fields`, `dead-decls`) and `dead-imports` up to `--max-iters <N>` (default `3`), tracking dirty files so converged files are skipped on subsequent iterations.
- **DAG-parallel file processing**: Schedules independent files concurrently (`-j` / `--jobs <N>`, default auto up to 4) respecting intra-project import dependencies.
- **Subprocess isolation**: Multi-file local and project workers run in isolated child processes so Lean's imported `CompactedRegion` memory is reclaimed between phases.
- **Elaborator verification**: Edits are verified by default (using bisection to isolate and revert only breaking edits) and can be disabled with `--no-verify`. Local passes must also leave the elaborated statements of public declarations unchanged, so an edit that still typechecks but changes what a lemma states (e.g. dropping the `(n : ℤ)` cast in a statement) is reverted. In modules imported by other modules of the project, the bodies of public definitions (including the auxiliary `_proof_n` constants Lean abstracts out of them) must also stay unchanged, because downstream `simp [f]` or `unfold f` calls can depend on their exact form.

## Building

Requires a Lean 4 toolchain matching `lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`):

```bash
lake build
```

The binary is built at `.lake/build/bin/lean-simplify`.

## Usage

```bash
# Dry-run with unified diff on a single file
.lake/build/bin/lean-simplify --diff Tests/SingleFile.lean

# Simplify a Lake project in place with 4 workers
.lake/build/bin/lean-simplify --project /path/to/project -j 4 --in-place

# Run only local passes and dead-import removal
.lake/build/bin/lean-simplify --no-all --enable=reduce-expr,drop-type-ascriptions,inline-local,dead-locals,dead-imports --diff src/

# List all passes and CLI flags
.lake/build/bin/lean-simplify --help
```

### Key Options

- `-i, --in-place`: Write simplified files back to disk
- `--dry-run`: Analyze and report edits without writing files (default without `-i`)
- `--diff`: Print unified diffs for changed files
- `--project <DIR>`: Path to a Lake workspace root
- `--verify` / `--no-verify`: Re-elaborate after edits and revert breaking changes (default: on)
- `--max-iters <N>`: Maximum outer (project-wide) fixpoint iterations (default: `3`)
- `--max-local-iters <N>`: Maximum inner (per-file local) fixpoint iterations per outer iteration (default: `3`)
- `-j, --jobs <N>`: Max parallel file workers across the import DAG (default: auto up to 4; `1` = sequential)
- `--roots <m1,m2,...>`: Root modules/declarations whose public items are kept alive by `dead-decls`
- `--allow-dead-public` / `--allow-inline-public`: Allow `dead-decls` / `inline-single-use` on non-private declarations
- `--aggressive`: Also drop `have`/`let` binding types and inline long single-use locals. Off by default because named intermediate facts often aid readability
- `-v, --verbose`: Log per-pass edits and verification reverts

## Benchmarks

We ran `lean-simplify` with its default conservative settings on several large Lean projects. The harness in `bench/` clones a project at a fixed commit, measures it, runs `lean-simplify -i`, measures it again and rebuilds the whole project. "Code chars" counts non-whitespace characters outside comments. The metrics and per-pass counts are in [`bench/results/`](bench/results).

| Project | Commit | Files changed | Edits | Code lines | Code chars | Builds | Tool time |
|---|---|---:|---:|---:|---:|:-:|---:|
| [Riemann Hypothesis](https://github.com/leanprover-community/riemann-hypothesis) (original proof) | `de330e7` | 527 / 805 | 1799 | −701 (−0.23%) | −34848 (−0.21%) | ✅¹ | 9.7 h |
| [PFR](https://github.com/teorth/pfr) | `33488bf` | 30 / 74 | 139 | −42 (−0.23%) | −1475 (−0.18%) | ✅ | 13 min |
| [FLT](https://github.com/ImperialCollegeLondon/FLT) | `9b20655` | 105 / 271 | 527 | −186 (−0.45%) | −9534 (−0.48%) | ✅ | 50 min |
| [Carleson](https://github.com/fpvandoorn/carleson) | `cda88b7` | 56 / 129 | 258 | −50 (−0.12%) | −2823 (−0.15%) | ✅ | 32 min |

¹ The final rebuild caught one bad edit, a `reduce-expr` of `id fun … => by …` in a definition, which changed an auxiliary proof constant that a downstream `simp` relied on. We reverted it by hand and the full project built. The tool now rejects this kind of edit (see *Elaborator verification* above).

On RH most edits came from `drop-type-ascriptions` (805), `inline-local` (584), `dead-locals` (241) and `reduce-expr` (169). For comparison, the community's manual cleanup of the same proof reduced its code chars by about 0.6%.

These are mature, actively maintained projects, so the mechanical gains are modest: a few tenths of a percent, spread over thousands of small local edits. [PNT+](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), [Analysis](https://github.com/teorth/analysis) and [compfiles](https://github.com/dwrensha/compfiles) did not finish within our time budget, so we have no results for them.

To reproduce a run:

```bash
bench/run.sh <name> <git-url> <rev>   # results in bench/results/<name>.{json,diff}
python3 bench/summarize.py bench/results/*.json
```

## Tests

```bash
# Single-file test
.lake/build/bin/lean-simplify --verbose --diff Tests/SingleFile.lean

# Multi-file Lake project test
(cd Tests/MultiFileProject && lake build && ../../.lake/build/bin/lean-simplify --verbose --diff --roots MultiTest.Main MultiTest)
```
