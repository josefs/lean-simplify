import Lean

namespace LeanSimplify

/-- Individual mechanical simplification pass toggles.
All passes are strictly mechanical (partial evaluation, inlining, reduction,
dead-code/dead-argument/dead-field/dead-import elimination) — no elaborator/linter
style rewrites (`simp?`, `erw`, named projections, formatting). -/
structure PassConfig where
  /-- Remove unused `[Inst]` typeclass instance binders (or insert `omit [Inst] in`). -/
  unusedInstances     : Bool := true
  /-- Remove unused `Prop`-typed hypotheses `(h : P)` and strip call-site arguments. -/
  unusedHypotheses    : Bool := true
  /-- Remove unused non-`Prop` value/type arguments `(x : α)` / `{x : α}` and update call sites. -/
  unusedArgs          : Bool := true
  /-- Inline `private`/local definitions & lemmas that are used strictly once. -/
  inlineSingleUse     : Bool := true
  /-- Zeta/beta-reduce single-use local `have`/`let` bindings inside proofs and definitions. -/
  inlineLocal         : Bool := true
  /-- Perform β/ι/δ partial evaluation (`(fun x => e) a`, `⟨a, b⟩.1`, `by exact e`, `by simpa using h`). -/
  reduceExpr          : Bool := true
  /-- Drop redundant explicit type ascriptions on `have`/`let`/`obtain` bindings. -/
  dropTypeAscriptions : Bool := true
  /-- Remove unused declarations (private by default; public too with `--roots` or `--allow-dead-public`). -/
  deadDecls           : Bool := true
  /-- Remove unread structure fields and drop their initializers from structure literals. -/
  deadFields          : Bool := true
  /-- Remove unused local `have`/`let` bindings, dead `have _ := _`, unused `simp` args, and unused `classical`. -/
  deadLocals          : Bool := true
  /-- Remove unused `import` statements using elaborated environment dependency analysis. -/
  deadImports         : Bool := true
  deriving Repr, Inhabited

namespace PassConfig

def allEnabled : PassConfig := {}

def allDisabled : PassConfig := {
  unusedInstances     := false
  unusedHypotheses    := false
  unusedArgs          := false
  inlineSingleUse     := false
  inlineLocal         := false
  reduceExpr          := false
  dropTypeAscriptions := false
  deadDecls           := false
  deadFields          := false
  deadLocals          := false
  deadImports         := false
}

def anyEnabled (p : PassConfig) : Bool :=
  p.unusedInstances || p.unusedHypotheses || p.unusedArgs ||
  p.inlineSingleUse || p.inlineLocal || p.reduceExpr ||
  p.dropTypeAscriptions || p.deadDecls || p.deadFields ||
  p.deadLocals || p.deadImports

structure PassMeta where
  flag : String
  description : String
  get : PassConfig → Bool
  set : PassConfig → Bool → PassConfig

def allPasses : Array PassMeta := #[
  { flag := "unused-instances"
    description := "Remove unused `[Inst]` typeclass instances (or insert `omit [Inst] in`)"
    get := (·.unusedInstances)
    set := fun c b => { c with unusedInstances := b } },
  { flag := "unused-hypotheses"
    description := "Delete unused `Prop` hypotheses `(h : P)` and update call sites"
    get := (·.unusedHypotheses)
    set := fun c b => { c with unusedHypotheses := b } },
  { flag := "unused-args"
    description := "Delete unused value/data arguments `(x : α)` / `{x : α}` and update call sites"
    get := (·.unusedArgs)
    set := fun c b => { c with unusedArgs := b } },
  { flag := "inline-single-use"
    description := "Inline non-recursive definitions/lemmas that are used strictly once"
    get := (·.inlineSingleUse)
    set := fun c b => { c with inlineSingleUse := b } },
  { flag := "inline-local"
    description := "Zeta-reduce single-use local `have`/`let` bindings"
    get := (·.inlineLocal)
    set := fun c b => { c with inlineLocal := b } },
  { flag := "reduce-expr"
    description := "Beta/iota/delta reduction: `(fun x => e) a`, `⟨a, b⟩.1`, `by exact e`, `by simpa using h`"
    get := (·.reduceExpr)
    set := fun c b => { c with reduceExpr := b } },
  { flag := "drop-type-ascriptions"
    description := "Drop redundant `: T` type annotations on `have`/`let`/`obtain` bindings"
    get := (·.dropTypeAscriptions)
    set := fun c b => { c with dropTypeAscriptions := b } },
  { flag := "dead-decls"
    description := "Remove unreferenced declarations (`private` by default; public with `--roots`/`--allow-dead-public`)"
    get := (·.deadDecls)
    set := fun c b => { c with deadDecls := b } },
  { flag := "dead-fields"
    description := "Remove unread structure fields and their structure-literal initializers"
    get := (·.deadFields)
    set := fun c b => { c with deadFields := b } },
  { flag := "dead-locals"
    description := "Remove unused local `have`/`let`, `have _ := _`, unused `simp` args, and unused `classical`"
    get := (·.deadLocals)
    set := fun c b => { c with deadLocals := b } },
  { flag := "dead-imports"
    description := "Remove unused `import` statements based on elaborated environment dependencies"
    get := (·.deadImports)
    set := fun c b => { c with deadImports := b } }
]

def setByName? (c : PassConfig) (name : String) (val : Bool) : Option PassConfig :=
  (allPasses.find? (·.flag == name)).map (fun m => m.set c val)

end PassConfig

structure CliConfig where
  passes           : PassConfig := PassConfig.allEnabled
  targets          : Array System.FilePath := #[]
  projectDir?      : Option System.FilePath := none
  inPlace          : Bool := false
  dryRun           : Bool := false
  showDiff         : Bool := false
  verify           : Bool := true
  allowDeadPublic  : Bool := false
  allowInlinePublic : Bool := false
  /-- Also drop `have`/`let` binding types and inline long single-use locals (less readable). -/
  aggressive       : Bool := false
  roots            : Array Lean.Name := #[]
  maxIters         : Nat := 3
  /-- Maximum inner per-file local fixpoint iterations per outer iteration. -/
  maxLocalIters    : Nat := 3
  /-- Max parallel file workers (`0` = auto-detect up to 4; `1` = sequential). -/
  jobs             : Nat := 0
  verbose          : Bool := false
  showHelp         : Bool := false
  listPasses       : Bool := false
  deriving Repr, Inhabited

def formatHelp : String := Id.run do
  let mut s :=
"lean-simplify — mechanical source-to-source simplifier for Lean 4 proofs

USAGE:
  lean-simplify [OPTIONS] [FILES_OR_DIRS...]

  If no files/dirs are given and `--project` (or a Lake workspace in cwd) is found,
  all Lean modules in the root Lake package are simplified.

SIMPLIFICATION PASSES (all enabled by default; toggle individually):
  --all / --no-all                Enable or disable all passes at once
  --enable=<p1,p2,...>            Enable a comma-separated list of passes
  --disable=<p1,p2,...>           Disable a comma-separated list of passes
"
  for m in PassConfig.allPasses do
    let flagStr := s!"  --{m.flag} / --no-{m.flag}"
    let pad := String.ofList (List.replicate (max 2 (44 - flagStr.length)) ' ')
    s := s ++ s!"{flagStr}{pad}{m.description}\n"
  s := s ++ "
EXECUTION & SAFETY OPTIONS:
  -i, --in-place                  Write simplified files back to disk
  --dry-run                       Analyze and report edits without writing files (default if no -i)
  --diff                          Print unified diffs for all changed files
  --verify / --no-verify          Re-elaborate via Lean frontend to verify edits and bisect/rollback failures (default: on)
  --project <dir>, --lake <dir>   Load Lake workspace from <dir> (auto-detected if omitted)
  --roots <d1,d2,...>             Comma-separated root declarations to preserve during dead-decl elimination
  --allow-dead-public             Allow removing unreferenced non-private declarations (outside --roots)
  --allow-inline-public           Allow single-use inlining of non-private declarations (default: private only)
  --aggressive                    Also drop `have`/`let` binding types and inline long single-use locals
  --max-iters <N>                 Maximum outer (project-wide) fixpoint iterations (default: 3)
  --max-local-iters <N>           Maximum inner (per-file local) fixpoint iterations per outer iteration (default: 3)
  -j, --jobs <N>                  Max parallel file workers across the import DAG (default: auto up to 4; 1 = sequential)
  -v, --verbose                   Print detailed edit and verification logs
  --list-passes                   List all pass names and exit
  -h, --help                      Show this help message and exit
"
  return s

def formatPassList : String := Id.run do
  let mut s := "Available simplification passes (all enabled by default):\n"
  for m in PassConfig.allPasses do
    let pad := String.ofList (List.replicate (max 2 (24 - m.flag.length)) ' ')
    s := s ++ s!"  {m.flag}{pad}{m.description}\n"
  return s

private def parseCsv (s : String) : Array String :=
  (s.splitOn ",").toArray.map (·.trimAscii.copy) |>.filter (!·.isEmpty)

private def parseNameCsv (s : String) : Array Lean.Name :=
  (parseCsv s).map fun str =>
    (str.splitOn ".").foldl (fun acc p => Lean.Name.str acc p) Lean.Name.anonymous

def parseArgs (args : List String) : Except String CliConfig := do
  let mut cfg : CliConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | [] => break
    | "-h" :: tl | "--help" :: tl =>
      cfg := { cfg with showHelp := true }; rest := tl
    | "--list-passes" :: tl =>
      cfg := { cfg with listPasses := true }; rest := tl
    | "-i" :: tl | "--in-place" :: tl =>
      cfg := { cfg with inPlace := true, dryRun := false }; rest := tl
    | "--dry-run" :: tl =>
      cfg := { cfg with dryRun := true, inPlace := false }; rest := tl
    | "--diff" :: tl =>
      cfg := { cfg with showDiff := true }; rest := tl
    | "--verify" :: tl =>
      cfg := { cfg with verify := true }; rest := tl
    | "--no-verify" :: tl =>
      cfg := { cfg with verify := false }; rest := tl
    | "--allow-dead-public" :: tl =>
      cfg := { cfg with allowDeadPublic := true }; rest := tl
    | "--allow-inline-public" :: tl =>
      cfg := { cfg with allowInlinePublic := true }; rest := tl
    | "--aggressive" :: tl =>
      cfg := { cfg with aggressive := true }; rest := tl
    | "-v" :: tl | "--verbose" :: tl =>
      cfg := { cfg with verbose := true }; rest := tl
    | "--all" :: tl =>
      cfg := { cfg with passes := PassConfig.allEnabled }; rest := tl
    | "--no-all" :: tl | "--none" :: tl =>
      cfg := { cfg with passes := PassConfig.allDisabled }; rest := tl
    | "--project" :: dir :: tl | "--lake" :: dir :: tl =>
      cfg := { cfg with projectDir? := some ⟨dir⟩ }; rest := tl
    | "--roots" :: csv :: tl =>
      cfg := { cfg with roots := cfg.roots ++ parseNameCsv csv }; rest := tl
    | "--max-iters" :: nStr :: tl =>
      match nStr.toNat? with
      | some n => cfg := { cfg with maxIters := max 1 n }; rest := tl
      | none => throw s!"invalid integer for --max-iters: {nStr}"
    | "--max-local-iters" :: nStr :: tl =>
      match nStr.toNat? with
      | some n => cfg := { cfg with maxLocalIters := max 1 n }; rest := tl
      | none => throw s!"invalid integer for --max-local-iters: {nStr}"
    | "-j" :: nStr :: tl | "--jobs" :: nStr :: tl =>
      match nStr.toNat? with
      | some n => cfg := { cfg with jobs := n }; rest := tl
      | none => throw s!"invalid integer for --jobs: {nStr}"
    | "--enable" :: csv :: tl =>
      let mut p := cfg.passes
      for name in parseCsv csv do
        match p.setByName? name true with
        | some p' => p := p'
        | none => throw s!"unknown pass '{name}' (use --list-passes)"
      cfg := { cfg with passes := p }; rest := tl
    | "--disable" :: csv :: tl =>
      let mut p := cfg.passes
      for name in parseCsv csv do
        match p.setByName? name false with
        | some p' => p := p'
        | none => throw s!"unknown pass '{name}' (use --list-passes)"
      cfg := { cfg with passes := p }; rest := tl
    | arg :: tl =>
      if arg.startsWith "--enable=" then
        let csv := (arg.drop 9).copy
        let mut p := cfg.passes
        for name in parseCsv csv do
          match p.setByName? name true with
          | some p' => p := p'
          | none => throw s!"unknown pass '{name}' (use --list-passes)"
        cfg := { cfg with passes := p }; rest := tl
      else if arg.startsWith "--disable=" then
        let csv := (arg.drop 10).copy
        let mut p := cfg.passes
        for name in parseCsv csv do
          match p.setByName? name false with
          | some p' => p := p'
          | none => throw s!"unknown pass '{name}' (use --list-passes)"
        cfg := { cfg with passes := p }; rest := tl
      else if arg.startsWith "--project=" then
        cfg := { cfg with projectDir? := some ⟨(arg.drop 10).copy⟩ }; rest := tl
      else if arg.startsWith "--lake=" then
        cfg := { cfg with projectDir? := some ⟨(arg.drop 7).copy⟩ }; rest := tl
      else if arg.startsWith "--roots=" then
        cfg := { cfg with roots := cfg.roots ++ parseNameCsv (arg.drop 8).copy }; rest := tl
      else if arg.startsWith "--max-iters=" then
        let nStr := (arg.drop 12).copy
        match nStr.toNat? with
        | some n => cfg := { cfg with maxIters := max 1 n }; rest := tl
        | none => throw s!"invalid integer for --max-iters: {nStr}"
      else if arg.startsWith "--max-local-iters=" then
        let nStr := (arg.drop 18).copy
        match nStr.toNat? with
        | some n => cfg := { cfg with maxLocalIters := max 1 n }; rest := tl
        | none => throw s!"invalid integer for --max-local-iters: {nStr}"
      else if arg.startsWith "--jobs=" then
        let nStr := (arg.drop 7).copy
        match nStr.toNat? with
        | some n => cfg := { cfg with jobs := n }; rest := tl
        | none => throw s!"invalid integer for --jobs: {nStr}"
      else if arg.startsWith "-j" && arg.length > 2 then
        let nStr := (arg.drop 2).copy
        match nStr.toNat? with
        | some n => cfg := { cfg with jobs := n }; rest := tl
        | none => throw s!"invalid integer for -j: {nStr}"
      else if arg.startsWith "--no-" then
        let passName := (arg.drop 5).copy
        match cfg.passes.setByName? passName false with
        | some p' => cfg := { cfg with passes := p' }; rest := tl
        | none => throw s!"unknown flag '{arg}' (use --help or --list-passes)"
      else if arg.startsWith "--" then
        let passName := (arg.drop 2).copy
        match cfg.passes.setByName? passName true with
        | some p' => cfg := { cfg with passes := p' }; rest := tl
        | none => throw s!"unknown flag '{arg}' (use --help or --list-passes)"
      else if arg.startsWith "-" then
        throw s!"unknown flag '{arg}' (use --help)"
      else
        cfg := { cfg with targets := cfg.targets.push ⟨arg⟩ }; rest := tl
  return cfg

end LeanSimplify
