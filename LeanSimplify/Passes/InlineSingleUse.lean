import Lean
import LeanSimplify.Config
import LeanSimplify.Edit
import LeanSimplify.Frontend
import LeanSimplify.Analysis

/-!
# Pass: Single-Use Inlining (`--inline-single-use`)

Inlines non-recursive definitions, abbreviations, and helper lemmas that are used
**strictly once** across the entire project, then removes the now-dead definition.

Supported forms:
1. **Nullary (`def c := rhs` / `abbrev c := rhs` / `theorem h : P := rhs`)**:
   Replaces the single reference `c` with `rhs` (parenthesized if not atomic) and
   deletes the declaration.
2. **Simple parameterized (`def f (x : T1) (y : T2) := body` or `theorem h (x : T1) : P := body`)**:
   When the single call site is a full positional application `f e1 e2`, beta-substitutes
   `x ↦ (e1)`, `y ↦ (e2)` into `body` (at identifier token boundaries, avoiding capture),
   replaces `f e1 e2` with the substituted body, and deletes `f`.

Safety rules:
* Strictly enforces **single-use**: `uses.size == 1` AND kernel `exprRefCounts <= 1`.
* Never inlines recursive declarations (`dm.isRecursive`).
* Never inlines declarations with attributes (`@[simp]`, `@[ext]`, `@[coe]`, etc.).
* Never inlines `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque`.
* Only inlines `private` declarations by default unless `--allow-inline-public` is set.
* Only inlines simple `:= body` (`declValSimple`) definitions without `where` clauses
  or `termination_by` suffixes.
* For `theorem`/`lemma` whose body is a `by ...` tactic block, wraps it as `(by ...)`
  (or unwraps when used inside `exact h`) — and `--verify` ensures elaboration succeeds.
-/

namespace LeanSimplify.Passes

open Lean

/-- Check whether a Lean source snippet is already syntactically atomic (doesn't need parens
    when substituted into an application or operator position). -/
def isAtomicText (s : String) : Bool := Id.run do
  let t := s.trimAscii.copy
  if t.isEmpty then return true
  let isIdChar (c : Char) := Lean.isIdRest c || c == '.' || c == '!' || c == '?'
  let chars := t.toList
  -- Optional leading bracket group, e.g. `(f x)` or `⟨a, b⟩`
  let mut rest := chars
  match chars.head? with
  | some openCh =>
    let closeCh? : Option Char :=
      if openCh == '(' then some ')' else if openCh == '[' then some ']'
      else if openCh == '{' then some '}' else if openCh == '⟨' then some '⟩' else none
    if let some closeCh := closeCh? then
      let mut depth : Int := 0
      let mut idx := 0
      let mut closeIdx? : Option Nat := none
      for c in chars do
        if c == openCh then depth := depth + 1
        else if c == closeCh then depth := depth - 1
        if depth == 0 then
          closeIdx? := some idx
          break
        idx := idx + 1
      let some closeIdx := closeIdx? | return false
      rest := chars.drop (closeIdx + 1)
      -- What follows the group must be a projection chain such as `.symm.trans`
      if !rest.isEmpty && rest.head! != '.' then return false
  | none => pure ()
  -- Plain identifier, numeric literal, or projection chain (no spaces, no operators)
  return rest.all isIdChar

/-- Wrap `s` in parentheses if it is not already atomic. -/
def wrapParensIfNeeded (s : String) : String :=
  let t := s.trimAscii.copy
  if isAtomicText t then t else s!"({t})"

/-- Check if a character can be part of a Lean identifier. -/
private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Substitute identifier occurrences in `body` according to `substMap` (`paramName -> replacement`),
    only matching whole identifier tokens (not preceded by `.`, not part of a larger identifier,
    and skipping string literals and line comments). -/
def substIdentifiers (body : String) (substMap : Std.HashMap String String) : String := Id.run do
  if substMap.isEmpty then return body
  let chars := body.toList.toArray
  let n := chars.size
  let mut out := ""
  let mut i := 0
  while i < n do
    let c := chars[i]!
    -- Skip string literals
    if c == '"' then
      out := out.push c
      i := i + 1
      while i < n do
        let ch := chars[i]!
        out := out.push ch
        i := i + 1
        if ch == '\\' && i < n then
          out := out.push chars[i]!
          i := i + 1
        else if ch == '"' then
          break
      continue
    -- Skip line comments `-- ...`
    if c == '-' && i + 1 < n && chars[i + 1]! == '-' then
      while i < n && chars[i]! != '\n' do
        out := out.push chars[i]!
        i := i + 1
      continue
    -- Check identifier start
    if c.isAlpha || c == '_' then
      let start := i
      let precededByDot := start > 0 && chars[start - 1]! == '.'
      let mut tok := ""
      while i < n && isIdentChar chars[i]! do
        tok := tok.push chars[i]!
        i := i + 1
      if !precededByDot then
        if let some repl := substMap[tok]? then
          out := out ++ repl
        else
          out := out ++ tok
      else
        out := out ++ tok
    else
      out := out.push c
      i := i + 1
  return out

/-- Extract the raw RHS text of a `declValSimple` node (rejecting `where` clauses / `termination_by`). -/
private def extractSimpleBodyText (content : String) (valStx : Syntax) : Option (String × Bool) := do
  -- declValSimple: " :=" declBody Termination.suffix (optional Term.whereDecls)
  let simpleNode :=
    if valStx.getKind == ``Lean.Parser.Command.declValSimple then valStx
    else if valStx.getNumArgs >= 1 && (valStx.getArg 0).getKind == ``Lean.Parser.Command.declValSimple then
      valStx.getArg 0
    else Syntax.missing
  if simpleNode.isMissing || simpleNode.getNumArgs < 4 then none
  -- Reject if `Termination.suffix` or `whereDecls` is non-empty
  let termSuffix := simpleNode.getArg 2
  let whereDecls := simpleNode.getArg 3
  let hasTermination := termSuffix.getArgs.any (fun a => !a.isNone)
  if hasTermination then none
  if !whereDecls.isNone then none
  let bodyStx := simpleNode.getArg 1
  let (sPos, ePos) ← stxRange? bodyStx
  let raw := (String.Pos.Raw.extract content sPos ePos).trimAscii.copy
  if raw.isEmpty then none
  let isTactic := bodyStx.getKind == ``Lean.Parser.Term.byTactic || raw.startsWith "by " || raw.startsWith "by\n"
  return (raw, isTactic)

/-- Find the enclosing `Term.app` node if `useRange` is its head function. -/
private partial def findAppAtUse (s : Syntax) (useRange : String.Pos.Raw × String.Pos.Raw) :
    Option (Syntax × Array Syntax) :=
  if s.getKind == ``Lean.Parser.Term.app then
    let fn := s.getArg 0
    let args := (s.getArg 1).getArgs
    let fnMatches := match stxRange? fn with
      | some r => r.1 == useRange.1 && r.2 == useRange.2
      | none => false
    if fnMatches then
      let ok := args.all fun a =>
        a.getKind != ``Lean.Parser.Term.namedArgument &&
        a.getKind != ``Lean.Parser.Term.ellipsis
      if ok then some (s, args) else none
    else
      args.findSome? (fun c => findAppAtUse c useRange) <|> findAppAtUse fn useRange
  else if s.getKind == ``Lean.Parser.Term.explicit then
    none
  else
    s.getArgs.findSome? fun c =>
      match stxRange? c with
      | some r => if rangeContains r useRange then findAppAtUse c useRange else none
      | none => findAppAtUse c useRange

/-- Check whether `useRange` is inside a `by` tactic `exact <use>` where we can inline directly. -/
private partial def findEnclosingExact (s : Syntax) (useRange : String.Pos.Raw × String.Pos.Raw) :
    Option Syntax :=
  if s.getKind == ``Lean.Parser.Tactic.exact then
    let arg := s.getArg 1
    match stxRange? arg with
    | some r => if r.1 == useRange.1 && r.2 == useRange.2 then some s else none
    | none => none
  else
    s.getArgs.findSome? fun c =>
      match stxRange? c with
      | some r => if rangeContains r useRange then findEnclosingExact c useRange else none
      | none => findEnclosingExact c useRange

/-- Run the single-use inlining pass across all files, returning edits grouped by file path. -/
def inlineSingleUse (cfg : CliConfig) (files : Array ElaboratedFile) (idx : ProjectIndex) :
    Std.HashMap System.FilePath (Array TextEdit) := Id.run do
  let mut editsByFile : Std.HashMap System.FilePath (Array TextEdit) := {}
  let addEdit (fp : System.FilePath) (e : TextEdit)
      (m : Std.HashMap System.FilePath (Array TextEdit)) :
      Std.HashMap System.FilePath (Array TextEdit) :=
    m.insert fp ((m.getD fp #[]).push e)

  let mut fileMap : Std.HashMap System.FilePath ElaboratedFile := {}
  for ef in files do
    fileMap := fileMap.insert ef.filePath ef

  -- Track which declarations are being inlined so we don't chain-inline two mutually
  -- interacting declarations in the same iteration (the fixpoint loop will handle chains cleanly!).
  let mut touchedDecls : Std.HashSet Name := {}

  for ef in files do
    let decls := idx.fileDecls.getD ef.filePath #[]
    for dm in decls do
      if dm.fullName.isAnonymous then continue
      -- Only inline def, abbrev, theorem
      match dm.kind with
      | .def | .abbrev | .theorem => pure ()
      | _ => continue
      if dm.isRecursive || dm.hasAttributes then continue
      if dm.fullName == `main || dm.shortName == `main then continue
      -- Respect visibility policy
      if dm.visibility != .priv && !cfg.allowInlinePublic then continue
      -- Strictly single-use check!
      let uses := idx.getUses dm.fullName
      if uses.size != 1 then continue
      -- Also verify kernel-level reference count is <= 1 (no hidden uses via simp/tactics/macros)
      if idx.exprRefCounts.getD dm.fullName 0 > 1 then continue
      -- Don't inline into a declaration that was already touched in this iteration
      let u := uses[0]!
      if let some pDecl := u.parentDecl? then
        if touchedDecls.contains pDecl then continue
      if touchedDecls.contains dm.fullName then continue

      -- Must have a simple `:= body`
      let some valStx := dm.valStx? | continue
      let some (rawBody, isTactic) := extractSimpleBodyText ef.content valStx | continue
      -- Skip huge multi-line tactic blocks when inlining into non-exact positions
      let isMultiLine := rawBody.contains '\n'
      -- Skip declarations that have implicit/instance parameters (unless nullary or only explicit params)
      let hasNonExplicit := dm.binders.any (fun b => b.binderInfo != .default)
      if hasNonExplicit then continue
      -- Check all binders have usable names
      let hasAnonBinder := dm.binders.any (fun b => b.name.isAnonymous)
      if hasAnonBinder then continue
      -- Check if declaration uses section `variable`s (if elaborated forall count > explicit signature binders, skip)
      let some cinfo := ef.env.find? dm.fullName | continue
      let totalForalls := Id.run do
        let mut t := cinfo.type
        let mut n := 0
        while t.isForall do
          let .forallE _ _ b _ := t | break
          n := n + 1
          t := b
        return n
      -- If `totalForalls > dm.binders.size`, section variables were auto-bound (only safe if same file & same section; skip cross-file)
      if totalForalls > dm.binders.size && u.filePath != dm.filePath then continue

      let some uRange := u.range | continue
      let some useFile := fileMap[u.filePath]? | continue
      -- Never inline into dot-notation (`x.foo`)
      if uRange.1.byteIdx > 0 &&
         byteAt useFile.content (uRange.1.byteIdx - 1) == '.'.toNat.toUInt8 then
        continue

      -- Find the command containing the single usage
      let mut useCmd? : Option Syntax := none
      for cmd in useFile.commands do
        if let some cr := stxRange? cmd then
          if rangeContains cr uRange then
            useCmd? := some cmd
            break
      let some useCmd := useCmd? | continue

      -- Build the replacement edit at the call site
      let callEdit? : Option TextEdit := Id.run do
        if dm.binders.isEmpty then
          -- Nullary inline
          if isTactic then
            -- If used as `exact h`, replace `exact h` with body stripped of `by ` if single-line
            if !isMultiLine then
              if let some exactStx := findEnclosingExact useCmd uRange then
                if let some (es, ee) := stxRange? exactStx then
                  let stripped := (rawBody.drop 2).trimAscii.copy
                  return some {
                    startPos := es
                    endPos := ee
                    replacement := stripped
                    pass := "inline-single-use"
                    description := s!"inline single-use tactic lemma `{dm.shortName}` into `exact`"
                  }
              -- Otherwise wrap `(by ...)`
              return some {
                startPos := uRange.1
                endPos := uRange.2
                replacement := s!"({rawBody})"
                pass := "inline-single-use"
                description := s!"inline single-use `{dm.shortName}`"
              }
            else
              return none
          else
            let repl := wrapParensIfNeeded rawBody
            return some {
              startPos := uRange.1
              endPos := uRange.2
              replacement := repl
              pass := "inline-single-use"
              description := s!"inline single-use `{dm.shortName}`"
            }
        else
          -- Parameterized inline: must be a full positional application with `args.size == dm.binders.size`
          if isTactic && isMultiLine then return none
          let some (appStx, appArgs) := findAppAtUse useCmd uRange | return none
          if appArgs.size != dm.binders.size then return none
          let some (appS, appE) := stxRange? appStx | return none
          let mut substMap : Std.HashMap String String := {}
          for i in [:dm.binders.size] do
            let paramName := dm.binders[i]!.name.toString
            let some (asPos, aePos) := stxRange? appArgs[i]! | return none
            let argText := String.Pos.Raw.extract useFile.content asPos aePos
            substMap := substMap.insert paramName (wrapParensIfNeeded argText)
          let substituted := substIdentifiers rawBody substMap
          let repl := wrapParensIfNeeded substituted
          return some {
            startPos := appS
            endPos := appE
            replacement := repl
            pass := "inline-single-use"
            description := s!"inline and beta-reduce single-use `{dm.shortName}`"
          }

      let some callEdit := callEdit? | continue
      let some (defS, defE) := dm.cmdRange | continue
      let (defLS, defLE) := expandToFullLines ef.content defS defE
      let defDeleteEdit : TextEdit := {
        startPos := defLS
        endPos := defLE
        replacement := ""
        pass := "inline-single-use"
        description := s!"remove inlined single-use declaration `{dm.fullName}`"
      }

      editsByFile := addEdit u.filePath callEdit editsByFile
      editsByFile := addEdit dm.filePath defDeleteEdit editsByFile
      touchedDecls := touchedDecls.insert dm.fullName
      if let some pDecl := u.parentDecl? then
        touchedDecls := touchedDecls.insert pDecl

  return editsByFile

end LeanSimplify.Passes
