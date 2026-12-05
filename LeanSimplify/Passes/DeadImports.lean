import Lean
import LeanSimplify.Edit
import LeanSimplify.Frontend
import LeanSimplify.Analysis

/-!
# Pass: Dead Imports (`--dead-imports`)

Removes `import` statements that are unused by the elaborated file.
A direct import `M` is kept if any constant, notation/syntax, instance, or
environment extension contribution from `M` (or a module reachable only through `M`)
is needed by the file.

Because Lean's `Environment` records which module defines every constant referenced
by local declarations (and `InfoTree` records every surface reference), we first
collect all directly-needed imported modules, compute the minimal subset of direct
imports that covers them, and propose deleting any uncovered imports. The
verification harness (`--verify`) guarantees that if an import was needed solely
for tactics, coercions, typeclass instances, or `simp` lemmas, removing it is
automatically caught and rolled back!
-/

namespace LeanSimplify.Passes

open Lean Elab

/-- Collect all module names transitively imported by `modName` in `env`. -/
private def transitiveImportsOf (env : Environment) (modName : Name) : Std.HashSet Name := Id.run do
  let header := env.header
  let some startIdx := header.moduleNames.idxOf? modName | return {}
  let mut visited : Std.HashSet Nat := {}
  let mut queue : Array Nat := #[startIdx]
  let mut result : Std.HashSet Name := {}
  while !queue.isEmpty do
    let idx := queue.back!
    queue := queue.pop
    if visited.contains idx then continue
    visited := visited.insert idx
    if h : idx < header.moduleNames.size then
      result := result.insert header.moduleNames[idx]
    if h : idx < header.moduleData.size then
      for imp in header.moduleData[idx].imports do
        if let some impIdx := header.moduleNames.idxOf? imp.module then
          if !visited.contains impIdx then
            queue := queue.push impIdx
  return result

/-- Collect all module names that define at least one constant referenced by `ef`. -/
private def neededModules (ef : ElaboratedFile) : Std.HashSet Name := Id.run do
  let env := ef.env
  let mut needed : Std.HashSet Name := {}

  let recordConst (c : Name) (acc : Std.HashSet Name) : Std.HashSet Name :=
    match env.getModuleIdxFor? c with
    | some modIdx =>
      if h : modIdx.toNat < env.header.moduleNames.size then
        acc.insert env.header.moduleNames[modIdx.toNat]
      else acc
    | none => acc

  -- 1. Constants referenced in local kernel declarations (types & values)
  for (_name, cinfo) in env.constants.map₂ do
    let mut cs := collectExprConsts cinfo.type
    if let some v := cinfo.value? (allowOpaque := true) then
      cs := collectExprConsts v cs
    for c in cs do
      needed := recordConst c needed

  -- 2. Surface references from InfoTree (`moduleRefs`), including tactics/notations/macros
  for (refIdent, refInfo) in ef.moduleRefs do
    if !refInfo.usages.isEmpty then
      if let .const _ c := refIdent then
        needed := recordConst c.toName needed

  return needed

/-- Parse individual `import ...` syntax nodes from `ef.headerStx`. -/
private partial def extractImportNodes (headerStx : Syntax) : Array (Name × Syntax) :=
  let rec visit (s : Syntax) (acc : Array (Name × Syntax)) : Array (Name × Syntax) :=
    if s.getKind == ``Lean.Parser.Module.import then
      let modName := Id.run do
        for arg in s.getArgs do
          if arg.isIdent then return arg.getId
          for sub in arg.getArgs do
            if sub.isIdent then return sub.getId
        return .anonymous
      if !modName.isAnonymous then acc.push (modName, s) else acc
    else
      s.getArgs.foldl (fun a c => visit c a) acc
  visit headerStx #[]

/-- Run the dead-imports pass on a single elaborated file. When `allowShrink` is false (the module
    is imported elsewhere in the project or is a library root), only imports already covered by
    another direct import are removed, so the module's transitive import closure is unchanged and
    downstream modules cannot break. -/
def deadImports (ef : ElaboratedFile) (allowShrink : Bool := true) : Array TextEdit := Id.run do
  let importNodes := extractImportNodes ef.headerStx
  if importNodes.isEmpty then return #[]

  let needed := neededModules ef
  -- Precompute transitive closure of each direct import
  let mut closures : Array (Name × Syntax × Std.HashSet Name) := #[]
  for (modName, stx) in importNodes do
    closures := closures.push (modName, stx, transitiveImportsOf ef.env modName)

  let mut edits : Array TextEdit := #[]
  for i in [:closures.size] do
    let (modName, stx, myClosure) := closures[i]!
    -- Check whether any needed module in `myClosure` is NOT covered by the other kept imports.
    -- Also check if `modName` is strictly redundant (covered by another direct import).
    let mut uniquelyProvidesNeeded := false
    for m in needed do
      if myClosure.contains m then
        let mut coveredByOther := false
        for j in [:closures.size] do
          if j != i then
            let (_, _, otherClosure) := closures[j]!
            if otherClosure.contains m then
              coveredByOther := true
              break
        if !coveredByOther then
          uniquelyProvidesNeeded := true
          break
    let redundant := Id.run do
      for j in [:closures.size] do
        if j != i && closures[j]!.2.2.contains modName then return true
      return false
    if !uniquelyProvidesNeeded && (allowShrink || redundant) then
      if let some (sPos, ePos) := stxRange? stx then
        let (ls, le) := expandToFullLines ef.content sPos ePos
        edits := edits.push {
          startPos := ls
          endPos := le
          replacement := ""
          pass := "dead-imports"
          description := s!"remove unused import `{modName}`"
        }

  return edits

end LeanSimplify.Passes
