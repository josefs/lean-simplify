import Lean
import LeanSimplify.Config
import LeanSimplify.Edit
import LeanSimplify.Frontend
import LeanSimplify.Analysis

/-!
# Pass: Dead Declarations (`--dead-decls`)

Deletes top-level declarations (`theorem`, `lemma`, `def`, `abbrev`, `structure`,
`inductive`, `opaque`) that have zero references across the project.

Safety rules:
* Never deletes `instance`, `class`, `axiom`, `example`, or `main`.
* Never deletes declarations carrying attributes (`@[simp]`, `@[ext]`, `@[export]`,
  `@[coe]`, `@[instance]`, etc.) since they can be invoked implicitly by tactics,
  typeclass synthesis, or FFI.
* By default, only deletes `private` declarations unless `--allow-dead-public` is set
  OR `--roots` specifies root declarations/modules (in which case reachability is
  computed from those roots and anything unreachable is dead).
-/

namespace LeanSimplify.Passes

open Lean

/-- Check whether a declaration is considered a live root and must never be removed. -/
private def isProtectedDecl (cfg : CliConfig) (dm : DeclMeta) : Bool := Id.run do
  -- Never remove instances, classes, axioms, examples, or `main`
  match dm.kind with
  | .instance | .class | .axiom | .example | .other => return true
  | _ => pure ()
  if dm.fullName == `main || dm.shortName == `main then
    return true
  -- Never remove declarations with attributes (`@[simp]`, `@[ext]`, `@[coe]`, etc.)
  if dm.hasAttributes then
    return true
  -- Explicit CLI roots
  if cfg.roots.contains dm.fullName ||
     cfg.roots.contains dm.shortName ||
     cfg.roots.contains dm.moduleName then
    return true
  -- Visibility policy
  if dm.visibility != .priv then
    if !cfg.allowDeadPublic && cfg.roots.isEmpty then
      return true
  return false

/-- Compute reachable declarations from explicit `--roots` (if any). -/
private def computeReachableFromRoots (cfg : CliConfig) (files : Array ElaboratedFile)
    (idx : ProjectIndex) : Std.HashSet Name := Id.run do
  if cfg.roots.isEmpty then return {}
  let mut reachable : Std.HashSet Name := {}
  let mut queue : Array Name := #[]
  for (name, dm) in idx.decls do
    if isProtectedDecl cfg dm then
      reachable := reachable.insert name
      queue := queue.push name
  -- Map each decl to its direct env so we can walk kernel dependencies
  let mut envByMod : Std.HashMap Name Environment := {}
  for ef in files do
    envByMod := envByMod.insert ef.moduleName ef.env

  while !queue.isEmpty do
    let curr := queue.back!
    queue := queue.pop
    if let some dm := idx.decls[curr]? then
      if let some env := envByMod[dm.moduleName]? then
        if let some cinfo := env.find? curr then
          let mut deps := collectExprConsts cinfo.type
          deps := collectExprProjs env cinfo.type deps
          if let some v := cinfo.value? (allowOpaque := true) then
            deps := collectExprConsts v deps
            deps := collectExprProjs env v deps
          for dep in deps do
            if let some owner := ownerDeclOf idx.decls dep then
              if !reachable.contains owner then
                reachable := reachable.insert owner
                queue := queue.push owner
  return reachable

/-- Run the dead-declarations pass on a single file using the project-wide index. -/
def deadDecls (cfg : CliConfig) (files : Array ElaboratedFile) (idx : ProjectIndex)
    (ef : ElaboratedFile) : Array TextEdit := Id.run do
  let decls := idx.fileDecls.getD ef.filePath #[]
  if decls.isEmpty then return #[]

  let useRootReachability := !cfg.roots.isEmpty
  let reachable := if useRootReachability then computeReachableFromRoots cfg files idx else {}

  let mut edits : Array TextEdit := #[]
  for dm in decls do
    if dm.fullName.isAnonymous then continue
    if isProtectedDecl cfg dm then continue
    let isDead :=
      if useRootReachability then
        !reachable.contains dm.fullName
      else
        !idx.isReferenced dm.fullName
    if isDead then
      if let some (sPos, ePos) := dm.cmdRange then
        let (ls, le) := expandToFullLines ef.content sPos ePos
        edits := edits.push {
          startPos := ls
          endPos := le
          replacement := ""
          pass := "dead-decls"
          description := s!"remove dead declaration `{dm.fullName}`"
        }
  return edits

end LeanSimplify.Passes
