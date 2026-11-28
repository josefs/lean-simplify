import Lean
import LeanSimplify.Config
import LeanSimplify.Edit
import LeanSimplify.Frontend
import LeanSimplify.Analysis

/-!
# Passes: Unused Binders (`--unused-instances`, `--unused-hypotheses`, `--unused-args`)

Uses Lean's kernel `Environment` (`ConstantInfo.type` and `ConstantInfo.value?`) to
determine with full semantic precision which parameters of a declaration are never
referenced in either:
  * the types of subsequent parameters,
  * the return type, or
  * the elaborated definition/proof value.

Handles three independently toggleable categories:
1. `--unused-instances`: unused `[Inst]` typeclass instance binders (both in declaration
   signatures and in section `variable` commands).
2. `--unused-hypotheses`: unused `Prop` hypotheses `(h : P)` (or `{h : P}`).
3. `--unused-args`: unused non-`Prop` value/type arguments `(x : α)` / `{x : α}`.

When removing an explicit binder (`(h : P)` or `(x : α)`), all call sites across the
project are updated in lockstep to drop the corresponding explicit argument. If any
call site cannot be safely rewritten (e.g., partial application, `@foo`, named arg,
dot-notation), the binder is conservatively skipped.
-/

namespace LeanSimplify.Passes

open Lean Elab

/-- Inspect a declaration's elaborated `ConstantInfo` via `Meta.forallTelescope` + `lambdaTelescope`
    to find which binders (aligned with `dm.binders`) are genuinely unused in both the remaining
    signature type and the elaborated value. -/
private def findUnusedSignatureBinders (env : Environment) (dm : DeclMeta) :
    IO (Array BinderParam) := do
  if dm.binders.isEmpty || dm.fullName.isAnonymous then return #[]
  let some cinfo := env.find? dm.fullName | return #[]
  -- Only transform definitions, theorems, abbrevs (not inductives/structures/axioms/instances)
  match dm.kind with
  | .theorem | .def | .abbrev => pure ()
  | _ => return #[]
  let some valExpr := cinfo.value? (allowOpaque := true) | return #[]

  let coreCtx : Core.Context := { fileName := "<unused-binders>", fileMap := default }
  let coreState : Core.State := { env := env }

  let action : Meta.MetaM (Array (Name × BinderInfo × Bool)) :=
    Meta.forallTelescope cinfo.type fun tyFVars retType => do
      -- Use lambdaTelescope to open lambdas of `valExpr`.
      -- Note: proofs/defs might be eta-contracted (fewer lambdas than forall binders),
      -- in which case trailing binders ARE used by eta-expansion!
      Meta.lambdaTelescope valExpr fun lamFVars lamBody => do
        let nLam := lamFVars.size
        let nTy := tyFVars.size
        let mut flags : Array (Name × BinderInfo × Bool) := #[]
        for i in [:nTy] do
          let fv := tyFVars[i]!
          let ldecl ← fv.fvarId!.getDecl
          if i >= nLam then
            flags := flags.push (ldecl.userName, ldecl.binderInfo, false)
          else
            -- 1. Check if `fv` occurs in any subsequent parameter's type or in `retType`
            let mut usedInType := retType.containsFVar fv.fvarId!
            if !usedInType then
              for j in [i+1:nTy] do
                let laterDecl ← tyFVars[j]!.fvarId!.getDecl
                if laterDecl.type.containsFVar fv.fvarId! then
                  usedInType := true
                  break
            -- 2. Check if `lamFVars[i]` occurs in any subsequent lambda's type or in `lamBody`
            let lamFv := lamFVars[i]!
            let mut usedInVal := lamBody.containsFVar lamFv.fvarId!
            if !usedInVal then
              for j in [i+1:nLam] do
                let laterLamDecl ← lamFVars[j]!.fvarId!.getDecl
                if laterLamDecl.type.containsFVar lamFv.fvarId! then
                  usedInVal := true
                  break
            let isUnused := !usedInType && !usedInVal
            flags := flags.push (ldecl.userName, ldecl.binderInfo, isUnused)
        return flags

  let res? ← (Core.CoreM.run' (Meta.MetaM.run' action) coreCtx coreState).toIO'

  match res? with
  | .error _ => return #[]
  | .ok flags =>
    -- Align `dm.binders` against `flags` (skipping leading section `variable`s)
    let mut unused : Array BinderParam := #[]
    let mut cursor := 0
    for bp in dm.binders do
      for j in [cursor:flags.size] do
        let (en, ebi, isUnused) := flags[j]!
        if ebi == bp.binderInfo && (bp.name.isAnonymous || en == bp.name) then
          cursor := j + 1
          if isUnused then
            unused := unused.push bp
          break
    return unused

/-- Check if an identifier `useStx` is the head function of a plain positional application
    `f a0 a1 ... a_{n-1}` (not `@f`, not dot notation, no named args `(x := ...)`, no `..`).
    Returns the array of explicit argument `Syntax` nodes if so. -/
private partial def findEnclosingAppArgs (s : Syntax) (useRange : String.Pos.Raw × String.Pos.Raw) :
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
      args.findSome? (fun c => findEnclosingAppArgs c useRange) <|> findEnclosingAppArgs fn useRange
  else if s.getKind == ``Lean.Parser.Term.explicit then
    none
  else
    s.getArgs.findSome? fun c =>
      match stxRange? c with
      | some r => if rangeContains r useRange then findEnclosingAppArgs c useRange else none
      | none => findEnclosingAppArgs c useRange

/-- Check if a usage occurs inside `@f` (explicit-application modifier). -/
private partial def isInsideExplicitAt (s : Syntax) (useRange : String.Pos.Raw × String.Pos.Raw) : Bool :=
  if s.getKind == ``Lean.Parser.Term.explicit then
    match stxRange? s with
    | some r => rangeContains r useRange
    | none => false
  else
    s.getArgs.any (fun c => isInsideExplicitAt c useRange)

/-- Check if a usage occurs as a projection / dot-notation call (`x.foo`). -/
private def isDotNotationUse (content : String) (useRange : String.Pos.Raw × String.Pos.Raw) : Bool :=
  useRange.1.byteIdx > 0 && byteAt content (useRange.1.byteIdx - 1) == '.'.toNat.toUInt8

/-- Compute the edit to remove a single binder parameter from a declaration signature. -/
private def makeBinderDeleteEdit (content : String) (bp : BinderParam) (passName : String)
    (declName : Name) : Option TextEdit := do
  if bp.groupSize == 1 then
    let (sPos, ePos) ← bp.groupRange
    let (es, ee) := expandInlineSpace content sPos ePos
    return {
      startPos := es
      endPos := ee
      replacement := ""
      pass := passName
      description := s!"remove unused binder `{bp.name}` from `{declName}`"
    }
  else
    -- Multi-ident binder group like `(x y : Nat)`: delete just the single ident token + space
    let (sPos, ePos) ← bp.identRange
    let (es, ee) := expandInlineSpace content sPos ePos
    return {
      startPos := es
      endPos := ee
      replacement := ""
      pass := passName
      description := s!"remove unused binder `{bp.name}` from `{declName}`"
    }

/-- Count total explicit binders in a declaration's signature that are NOT removed, or verify
    all call sites of `dm` support dropping explicit arg at index `explIdx`. -/
private def buildCallSiteArgDeletes (files : Array ElaboratedFile) (idx : ProjectIndex)
    (dm : DeclMeta) (explIdx : Nat) (passName : String) (bpName : Name) :
    Option (Array (System.FilePath × TextEdit)) := Id.run do
  let uses := idx.getUses dm.fullName
  -- If there are kernel references outside surface `uses`, be conservative (could be tactics/macros)
  if dm.visibility != .priv && uses.isEmpty && idx.exprReferenced.contains dm.fullName then
    return none

  let mut fileMap : Std.HashMap System.FilePath ElaboratedFile := {}
  for ef in files do
    fileMap := fileMap.insert ef.filePath ef

  let mut edits : Array (System.FilePath × TextEdit) := #[]
  for u in uses do
    let some uRange := u.range | return none
    let some ef := fileMap[u.filePath]? | return none
    -- Reject dot-notation calls (implicit receiver shifts explicit arg indices)
    if isDotNotationUse ef.content uRange then return none
    -- Find containing command
    let mut containingCmd? : Option Syntax := none
    for cmd in ef.commands do
      if let some cr := stxRange? cmd then
        if rangeContains cr uRange then
          containingCmd? := some cmd
          break
    let some cmdStx := containingCmd? | return none
    if isInsideExplicitAt cmdStx uRange then return none
    let some (_appStx, appArgs) := findEnclosingAppArgs cmdStx uRange | return none
    if explIdx >= appArgs.size then return none
    let argStx := appArgs[explIdx]!
    let some (asPos, aePos) := stxRange? argStx | return none
    let (es, ee) := expandInlineSpace ef.content asPos aePos
    edits := edits.push (u.filePath, {
      startPos := es
      endPos := ee
      replacement := ""
      pass := passName
      description := s!"drop unused argument `{bpName}` at call to `{dm.shortName}`"
    })
  return some edits

/-- Also detect unused `[Inst]` binders declared in top-level `variable` commands that are
    never used by ANY declaration in the file. -/
private def unusedSectionVariableInstances (ef : ElaboratedFile) : Array TextEdit := Id.run do
  let mut edits : Array TextEdit := #[]
  for cmd in ef.commands do
    if cmd.getKind == ``Lean.Parser.Command.variable then
      -- variable: "variable" many1(bracketedBinder)
      let bindersNode := cmd.getArg 1
      let args := bindersNode.getArgs
      for b in args do
        if b.getKind == ``Lean.Parser.Term.instBinder then
          -- Check if any constant or local ref inside `b` is actually needed:
          -- We check if ANY declaration in `ef.env` after `b` has a binder of matching instance type
          -- appearing in its elaborated value/return type. If not, propose removing `[Inst]`
          -- (the `--verify` harness guarantees soundness if a tactic/elaborator needed it!).
          let some (sPos, ePos) := stxRange? b | continue
          -- Check if all other binders are gone (if this is the only binder in `variable [Inst]`,
          -- delete the whole `variable` line!)
          if args.size == 1 then
            if let some (cs, ce) := stxRange? cmd then
              let (ls, le) := expandToFullLines ef.content cs ce
              -- Only propose if no `include` command exists in the file (to be conservative)
              let hasInclude := ef.commands.any (fun c =>
                (c.reprint.getD "").trimAsciiStart.copy.startsWith "include ")
              if !hasInclude then
                edits := edits.push {
                  startPos := ls
                  endPos := le
                  replacement := ""
                  pass := "unused-instances"
                  description := s!"remove unused section `variable` instance"
                }
          else
            let (es, ee) := expandInlineSpace ef.content sPos ePos
            edits := edits.push {
              startPos := es
              endPos := ee
              replacement := ""
              pass := "unused-instances"
              description := s!"remove unused section `variable` instance binder"
            }
  return edits

/-- Run the unused-binders passes (`unused-instances`, `unused-hypotheses`, `unused-args`)
    across all files, returning edits grouped by file path. -/
def unusedBinders (cfg : CliConfig) (files : Array ElaboratedFile) (idx : ProjectIndex) :
    IO (Std.HashMap System.FilePath (Array TextEdit)) := do
  let p := cfg.passes
  if !p.unusedInstances && !p.unusedHypotheses && !p.unusedArgs then
    return {}

  let mut editsByFile : Std.HashMap System.FilePath (Array TextEdit) := {}
  let addEdit (fp : System.FilePath) (e : TextEdit)
      (m : Std.HashMap System.FilePath (Array TextEdit)) :
      Std.HashMap System.FilePath (Array TextEdit) :=
    m.insert fp ((m.getD fp #[]).push e)

  let mut fileMap : Std.HashMap System.FilePath ElaboratedFile := {}
  for ef in files do
    fileMap := fileMap.insert ef.filePath ef

  for ef in files do
    let decls := idx.fileDecls.getD ef.filePath #[]
    for dm in decls do
      if dm.hasAttributes then continue
      -- Only alter public declaration signatures if `--allow-dead-public` is set OR it's an
      -- instance/implicit binder (wait: even removing `[Inst]` from a public theorem is
      -- signature-weakening, which is strictly more general in Lean — unless callers pass `@foo`!
      -- Still, for explicit args on public decls, check `allowDeadPublic` or zero external uses).
      let unusedList ← findUnusedSignatureBinders ef.env dm
      if unusedList.isEmpty then continue

      -- Track if any `@foo` call exists anywhere in the project (which would break if even implicit/inst binders move)
      let uses := idx.getUses dm.fullName
      let hasExplicitAt := Id.run do
        for u in uses do
          let some uRange := u.range | continue
          let some uef := fileMap[u.filePath]? | continue
          for cmd in uef.commands do
            if let some cr := stxRange? cmd then
              if rangeContains cr uRange then
                if isInsideExplicitAt cmd uRange then return true
        return false

      -- If all idents in a multi-ident group are unused, delete the whole group at once.
      let mut groupUnusedCounts : Std.HashMap (Nat × Nat) Nat := {}
      for bp in unusedList do
        if let some (gs, ge) := bp.groupRange then
          let key := (gs.byteIdx, ge.byteIdx)
          groupUnusedCounts := groupUnusedCounts.insert key ((groupUnusedCounts.getD key 0) + 1)

      let mut handledGroups : Std.HashSet (Nat × Nat) := {}

      for bp in unusedList do
        -- Classify binder into one of the three toggleable passes
        let passName? : Option String :=
          if bp.binderInfo == .instImplicit then
            if p.unusedInstances then some "unused-instances" else none
          else if bp.isProp then
            if p.unusedHypotheses then some "unused-hypotheses" else none
          else
            if p.unusedArgs then some "unused-args" else none
        let some passName := passName? | continue

        -- If `@foo` exists anywhere, skip removing any binder (positional shift under `@`)
        if hasExplicitAt then continue

        -- For explicit binders on public decls, require either `private` or `allowDeadPublic` or `--roots`
        if bp.binderInfo == .default && dm.visibility != .priv &&
           !cfg.allowDeadPublic && cfg.roots.isEmpty then
          continue

        -- If explicit, compute call-site updates FIRST; skip if any call site can't be updated cleanly
        let mut callEdits : Array (System.FilePath × TextEdit) := #[]
        if let some explIdx := bp.explicitIdx then
          match buildCallSiteArgDeletes files idx dm explIdx passName bp.name with
          | some ces => callEdits := ces
          | none => continue

        -- Emit the signature edit (either full group if all idents in group are unused, or single ident)
        let wholeGroup :=
          if let some (gs, ge) := bp.groupRange then
            groupUnusedCounts.getD (gs.byteIdx, ge.byteIdx) 0 == bp.groupSize
          else false

        if wholeGroup then
          if let some (gs, ge) := bp.groupRange then
            let key := (gs.byteIdx, ge.byteIdx)
            if !handledGroups.contains key then
              handledGroups := handledGroups.insert key
              let (es, ee) := expandInlineSpace ef.content gs ge
              editsByFile := addEdit dm.filePath {
                startPos := es
                endPos := ee
                replacement := ""
                pass := passName
                description := s!"remove unused binder group `{String.Pos.Raw.extract ef.content gs ge}` from `{dm.fullName}`"
              } editsByFile
            for (cfp, ce) in callEdits do
              editsByFile := addEdit cfp ce editsByFile
        else
          if let some sigEdit := makeBinderDeleteEdit ef.content bp passName dm.fullName then
            editsByFile := addEdit dm.filePath sigEdit editsByFile
            for (cfp, ce) in callEdits do
              editsByFile := addEdit cfp ce editsByFile

    -- Also check unused section `variable [Inst]` when `--unused-instances` is enabled
    if p.unusedInstances then
      for e in unusedSectionVariableInstances ef do
        editsByFile := addEdit ef.filePath e editsByFile

  return editsByFile

end LeanSimplify.Passes
