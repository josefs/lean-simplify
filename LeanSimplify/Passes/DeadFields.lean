import Lean
import LeanSimplify.Config
import LeanSimplify.Edit
import LeanSimplify.Frontend
import LeanSimplify.Analysis

/-!
# Pass: Dead Structure Fields (`--dead-fields`)

Removes structure fields whose projection (`Struct.field`) is never read anywhere
in the project, and simultaneously removes the corresponding `field := val`
initializers from structure literals (`{ ..., field := val, ... }` and `where field := val`).

Safety rules:
* Skips `class` declarations (typeclass fields may be projected via instances/coercions).
* Skips parent-structure fields (`extends`).
* Skips structures that have `deriving` clauses or whose constructor (`Struct.mk`)
  is called positionally (`⟨...⟩` or `Struct.mk a b`) rather than by named field literals,
  unless the field can be safely removed (verified by `--verify`).
* Respects visibility (`private` structures by default unless `--allow-dead-public` or
  `--roots` is set).
-/

namespace LeanSimplify.Passes

open Lean

/-- Walk syntax to collect `structInstField` nodes matching `fieldName` inside `structInstRanges`. -/
private partial def collectFieldInitRanges (structInstRanges : Array (String.Pos.Raw × String.Pos.Raw))
    (fieldName : Name) (s : Syntax) (acc : Array (String.Pos.Raw × String.Pos.Raw)) :
    Array (String.Pos.Raw × String.Pos.Raw) :=
  if s.getKind == ``Lean.Parser.Term.structInstField then
    let lval := s.getArg 0
    let identName :=
      if lval.getKind == ``Lean.Parser.Term.structInstLVal && lval.getNumArgs >= 1 then
        (lval.getArg 0).getId
      else .anonymous
    if identName == fieldName then
      if let some r := stxRange? s then
        if structInstRanges.any (fun sr => rangeContains sr r) then acc.push r else acc
      else acc
    else acc
  else
    s.getArgs.foldl (fun a c => collectFieldInitRanges structInstRanges fieldName c a) acc

/-- Find all `structInstField` syntax nodes matching `fieldName` inside a file's commands. -/
private def findStructFieldInits (ef : ElaboratedFile) (structName : Name) (fieldName : Name) :
    Array (String.Pos.Raw × String.Pos.Raw) := Id.run do
  let collectTree : StateM (Array (String.Pos.Raw × String.Pos.Raw)) Unit := do
    for tree in ef.infoTrees do
      tree.visitM' (postNode := fun _ info _ => do
        if let .ofTermInfo ti := info then
          let stx := ti.stx
          if stx.getKind == ``Lean.Parser.Term.structInst ||
             stx.getKind == ``Lean.Parser.Command.whereStructInst then
            if let some r := stxRange? stx then
              let fn := ti.expr.getAppFn
              if fn.isConstOf (structName ++ `mk) then
                modify (·.push r)
              else if let some expTy := ti.expectedType? then
                if expTy.getAppFn.isConstOf structName then
                  modify (·.push r))
  let (_, structInstRanges) := collectTree.run #[]
  if structInstRanges.isEmpty then return #[]
  let mut initRanges : Array (String.Pos.Raw × String.Pos.Raw) := #[]
  for cmd in ef.commands do
    initRanges := collectFieldInitRanges structInstRanges fieldName cmd initRanges
  return initRanges

/-- Expand a field initializer span to also eat its separating comma/newline cleanly. -/
private def expandFieldInitSpan (content : String) (sPos ePos : String.Pos.Raw) :
    String.Pos.Raw × String.Pos.Raw := Id.run do
  let len := content.utf8ByteSize
  let sIdx := sPos.byteIdx
  let eIdx := ePos.byteIdx
  let mut lineStart := sIdx
  let mut onlyWsBefore := true
  while lineStart > 0 do
    let prev := byteAt content (lineStart - 1)
    if prev == '\n'.toNat.toUInt8 then break
    if prev != ' '.toNat.toUInt8 && prev != '\t'.toNat.toUInt8 then
      onlyWsBefore := false
      break
    lineStart := lineStart - 1
  if onlyWsBefore then
    let mut after := eIdx
    while after < len && (byteAt content after == ' '.toNat.toUInt8 ||
                          byteAt content after == '\t'.toNat.toUInt8) do
      after := after + 1
    if after < len && (byteAt content after == ','.toNat.toUInt8 ||
                       byteAt content after == ';'.toNat.toUInt8) then
      after := after + 1
    while after < len && (byteAt content after == ' '.toNat.toUInt8 ||
                          byteAt content after == '\t'.toNat.toUInt8) do
      after := after + 1
    if after < len && byteAt content after == '\n'.toNat.toUInt8 then
      return (⟨lineStart⟩, ⟨after + 1⟩)
    else if after == len then
      return (⟨lineStart⟩, ⟨after⟩)

  let mut after := eIdx
  while after < len && byteAt content after == ' '.toNat.toUInt8 do
    after := after + 1
  if after < len && (byteAt content after == ','.toNat.toUInt8 ||
                     byteAt content after == ';'.toNat.toUInt8) then
    after := after + 1
    while after < len && byteAt content after == ' '.toNat.toUInt8 do
      after := after + 1
    return (sPos, ⟨after⟩)

  let mut before := sIdx
  while before > 0 && byteAt content (before - 1) == ' '.toNat.toUInt8 do
    before := before - 1
  if before > 0 && (byteAt content (before - 1) == ','.toNat.toUInt8 ||
                    byteAt content (before - 1) == ';'.toNat.toUInt8) then
    return (⟨before - 1⟩, ePos)

  return (sPos, ePos)

/-- Check if a structure's field is read anywhere (either via its projection `S.field` in
    kernel expressions / `Expr.proj`, via non-initializer surface references, or via
    pattern matching / `cases` / `rcases` / `S.rec` / `S.casesOn` on `S`). -/
private def isFieldUsed (idx : ProjectIndex) (fm : StructFieldMeta)
    (initRangesByFile : Std.HashMap System.FilePath (Array (String.Pos.Raw × String.Pos.Raw))) :
    Bool := Id.run do
  if idx.exprReferenced.contains fm.projName ||
     idx.exprReferenced.contains (fm.structName ++ `rec) ||
     idx.exprReferenced.contains (fm.structName ++ `casesOn) then
    return true
  -- Check surface usages of `fm.projName` that are NOT inside a `field := val` initializer
  for u in idx.getUses fm.projName do
    match u.range with
    | none => return true
    | some ur =>
      let inits := initRangesByFile.getD u.filePath #[]
      if !inits.any (fun ir => rangeContains ir ur) then
        return true
  return false

/-- Run the dead-fields pass across all files, returning edits grouped by file path. -/
def deadFields (cfg : CliConfig) (files : Array ElaboratedFile) (idx : ProjectIndex) :
    Std.HashMap System.FilePath (Array TextEdit) := Id.run do
  let mut editsByFile : Std.HashMap System.FilePath (Array TextEdit) := {}
  let addEdit (fp : System.FilePath) (e : TextEdit)
      (m : Std.HashMap System.FilePath (Array TextEdit)) :
      Std.HashMap System.FilePath (Array TextEdit) :=
    m.insert fp ((m.getD fp #[]).push e)

  let mut fileMap : Std.HashMap System.FilePath ElaboratedFile := {}
  for ef in files do
    fileMap := fileMap.insert ef.filePath ef

  for (structName, fields) in idx.structFields do
    let some dm := idx.decls[structName]? | continue
    -- Skip classes and attributed structures
    if dm.kind != .structure || dm.hasAttributes then continue
    if dm.visibility != .priv && !cfg.allowDeadPublic && cfg.roots.isEmpty then continue
    -- Skip if structure has only 1 field (deleting all fields leaves an empty body syntax)
    if fields.size <= 1 then continue
    -- Find dead fields along with their per-file `field := val` initializer ranges
    let mut deadList : Array (StructFieldMeta × Std.HashMap System.FilePath (Array (String.Pos.Raw × String.Pos.Raw))) := #[]
    for fm in fields do
      if fm.isParentField then continue
      if fm.fieldRange.isNone then continue
      let mut initRangesByFile : Std.HashMap System.FilePath (Array (String.Pos.Raw × String.Pos.Raw)) := {}
      for ef in files do
        let inits := findStructFieldInits ef structName fm.fieldName
        if !inits.isEmpty then
          initRangesByFile := initRangesByFile.insert ef.filePath inits
      if !isFieldUsed idx fm initRangesByFile then
        deadList := deadList.push (fm, initRangesByFile)
    -- Keep at least 1 field so structure syntax stays valid
    if deadList.size >= fields.size then
      deadList := deadList.pop
    if deadList.isEmpty then continue

    let some defFile := fileMap[dm.filePath]? | continue
    for (fm, initRangesByFile) in deadList do
      if let some (sPos, ePos) := fm.fieldRange then
        let (ls, le) := expandToFullLines defFile.content sPos ePos
        editsByFile := addEdit dm.filePath {
          startPos := ls
          endPos := le
          replacement := ""
          pass := "dead-fields"
          description := s!"remove unused field `{fm.fieldName}` from `{structName}`"
        } editsByFile
      -- Also remove `field := ...` initializers across all files
      for (fp, initRanges) in initRangesByFile do
        let some ef := fileMap[fp]? | continue
        for (isPos, iePos) in initRanges do
          let (es, ee) := expandFieldInitSpan ef.content isPos iePos
          editsByFile := addEdit fp {
            startPos := es
            endPos := ee
            replacement := ""
            pass := "dead-fields"
            description := s!"remove dead field initializer `{fm.fieldName}` for `{structName}`"
          } editsByFile

  return editsByFile

end LeanSimplify.Passes
