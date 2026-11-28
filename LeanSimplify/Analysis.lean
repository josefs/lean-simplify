import Lean
import LeanSimplify.Frontend

/-!
# Semantic Analysis Index

Extracts declaration metadata, constant-reference counts (both per-file and
project-wide), binder classifications, structure field usage, and import
dependencies from elaborated `Environment`, `InfoTree`, and `Syntax`.
-/

namespace LeanSimplify

open Lean Elab

/-- Kind of top-level declaration parsed from source syntax. -/
inductive DeclKind where
  | theorem
  | def
  | abbrev
  | structure
  | class
  | inductive
  | instance
  | axiom
  | opaque
  | example
  | other
  deriving BEq, Repr, Inhabited

/-- Visibility extracted from `declModifiers`. -/
inductive DeclVisibility where
  | regular
  | priv
  | prot
  deriving BEq, Repr, Inhabited

/-- A single binder parsed from a declaration signature (`declSig` / `optDeclSig`). -/
structure BinderParam where
  /-- Syntax of the whole binder group (e.g. `(x y : Nat)` or `[Add α]`). -/
  groupStx : Syntax
  /-- Syntax of this individual identifier (or `_` / groupStx for anonymous `[Inst]`). -/
  identStx : Syntax
  /-- Surface name (may be anonymous for `[Inst]`). -/
  name : Name
  /-- Number of identifiers in `groupStx` (if > 1, we only edit/remove cleanly when removing one or all). -/
  groupSize : Nat
  /-- Position of this identifier inside `groupStx` (0-based). -/
  indexInGroup : Nat
  /-- Binder kind from syntax. -/
  binderInfo : BinderInfo
  /-- Explicit index among explicit binders in the declaration signature (if explicit). -/
  explicitIdx : Option Nat := none
  /-- Overall 0-based index among all parameters in the signature. -/
  paramIdx : Nat := 0
  /-- Whether the elaborated parameter type is a `Prop` (determined from `ConstantInfo.type`). -/
  isProp : Bool := false
  /-- Byte span of `groupStx`. -/
  groupRange : Option (String.Pos.Raw × String.Pos.Raw) := none
  /-- Byte span of `identStx`. -/
  identRange : Option (String.Pos.Raw × String.Pos.Raw) := none
  deriving Inhabited

/-- Metadata about one top-level declaration command in a file. -/
structure DeclMeta where
  /-- Fully qualified elaborated name in `Environment` (may be `.anonymous` for `example`). -/
  fullName : Name
  /-- Short/surface identifier as written in `declId`. -/
  shortName : Name
  /-- Declaration kind. -/
  kind : DeclKind
  /-- Visibility (`regular`, `priv`, `prot`). -/
  visibility : DeclVisibility
  /-- Whether the declaration has any `@[...]` attributes (e.g. `@[simp]`, `@[ext]`, `@[instance]`). -/
  hasAttributes : Bool
  /-- Names of attributes attached to this declaration (best-effort). -/
  attrNames : Array Name := #[]
  /-- Full command syntax (including modifiers/docstrings). -/
  cmdStx : Syntax
  /-- Byte range of the full command. -/
  cmdRange : Option (String.Pos.Raw × String.Pos.Raw)
  /-- Signature syntax (`declSig` or `optDeclSig`), if present. -/
  sigStx? : Option Syntax := none
  /-- Body value syntax (`declVal` / `declValSimple`), if present. -/
  valStx? : Option Syntax := none
  /-- Parsed signature binders. -/
  binders : Array BinderParam := #[]
  /-- Whether the declaration is recursive (references itself in its own value). -/
  isRecursive : Bool := false
  /-- Source file path. -/
  filePath : System.FilePath
  /-- Module name. -/
  moduleName : Name
  deriving Inhabited

/-- Metadata about a single field in a `structure` declaration. -/
structure StructFieldMeta where
  structName : Name
  fieldName : Name
  projName : Name
  fieldStx : Syntax
  fieldRange : Option (String.Pos.Raw × String.Pos.Raw)
  isParentField : Bool := false
  deriving Inhabited

/-- Occurrence of a global constant in a file. -/
structure ConstUse where
  constName : Name
  filePath : System.FilePath
  stx : Syntax
  range : Option (String.Pos.Raw × String.Pos.Raw)
  parentDecl? : Option Name
  deriving Inhabited

/-- Project-wide semantic index built across all elaborated files. -/
structure ProjectIndex where
  /-- Map from elaborated `fullName` -> `DeclMeta`. -/
  decls : Std.HashMap Name DeclMeta := {}
  /-- Ordered list of declarations per file. -/
  fileDecls : Std.HashMap System.FilePath (Array DeclMeta) := {}
  /-- Constant usages recorded from `InfoTree` / `ModuleRefs` (excluding binder definitions & self-refs). -/
  constUses : Std.HashMap Name (Array ConstUse) := {}
  /-- Set of constants referenced anywhere in any elaborated `ConstantInfo` expression (term or type) across all files. -/
  exprReferenced : Std.HashSet Name := {}
  /-- Count of distinct declarations whose elaborated type/value mentions a constant. -/
  exprRefCounts : Std.HashMap Name Nat := {}
  /-- Structure fields per structure name. -/
  structFields : Std.HashMap Name (Array StructFieldMeta) := {}
  deriving Inhabited

/-- Helper: get `(startPos, endPos)` of a `Syntax` node (without leading/trailing trivia). -/
def stxRange? (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) :=
  match stx.getPos?, stx.getTailPos? with
  | some s, some e => some (s, e)
  | _, _ => none

/-- Check whether `inner` byte range is contained inside `outer` byte range. -/
def rangeContains (outer inner : String.Pos.Raw × String.Pos.Raw) : Bool :=
  outer.1.byteIdx <= inner.1.byteIdx && inner.2.byteIdx <= outer.2.byteIdx

/-- Collect all constant names appearing inside a Lean kernel `Expr`. -/
def collectExprConsts (e : Expr) (acc : Std.HashSet Name := {}) : Std.HashSet Name :=
  e.foldConsts acc fun c s => s.insert c

/-- Collect all structure field projection names (`Struct.field`) used via `Expr.proj` inside `e`. -/
partial def collectExprProjs (env : Environment) (e : Expr) (acc : Std.HashSet Name := {}) :
    Std.HashSet Name :=
  match e with
  | .proj structName idx s =>
    let acc :=
      match getStructureInfo? env structName with
      | some sinfo =>
        if h : idx < sinfo.fieldNames.size then
          acc.insert (structName ++ sinfo.fieldNames[idx])
        else acc
      | none => acc
    collectExprProjs env s acc
  | .app f a => collectExprProjs env a (collectExprProjs env f acc)
  | .lam _ t b _ => collectExprProjs env b (collectExprProjs env t acc)
  | .forallE _ t b _ => collectExprProjs env b (collectExprProjs env t acc)
  | .letE _ t v b _ => collectExprProjs env b (collectExprProjs env v (collectExprProjs env t acc))
  | .mdata _ b => collectExprProjs env b acc
  | _ => acc

/-- Find the enclosing user-declared `Name` in `decls` that owns `n` (so auto-generated
    auxiliaries like `MyRecord.recOn`, `MyRecord.casesOn`, `MyRecord.noConfusion`, `MyRecord.mk.inj`
    all resolve to `some MyRecord`). -/
partial def ownerDeclOf (decls : Std.HashMap Name DeclMeta) (n : Name) : Option Name :=
  if decls.contains n then some n
  else match n with
  | .anonymous => none
  | .str p _ | .num p _ => ownerDeclOf decls p

/-- Check if `haystack` contains substring `needle`. -/
private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Extract `DeclVisibility`, attributes, and `attrNames` from a `declModifiers` node. -/
def parseDeclModifiers (mods : Syntax) : DeclVisibility × Bool × Array Name := Id.run do
  -- declModifiers: #[docComment?, attrs?, visibility?, noncomputable?, unsafe?, partial/nonrec?]
  let mut vis := DeclVisibility.regular
  let mut hasAttrs := false
  let mut attrNames : Array Name := #[]
  if mods.getNumArgs >= 2 then
    let attrsNode := mods.getArg 1
    if !attrsNode.isNone then
      hasAttrs := true
      let rec collectAttrIdents (s : Syntax) (acc : Array Name) : Array Name :=
        match s with
        | .ident _ _ val _ => acc.push val
        | .node _ _ args => args.foldl (fun a c => collectAttrIdents c a) acc
        | _ => acc
      attrNames := collectAttrIdents attrsNode #[]
  if mods.getNumArgs >= 3 then
    let visNode := mods.getArg 2
    if !visNode.isNone then
      let s := visNode.reprint.getD ""
      if hasSubstr s "private" then vis := .priv
      else if hasSubstr s "protected" then vis := .prot
  return (vis, hasAttrs, attrNames)

/-- Inspect the inner declaration node to get `(DeclKind, declId?, sigStx?, valStx?)`. -/
def inspectDeclBody (declNode : Syntax) : DeclKind × Option Syntax × Option Syntax × Option Syntax :=
  let k := declNode.getKind
  if k == ``Lean.Parser.Command.theorem then
    (.theorem, some (declNode.getArg 1), some (declNode.getArg 2), some (declNode.getArg 3))
  else if k == ``Lean.Parser.Command.definition then
    (.def, some (declNode.getArg 1), some (declNode.getArg 2), some (declNode.getArg 3))
  else if k == ``Lean.Parser.Command.abbrev then
    (.abbrev, some (declNode.getArg 1), some (declNode.getArg 2), some (declNode.getArg 3))
  else if k == ``Lean.Parser.Command.structure then
    let isClass := (declNode.getArg 0).getKind == ``Lean.Parser.Command.classTk
    (if isClass then .class else .structure, some (declNode.getArg 1), some (declNode.getArg 2), none)
  else if k == ``Lean.Parser.Command.inductive || k == ``Lean.Parser.Command.coinductive then
    (.inductive, some (declNode.getArg 1), some (declNode.getArg 2), none)
  else if k == ``Lean.Parser.Command.classInductive then
    (.class, some (declNode.getArg 1), some (declNode.getArg 2), none)
  else if k == ``Lean.Parser.Command.instance then
    -- instance: attrKind, "instance", optNamedPrio, declId?, declSig, declVal
    let declIdOpt := declNode.getArg 3
    let declId? := if declIdOpt.isNone then none else some (declIdOpt.getArg 0)
    (.instance, declId?, some (declNode.getArg 4), some (declNode.getArg 5))
  else if k == ``Lean.Parser.Command.axiom then
    (.axiom, some (declNode.getArg 1), some (declNode.getArg 2), none)
  else if k == ``Lean.Parser.Command.opaque then
    (.opaque, some (declNode.getArg 1), some (declNode.getArg 2), none)
  else if k == ``Lean.Parser.Command.example then
    (.example, none, some (declNode.getArg 1), some (declNode.getArg 2))
  else
    -- Handle Mathlib `lemma` or custom declaration macros by inspecting tokens
    let firstTok := (declNode.getArg 0).getAtomVal
    if firstTok == "lemma" && declNode.getNumArgs >= 4 then
      (.theorem, some (declNode.getArg 1), some (declNode.getArg 2), some (declNode.getArg 3))
    else
      (.other, none, none, none)

/-- Extract the short `Name` from a `declId` syntax node (`ident (".{" ... "}")?`). -/
def declIdToName (declId : Syntax) : Name :=
  if declId.getKind == ``Lean.Parser.Command.declId && declId.getNumArgs >= 1 then
    (declId.getArg 0).getId
  else
    declId.getId

/-- Find the elaborated full `Name` of a declaration command using `InfoTree` definitions in its byte range. -/
def resolveFullDeclName (ef : ElaboratedFile) (declId? : Option Syntax) (cmdRange : Option (String.Pos.Raw × String.Pos.Raw)) : Name := Id.run do
  let some idStx := declId? | return .anonymous
  let idIdent :=
    if idStx.getKind == ``Lean.Parser.Command.declId && idStx.getNumArgs >= 1 then idStx.getArg 0
    else idStx
  let some idRange := stxRange? idIdent | return declIdToName idStx
  -- Search `moduleRefs` for a `.const` binder whose syntax range matches `idRange`
  for (refIdent, refInfo) in ef.moduleRefs do
    if let .const _ cnameStr := refIdent then
      let cname := cnameStr.toName
      if let some defRef := refInfo.definition then
        if let some r := stxRange? defRef.stx then
          if r.1 == idRange.1 && r.2 == idRange.2 then
            return cname
  -- Fallback: check any `.const` binder inside `cmdRange` whose suffix matches `shortName`
  let shortName := declIdToName idStx
  if let some cr := cmdRange then
    for (refIdent, refInfo) in ef.moduleRefs do
      if let .const _ cnameStr := refIdent then
        let cname := cnameStr.toName
        if let some defRef := refInfo.definition then
          if let some r := stxRange? defRef.stx then
            if rangeContains cr r && shortName.isSuffixOf cname then
              return cname
  return shortName

/-- Parse binders from a `declSig` or `optDeclSig` syntax node. -/
def parseSigBinders (sigStx : Syntax) : Array BinderParam := Id.run do
  -- Both `declSig` and `optDeclSig` have binder list at arg 0 (`many (binderIdent <|> bracketedBinder)`).
  if sigStx.getNumArgs < 1 then return #[]
  let bindersNode := sigStx.getArg 0
  let mut out : Array BinderParam := #[]
  let mut paramIdx := 0
  let mut explIdx := 0
  for b in bindersNode.getArgs do
    let k := b.getKind
    if k == ``Lean.Parser.Term.explicitBinder then
      -- "(" many1(binderIdent) optType? binderDefault/Tactic? ")"
      let idents := (b.getArg 1).getArgs
      let sz := idents.size
      for i in [:sz] do
        let idStx := idents[i]!
        let nm := if idStx.isIdent then idStx.getId else .anonymous
        out := out.push {
          groupStx := b
          identStx := idStx
          name := nm
          groupSize := sz
          indexInGroup := i
          binderInfo := .default
          explicitIdx := some explIdx
          paramIdx := paramIdx
          groupRange := stxRange? b
          identRange := stxRange? idStx
        }
        paramIdx := paramIdx + 1
        explIdx := explIdx + 1
    else if k == ``Lean.Parser.Term.implicitBinder then
      -- "{" many1(binderIdent) optType? "}"
      let idents := (b.getArg 1).getArgs
      let sz := idents.size
      for i in [:sz] do
        let idStx := idents[i]!
        let nm := if idStx.isIdent then idStx.getId else .anonymous
        out := out.push {
          groupStx := b
          identStx := idStx
          name := nm
          groupSize := sz
          indexInGroup := i
          binderInfo := .implicit
          explicitIdx := none
          paramIdx := paramIdx
          groupRange := stxRange? b
          identRange := stxRange? idStx
        }
        paramIdx := paramIdx + 1
    else if k == ``Lean.Parser.Term.strictImplicitBinder then
      -- "⦃" many1(binderIdent) optType? "⦄"
      let idents := (b.getArg 1).getArgs
      let sz := idents.size
      for i in [:sz] do
        let idStx := idents[i]!
        let nm := if idStx.isIdent then idStx.getId else .anonymous
        out := out.push {
          groupStx := b
          identStx := idStx
          name := nm
          groupSize := sz
          indexInGroup := i
          binderInfo := .strictImplicit
          explicitIdx := none
          paramIdx := paramIdx
          groupRange := stxRange? b
          identRange := stxRange? idStx
        }
        paramIdx := paramIdx + 1
    else if k == ``Lean.Parser.Term.instBinder then
      -- "[" optIdent term "]"
      let optId := b.getArg 1
      let (idStx, nm) :=
        if !optId.isNone && optId.getNumArgs >= 1 then
          (optId.getArg 0, (optId.getArg 0).getId)
        else
          (b, .anonymous)
      out := out.push {
        groupStx := b
        identStx := idStx
        name := nm
        groupSize := 1
        indexInGroup := 0
        binderInfo := .instImplicit
        explicitIdx := none
        paramIdx := paramIdx
        groupRange := stxRange? b
        identRange := stxRange? idStx
      }
      paramIdx := paramIdx + 1
    else if k == ``Lean.Parser.Term.binderIdent || b.isIdent then
      let nm := if b.isIdent then b.getId else .anonymous
      out := out.push {
        groupStx := b
        identStx := b
        name := nm
        groupSize := 1
        indexInGroup := 0
        binderInfo := .default
        explicitIdx := some explIdx
        paramIdx := paramIdx
        groupRange := stxRange? b
        identRange := stxRange? b
      }
      paramIdx := paramIdx + 1
      explIdx := explIdx + 1
  return out

/-- Determine whether the `i`-th binder of a declaration's elaborated `ConstantInfo.type` is a `Prop`.
    Because section `variable`s may prepend extra `forallE` binders before the signature's own binders,
    we align by matching binder names from the right or via `MetaM` `isProp`. -/
def annotateBinderPropFlags (env : Environment) (fullName : Name) (binders : Array BinderParam) : IO (Array BinderParam) := do
  if binders.isEmpty || fullName.isAnonymous then return binders
  let some cinfo := env.find? fullName | return binders
  let coreCtx : Core.Context := { fileName := "<analysis>", fileMap := default }
  let coreState : Core.State := { env := env }
  let action : Meta.MetaM (Array (Name × BinderInfo × Bool)) :=
    Meta.forallTelescope cinfo.type fun fvars _ => do
      let mut info : Array (Name × BinderInfo × Bool) := #[]
      for fv in fvars do
        let ldecl ← fv.fvarId!.getDecl
        let isP ← Meta.isProp ldecl.type
        info := info.push (ldecl.userName, ldecl.binderInfo, isP)
      return info
  let flags? ← (Core.CoreM.run' (Meta.MetaM.run' action) coreCtx coreState).toIO'
  match flags? with
  | .error _ => return binders
  | .ok elabBinders =>
    -- Match signature binders against `elabBinders` (searching forward from offset so section variables are skipped)
    let mut updated := binders
    let mut cursor := 0
    for i in [:binders.size] do
      let bp := binders[i]!
      let mut found? : Option Bool := none
      for j in [cursor:elabBinders.size] do
        let (en, ebi, isP) := elabBinders[j]!
        if ebi == bp.binderInfo && (bp.name.isAnonymous || en == bp.name) then
          found? := some isP
          cursor := j + 1
          break
      if let some isP := found? then
        updated := updated.set! i { bp with isProp := isP }
    return updated

/-- Parse structure fields from a `structure` command node. -/
def parseStructFields (env : Environment) (structName : Name) (declNode : Syntax) : Array StructFieldMeta := Id.run do
  if declNode.getKind != ``Lean.Parser.Command.structure then return #[]
  -- structure: [0](structureTk|classTk) [1]declId [2]optDeclSig [3]extends? [4]((:=|where), structCtor?, structFields)? [5]optDeriving
  if declNode.getNumArgs < 5 then return #[]
  let bodyOpt := declNode.getArg 4
  if bodyOpt.isNone || bodyOpt.getNumArgs < 3 then return #[]
  let fieldsNode := bodyOpt.getArg 2
  if fieldsNode.getKind != ``Lean.Parser.Command.structFields || fieldsNode.getNumArgs < 1 then return #[]
  let fieldItems := (fieldsNode.getArg 0).getArgs
  let mut out : Array StructFieldMeta := #[]
  for fieldStx in fieldItems do
    let k := fieldStx.getKind
    let fieldNames : Array Name :=
      if k == ``Lean.Parser.Command.structSimpleBinder then
        #[(fieldStx.getArg 1).getId]
      else if k == ``Lean.Parser.Command.structExplicitBinder ||
              k == ``Lean.Parser.Command.structImplicitBinder ||
              k == ``Lean.Parser.Command.structInstBinder then
        (fieldStx.getArg 2).getArgs.map (·.getId)
      else
        #[]
    for fname in fieldNames do
      if !fname.isAnonymous then
        let projName := structName ++ fname
        -- Only record single-identifier field lines as cleanly removable
        let canRemove := fieldNames.size == 1
        let isParent := match getStructureInfo? env structName with
          | some sinfo => sinfo.parentInfo.any (·.projFn == projName)
          | none => false
        out := out.push {
          structName := structName
          fieldName := fname
          projName := projName
          fieldStx := fieldStx
          fieldRange := if canRemove then stxRange? fieldStx else none
          isParentField := isParent
        }
  return out

/-- Check whether `fullName` is defined in the current file's module (not imported). -/
def isLocalDecl (env : Environment) (name : Name) : Bool :=
  (env.getModuleIdxFor? name).isNone && env.contains name

/-- Build the `ProjectIndex` from all elaborated files. -/
def buildProjectIndex (files : Array ElaboratedFile) : IO ProjectIndex := do
  let mut idx : ProjectIndex := {}

  -- Pass 1: Extract declarations and structure fields from every file.
  for ef in files do
    let mut fDecls : Array DeclMeta := #[]
    for cmd in ef.commands do
      if cmd.getKind == ``Lean.Parser.Command.declaration then
        let mods := cmd.getArg 0
        let body := cmd.getArg 1
        let (vis, hasAttrs, attrNames) := parseDeclModifiers mods
        let (kind, declId?, sigStx?, valStx?) := inspectDeclBody body
        let cmdRange := stxRange? cmd
        let shortName := match declId? with | some id => declIdToName id | none => .anonymous
        let fullName := resolveFullDeclName ef declId? cmdRange
        let rawBinders := match sigStx? with | some s => parseSigBinders s | none => #[]
        let binders ← annotateBinderPropFlags ef.env fullName rawBinders
        let isRec :=
          if !fullName.isAnonymous then
            match ef.env.find? fullName with
            | some cinfo =>
              let valConsts := match cinfo.value? (allowOpaque := true) with
                | some v => collectExprConsts v
                | none => {}
              valConsts.contains fullName
            | none => false
          else false
        let dm : DeclMeta := {
          fullName := fullName
          shortName := shortName
          kind := kind
          visibility := vis
          hasAttributes := hasAttrs
          attrNames := attrNames
          cmdStx := cmd
          cmdRange := cmdRange
          sigStx? := sigStx?
          valStx? := valStx?
          binders := binders
          isRecursive := isRec
          filePath := ef.filePath
          moduleName := ef.moduleName
        }
        fDecls := fDecls.push dm
        if !fullName.isAnonymous then
          idx := { idx with decls := idx.decls.insert fullName dm }
        if kind == .structure then
          let sfields := parseStructFields ef.env fullName body
          if !sfields.isEmpty then
            idx := { idx with structFields := idx.structFields.insert fullName sfields }
    idx := { idx with fileDecls := idx.fileDecls.insert ef.filePath fDecls }

  -- Pass 2: Collect constant references from `ModuleRefs` AND from kernel `Environment` constants.
  for ef in files do
    -- 2a: Surface/InfoTree references via `moduleRefs`
    for (refIdent, refInfo) in ef.moduleRefs do
      if let .const _ cnameStr := refIdent then
        let cname := cnameStr.toName
        for u in refInfo.usages do
          let parent? := u.ci.parentDecl?
          -- Skip self-references inside the same declaration's own definition
          if parent? != some cname then
            let cu : ConstUse := {
              constName := cname
              filePath := ef.filePath
              stx := u.stx
              range := stxRange? u.stx
              parentDecl? := parent?
            }
            let arr := idx.constUses.getD cname #[]
            idx := { idx with constUses := idx.constUses.insert cname (arr.push cu) }

    -- 2b: Kernel-level expression references from every local constant in `ef.env`
    for (declName, cinfo) in ef.env.constants.map₂ do
      let declOwner? := ownerDeclOf idx.decls declName
      let mut refs := collectExprConsts cinfo.type
      refs := collectExprProjs ef.env cinfo.type refs
      if let some v := cinfo.value? (allowOpaque := true) then
        refs := collectExprConsts v refs
        refs := collectExprProjs ef.env v refs
      for target in refs do
        if target != declName then
          -- Ignore self-derived auxiliaries belonging to the same user declaration
          -- (e.g. `MyRecord.recOn` referencing `MyRecord.rec` or `MyRecord.casesOn`)
          let targetOwner? := ownerDeclOf idx.decls target
          let sameOwner := match declOwner?, targetOwner? with
            | some o1, some o2 => o1 == o2 && !idx.decls.contains declName
            | _, _ => false
          let isOwnAux := sameOwner || declName.isPrefixOf target || target.isPrefixOf declName
          if !isOwnAux then
            let prev := idx.exprRefCounts.getD target 0
            idx := {
              idx with
              exprReferenced := idx.exprReferenced.insert target
              exprRefCounts := idx.exprRefCounts.insert target (prev + 1)
            }

  return idx

/-- Check whether `declName` is referenced anywhere outside itself across the indexed project. -/
def ProjectIndex.isReferenced (idx : ProjectIndex) (declName : Name) : Bool :=
  !(idx.constUses.getD declName #[]).isEmpty || idx.exprReferenced.contains declName

/-- Get all surface usages of `declName` across the indexed project. -/
def ProjectIndex.getUses (idx : ProjectIndex) (declName : Name) : Array ConstUse :=
  idx.constUses.getD declName #[]

/-- Find all local `FVarId` strings whose local `RefInfo` has zero usages in `ef.moduleRefs`. -/
def unusedLocalFVars (ef : ElaboratedFile) : Std.HashMap String Server.Reference := Id.run do
  let mut out : Std.HashMap String Server.Reference := {}
  for (refIdent, refInfo) in ef.moduleRefs do
    if let .fvar _ fvId := refIdent then
      if refInfo.usages.isEmpty then
        if let some defRef := refInfo.definition then
          out := out.insert fvId defRef
  return out

/-- Map from every local `FVarId` string to its `Server.RefInfo` in `ef.moduleRefs`. -/
def localFVarRefs (ef : ElaboratedFile) : Std.HashMap String Server.RefInfo := Id.run do
  let mut out : Std.HashMap String Server.RefInfo := {}
  for (refIdent, refInfo) in ef.moduleRefs do
    if let .fvar _ fvId := refIdent then
      out := out.insert fvId refInfo
  return out

end LeanSimplify
