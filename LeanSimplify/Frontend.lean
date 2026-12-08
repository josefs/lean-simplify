import Lean
import Lake
import Lake.Load.Workspace

open Lean Elab

namespace LeanSimplify

/-- Loaded Lake workspace context (if operating inside a Lake project). -/
structure WorkspaceCtx where
  workspace  : Lake.Workspace
  rootDir    : System.FilePath
  searchPath : SearchPath

/-- Result of elaborating a single Lean source file through Lean's own frontend. -/
structure ElaboratedFile where
  filePath    : System.FilePath
  moduleName  : Name
  content     : String
  fileMap     : FileMap
  headerStx   : Syntax
  imports     : Array Import
  commands    : Array Syntax
  headerEnv   : Environment
  env         : Environment
  infoTrees   : Array InfoTree
  messages    : MessageLog
  hasErrors   : Bool
  moduleRefs  : Lean.Server.ModuleRefs

/-- Walk upward from `startDir` looking for `lakefile.toml` or `lakefile.lean`. -/
partial def findLakeRoot? (startDir : System.FilePath) : IO (Option System.FilePath) := do
  let abs ← IO.FS.realPath startDir
  go abs
where
  go (dir : System.FilePath) : IO (Option System.FilePath) := do
    if (← (dir / "lakefile.toml").pathExists) || (← (dir / "lakefile.lean").pathExists) then
      return some dir
    match dir.parent with
    | none => return none
    | some p =>
      if p == dir then return none
      else go p

/-- Initialize `Lean.searchPathRef` from the current toolchain's sysroot (fallback when no Lake workspace). -/
def initDefaultSearchPath : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)

/-- Load a Lake workspace from `wsDir` using Lake's library API and configure `Lean.searchPathRef`. -/
def loadLakeWorkspace (wsDir : System.FilePath) : IO WorkspaceCtx := do
  let absDir ← IO.FS.realPath wsDir
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let some lean := lean?
    | throw <| IO.userError "could not locate Lean installation"
  let lake := lake?.getD (Lake.LakeInstall.ofLean lean)
  let lakeEnv ← match (← (Lake.Env.compute lake lean elan?).toBaseIO) with
    | .ok env => pure env
    | .error e => throw <| IO.userError s!"failed to compute Lake.Env: {e}"
  let loadCfg : Lake.LoadConfig := {
    lakeEnv := lakeEnv
    wsDir := absDir
  }
  let ws? ← ((Lake.loadWorkspace loadCfg).run (Lake.MonadLog.stderr .warning)).toBaseIO
  match ws? with
  | .ok ws =>
    let existing ← Lean.searchPathRef.get
    let sp := ws.augmentedLeanPath ++ existing
    Lean.searchPathRef.set sp
    return { workspace := ws, rootDir := absDir, searchPath := sp }
  | .error _ =>
    throw <| IO.userError s!"failed to load Lake workspace at {absDir}"

/-- Parse the module names imported by `content` (header only, no elaboration). -/
def parseImportNames (filePath : System.FilePath) (content : String) : IO (Array Name) := do
  let inputCtx := Parser.mkInputContext content filePath.toString
  let (header, _, _) ← Parser.parseHeader inputCtx
  let imps := Elab.headerToImports header (includeInit := false)
  return imps.map (·.module)

/-- Discover all `.lean` source files belonging to the root package of a Lake workspace:
    the modules matched by each library's globs and each executable root, plus every root-package
    module transitively imported by them (Lake's default glob only matches a library's roots). -/
partial def workspaceLeanFiles (wsCtx : WorkspaceCtx) : IO (Array (System.FilePath × Name)) := do
  let pkg := wsCtx.workspace.root
  let mut queue : Array Lake.Module := #[]
  for lib in pkg.leanLibs do
    queue := queue ++ (← lib.getModuleArray)
  for exe in pkg.leanExes do
    queue := queue.push exe.root
  let mut seenMods : Std.HashSet Name := {}
  let mut seenPaths : Std.HashSet String := {}
  let mut result : Array (System.FilePath × Name) := #[]
  while h : queue.size > 0 do
    let m := queue[queue.size - 1]
    queue := queue.pop
    if seenMods.contains m.name then continue
    seenMods := seenMods.insert m.name
    let p := m.leanFile
    unless ← p.pathExists do continue
    let rp := (← IO.FS.realPath p).toString
    if seenPaths.contains rp then continue
    seenPaths := seenPaths.insert rp
    result := result.push (p, m.name)
    for imp in ← parseImportNames p (← IO.FS.readFile p) do
      if !seenMods.contains imp then
        if let some im := pkg.findModule? imp then
          queue := queue.push im
  return result

/-- Root module names of the root package's libraries (their public entry points). -/
def workspaceLibRoots (wsCtx : WorkspaceCtx) : Array Name :=
  wsCtx.workspace.root.leanLibs.foldl (fun acc lib => acc ++ lib.roots) #[]

/-- Infer a Lean module name for `filePath` (using the Lake workspace if available). -/
def inferModuleName (wsCtx? : Option WorkspaceCtx) (filePath : System.FilePath) : IO Name := do
  if let some wsCtx := wsCtx? then
    let abs ← IO.FS.realPath filePath
    if let some mod := wsCtx.workspace.findModuleBySrc? abs then
      return mod.name
    if let some mod := wsCtx.workspace.findModuleBySrc? filePath then
      return mod.name
  let stem := filePath.fileStem.getD "Main"
  return Name.mkSimple stem

/-- Return the Lake-configured `Lean.Options` for `filePath` (e.g. `autoImplicit`, `maxHeartbeats`,
    library-specific options), or `Options.empty` if outside a Lake workspace. -/
def moduleLeanOptions (wsCtx? : Option WorkspaceCtx) (filePath : System.FilePath) : IO Options := do
  if let some wsCtx := wsCtx? then
    let abs ← IO.FS.realPath filePath
    if let some mod := wsCtx.workspace.findModuleBySrc? abs then
      return mod.leanOptions.toOptions
    if let some mod := wsCtx.workspace.findModuleBySrc? filePath then
      return mod.leanOptions.toOptions
    return wsCtx.workspace.root.leanOptions.toOptions
  return Options.empty

/-- Recursively collect `.lean` files from CLI target paths (files or directories). -/
partial def collectTargetFiles (wsCtx? : Option WorkspaceCtx) (targets : Array System.FilePath) :
    IO (Array (System.FilePath × Name)) := do
  if targets.isEmpty then
    match wsCtx? with
    | some wsCtx => return ← workspaceLeanFiles wsCtx
    | none => return #[]
  let mut out : Array (System.FilePath × Name) := #[]
  let mut seen : Std.HashSet String := {}
  for t in targets do
    let paths ← gatherLeanFiles t
    for p in paths do
      let rp := (← IO.FS.realPath p).toString
      if !seen.contains rp then
        seen := seen.insert rp
        let modName ← inferModuleName wsCtx? p
        out := out.push (p, modName)
  return out
where
  gatherLeanFiles (p : System.FilePath) : IO (Array System.FilePath) := do
    if ← p.isDir then
      let mut acc : Array System.FilePath := #[]
      for entry in ← p.readDir do
        let name := entry.fileName
        if name == ".lake" || name == ".git" || name == "build" then
          continue
        let sub ← gatherLeanFiles entry.path
        acc := acc ++ sub
      return acc
    else if p.extension == some "lean" then
      return #[p]
    else
      return #[]

/-- Internal per-file option (never passed to Lean) marking a module whose transitive import
    closure must be preserved because other modules import it or it is a library root. -/
def protectImportsKey : Name := `leanSimplify.protectImportClosure

/-- Internal per-file option (never passed to Lean) marking a module that other modules of the
    workspace import, so that their proofs may unfold its definitions. -/
def hasImportersKey : Name := `leanSimplify.hasImporters

/-- Internal per-file option (never passed to Lean) holding the original module's
    `interfaceFingerprint`; verification rejects candidates whose fingerprint differs. -/
def interfaceHashKey : Name := `leanSimplify.interfaceHash

/-- Remove the tool's internal keys before handing options to Lean. -/
def stripInternalOpts (opts : Options) : Options :=
  opts.erase protectImportsKey |>.erase interfaceHashKey |>.erase hasImportersKey

/-- Hash of the names and types of a module's user-written public declarations. Edits that
    only typecheck locally (e.g. dropping a coercion ascription in a lemma statement, which
    changes what the lemma states and can break downstream users) change this hash.

    With `withValues` (for modules that other modules import), the values of non-theorem
    definitions are hashed too, because downstream proofs unfold them. So are the private and
    auxiliary constants a value refers to, such as abstracted `_proof_n` lemmas, whose statements
    can change even when the value's own term does not. -/
def interfaceFingerprint (env : Environment) (withValues : Bool) : UInt64 := Id.run do
  let sorted := (interfaceEntries env withValues).map (fun (n, h) => (n.toString, h)) |>.qsort (fun a b => a.1 < b.1)
  return sorted.foldl (fun acc (s, h) => mixHash acc (mixHash (hash s) h)) 7
where
  interfaceEntries (env : Environment) (withValues : Bool) : Array (Name × UInt64) := Id.run do
    let mut entries := #[]
    for (n, ci) in env.constants.map₂.toList do
      if isPrivateName n || n.isInternalDetail then continue
      if (declRangeExt.find? (level := .server) env n).isNone then continue
      entries := entries.push (n, if withValues then entryHash env ci else ci.type.hash)
    return entries
  entryHash (env : Environment) (ci : ConstantInfo) : UInt64 := Id.run do
    let .defnInfo d := ci | return ci.type.hash
    let mut acc := mixHash d.type.hash d.value.hash
    let mut todo := d.value.getUsedConstants.toList
    let mut seen : NameSet := {}
    while true do
      match todo with
      | [] => break
      | c :: rest =>
        todo := rest
        if seen.contains c || !(c.isInternalDetail || isPrivateName c) then continue
        seen := seen.insert c
        let some aux := env.find? c | continue
        acc := mixHash acc (mixHash (hash c) aux.type.hash)
        if let .defnInfo ad := aux then
          acc := mixHash acc ad.value.hash
          todo := ad.value.getUsedConstants.toList ++ todo
    return acc

/-- Source positions (in the file that produced `new`) of public declarations whose statement
    differs from `old`. Returns `none` if a declaration of `old` is missing from `new`, so the
    change cannot be attributed to a position. -/
def interfaceChangePositions? (old new : Environment) (withValues : Bool) :
    Option (Array Position) := Id.run do
  let newEntries : Std.HashMap Name UInt64 :=
    (interfaceFingerprint.interfaceEntries new withValues).foldl (fun m (n, h) => m.insert n h) {}
  let mut out := #[]
  for (n, h) in interfaceFingerprint.interfaceEntries old withValues do
    match newEntries[n]? with
    | none => return none
    | some h' =>
      if h != h' then
        match declRangeExt.find? (level := .server) new n with
        | some r => out := out.push r.range.pos
        | none => return none
  return some out

/-- The expected interface fingerprint recorded in `opts`, if any. -/
def expectedInterface? (opts : Options) : Option UInt64 :=
  match opts.find? interfaceHashKey with
  | some (.ofNat n) => some n.toUInt64
  | _ => none

/-- Record `ef`'s interface fingerprint in `opts` (unless one is already recorded). -/
def withInterfaceOf (opts : Options) (env : Environment) : Options :=
  if (expectedInterface? opts).isSome then opts
  else opts.insert interfaceHashKey
    (.ofNat (interfaceFingerprint env (opts.getBool hasImportersKey)).toNat)

/-- Error message if `env`'s interface differs from the one recorded in `opts`. -/
def interfaceMismatch? (opts : Options) (env : Environment) : Option String :=
  match expectedInterface? opts with
  | some h => if interfaceFingerprint env (opts.getBool hasImportersKey) != h then
      some "edit changes the statement or definition of a public declaration" else none
  | none => none

private unsafe def enableInitializersImpl : IO Unit :=
  Lean.enableInitializersExecution

@[implemented_by enableInitializersImpl]
private opaque ensureInitializersEnabled : IO Unit

/-- Elaborate a Lean source string using Lean's own frontend (`Parser.parseHeader`,
`Elab.processHeader`, and `Elab.IO.processCommands`), preserving the complete `Environment`,
parsed command `Syntax`, `InfoTree`s, `MessageLog`, and `ModuleRefs`. -/
def elaborateSource (filePath : System.FilePath) (moduleName : Name) (content : String)
    (baseOpts : Options := {}) : IO ElaboratedFile := do
  let inputCtx := Parser.mkInputContext content filePath.toString
  let (headerStx, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := stripInternalOpts baseOpts
    |>.setBool `Elab.async false
    |>.setBool `linter.unusedVariables false
  ensureInitializersEnabled
  let (headerEnv, messages) ← Elab.processHeader headerStx opts messages inputCtx (mainModule := moduleName)
  let cmdState := Command.mkState headerEnv messages opts
  let cmdState := { cmdState with infoState.enabled := true }
  let frontState ← Elab.IO.processCommands inputCtx parserState cmdState
  let finalCmdState := frontState.commandState
  let trees := finalCmdState.infoState.trees.toArray
  let moduleRefs := Lean.Server.findModuleRefs inputCtx.fileMap trees (localVars := true)
  let imports := Elab.headerToImports headerStx (includeInit := false)
  return {
    filePath
    moduleName
    content
    fileMap := inputCtx.fileMap
    headerStx := headerStx.raw
    imports
    commands := frontState.commands
    headerEnv
    env := finalCmdState.env
    infoTrees := trees
    messages := finalCmdState.messages
    hasErrors := finalCmdState.messages.hasErrors
    moduleRefs
  }

/-- Re-elaborate a source string whose `import` header has NOT changed, reusing `headerEnv`
to skip `importModules` (much faster and avoids repeated `.olean` mmaps). -/
def elaborateSourceWithEnv (filePath : System.FilePath) (moduleName : Name) (content : String)
    (headerEnv : Environment) (baseOpts : Options := {}) : IO ElaboratedFile := do
  let inputCtx := Parser.mkInputContext content filePath.toString
  let (headerStx, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := stripInternalOpts baseOpts
    |>.setBool `Elab.async false
    |>.setBool `linter.unusedVariables false
  let cmdState := Command.mkState headerEnv messages opts
  let cmdState := { cmdState with infoState.enabled := true }
  let frontState ← Elab.IO.processCommands inputCtx parserState cmdState
  let finalCmdState := frontState.commandState
  let trees := finalCmdState.infoState.trees.toArray
  let moduleRefs := Lean.Server.findModuleRefs inputCtx.fileMap trees (localVars := true)
  let imports := Elab.headerToImports headerStx (includeInit := false)
  return {
    filePath
    moduleName
    content
    fileMap := inputCtx.fileMap
    headerStx := headerStx.raw
    imports
    commands := frontState.commands
    headerEnv
    env := finalCmdState.env
    infoTrees := trees
    messages := finalCmdState.messages
    hasErrors := finalCmdState.messages.hasErrors
    moduleRefs
  }

/-- Encode `Options` into CLI args (`--opt <tag>:<name>=<val>`) for `--internal-check` workers. -/
def encodeOptionsArgs (opts : Options) : Array String := Id.run do
  let mut out : Array String := #[]
  for (k, v) in opts do
    match v with
    | .ofBool b   => out := out.push "--opt" |>.push s!"b:{k}={if b then "1" else "0"}"
    | .ofNat n    => out := out.push "--opt" |>.push s!"n:{k}={n}"
    | .ofInt i    => out := out.push "--opt" |>.push s!"i:{k}={i}"
    | .ofString s => out := out.push "--opt" |>.push s!"s:{k}={s}"
    | .ofName n   => out := out.push "--opt" |>.push s!"m:{k}={n}"
    | .ofSyntax _ => pure ()
  return out

/-- Decode `--opt <tag>:<name>=<val>` CLI args back into `Options`. -/
def decodeOptionsArgs : List String → Options
  | "--opt" :: spec :: rest =>
    let opts := decodeOptionsArgs rest
    let parts := spec.splitOn "="
    match parts with
    | lhs :: rhsParts =>
      let rhs := "=".intercalate rhsParts
      let lhsParts := lhs.splitOn ":"
      match lhsParts with
      | [tag, keyStr] =>
        let k := keyStr.toName
        match tag with
        | "b" => opts.insert k (DataValue.ofBool (rhs == "1"))
        | "n" => match rhs.toNat? with | some n => opts.insert k (DataValue.ofNat n) | none => opts
        | "i" => match rhs.toInt? with | some i => opts.insert k (DataValue.ofInt i) | none => opts
        | "s" => opts.insert k (DataValue.ofString rhs)
        | "m" => opts.insert k (DataValue.ofName rhs.toName)
        | _ => opts
      | _ => opts
    | _ => opts
  | _ :: rest => decodeOptionsArgs rest
  | [] => Options.empty

/-- Worker entry point for `--internal-check`: elaborates a single file in an isolated
    process (so Lean's imported `CompactedRegion`s are reclaimed by the OS on exit),
    optionally writes its `.olean*`/`.ir*` artifacts to `stageOleanPath`, and exits 0 iff
    elaboration produced zero errors. -/
def runInternalCheck (args : List String) : IO UInt32 := do
  match args with
  | modStr :: tmpPathStr :: origPathStr :: stagePathStr :: rest =>
    let spStr := (← IO.getEnv "LEAN_PATH").getD ""
    if spStr.isEmpty then
      initDefaultSearchPath
    else
      Lean.searchPathRef.set (System.SearchPath.parse spStr)
    let opts := decodeOptionsArgs rest
    let content ← IO.FS.readFile (System.FilePath.mk tmpPathStr)
    let ef ← elaborateSource (System.FilePath.mk origPathStr) modStr.toName content opts
    if ef.hasErrors then
      for msg in ef.messages.toList do
        if msg.severity == .error then
          IO.eprintln (← msg.toString)
      return 1
    if let some err := interfaceMismatch? opts ef.env then
      IO.eprintln err
      return 1
    if !stagePathStr.isEmpty then
      let outPath := System.FilePath.mk stagePathStr
      if let some parent := outPath.parent then
        IO.FS.createDirAll parent
      for p in #[outPath,
                 System.FilePath.mk (outPath.toString ++ ".server"),
                 System.FilePath.mk (outPath.toString ++ ".private"),
                 outPath.withExtension "ir",
                 outPath.withExtension "ir.sig"] do
        try IO.FS.removeFile p catch _ => pure ()
      Lean.writeModule ef.env outPath (writeIR := true)
    return 0
  | _ =>
    IO.eprintln "usage: --internal-check <modName> <tmpPath> <origPath> <stagePath> [--opt ...]"
    return 2

/-- Elaborate `content` (and optionally write staged module artifacts to `stageOleanPath?`)
    in an isolated child process so the parent process retains zero `CompactedRegion` memory.
    Pass `searchPath?` and a unique `tag` when calling concurrently from parallel workers. -/
def checkSourceSubprocess (filePath : System.FilePath) (moduleName : Name) (content : String)
    (baseOpts : Options := {}) (stageOleanPath? : Option System.FilePath := none)
    (searchPath? : Option SearchPath := none) (tag : String := "") :
    IO (Bool × Array String) := do
  let exePath ← IO.appPath
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let suffix := if tag.isEmpty then "" else s!"-{tag}"
  let tmpFile := System.FilePath.mk s!"/tmp/lean-simplify-chk-{pid}-{ts}{suffix}.lean"
  IO.FS.writeFile tmpFile content
  try
    let sp ← match searchPath? with
      | some s => pure s
      | none => Lean.searchPathRef.get
    let stageArg := match stageOleanPath? with | some p => p.toString | none => ""
    let cmdArgs := #[
      "--internal-check",
      moduleName.toString,
      tmpFile.toString,
      filePath.toString,
      stageArg
    ] ++ encodeOptionsArgs baseOpts
    let out ← IO.Process.output {
      cmd := exePath.toString
      args := cmdArgs
      env := #[("LEAN_PATH", some (System.SearchPath.toString sp))]
    }
    if out.exitCode == 0 then
      return (true, #[])
    else
      let errText := out.stderr.trimAscii.toString
      let errs := if errText.isEmpty then #[s!"verification subprocess failed (exit {out.exitCode})"]
                  else errText.splitOn "\n" |>.toArray
      return (false, errs)
  finally
    try IO.FS.removeFile tmpFile catch _ => pure ()

/-- Quick soundness check: does `content` elaborate cleanly with zero errors?
When `headerEnv?` is `some env`, skips `processHeader`/`importModules` (use only when
imports have not changed). When `headerEnv?` is `none`, runs in an isolated subprocess
so imported `CompactedRegion`s are immediately reclaimed by the OS. -/
def checkSource (filePath : System.FilePath) (moduleName : Name) (content : String)
    (baseOpts : Options := {}) (headerEnv? : Option Environment := none) :
    IO (Bool × Array String) := do
  match headerEnv? with
  | some hEnv =>
    let ef ← elaborateSourceWithEnv filePath moduleName content hEnv baseOpts
    if !ef.hasErrors then
      if let some err := interfaceMismatch? baseOpts ef.env then
        return (false, #[err])
      return (true, #[])
    let mut errs : Array String := #[]
    for msg in ef.messages.toList do
      if msg.severity == .error then
        errs := errs.push (← msg.toString)
    return (false, errs)
  | none =>
    checkSourceSubprocess filePath moduleName content baseOpts none

end LeanSimplify
