import Lean
import LeanSimplify.Config
import LeanSimplify.Edit
import LeanSimplify.Frontend
import LeanSimplify.Analysis
import LeanSimplify.Passes.DeadImports
import LeanSimplify.Passes.DeadDecls
import LeanSimplify.Passes.DeadFields
import LeanSimplify.Passes.UnusedBinders
import LeanSimplify.Passes.InlineSingleUse
import LeanSimplify.Passes.LocalSimplify

/-!
# Fixpoint Runner & Verification Engine

Coordinates:
1. Lake workspace loading (or standalone Lean sysroot initialization).
2. Topological sorting of target `.lean` files by their import graph so upstream
   edits propagate via temporary staged `.olean` overlays during multi-file verification
   and fixpoint iteration.
3. Ordered execution of enabled passes up to `--max-iters` until a fixpoint is reached.
4. Verification (`--verify`, default ON) with automatic rollback/bisection of any edit
   that causes an elaboration error.
-/

namespace LeanSimplify

open Lean Elab

/-- Per-file result of running `lean-simplify`. -/
structure FileResult where
  filePath : System.FilePath
  moduleName : Name
  originalContent : String
  finalContent : String
  appliedEdits : Array TextEdit := #[]
  revertedCount : Nat := 0
  hadInitialErrors : Bool := false
  deriving Inhabited

/-- Summary of an entire `lean-simplify` invocation. -/
structure RunSummary where
  files : Array FileResult
  iterations : Nat
  totalEdits : Nat
  totalReverted : Nat
  deriving Inhabited

/-- Convert a module `Name` like `Foo.Bar` to a relative `.olean` path `Foo/Bar.olean`. -/
private def moduleOleanRelPath (modName : Name) : System.FilePath :=
  let comps := modName.components.map (·.toString)
  match comps with
  | [] => System.FilePath.mk "Main.olean"
  | _ =>
    let rel := System.FilePath.mk ("/".intercalate comps)
    rel.withExtension "olean"

/-- Parse just the header imports of a source string to sort files topologically
    (imported modules before importing modules). -/
private partial def topoVisit (deps : Array (Array Nat)) (u : Nat)
    (st : Array UInt8) (ord : Array Nat) : Array UInt8 × Array Nat :=
  if st[u]! != 0 then (st, ord)
  else
    let st := st.set! u 1
    let (st, ord) := deps[u]!.foldl (fun (s, o) v => topoVisit deps v s o) (st, ord)
    (st.set! u 2, ord.push u)

/-- Topologically sort `(filePath, moduleName, content)` tuples so dependencies come first. -/
private def topoSortFiles (entries : Array (System.FilePath × Name × String)) :
    IO (Array (System.FilePath × Name × String)) := do
  let mut byMod : Std.HashMap Name Nat := {}
  for i in [:entries.size] do
    byMod := byMod.insert entries[i]!.2.1 i

  let mut deps : Array (Array Nat) := Array.replicate entries.size #[]
  for i in [:entries.size] do
    let (fp, _, content) := entries[i]!
    let impNames ← parseImportNames fp content
    let mut d : Array Nat := #[]
    for imp in impNames do
      if let some j := byMod[imp]? then
        if j != i then d := d.push j
    deps := deps.set! i d

  let mut state : Array UInt8 := Array.replicate entries.size 0
  let mut order : Array Nat := #[]

  for i in [:entries.size] do
    let (s', o') := topoVisit deps i state order
    state := s'
    order := o'

  return order.map (fun i => entries[i]!)

/-- Resolve effective parallel worker count (`0` = auto-detect up to 4; `>= 1` = explicit). -/
private def resolveJobs (cfg : CliConfig) : IO Nat := do
  if cfg.jobs > 0 then
    return cfg.jobs
  try
    let out ← IO.Process.output { cmd := "nproc", args := #[] }
    if out.exitCode == 0 then
      if let some n := out.stdout.trimAscii.toString.toNat? then
        return max 1 (min 4 n)
  catch _ => pure ()
  return 2

/-- Build the strictly-acyclic intra-target import DAG for already topologically sorted
    `entries`. `deps[i]` lists deduplicated indices `j < i` that `entries[i]` directly imports. -/
private def buildImportDag (entries : Array (System.FilePath × Name × String)) :
    IO (Array (Array Nat)) := do
  let mut byMod : Std.HashMap Name Nat := {}
  for i in [:entries.size] do
    byMod := byMod.insert entries[i]!.2.1 i
  let mut deps : Array (Array Nat) := Array.replicate entries.size #[]
  for i in [:entries.size] do
    let (fp, _, content) := entries[i]!
    let impNames ← parseImportNames fp content
    let mut seen : Std.HashSet Nat := {}
    let mut d : Array Nat := #[]
    for imp in impNames do
      if let some j := byMod[imp]? then
        if j < i && !seen.contains j then
          seen := seen.insert j
          d := d.push j
    deps := deps.set! i d
  return deps

/-- Execute `work i` for each `i ∈ [0, n)` respecting DAG dependencies `deps[i]`
    (every `d ∈ deps[i]` completes and runs `onComplete` before `i` starts), running at
    most `maxJobs` tasks concurrently on dedicated OS threads. When `stopOn v` returns
    `true`, stops launching new tasks and waits for in-flight tasks to finish cleanly. -/
private def runDagParallel {α : Type} [Inhabited α]
    (n : Nat) (deps : Array (Array Nat)) (maxJobs : Nat)
    (work : Nat → IO α)
    (onComplete : Nat → α → IO Unit := fun _ _ => pure ())
    (stopOn : α → Bool := fun _ => false) :
    IO (Array (Option α)) := do
  if n == 0 then return #[]
  if maxJobs <= 1 then
    let mut results : Array (Option α) := Array.replicate n none
    for i in [:n] do
      let v ← work i
      results := results.set! i (some v)
      onComplete i v
      if stopOn v then break
    return results

  let mut dependents : Array (Array Nat) := Array.replicate n #[]
  let mut remaining : Array Nat := Array.replicate n 0
  let mut ready : Array Nat := #[]
  for i in [:n] do
    let ds := if h : i < deps.size then deps[i] else #[]
    remaining := remaining.set! i ds.size
    if ds.isEmpty then
      ready := ready.push i
    else
      for d in ds do
        if d < n then
          dependents := dependents.set! d (dependents[d]!.push i)

  let mut results : Array (Option α) := Array.replicate n none
  let mut inFlight : Array (Nat × Task (Except IO.Error (Nat × Except IO.Error α))) := #[]
  let mut stopped := false
  let mut firstErr? : Option IO.Error := none

  while (!stopped && !ready.isEmpty) || !inFlight.isEmpty do
    while !stopped && !ready.isEmpty && inFlight.size < maxJobs do
      -- Pick lowest ready index for deterministic topological launch priority
      let mut bestPos := 0
      for k in [1:ready.size] do
        if ready[k]! < ready[bestPos]! then
          bestPos := k
      let idx := ready[bestPos]!
      ready := ready.eraseIdx! bestPos
      let task ← IO.asTask (prio := .dedicated) (do
        try
          let v ← work idx
          return (idx, Except.ok v)
        catch e =>
          return (idx, Except.error e))
      inFlight := inFlight.push (idx, task)

    match inFlight.toList with
    | [] => break
    | t0 :: ts =>
      let finished ← IO.waitAny (t0.2 :: ts.map (·.2))
      let finishedIdx? : Option Nat :=
        match finished with
        | .ok (fi, _) => some fi
        | .error _ => none
      let mut stillRunning : Array (Nat × Task (Except IO.Error (Nat × Except IO.Error α))) := #[]
      let mut completed : Array (Nat × Except IO.Error α) := #[]
      for (tIdx, t) in inFlight do
        let isDone := (finishedIdx? == some tIdx) || (← IO.hasFinished t)
        if isDone then
          match ← IO.wait t with
          | .ok (_, res) => completed := completed.push (tIdx, res)
          | .error e => completed := completed.push (tIdx, .error e)
        else
          stillRunning := stillRunning.push (tIdx, t)
      inFlight := stillRunning
      for (tIdx, res) in completed do
        match res with
        | .ok v =>
          results := results.set! tIdx (some v)
          onComplete tIdx v
          if stopOn v then
            stopped := true
          else if !stopped then
            for depOf in dependents[tIdx]! do
              let rem := remaining[depOf]! - 1
              remaining := remaining.set! depOf rem
              if rem == 0 then
                ready := ready.push depOf
        | .error e =>
          stopped := true
          if firstErr?.isNone then
            firstErr? := some e

  if let some e := firstErr? then
    throw e
  return results

/-- Link (or copy as fallback) a single build artifact into the overlay directory.
    Symlinking avoids duplicating hundreds of MB of unmodified `.olean`/`.ir` files
    (e.g., for `Std` or `Mathlib`) while remaining completely safe because `stageOlean`
    unlinks target paths before writing modified modules. -/
private def linkOrCopyArtifact (src dst : System.FilePath) : IO Unit := do
  if ← dst.pathExists then return
  let realSrc ← try IO.FS.realPath src catch _ => pure src
  let res ← IO.Process.output { cmd := "ln", args := #["-s", realSrc.toString, dst.toString] }
  if res.exitCode != 0 then
    let bytes ← IO.FS.readBinFile src
    IO.FS.writeBinFile dst bytes

private def isModuleArtifact (fileName : String) : Bool :=
  fileName.endsWith ".olean" ||
  fileName.endsWith ".olean.server" ||
  fileName.endsWith ".olean.private" ||
  fileName.endsWith ".ir" ||
  fileName.endsWith ".ir.sig"

/-- Recursively mirror `.olean*` and `.ir*` artifacts from `srcDir` into `dstDir`
    (without overwriting files already present in `dstDir`). -/
private partial def copyOleansRec (srcDir dstDir : System.FilePath) : IO Unit := do
  if !(← srcDir.isDir) then return
  IO.FS.createDirAll dstDir
  for entry in ← srcDir.readDir do
    let sp := entry.path
    let dp := dstDir / entry.fileName
    if ← sp.isDir then
      copyOleansRec sp dp
    else if isModuleArtifact entry.fileName then
      linkOrCopyArtifact sp dp

/-- Seed `overlayDir` with existing `.olean*`/`.ir*` artifacts for `modName`'s root package
    from `searchPath` so Lean's `findOLean` (which commits to the first search-path entry
    containing the root package directory) can still resolve unmodified sibling modules. -/
private def seedPackageOverlay (overlayDir : System.FilePath) (searchPath : SearchPath)
    (modName : Name) : IO Unit := do
  let rootPkg := modName.getRoot.toString
  if rootPkg.isEmpty then return
  let dstPkgDir := overlayDir / rootPkg
  let dstPkgOlean := overlayDir / s!"{rootPkg}.olean"
  if (← dstPkgDir.pathExists) || (← dstPkgOlean.pathExists) then
    return
  for spDir in searchPath do
    if spDir == overlayDir then continue
    let srcPkgDir := spDir / rootPkg
    let srcPkgOlean := spDir / s!"{rootPkg}.olean"
    let hasDir ← srcPkgDir.isDir
    let hasOlean ← srcPkgOlean.pathExists
    if hasDir || hasOlean then
      if hasOlean then
        IO.FS.createDirAll overlayDir
        for suf in #[".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"] do
          let s := spDir / s!"{rootPkg}{suf}"
          let d := overlayDir / s!"{rootPkg}{suf}"
          if ← s.pathExists then
            linkOrCopyArtifact s d
      if hasDir then
        copyOleansRec srcPkgDir dstPkgDir
      return

/-- Pre-seed `overlayDir` for all root packages in `entries` and create parent directories
    for every module's staged `.olean` path on the main thread before spawning parallel workers. -/
private def prepareOverlayForEntries (overlayDir : System.FilePath) (searchPath : SearchPath)
    (entries : Array (System.FilePath × Name × String)) : IO Unit := do
  IO.FS.createDirAll overlayDir
  for (_, modName, _) in entries do
    seedPackageOverlay overlayDir searchPath modName
    let stagePath := overlayDir / moduleOleanRelPath modName
    if let some parent := stagePath.parent then
      IO.FS.createDirAll parent

/-- Write an elaborated module's `.olean*` (and `.ir*` for Lean `module` files) into
    `overlayDir` so downstream files in the same run see the updated declarations without
    mutating `.lake/build`. Unlinks any prior artifact or symlink first so existing `mmap`
    mappings remain backed by their unlinked inodes (preventing SIGBUS/SIGSEGV) and the
    original `.lake/build` artifacts are never modified. -/
private def stageOlean (overlayDir : System.FilePath) (searchPath : SearchPath)
    (ef : ElaboratedFile) : IO Unit := do
  if ef.hasErrors then return
  seedPackageOverlay overlayDir searchPath ef.moduleName
  let outPath := overlayDir / moduleOleanRelPath ef.moduleName
  if let some parent := outPath.parent then
    IO.FS.createDirAll parent
  for p in #[outPath,
             System.FilePath.mk (outPath.toString ++ ".server"),
             System.FilePath.mk (outPath.toString ++ ".private"),
             outPath.withExtension "ir",
             outPath.withExtension "ir.sig"] do
    try IO.FS.removeFile p catch _ => pure ()
  Lean.writeModule ef.env outPath (writeIR := true)

/-- Copy staged `.olean*` / `.ir*` artifacts for `modName` from `srcOverlay` to `dstOverlay`,
    unlinking any prior files/symlinks in `dstOverlay` first to avoid mutating `mmap`'d inodes. -/
private def copyStagedModule (srcOverlay dstOverlay : System.FilePath) (searchPath : SearchPath)
    (modName : Name) : IO Unit := do
  seedPackageOverlay dstOverlay searchPath modName
  let rel := moduleOleanRelPath modName
  let srcBase := srcOverlay / rel
  let dstBase := dstOverlay / rel
  if let some parent := dstBase.parent then
    IO.FS.createDirAll parent
  let pairs : Array (System.FilePath × System.FilePath) := #[
    (srcBase, dstBase),
    (System.FilePath.mk (srcBase.toString ++ ".server"), System.FilePath.mk (dstBase.toString ++ ".server")),
    (System.FilePath.mk (srcBase.toString ++ ".private"), System.FilePath.mk (dstBase.toString ++ ".private")),
    (srcBase.withExtension "ir", dstBase.withExtension "ir"),
    (srcBase.withExtension "ir.sig", dstBase.withExtension "ir.sig")
  ]
  for (s, d) in pairs do
    try IO.FS.removeFile d catch _ => pure ()
    if ← s.pathExists then
      IO.FS.writeBinFile d (← IO.FS.readBinFile s)

private partial def acceptSubset
    (cfg : CliConfig) (fp : System.FilePath) (modName : Name) (original : String)
    (baseOpts : Options) (headerEnv? : Option Environment) (candidates : Array TextEdit) :
    IO (Array TextEdit × Nat) := do
  if candidates.isEmpty then return (#[], 0)
  let (trial, _) := applyEdits original candidates
  let (ok, errs) ← checkSource fp modName trial baseOpts headerEnv?
  if ok then
    return (candidates, 0)
  if candidates.size == 1 then
    if cfg.verbose then
      IO.eprintln s!"  [revert] {fp}: {candidates[0]!.pass}: {candidates[0]!.description}"
      for e in errs do
        IO.eprintln s!"    error: {e.trimAscii}"
    return (#[], 1)
  let mid := candidates.size / 2
  let left := candidates.extract 0 mid
  let right := candidates.extract mid candidates.size
  let (accL, revL) ← acceptSubset cfg fp modName original baseOpts headerEnv? left
  let (accR, revR) ← acceptSubset cfg fp modName original baseOpts headerEnv? right
  if accL.isEmpty then return (accR, revL + revR)
  if accR.isEmpty then return (accL, revL + revR)
  let combined := accL ++ accR
  let (combTrial, _) := applyEdits original combined
  let (combOk, _) ← checkSource fp modName combTrial baseOpts headerEnv?
  if combOk then
    return (combined, revL + revR)
  else if accL.size >= accR.size then
    return (accL, revL + revR + accR.size)
  else
    return (accR, revL + revR + accL.size)

/-- Map a byte offset in `applyEdits original applied` back to the corresponding offset in
    `original` (`applied` must be sorted and non-overlapping, as returned by `applyEdits`). -/
private def trialToOriginal (applied : Array TextEdit) (o : Nat) : Nat := Id.run do
  let mut shift : Int := 0
  for e in applied do
    let tStart : Int := e.startPos.byteIdx + shift
    if (o : Int) < tStart then return ((o : Int) - shift).toNat
    if (o : Int) < tStart + e.replacement.utf8ByteSize then return e.startPos.byteIdx
    shift := shift + e.replacement.utf8ByteSize - (e.endPos.byteIdx - e.startPos.byteIdx : Nat)
  return ((o : Int) - shift).toNat

/-- Index of the command (by start offset) containing byte offset `o`. -/
private def commandIndexOf (cmdStarts : Array Nat) (o : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := cmdStarts.size
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if cmdStarts[mid]! ≤ o then lo := mid else hi := mid
  return lo

/-- Bisect candidate edit units (each applied atomically) for all commands at once.

    Local edits preserve the statements of public declarations, so an error in one command is
    almost always caused by edits inside that command. Each elaboration therefore tests one
    pending subset per command and attributes errors (and statement changes) back to commands,
    letting every failing command bisect concurrently: the number of full-file elaborations is
    bounded by the worst single command rather than the whole file.

    Returns `none` when errors cannot be attributed to a command under test (e.g. an edited
    definition body breaks a later proof), in which case the caller falls back to global
    bisection. The returned set is always verified as a whole. -/
private def localizedAccept
    (cfg : CliConfig) (fp : System.FilePath) (modName : Name) (original : String)
    (baseOpts : Options) (hEnv : Environment) (baseEnv : Environment) (cmdStarts : Array Nat)
    (units : Array (Array TextEdit)) : IO (Option (Array (Array TextEdit) × Nat)) := do
  if cmdStarts.isEmpty then return none
  let groupOf (u : Array TextEdit) : Nat := commandIndexOf cmdStarts u[0]!.startPos.byteIdx
  let mut work : Std.HashMap Nat (List (Array (Array TextEdit))) := {}
  for u in units do
    let g := groupOf u
    work := work.insert g [((work.getD g []).headD #[]).push u]
  let mut acc : Std.HashMap Nat (Array (Array TextEdit)) := {}
  let mut reverted := 0
  let mut lastTrialComplete := false
  let debug := (← IO.getEnv "LEAN_SIMPLIFY_DEBUG").isSome
  let t0 ← IO.monoMsNow
  if debug then IO.eprintln s!"  [localized] {fp}: {units.size} unit(s) in {work.size} command(s)"
  repeat
    let mut testing : Std.HashMap Nat (Array (Array TextEdit)) := {}
    for (g, stack) in work.toList do
      if let s :: rest := stack then
        testing := testing.insert g s
        work := work.insert g rest
    if testing.isEmpty then break
    let mut flat : Array TextEdit := #[]
    for (_, us) in acc.toList ++ testing.toList do
      for u in us do flat := flat ++ u
    let (trial, applied) := applyEdits original flat
    if applied.size != flat.size then return none
    let ef ← elaborateSourceWithEnv fp modName trial hEnv baseOpts
    let toGroup (p : Position) : Nat :=
      commandIndexOf cmdStarts (trialToOriginal applied (ef.fileMap.ofPosition p).byteIdx)
    let mut bad : Std.HashMap Nat (Array String) := {}
    for msg in ef.messages.toList do
      if msg.severity == .error then
        let g := toGroup msg.pos
        bad := bad.insert g ((bad.getD g #[]).push (← msg.toString))
    if !ef.hasErrors then
      match interfaceChangePositions? baseEnv ef.env (baseOpts.getBool hasImportersKey) with
      | none =>
        if debug then IO.eprintln s!"  [localized] fallback: unattributable interface change"
        return none
      | some ps =>
        for p in ps do
          let g := toGroup p
          bad := bad.insert g ((bad.getD g #[]).push
            "edit changes the statement or definition of a public declaration")
    if debug then
      IO.eprintln s!"  [localized] round: testing {testing.size}, bad {bad.size}, {(← IO.monoMsNow) - t0}ms"
    if bad.toList.any (fun (g, _) => !testing.contains g) then
      if debug then IO.eprintln s!"  [localized] fallback: error outside tested commands"
      return none
    for (g, s) in testing.toList do
      if let some errs := bad[g]? then
        if s.size == 1 then
          reverted := reverted + 1
          if cfg.verbose then
            let e := s[0]![0]!
            IO.eprintln s!"  [revert] {fp}: {e.pass}: {e.description}"
            for err in errs do
              IO.eprintln s!"    error: {err.trimAscii}"
        else
          let mid := s.size / 2
          work := work.insert g (s.extract 0 mid :: s.extract mid s.size :: work.getD g [])
      else
        acc := acc.insert g ((acc.getD g #[]) ++ s)
    lastTrialComplete := bad.isEmpty && work.toList.all (·.2.isEmpty)
  let accepted := acc.toList.foldl (fun a (_, us) => a ++ us) #[]
  if accepted.isEmpty || lastTrialComplete then
    return some (accepted, reverted)
  let (trial, _) := applyEdits original (accepted.foldl (· ++ ·) #[])
  let (ok, _) ← checkSource fp modName trial baseOpts (some hEnv)
  return if ok then some (accepted, reverted) else none

private def flattenPairs (pairs : Array (TextEdit × TextEdit)) : Array TextEdit := Id.run do
  let mut out : Array TextEdit := Array.mkEmpty (pairs.size * 2)
  for (e0, e1) in pairs do
    out := out.push e0
    out := out.push e1
  return out

private partial def acceptPairSubset
    (cfg : CliConfig) (fp : System.FilePath) (modName : Name) (original : String)
    (baseOpts : Options) (headerEnv? : Option Environment) (pairs : Array (TextEdit × TextEdit)) :
    IO (Array (TextEdit × TextEdit) × Nat) := do
  if pairs.isEmpty then return (#[], 0)
  let flat := flattenPairs pairs
  let (trial, applied) := applyEdits original flat
  if applied.size == flat.size then
    let (ok, errs) ← checkSource fp modName trial baseOpts headerEnv?
    if ok then
      return (pairs, 0)
    if pairs.size == 1 then
      if cfg.verbose then
        IO.eprintln s!"  [revert] {fp}: {pairs[0]!.1.pass}: {pairs[0]!.1.description}"
        for e in errs do
          IO.eprintln s!"    error: {e.trimAscii}"
      return (#[], 1)
  else if pairs.size == 1 then
    return (#[], 1)
  let mid := pairs.size / 2
  let left := pairs.extract 0 mid
  let right := pairs.extract mid pairs.size
  let (accL, revL) ← acceptPairSubset cfg fp modName original baseOpts headerEnv? left
  let (accR, revR) ← acceptPairSubset cfg fp modName original baseOpts headerEnv? right
  if accL.isEmpty then return (accR, revL + revR)
  if accR.isEmpty then return (accL, revL + revR)
  let combined := accL ++ accR
  let combFlat := flattenPairs combined
  let (combTrial, combApplied) := applyEdits original combFlat
  if combApplied.size == combFlat.size then
    let (combOk, _) ← checkSource fp modName combTrial baseOpts headerEnv?
    if combOk then
      return (combined, revL + revR)
  if accL.size >= accR.size then
    return (accL, revL + revR + accR.size)
  else
    return (accR, revL + revR + accL.size)

/-- Start offset of the body (`:= ...`, `| ...` or `where ...`) of a theorem, lemma or example
    command. Edits inside such a body cannot affect any other command, since later commands only
    see the (preserved) statement. -/
private def proofBodyStart? (cmd : Syntax) : Option Nat := do
  if cmd.isOfKind ``Lean.Parser.Command.mutual then none
  let isProof := (cmd.find? fun s =>
    s.isOfKind ``Lean.Parser.Command.theorem || s.isOfKind ``Lean.Parser.Command.example ||
    s.getKind.components.getLast? == some `lemma).isSome
  if !isProof then none
  let v ← cmd.find? fun s =>
    s.isOfKind ``Lean.Parser.Command.declValSimple || s.isOfKind ``Lean.Parser.Command.declValEqns ||
    s.isOfKind ``Lean.Parser.Command.whereStructInst
  return (← v.getPos?).byteIdx

/-- Translate an offset in the source *before* `applied` (sorted, non-overlapping) to the source
    after applying them. Offsets must not fall strictly inside an applied edit. -/
private def rebasePos (applied : Array TextEdit) (p : Nat) : Nat := Id.run do
  let mut shift : Int := 0
  for e in applied do
    if e.endPos.byteIdx ≤ p then
      shift := shift + e.replacement.utf8ByteSize - (e.endPos.byteIdx - e.startPos.byteIdx : Nat)
  return ((p : Int) + shift).toNat

private def rebaseEdit (applied : Array TextEdit) (e : TextEdit) : TextEdit :=
  { e with startPos := ⟨rebasePos applied e.startPos.byteIdx⟩
           endPos := ⟨rebasePos applied e.endPos.byteIdx⟩ }

/-- Verify edit units (each kept or dropped atomically; all units have the same size, 1 or 2)
    against `original`, returning the new source, the accepted edits and the revert count.

    When the current elaboration `curEf?` is available, units confined to theorem/lemma/example
    bodies are verified with `localizedAccept` (all commands bisected concurrently); the other
    units, which may affect later commands, are verified first with global bisection. -/
private def verifyUnits
    (cfg : CliConfig) (fp : System.FilePath) (modName : Name) (original : String)
    (units : Array (Array TextEdit)) (baseOpts : Options) (headerEnv? : Option Environment)
    (curEf? : Option ElaboratedFile) : IO (String × Array TextEdit × Nat) := do
  let flatten (us : Array (Array TextEdit)) := us.foldl (· ++ ·) #[]
  let globalAccept (src : String) (us : Array (Array TextEdit)) :
      IO (Array (Array TextEdit) × Nat) := do
    if us.isEmpty then return (#[], 0)
    if us.all (·.size == 1) then
      let (acc, rev) ← acceptSubset cfg fp modName src baseOpts headerEnv? (us.map (·[0]!))
      return (acc.map (#[·]), rev)
    let (acc, rev) ← acceptPairSubset cfg fp modName src baseOpts headerEnv?
      (us.map fun u => (u[0]!, u[1]!))
    return (acc.map fun (a, b) => #[a, b], rev)
  if units.isEmpty then return (original, #[], 0)
  if !cfg.verify then
    let (updated, applied) := applyEdits original (flatten units)
    return (updated, applied, 0)
  match headerEnv?, curEf? with
  | some hEnv, some curEf =>
    let cmdStarts := curEf.commands.map (fun c => (c.getPos?.getD ⟨0⟩).byteIdx)
    if !cmdStarts.isEmpty then
      let (allUpdated, allApplied) := applyEdits original (flatten units)
      if allApplied.size == (flatten units).size then
        let (ok, _) ← checkSource fp modName allUpdated baseOpts headerEnv?
        if ok then return (allUpdated, allApplied, 0)
      let bodyStarts := curEf.commands.map proofBodyStart?
      let contained (u : Array TextEdit) : Bool :=
        let i := commandIndexOf cmdStarts u[0]!.startPos.byteIdx
        u.all fun e =>
          commandIndexOf cmdStarts e.startPos.byteIdx == i &&
          match bodyStarts[i]! with
          | some b => b ≤ e.startPos.byteIdx
          | none => false
      let (loc, glob) := units.partition contained
      let (globAcc, rev1) ← globalAccept original glob
      let (src1, globApplied) := applyEdits original (flatten globAcc)
      let loc := loc.map (·.map (rebaseEdit globApplied))
      let (locAcc, rev2) ←
        match ← localizedAccept cfg fp modName src1 baseOpts hEnv curEf.env
            (cmdStarts.map (rebasePos globApplied)) loc with
        | some r => pure r
        | none => globalAccept src1 loc
      let (final, locApplied) := applyEdits src1 (flatten locAcc)
      return (final, globApplied ++ locApplied, rev1 + rev2)
  | _, _ => pure ()
  let (acc, rev) ← globalAccept original units
  let (final, applied) := applyEdits original (flatten acc)
  return (final, applied, rev)

/-- Verify a batch of independent single-file edits, keeping all valid edits and dropping any
    individual edit that causes an elaboration error. -/
private def verifyAndFilterIndependentEdits
    (cfg : CliConfig) (fp : System.FilePath) (modName : Name) (original : String)
    (edits : Array TextEdit) (baseOpts : Options) (headerEnv? : Option Environment := none)
    (curEf? : Option ElaboratedFile := none) :
    IO (String × Array TextEdit × Nat) := do
  let (_, applied) := applyEdits original edits
  verifyUnits cfg fp modName original (applied.map (#[·])) baseOpts headerEnv? curEf?

/-- Verify a batch of paired edits (like `inline-local` where `[delete, replace]` must stay atomic). -/
private def verifyAndFilterPairedEdits
    (cfg : CliConfig) (fp : System.FilePath) (modName : Name) (original : String)
    (edits : Array TextEdit) (baseOpts : Options) (headerEnv? : Option Environment := none)
    (curEf? : Option ElaboratedFile := none) :
    IO (String × Array TextEdit × Nat) := do
  let mut pairs : Array (Array TextEdit) := #[]
  let mut i := 0
  while i + 1 < edits.size do
    pairs := pairs.push #[edits[i]!, edits[i + 1]!]
    i := i + 2
  verifyUnits cfg fp modName original pairs baseOpts headerEnv? curEf?

/-- Worker entry point for `--internal-local`: runs enabled single-file passes
    (`reduce-expr`, `drop-type-ascriptions`, `inline-local`, `dead-locals`) to a local
    fixpoint (up to `maxLocalIters` passes reusing the hot `headerEnv`), optionally followed
    by `dead-imports`, on a single file inside an isolated process so Lean's imported
    `CompactedRegion`s are reclaimed by the OS when the file finishes.

    Output protocol on stdout (single line):
    - `INIT_ERR` if the file had elaboration errors before simplification
    - `OK\t<appliedCount>\t<revertedCount>\t<changed01>\t<converged01>` otherwise -/
def runInternalLocal (args : List String) : IO UInt32 := do
  match args with
  | mask :: maxLocalStr :: verifyStr :: verboseStr :: modStr :: inPathStr :: origPathStr :: outPathStr :: stagePathStr :: rest =>
    let spStr := (← IO.getEnv "LEAN_PATH").getD ""
    if spStr.isEmpty then
      initDefaultSearchPath
    else
      Lean.searchPathRef.set (System.SearchPath.parse spStr)
    let opts := decodeOptionsArgs rest
    let maxLocalIters := max 1 (maxLocalStr.toNat?.getD 3)
    let chars := mask.toList
    let bit (i : Nat) : Bool := chars[i]? == some '1'
    let doReduce  := bit 0
    let doDropAsc := bit 1
    let doInline  := bit 2
    let doDeadLoc := bit 3
    let doDeadImp := bit 4
    let aggressive := bit 5
    let cfg : CliConfig := {
      verify := verifyStr == "1"
      verbose := verboseStr == "1"
    }
    let fp := System.FilePath.mk origPathStr
    let modName := modStr.toName
    let initContent ← IO.FS.readFile (System.FilePath.mk inPathStr)
    let initOpts := if doDeadLoc then opts.setBool `linter.unusedSimpArgs true else opts
    let mut ef ← elaborateSource fp modName initContent initOpts
    if ef.hasErrors then
      if cfg.verbose then
        for m in ef.messages.toList do
          if m.severity == .error then
            IO.eprintln s!"  [init-error] {← m.toString}"
      IO.println "INIT_ERR"
      return 0
    let hEnv := ef.headerEnv
    let opts := withInterfaceOf opts ef.env
    let mut curContent := initContent
    let mut appliedCount := 0
    let mut revertedCount := 0
    let mut fileModified := false
    let mut importsChanged := false

    let localPasses : Array (String × Bool × (ElaboratedFile → Array TextEdit)) :=
      (if doReduce  then #[("reduce-expr", false, Passes.reduceExpr)] else #[]) ++
      (if doDropAsc then #[("drop-type-ascriptions", false, Passes.dropTypeAscriptions aggressive)] else #[]) ++
      (if doInline  then #[("inline-local", true, Passes.inlineLocal aggressive)] else #[]) ++
      (if doDeadLoc then #[("dead-locals", false, Passes.deadLocals)] else #[])

    -- Inner per-file local fixpoint: keep iterating while `hEnv` is hot until every
    -- enabled local pass sees the current `ef` without making edits, or `maxLocalIters` is hit.
    let mut converged := localPasses.isEmpty
    if !localPasses.isEmpty then
      let mut unchangedStreak := 0
      for _ in [:maxLocalIters] do
        let mut iterChanged := false
        for (phaseName, isPaired, passFn) in localPasses do
          if unchangedStreak >= localPasses.size then
            break
          let rawEdits := Passes.polishEdits ef.content (passFn ef) isPaired
          if !rawEdits.isEmpty then
            let (newContent, accepted, rev) ←
              if isPaired then
                verifyAndFilterPairedEdits cfg fp modName curContent rawEdits opts (some hEnv) (some ef)
              else
                verifyAndFilterIndependentEdits cfg fp modName curContent rawEdits opts (some hEnv) (some ef)
            revertedCount := revertedCount + rev
            if !accepted.isEmpty then
              appliedCount := appliedCount + accepted.size
              fileModified := true
              iterChanged := true
              unchangedStreak := 0
              curContent := newContent
              if cfg.verbose then
                IO.eprintln s!"  [{phaseName}] {fp}: applied {accepted.size} edit(s) (reverted {rev})"
              ef ← elaborateSourceWithEnv fp modName curContent hEnv initOpts
            else
              unchangedStreak := unchangedStreak + 1
          else
            unchangedStreak := unchangedStreak + 1
        if unchangedStreak >= localPasses.size || !iterChanged then
          converged := true
          break

    if doDeadImp then
      let rawEdits := Passes.deadImports ef (allowShrink := !opts.getBool protectImportsKey)
      if !rawEdits.isEmpty then
        let (newContent, accepted, rev) ←
          verifyAndFilterIndependentEdits cfg fp modName curContent rawEdits opts none
        revertedCount := revertedCount + rev
        if !accepted.isEmpty then
          appliedCount := appliedCount + accepted.size
          fileModified := true
          importsChanged := true
          curContent := newContent
          if cfg.verbose then
            IO.eprintln s!"  [dead-imports] {fp}: applied {accepted.size} edit(s) (reverted {rev})"

    IO.FS.writeFile (System.FilePath.mk outPathStr) curContent
    if fileModified && !stagePathStr.isEmpty then
      let outPath := System.FilePath.mk stagePathStr
      if importsChanged then
        let _ ← checkSourceSubprocess fp modName curContent opts (some outPath)
      else
        if let some parent := outPath.parent then
          IO.FS.createDirAll parent
        for p in #[outPath,
                   System.FilePath.mk (outPath.toString ++ ".server"),
                   System.FilePath.mk (outPath.toString ++ ".private"),
                   outPath.withExtension "ir",
                   outPath.withExtension "ir.sig"] do
          try IO.FS.removeFile p catch _ => pure ()
        Lean.writeModule ef.env outPath (writeIR := true)
    IO.println s!"OK\t{appliedCount}\t{revertedCount}\t{if fileModified then "1" else "0"}\t{if converged then "1" else "0"}"
    return 0
  | _ =>
    IO.eprintln "usage: --internal-local <mask> <maxLocalIters> <verify01> <verbose01> <modName> <inPath> <origPath> <outPath> <stagePath> [--opt ...]"
    return 2

/-- Run single-file passes (`mask`) on one file in an isolated child process so the parent
    retains zero `CompactedRegion` memory. Returns
    `(newContent, appliedCount, revertedCount, changed, hadInitError, converged, stderrText)`. -/
private def runLocalWorkerSubprocess (cfg : CliConfig) (mask : String)
    (fp : System.FilePath) (modName : Name) (content : String) (opts : Options)
    (stageOleanPath? : Option System.FilePath)
    (searchPath? : Option SearchPath := none) (tag : String := "") :
    IO (String × Nat × Nat × Bool × Bool × Bool × String) := do
  let exePath ← IO.appPath
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let suffix := if tag.isEmpty then "" else s!"-{tag}"
  let inFile := System.FilePath.mk s!"/tmp/lean-simplify-in-{pid}-{ts}{suffix}.lean"
  let outFile := System.FilePath.mk s!"/tmp/lean-simplify-out-{pid}-{ts}{suffix}.lean"
  IO.FS.writeFile inFile content
  try
    let sp ← match searchPath? with
      | some s => pure s
      | none => Lean.searchPathRef.get
    let stageArg := match stageOleanPath? with | some p => p.toString | none => ""
    let cmdArgs := #[
      "--internal-local",
      mask,
      toString (max 1 cfg.maxLocalIters),
      if cfg.verify then "1" else "0",
      if cfg.verbose then "1" else "0",
      modName.toString,
      inFile.toString,
      fp.toString,
      outFile.toString,
      stageArg
    ] ++ encodeOptionsArgs opts
    let out ← IO.Process.output {
      cmd := exePath.toString
      args := cmdArgs
      env := #[("LEAN_PATH", some (System.SearchPath.toString sp))]
    }
    let errText := out.stderr
    if out.exitCode != 0 then
      return (content, 0, 0, false, false, true, errText)
    let line := (out.stdout.trimAscii.toString.splitOn "\n").getLastD ""
    if line == "INIT_ERR" then
      return (content, 0, 0, false, true, true, errText)
    let parts := line.splitOn "\t"
    match parts with
    | ["OK", appStr, revStr, chStr, convStr] =>
      let appN := appStr.toNat?.getD 0
      let revN := revStr.toNat?.getD 0
      let ch := chStr == "1"
      let conv := convStr == "1"
      let newContent ← if ch && (← outFile.pathExists) then IO.FS.readFile outFile else pure content
      return (newContent, appN, revN, ch, false, conv, errText)
    | _ =>
      return (content, 0, 0, false, false, true, errText)
  finally
    try IO.FS.removeFile inFile catch _ => pure ()
    try IO.FS.removeFile outFile catch _ => pure ()

/-- Verify a project-wide edit map across all files (using a fresh temporary `.olean` overlay
    so downstream modules check against the edited upstream modules). When all files verify
    cleanly, promotes modified module artifacts into `iterOverlayDir` and returns the fresh
    `ElaboratedFile`s so subsequent project/import phases can reuse them without re-importing. -/
private def verifyProjectWideEdits
    (cfg : CliConfig) (entries : Array (System.FilePath × Name × String))
    (editsByFile : Std.HashMap System.FilePath (Array TextEdit))
    (activeSearchPath : SearchPath) (fileOpts : Std.HashMap System.FilePath Options)
    (iterOverlayDir : System.FilePath) (overlayDirtyRef : IO.Ref Bool)
    (headerEnvs : Std.HashMap System.FilePath Environment := {})
    (effectiveJobs : Nat := 1) :
    IO (Array (System.FilePath × Name × String) × Std.HashMap System.FilePath (Array TextEdit) × Nat × Array ElaboratedFile) := do
  -- Check if any file actually has edits
  let mut totalProposed := 0
  for (_, es) in editsByFile do
    totalProposed := totalProposed + es.size
  if totalProposed == 0 then
    return (entries, {}, 0, #[])

  let mut candidateEntries : Array (System.FilePath × Name × String) := #[]
  let mut appliedByFile : Std.HashMap System.FilePath (Array TextEdit) := {}
  let mut anyChange := false
  for (fp, modName, content) in entries do
    let es := editsByFile.getD fp #[]
    if es.isEmpty then
      candidateEntries := candidateEntries.push (fp, modName, content)
    else
      let (newContent, applied) := applyEdits content es
      candidateEntries := candidateEntries.push (fp, modName, newContent)
      if !applied.isEmpty then
        appliedByFile := appliedByFile.insert fp applied
        anyChange := true

  if !anyChange then
    return (entries, {}, 0, #[])
  if !cfg.verify then
    return (candidateEntries, appliedByFile, 0, #[])

  -- Verify all affected files in DAG order using a fresh temp overlay dir.
  -- For multi-file projects, run each check/stage in an isolated subprocess across up to
  -- `effectiveJobs` concurrent DAG workers so imported `CompactedRegion`s are reclaimed
  -- immediately and independent modules verify in parallel.
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let overlayDir := System.FilePath.mk s!"/tmp/lean-simplify-verify-{pid}-{ts}"
  IO.FS.createDirAll overlayDir
  let mut allOk := true
  let mut verifiedEfs : Array ElaboratedFile := #[]
  try
    if candidateEntries.size > 1 then
      let deps ← buildImportDag candidateEntries
      let mut affected : Array Bool := Array.replicate candidateEntries.size false
      for i in [:candidateEntries.size] do
        let isMod := appliedByFile.contains candidateEntries[i]!.1
        let depAff := deps[i]!.any (fun d => affected[d]!)
        if isMod || depAff then
          affected := affected.set! i true
      -- Pre-seed overlay for modified modules' root packages and create parent dirs
      for i in [:candidateEntries.size] do
        let (fp, modName, _) := candidateEntries[i]!
        if appliedByFile.contains fp then
          seedPackageOverlay overlayDir activeSearchPath modName
          let sp := overlayDir / moduleOleanRelPath modName
          if let some parent := sp.parent then
            IO.FS.createDirAll parent
      let verifySP := overlayDir :: activeSearchPath
      let results ← runDagParallel candidateEntries.size deps effectiveJobs
        (work := fun i => do
          if !affected[i]! then
            return (true, #[])
          let (fp, modName, content) := candidateEntries[i]!
          let opts := fileOpts.getD fp Options.empty
          let stagePath? : Option System.FilePath :=
            if appliedByFile.contains fp then
              some (overlayDir / moduleOleanRelPath modName)
            else
              none
          checkSourceSubprocess fp modName content opts stagePath? (some verifySP) s!"v{i}")
        (onComplete := fun i (ok, errs) => do
          if !ok && cfg.verbose then
            IO.eprintln s!"  [revert project batch] verification error in {candidateEntries[i]!.1}"
            for e in errs do
              IO.eprintln s!"    error: {e}")
        (stopOn := fun (ok, _) => !ok)
      for i in [:candidateEntries.size] do
        match results[i]! with
        | some (true, _) => pure ()
        | _ => allOk := false
      if allOk then
        for (fp, modName, _) in candidateEntries do
          if appliedByFile.contains fp then
            copyStagedModule overlayDir iterOverlayDir activeSearchPath modName
            overlayDirtyRef.set true
    else
      Lean.searchPathRef.set (overlayDir :: activeSearchPath)
      let mut upstreamModified := false
      for (fp, modName, content) in candidateEntries do
        let opts := fileOpts.getD fp Options.empty
        let ef ←
          if !upstreamModified then
            match headerEnvs[fp]? with
            | some hEnv => elaborateSourceWithEnv fp modName content hEnv opts
            | none => elaborateSource fp modName content opts
          else
            elaborateSource fp modName content opts
        if ef.hasErrors then
          allOk := false
          if cfg.verbose then
            IO.eprintln s!"  [revert project batch] verification error in {fp}"
            for m in ef.messages.toList do
              if m.severity == .error then
                IO.eprintln s!"    error: {(← m.toString).trimAscii}"
          break
        verifiedEfs := verifiedEfs.push ef
        if appliedByFile.contains fp then
          upstreamModified := true
  finally
    Lean.searchPathRef.set activeSearchPath
    try IO.FS.removeDirAll overlayDir catch _ => pure ()

  if allOk then
    return (candidateEntries, appliedByFile, 0, verifiedEfs)

  -- If the whole multi-file batch failed AND all edits are in a single file, try per-file independent fallback
  let modifiedFiles := appliedByFile.toArray
  if modifiedFiles.size == 1 then
    let (targetFp, _) := modifiedFiles[0]!
    let mut idxInEntries? : Option Nat := none
    for i in [:entries.size] do
      if entries[i]!.1 == targetFp then
        idxInEntries? := some i
        break
    if let some idx := idxInEntries? then
      let (fp, modName, origContent) := entries[idx]!
      let rawEs := editsByFile.getD fp #[]
      -- Only safe to bisect individually if it's `dead-decls` or `unused-instances` without call sites
      let isIndependent := rawEs.all (fun e => e.pass == "dead-decls" || e.pass == "unused-instances")
      if isIndependent then
        let hEnv? := headerEnvs[fp]?
        let opts := fileOpts.getD fp Options.empty
        let (newContent, accepted, rev) ← verifyAndFilterIndependentEdits cfg fp modName origContent rawEs opts hEnv?
        let newEntries := entries.set! idx (fp, modName, newContent)
        let newApplied := if accepted.isEmpty then {} else ({} : Std.HashMap _ _).insert fp accepted
        if !accepted.isEmpty && candidateEntries.size > 1 then
          seedPackageOverlay iterOverlayDir activeSearchPath modName
          let stagePath := iterOverlayDir / moduleOleanRelPath modName
          let (ok, _) ← checkSourceSubprocess fp modName newContent opts (some stagePath)
          if ok then
            overlayDirtyRef.set true
        return (newEntries, newApplied, rev, #[])

  return (entries, {}, totalProposed, #[])

private def encodeFileCounts (entries : Array (System.FilePath × Name × String))
    (counts : Std.HashMap System.FilePath Nat) : String := Id.run do
  let mut parts : Array String := #[]
  for i in [:entries.size] do
    let c := counts.getD entries[i]!.1 0
    if c > 0 then
      parts := parts.push s!"{i}:{c}"
  return String.intercalate "," parts.toList

private def decodeFileCounts (s : String) : Array (Nat × Nat) := Id.run do
  if s.isEmpty then return #[]
  let mut out : Array (Nat × Nat) := #[]
  for item in s.splitOn "," do
    match item.splitOn ":" with
    | [iStr, cStr] =>
      if let (some i, some c) := (iStr.toNat?, cStr.toNat?) then
        out := out.push (i, c)
    | _ => pure ()
  return out

/-- Worker entry point for `--internal-project`: executes multi-file project phases
    (`startPhase..8`, plus Phase 9 `dead-imports` on the no-mutation fast path) in a single
    isolated child process. If any project phase mutates files, writes updated sources and
    staged `.olean`s, prints `STEP\t<nextPhase>\t<rev>\t<dirty01>\t<fileCounts>`, and exits
    immediately so the OS reclaims all imported `CompactedRegion` memory before the next phase. -/
def runInternalProject (args : List String) : IO UInt32 := do
  match args with
  | [startPhaseStr, jobsStr, mask, verifyStr, verboseStr, rootsStr, manifestPathStr, iterOverlayDirStr] =>
    let spStr := (← IO.getEnv "LEAN_PATH").getD ""
    if spStr.isEmpty then
      initDefaultSearchPath
    else
      Lean.searchPathRef.set (System.SearchPath.parse spStr)
    let activeSP ← Lean.searchPathRef.get
    let startPhase := startPhaseStr.toNat?.getD 5
    let effectiveJobs := max 1 (jobsStr.toNat?.getD 1)
    let chars := mask.toList
    let bit (i : Nat) : Bool := chars[i]? == some '1'
    let roots : Array Name :=
      if rootsStr.isEmpty then #[]
      else (rootsStr.splitOn ",").toArray.filterMap fun r =>
        if r.isEmpty then none else some r.toName
    let cfg : CliConfig := {
      passes := {
        PassConfig.allDisabled with
        unusedInstances  := bit 0
        unusedHypotheses := bit 1
        unusedArgs       := bit 2
        inlineSingleUse  := bit 3
        deadFields       := bit 4
        deadDecls        := bit 5
        deadImports      := bit 6
      }
      allowDeadPublic   := bit 7
      allowInlinePublic := bit 8
      roots             := roots
      verify            := verifyStr == "1"
      verbose           := verboseStr == "1"
    }
    let iterOverlayDir := System.FilePath.mk iterOverlayDirStr
    let overlayDirtyRef ← IO.mkRef false

    -- Read manifest: `<origPath>\t<modName>\t<workPath>\t<optArgs...>`
    let manifestTxt ← IO.FS.readFile (System.FilePath.mk manifestPathStr)
    let mut entries : Array (System.FilePath × Name × String) := #[]
    let mut workPaths : Array System.FilePath := #[]
    let mut fileOpts : Std.HashMap System.FilePath Options := {}
    for line in manifestTxt.splitOn "\n" do
      if line.isEmpty then continue
      match line.splitOn "\t" with
      | origStr :: modStr :: workStr :: optToks =>
        let fp := System.FilePath.mk origStr
        let modName := modStr.toName
        let wp := System.FilePath.mk workStr
        let content ← IO.FS.readFile wp
        entries := entries.push (fp, modName, content)
        workPaths := workPaths.push wp
        fileOpts := fileOpts.insert fp (decodeOptionsArgs optToks)
      | _ => pure ()

    -- Elaborate all files once in topological order
    let mut elabFiles : Array ElaboratedFile := #[]
    let mut initErrIndices : Array String := #[]
    for i in [:entries.size] do
      let (fp, modName, content) := entries[i]!
      let opts := fileOpts.getD fp Options.empty
      let ef ← elaborateSource fp modName content opts
      if ef.hasErrors then
        initErrIndices := initErrIndices.push (toString i)
      elabFiles := elabFiles.push ef
    if !initErrIndices.isEmpty then
      IO.println s!"INIT_ERR\t{String.intercalate "," initErrIndices.toList}"
      return 0

    let idx ← buildProjectIndex elabFiles
    let p := cfg.passes
    let mut totalRev := 0

    let phases : Array (Nat × String × Bool × (Array ElaboratedFile → ProjectIndex → IO (Std.HashMap System.FilePath (Array TextEdit)))) := #[
      (5, "unused-binders",    p.unusedInstances || p.unusedHypotheses || p.unusedArgs,
        fun fs ix => Passes.unusedBinders cfg fs ix),
      (6, "inline-single-use", p.inlineSingleUse,
        fun fs ix => pure (Passes.inlineSingleUse cfg fs ix)),
      (7, "dead-fields",       p.deadFields,
        fun fs ix => pure (Passes.deadFields cfg fs ix)),
      (8, "dead-decls",        p.deadDecls,
        fun fs ix => Id.run do
          let mut m : Std.HashMap System.FilePath (Array TextEdit) := {}
          for ef in fs do
            let es := Passes.deadDecls cfg fs ix ef
            if !es.isEmpty then m := m.insert ef.filePath es
          return pure m)
    ]

    for (phaseNum, phaseName, enabled, passFn) in phases do
      if phaseNum < startPhase || !enabled then continue
      let proposed ← passFn elabFiles idx
      let mut totalProposed := 0
      for (_, es) in proposed do
        totalProposed := totalProposed + es.size
      if totalProposed == 0 then continue
      let (newEntries, acceptedByFile, rev, _) ←
        verifyProjectWideEdits cfg entries proposed activeSP fileOpts iterOverlayDir overlayDirtyRef {} effectiveJobs
      totalRev := totalRev + rev
      let mut counts : Std.HashMap System.FilePath Nat := {}
      let mut acceptedTotal := 0
      for (fp, es) in acceptedByFile do
        counts := counts.insert fp es.size
        acceptedTotal := acceptedTotal + es.size
      if acceptedTotal > 0 then
        if cfg.verbose then
          IO.eprintln s!"  [{phaseName}] applied {acceptedTotal} edit(s) (reverted {rev})"
        for i in [:newEntries.size] do
          if newEntries[i]!.2.2 != entries[i]!.2.2 then
            IO.FS.writeFile workPaths[i]! newEntries[i]!.2.2
        let dirty := ← overlayDirtyRef.get
        IO.println s!"STEP\t{phaseNum + 1}\t{totalRev}\t{if dirty then "1" else "0"}\t{encodeFileCounts entries counts}"
        return 0

    -- Fast path: none of Phases startPhase..8 mutated files, so `elabFiles` is still valid!
    -- Run Phase 9 (`dead-imports`) right here reusing `elabFiles` to avoid re-elaborating,
    -- only re-checking downstream files that transitively import a file whose imports changed.
    let mut impCounts : Std.HashMap System.FilePath Nat := {}
    if p.deadImports then
      let deps ← buildImportDag entries
      let mut fileChanged : Array Bool := Array.replicate entries.size false
      for i in [:entries.size] do
        let (fp, modName, content) := entries[i]!
        let opts := fileOpts.getD fp Options.empty
        let upstreamDepChanged := deps[i]!.any (fun d => fileChanged[d]!)
        if upstreamDepChanged then
          let curSP := if (← overlayDirtyRef.get) then iterOverlayDir :: activeSP else activeSP
          seedPackageOverlay iterOverlayDir curSP modName
          let stagePath := iterOverlayDir / moduleOleanRelPath modName
          let (newContent, appN, revN, ch, _, _, stderrText) ←
            runLocalWorkerSubprocess cfg "00001" fp modName content opts (some stagePath) (some curSP) s!"imp{i}"
          if !stderrText.trimAscii.isEmpty then
            IO.eprint stderrText
          totalRev := totalRev + revN
          if ch then
            fileChanged := fileChanged.set! i true
            impCounts := impCounts.insert fp appN
            IO.FS.writeFile workPaths[i]! newContent
            overlayDirtyRef.set true
        else if h : i < elabFiles.size then
          let ef := elabFiles[i]
          let rawEdits := Passes.deadImports ef (allowShrink := !opts.getBool protectImportsKey)
          if !rawEdits.isEmpty then
            let (newContent, accepted, rev) ←
              verifyAndFilterIndependentEdits cfg fp modName content rawEdits opts none
            totalRev := totalRev + rev
            if !accepted.isEmpty then
              fileChanged := fileChanged.set! i true
              impCounts := impCounts.insert fp accepted.size
              IO.FS.writeFile workPaths[i]! newContent
              if cfg.verbose then
                IO.eprintln s!"  [dead-imports] {fp}: applied {accepted.size} edit(s) (reverted {rev})"
              let curSP := if (← overlayDirtyRef.get) then iterOverlayDir :: activeSP else activeSP
              seedPackageOverlay iterOverlayDir curSP modName
              let stagePath := iterOverlayDir / moduleOleanRelPath modName
              let (ok, _) ← checkSourceSubprocess fp modName newContent opts (some stagePath) (some curSP) s!"imps{i}"
              if ok then
                overlayDirtyRef.set true
        if upstreamDepChanged then
          fileChanged := fileChanged.set! i true

    let dirty := ← overlayDirtyRef.get
    IO.println s!"DONE\t{totalRev}\t{if dirty then "1" else "0"}\t{encodeFileCounts entries impCounts}"
    return 0
  | _ =>
    IO.eprintln "usage: --internal-project <startPhase> <jobs> <mask> <verify01> <verbose01> <roots> <manifestPath> <iterOverlayDir>"
    return 2

/-- Run multi-file Phases 5–8 (and Phase 9 `dead-imports` on the fast path) in isolated
    `--internal-project` child processes so parent RAM stays O(1) and peak RSS is bounded by
    one elaboration of the target files regardless of how many phases or iterations mutate. -/
private def runProjectWorkerSubprocess (cfg : CliConfig) (startPhase : Nat) (effectiveJobs : Nat)
    (includeDeadImports : Bool)
    (entries : Array (System.FilePath × Name × String))
    (fileOpts : Std.HashMap System.FilePath Options)
    (activeSearchPath : SearchPath) (iterOverlayDir : System.FilePath) :
    IO (Array (System.FilePath × Name × String) × Array (Nat × Nat) × Nat × Bool × Option Nat × Array Nat) := do
  let exePath ← IO.appPath
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let tmpDir := System.FilePath.mk s!"/tmp/lean-simplify-proj-{pid}-{ts}"
  IO.FS.createDirAll tmpDir
  let manifestPath := tmpDir / "manifest.tsv"
  try
    let mut workPaths : Array System.FilePath := #[]
    let mut manifestLines : Array String := #[]
    for i in [:entries.size] do
      let (fp, modName, content) := entries[i]!
      let wp := tmpDir / s!"f{i}.lean"
      IO.FS.writeFile wp content
      workPaths := workPaths.push wp
      let optArgs := encodeOptionsArgs (fileOpts.getD fp Options.empty)
      let row := #[fp.toString, modName.toString, wp.toString] ++ optArgs
      manifestLines := manifestLines.push (String.intercalate "\t" row.toList)
    IO.FS.writeFile manifestPath (String.intercalate "\n" manifestLines.toList)

    let p := cfg.passes
    let mask :=
      (if p.unusedInstances  then "1" else "0") ++
      (if p.unusedHypotheses then "1" else "0") ++
      (if p.unusedArgs       then "1" else "0") ++
      (if p.inlineSingleUse  then "1" else "0") ++
      (if p.deadFields       then "1" else "0") ++
      (if p.deadDecls        then "1" else "0") ++
      (if includeDeadImports then "1" else "0") ++
      (if cfg.allowDeadPublic   then "1" else "0") ++
      (if cfg.allowInlinePublic then "1" else "0")
    let rootsStr := String.intercalate "," (cfg.roots.map (·.toString)).toList
    let out ← IO.Process.output {
      cmd := exePath.toString
      args := #[
        "--internal-project",
        toString startPhase,
        toString effectiveJobs,
        mask,
        if cfg.verify then "1" else "0",
        if cfg.verbose then "1" else "0",
        rootsStr,
        manifestPath.toString,
        iterOverlayDir.toString
      ]
      env := #[("LEAN_PATH", some (System.SearchPath.toString activeSearchPath))]
    }
    if !out.stderr.trimAscii.isEmpty then
      IO.eprint out.stderr
    if out.exitCode != 0 then
      return (entries, #[], 0, false, none, #[])
    let line := (out.stdout.trimAscii.toString.splitOn "\n").getLastD ""
    let parts := line.splitOn "\t"
    match parts with
    | ["INIT_ERR", idxStr] =>
      let errs := (idxStr.splitOn ",").toArray.filterMap (·.toNat?)
      return (entries, #[], 0, false, none, errs)
    | ["STEP", nextStr, revStr, dirtyStr, countsStr] =>
      let nextP := nextStr.toNat?.getD 9
      let revN := revStr.toNat?.getD 0
      let dirty := dirtyStr == "1"
      let counts := decodeFileCounts countsStr
      let mut updated := entries
      for i in [:entries.size] do
        let newC ← IO.FS.readFile workPaths[i]!
        if newC != entries[i]!.2.2 then
          updated := updated.set! i (entries[i]!.1, entries[i]!.2.1, newC)
      return (updated, counts, revN, dirty, some nextP, #[])
    | ["DONE", revStr, dirtyStr, countsStr] =>
      let revN := revStr.toNat?.getD 0
      let dirty := dirtyStr == "1"
      let counts := decodeFileCounts countsStr
      let mut updated := entries
      for i in [:entries.size] do
        let newC ← IO.FS.readFile workPaths[i]!
        if newC != entries[i]!.2.2 then
          updated := updated.set! i (entries[i]!.1, entries[i]!.2.1, newC)
      return (updated, counts, revN, dirty, none, #[])
    | _ =>
      return (entries, #[], 0, false, none, #[])
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-- Run the complete simplification pipeline according to `cfg`. -/
def runSimplifier (cfg : CliConfig) : IO RunSummary := do
  -- 1. Initialize Lean / Lake search path
  Lean.initSearchPath (← Lean.findSysroot)
  let startDir ←
    match cfg.projectDir? with
    | some d => pure d
    | none =>
      if let some first := cfg.targets[0]? then
        if ← first.isDir then pure first
        else pure (first.parent.getD (System.FilePath.mk "."))
      else IO.currentDir

  let ws? ←
    match ← findLakeRoot? startDir with
    | some lakeRoot =>
      if cfg.verbose then IO.eprintln s!"Loading Lake workspace at {lakeRoot}..."
      try
        let lws ← loadLakeWorkspace lakeRoot
        pure (some lws)
      catch e =>
        if cfg.verbose then IO.eprintln s!"warning: failed to load Lake workspace ({e}); continuing with sysroot"
        pure none
    | none => pure none

  let baseSearchPath ← Lean.searchPathRef.get

  -- 2. Collect target files
  let targetFiles ← collectTargetFiles ws? cfg.targets
  if targetFiles.isEmpty then
    throw <| IO.userError "no `.lean` target files found"

  -- Read initial contents and sort topologically
  let mut initialEntries : Array (System.FilePath × Name × String) := #[]
  for (fp, modName) in targetFiles do
    let content ← IO.FS.readFile fp
    initialEntries := initialEntries.push (fp, modName, content)
  let sortedEntries ← topoSortFiles initialEntries

  -- Store original contents and per-file Lake options
  let mut originals : Std.HashMap System.FilePath String := {}
  let mut fileOpts : Std.HashMap System.FilePath Options := {}
  -- Modules whose transitive import closure `dead-imports` must preserve: anything imported by
  -- another project module (or target) and every library root.
  let mut importedMods : Std.HashSet Name := {}
  if let some ws := ws? then
    for (fp, _) in ← workspaceLeanFiles ws do
      for imp in ← parseImportNames fp (← IO.FS.readFile fp) do
        importedMods := importedMods.insert imp
  for (fp, _, content) in sortedEntries do
    for imp in ← parseImportNames fp content do
      importedMods := importedMods.insert imp
  let mut protectedMods := importedMods
  if let some ws := ws? then
    for r in workspaceLibRoots ws do
      protectedMods := protectedMods.insert r
  for (fp, modName, content) in sortedEntries do
    originals := originals.insert fp content
    let opts ← moduleLeanOptions ws? fp
    let opts := if protectedMods.contains modName then opts.setBool protectImportsKey true else opts
    let opts := if importedMods.contains modName then opts.setBool hasImportersKey true else opts
    fileOpts := fileOpts.insert fp opts

  let mut curEntries := sortedEntries
  let mut allApplied : Std.HashMap System.FilePath (Array TextEdit) := {}
  let mut totalReverted := 0
  let hadInitialErrorsRef ← IO.mkRef ({} : Std.HashSet System.FilePath)

  -- Enable `linter.unusedSimpArgs` during analysis so `simp` populates `UnusedSimpArgsInfo`!
  let analysisOptsFor (fp : System.FilePath) : Options :=
    (fileOpts.getD fp Options.empty).setBool `linter.unusedSimpArgs true

  let recordApplied (fp : System.FilePath) (es : Array TextEdit)
      (m : Std.HashMap System.FilePath (Array TextEdit)) :
      Std.HashMap System.FilePath (Array TextEdit) :=
    if es.isEmpty then m else m.insert fp ((m.getD fp #[]) ++ es)

  let p := cfg.passes
  let effectiveJobs ← resolveJobs cfg
  if cfg.verbose && sortedEntries.size > 1 then
    IO.eprintln s!"Parallelism: {effectiveJobs} worker(s) across {sortedEntries.size} file(s)."
  let mut iterations := 0

  -- Persistent overlay directory for staged `.olean`s of modified files across phases/iterations
  let pid ← IO.Process.getPID
  let iterOverlayDir := System.FilePath.mk s!"/tmp/lean-simplify-iter-{pid}"
  let overlayDirtyRef ← IO.mkRef false
  -- Cache imported `headerEnv` across phases/iterations ONLY for single-file runs:
  -- in multi-file runs, later files can register new Lean `EnvExtension`s via `importModules`,
  -- which invalidates earlier `Environment` extension arrays (and pinning N full environments
  -- in RAM causes OOM on large projects).
  let enableHeaderCache := sortedEntries.size == 1
  let cachedHeaderEnvRef ← IO.mkRef ({} : Std.HashMap System.FilePath Environment)

  let getActiveSearchPath : IO SearchPath := do
    if ← overlayDirtyRef.get then
      return iterOverlayDir :: baseSearchPath
    else
      return baseSearchPath

  let invalidateDownstream (entries : Array (System.FilePath × Name × String)) (changedIdx : Nat) : IO Unit := do
    for j in [changedIdx + 1 : entries.size] do
      cachedHeaderEnvRef.modify (·.erase entries[j]!.1)

  -- Track which files need local fixpoint passes or dead-imports re-checked across outer
  -- iterations so clean files are skipped on outer iteration 2+.
  let mut localDirty : Array Bool := Array.replicate curEntries.size true
  let mut importsDirty : Array Bool := Array.replicate curEntries.size true

  -- Run a single-file worker pass (`mask`) across all `dirtyMask` files in `entries`
  -- concurrently. Local passes never change the statements of public declarations or the
  -- import closure of imported modules (both enforced during verification), so every file can
  -- be processed against the overlay as it was at the start of the phase, ignoring the import
  -- DAG. Workers stage into a private directory (so no worker reads a half-written `.olean`),
  -- and modified modules are promoted into `iterOverlayDir` once all workers have finished.
  let runLocalPhaseParallel (mask : String) (passTag : String) (iter : Nat)
      (entries : Array (System.FilePath × Name × String))
      (dirtyMask : Array Bool)
      (appliedAcc : Std.HashMap System.FilePath (Array TextEdit))
      (revAcc : Nat) :
      IO (Array (System.FilePath × Name × String) × Std.HashMap System.FilePath (Array TextEdit) × Nat × Bool × Array Nat × Array Bool) := do
    if !dirtyMask.any id then
      return (entries, appliedAcc, revAcc, false, #[], Array.replicate entries.size true)
    let curSP ← getActiveSearchPath
    let phaseStageDir := System.FilePath.mk s!"/tmp/lean-simplify-stage-{pid}-{iter}-{passTag}"
    prepareOverlayForEntries phaseStageDir curSP entries
    let noDeps : Array (Array Nat) := Array.replicate entries.size #[]
    let results ← try
        let results ← runDagParallel entries.size noDeps effectiveJobs
          (work := fun i => do
            if !dirtyMask[i]! then
              return (entries[i]!.2.2, 0, 0, false, false, true, "")
            let (fp, modName, initContent) := entries[i]!
            let opts := fileOpts.getD fp Options.empty
            let stagePath := phaseStageDir / moduleOleanRelPath modName
            runLocalWorkerSubprocess cfg mask fp modName initContent opts (some stagePath) (some curSP) s!"i{iter}f{i}")
          (onComplete := fun _ (_, _, _, _, _, _, stderrText) => do
            if !stderrText.trimAscii.isEmpty then
              IO.eprint stderrText)
        for i in [:entries.size] do
          if let some (_, _, _, true, _, _, _) := results[i]! then
            copyStagedModule phaseStageDir iterOverlayDir curSP entries[i]!.2.1
            overlayDirtyRef.set true
        pure results
      finally
        try IO.FS.removeDirAll phaseStageDir catch _ => pure ()
    let mut nextEntries : Array (System.FilePath × Name × String) := Array.mkEmpty entries.size
    let mut nextApplied := appliedAcc
    let mut nextRev := revAcc
    let mut anyChanged := false
    let mut changedIndices : Array Nat := #[]
    let mut convergedMask : Array Bool := Array.mkEmpty entries.size
    for i in [:entries.size] do
      let (fp, modName, initContent) := entries[i]!
      match results[i]! with
      | some (newContent, appN, revN, ch, hadInitErr, conv, _) =>
        if hadInitErr && iter == 0 then
          hadInitialErrorsRef.modify (·.insert fp)
        nextRev := nextRev + revN
        if ch then
          anyChanged := true
          changedIndices := changedIndices.push i
          let mut synEdits : Array TextEdit := #[]
          for _ in [:appN] do
            synEdits := synEdits.push {
              startPos := ⟨0⟩, endPos := ⟨0⟩, replacement := "",
              pass := passTag, description := "worker edit"
            }
          nextApplied := recordApplied fp synEdits nextApplied
          invalidateDownstream entries i
        nextEntries := nextEntries.push (fp, modName, newContent)
        convergedMask := convergedMask.push conv
      | none =>
        nextEntries := nextEntries.push (fp, modName, initContent)
        convergedMask := convergedMask.push true
    return (nextEntries, nextApplied, nextRev, anyChanged, changedIndices, convergedMask)

  try
    for iter in [:cfg.maxIters] do
      iterations := iter + 1
      let mut changedInIter := false
      let mut projectChangedInIter := false

      if cfg.verbose then
        IO.eprintln s!"=== Iteration {iterations} ==="

      -- Shared elaborated files for this iteration (in topological order, up to date with
      -- `curEntries` and `iterOverlayDir`). Reusing `iterEfs?` across Phases 1-4 -> 5-8 -> 9
      -- avoids redundant `importModules` calls (which leak non-freeable `CompactedRegion`s when
      -- `loadExts := true`) and gives a major wall-clock speedup.
      let mut iterEfs? : Option (Array ElaboratedFile) := none
      let mut iterIdx? : Option ProjectIndex := none

      -- Level 1 (inner per-file local fixpoint): load each dirty file's `headerEnv` ONCE,
      -- iterate Phases 1-4 (`reduce-expr`, `drop-type-ascriptions`, `inline-local`,
      -- `dead-locals`) to a local fixpoint up to `maxLocalIters` while `headerEnv` is hot,
      -- and stage its `.olean` at most once. Clean files from prior outer iterations are skipped.
      let anyProjectPass :=
        p.unusedInstances || p.unusedHypotheses || p.unusedArgs ||
        p.inlineSingleUse || p.deadFields || p.deadDecls
      let anyLocalPhase := p.reduceExpr || p.dropTypeAscriptions || p.inlineLocal || p.deadLocals
      let fuseDeadImportsIntoLocal := curEntries.size > 1 && !anyProjectPass && p.deadImports
      if anyLocalPhase || fuseDeadImportsIntoLocal then
        if curEntries.size > 1 then
          let mask :=
            (if p.reduceExpr then "1" else "0") ++
            (if p.dropTypeAscriptions then "1" else "0") ++
            (if p.inlineLocal then "1" else "0") ++
            (if p.deadLocals then "1" else "0") ++
            (if fuseDeadImportsIntoLocal then "1" else "0") ++
            (if cfg.aggressive then "1" else "0")
          let mut dirtyForLocal : Array Bool := Array.mkEmpty curEntries.size
          for i in [:curEntries.size] do
            let needLocal := anyLocalPhase && localDirty[i]!
            let needImp := fuseDeadImportsIntoLocal && importsDirty[i]!
            dirtyForLocal := dirtyForLocal.push (needLocal || needImp)
          let (nextEntries, nextApplied, nextRev, ch, changedIdxs, convMask) ←
            runLocalPhaseParallel mask "local" iter curEntries dirtyForLocal allApplied totalReverted
          curEntries := nextEntries
          allApplied := nextApplied
          totalReverted := nextRev
          changedInIter := changedInIter || ch
          for i in [:curEntries.size] do
            if dirtyForLocal[i]! then
              localDirty := localDirty.set! i (!convMask[i]!)
              if fuseDeadImportsIntoLocal then
                importsDirty := importsDirty.set! i false
          if !fuseDeadImportsIntoLocal then
            for ci in changedIdxs do
              importsDirty := importsDirty.set! ci true
        else
          let localPasses : Array (String × Bool × (ElaboratedFile → Array TextEdit)) :=
            (if p.reduceExpr then #[("reduce-expr", false, Passes.reduceExpr)] else #[]) ++
            (if p.dropTypeAscriptions then #[("drop-type-ascriptions", false, Passes.dropTypeAscriptions cfg.aggressive)] else #[]) ++
            (if p.inlineLocal then #[("inline-local", true, Passes.inlineLocal cfg.aggressive)] else #[]) ++
            (if p.deadLocals then #[("dead-locals", false, Passes.deadLocals)] else #[])
          let activeSP ← getActiveSearchPath
          Lean.searchPathRef.set activeSP
          let mut nextEntries : Array (System.FilePath × Name × String) := #[]
          let mut nextEfs : Array ElaboratedFile := #[]
          let mut allEfsOk := true
          try
            for i in [:curEntries.size] do
              let (fp, modName, initContent) := curEntries[i]!
              if !localDirty[i]! then
                allEfsOk := false
                nextEntries := nextEntries.push (fp, modName, initContent)
                continue
              let opts := fileOpts.getD fp Options.empty
              let initOpts := if p.deadLocals then analysisOptsFor fp else opts
              let cachedEnvs ← cachedHeaderEnvRef.get
              let cachedEnv? := if enableHeaderCache then cachedEnvs[fp]? else none
              let mut ef ←
                match cachedEnv? with
                | some hEnv => elaborateSourceWithEnv fp modName initContent hEnv initOpts
                | none => elaborateSource fp modName initContent initOpts
              if enableHeaderCache && cachedEnv?.isNone && !ef.hasErrors then
                cachedHeaderEnvRef.modify (·.insert fp ef.headerEnv)
              if ef.hasErrors then
                allEfsOk := false
                localDirty := localDirty.set! i false
                if iter == 0 then
                  hadInitialErrorsRef.modify (·.insert fp)
                  if cfg.verbose then
                    for m in ef.messages.toList do
                      if m.severity == .error then
                        IO.eprintln s!"  [init-error] {← m.toString}"
                nextEntries := nextEntries.push (fp, modName, initContent)
                continue
              let hEnv := ef.headerEnv
              let opts := withInterfaceOf opts ef.env
              let mut curContent := initContent
              let mut fileChanged := false
              let mut converged := localPasses.isEmpty
              if !localPasses.isEmpty then
                let maxLocal := max 1 cfg.maxLocalIters
                let mut unchangedStreak := 0
                for _ in [:maxLocal] do
                  let mut localIterChanged := false
                  for (phaseName, isPaired, passFn) in localPasses do
                    if unchangedStreak >= localPasses.size then
                      break
                    let rawEdits := Passes.polishEdits ef.content (passFn ef) isPaired
                    if !rawEdits.isEmpty then
                      let (newContent, accepted, rev) ←
                        if isPaired then
                          verifyAndFilterPairedEdits cfg fp modName curContent rawEdits opts (some hEnv) (some ef)
                        else
                          verifyAndFilterIndependentEdits cfg fp modName curContent rawEdits opts (some hEnv) (some ef)
                      totalReverted := totalReverted + rev
                      if !accepted.isEmpty then
                        changedInIter := true
                        fileChanged := true
                        localIterChanged := true
                        unchangedStreak := 0
                        allApplied := recordApplied fp accepted allApplied
                        curContent := newContent
                        if cfg.verbose then
                          IO.eprintln s!"  [{phaseName}] {fp}: applied {accepted.size} edit(s) (reverted {rev})"
                        ef ← elaborateSourceWithEnv fp modName curContent hEnv initOpts
                      else
                        unchangedStreak := unchangedStreak + 1
                    else
                      unchangedStreak := unchangedStreak + 1
                  if unchangedStreak >= localPasses.size || !localIterChanged then
                    converged := true
                    break
              localDirty := localDirty.set! i (!converged)
              if fileChanged then
                importsDirty := importsDirty.set! i true
              nextEntries := nextEntries.push (fp, modName, curContent)
              nextEfs := nextEfs.push ef
          finally
            Lean.searchPathRef.set baseSearchPath
          curEntries := nextEntries
          if allEfsOk && nextEfs.size == curEntries.size then
            iterEfs? := some nextEfs

      -- Helper to obtain up-to-date `(Array ElaboratedFile × ProjectIndex)` for project phases
      let ensureProjectData (entries : Array (System.FilePath × Name × String))
          (curEfs? : Option (Array ElaboratedFile)) (curIdx? : Option ProjectIndex) :
          IO (Option (Array ElaboratedFile × ProjectIndex)) := do
        if let (some fs, some idx) := (curEfs?, curIdx?) then
          return some (fs, idx)
        let elabFiles ←
          match curEfs? with
          | some fs => pure fs
          | none =>
            let activeSP ← getActiveSearchPath
            Lean.searchPathRef.set activeSP
            try
              let mut out : Array ElaboratedFile := #[]
              for (fp, modName, content) in entries do
                let cachedEnvs ← cachedHeaderEnvRef.get
                let cachedEnv? := if enableHeaderCache then cachedEnvs[fp]? else none
                let opts := fileOpts.getD fp Options.empty
                let ef ←
                  match cachedEnv? with
                  | some hEnv => elaborateSourceWithEnv fp modName content hEnv opts
                  | none => elaborateSource fp modName content opts
                if enableHeaderCache && cachedEnv?.isNone && !ef.hasErrors then
                  cachedHeaderEnvRef.modify (·.insert fp ef.headerEnv)
                out := out.push ef
              pure out
            finally
              Lean.searchPathRef.set baseSearchPath
        if elabFiles.any (·.hasErrors) then
          if iter == 0 then
            for ef in elabFiles do
              if ef.hasErrors then
                hadInitialErrorsRef.modify (·.insert ef.filePath)
          return none
        let idx ← buildProjectIndex elabFiles
        return some (elabFiles, idx)

      -- Project-wide phases helper
      let runProjectPhase (phaseName : String)
          (passFn : Array ElaboratedFile → ProjectIndex → IO (Std.HashMap System.FilePath (Array TextEdit)))
          (entries : Array (System.FilePath × Name × String))
          (appliedAcc : Std.HashMap System.FilePath (Array TextEdit))
          (revAcc : Nat)
          (curEfs? : Option (Array ElaboratedFile))
          (curIdx? : Option ProjectIndex) :
          IO (Array (System.FilePath × Name × String) × Std.HashMap System.FilePath (Array TextEdit) × Nat × Bool × Option (Array ElaboratedFile) × Option ProjectIndex) := do
        let some (elabFiles, idx) ← ensureProjectData entries curEfs? curIdx?
          | return (entries, appliedAcc, revAcc, false, none, none)
        let proposed ← passFn elabFiles idx
        let mut totalProposed := 0
        for (_, es) in proposed do
          totalProposed := totalProposed + es.size
        if totalProposed == 0 then
          return (entries, appliedAcc, revAcc, false, some elabFiles, some idx)
        let activeSP ← getActiveSearchPath
        let hEnvs ← if enableHeaderCache then cachedHeaderEnvRef.get else pure {}
        let (newEntries, acceptedByFile, rev, verifiedEfs) ←
          verifyProjectWideEdits cfg entries proposed activeSP fileOpts iterOverlayDir overlayDirtyRef hEnvs
        let mut nextApplied := appliedAcc
        let mut acceptedCount := 0
        for (fp, es) in acceptedByFile do
          nextApplied := recordApplied fp es nextApplied
          acceptedCount := acceptedCount + es.size
        if acceptedCount > 0 then
          if cfg.verbose then
            IO.eprintln s!"  [{phaseName}] applied {acceptedCount} edit(s) (reverted {rev})"
          let nextEfs? := if verifiedEfs.size == newEntries.size then some verifiedEfs else none
          return (newEntries, nextApplied, revAcc + rev, true, nextEfs?, none)
        return (entries, nextApplied, revAcc + rev, false, some elabFiles, some idx)

      let mut deadImportsHandled := fuseDeadImportsIntoLocal
      if curEntries.size > 1 && anyProjectPass then
        let hasProjectPhaseFrom (ph : Nat) : Bool :=
          (ph <= 5 && (p.unusedInstances || p.unusedHypotheses || p.unusedArgs)) ||
          (ph <= 6 && p.inlineSingleUse) ||
          (ph <= 7 && p.deadFields) ||
          (ph <= 8 && p.deadDecls)
        let mut curPhase := 5
        while curPhase <= 8 && hasProjectPhaseFrom curPhase do
          let activeSP ← getActiveSearchPath
          let wantFastDeadImports := p.deadImports && importsDirty.any id
          let (newEntries, counts, revN, dirty, nextPhase?, initErrs) ←
            runProjectWorkerSubprocess cfg curPhase effectiveJobs wantFastDeadImports curEntries fileOpts activeSP iterOverlayDir
          if !initErrs.isEmpty then
            if iter == 0 then
              for idx in initErrs do
                if h : idx < curEntries.size then
                  hadInitialErrorsRef.modify (·.insert curEntries[idx].1)
            break
          totalReverted := totalReverted + revN
          if dirty then
            overlayDirtyRef.set true
          let isProjectStep := nextPhase?.isSome
          if !counts.isEmpty then
            changedInIter := true
            if isProjectStep then
              projectChangedInIter := true
            for (idx, cnt) in counts do
              if h : idx < curEntries.size then
                let fp := curEntries[idx].1
                let mut synEdits : Array TextEdit := #[]
                for _ in [:cnt] do
                  synEdits := synEdits.push {
                    startPos := ⟨0⟩, endPos := ⟨0⟩, replacement := "",
                    pass := if isProjectStep then "project" else "dead-imports",
                    description := "worker edit"
                  }
                allApplied := recordApplied fp synEdits allApplied
                if isProjectStep then
                  localDirty := localDirty.set! idx true
                  importsDirty := importsDirty.set! idx true
          curEntries := newEntries
          match nextPhase? with
          | some np => curPhase := np
          | none =>
            if p.deadImports then
              deadImportsHandled := true
              importsDirty := Array.replicate curEntries.size false
            break
      else
        -- Phase 5: Unused binders (`--unused-instances`, `--unused-hypotheses`, `--unused-args`)
        if p.unusedInstances || p.unusedHypotheses || p.unusedArgs then
          let (e', a', r', ch, fs', ix') ← runProjectPhase "unused-binders"
            (fun fs idx => Passes.unusedBinders cfg fs idx) curEntries allApplied totalReverted iterEfs? iterIdx?
          curEntries := e'; allApplied := a'; totalReverted := r'; changedInIter := changedInIter || ch
          if ch then
            projectChangedInIter := true
            localDirty := Array.replicate curEntries.size true
            importsDirty := Array.replicate curEntries.size true
          iterEfs? := fs'; iterIdx? := ix'

        -- Phase 6: Single-use inlining (`--inline-single-use`)
        if p.inlineSingleUse then
          let (e', a', r', ch, fs', ix') ← runProjectPhase "inline-single-use"
            (fun fs idx => pure (Passes.inlineSingleUse cfg fs idx)) curEntries allApplied totalReverted iterEfs? iterIdx?
          curEntries := e'; allApplied := a'; totalReverted := r'; changedInIter := changedInIter || ch
          if ch then
            projectChangedInIter := true
            localDirty := Array.replicate curEntries.size true
            importsDirty := Array.replicate curEntries.size true
          iterEfs? := fs'; iterIdx? := ix'

        -- Phase 7: Dead structure fields (`--dead-fields`)
        if p.deadFields then
          let (e', a', r', ch, fs', ix') ← runProjectPhase "dead-fields"
            (fun fs idx => pure (Passes.deadFields cfg fs idx)) curEntries allApplied totalReverted iterEfs? iterIdx?
          curEntries := e'; allApplied := a'; totalReverted := r'; changedInIter := changedInIter || ch
          if ch then
            projectChangedInIter := true
            localDirty := Array.replicate curEntries.size true
            importsDirty := Array.replicate curEntries.size true
          iterEfs? := fs'; iterIdx? := ix'

        -- Phase 8: Dead top-level declarations (`--dead-decls`)
        if p.deadDecls then
          let (e', a', r', ch, fs', ix') ← runProjectPhase "dead-decls"
            (fun fs idx => Id.run do
              let mut m : Std.HashMap System.FilePath (Array TextEdit) := {}
              for ef in fs do
                let es := Passes.deadDecls cfg fs idx ef
                if !es.isEmpty then m := m.insert ef.filePath es
              return pure m)
            curEntries allApplied totalReverted iterEfs? iterIdx?
          curEntries := e'; allApplied := a'; totalReverted := r'; changedInIter := changedInIter || ch
          if ch then
            projectChangedInIter := true
            localDirty := Array.replicate curEntries.size true
            importsDirty := Array.replicate curEntries.size true
          iterEfs? := fs'; iterIdx? := ix'

      -- Phase 9: Dead imports (`--dead-imports`), only on `importsDirty` files, reusing
      -- `iterEfs?` when available or running DAG-parallel `--internal-local` workers otherwise.
      if p.deadImports && !deadImportsHandled && importsDirty.any id then
        if curEntries.size > 1 && iterEfs?.isNone then
          let (nextEntries, nextApplied, nextRev, ch, _, _) ←
            runLocalPhaseParallel "00001" "dead-imports" iter curEntries importsDirty allApplied totalReverted
          curEntries := nextEntries
          allApplied := nextApplied
          totalReverted := nextRev
          changedInIter := changedInIter || ch
          importsDirty := Array.replicate curEntries.size false
        else
          let activeSP ← getActiveSearchPath
          Lean.searchPathRef.set activeSP
          let mut nextEntries : Array (System.FilePath × Name × String) := #[]
          let mut upstreamChanged := false
          try
            for i in [:curEntries.size] do
              let (fp, modName, content) := curEntries[i]!
              if !importsDirty[i]! then
                nextEntries := nextEntries.push (fp, modName, content)
                continue
              let opts := fileOpts.getD fp Options.empty
              let useSubprocess := curEntries.size > 1 && upstreamChanged
              if useSubprocess then
                let curSP ← getActiveSearchPath
                seedPackageOverlay iterOverlayDir curSP modName
                let stagePath := iterOverlayDir / moduleOleanRelPath modName
                let (newContent, appN, revN, ch, hadInitErr, _, stderrText) ←
                  runLocalWorkerSubprocess cfg "00001" fp modName content opts (some stagePath) (some curSP) s!"p9_{i}"
                if !stderrText.trimAscii.isEmpty then
                  IO.eprint stderrText
                if hadInitErr && iter == 0 then
                  hadInitialErrorsRef.modify (·.insert fp)
                totalReverted := totalReverted + revN
                if ch then
                  changedInIter := true
                  upstreamChanged := true
                  let mut synEdits : Array TextEdit := #[]
                  for _ in [:appN] do
                    synEdits := synEdits.push {
                      startPos := ⟨0⟩, endPos := ⟨0⟩, replacement := "",
                      pass := "dead-imports", description := "worker edit"
                    }
                  allApplied := recordApplied fp synEdits allApplied
                  overlayDirtyRef.set true
                  Lean.searchPathRef.set (iterOverlayDir :: baseSearchPath)
                  invalidateDownstream curEntries i
                nextEntries := nextEntries.push (fp, modName, newContent)
                continue
              let ef ←
                if !upstreamChanged then
                  match iterEfs? with
                  | some fs =>
                    if h : i < fs.size then pure fs[i]
                    else elaborateSource fp modName content opts
                  | none =>
                    let cachedEnvs ← cachedHeaderEnvRef.get
                    let cachedEnv? := if enableHeaderCache then cachedEnvs[fp]? else none
                    match cachedEnv? with
                    | some hEnv => elaborateSourceWithEnv fp modName content hEnv opts
                    | none => elaborateSource fp modName content opts
                else
                  elaborateSource fp modName content opts
              if ef.hasErrors then
                if iter == 0 then
                  hadInitialErrorsRef.modify (·.insert fp)
                nextEntries := nextEntries.push (fp, modName, content)
                continue
              let rawEdits := Passes.deadImports ef (allowShrink := !opts.getBool protectImportsKey)
              if rawEdits.isEmpty then
                nextEntries := nextEntries.push (fp, modName, content)
              else
                let (newContent, accepted, rev) ←
                  verifyAndFilterIndependentEdits cfg fp modName content rawEdits opts none
                totalReverted := totalReverted + rev
                if !accepted.isEmpty then
                  changedInIter := true
                  upstreamChanged := true
                  allApplied := recordApplied fp accepted allApplied
                  cachedHeaderEnvRef.modify (·.erase fp)
                  if cfg.verbose then
                    IO.eprintln s!"  [dead-imports] {fp}: applied {accepted.size} edit(s) (reverted {rev})"
                  if curEntries.size > 1 then
                    let curSP ← getActiveSearchPath
                    seedPackageOverlay iterOverlayDir curSP modName
                    let stagePath := iterOverlayDir / moduleOleanRelPath modName
                    let (ok, _) ← checkSourceSubprocess fp modName newContent opts (some stagePath) (some curSP) s!"p9s_{i}"
                    if ok then
                      overlayDirtyRef.set true
                      Lean.searchPathRef.set (iterOverlayDir :: baseSearchPath)
                      invalidateDownstream curEntries i
                  nextEntries := nextEntries.push (fp, modName, newContent)
                else
                  nextEntries := nextEntries.push (fp, modName, content)
          finally
            Lean.searchPathRef.set baseSearchPath
          curEntries := nextEntries
          importsDirty := Array.replicate curEntries.size false

      let anyLocalDirty := anyLocalPhase && localDirty.any id
      if !changedInIter || (!projectChangedInIter && !anyLocalDirty) then
        break
  finally
    Lean.searchPathRef.set baseSearchPath
    try IO.FS.removeDirAll iterOverlayDir catch _ => pure ()

  -- Assemble final results
  let hadInitialErrors ← hadInitialErrorsRef.get
  let mut results : Array FileResult := #[]
  let mut totalEdits := 0
  for (fp, modName, finalContent) in curEntries do
    let orig := originals.getD fp finalContent
    let es := allApplied.getD fp #[]
    totalEdits := totalEdits + es.size
    results := results.push {
      filePath := fp
      moduleName := modName
      originalContent := orig
      finalContent := finalContent
      appliedEdits := es
      hadInitialErrors := hadInitialErrors.contains fp
    }

  return {
    files := results
    iterations := iterations
    totalEdits := totalEdits
    totalReverted := totalReverted
  }

end LeanSimplify
