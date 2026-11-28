import LeanSimplify

open LeanSimplify

unsafe def main (args : List String) : IO UInt32 := do
  Lean.enableInitializersExecution
  match args with
  | "--internal-check" :: rest =>
    return ← runInternalCheck rest
  | "--internal-local" :: rest =>
    return ← runInternalLocal rest
  | "--internal-project" :: rest =>
    return ← runInternalProject rest
  | _ => pure ()
  match parseArgs args with
  | .error msg =>
    IO.eprintln s!"error: {msg}"
    IO.eprintln "Run `lean-simplify --help` for usage."
    return 1
  | .ok cfg =>
    if cfg.showHelp then
      IO.println formatHelp
      return 0
    if cfg.listPasses then
      IO.println formatPassList
      return 0
    if !cfg.passes.anyEnabled then
      IO.eprintln "warning: all simplification passes are disabled; nothing to do."
      return 0
    try
      let summary ← runSimplifier cfg
      let mut anyModified := false
      for fr in summary.files do
        if fr.hadInitialErrors then
          IO.eprintln s!"warning: {fr.filePath} had elaboration errors before simplification; skipped."
          continue
        let changed := fr.originalContent != fr.finalContent
        if changed then
          anyModified := true
          if cfg.inPlace then
            IO.FS.writeFile fr.filePath fr.finalContent
            IO.println s!"simplified {fr.filePath} ({fr.appliedEdits.size} edit(s))"
          else if cfg.showDiff then
            IO.print (renderUnifiedDiff fr.filePath.toString fr.originalContent fr.finalContent)
          else if summary.files.size == 1 then
            IO.print fr.finalContent
          else
            IO.println s!"--- {fr.filePath} ({fr.appliedEdits.size} edit(s)) ---"
            IO.print (renderUnifiedDiff fr.filePath.toString fr.originalContent fr.finalContent)
        else if !cfg.inPlace && !cfg.showDiff && summary.files.size == 1 then
          IO.print fr.finalContent

      if cfg.verbose || cfg.inPlace then
        if !anyModified then
          IO.eprintln s!"No simplifications applied ({summary.files.size} file(s), {summary.iterations} iteration(s))."
        else
          IO.eprintln s!"Done: {summary.totalEdits} edit(s) applied in {summary.iterations} iteration(s) ({summary.totalReverted} reverted by verification)."
      return 0
    catch e =>
      IO.eprintln s!"error: {e}"
      return 1
