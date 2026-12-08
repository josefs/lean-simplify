import Lean
import LeanSimplify.Config
import LeanSimplify.Edit
import LeanSimplify.Frontend
import LeanSimplify.Analysis
import LeanSimplify.Passes.InlineSingleUse

/-!
# Local & Expression Simplification Passes

Implements the four intra-declaration mechanical passes:
1. `--dead-locals`:
   * Dead local `have` / `let` bindings in tactic blocks (whose `FVarId` has 0 usages)
   * Dead term-level `let x := e; body` and `have h := p; body`
   * Unused `simp` / `simp_all` arguments (from Lean's `UnusedSimpArgsInfo`)
   * Unused `classical` tactic statements
2. `--inline-local`:
   * Zeta-reduction of single-use local `let` / `have` bindings (both tactic and term mode)
3. `--drop-type-ascriptions`:
   * Dropping redundant `: T` annotations on `have h : T := rhs` / `let x : T := rhs`
     when `rhs` is a term (not `by ...`), and redundant `(e : T)` ascriptions
4. `--reduce-expr`:
   * Beta-reduction: `(fun x => body) arg`
   * Iota-reduction: `(a, b).1`, `(a, b).2`, `⟨a, b⟩.1`, `⟨a, b⟩.2`, `Prod.fst (a, b)`,
     `Prod.snd (a, b)`, `if true then a else b`, `if false then a else b`
   * Delta / trivial-wrapper reduction: `by exact e` -> `e`, `by rfl` -> `rfl`,
     `id e` -> `e`, eta-reduction `fun x => f x` -> `f`
-/

namespace LeanSimplify.Passes

open Lean Elab

/-! ## Helper: Match local `FVarId` definitions by syntax range -/

/-- Find the `Server.RefInfo` of a local `FVarId` whose definition syntax matches `identRange`. -/
private def findLocalRefByRange (fvarRefs : Std.HashMap String Server.RefInfo)
    (identRange : String.Pos.Raw × String.Pos.Raw) : Option (String × Server.RefInfo) := Id.run do
  for (fvId, rinfo) in fvarRefs do
    if let some defRef := rinfo.definition then
      if let some r := stxRange? defRef.stx then
        if r.1 == identRange.1 && r.2 == identRange.2 then
          return some (fvId, rinfo)
  return none

/-- Extract `(identStx?, typeSpecStx?, valStx?)` from a `letDecl` / `letIdDecl` syntax node.
    In Lean 4.37, both `have` and `let` (tactic and term mode) use `Term.letDecl` -> `Term.letIdDecl`:
    `(Term.letIdDecl (Term.letId `x) binders optTypeSpec ":=" val)` -/
private partial def inspectHaveOrLetDecl (declStx : Syntax) :
    Option Syntax × Option Syntax × Option Syntax :=
  let k := declStx.getKind
  if k == ``Lean.Parser.Term.letIdDecl then
    let letIdNode := declStx.getArg 0
    -- `Term.letId` wraps either an ident `` `x `` or `(hygieneInfo ...)` for anonymous `have := ...`
    let idStx? : Option Syntax :=
      if letIdNode.isIdent then some letIdNode
      else if letIdNode.getNumArgs >= 1 && (letIdNode.getArg 0).isIdent then
        some (letIdNode.getArg 0)
      else none
    let binders := declStx.getArg 1
    -- Only handle 0-binder `let x [: T] := v` / `have h [: T] := v` cleanly
    if !binders.getArgs.isEmpty then (idStx?, none, none)
    else
      let tyOpt := declStx.getArg 2
      let tyStx? := if tyOpt.isNone then none else some (tyOpt.getArg 0)
      let valStx? := if declStx.getNumArgs >= 5 then some (declStx.getArg 4) else none
      (idStx?, tyStx?, valStx?)
  else if declStx.getNumArgs == 1 then
    inspectHaveOrLetDecl (declStx.getArg 0)
  else
    (none, none, none)

/-! ## Pass 1: `--dead-locals` -/

private def canonicalStxRange? (n : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) :=
  (n.getRange? (canonicalOnly := true)).map fun r => (r.start, r.stop)

private partial def findSimpArgsRange (n : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) :=
  if n.getKind == ``Lean.Parser.Tactic.simpArgs then
    canonicalStxRange? n
  else if n.getKind == nullKind && n.getNumArgs == 3 &&
          (n.getArg 0).getAtomVal == "[" && (n.getArg 2).getAtomVal == "]" then
    match (n.getArg 0).getHeadInfo with
    | .original .. => canonicalStxRange? n
    | _ => none
  else n.getArgs.findSome? findSimpArgsRange

/-- Collect unused `simp` / `simp_all` argument edits using Lean's `UnusedSimpArgsInfo`. -/
private def deadSimpArgs (ef : ElaboratedFile) : Array TextEdit := Id.run do
  let collectMasks : StateM (Std.HashMap (Nat × Nat) (Syntax × Array Bool)) Unit := do
    for tree in ef.infoTrees do
      tree.visitM' (postNode := fun _ info _ => do
        if let .ofCustomInfo ci := info then
          if let some { mask } := ci.value.get? Tactic.UnusedSimpArgsInfo then
            -- Only inspect surface-written `simp`/`simp_all` calls, never macro-expanded ones
            -- (such as `simp_wf` from `termination_by`).
            if let some r := canonicalStxRange? ci.stx then
              let stx := ci.stx
              if stx.isOfKind ``Lean.Parser.Tactic.simp ||
                 stx.isOfKind ``Lean.Parser.Tactic.simpAll then
                let key := (r.1.byteIdx, r.2.byteIdx)
                modify fun masksMap =>
                  if let some (_, prevMask) := masksMap[key]? then
                    if prevMask.size == mask.size then
                      masksMap.insert key (stx, Array.zipWith (· || ·) prevMask mask)
                    else masksMap
                  else
                    masksMap.insert key (stx, mask))
  let (_, masksMap) := collectMasks.run {}

  let mut edits : Array TextEdit := #[]
  for (_key, (stx, mask)) in masksMap do
    -- Skip if all args are used
    if mask.all id then continue
    let simpArgs := Tactic.getSimpParams ⟨stx⟩
    if simpArgs.size != mask.size then continue
    -- Check if any unused arg has `←` (removing `←h` can change simp set by re-enabling `h`)
    let mut kept : Array String := #[]
    let mut removedCount := 0
    for i in [:mask.size] do
      let argStx := simpArgs[i]!
      let isInv := argStx.getKind == ``Lean.Parser.Tactic.simpLemma && !argStx[1].isNone
      if mask[i]! || isInv then
        if let some (asPos, aePos) := canonicalStxRange? argStx then
          kept := kept.push (String.Pos.Raw.extract ef.content asPos aePos)
      else
        removedCount := removedCount + 1
    if removedCount == 0 then continue
    -- Find the `[...]` bracket range (`Tactic.simpArgs`) inside the `simp`/`simp_all` node
    if let some (bs, be) := findSimpArgsRange stx then
      if kept.isEmpty then
        let (es, ee) := expandInlineSpace ef.content bs be
        edits := edits.push {
          startPos := es
          endPos := ee
          replacement := ""
          pass := "dead-locals"
          description := s!"remove all {removedCount} unused `simp` arguments"
        }
      else
        let newBracket := "[" ++ ", ".intercalate kept.toList ++ "]"
        edits := edits.push {
          startPos := bs
          endPos := be
          replacement := newBracket
          pass := "dead-locals"
          description := s!"remove {removedCount} unused `simp` argument(s)"
        }
  return edits

/-- Return true if a syntax subtree contains a context-scanning tactic (like `grind`,
    `omega`, `lia`, `simp_all`, `aesop`, `assumption`, `contradiction`, `decide`, `bv_decide`,
    `linarith`, `nlinarith`, `ring`, `norm_num`, `tauto`, `solve_by_elim`) that implicitly
    consumes local `have` hypotheses without recording `TermInfo` fvar usages. -/
private def isImplicitCtxTacticName (val : String) : Bool :=
  val == "grind" || val == "omega" || val == "lia" || val == "bv_omega" ||
  val == "simp_all" || val == "aesop" || val == "assumption" ||
  val == "contradiction" || val == "decide" || val == "bv_decide" ||
  val == "linarith" || val == "nlinarith" || val == "polyrith" ||
  val == "ring" || val == "norm_num" || val == "positivity" ||
  val == "gcongr" || val == "tauto" || val == "solve_by_elim"

private partial def hasImplicitCtxTactic (s : Syntax) : Bool :=
  match s with
  | .atom _ val => isImplicitCtxTacticName val
  | .ident _ _ val _ => isImplicitCtxTacticName val.toString
  | .node _ _ args => args.any hasImplicitCtxTactic
  | .missing => false

private partial def visitDeadLocals (content : String)
    (fvarRefs : Std.HashMap String Server.RefInfo)
    (skipImplicitHave : Bool) (s : Syntax) (acc : Array TextEdit) : Array TextEdit := Id.run do
  let k := s.getKind
  -- If entering a `by ...` tactic block, check whether it uses an implicit-context tactic
  if k == ``Lean.Parser.Term.byTactic then
    let skip := skipImplicitHave || hasImplicitCtxTactic s
    return s.getArgs.foldl (fun a c => visitDeadLocals content fvarRefs skip c a) acc

  -- Tactic-mode `have` / `let`: arg 0 = keyword, arg 1 = letConfig, arg 2 = letDecl
  if (k == ``Lean.Parser.Tactic.tacticHave__ || k == ``Lean.Parser.Tactic.tacticLet__) &&
     s.getNumArgs >= 3 then
    let isHave := k == ``Lean.Parser.Tactic.tacticHave__
    let declNode := s.getArg 2
    let (idStx?, _, _) := inspectHaveOrLetDecl declNode
    let isDead : Bool := Id.run do
      if isHave && skipImplicitHave then return false
      match idStx? with
      | some idStx =>
        if idStx.isIdent && idStx.getId.toString == "_" then return true
        match stxRange? idStx with
        | some r =>
          match findLocalRefByRange fvarRefs r with
          | some (_, rinfo) => return rinfo.usages.isEmpty
          | none => return false
        | none => return false
      | none =>
        -- Anonymous `have := ...`: check if an unused fvar was defined within this `have` span
        match stxRange? s with
        | some r =>
          for (_, rinfo) in fvarRefs do
            if rinfo.usages.isEmpty then
              if let some defRef := rinfo.definition then
                if let some dr := stxRange? defRef.stx then
                  if rangeContains r dr then
                    return true
          return false
        | none => return false
    if isDead then
      if let some (sPos, ePos) := stxRange? s then
        let (ls, le) := expandToFullLines content sPos ePos
        return acc.push {
          startPos := ls
          endPos := le
          replacement := ""
          pass := "dead-locals"
          description := s!"remove unused local `{if k == ``Lean.Parser.Tactic.tacticLet__ then "let" else "have"}` binding"
        }
    return s.getArgs.foldl (fun a c => visitDeadLocals content fvarRefs skipImplicitHave c a) acc

  -- Term-mode `let x := e; body` / `have h := p; body`:
  -- arg 0 = keyword, arg 1 = letConfig, arg 2 = letDecl, arg 3 = ";", arg 4 = body
  if (k == ``Lean.Parser.Term.let || k == ``Lean.Parser.Term.have) && s.getNumArgs >= 5 then
    let isHave := k == ``Lean.Parser.Term.have
    let declNode := s.getArg 2
    let bodyNode := s.getArg 4
    let (idStx?, _, _) := inspectHaveOrLetDecl declNode
    let isDead :=
      if isHave && (skipImplicitHave || hasImplicitCtxTactic bodyNode) then false
      else match idStx? with
      | some idStx =>
        if idStx.isIdent && idStx.getId.toString == "_" then true
        else match stxRange? idStx with
          | some r =>
            match findLocalRefByRange fvarRefs r with
            | some (_, rinfo) => rinfo.usages.isEmpty
            | none => false
          | none => false
      | none => false
    if isDead then
      if let (some (sPos, _), some (bsPos, _)) := (stxRange? s, stxRange? bodyNode) then
        return acc.push {
          startPos := sPos
          endPos := bsPos
          replacement := ""
          pass := "dead-locals"
          description := s!"remove unused term-level `{if k == ``Lean.Parser.Term.let then "let" else "have"}` binding"
        }
    return s.getArgs.foldl (fun a c => visitDeadLocals content fvarRefs skipImplicitHave c a) acc

  -- Tactic `classical` (`Tactic.classical "classical" tacticSeq`): delete only the `"classical"` token line
  -- and continue visiting the wrapped `tacticSeq`!
  if k == ``Lean.Parser.Tactic.classical && s.getNumArgs >= 2 then
    let kwTok := s.getArg 0
    let bodySeq := s.getArg 1
    let mut acc' := acc
    if let some (sPos, ePos) := stxRange? kwTok then
      let txt := (String.Pos.Raw.extract content sPos ePos).trimAscii.copy
      if txt == "classical" then
        let (ls, le) := expandToFullLines content sPos ePos
        acc' := acc'.push {
          startPos := ls
          endPos := le
          replacement := ""
          pass := "dead-locals"
          description := "remove potentially unused `classical` tactic"
        }
    return visitDeadLocals content fvarRefs skipImplicitHave bodySeq acc'

  return s.getArgs.foldl (fun a c => visitDeadLocals content fvarRefs skipImplicitHave c a) acc

/-- Collect dead local `have`/`let` bindings (tactic & term mode) and unused `classical` lines. -/
def deadLocals (ef : ElaboratedFile) : Array TextEdit := Id.run do
  let fvarRefs := localFVarRefs ef
  let mut edits := deadSimpArgs ef
  for cmd in ef.commands do
    edits := visitDeadLocals ef.content fvarRefs false cmd edits
  return edits

/-! ## Pass 2: `--inline-local` (Zeta-reduction of single-use local `have`/`let`) -/

private def isProofCommand (cmd : Syntax) : Bool := Id.run do
  if cmd.getKind == ``Lean.Parser.Command.declaration && cmd.getNumArgs >= 2 then
    let body := cmd.getArg 1
    let bk := body.getKind
    return bk == ``Lean.Parser.Command.theorem || bk == ``Lean.Parser.Command.example
  return false

/-- Without `--aggressive`, only inline right-hand sides up to this many characters, so that
    named intermediate facts with long proofs are kept for readability. -/
def maxConservativeInlineLen : Nat := 50

private partial def visitInlineLocal (aggressive : Bool) (content : String)
    (fvarRefs : Std.HashMap String Server.RefInfo)
    (inProof : Bool) (s : Syntax) (acc : Array TextEdit) : Array TextEdit := Id.run do
  let k := s.getKind
  let isTacticBinding := (k == ``Lean.Parser.Tactic.tacticHave__ || k == ``Lean.Parser.Tactic.tacticLet__) && s.getNumArgs >= 3
  let isTermBinding := (k == ``Lean.Parser.Term.let || k == ``Lean.Parser.Term.have) && s.getNumArgs >= 5
  let isHaveBinding := k == ``Lean.Parser.Tactic.tacticHave__ || k == ``Lean.Parser.Term.have

  if isTacticBinding || isTermBinding then
    let declNode := s.getArg 2
    let (idStx?, tyOptStx?, valStx?) := inspectHaveOrLetDecl declNode
    -- Inside a non-proof (`def`/`instance`/`abbrev`), do not zeta-reduce a typed `have`:
    -- dropping its explicit type can change the unfolded kernel proof-term type seen by
    -- downstream modules (e.g., `size - 1 < size` vs `size.pred < size`).
    let skipTypedHaveInDef := !inProof && isHaveBinding && tyOptStx?.isSome
    if !skipTypedHaveInDef then
      if let (some idStx, some valStx) := (idStx?, valStx?) then
        if let (some idRange, some valRange) := (stxRange? idStx, stxRange? valStx) then
          if let some (_, rinfo) := findLocalRefByRange fvarRefs idRange then
            if hU : rinfo.usages.size == 1 then
              let rhsRaw := (String.Pos.Raw.extract content valRange.1 valRange.2).trimAscii.copy
              let isByBlock := valStx.getKind == ``Lean.Parser.Term.byTactic ||
                               rhsRaw.startsWith "by " || rhsRaw.startsWith "by\n"
              let shortEnough := aggressive || rhsRaw.length ≤ maxConservativeInlineLen
              if !isByBlock && !rhsRaw.contains '\n' && !rhsRaw.isEmpty && shortEnough then
                let u := rinfo.usages[0]'(by have := beq_iff_eq.mp hU; omega)
                if let some uRange := stxRange? u.stx then
                  let afterVal := uRange.1.byteIdx >= valRange.2.byteIdx
                  let isDot := uRange.1.byteIdx > 0 &&
                    byteAt content (uRange.1.byteIdx - 1) == '.'.toNat.toUInt8
                  if afterVal && !isDot then
                    let repl := wrapParensIfNeeded rhsRaw
                    if isTacticBinding then
                      if let some (sPos, ePos) := stxRange? s then
                        let (ls, le) := expandToFullLines content sPos ePos
                        let acc := acc.push {
                          startPos := ls
                          endPos := le
                          replacement := ""
                          pass := "inline-local"
                          description := s!"zeta-reduce single-use local `{idStx.getId}`"
                        }
                        return acc.push {
                          startPos := uRange.1
                          endPos := uRange.2
                          replacement := repl
                          pass := "inline-local"
                          description := s!"inline single-use local `{idStx.getId}`"
                        }
                    else if isTermBinding then
                      let bodyNode := s.getArg 4
                      if let (some (sPos, _), some (bsPos, _)) := (stxRange? s, stxRange? bodyNode) then
                        let acc := acc.push {
                          startPos := sPos
                          endPos := bsPos
                          replacement := ""
                          pass := "inline-local"
                          description := s!"zeta-reduce single-use term `{idStx.getId}`"
                        }
                        let acc := acc.push {
                          startPos := uRange.1
                          endPos := uRange.2
                          replacement := repl
                          pass := "inline-local"
                          description := s!"inline single-use term `{idStx.getId}`"
                        }
                        return visitInlineLocal aggressive content fvarRefs inProof bodyNode acc
  return s.getArgs.foldl (fun a c => visitInlineLocal aggressive content fvarRefs inProof c a) acc

def inlineLocal (aggressive : Bool) (ef : ElaboratedFile) : Array TextEdit := Id.run do
  let fvarRefs := localFVarRefs ef
  let mut edits : Array TextEdit := #[]
  for cmd in ef.commands do
    edits := visitInlineLocal aggressive ef.content fvarRefs (isProofCommand cmd) cmd edits
  return edits

/-! ## Pass 3: `--drop-type-ascriptions` -/

/-- Elaborated expressions recorded in the info trees, keyed by the syntax range they elaborate. -/
private def termExprsByRange (ef : ElaboratedFile) : Std.HashMap (Nat × Nat) (Array Expr) := Id.run do
  let collect : StateM (Std.HashMap (Nat × Nat) (Array Expr)) Unit := do
    for tree in ef.infoTrees do
      tree.visitM' (postNode := fun _ info _ => do
        if let .ofTermInfo ti := info then
          if let some (s, e) := stxRange? ti.stx then
            modify fun m => m.insert (s.byteIdx, e.byteIdx) ((m.getD (s.byteIdx, e.byteIdx) #[]).push ti.expr))
  let (_, m) := collect.run {}
  return m

/-- Whether dropping the ascription `(inner : T)` (elaborated to `ascExprs`) is plausibly
    type-preserving: no coercion was inserted (the inner term elaborated to the very same
    expression), and the inner term's type does not come from the expected type (numerals,
    `∅`, anonymous constructors, arithmetic notation and similar are excluded). -/
private partial def ascriptionDroppable (exprs : Std.HashMap (Nat × Nat) (Array Expr))
    (inner : Syntax) (ascExprs : Array Expr) : Bool := Id.run do
  let some (s, e) := stxRange? inner | return false
  let innerExprs := exprs.getD (s.byteIdx, e.byteIdx) #[]
  unless innerExprs.any (fun ie => ascExprs.any (· == ie)) do return false
  let rec shapeOk (stx : Syntax) : Bool :=
    if stx.isIdent then
      innerExprs.any fun ie => ie.isFVar || ie.isConst
    else if stx.isOfKind ``Lean.Parser.Term.paren then
      shapeOk (stx.getArg 1)
    else if stx.isOfKind ``Lean.Parser.Term.app then
      (stx.getArg 0).isIdent
    else
      stx.isOfKind ``Lean.Parser.Term.proj
  return shapeOk inner

private partial def visitDropTypeAscriptions (content : String) (allowLetIdDecl : Bool)
    (exprs : Std.HashMap (Nat × Nat) (Array Expr))
    (s : Syntax) (acc : Array TextEdit) : Array TextEdit := Id.run do
  let k := s.getKind
  if allowLetIdDecl && k == ``Lean.Parser.Term.letIdDecl then
    let (_, tyStx?, valStx?) := inspectHaveOrLetDecl s
    if let (some tyStx, some valStx) := (tyStx?, valStx?) then
      if let (some (ts, te), some (vs, ve)) := (stxRange? tyStx, stxRange? valStx) then
        let valRaw := (String.Pos.Raw.extract content vs ve).trimAscii.copy
        let isByBlock := valStx.getKind == ``Lean.Parser.Term.byTactic ||
                         valRaw.startsWith "by " || valRaw.startsWith "by\n"
        if !isByBlock then
          let (es, ee) := expandInlineSpace content ts te
          let acc := acc.push {
            startPos := es
            endPos := ee
            replacement := ""
            pass := "drop-type-ascriptions"
            description := s!"drop type ascription `{String.Pos.Raw.extract content ts te}`"
          }
          return visitDropTypeAscriptions content allowLetIdDecl exprs valStx acc
    return s.getArgs.foldl (fun a c => visitDropTypeAscriptions content allowLetIdDecl exprs c a) acc

  if k == ``Lean.Parser.Term.typeAscription then
    if s.getNumArgs >= 4 then
      let innerTerm := s.getArg 1
      if let (some (sPos, ePos), some (isPos, iePos)) := (stxRange? s, stxRange? innerTerm) then
        let innerText := (String.Pos.Raw.extract content isPos iePos).trimAscii.copy
        let ascExprs := exprs.getD (sPos.byteIdx, ePos.byteIdx) #[]
        if !innerText.isEmpty && !innerText.startsWith "by " && !innerText.startsWith "by\n" &&
            ascriptionDroppable exprs innerTerm ascExprs then
          let repl := wrapParensIfNeeded innerText
          return acc.push {
            startPos := sPos
            endPos := ePos
            replacement := repl
            pass := "drop-type-ascriptions"
            description := s!"drop type ascription on `{innerText}`"
          }

  return s.getArgs.foldl (fun a c => visitDropTypeAscriptions content allowLetIdDecl exprs c a) acc

/-- Binding annotations (`have h : T := e`) are only dropped with `aggressive`, since they
    document intermediate facts. -/
def dropTypeAscriptions (aggressive : Bool) (ef : ElaboratedFile) : Array TextEdit := Id.run do
  let exprs := termExprsByRange ef
  let mut edits : Array TextEdit := #[]
  for cmd in ef.commands do
    edits := visitDropTypeAscriptions ef.content (aggressive && isProofCommand cmd) exprs cmd edits
  return edits

/-! ## Pass 4: `--reduce-expr` (Beta, Iota, Eta, Delta/Wrapper Reduction) -/

/-- Check if `s` is a single-binder lambda `fun x => body` or `fun (x : T) => body`, returning
    `(paramName, bodyStx)`. -/
private def matchSimpleFun (s : Syntax) : Option (String × Syntax) := Id.run do
  -- Unwrap parenthesized expression `(fun ...)`
  let inner :=
    if s.getKind == ``Lean.Parser.Term.paren && s.getNumArgs >= 2 then s.getArg 1
    else s
  if inner.getKind != ``Lean.Parser.Term.fun then return none
  -- Term.fun: "fun" basicFun
  if inner.getNumArgs < 2 then return none
  let bodyPart := inner.getArg 1
  if bodyPart.getKind != ``Lean.Parser.Term.basicFun then return none
  -- basicFun: many1(funBinder) optType "=>" term
  if bodyPart.getNumArgs < 4 then return none
  let binders := (bodyPart.getArg 0).getArgs
  if binders.size != 1 then return none
  let b := binders[0]!
  let paramName? : Option String :=
    if b.isIdent then some b.getId.toString
    else if b.getKind == ``Lean.Parser.Term.explicitBinder then
      let idents := (b.getArg 1).getArgs
      if idents.size == 1 && idents[0]!.isIdent then some idents[0]!.getId.toString else none
    else none
  let some pname := paramName? | return none
  if pname == "_" then return none
  return some (pname, bodyPart.getArg 3)

/-- Match a 2-tuple literal `(a, b)` or anonymous constructor `⟨a, b⟩`, returning `(aStx, bStx)`. -/
private def matchPairLiteral (s : Syntax) : Option (Syntax × Syntax) := Id.run do
  if s.getKind == ``Lean.Parser.Term.anonymousCtor && s.getNumArgs >= 3 then
    let elems := (s.getArg 1).getSepArgs
    if elems.size == 2 then
      return some (elems[0]!, elems[1]!)
  -- In Lean 4.37, `(a, b)` is `(Term.tuple hygienicLParen [a, ",", [b]] ")")`
  if s.getKind == ``Lean.Parser.Term.tuple && s.getNumArgs >= 3 then
    let inner := s.getArg 1
    if inner.getKind == `null && inner.getNumArgs == 3 then
      let first := inner.getArg 0
      let rest := inner.getArg 2
      if rest.getKind == `null && rest.getNumArgs == 1 then
        return some (first, rest.getArg 0)
  return none

private partial def visitReduceExpr (content : String) (s : Syntax) (acc : Array TextEdit) :
    Array TextEdit := Id.run do
  let k := s.getKind

  -- 1. Trivial tactic wrappers: `by exact e` -> `e`, `by rfl` -> `rfl`
  if k == ``Lean.Parser.Term.byTactic then
    if s.getNumArgs >= 2 then
      let tacSeq := s.getArg 1
      let tacs : Array Syntax :=
        if tacSeq.getNumArgs >= 1 then
          let inner := tacSeq.getArg 0
          if inner.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then
            (inner.getArg 0).getSepArgs
          else if inner.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then
            (inner.getArg 1).getSepArgs
          else #[]
        else #[]
      if tacs.size == 1 then
        let t := tacs[0]!
        let tk := t.getKind
        if tk == ``Lean.Parser.Tactic.exact && t.getNumArgs >= 2 then
          let termArg := t.getArg 1
          if let (some (sPos, ePos), some (ts, te)) := (stxRange? s, stxRange? termArg) then
            let innerTxt := (String.Pos.Raw.extract content ts te).trimAscii.copy
            if !innerTxt.isEmpty then
              let needsParens :=
                if sPos.byteIdx >= 2 then
                  let before := (String.Pos.Raw.extract content ⟨0⟩ sPos).trimAsciiEnd.copy
                  !(before.endsWith ":=" || before.endsWith "=>" || before.endsWith "(" ||
                    before.endsWith "," || before.endsWith "[")
                else false
              let repl := if needsParens then wrapParensIfNeeded innerTxt else innerTxt
              -- Keep a line break between `by` and `exact` (`:= by⏎  exact e` → `:=⏎  e`) so
              -- that collapsing the wrapper does not produce overlong lines.
              let (sPos, repl) := Id.run do
                if needsParens then return (sPos, repl)
                let some byEnd := (s.getArg 0).getTailPos? | return (sPos, repl)
                let some exStart := t.getPos? | return (sPos, repl)
                let gap := String.Pos.Raw.extract content byEnd exStart
                let lines := gap.splitOn "\n"
                if lines.length < 2 then return (sPos, repl)
                let mut b := sPos.byteIdx
                while b > 0 && byteAt content (b - 1) == ' '.toNat.toUInt8 do b := b - 1
                return (⟨b⟩, "\n" ++ lines.getLast! ++ repl)
              return acc.push {
                startPos := sPos
                endPos := ePos
                replacement := repl
                pass := "reduce-expr"
                description := "reduce `by exact e` to `e`"
              }
        else if tk == ``Lean.Parser.Tactic.tacticRfl then
          if let some (sPos, ePos) := stxRange? s then
            return acc.push {
              startPos := sPos
              endPos := ePos
              replacement := "rfl"
              pass := "reduce-expr"
              description := "reduce `by rfl` to `rfl`"
            }

  -- 2. Beta reduction, delta `id e`, iota `Prod.fst`/`Prod.snd`
  if k == ``Lean.Parser.Term.app && s.getNumArgs >= 2 then
    let fn := s.getArg 0
    let args := (s.getArg 1).getArgs
    if args.size == 1 then
      if let some (pname, bodyStx) := matchSimpleFun fn then
        if let (some (sPos, ePos), some (bs, be), some (asPos, aePos)) :=
            (stxRange? s, stxRange? bodyStx, stxRange? args[0]!) then
          let bodyTxt := (String.Pos.Raw.extract content bs be).trimAscii.copy
          let argTxt := (String.Pos.Raw.extract content asPos aePos).trimAscii.copy
          let substMap := ({} : Std.HashMap String String).insert pname (wrapParensIfNeeded argTxt)
          let reduced := substIdentifiers bodyTxt substMap
          return acc.push {
            startPos := sPos
            endPos := ePos
            replacement := wrapParensIfNeeded reduced
            pass := "reduce-expr"
            description := s!"beta-reduce `(fun {pname} => ...) {argTxt}`"
          }
      if fn.isIdent && fn.getId == `id then
        if let (some (sPos, ePos), some (asPos, aePos)) := (stxRange? s, stxRange? args[0]!) then
          let argTxt := (String.Pos.Raw.extract content asPos aePos).trimAscii.copy
          return acc.push {
            startPos := sPos
            endPos := ePos
            replacement := wrapParensIfNeeded argTxt
            pass := "reduce-expr"
            description := s!"reduce `id {argTxt}` to `{argTxt}`"
          }
      if fn.isIdent && (fn.getId == `Prod.fst || fn.getId == `Prod.snd) then
        if let some (aStx, bStx) := matchPairLiteral args[0]! then
          let target := if fn.getId == `Prod.fst then aStx else bStx
          if let (some (sPos, ePos), some (ts, te)) := (stxRange? s, stxRange? target) then
            let tTxt := (String.Pos.Raw.extract content ts te).trimAscii.copy
            return acc.push {
              startPos := sPos
              endPos := ePos
              replacement := wrapParensIfNeeded tTxt
              pass := "reduce-expr"
              description := s!"iota-reduce `{fn.getId}` on pair literal"
            }

  -- 3. Iota reduction on numeric projection
  if k == ``Lean.Parser.Term.proj && s.getNumArgs >= 3 then
    let base := s.getArg 0
    let fieldStx := s.getArg 2
    let fieldTxt := fieldStx.reprint.getD "" |>.trimAscii.copy
    if fieldTxt == "1" || fieldTxt == "2" then
      if let some (aStx, bStx) := matchPairLiteral base then
        let target := if fieldTxt == "1" then aStx else bStx
        if let (some (sPos, ePos), some (ts, te)) := (stxRange? s, stxRange? target) then
          let tTxt := (String.Pos.Raw.extract content ts te).trimAscii.copy
          return acc.push {
            startPos := sPos
            endPos := ePos
            replacement := wrapParensIfNeeded tTxt
            pass := "reduce-expr"
            description := s!"iota-reduce `.{fieldTxt}` projection on pair"
          }

  -- 4. Iota reduction on `if true then a else b` / `if false then a else b`
  if k == `termIfThenElse && s.getNumArgs >= 6 then
    let cond := s.getArg 1
    let thenBr := s.getArg 3
    let elseBr := s.getArg 5
    if cond.isIdent && (cond.getId == `true || cond.getId == `false ||
                        cond.getId == `True || cond.getId == `False) then
      let isTrue := cond.getId == `true || cond.getId == `True
      let chosen := if isTrue then thenBr else elseBr
      if let (some (sPos, ePos), some (cs, ce)) := (stxRange? s, stxRange? chosen) then
        let cTxt := (String.Pos.Raw.extract content cs ce).trimAscii.copy
        return acc.push {
          startPos := sPos
          endPos := ePos
          replacement := wrapParensIfNeeded cTxt
          pass := "reduce-expr"
          description := s!"iota-reduce `if {cond.getId} then ... else ...`"
        }

  -- 5. Eta reduction: `fun x => f x` -> `f`
  if k == ``Lean.Parser.Term.fun then
    if let some (pname, bodyStx) := matchSimpleFun s then
      if bodyStx.getKind == ``Lean.Parser.Term.app && bodyStx.getNumArgs >= 2 then
        let fn := bodyStx.getArg 0
        let args := (bodyStx.getArg 1).getArgs
        if args.size >= 1 then
          let lastArg := args.back!
          if lastArg.isIdent && lastArg.getId.toString == pname then
            if let (some (sPos, ePos), some (fs, _), some (ls, _)) :=
                (stxRange? s, stxRange? fn, stxRange? lastArg) then
              let prefixTxt := (String.Pos.Raw.extract content fs ls).trimAscii.copy
              let sentinel := "__LEANSIMPLIFY_ETA_CHECK__"
              let substMap := ({} : Std.HashMap String String).insert pname sentinel
              let checked := substIdentifiers prefixTxt substMap
              if checked == prefixTxt && !prefixTxt.isEmpty then
                return acc.push {
                  startPos := sPos
                  endPos := ePos
                  replacement := wrapParensIfNeeded prefixTxt
                  pass := "reduce-expr"
                  description := s!"eta-reduce `fun {pname} => {prefixTxt} {pname}`"
                }

  return s.getArgs.foldl (fun a c => visitReduceExpr content c a) acc

/-- Run expression-level reductions (`--reduce-expr`): beta, iota, eta, trivial tactic wrappers. -/
def reduceExpr (ef : ElaboratedFile) : Array TextEdit := Id.run do
  let mut edits : Array TextEdit := #[]
  for cmd in ef.commands do
    edits := visitReduceExpr ef.content cmd edits
  return edits

/-! ## Cosmetic polishing of local edits -/

/-- Mathlib's line-length limit; edits may not push a line past it. -/
def maxLineLength : Nat := 100

private def isWsByte (b : UInt8) : Bool := b == ' '.toNat.toUInt8 || b == '\t'.toNat.toUInt8

private def lineStartIdx (bytes : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := min i bytes.size
  while j > 0 && bytes[j - 1]! != '\n'.toNat.toUInt8 do j := j - 1
  return j

private def lineEndIdx (bytes : ByteArray) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j < bytes.size && bytes[j]! != '\n'.toNat.toUInt8 do j := j + 1
  return j

private def prevNonWs (bytes : ByteArray) (i : Nat) : UInt8 := Id.run do
  let mut j := min i bytes.size
  while j > 0 do
    let b := bytes[j - 1]!
    if !(isWsByte b || b == '\n'.toNat.toUInt8) then return b
    j := j - 1
  return 0

private def nextNonWs (bytes : ByteArray) (i : Nat) : UInt8 := Id.run do
  let mut j := i
  while j < bytes.size do
    let b := bytes[j]!
    if !(isWsByte b || b == '\n'.toNat.toUInt8) then return b
    j := j + 1
  return 0

private def isBareIdent (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "." && s.all fun c => isIdRest c || c == '.'

/-- `f a.b (c d) _` — an application of atoms with no operators or binders at top level. -/
private def isPlainApp (s : String) : Bool := Id.run do
  let mut depth : Int := 0
  let mut word := ""
  for c in (s ++ " ").toList do
    if c == '(' || c == '[' || c == '{' || c == '⟨' then depth := depth + 1
    else if c == ')' || c == ']' || c == '}' || c == '⟩' then depth := depth - 1
    else if depth == 0 then
      if isIdRest c || c == '.' || c == '@' then word := word.push c
      else if c == ' ' then
        if ["fun", "by", "if", "match", "let", "have", "show", "do", "then", "else"].contains word then
          return false
        word := ""
      else return false
  return depth == 0

private def isOpenDelim (b : UInt8) : Bool :=
  b == '('.toNat.toUInt8 || b == '['.toNat.toUInt8 || b == ','.toNat.toUInt8

private def isCloseDelim (b : UInt8) : Bool :=
  b == ')'.toNat.toUInt8 || b == ']'.toNat.toUInt8 || b == ','.toNat.toUInt8

/-- Cosmetic clean-up of a local edit, so accepted edits read like hand-written code:
    * drop parentheses the edit added when its context is already delimited (`[e, (f x)]`);
    * turn `f (x)` into `f x` when the replacement is a bare identifier filling a parenthesis;
    * when deleting a tactic that follows a `·` bullet, pull the next tactic onto the bullet line;
    * reject edits that push a line past `maxLineLength` characters. -/
def polishEdit (content : String) (e : TextEdit) : Option TextEdit := Id.run do
  let bytes := content.toUTF8
  let mut s := min e.startPos.byteIdx bytes.size
  let mut t := min e.endPos.byteIdx bytes.size
  let mut repl := e.replacement
  -- Split `repl` into leading layout (e.g. `"\n  "` from the `by exact` rewrite) and the term.
  let lead := (repl.takeWhile fun c => c == ' ' || c == '\n').copy
  let core := String.Pos.Raw.extract repl ⟨lead.utf8ByteSize⟩ ⟨repl.utf8ByteSize⟩
  if core.startsWith "(" && core.endsWith ")" && isAtomicText core then
    let inner := String.Pos.Raw.extract core ⟨1⟩ ⟨core.utf8ByteSize - 1⟩
    let ls := lineStartIdx bytes s
    let linePrefix := (String.Pos.Raw.extract content ⟨ls⟩ ⟨s⟩ ++ lead).splitOn "\n" |>.getLast!
    let pre := linePrefix.trimAscii.copy
    let restOfLine := String.Pos.Raw.extract content ⟨t⟩ ⟨lineEndIdx bytes t⟩
    let indentOf (l : String) := (l.takeWhile (· == ' ')).copy.length
    let nextIndent := Id.run do
      let mut j := lineEndIdx bytes t
      while j < bytes.size do
        let le := lineEndIdx bytes (j + 1)
        let l := String.Pos.Raw.extract content ⟨j + 1⟩ ⟨le⟩
        if !l.trimAscii.isEmpty then return indentOf l
        j := le
      return 0
    let termEnds := restOfLine.trimAscii.isEmpty && nextIndent ≤ indentOf linePrefix
    let delimited := isOpenDelim (prevNonWs bytes s) && isCloseDelim (nextNonWs bytes t)
    let wholeTerm := termEnds && isPlainApp inner &&
      (pre.isEmpty || pre == "·" || pre.endsWith ":=" || pre == "exact" || pre.endsWith " exact")
    if delimited || wholeTerm then
      repl := lead ++ inner
  if isBareIdent repl && s > 1 && t + 1 < bytes.size &&
      bytes[s - 1]! == '('.toNat.toUInt8 && bytes[t]! == ')'.toNat.toUInt8 then
    let before := bytes[s - 2]!
    let after := bytes[t + 1]!
    if (isWsByte before || isOpenDelim before) &&
        (isWsByte after || after == '\n'.toNat.toUInt8 || isCloseDelim after) then
      s := s - 1
      t := t + 1
  if repl.isEmpty then
    let ls := lineStartIdx bytes s
    let le := lineEndIdx bytes t
    let pre := String.Pos.Raw.extract content ⟨ls⟩ ⟨s⟩
    let post := String.Pos.Raw.extract content ⟨t⟩ ⟨le⟩
    if pre.trimAscii.copy == "·" && post.trimAscii.copy.isEmpty && le < bytes.size then
      let mut j := le + 1
      while j < bytes.size && isWsByte bytes[j]! do j := j + 1
      if j < bytes.size && bytes[j]! != '\n'.toNat.toUInt8 &&
          (String.Pos.Raw.extract content ⟨le + 1⟩ ⟨j⟩).length == pre.length then
        t := j
  if !repl.contains '\n' then
    let ls := lineStartIdx bytes s
    let le := lineEndIdx bytes t
    let newLine := String.Pos.Raw.extract content ⟨ls⟩ ⟨s⟩ ++ repl ++
      String.Pos.Raw.extract content ⟨t⟩ ⟨le⟩
    let oldMax := ((String.Pos.Raw.extract content ⟨ls⟩ ⟨le⟩).splitOn "\n").foldl
      (fun m l => max m l.length) 0
    if newLine.length > maxLineLength && newLine.length > oldMax then return none
  return some { e with startPos := ⟨s⟩, endPos := ⟨t⟩, replacement := repl }

/-- `polishEdit` over a pass's edits; for paired passes, a pair is kept only if both halves are. -/
def polishEdits (content : String) (edits : Array TextEdit) (paired : Bool) : Array TextEdit := Id.run do
  if !paired then return edits.filterMap (polishEdit content)
  let mut out := #[]
  let mut i := 0
  while i + 1 < edits.size do
    if let (some a, some b) := (polishEdit content edits[i]!, polishEdit content edits[i + 1]!) then
      out := (out.push a).push b
    i := i + 2
  return out

end LeanSimplify.Passes
