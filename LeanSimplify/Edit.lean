import Lean

namespace LeanSimplify

/-- A byte-offset text edit on a Lean source file. -/
structure TextEdit where
  startPos    : String.Pos.Raw
  endPos      : String.Pos.Raw
  replacement : String
  pass        : String
  description : String
  deriving Repr, Inhabited

/-- Safe UTF-8 byte lookup at a raw byte offset (`0` if out of bounds). -/
def byteAt (s : String) (idx : Nat) : UInt8 :=
  let bytes := s.toUTF8
  if h : idx < bytes.size then bytes[idx] else 0

/-- Extract the UTF-8 byte slice `[startPos, endPos)` from `s`. -/
def sliceRaw (s : String) (startPos endPos : String.Pos.Raw) : String :=
  String.Pos.Raw.extract s startPos endPos

/-- Expand `[startPos, endPos)` to cover the full line(s) if only whitespace surrounds it on the
first and last lines, including the trailing newline (so deleting a line doesn't leave a blank hole). -/
def expandToFullLines (s : String) (startPos endPos : String.Pos.Raw) :
    String.Pos.Raw × String.Pos.Raw := Id.run do
  let bytes := s.toUTF8
  let len := bytes.size
  let mut b := min startPos.byteIdx len
  let mut e := min endPos.byteIdx len

  -- Scan left to beginning of line; only expand if only spaces/tabs precede startPos
  let mut lineStart := b
  while lineStart > 0 && bytes[lineStart - 1]! != '\n'.toNat.toUInt8 do
    lineStart := lineStart - 1
  let mut onlyWsBefore := true
  for i in [lineStart:b] do
    let ch := bytes[i]!
    if ch != ' '.toNat.toUInt8 && ch != '\t'.toNat.toUInt8 then
      onlyWsBefore := false
      break

  -- Scan right to end of line; only expand if only spaces/tabs/CR follow endPos
  let mut lineEnd := e
  while lineEnd < len && bytes[lineEnd]! != '\n'.toNat.toUInt8 do
    lineEnd := lineEnd + 1
  let mut onlyWsAfter := true
  for i in [e:lineEnd] do
    let ch := bytes[i]!
    if ch != ' '.toNat.toUInt8 && ch != '\t'.toNat.toUInt8 && ch != '\r'.toNat.toUInt8 then
      onlyWsAfter := false
      break

  if onlyWsBefore && onlyWsAfter then
    let finalEnd := if lineEnd < len && bytes[lineEnd]! == '\n'.toNat.toUInt8 then lineEnd + 1 else lineEnd
    return (⟨lineStart⟩, ⟨finalEnd⟩)
  else
    return (startPos, endPos)

/-- Expand `[startPos, endPos)` to consume one adjacent space (preferring trailing space, else leading)
when deleting an inline token like a binder or argument. -/
def expandInlineSpace (s : String) (startPos endPos : String.Pos.Raw) :
    String.Pos.Raw × String.Pos.Raw := Id.run do
  let bytes := s.toUTF8
  let len := bytes.size
  let b := min startPos.byteIdx len
  let e := min endPos.byteIdx len
  if e < len && bytes[e]! == ' '.toNat.toUInt8 then
    return (⟨b⟩, ⟨e + 1⟩)
  else if b > 0 && bytes[b - 1]! == ' '.toNat.toUInt8 then
    -- Don't eat indentation at the start of a line
    let mut i := b - 1
    let mut hasNonWsBefore := false
    while i > 0 && bytes[i - 1]! != '\n'.toNat.toUInt8 do
      i := i - 1
      if bytes[i]! != ' '.toNat.toUInt8 && bytes[i]! != '\t'.toNat.toUInt8 then
        hasNonWsBefore := true
        break
    if hasNonWsBefore then
      return (⟨b - 1⟩, ⟨e⟩)
  return (⟨b⟩, ⟨e⟩)

/-- Return the leading indentation (spaces/tabs) of the line containing `pos`. -/
def lineIndentAt (s : String) (pos : String.Pos.Raw) : String := Id.run do
  let bytes := s.toUTF8
  let len := bytes.size
  let mut b := min pos.byteIdx len
  while b > 0 && bytes[b - 1]! != '\n'.toNat.toUInt8 do
    b := b - 1
  let mut i := b
  while i < len && (bytes[i]! == ' '.toNat.toUInt8 || bytes[i]! == '\t'.toNat.toUInt8) do
    i := i + 1
  return sliceRaw s ⟨b⟩ ⟨i⟩

/-- Check whether two edits overlap in byte ranges. -/
def TextEdit.overlaps (a b : TextEdit) : Bool :=
  if a.startPos == a.endPos && b.startPos == b.endPos then
    a.startPos == b.startPos
  else if a.startPos == a.endPos then
    b.startPos <= a.startPos && a.startPos < b.endPos
  else if b.startPos == b.endPos then
    a.startPos <= b.startPos && b.startPos < a.endPos
  else
    a.startPos < b.endPos && b.startPos < a.endPos

/-- Filter out overlapping edits (keeping earlier/wider ones deterministically) and sort ascending. -/
def selectNonOverlapping (edits : Array TextEdit) : Array TextEdit := Id.run do
  let sorted := edits.qsort fun a b =>
    if a.startPos != b.startPos then a.startPos < b.startPos
    else a.endPos > b.endPos
  let mut out : Array TextEdit := #[]
  for e in sorted do
    if out.all (!e.overlaps ·) then
      out := out.push e
  return out

/-- Apply a set of edits to `s` (automatically dropping overlaps). Returns the new source string
and the exact subset of edits that were applied. -/
def applyEdits (s : String) (edits : Array TextEdit) : String × Array TextEdit := Id.run do
  let chosen := selectNonOverlapping edits
  if chosen.isEmpty then
    return (s, #[])
  let mut out := ""
  let mut cursor : String.Pos.Raw := ⟨0⟩
  let totalEnd : String.Pos.Raw := ⟨s.utf8ByteSize⟩
  for e in chosen do
    if e.startPos > cursor then
      out := out ++ sliceRaw s cursor e.startPos
    out := out ++ e.replacement
    cursor := max cursor e.endPos
  if cursor < totalEnd then
    out := out ++ sliceRaw s cursor totalEnd
  return (out, chosen)

/-- Render a readable line-by-line unified-style diff between `oldText` and `newText`. -/
def renderUnifiedDiff (fileName : String) (oldText newText : String) : String := Id.run do
  if oldText == newText then return ""
  let oldLines := (oldText.splitOn "\n").toArray
  let newLines := (newText.splitOn "\n").toArray
  -- Simple LCS-free / prefix-suffix + window diff suitable for arbitrary file sizes
  let mut prefixLen := 0
  let minLen := min oldLines.size newLines.size
  while prefixLen < minLen && oldLines[prefixLen]! == newLines[prefixLen]! do
    prefixLen := prefixLen + 1
  let mut suffixLen := 0
  while suffixLen < minLen - prefixLen &&
        oldLines[oldLines.size - 1 - suffixLen]! == newLines[newLines.size - 1 - suffixLen]! do
    suffixLen := suffixLen + 1
  let oldEnd := oldLines.size - suffixLen
  let newEnd := newLines.size - suffixLen
  let ctxBefore := if prefixLen >= 2 then prefixLen - 2 else 0
  let ctxAfter := min suffixLen 2
  let mut out := s!"--- a/{fileName}\n+++ b/{fileName}\n"
  out := out ++ s!"@@ -{ctxBefore + 1},{oldEnd - ctxBefore + ctxAfter} +{ctxBefore + 1},{newEnd - ctxBefore + ctxAfter} @@\n"
  for i in [ctxBefore:prefixLen] do
    out := out ++ s!" {oldLines[i]!}\n"
  for i in [prefixLen:oldEnd] do
    out := out ++ s!"-{oldLines[i]!}\n"
  for i in [prefixLen:newEnd] do
    out := out ++ s!"+{newLines[i]!}\n"
  for i in [0:ctxAfter] do
    out := out ++ s!" {oldLines[oldEnd + i]!}\n"
  return out

end LeanSimplify
