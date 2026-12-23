import Mettapedia.Tools.Formats.Lean.Derivation
import Mettapedia.Validation.Lean.EgalCompile
import Mettapedia.Validation.Lean.SingleSteps

/-!
Lean declarations as Egal theorems, checked by Megalodon.

  questions EXPORT.ndjson OUT.mg
    The questions of the export, from the export alone: each definition or
    theorem `c` is `Definition Lean_c : set := value`, a theorem asks
    `Lean_c_formation` (its type is in `LeanSort 0`), and each asks `Lean_c_In`
    (the value is in the type). Statements only, without proofs.

  compile EXPORT.ndjson EVIDENCE.ndjson OUT.mg
    EVIDENCE.ndjson has the packets that the evidence reader (leanEvidence)
    checks, one for each declaration. Reads their proof graphs, written out in
    steps of the core calculus (`SingleSteps`), with the graph walk of
    `LawCompile.compile` and writes the same questions with their proofs: one
    law instance of the Egal library per inference, an equation that
    Megalodon's conversion decides as reflexivity, and a proof used twice as one
    claim. The document follows the Egal library (`Languages/Lean/Egal`).

No search is performed. A graph or a declaration outside the fragment is
declined with its reason, for instance a step about a projection or a literal.
-/

set_option autoImplicit false

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Validation.Lean.DerivationReplay
open Mettapedia.Validation.Lean.EgalCompile

def orThrow {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def decodeExport (bytes : ByteArray) : IO DecodedExport :=
  match decodeBytes bytes with
  | .ok e => pure e
  | .rejected m => throw (IO.userError s!"invalid export: {m}")
  | .declined m => throw (IO.userError s!"unsupported export: {m}")

/-- The proof graphs of each declaration. A cited constant is numbered by the
monomorphic declarations before it. -/
def graphsOf (ds : List ArenaDecl) (lines : List String) : IO (List Graphs) := do
  unless ds.length == lines.length do
    throw (IO.userError s!"{ds.length} declarations but {lines.length} evidence records")
  let mut constants : Array Lean.Name := #[]
  let mut read : Mettapedia.Validation.Lean.ProjectionReplay.Graphs := {}
  let mut gs : Array Graphs := #[]
  for (d, line) in ds.zip lines do
    let within {α : Type} (x : Except String α) : IO α := orThrow (x.mapError (s!"{d.name}: " ++ ·))
    let u := d.levelParams.length
    let packet ← within (Mettapedia.Tools.Formats.Lean.Derivation.decode constants d.name u (d matches .axm _) line)
    let (ev, next) ← within (Mettapedia.Validation.Lean.SingleSteps.coreEvidence read u packet (single := true))
    read := next
    gs := gs.push ⟨ev.formation, ev.value⟩
    if !(d matches .induct _ || d matches .quot _) && d.levelParams.isEmpty then constants := constants.push d.name
  return gs.toList

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["questions", exportPath, out] =>
      let decoded ← decodeExport (← IO.FS.readBinFile exportPath)
      IO.FS.writeFile out (questionsText (← orThrow (questions decoded.decls)))
      return 0
    | ["compile", exportPath, evidencePath, out] =>
      let t0 ← IO.monoMsNow
      let decoded ← decodeExport (← IO.FS.readBinFile exportPath)
      let lines := ((← IO.FS.readFile evidencePath).splitOn "\n").filter (· ≠ "")
      let gs ← graphsOf decoded.decls lines
      let doc ← orThrow (document decoded.decls gs)
      let text ← orThrow doc.text
      let t1 ← IO.monoMsNow
      IO.FS.writeFile out text
      let nodes := gs.foldl (fun n g => n + g.formation.size + g.value.size) 0
      let claims := (text.splitOn "\nclaim N").length - 1
      IO.println s!"compiled {(doc.items.filter fun i => i matches .ask ..).length} questions: {nodes} graph nodes, {claims} claims, {text.utf8ByteSize} bytes, {t1 - t0} ms"
      return 0
    | _ =>
      IO.eprintln "usage: questions EXPORT.ndjson OUT.mg | compile EXPORT.ndjson EVIDENCE.ndjson OUT.mg"
      return 2
  catch e =>
    IO.eprintln s!"DECLINE: {e}"
    return 1
