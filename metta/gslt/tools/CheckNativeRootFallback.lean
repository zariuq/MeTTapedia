import Mettapedia.GSLT.Compilation.EvaluationNativeHistoryComparison
import Mettapedia.GSLT.Compilation.EvaluationQualifiedValueRoot
import Mettapedia.GSLT.Control.ResidualShapeLowerBound
import Mettapedia.GSLT.Compilation.EvaluationLocalWordPayload
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-! Compare live CEK rule tables with the named source strategies. Mutations
exercise qualification even when two rules return the same answer. -/
open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Compilation.EvaluationStructuralValues
open Compilation.NativeRootFallback
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../examples/evaluation/ValueRootPatterns.module" as Palette
#module_tree "../examples/evaluation/LocalEvaluationWords.module" as Words

private def expectOk {α} : Except String α → IO α
  | .error msg => throw (IO.userError msg)
  | .ok x => pure x

private def replaceRow (t : NativeTable.Table) (r : RewriteRule) :=
  {t with rows := t.rows.map fun (old : RewriteRule) => if old.name == r.name then r else old}

private def controls {p mode head tbl} (cert : Installed p mode head tbl) : IO Unit := do
  let expectRefusal : String → String → NativeTable.Table → IO Unit := fun caption reason table => do
    match qualify p mode head tbl.name table with
    | .error msg =>
      unless msg.contains reason do throw (IO.userError s!"{caption}: expected {reason}, got {msg}")
      IO.println s!"  rejected {caption}"
    | .ok _ => throw (IO.userError s!"accepted {caption}")
  let a :: b :: _ := cert.group.hits | throw (IO.userError "expected two overlapping source rows")
  let m :: _ := cert.group.misses | throw (IO.userError "expected a residual")
  let x := a.physical.row
  let y := b.physical.row
  let r := m.physical.row
  let changed := "a hit row changed"
  let partition := "gap or overlap"
  let payload := "does not reproduce its input and continuation"
  let drop (key : String) := {tbl with rows := tbl.rows.filter (fun (row : RewriteRule) => row.name != key)}
  expectRefusal "missing guest occurrence" changed (drop x.name)
  expectRefusal "reordered equal-answer guest occurrences" changed
    {tbl with rows := tbl.rows.map fun (row : RewriteRule) => if row.name == x.name then y else if row.name == y.name then x else row}
  let .apply target [v,k] := x.right | throw (IO.userError "expected a wrapped guest result")
  expectRefusal "changed guest answer" changed (replaceRow tbl {x with right := .apply target [.apply "Second" [],k]})
  expectRefusal "lost continuation" changed (replaceRow tbl {x with right := .apply target [v,.apply "CekHalt_Term" []]})
  expectRefusal "missing residual" partition (drop r.name)
  expectRefusal "duplicated residual with a fresh identity" partition
    {tbl with rows := tbl.rows ++ [{r with «name» := "extra-return"}]}
  let .apply enter [_,cont] := r.left | throw (IO.userError "expected a wrapped residual")
  let .apply dest _ := r.right | throw (IO.userError "expected a wrapped return")
  let allInputs := Pattern.apply head [.fvar "l",.fvar "r"]
  expectRefusal "residual also accepts a successful input" partition
    (replaceRow tbl {r with left := .apply enter [allInputs,cont], right := .apply dest [allInputs,cont]})
  expectRefusal "miss changes the term" payload (replaceRow tbl {r with right := .apply dest [.apply "First" [],cont]})
  expectRefusal "lost guest variable type" "incorrect guest rule context" (replaceRow tbl {x with typeContext := []})
  expectRefusal "wrong return continuation type" "incorrect residual rule context"
    (replaceRow tbl {r with typeContext := [(m.physical.k,.base "Color")]})
  let .apply _ args := x.left | throw (IO.userError "expected a wrapped guest input")
  expectRefusal "contraction before demanded fields" "incorrect entry or resume"
    {tbl with rows := tbl.rows ++ [{x with «name» := "early", left := .apply "CekEval_Term" args}]}

/-- Use the authored source to classify each witness. The same row lower
bound applies to every implementation by plain positive constructor patterns. -/
private def certifyMinimum (p : Compilation.EvaluationLocalWords.Program) (ready : Bool) : IO Unit := do
  let atom := fun h => Pattern.apply h []
  let shade := fun t => Pattern.apply "Shade" [t]
  let red := atom "Red"
  let blue := atom "Blue"
  let paint := atom "Paint"
  let right := [red,atom "Green",paint,shade red]
  let left := (if ready then [blue,atom "Green"] else [blue,atom "Green",paint]) ++
    [shade blue,shade (atom "Green"),shade paint,shade (shade red)]
  let choose := fun a b => Pattern.apply "Choose" [a,b]
  let product := fun (xs ys : List Pattern) => xs.flatMap fun x => ys.map (choose x)
  let misses := product left right
  let hits := product [red,shade red] right ++ product left [blue]
  let domain := fun t => (t matches .apply "Choose" _) &&
    LanguageDef.WellSorted.checkHasType p.presentation LanguageDef.WellSorted.FreeTypeContext.empty [] t (.base "Term") &&
    (!ready || p.interface.accepts "Inspect" t)
  let fires := fun t => !(p.interface.roots t).isEmpty
  if cert : Control.ResidualShapeLowerBound.certificate (V := Control.TermView.ofPattern) domain fires misses hits = true then
    let _proof := Control.ResidualShapeLowerBound.required cert
    unless misses.length = (if ready then 24 else 28) do throw (IO.userError "incomplete lower-bound witness set")
    IO.println s!"{misses.length} positive residual rows required on {if ready then "ready" else "all sorted"} Choose inputs"
  else throw (IO.userError "the source does not separate the claimed miss witnesses")

private def compareHistories (p : Compilation.EvaluationLocalWords.Program) (mode : String)
    (wire : NativeTable.Table) (casesFile : String) : IO Unit := do
  let colors := ["Red","Blue","Green","Paint"].map (fun c => Pattern.apply c [])
  let shades (cs : List Pattern) := cs.map (fun v => Pattern.apply "Shade" [v])
  let operands := colors ++ shades colors ++ shades (shades colors)
  let inputs := operands.flatMap (fun x => operands.map (fun y => Pattern.apply "Choose" [x,y])) ++
    operands.map (fun x => Pattern.apply "Hold" [x])
  let compareAt (t : Pattern) (a b : Nat) (table : NativeTable.Table) :=
    Histories.compare (Histories.source p mode t a) (Histories.target p table "Term" t b)
  let cases ← inputs.mapM fun t => do
    let .agreement receipts := compareAt t 32 32 wire
      | throw (IO.userError s!"whole-run comparison did not close in agreement on {repr t}")
    let expected ← receipts.mapM fun (word,v) => do
      let some ids := word.mapM id | throw (IO.userError "unreadable guest ordinal")
      return Lean.Json.mkObj [("word",Lean.toJson ids),
        ("value",Lean.toJson (toString (Compilation.EvaluationLocalWords.Payload.publicObject v)))]
    return Lean.Json.mkObj [("input",Lean.toJson (LanguageDef.ModuleSource.Printer.pattern [] t)),
      ("answers",Lean.toJson expected)]
  IO.FS.writeFile casesFile (Lean.toJson cases).compress
  let query := Pattern.apply "Choose" [.apply "Red" [],.apply "Blue" []]
  let first := Pattern.apply "First" []
  let second := Pattern.apply "Second" []
  let observed := [([some 2],first),([some 3],first),([some 4],second)]
  unless compareAt query 32 32 wire == .agreement observed do
    throw (IO.userError "the three original contraction ordinals did not survive")
  for (a,b,srcOpen,dstOpen) in [(0,32,true,false),(32,0,false,true),(0,0,true,true)] do
    unless compareAt query a b wire == .pending srcOpen dstOpen do
      throw (IO.userError "an open comparison lost the unfinished side")
  let some pub_ := wire.rows.find? (fun r => r.name == "First/cekVal")
    | throw (IO.userError "could not locate the return for First")
  let .apply dest [_,k] := pub_.right | throw (IO.userError "malformed First return")
  let changed := replaceRow wire {pub_ with right := .apply dest [second,k]}
  let _ ← expectOk (qualify p mode "Choose" wire.name changed)
  let wrong := [([some 2],second),([some 3],second),([some 4],second)]
  unless compareAt query 32 32 changed == .different observed wrong do
    throw (IO.userError "whole-run check missed a corrupted subsequent return")
  IO.println s!"{inputs.length} complete ordered source and emitted histories agree; three pending controls and a later corrupted return distinguished"

private def check (lib : Compilation.ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document)
    (mode theoryName head file : String) (casesFile : Option String := none) : IO Unit := do
  let ⟨p,wire,checked⟩ ← expectOk (Compilation.QualifiedValueRoot.read lib d mode head (← IO.FS.readFile file) (some theoryName))
  let .direct cert := checked.lowering | throw (IO.userError s!"{head}: expected a direct root table")
  IO.println s!"{mode} {head} {cert.stage}: {cert.group.hits.length} hit rows, {cert.group.misses.length} return rows"
  if let some file := casesFile then
    controls cert
    certifyMinimum p false
    certifyMinimum p true
    compareHistories p mode wire file

def main : List String → IO Unit
  | [palette,explicit,inherited,casesFile] => do
    check Palette.library Palette.document "Inspect" "Palette" "Choose" palette (some casesFile)
    check Palette.library Palette.document "Inspect" "Palette" "Hold" palette
    check Words.library Words.document "TryTick" "data.Before" "Tick" explicit
    check Words.library Words.document "DefaultTick" "data.Before" "Tick" inherited
    let p ← expectOk (Compilation.EvaluationLocalWords.compileLocal Words.library Words.document "ReturnTick" (some "data.Before"))
    let t ← expectOk (NativeTable.readText (← IO.FS.readFile explicit))
    if (qualify p "ReturnTick" "Tick" "data.Before" t).isOk then
      throw (IO.userError "accepted an attempted root for an authored immediate return")
    IO.println "  rejected an attempted root in ReturnTick"
  | _ => throw (IO.userError "expected three native CEK tables and an output for source histories")
