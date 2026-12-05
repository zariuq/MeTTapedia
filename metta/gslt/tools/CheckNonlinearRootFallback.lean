import Mettapedia.GSLT.Compilation.EvaluationQualifiedValueRoot
import Mettapedia.GSLT.Compilation.EvaluationNativeHistoryComparison
import Mettapedia.GSLT.Compilation.EvaluationLocalWordPayload
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-! Compare the source evaluator, emitted comparator and whole native rule
table. Mutations exercise the all-input constructor tests as well as a
failure outside the comparator, in the final selection of source occurrences. -/
open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Compilation.EvaluationStructuralValues
open Compilation.NativeRootFallback
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../examples/evaluation/NonlinearValueRoots.module" as Repeated

private def expectOk {α} : Except String α → IO α
  | .error msg => throw (IO.userError msg)
  | .ok x => pure x

private def replaceRow (table : NativeTable.Table) (r : RewriteRule) :=
  {table with rows := table.rows.map fun (v : RewriteRule) => if v.name == r.name then r else v}

private def controls (p : Compilation.EvaluationLocalWords.Program) (table : NativeTable.Table) : IO Unit := do
  let checkTable := fun t => Compilation.ConstructorEquality.Probe.qualify p "Inspect" "Check" "Repeated" t
  let cert ← expectOk (checkTable table)
  unless cert.sorts.Perm ["Bit","Tree"] do throw (IO.userError "the derived comparison sorts differ from the source")
  IO.println s!"qualified {cert.hits.length} source occurrences and {table.rows.length} physical rows"
  let find := fun key => match table.rows.find? (fun (row : RewriteRule) => row.name == key) with
    | some row => pure row
    | none => throw (IO.userError s!"missing native row {key}")
  let fork ← find "cekCompare/Fork/Fork"
  let wrong ← find "cekCompare/Zero/One"
  let end_ ← find "cekCompare/end"
  let refuseTable := fun (label : String) (t : NativeTable.Table) => do
    if (checkTable t).isOk then throw (IO.userError s!"accepted {label}")
    IO.println s!"  rejected {label}"
  refuseTable "missing deep comparison" {table with rows := table.rows.filter (fun r => r.name != fork.name)}
  refuseTable "unequal leaves return yes" (replaceRow table {wrong with right := .fvar "yes"})
  refuseTable "equal constructors skip their fields" (replaceRow table {fork with right := .fvar "yes"})
  refuseTable "empty work chooses no" (replaceRow table {end_ with right := .fvar "no"})
  refuseTable "wrong equality work sort" (replaceRow table {fork with typeContext := []})
  refuseTable "second physical occurrence of the same move" {table with rows := table.rows ++ [{end_ with «name» := "duplicate"}]}
  refuseTable "guest identity on a silent move" {table with rows := table.rows.map (fun (r : RewriteRule) =>
    if r.name == end_.name then {r with «name» := "Hidden"} else r)}
  let test ← find "Twice/cekTest"
  let .apply _ [_,yes,no] := test.right | throw (IO.userError "missing repeated-field test")
  refuseTable "first pair bypasses equality" (replaceRow table {test with right := yes})
  refuseTable "first pair always skips" (replaceRow table {test with right := no})
  refuseTable "missing shape miss" {table with rows := table.rows.filter (fun r => r.name != "Inside/cekSkip/0")}
  refuseTable "wrong test context" (replaceRow table {test with typeContext := []})
  let first ← find "Twice"
  let second ← find "Again"
  refuseTable "reordered equal-answer guest occurrences" {table with rows := table.rows.map (fun (r : RewriteRule) =>
    if r.name == first.name then second else if r.name == second.name then first else r)}
  refuseTable "omitted guest occurrence" {table with rows := table.rows.filter (fun r => r.name != "Again")}

private def histories (p : Compilation.EvaluationLocalWords.Program) (table : NativeTable.Table) (dest : String) : IO Unit := do
  let leaf := fun bit => Pattern.apply "Leaf" [.apply bit []]
  let z := leaf "Zero"
  let o := leaf "One"
  let fork := fun a b => Pattern.apply "Fork" [a,b]
  let check := fun a b c => Pattern.apply "Check" [a,b,c]
  let inputs := [z,o,fork z z,fork z o,fork o z,Pattern.apply "Pending" []]
  let deep := (List.range 10).foldl (fun t _ => fork z t) z
  let subjects := inputs.flatMap (fun x => inputs.flatMap fun y => inputs.map (check x y)) ++
    [check deep deep z,check deep (fork z deep) o,check z deep deep,
     .apply "Outer" [check z o z], .apply "Outer" [check z z o]]
  let ask := fun (wire : NativeTable.Table) t a b =>
    Histories.compare (Histories.source p "Inspect" t a) (Histories.target p wire "Term" t b)
  let cases ← subjects.mapM fun t => do
    let .agreement receipts := ask table t 100 180
      | throw (IO.userError s!"the ordered comparison differs or is incomplete on {repr t}")
    let answers ← receipts.mapM fun (word,v) => do
      let some ids := word.mapM id | throw (IO.userError "unreadable guest ordinal")
      return Lean.Json.mkObj [("word",Lean.toJson ids),("value",Lean.toJson (toString (Compilation.EvaluationLocalWords.Payload.publicObject v)))]
    return Lean.Json.mkObj [("input",Lean.toJson (LanguageDef.ModuleSource.Printer.pattern [] t)),("answers",Lean.toJson answers)]
  let q := check z z z
  for (a,b,src,dst) in [(0,180,true,false),(100,1,false,true),(0,0,true,true)] do
    unless ask table q a b == .pending src dst do throw (IO.userError "an open comparison was treated as settled")
  let missing := {table with rows := table.rows.filter (fun r => r.name != "Again")}
  let .different source target := ask missing q 100 180 | throw (IO.userError "lost proof occurrence went undetected")
  unless source.length == 3 && target.length == 2 do throw (IO.userError "unexpected multiplicities")
  IO.FS.writeFile dest (Lean.toJson cases).compress
  IO.println s!"{subjects.length} complete ordered native-table histories agree with the source"

def main : List String → IO Unit
  | [file,dest] => do
    let ⟨p,t,installed⟩ ← expectOk (Compilation.QualifiedValueRoot.read Repeated.library Repeated.document
      "Inspect" "Check" (← IO.FS.readFile file))
    let .comparison _ := installed.lowering | throw (IO.userError "expected a constructor comparison")
    let zero := Pattern.apply "Leaf" [.apply "Zero" []]
    let pending_ := Pattern.apply "Pending" []
    unless installed.ready [zero,pending_,pending_] && !installed.ready [pending_,zero,zero] &&
        !installed.ready [zero,.fvar "open",zero] && !installed.ready [zero,zero] do
      throw (IO.userError "terminal readiness or closed-input check changed")
    controls p t
    histories p t dest
  | _ => throw (IO.userError "expected the Inspect native table and an output for source receipts")
