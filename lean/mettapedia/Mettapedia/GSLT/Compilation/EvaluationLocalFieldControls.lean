import Mettapedia.GSLT.Compilation.EvaluationLocalFieldTransport
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import Mettapedia.GSLT.Control.AuthoredEvaluationExamples

/-! # Two real imported signatures give different field addresses -/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.FieldControls
open Control.AuthoredEvaluation.Named (rebind)
open Control.AuthoredEvaluation.Examples (ok ignored)
open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/LocalArgumentOrders.module" as Orders
#module_roundtrip LocalArgumentOrders

private def both (key : String) := do
  let left ← (compileLocal Orders.library Orders.document key (some "left.Lambda")).toOption
  let right ← (compileLocal Orders.library Orders.document key (some "right.Lambda")).toOption
  let rebound ← rebind left.machine.language right.machine.language left.machine.spec
  let a := Pattern.apply "App" [ok,ok]
  let f := Pattern.apply "Lam" [.lambda none ok]
  let w ← left.load? [(.base "Term",ignored)]
  let v ← right.load? [(.base "Term",.apply "App" [a,f])]
  return (left.machine.spec.order "App",rebound.order "App",rebound == right.machine.spec,
    (w.ask 0 (fun _ => true) .all 2).answers,(v.ask 0 (fun _ => true) .all 2).answers)

#guard both "ByName" == some ([0],[1],true,[ok],[ok])
#guard both "ByValue" == some ([0,1],[1,0],true,[],[])
#guard Control.AuthoredEvaluation.Named.moveSlot "Test" [.simple "f" (.base "Term")]
    [.simple "f" (.base "Other")] 0 == none
#guard Control.AuthoredEvaluation.Named.moveSlot "Test" [.simple "f" (.base "Term")]
    [.abstraction "f" (.base "Term")] 0 == none
#guard (do
  let l ← LocalArgumentOrders.language.toOption
  return (rebind l l ⟨["Missing"],[]⟩).isNone) == some true

private def ps : List TermParam := [.simple "function" (.base "Term"),.simple "argument" (.base "Term")]
private def qs : List TermParam := [.simple "argument" (.base "Term"),.simple "function" (.base "Term")]

/-- Concrete nonidentity layout witness. The same two lists are read from
the two original theory entries in the executable control below. -/
theorem application_layout : ∃ e : Fin ps.length ≃ Fin qs.length, ∀ i, qs.get (e i) = ps.get i := by
  refine ⟨(Equiv.swap (0 : Fin 2) (1 : Fin 2) : Fin 2 ≃ Fin 2),?_⟩
  decide

#guard (do
  let left ← Orders.document.atTheory (some "left.Lambda")
  let right ← Orders.document.atTheory (some "right.Lambda")
  let a ← (LanguageDef.ModuleSource.elaborate Orders.library left).toOption
  let b ← (LanguageDef.ModuleSource.elaborate Orders.library right).toOption
  return (Control.AuthoredEvaluation.Named.parameters a "App").toOption == some ps &&
    (Control.AuthoredEvaluation.Named.parameters b "App").toOption == some qs) == some true

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.FieldControls
