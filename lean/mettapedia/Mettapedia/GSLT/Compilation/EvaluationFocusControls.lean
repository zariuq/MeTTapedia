module

public import Mettapedia.GSLT.Compilation.EvaluationFocusBlocks
public meta import Mettapedia.GSLT.Compilation.EvaluationFocusBlocks
public import Mettapedia.GSLT.Control.AuthoredFocusTransport
public meta import Mettapedia.GSLT.Control.AuthoredFocusTransport
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public meta import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public import Mettapedia.GSLT.Control.FocusCounterexamples
public meta import Mettapedia.GSLT.Control.FocusCounterexamples
public import Mettapedia.GSLT.Control.EvaluationStrategyExpressivity
public meta import Mettapedia.GSLT.Control.EvaluationStrategyExpressivity

/-! # Visual strategies through the same addressed compiler and observer -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.FocusControls
open Control.AuthoredEvaluation.Examples (CallByValue.module ShortCircuit.module ok ignored)
open Mettapedia.OSLF.MeTTaIL.Syntax

private def contextsAt (head : String) (ms : List (List Control.AuthoredEvaluation.Focus.Mark)) :=
  ms.map (fun m => (head,m))
private def byName := contextsAt "App" [[.hole,.wildcard]]
private def byValue := contextsAt "App" [[.value,.hole],[.hole,.wildcard]]
private def fromRight := contextsAt "App" [[.hole,.value],[.wildcard,.hole]]
private def block (xs : List (String × List Control.AuthoredEvaluation.Focus.Mark)) : Control.AuthoredEvaluation.Named.StrategyBlock :=
  .focus "Run" "Lambda" [("Lam",1),("Ok",0)] xs

private def run (b : Control.AuthoredEvaluation.Named.StrategyBlock) := do
  let p ← (compileBlock [] CallByValue.module b).toOption
  let w ← p.load? [(.base "Term",ignored)]
  return (p.machine.spec.order "App",w.ask 0 (fun _ => true) .all 2)
#guard run (block byName) == some ([0],⟨[ok],.exhausted⟩)
#guard run (block byValue) == some ([0,1],⟨[],.exhausted⟩)
#guard run (block byValue.reverse) == run (block byValue)
#guard run (block fromRight) == some ([1,0],⟨[],.exhausted⟩)
#guard run (block (contextsAt "App" [[.hole,.wildcard],[.wildcard,.hole]])) == none
#guard run (block (contextsAt "App" [[.value,.hole],[.hole,.value]])) == none
#guard run (block (contextsAt "Lam" [[.hole]])) == none

private def boolean (rows : List (List Control.AuthoredEvaluation.Focus.Mark)) := do
  let b : Control.AuthoredEvaluation.Named.StrategyBlock := .focus "Eval" "Bool" [("True",0),("False",0),("Boom",0)] (contextsAt "And" rows)
  let p ← (compileBlock [] ShortCircuit.module b).toOption
  let w ← p.load? [(.base "Exp",Control.AuthoredEvaluation.Examples.conjunction)]
  return ((w.offers 0 (fun _ => true)).map Hit.answer,(w.ask 0 (fun _ => true) .all 3).answers)
private def atom (s : String) := Pattern.apply s []
#guard boolean [[.hole,.wildcard]] == some ([atom "False"],[atom "False"])
#guard boolean [[.value,.hole],[.hole,.wildcard]] == some ([.apply "And" [atom "False",atom "Boom"]],[atom "False"])

open Control.AuthoredEvaluation.Focus (classify)
#guard classify [⟨2,[1,0]⟩,⟨0,[1]⟩,⟨1,[]⟩] == .sequential [1,0,2]
#guard classify [⟨0,[]⟩,⟨1,[0,2]⟩,⟨2,[0,1]⟩] == .uncovered [0]
#guard classify [⟨0,[]⟩,⟨0,[]⟩] == .overlap 0 0
#guard classify [⟨0,[]⟩,⟨1,[0]⟩,⟨2,[1]⟩] == .overlap 0 2

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.FocusControls
