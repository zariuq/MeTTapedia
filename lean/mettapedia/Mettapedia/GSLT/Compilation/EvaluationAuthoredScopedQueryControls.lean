module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInevitability
public import Mettapedia.GSLT.Compilation.EvaluationTextualScopedUse
public meta import Mettapedia.GSLT.Compilation.EvaluationTextualScopedUse
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedMachine
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSession
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInevitability

/-! # Equal answers and an infinite sibling in an authored scoped module -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.QueryControls
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.ModuleSource
open Control.AuthoredEvaluation (AnswerDemand AnswerStatus)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open DeclaredRewriteRuleControls (start)
open scoped LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/CompetingScopes.module"

private def checks : Option (List Nat × List Bool) := do
  let lib := [("ConstructedUse.module",TextControls.ConstructedUse.module)]
  let p ← (compile lib CompetingScopes.module "(evaluation (values \"Nu\" \"Result\"))").toOption
  let w ← p.load? [(.base "Proc",start)]
  let hits := w.offers 0 (fun _ => true)
  let answer := Controls.compoundValue
  let [(_,done_),(_,again),_] := w.advance 0 (fun _ => true) | none
  let stale : Session p := {done_ with store := w.store}
  let poisoned : Session p := {done_ with knowledge := [(w.store.label 0,done_.store.label 0)]}
  let absent : Session p := {done_ with store := {done_.store with live := ∅}}
  let q := fun n demand => w.ask 0 (fun _ => true) demand n
  return (hits.map (·.ordinal),[hits.map (·.event.answer) == [answer,start,answer],
    (q 1 .all).answers.isEmpty,(q 1 .all).status == .pending,
    q 2 .first == ⟨[answer],.satisfied⟩,q 2 (.take 2) == ⟨[answer,answer],.satisfied⟩,
    q 2 .all == ⟨[answer,answer],.pending⟩,q 3 (.take 3) == ⟨[answer,answer,answer],.satisfied⟩,
    q 3 .all == ⟨[answer,answer,answer,answer],.pending⟩,
    w.ask 0 (fun _ => false) .all 2 == ⟨[],.exhausted⟩,
    done_.value? 0 == some answer,again.objects == w.objects,again.knowledge.length == 2,
    stale.value? 0 == none,poisoned.value? 0 == none,absent.value? 0 == none,
    w.repeats? 0 (fun _ => true),!(w.repeats? 0 (fun _ => false))])

#guard checks == some ([0,1,2],List.replicate 17 true)
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.QueryControls
