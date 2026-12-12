module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralTransitionControls
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralTransitionControls
public import Mettapedia.GSLT.Compilation.EvaluationStructuralGuestQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralGuestQueries

/-! # Two breadth-first first-answer queries distinguished by evaluator grain

A race offers a nested envelope first and a pair second. Both answers have
three visited constructors. The source machine takes the same number of
steps for them. The generated evaluator has an extra return for the second
envelope. A breadth-first observer of its physical state transitions can
therefore publish the pair first.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical.PublicationOrderControls
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.AuthoredEvaluation (AnswerDemand AnswerStatus)
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/PublicationOrder.module" as RaceModule

private def leaf := Pattern.apply "Ok" []
private def envelope (x : Pattern) := Pattern.apply "Envelope" [x,leaf]
private def deep := envelope (envelope leaf)
private def wide := Pattern.apply "Pair" [leaf,leaf]
private def race := Pattern.apply "Race" []

private def comparison (q : AnswerDemand) (start : Pattern := race) := do
  let p ← (compileLocal RaceModule.library RaceModule.document "Publish" (some "Race")).toOption
  let ⟨code,out⟩ ← (lowerLocal RaceModule.library RaceModule.document "Publish" [] (some "Race")).toOption
  let src := p.ask Engine.RelationEnv.empty start 32 q
  let l := out.entry.language.eraseBinderMetadata
  let report := fun (t : Pattern) => match t with
    | .apply h [v] => if h = code.layout.done_ "Term" then some v else none
    | _ => none
  let actual := q.run (fun t => (stepsAt Engine.RelationEnv.empty l 1 t).map Prod.snd) report 32
    [EvaluationMachineLowering.load code.layout "Term" start]
  let qualified := fun v => closedQuery p code out RaceModule.library RaceModule.document
    (some "Race") [] .nominal "Term" start v
  let sourceCost := Control.StructuralValues.valueCost (p.code.strategy p.language Engine.RelationEnv.empty)
  return (qualified deep && qualified wide,src.answers.map Prod.snd,actual.answers,
    (sourceCost deep,sourceCost wide,returnCost p.code deep + 1,returnCost p.code wide + 1),src.status,actual.status)

#guard comparison .first == some (true,[deep],[wide],(10,10,8,7),.satisfied,.satisfied)
#guard comparison .all == some (true,[deep,wide],[wide,deep],(10,10,8,7),.exhausted,.exhausted)
#guard comparison .first (.apply "Unequal" []) == some (true,[leaf],[leaf],(10,10,8,7),.satisfied,.satisfied)

private def atGrain (grain : QueryGrain) (start : Pattern) (q : AnswerDemand) := do
  let answers ← (askAt grain RaceModule.library RaceModule.document "Publish" Engine.RelationEnv.empty
    LanguageDef.WellSorted.FreeTypeContext.empty [] (.base "Term") start 32 q).toOption
  return (answers.answers.map Prod.snd,answers.status)

#guard atGrain .guestContraction race .first == some ([deep],.satisfied)
#guard atGrain .guestContraction race .all == some ([deep,wide],.exhausted)
#guard atGrain .guestContraction (.apply "Unequal" []) .all == some ([deep,leaf],.exhausted)
#guard atGrain .machineStep (.apply "Unequal" []) .all == some ([leaf,deep],.exhausted)

private def byBudget (rounds : Nat) (q : AnswerDemand) := do
  let r ← (askAt .guestContraction RaceModule.library RaceModule.document "Publish" Engine.RelationEnv.empty
    LanguageDef.WellSorted.FreeTypeContext.empty [] (.base "Term") race rounds q).toOption
  return (r.answers.map Prod.snd,r.status)

#guard byBudget 1 .all == some ([] ,.pending)
#guard byBudget 2 .all == some ([deep,wide],.exhausted)
#guard byBudget 2 (.take 1) == some ([deep],.satisfied)

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical.PublicationOrderControls
