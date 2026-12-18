module

public import Mettapedia.GSLT.Compilation.EvaluationPreparedMust
public import Mettapedia.GSLT.Control.EvaluationMustControls
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public meta import Mettapedia.GSLT.Control.EvaluationMust
public meta import Mettapedia.GSLT.Control.EvaluationMustControls
public meta import Mettapedia.GSLT.Compilation.EvaluationPreparedMust

/-! # A divergent alternative and a terminating alternative on the same authored fork -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.MustControls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Mettapedia.GSLT.Control.AuthoredEvaluation.Examples
open Mettapedia.GSLT.InevitableObservation (Inevitable)
open RootExecution (valueReport)
open StrictExecution (initial)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Must.Controls (trial live doneStrategy)

protected abbrev Profile (strategy : String) := SortedExecution.Prepared [] FairAlternatives.module strategy "Goal" [] .nominal
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.MustControls (Profile)
protected def typedStart {text : String} (p : Profile text) := LanguageDef.WellSorted.checkOpenPatternWellSorted
  p.machine.language LanguageDef.WellSorted.FreeTypeContext.empty [] (.base "Goal") (node "Start")
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.MustControls (typedStart)

-- Both queries run on profiles returned by the public evaluator compiler.
#guard (prepare? [] FairAlternatives.module live "Goal" []).any typedStart
#guard (prepare? [] FairAlternatives.module doneStrategy "Goal" []).any typedStart

private theorem comparison {strategy : String} (p : Profile strategy) (ok : typedStart p = true)
    (observe : Report → Bool) (outcome : Must.Result Pattern)
    (same : observe = valueReport (fun _ => true))
    (answer : trial strategy observe 1 = some outcome) (decided : outcome ≠ .pending) :
    outcome = .yes ↔ Inevitable (Step RelationEnv.empty p.out.entry.language.eraseBinderMetadata)
      (fun row => ∃ v, row = value p.out.code.layout "Goal" v) (load p.out.code.layout "Goal" (node "Start")) := by
  have rows : p.guest.SortedRows RelationEnv.empty := fun _ h => by cases h
  let sys := realization p.read p.same p.sorted p.rows RelationEnv.empty RelationEnv.empty rows
  have valid : sys.Invariant (initial p.machine (node "Start")) := ⟨trivial,LanguageDef.WellSorted.checkOpenPatternWellSorted_sound ok⟩
  simp only [trial,p.derived,Except.toOption,Option.map_some,Option.some.injEq,same] at answer
  have proved := sys.decided (fun _ => true) _ valid 1 (fun h => decided (answer.symm.trans h))
  simpa only [answer,eq_self,and_true] using proved

/-- The two Answer branches leave the infinite Spin path possible. -/
theorem looping_branch (p : Profile live) (typed : typedStart p = true) :
    ¬ Inevitable (Step RelationEnv.empty p.out.entry.language.eraseBinderMetadata)
      (fun row => ∃ v, row = value p.out.code.layout "Goal" v) (load p.out.code.layout "Goal" (node "Start")) := by
  have same : Must.Controls.value = valueReport (fun _ => true) := by funext r; cases r <;> rfl
  have result := comparison p typed _ _ same Must.Controls.looping_or_success.2.1 (by decide)
  exact fun h => by cases result.mpr h

/-- Once Spin is declared a value, every branch of this program publishes. -/
theorem terminating_branches (p : Profile doneStrategy) (typed : typedStart p = true) :
    Inevitable (Step RelationEnv.empty p.out.entry.language.eraseBinderMetadata)
      (fun row => ∃ v, row = value p.out.code.layout "Goal" v) (load p.out.code.layout "Goal" (node "Start")) := by
  have same : Must.Controls.value = valueReport (fun _ => true) := by funext r; cases r <;> rfl
  exact (comparison p typed _ _ same Must.Controls.terminating_fork.1 (by decide)).mp rfl

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.MustControls

namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution.MustControls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Mettapedia.GSLT.Control.AuthoredEvaluation.Examples
open Mettapedia.GSLT.InevitableObservation (Inevitable)

/-- The body returns Ok and ignores an operand that is stuck. The authored
strict-position choice changes whether the application must publish Ok. -/
private def ignoredRequest (strategy : String) : Option (Bool × Bool) := do
  let p ← prepare? [] CallByValue.module strategy "Term" []
  guard (p.accepts ignored ok)
  let result := Must.query p.machine RelationEnv.empty (RootExecution.valueReport (· == ok)) 4 ignored
  return (result == .yes, result == .pending)

#guard ignoredRequest cbn == some (true,false)
#guard ignoredRequest cbv == some (false,false)

theorem ignored_query {strategy : String} (p : BindingExecution.Prepared [] CallByValue.module strategy "Term" [] .nominal)
    (typed : p.accepts ignored ok = true)
    (decided : Must.query p.machine RelationEnv.empty (RootExecution.valueReport (· == ok)) 4 ignored ≠ .pending) :
    Must.query p.machine RelationEnv.empty (RootExecution.valueReport (· == ok)) 4 ignored = .yes ↔
    Inevitable (Step RelationEnv.empty p.out.entry.language.eraseBinderMetadata) (fun w => ∃ v, w = value p.out.code.layout "Term" v ∧ (v == ok) = true)
      (load p.out.code.layout "Term" ignored) := by
  have rows : p.guest.entry.SortedRows RelationEnv.empty := fun _ h => by cases h
  let sys := realization p.checkedGuest p.same p.rows RelationEnv.empty RelationEnv.empty rows
  have source := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp typed).1).1
  exact sys.decided (· == ok) ignored (show sys.Invariant _ from ⟨trivial,LanguageDef.WellSorted.checkOpenPatternWellSorted_sound source⟩) 4 decided

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution.MustControls
