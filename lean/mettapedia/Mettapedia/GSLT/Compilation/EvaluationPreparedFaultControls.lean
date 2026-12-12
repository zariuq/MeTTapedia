module

public import Mettapedia.GSLT.Compilation.EvaluationPreparedFaults
public import Mettapedia.GSLT.Control.EvaluationObservationControls
public import Mettapedia.GSLT.Compilation.EvaluationDispatchSuspension
public import Mettapedia.GSLT.Compilation.DispatchRunControls
public meta import Mettapedia.GSLT.Compilation.DispatchRunControls
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationDispatchSuspension
public meta import Mettapedia.GSLT.Compilation.EvaluationStackDecoder

/-! # A nested unmatched redex, a missing operand, and an active loop -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution.FaultControls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step stepsAt)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Examples
open LanguageDef.WellSorted (checkOpenPatternWellSorted checkOpenPatternWellSorted_sound FreeTypeContext)
open Mettapedia.GSLT.Control.AuthoredEvaluation (byValue byName cbvSelected cbnSelected spin)

protected def lacking := Pattern.apply "App" []
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution.FaultControls (lacking)
private def inner := Pattern.apply "App" [ok,ok]
private def lambda := Pattern.apply "Lam" [.lambda none ok]

theorem source_classes :
    sourceReport RelationEnv.empty byValue.language byValue.spec ignored = some (.unmatched ignored) ∧
    sourceReport RelationEnv.empty byName.language byName.spec ignored = none ∧
    sourceReport RelationEnv.empty byValue.language byValue.spec ok = some (.value ok) ∧
    sourceReport RelationEnv.empty byValue.language byValue.spec lacking = some (.blocked lacking) ∧
    checkOpenPatternWellSorted byValue.language FreeTypeContext.empty [] (.base "Term") lacking = false ∧
    sourceReport RelationEnv.empty spin.language spin.spec (node "Spin") = none ∧
    (node "Spin") ∈ sourceNext RelationEnv.empty spin.language spin.spec (node "Spin") := by
  decide +kernel

/-- The strategy recognizes a lambda head as a value, while formation rejects
its escaping bound variable. This is a different ill-sorted input from App(). -/
theorem ill_scoped_value :
    let bad := Pattern.apply "Lam" [.lambda none (.bvar 1)]
    sourceReport RelationEnv.empty byValue.language byValue.spec bad = some (.value bad) ∧
      checkOpenPatternWellSorted byValue.language FreeTypeContext.empty [] (.base "Term") bad = false := by
  decide +kernel

/-- The fault payload is the entire application, including its waiting
function. The checked source result reaches a terminal in the emitted program. -/
theorem nested_unmatched (p : Prepared [] CallByValue.module cbv "Term" [] .nominal) :
    let target := Step RelationEnv.empty p.out.entry.language.eraseBinderMetadata
    let n := p.out.code.layout
    ∃ w, Relation.ReflTransGen target (load n "Term" ignored) w ∧ StrictExecution.Faults.terminalAt n "Term"
      (StackDecoder.read n p.machine.spec "Term") target w (.unmatched ignored) := by
  have actual := cbvSelected
  rw [p.derived] at actual
  have selected : p.machine = byValue := Option.some.inj actual
  have ground : Object p.machine.language "Term" ignored := by
    rw [selected]
    exact checkOpenPatternWellSorted_sound (by decide +kernel)
  have rows : p.guest.entry.SortedRows RelationEnv.empty := fun _ h => by cases h
  apply (p.reports_iff RelationEnv.empty RelationEnv.empty rows ignored ground (.unmatched ignored)).mpr
  exact ⟨ignored,.refl,selected ▸ source_classes.1⟩

private def nested := do
  let p ← prepare? [] CallByValue.module cbv "Term" []
  let n := p.out.code.layout
  let k := packFrame n "App" 1 [lambda] (.apply (n.halt "Term") [])
  let bad := Pattern.apply (n.reduce "Term") [inner,k]
  return (p.out.target.reach RelationEnv.empty [] (load n "Term" ignored) bad 64 24,
    StackDecoder.read n p.machine.spec "Term" bad, (stepsAt RelationEnv.empty p.out.entry.language.eraseBinderMetadata 1 bad).isEmpty,
    p.accepts lacking ok)

#guard nested == some (.yes,some ignored,true,false)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution.FaultControls

namespace Mettapedia.GSLT.Compilation.DispatchRunRefinement.SuspensionControls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

/-- The outer option indicates that execution returned a certified result;
its payload reports the arm and store exactly when that result was a suspension. -/
private def published (armText : String) (limits : Budget) : Option (Option (String × Pattern)) := do
  let mod := { Controls.EffectfulDispatch.module with entry := some (["GuardReplies"],[]) }
  let decl := "(dispatch (arms " ++ armText ++ ") (effects immediate))"
  let out ← (DerivedEvaluator.compile [] mod decl [] {guardOp := "ReadGuard"}).toOption
  let .dispatch d := out.boundary | none
  let result ← check out RelationEnv.empty limits (.apply "Clean" [])
  return readSuspension out d (publish out d result)

#guard published "\"Draft\" \"Offer\"" ⟨1,4,32⟩ == some (some ("Draft",.apply "Clean" []))
#guard published "\"Offer\"" ⟨1,4,32⟩ == some none
#guard published "\"Draft\" \"Offer\"" ⟨1,4,0⟩ == none

end Mettapedia.GSLT.Compilation.DispatchRunRefinement.SuspensionControls
