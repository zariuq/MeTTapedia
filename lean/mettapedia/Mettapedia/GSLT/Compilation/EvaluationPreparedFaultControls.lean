module

public import Mettapedia.GSLT.Compilation.EvaluationPreparedFaults
public import Mettapedia.GSLT.Control.EvaluationObservationControls
public import Mettapedia.GSLT.Compilation.EvaluationDispatchSuspension
public import Mettapedia.GSLT.Compilation.DispatchRunControls
public meta import Mettapedia.GSLT.Compilation.DispatchRunControls
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationDispatchSuspension
public meta import Mettapedia.GSLT.Compilation.EvaluationStackDecoder
import all Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
import all Mettapedia.GSLT.Compilation.EvaluationSourcePortTyping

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

private theorem cbv_machine (p : Prepared [] CallByValue.module cbv "Term" [] .nominal) :
    p.machine = byValue := by
  have actual := cbvSelected
  rw [p.derived] at actual
  exact Option.some.inj actual

section
open Mettapedia.OSLF.MeTTaIL
open SourceInventory
open BindingSource (constructorCheck constructorCheck_iff hasRoot has_root parameter_of_constructor
  slotCheck readInstruction? rows_of_source)
open private slot_check from Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
open private code_provenance from Mettapedia.GSLT.Compilation.EvaluationSourcePortTyping

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
/-- These conditions suffice to recover the emitted instruction table,
including rules whose right side performs explicit substitution. -/
private theorem cbv_source :
    (BinderArity.first? byValue.language).isNone ∧
    (byValue.language.terms.all fun g =>
      constructorCheck g && (byValue.spec.order g.label).all (slotCheck g)) ∧
    (byValue.language.rewrites.all fun r => r.premises.isEmpty && hasRoot byValue.language r) ∧
    ResolvedSource.check byValue.language := by decide_cbv

set_option maxHeartbeats 1800000 in
/-- Check the instruction readings before backend selection. -/
private theorem cbv_table :
    ((SourceInventory.rows byValue.language byValue.spec false).mapM
      (readInstruction? byValue.language byValue.spec)).any fun rs =>
        LinearCongruence.enabled
          (CoreReduction.withRows (rowPresentation byValue.language byValue.spec) [] rs).eraseBinderMetadata := by
  decide_cbv

/-- For every preparation of this guest, the two readings agree on the
actual emitted language, at every state and for every relation provider. -/
theorem cbv_steps (p : Prepared [] CallByValue.module cbv "Term" [] .nominal) (env : RelationEnv) :
    Fixed.Step env p.out.entry.language.eraseBinderMetadata = Step env p.out.entry.language.eraseBinderMetadata := by
  obtain ⟨arity,terms,rules,scopes⟩ := cbv_source
  simp only [List.all_eq_true,Bool.and_eq_true,constructorCheck_iff,slot_check] at terms
  simp only [List.all_eq_true,Bool.and_eq_true,List.isEmpty_iff,has_root] at rules
  obtain ⟨code,emitted,table⟩ := rows_of_source byValue.admitted.valid
    (LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree byValue.admitted.equationFree)
    (fun r mem => (rules r mem).1) (Option.isNone_iff_eq_none.mp arity)
    (fun g mem => parameter_of_constructor (terms g mem).1) (fun g mem => (terms g mem).2)
    (fun r mem => (rules r mem).2) ((ResolvedSource.check_iff _).mp scopes)
  have read := p.out.read
  have derived := p.derived.trans (congrArg Except.ok (cbv_machine p))
  rw [code_provenance derived emitted p.emitted] at read
  obtain ⟨rs,mapped,linear⟩ := (Option.any_eq_true ..).mp cbv_table
  rw [read,mapped] at table
  apply LinearCongruence.steps_eq
  rw [(Prod.mk.inj (Option.some.inj table)).1]
  exact linear

end

/-- The fault payload is the entire application, including its waiting
function. The checked source result reaches a terminal in the emitted program. -/
theorem nested_unmatched (p : Prepared [] CallByValue.module cbv "Term" [] .nominal) :
    let target := Step RelationEnv.empty p.out.entry.language.eraseBinderMetadata
    let n := p.out.code.layout
    ∃ w, Relation.ReflTransGen target (load n "Term" ignored) w ∧ StrictExecution.Faults.terminalAt n "Term"
      (StackDecoder.read n p.machine.spec "Term") target w (.unmatched ignored) := by
  have selected := cbv_machine p
  have ground : Object p.machine.language "Term" ignored := by
    rw [selected]
    exact checkOpenPatternWellSorted_sound (by decide +kernel)
  have rows : p.guest.entry.SortedRows RelationEnv.empty := fun _ h => by cases h
  dsimp only
  rw [← cbv_steps p RelationEnv.empty]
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

#print axioms cbv_steps
#print axioms nested_unmatched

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
