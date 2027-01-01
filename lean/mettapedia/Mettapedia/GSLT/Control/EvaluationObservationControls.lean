module

public import Mettapedia.GSLT.Control.EvaluationObservations
public import Mettapedia.GSLT.Control.EvaluationView
public import Mettapedia.GSLT.Control.EvaluationTransitionCost
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.ProbabilityTheory.BayesianInference.SensoryActiveInterface
import Mettapedia.GSLT.Control.AuthoredStrategyReadbacks

/-! # Distinguishing publication order, faults, costs and enclosing frames

The closed examples use the public module/strategy reader. The sensory
experiment selects the enclosing branch by a hidden bit of a shielded
instantaneous distribution.
-/

@[expose] public section

set_option autoImplicit false
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

namespace Mettapedia.GSLT.Control.AuthoredEvaluation

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
open Examples

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

protected def boolLanguage : LanguageDef.Source := module_language_view% ShortCircuit.language.toOption
protected def lambdaLanguage : LanguageDef.Source := module_language_view% CallByValue.language.toOption
protected def searchLanguage : LanguageDef.Source := module_language_view% FairAlternatives.language.toOption

protected def model (lang : LanguageDef.Source) (spec : Spec) (valid : lang.validate = [])
    (scopedOk : issues lang spec = []) (eqFree : lang.isEquationFree = true)
    (quiet : lang.rewrites.all (fun r => r.premises.all (fun p => !(LanguageClasses.asksStep p))) = true) :
    Machine :=
  ⟨lang,spec,⟨valid,(issues_iff ..).mp scopedOk,eqFree,fun r hr p hp => by
    have := List.all_eq_true.mp (List.all_eq_true.mp quiet r hr) p hp
    simpa using this⟩⟩

open Mettapedia.GSLT.Control.AuthoredEvaluation (boolLanguage lambdaLanguage searchLanguage model)

protected def scan := model searchLanguage ⟨["Spin","Answer"],[]⟩
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
protected def spin := model searchLanguage ⟨["Answer"],[]⟩
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
protected def byValue := model lambdaLanguage ⟨["Lam","Ok"],[⟨"App",[0,1]⟩]⟩
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
protected def byName := model lambdaLanguage ⟨["Lam","Ok"],[⟨"App",[0]⟩]⟩
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
protected def lazyAnd := model boolLanguage ⟨["True","False","Boom"],[⟨"And",[0]⟩]⟩
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
protected def eagerAnd := model boolLanguage ⟨["True","False","Boom"],[⟨"And",[0,1]⟩]⟩
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Mettapedia.GSLT.Control.AuthoredEvaluation (scan spin byValue byName lazyAnd eagerAnd)

private theorem checkedEntry {A E : Type} {v : Except E A} {a : A} (h : v.toOption = some a) : v = .ok a := by
  cases v with
  | error => contradiction
  | ok x => exact congrArg Except.ok (Option.some.inj h)

private theorem selected {input : LanguageDef.ModuleSource.Module} {text : String} (m : Machine)
    (code : (LanguageDef.ModuleSource.elaborate [] input).toOption = some m.language)
    (strategy : (read text).toOption = some m.spec) :
    (deriveModule [] input text).toOption = some m := by
  have ok := (deriveModule_iff [] input text .nominal m).mpr
    ⟨checkedEntry code,(read_iff ..).mp (checkedEntry strategy)⟩
  rw [ok]
  rfl

private theorem boolLoaded : ShortCircuit.language.toOption = some boolLanguage := by decide +kernel
private theorem lambdaLoaded : CallByValue.language.toOption = some lambdaLanguage := by decide +kernel
private theorem searchLoaded : FairAlternatives.language.toOption = some searchLanguage := by decide +kernel

protected theorem scanSelected :
    (deriveModule [] FairAlternatives.module "(evaluation (values \"Spin\" \"Answer\"))").toOption = some scan :=
  selected scan searchLoaded (by rw [read_scan]; rfl)
protected theorem spinSelected :
    (deriveModule [] FairAlternatives.module "(evaluation (values \"Answer\"))").toOption = some spin :=
  selected spin searchLoaded (by rw [read_fair]; rfl)
protected theorem cbvSelected : (deriveModule [] CallByValue.module cbv).toOption = some byValue :=
  selected byValue lambdaLoaded (by rw [read_by_value]; rfl)
protected theorem cbnSelected : (deriveModule [] CallByValue.module cbn).toOption = some byName :=
  selected byName lambdaLoaded (by rw [read_by_name]; rfl)
private theorem shortSelected : (deriveModule [] ShortCircuit.module short).toOption = some lazyAnd :=
  selected lazyAnd boolLoaded (by rw [read_short_circuit]; rfl)
private theorem eagerSelected : (deriveModule [] ShortCircuit.module eager).toOption = some eagerAnd :=
  selected eagerAnd boolLoaded (by rw [read_eager]; rfl)

end Mettapedia.GSLT.Control.AuthoredEvaluation

namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Publication
namespace Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Examples
open Mettapedia.GSLT.Control.AuthoredEvaluation (scanSelected spinSelected cbvSelected cbnSelected)

def value? : Report → Option Pattern
  | .value p => some p
  | _ => none

/-- All three returning occurrences of the authored Start rule scan. Spin
is a value under this strategy, so that its position can be observed. -/
def searchWord : Option (List Pattern) :=
  (deriveModule [] FairAlternatives.module "(evaluation (values \"Spin\" \"Answer\"))").toOption.map
    fun m => (m.query RelationEnv.empty 2 (node "Start")).reports.filterMap value?

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem actual_scan : searchWord = some [node "Spin",node "Answer",node "Answer"] := by
  simp only [searchWord,scanSelected,Option.map_some,independent_query]
  decide +kernel

/-- Reversal preserves every multiplicity formula but changes the first
published answer. Deduplication preserves every support formula and changes
the answer to the threshold query asking for two Answer occurrences. -/
theorem scan_observations {xs : List Pattern} (actual : searchWord = some xs) :
    (system Pattern .multiplicity).LogicallyEquivalent (.inl xs) (.inl xs.reverse) ∧
    ¬ (system Pattern .order).LogicallyEquivalent (.inl xs) (.inl xs.reverse) ∧
    (system Pattern .support).LogicallyEquivalent (.inl xs) (.inl xs.eraseDups) ∧
    ¬ (system Pattern .multiplicity).LogicallyEquivalent (.inl xs) (.inl xs.eraseDups) := by
  obtain rfl := Option.some.inj (actual.symm.trans actual_scan)
  exact ⟨(modal_adequacy ..).mpr (by decide +kernel),mt (modal_adequacy ..).mp (by decide +kernel),
    (modal_adequacy ..).mpr (by decide +kernel),mt (modal_adequacy ..).mp (by decide +kernel)⟩

protected def reports (module_ : LanguageDef.ModuleSource.Module) (text : String) (term : Pattern) :
    Option (List Report) :=
  (deriveModule [] module_ text).toOption.map fun m => (m.query RelationEnv.empty 2 term).reports

open Mettapedia.GSLT.Control.AuthoredEvaluation.Publication.Controls (reports)

/-- The fault-aware observer sees a stuck application. Projecting successful
values gives the same empty answer word as two rounds of an unproductive loop. -/
theorem fault_observation :
    reports CallByValue.module cbv ignored = some [.unmatched ignored] ∧
    reports FairAlternatives.module "(evaluation (values \"Answer\"))" (node "Spin") = some [] ∧
    (system Pattern .order).LogicallyEquivalent (.inl ([Report.unmatched ignored].filterMap value?)) (.inl []) ∧
    ¬ (system Report .support).LogicallyEquivalent (.inl [.unmatched ignored]) (.inl []) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [reports,cbvSelected,Option.map_some,independent_query]; decide +kernel
  · simp only [reports,spinSelected,Option.map_some,independent_query]; decide +kernel
  · exact (modal_adequacy ..).mpr rfl
  · exact mt (modal_adequacy ..).mp (by decide +kernel)

protected def conjunctionExperiment (text : String) : Option (List Pattern × List Report × List Report) :=
  (deriveModule [] ShortCircuit.module text).toOption.map fun m =>
    (sourceNext RelationEnv.empty m.language m.spec conjunction,
      (m.query RelationEnv.empty 2 conjunction).reports,(m.query RelationEnv.empty 3 conjunction).reports)

open Mettapedia.GSLT.Control.AuthoredEvaluation.Publication.Controls (conjunctionExperiment)

/-- At the final budget the two strategies give the same answer word. At
the earlier budget and at the intermediate-term observation they differ.
The marked Boom term is observable in the rewrite semantics. -/
theorem strictness_observation :
    conjunctionExperiment short =
      some ([node "False"],[.value (node "False")],[.value (node "False")]) ∧
    conjunctionExperiment eager =
      some ([.apply "And" [node "False",node "Boom"]],[],[.value (node "False")]) := by
  simp only [conjunctionExperiment,shortSelected,eagerSelected,Option.map_some,independent_query]
  exact ⟨by decide +kernel,by decide +kernel⟩

/-- The unused operand is already a value. Visiting it preserves the result
and costs two raw frame transitions on the accepting branch. -/
def deadlineExperiment (strategy : String) (d : Nat) :=
  (deriveModule [] CallByValue.module strategy).toOption.map fun m =>
    TransitionCost.byDepth m RelationEnv.empty (.apply "App" [.apply "Lam" [.lambda none ok],ok]) (.value ok) d

theorem unused_value_deadlines :
    deadlineExperiment cbn 5 = some false ∧ deadlineExperiment cbn 6 = some true ∧
    deadlineExperiment cbv 7 = some false ∧ deadlineExperiment cbv 8 = some true := by
  simp only [deadlineExperiment,cbnSelected,cbvSelected,Option.map_some]
  decide_cbv

end Controls
end Mettapedia.GSLT.Control.AuthoredEvaluation.Publication

namespace Mettapedia.GSLT.Control.AuthoredEvaluation.FrameView
namespace Controls
open Examples

def conjunctionWith (left : String) : Pattern := .apply "And" [node left,node "Loop"]

protected def exposed (m : Machine) (left : String) :=
  (m.load RelationEnv.empty (conjunctionWith left)).map focused?

protected def outcomes (m : Machine) (left : String) :=
  (m.query RelationEnv.empty 3 (conjunctionWith left)).reports

protected def eagerMachine := (deriveModule [] ShortCircuit.module eager).toOption

open Mettapedia.GSLT.Control.AuthoredEvaluation.FrameView.Controls (exposed outcomes eagerMachine)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem frame_experiment :
    eagerMachine.map (fun m => (exposed m "False",exposed m "True",outcomes m "False",outcomes m "True")) =
      some ([some (node "Loop")],[some (node "Loop")],[Report.value (node "False")],[Report.value (node "Boom")]) := by
  simp only [eagerMachine,eagerSelected,Option.map_some,outcomes,independent_query]
  decide +kernel

/-- The same local redex is exposed at two actual loaded decision points
of the very same machine. Its two possible enclosing contexts yield
different final answers. -/
theorem focus_cannot_predict :
    ∃ m, eagerMachine = some m ∧
      ¬ Core.NonFactorization.Factors (exposed m) (outcomes m) := by
  have observed := frame_experiment
  cases h : eagerMachine with
  | none => simp [h] at observed
  | some m =>
    simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at observed
    refine ⟨m,rfl,Core.NonFactorization.NonTrivialFiber.not_factors ⟨"False","True",
      observed.1.trans observed.2.1.symm,?_⟩⟩
    rw [observed.2.2.1,observed.2.2.2]
    decide

open Mettapedia.InformationTheory Mettapedia.InformationTheory.FiniteRV
open Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.ProbabilityTheory.BayesianInference.FiniteMarkovBlanket (forkLaw)

/-- Choose the enclosing Boolean branch using the hidden coordinate of a
sensory/blanket world. Even under a shielded instantaneous law, there is no
single statewise prediction of the two machine results from the sensory pair. -/
theorem shielding_cannot_recover_branch (blanket : Prob Bool) (external internal : Bool → Prob Bool) :
    CondIndep (forkLaw blanket external internal).1 Prod.fst
      (fun w : SensoryActive.World => w.2.1) (fun w : SensoryActive.World => w.2.2) ∧
    ∃ m, eagerMachine = some m ∧ ¬ Core.NonFactorization.Factors SensoryActive.sensory
      (fun w => outcomes m (if w.2.2 then "True" else "False")) := by
  refine ⟨(SensoryActive.conditional_independence_does_not_give_lumpability blanket external internal).1,?_⟩
  have observed := frame_experiment
  cases h : eagerMachine with
  | none => simp [h] at observed
  | some m =>
    simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at observed
    refine ⟨m,rfl,Core.NonFactorization.NonTrivialFiber.not_factors
      ⟨(false,true,false),(false,true,true),SensoryActive.copy_same_sensory,?_⟩⟩
    change outcomes m "False" ≠ outcomes m "True"
    rw [observed.2.2.1,observed.2.2.2]
    decide

end Controls
end Mettapedia.GSLT.Control.AuthoredEvaluation.FrameView
