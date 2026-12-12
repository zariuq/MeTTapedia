module

public import Mettapedia.GSLT.Compilation.Uniform.AuthoredSortedGSLT
public import Mettapedia.GSLT.Corpus.UnivAlg

@[expose] public section

/-!
# Controls: the checks of the compiled GSLT

* **Negative: ρ at bags of names.** ρ's bag congruence `ParCong` matches bags of names, at which it has no typing
  (`TypedCorrespondenceModules.parCong_matches_names`). The check of typed redexes refuses ρ at that sort
  (`rho_nameBags_refused`), as the definition does (`TypedEquationsProcessCalculi.rho_untyped_at_nameBags`).
* **Positive: no stricter than the definition.** ρ with the step `@(*n) ~> n` of names passes the checks at the
  processes (`rhoNames_accepted`): that step fires only at names, a sort the run from a process does not step at, and
  the run from a process reads the processes alone (`rhoNames_stepSorts`).
* **Negative: an authored equation with binder display names is untyped.** π's restriction exchange, as authored,
  has no rule typing in either orientation (`pi_exchange_untyped`): its sides carry binder display names, and a rule
  typing asks canonical binder metadata of the produced side. So the authored presentation's own sorted equation
  theory has no instance of it, while the canonical presentation, which the compiler reads, has the exchange under its
  declaration (`DeclaredExchangeControls.exchange_instance`).
* **Negative: a supply short of the labels.** An equation of the universal algebra tower has a name on one side only,
  which its converse chooses, so the empty supply is refused (`univAlg_emptySupply_refused`) and the supply of the
  constructors' labels accepted (`univAlg_labelSupply_accepted`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.CompiledGSLTControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open CompiledGSLT (checks checkSuppliesChoices)
open TypesRedexesCheck (stepSorts checkTypesRedexesOn)
open TypedCorrespondenceModules (procSort nameSort)
open TypedCorrespondenceProcessCalculi (rhoNames)
open Mettapedia.GSLT.Corpus (rho univAlg pi)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RuleTyping)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)

/-- **Negative: ρ is refused at bags of names**, by the check of typed redexes: `ParCong` matches there untyped. -/
theorem rho_nameBags_refused :
    checkTypesRedexesOn [] rho (stepSorts rho (.collection .hashBag nameSort)) = false ∧
      checks [] rho (.collection .hashBag nameSort) [] = false := by
  decide_cbv

/-- **Positive: ρ with a step of names passes at the processes**, the run from a process reading the processes
alone. -/
theorem rhoNames_accepted : checks [] rhoNames procSort [] = true := by decide_cbv

theorem rhoNames_stepSorts : stepSorts rhoNames procSort = [procSort] := by decide_cbv

/-- **Negative: π's authored restriction exchange has no rule typing**, in either orientation: both its sides carry
binder display names. -/
theorem pi_exchange_untyped : ∀ e ∈ pi.equations, e.name = "RestrictionExchange@0" →
    ∀ (orientation : Orientation) (scope : BinderScope) (type : TypeExpr),
      ¬ RuleTyping pi (orientedRule e orientation) scope type := by
  have named : ∀ e ∈ pi.equations, e.name = "RestrictionExchange@0" →
      e.left.hasCanonicalBinderMetadata = false ∧ e.right.hasCanonicalBinderMetadata = false := by
    decide +kernel
  intro e member exchange orientation scope type typed
  have canonical := typed.canonical
  cases orientation
  · rw [show (orientedRule e .forward).right = e.right from rfl, (named e member exchange).2] at canonical
    cases canonical
  · rw [show (orientedRule e .reverse).right = e.left from rfl, (named e member exchange).1] at canonical
    cases canonical

/-- **Negative: the empty supply is refused** for the universal algebra tower, whose converses choose names. -/
theorem univAlg_emptySupply_refused : checkSuppliesChoices univAlg [] = false := by decide_cbv

/-- **Positive: the supply of the constructors' labels is accepted.** -/
theorem univAlg_labelSupply_accepted : checkSuppliesChoices univAlg (univAlg.terms.map (·.label)) = true := by
  decide_cbv

end Mettapedia.GSLT.Compilation.Uniform.CompiledGSLTControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck.matchesAt_of_match
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck.stepSortsIn_of_check
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck.typesRedexesOn_of_check
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck.typesRedexesAt_of_check
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck.mem_stepSorts
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT.onObjects_of_check
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT.suppliesChoices_iff_check
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT.bindersClosed_of_check
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT.referenceProfile_iff_check
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT.openPatternWellSorted_eraseBinderMetadata
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT.rowSorted_of_terms
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT.RunsAsSortedGSLT.reached_rows
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT.compile_correct
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT.compile_correct_at
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.rho_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi.ccs_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLTControls.rho_nameBags_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLTControls.rhoNames_accepted
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLTControls.rhoNames_stepSorts
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLTControls.univAlg_emptySupply_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLTControls.univAlg_labelSupply_accepted
#print axioms Mettapedia.GSLT.Compilation.Uniform.AuthoredSortedGSLT.sortedStepAt_of_rules
#print axioms Mettapedia.GSLT.Compilation.Uniform.AuthoredSortedGSLT.sortedStep_eraseBinderMetadata
#print axioms Mettapedia.GSLT.Compilation.Uniform.AuthoredSortedGSLT.pi_sortedStep_authored
#print axioms Mettapedia.GSLT.Compilation.Uniform.AuthoredSortedGSLT.ambientNu_sortedStep_authored
#print axioms Mettapedia.GSLT.Compilation.Uniform.CompiledGSLTControls.pi_exchange_untyped
