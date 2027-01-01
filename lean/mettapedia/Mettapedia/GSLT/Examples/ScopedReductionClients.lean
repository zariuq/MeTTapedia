module

public import Mettapedia.GSLT.Examples.ScopedPremiseCapture
public import Mettapedia.OSLF.MeTTaIL.ScopedRoot
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepControls
public import Mettapedia.OSLF.Formula
public import Mettapedia.OSLF.Framework.PremiseAwareOccurrence
public import Mettapedia.OSLF.Framework.SchematicReduction
public import Mettapedia.GSLT.Compilation.ContextualReferenceOnTheStep
public import Mettapedia.GSLT.Compilation.Uniform.ScopedCheckedStep
public import Mettapedia.GSLT.Compilation.Correctness.ScopedDecisions
public import Mettapedia.GSLT.LanguageDef.ScopedPatternMatrix
public import Mettapedia.GSLT.LanguageDef.GSLTILFibreExecution
public import Mettapedia.Machines.RefocusingAuthored
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas

/-!
# Controls for scoped conditional reduction

Use the same closed, well-sorted input in the endpoint interpreter, the
bounded formula checker, occurrence enumeration and the contextual search
frontier. Keep the legacy result visible alongside them. The compiler's
well-formedness check has its own, stricter scope discipline.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Mettapedia.GSLT.Examples.ScopedReductionClients

open Mettapedia.OSLF.MeTTaIL Syntax
open Engine (RelationEnv)
open ContextualStep (engineBasePremises)
open Mettapedia.OSLF.Framework.PremiseAwareOccurrence
open Mettapedia.OSLF.Framework.ScopedTypeSynthesis
open Mettapedia.OSLF.Formula
open ScopedPremiseCapture

/-- The disagreement is in the rule that copies the answer into a binder. -/
theorem scope_test :
    ReferenceStep.ruleAligned copy = false ∧ ReferenceStep.ruleAligned underLam = true := by
  decide +kernel

open ScopedReduction ReferenceStep in
/-- Every sufficient depth preserves the ambient binder. -/
theorem scoped_saturated (fuel : ℕ) :
    reducts language (fuel + 2) (lam source) = [lam preserved] := by
  let base := engineBasePremises RelationEnv.empty
  have rows : language.rewrites = [copy,underLam] := rfl
  have misses : matchRule underLam source = [] := by decide +kernel
  have lhs : matchRule copy (lam source) = [] := by decide +kernel
  have rhs : matchRule underLam (lam source) = [[("B",source)]] := by decide +kernel
  have pr : underLam.premises = [.congruence (.fvar "B") (.fvar "C")] := rfl
  have sub : applyBindingsMoved? (captureSites underLam) [("B",source)]
      (stepDepth (captureSites underLam) (.congruence (.fvar "B") (.fvar "C"))) (.fvar "B") = some source :=
    by decide +kernel
  have inner : rewriteAt base language (fuel + 1) source = [preserved] := by
    rw [rewriteAt,rows]
    simp only [List.flatMap_cons,List.flatMap_nil,applyRuleUsing,misses,List.append_nil]
    have pm : copy.premises = [.relationQuery "eq" [.fvar "X",.fvar "Y"]] := rfl
    simp only [pm,premisesUsing,premiseUsing,isBase,ite_true]
    decide +kernel
  change rewriteAt base language (fuel + 2) (lam source) = _
  rw [rewriteAt,rows]
  simp only [List.flatMap_cons,List.flatMap_nil,applyRuleUsing,lhs,rhs,List.append_nil,List.nil_append,
    pr,premisesUsing,premiseUsing,isBase,stepEndpoints,Bool.false_eq_true,ite_false,sub,
    Option.toList_some,inner]
  decide +kernel

/-- The only possible endpoint, even in the union over all depths. -/
theorem fixed_target (target : Pattern) :
    ReferenceStep.Fixed.Step RelationEnv.empty language (lam source) target ↔ target = lam preserved := by
  constructor
  · intro step
    obtain ⟨n,later⟩ := ScopedReduction.complete language _ step
    have listed : target ∈ ScopedReduction.reducts language (n+2) (lam source) := later _ (by omega)
    rw [scoped_saturated] at listed
    exact List.mem_singleton.mp listed
  · rintro rfl
    apply ScopedReduction.sound language _ (fuel := 2)
    decide +kernel

/-- At the original closed input the raw and scoped relations have disjoint answers. -/
theorem fixed_excludes_capture :
    ¬ ReferenceStep.Fixed.Step RelationEnv.empty language (lam source) (lam captured) := by
  rw [fixed_target]
  decide

open Compilation.Correctness.ScopedSearch in
/-- For this nonaligned rule the public, schematic step has exactly the
same target as the scoped fixed-input step. Absence of other targets
uses the local completeness certificate for this call. -/
theorem fixed_iff_schematic (target : Pattern) :
    ReferenceStep.Fixed.Step RelationEnv.empty language (lam source) target ↔
      ReferenceStep.Step RelationEnv.empty language (lam source) target := by
  rw [fixed_target]
  constructor
  · rintro rfl
    exact ⟨proof,reference_step⟩
  · rintro ⟨w,valid⟩
    have done : completeAt RelationEnv.empty language 4 (lam source) = true := by decide +kernel
    have listed := steps_complete RelationEnv.empty language done valid
    have unique : (steps RelationEnv.empty language 4 (lam source)).map Prod.snd = [lam preserved] :=
      by decide +kernel
    have seen := List.mem_map_of_mem (f := Prod.snd) listed
    rw [unique] at seen
    exact List.mem_singleton.mp seen

theorem scoped_in_all_spellings :
    ScopedReduction.reducts authored 2 (lam source) = [lam preserved] ∧
    core.map (fun lang => ScopedReduction.reducts lang 2 (lam source)) = some [lam preserved] := by
  decide +kernel

theorem scoped_root :
    ScopedReduction.rewriteStepWithPremises language source = [preserved] ∧
      ScopedReduction.applyRuleWithPremises language copy source = [preserved] := by
  decide +kernel

theorem scoped_normalization :
    ScopedReduction.normalizeFirst language 2 3 (lam source) = lam preserved := by decide +kernel

open Mettapedia.Machines.Refocusing in
/-- The refocusing strategy emits the scoped answer at every sufficient
budget. The captured term cannot occur among its successful emissions. -/
theorem scoped_refocusing (fuel : ℕ) :
    let strategy := Authored.queryEmission (engineBasePremises RelationEnv.empty) language
      (fuel + 1) (fun _ => none : Pattern → Option String)
    let results := (strategy.source QueryEmission.decompose).step (.pending (lam source))
    results = [.emitted (lam preserved)] ∧ QueryEmission.Term.emitted (lam captured) ∉ results := by
  dsimp only
  rw [Authored.queryEmission_source]
  change (ScopedReduction.reducts language (fuel + 2) (lam source)).map
      (QueryEmission.classify (Query := Pattern) (fun _ => none : Pattern → Option String)) = _ ∧
    _ ∉ (ScopedReduction.reducts language (fuel + 2) (lam source)).map _
  rw [scoped_saturated]
  constructor
  · rfl
  · intro member
    have same : (QueryEmission.Term.emitted (lam captured) : QueryEmission.Term Pattern Pattern String) =
        .emitted (lam preserved) := List.mem_singleton.mp member
    cases same

def observes (output : Pattern) : AtomCheck := fun _ t => t == lam output

theorem scoped_formulas :
    checkLang language (observes preserved) 2 (lam source) (.dia (.atom "result")) = .sat ∧
    checkLang language (observes captured) 2 (lam source) (.dia (.atom "result")) = .unsat ∧
    checkLangWithPred language (fun _ => []) (observes preserved) 2 (lam source) (.dia (.atom "result")) = .sat ∧
    checkLangWithPred language (fun _ => []) (observes captured) 2 (lam source) (.dia (.atom "result")) = .unsat := by
  decide +kernel

theorem scoped_occurrence :
    (rewriteAtOccurrences (engineBasePremises RelationEnv.empty) language 2 (lam source)).map
      (fun r => (r.ruleIndex, r.ruleName, r.alternativeIndex, r.target)) =
      [(1,"LamCong",0,lam preserved)] := by
  decide +kernel

theorem scoped_frontier :
    Compilation.ContextualReferenceOnTheStep.frontier RelationEnv.empty language (lam source,2) =
      [(lam source,3),(lam preserved,2)] := by
  decide +kernel

def article (output : Pattern) : Engine.ProofArticle :=
  { witness := source, result := output, exported := output, children := [] }

theorem scoped_article :
    ScopedReduction.checkProofArticleWithEnv RelationEnv.empty language 1 (article preserved) = true ∧
    ScopedReduction.checkProofArticleWithEnv RelationEnv.empty language 1 (article captured) = false := by
  decide +kernel

open LanguageDef.SortedRewriting in
/-- The compiler's current schema judgment gives a variable absent from
the matched side exactly one use depth. No choice of that depth satisfies
both the root query and the use of its output under the new binder. -/
theorem uniform_depth_conflict (scope : LanguageDef.EquationSemantics.BinderScope)
    (resultType : TypeExpr)
    (atQuery : captureContext scope (premiseContext copy) [] "Y" = some resultType) :
    ruleUseContext copy.left scope (instanceContext copy) [resultType] "Y" = none := by
  have root := (captureContext_eq_some atQuery).1.symm
  have missing : Match.captureDepth "Y" 0 copy.left = none := by decide +kernel
  simp [ruleUseContext, scopedUse, missing, root]

open Compilation.Uniform in
/-- The independently checked uniform compiler requires exact-depth uses of
outputs missing from the left side. Its checker refuses this presentation. -/
theorem uniform_scope_boundary :
    let signatures : List LogicRelationDecl := [{name := "eq", argTypes := [.base "Term", .base "Term"]}]
    WellFormedCheck.checkRuleWellFormed signatures language copy = false ∧
    CheckedStep.step? signatures RelationEnv.empty language source = none := by
  decide_cbv

open Mettapedia.GSLT.Examples.TypedPremiseOutput (term)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)

def checked (lang : LanguageDef.Source) (ambient : List TypeExpr) (fuel : ℕ) (subject : Pattern) :=
  Compilation.Uniform.ScopedCheckedStep.step? [{name := "eq", argTypes := [term,term]}]
    RelationEnv.empty lang FreeTypeContext.empty ambient term fuel subject

theorem checked_conclusion :
    let values := [("Y", Pattern.bvar 0),("X", .bvar 0)]
    Compilation.Uniform.RuleInstances.checkedReduct? language FreeTypeContext.empty [term]
      LanguageDef.EquationSemantics.BinderScope.empty copy values = some preserved ∧
    Compilation.Uniform.RuleInstances.checkedReduct? language FreeTypeContext.empty []
      LanguageDef.EquationSemantics.BinderScope.empty copy values = none := by
  decide +kernel

/-- In the right context the open subterm checks. At the root it is out
of scope. Wrapping it in the outer binder makes the full step check. -/
theorem checked_open :
    checked language [term] 1 source = some [preserved] ∧
    checked language [] 1 source = none := by
  decide_cbv

theorem checked_closed :
    checked language [] 2 (lam source) = some [lam preserved] ∧
    checked authored [] 2 (lam source) = some [lam preserved] := by
  decide_cbv

theorem checked_core : core.bind (fun lang => checked lang [] 2 (lam source)) = some [lam preserved] := by
  decide_cbv

def suppliedRule : RewriteRule :=
  { copy with premises := [.relationQuery "Deliver" [.fvar "X",.fvar "Y"]] }

def supplied : LanguageDef.Source := { language with «rewrites» := [suppliedRule] }

def provider (bad : Bool) : RelationEnv where
  tuples key _ := if key == "Deliver" then [[.bvar 0,.bvar 0], [.bvar 0, .bvar (if bad then 1 else 0)]] else []

def suppliedAnswers (bad : Bool) :=
  Compilation.Uniform.ScopedCheckedStep.step? [{name := "Deliver", argTypes := [term,term]}]
    (provider bad) supplied FreeTypeContext.empty [term] term 1 source

/-- Duplicate deliveries preserve occurrence counts. If one tuple introduces
an out-of-scope value, the checked query refuses the whole list. -/
theorem checked_provider :
    suppliedAnswers false = some [preserved,preserved] ∧
    ScopedReduction.reductsUsing (provider true) supplied 1 source = [preserved,lam (.bvar 2)] ∧
    suppliedAnswers true = none := by
  decide_cbv

theorem compiled_scoped (fuel : ℕ) :
    LanguageDef.MeTTaILPatternMatrixCompilation.Matrix.scopedRun
      (engineBasePremises RelationEnv.empty) language (fuel+2) (lam source) = [lam preserved] := by
  rw [LanguageDef.MeTTaILPatternMatrixCompilation.Matrix.scopedRun_eq]
  exact scoped_saturated fuel

open LanguageDef.GSLTIL LanguageDef.GSLTIL.FibreExecution in
/-- The command language's fibre operation retains the two supplied
alternatives and cannot return the captured one. -/
theorem guest_scope (stage target : Pattern) :
    (theory stage (ScopedReduction.rewriteStepWithPremisesUsing (provider false) supplied)).Step
      (atPattern stage source) target ↔ target = atPattern stage preserved := by
  rw [step_at_iff]
  have listed : ScopedReduction.rewriteStepWithPremisesUsing (provider false) supplied source =
      [preserved,preserved] := by decide +kernel
  simp [listed]

/-! ## Fixed guard input versus a transported request -/

open Mettapedia.OSLF.Framework.SchematicReduction

def inspectRule : RewriteRule :=
  { copy with
    name := "Inspect"
    «bindings» := none
    typeContext := [("X", .base "Term")]
    premises := [.relationQuery "InspectUnder" [lam (.fvar "X")]]
    right := .fvar "X" }

def inspectLanguage : LanguageDef.Source := { language with «rewrites» := [inspectRule, underLam] }

def inspectEnv (index : Nat) : RelationEnv where
  tuples key args := if key == "InspectUnder" && args == [lam (.bvar index)] then [args] else []

/-- In the literal contract the query argument `λy.X` receives the raw
value #0. Both rules pass the historical raw-versus-literal check. -/
theorem literal_guard :
    inspectLanguage.rewrites.all ReferenceStep.ruleAligned = true ∧
    ScopedReduction.reductsUsing (inspectEnv 0) inspectLanguage 2 (lam source) = [lam (.bvar 0)] ∧
    ScopedReduction.reductsUsing (inspectEnv 1) inspectLanguage 2 (lam source) = [] := by
  decide +kernel

/-- The framed contract transports the ambient variable across the
query's binder. A failed shallow search is not a negative answer. -/
theorem transported_guard :
    schematicStep? (inspectEnv 1) inspectLanguage 0 (lam source) (lam (.bvar 0)) = none ∧
    schematicStep? (inspectEnv 1) inspectLanguage 4 (lam source) (lam (.bvar 0)) = some true ∧
    schematicStep? (inspectEnv 0) inspectLanguage 4 (lam source) (lam (.bvar 0)) = some false := by
  decide +kernel

theorem literal_not_schematic :
    ReferenceStep.Fixed.Step (inspectEnv 0) inspectLanguage (lam source) (lam (.bvar 0)) ∧
    ¬ ReferenceStep.Step (inspectEnv 0) inspectLanguage (lam source) (lam (.bvar 0)) := by
  constructor
  · apply ScopedReduction.sound inspectLanguage _ (fuel := 2)
    rw [literal_guard.2.1]
    exact List.mem_singleton_self _
  · rw [schematicStep_exact _ _ transported_guard.2.2]
    decide

theorem schematic_guard_formula :
    checkSchematicUsing (inspectEnv 1) inspectLanguage (fun _ t => t == lam (.bvar 0)) 4 (lam source)
      (.dia (.atom "result")) = .sat := by
  decide +kernel

end Mettapedia.GSLT.Examples.ScopedReductionClients

namespace Mettapedia.OSLF.MeTTaIL.ScopedReduction.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax ReferenceStepControls

/-- A scoped premise may bind a parameter, and a quantified element retains
the depth of its collection when it is stepped beneath two binders. -/
theorem explicit_and_quantified :
    reducts (lambdaWith lamScoped) 2 underBinder = [lam (.bvar 0)] ∧
    reducts (parameterLanguage underTwo) 2 boundBag = [ok] ∧
    reducts (parameterLanguage inPlace) 2 (.apply "Top" [.collection .hashBag [.bvar 0] none]) = [] := by
  decide +kernel

theorem lowering_closed :
    reducts compoundLanguage 2 closedUnder = [lam (.apply "H" [.apply "c" []])] := by
  decide +kernel

/-- Escaping a live binder is impossible at any depth. -/
theorem lowering_would_escape (fuel : ℕ) : reducts compoundLanguage fuel boundUnder = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun t member =>
    bound_under_no_step t (sound compoundLanguage _ member)

end Mettapedia.OSLF.MeTTaIL.ScopedReduction.Controls
