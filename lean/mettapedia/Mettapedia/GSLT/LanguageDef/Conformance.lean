module

public import Mettapedia.GSLT.LanguageDef.SortedStepCompleteness
public import Mettapedia.GSLT.LanguageDef.ClosedTermChecker
public import Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplines
public import Mettapedia.OSLF.MeTTaIL.RootQueries

/-!
# Conformance: closed terms keep their sort, match without junk, and are the only terms admitted

A term **conforms** at a sort of a language when it is a closed term of that sort (`WellSorted.ClosedTermWellSorted`):
sorted from the grammar in the empty free context, without metavariables, pending substitutions or open collections,
with canonical binder metadata, and in scope. Conformance at a sort is decided by the existing checker
(`checkClosedTerm_eq_true_iff`).

* **Subject reduction.** A sorted step from a closed term of a sort reaches a closed term of that sort
  (`ClosedTermWellSorted.of_sortedStep`). On a validated presentation that types its redexes, the step of the language
  from a closed term is the sorted step at its sort, so it too keeps the sort (`ClosedTermWellSorted.of_step`), and so
  does the public reference step for rules with local agreement (`ClosedTermWellSorted.of_referenceStep`),
  in particular direct rules (`ClosedTermWellSorted.of_directStep`), or a scoped proof with supplied
  inputs and stationary replies (`ClosedTermWellSorted.of_alignedStep`).
* **Matched closed data is no junk.** Under a typed premise-free row, a reference match of an object term binds every
  variable of the row to a sorted value and every rest of its right side to a closed collection (`sorted_of_matchRule`);
  so the declared reading of a declaration that reads by capture is the scope-correct applier's there, and does not
  fail (`declaredReduct?_of_matchRule`).
* **The entry.** A term is admitted at a sort exactly when it is a closed term of that sort (`admit`,
  `admit_eq_ok_iff`); any other term is refused as ill-formed, and nothing is stepped from it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Conformance

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.Framework.ConstructorCategory (LangSort)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)

/-! ## Deciding conformance -/

/-- **The closed-term checker is exact**: it accepts a term at a sort iff the term is a closed term of that sort. -/
theorem checkClosedTerm_eq_true_iff {language : LanguageDef.Source} {sort : LangSort language} {term : Pattern} :
    checkClosedTerm language sort term = true ↔ ClosedTermWellSorted language sort term := by
  refine ⟨checkClosedTerm_sound, fun ⟨typed, ground, canonical, object, safe⟩ => ?_⟩
  simp only [checkClosedTerm, Bool.and_eq_true]
  exact ⟨⟨⟨⟨(checkHasType_eq_true_iff object).mpr typed, ground⟩, canonical⟩, object⟩, safe⟩

instance (language : LanguageDef.Source) (sort : LangSort language) : DecidablePred (ClosedTermWellSorted language sort) :=
  fun _ => decidable_of_iff _ checkClosedTerm_eq_true_iff

end Mettapedia.GSLT.LanguageDef.Conformance

namespace Mettapedia.GSLT.LanguageDef.WellSorted

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.ConstructorCategory (LangSort)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)

/-- A closed term is an object term of its sort in the empty contexts. -/
theorem ClosedTermWellSorted.openWellSorted {language : LanguageDef.Source} {sort : LangSort language} {term : Pattern}
    (closed : ClosedTermWellSorted language sort term) :
    OpenPatternWellSorted language FreeTypeContext.empty [] (.base sort.1) term :=
  ⟨closed.1, closed.2.2.1, closed.2.2.2.1, closed.2.2.2.2⟩

/-- An object term of a declared sort in the empty contexts is a closed term of that sort. -/
theorem ClosedTermWellSorted.of_openWellSorted {language : LanguageDef.Source} {sort : LangSort language} {term : Pattern}
    (object : OpenPatternWellSorted language FreeTypeContext.empty [] (.base sort.1) term) :
    ClosedTermWellSorted language sort term :=
  ⟨object.1, ground_of_closed_sorting object.1 object.2.2.1 object.2.2.2, object.2.1, object.2.2.1, object.2.2.2⟩

/-! ## Subject reduction -/

/-- **A sorted step from a closed term reaches a closed term** of the sort it steps at. -/
theorem ClosedTermWellSorted.of_sortedStep {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {sort : LangSort language} {source target : Pattern}
    (step : SortedStep base language FreeTypeContext.empty [] (.base sort.1) source target) :
    ClosedTermWellSorted language sort target :=
  .of_openWellSorted (sortedStep_preserves step)

/-- **On a validated presentation that types its redexes, the step of the language keeps closed terms at their
sort**: from a closed term it is the sorted step at the term's sort. -/
theorem ClosedTermWellSorted.of_step {signatures : List LogicRelationDecl} {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (evaluator : SortedEvaluator signatures base language FreeTypeContext.empty)
    {contexts : Set (List TypeExpr)} (presentation : TypesRedexes signatures language FreeTypeContext.empty contexts)
    (closedContext : [] ∈ contexts) {sort : LangSort language} {source target : Pattern}
    (closed : ClosedTermWellSorted language sort source)
    (step : Mettapedia.OSLF.MeTTaIL.ContextualStep.Step base language source target) :
    ClosedTermWellSorted language sort target :=
  .of_sortedStep ((step_iff_sortedStep valid choice evaluator presentation closedContext closed.openWellSorted).mp step)

section Reference

open Mettapedia.OSLF.MeTTaIL.ReferenceStep

variable {signatures : List LogicRelationDecl}
    {relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv} {language : LanguageDef.Source}
    (profile : ReferenceProfile language) (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language)
    (evaluator : SortedEvaluator signatures (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises relEnv)
      language FreeTypeContext.empty)
    {contexts : Set (List TypeExpr)} (presentation : TypesRedexes signatures language FreeTypeContext.empty contexts)
    (closedContext : [] ∈ contexts) {sort : LangSort language} {source target : Pattern}
    (closed : ClosedTermWellSorted language sort source)

include profile valid choice evaluator presentation closedContext closed

/-- A scoped proof preserves the sort when the requests have fixed
inputs and all replies can be read at their receiving occurrences. -/
theorem ClosedTermWellSorted.of_alignedStep {w : Witness}
    (aligned : Fixed.Aligned language w) (step : StepValid relEnv language source w target) :
    ClosedTermWellSorted language sort target :=
  .of_step valid choice evaluator presentation closedContext closed
    ((contextualStep_iff_step relEnv language profile).mpr
      ⟨w,(Fixed.valid_iff relEnv aligned closed.2.2.1).mpr step⟩)

/-- It suffices to compare each rule at this subject. For example
RootQueries.reading derives the condition from declared columns and
a provider that echoes supplied arguments. -/
theorem ClosedTermWellSorted.of_referenceStep (same : LocalReading relEnv language source)
    (step : Step relEnv language source target) : ClosedTermWellSorted language sort target := by
  obtain ⟨w,h⟩ := step
  exact ClosedTermWellSorted.of_step valid choice evaluator presentation closedContext closed
    ((contextualStep_iff_step relEnv language profile).mpr ⟨w,same.iff.mpr h⟩)

/-- For direct declarations the necessary agreement follows from the
source syntax and the canonical spelling of the closed input alone. -/
theorem ClosedTermWellSorted.of_directStep (direct : MatchedOccurrences.Direct language)
    (step : Step relEnv language source target) : ClosedTermWellSorted language sort target :=
  ClosedTermWellSorted.of_referenceStep profile valid choice evaluator presentation closedContext closed
    (LocalReading.direct profile direct _ closed.2.2.1) step

end Reference

end Mettapedia.GSLT.LanguageDef.WellSorted

namespace Mettapedia.GSLT.LanguageDef.Conformance

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.Framework.ConstructorCategory (LangSort)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting

/-! ## Matched closed data is no junk -/

/-- **Matching an object term delivers sorted values and spliced rests.** Under a premise-free row that matching
sorts (`MatchSorted`), whose left side reads by capture, every reference match of an object term of the row's type
binds each variable of the row's instances to an object term of its declared sort in its scope, and each rest of the
right side to a closed collection: no right-side name is left unbound and no rest holds anything else. -/
theorem sorted_of_matchRule {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {contexts : Set (List TypeExpr)} {rule : RewriteRule} {scope : Mettapedia.GSLT.LanguageDef.EquationSemantics.BinderScope}
    {type : TypeExpr} (sorts : MatchSorted signatures language FreeTypeContext.empty contexts rule scope type)
    (premiseFree : rule.premises = []) (byCapture : Mettapedia.OSLF.MeTTaIL.ReferenceStep.leftByCapture rule = true)
    (closedContext : [] ∈ contexts) {source : Pattern}
    (object : OpenPatternWellSorted language FreeTypeContext.empty [] type source) {bindings : Bindings}
    (matched : bindings ∈ Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule rule source) :
    Mettapedia.GSLT.LanguageDef.EquationSemantics.SortedBindings language FreeTypeContext.empty [] scope
        (instanceContext rule) bindings ∧
      RestsSpliced rule.right bindings := by
  rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule_eq_matchPattern byCapture,
    Mettapedia.OSLF.MeTTaIL.MatchSpec.matchPattern_iff_matchRel] at matched
  have state := PremiseState.of_match valid choice sorts.typed.left matched object
  have sameContext : premiseContext rule = instanceContext rule := by
    rw [CaptureDeclaredAgreement.instanceContext_of_premiseFree premiseFree]
    unfold premiseContext
    rw [premiseFree]
    simp
  rw [← sameContext] at state
  exact sorts.final_sorted closedContext (by simpa [premiseFree] using state)

/-- **On object terms the two readings of a declaration that reads by capture agree, and the declared reading does
not fail**: on a reference match of an object term under a premise-free row typed against its declaration, the
declared reduct at the support of the bindings is the scope-correct applier's. -/
theorem declaredReduct?_of_matchRule {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {contexts : Set (List TypeExpr)} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : Mettapedia.GSLT.LanguageDef.EquationSemantics.BinderScope} {type : TypeExpr}
    (sorts : MatchSorted signatures language FreeTypeContext.empty contexts rule scope type)
    (typed : Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping.DeclaredTyping language rule spec scope type)
    (premiseFree : rule.premises = []) (declared : rule.bindings = some spec)
    (reads : Mettapedia.OSLF.MeTTaIL.ReferenceStep.readsByCapture rule = true)
    (byCapture : Mettapedia.OSLF.MeTTaIL.ReferenceStep.leftByCapture rule = true)
    (closedContext : [] ∈ contexts) {source : Pattern}
    (object : OpenPatternWellSorted language FreeTypeContext.empty [] type source) {bindings : Bindings}
    (matched : bindings ∈ Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule rule source) :
    Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.declaredReduct? rule spec
        (Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSites rule)
        (Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.support
          (Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSites rule) bindings) bindings =
      some (applyBindingsScoped (Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSites rule) bindings 0 rule.right) := by
  obtain ⟨sortedBindings, spliced⟩ :=
    sorted_of_matchRule valid choice sorts premiseFree byCapture closedContext object matched
  exact Mettapedia.OSLF.MeTTaIL.ReferenceStep.declaredReduct?_of_readsByCapture declared reads
    (Mettapedia.OSLF.MeTTaIL.ReferenceStep.coverRight_of_declaredTyping typed sortedBindings spliced)

/-! ## The entry -/

/-- A term refused at the entry. -/
inductive Refusal where
  /-- The term is no closed term of the sort it was offered at. -/
  | illFormed (term : Pattern)
  deriving Repr, DecidableEq

/-- **The entry**: a term offered at a sort is admitted when it is a closed term of that sort, and refused as
ill-formed otherwise. Only admitted terms are stepped. -/
def admit (language : LanguageDef.Source) (sort : LangSort language) (term : Pattern) :
    Except Refusal (ClosedTerm language sort) :=
  if checked : checkClosedTerm language sort term = true then .ok ⟨term, checkClosedTerm_sound checked⟩
  else .error (.illFormed term)

/-- **The entry admits exactly the closed terms of the sort.** -/
theorem admit_eq_ok_iff {language : LanguageDef.Source} {sort : LangSort language} {term : Pattern} :
    (∃ admitted, admit language sort term = .ok admitted) ↔ ClosedTermWellSorted language sort term := by
  constructor
  · rintro ⟨admitted, admitted_eq⟩
    unfold admit at admitted_eq
    split at admitted_eq
    · rename_i checked
      exact checkClosedTerm_sound checked
    · cases admitted_eq
  · intro closed
    exact ⟨⟨term, closed⟩, by simp [admit, checkClosedTerm_eq_true_iff.mpr closed]⟩

/-- **Any other term is refused as ill-formed.** -/
theorem admit_eq_error_iff {language : LanguageDef.Source} {sort : LangSort language} {term : Pattern} :
    admit language sort term = .error (.illFormed term) ↔ ¬ ClosedTermWellSorted language sort term := by
  rw [← checkClosedTerm_eq_true_iff]
  unfold admit
  split <;> simp_all

end Mettapedia.GSLT.LanguageDef.Conformance
