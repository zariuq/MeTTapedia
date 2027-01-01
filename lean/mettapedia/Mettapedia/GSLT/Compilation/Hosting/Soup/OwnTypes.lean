module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Markings
public import Mettapedia.GSLT.LanguageDef.SortedStepCompleteness

/-!
# The types of the rewrites

If a definition types its rewrites (`TypesRedexesAt`, which is computed from it), then

* what a transform makes of closed atoms is closed (`keeps_of_types`, `keeps_of_marking_types`): a program that starts
  with closed atoms needs no types to have closed atoms only;
* the steps of `ownTheory` are the sorted steps of the definition (`own_iff_object`), those of `objectGSLT`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (EqualAt)

/-- The evaluator of conditions that has no answers. It is enough for rewrites without conditions. -/
def noAnswers : BasePremiseEvaluator := fun _ _ _ => []

theorem noAnswers_sorted (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (free : FreeTypeContext) :
    SortedEvaluator signatures noAnswers language free where
  freshness member := absurd member List.not_mem_nil
  relationQuery _ member := absurd member List.not_mem_nil

section Types

variable {language : LanguageDef.Source} {sort member unit : String} {reactions : List ReactionShape}
  {signatures : List LogicRelationDecl} {contexts : Set (List TypeExpr)}

/-- **A step from a closed term goes to a closed term.** -/
theorem closed_of_step {base : BasePremiseEvaluator}
    (types : TypesRedexesAt signatures language FreeTypeContext.empty contexts (.base sort))
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (evaluator : SortedEvaluator signatures base language FreeTypeContext.empty) (empty : [] ∈ contexts)
    {source target : Pattern} (closed : Closed language sort source) (step : Step base language source target) :
    Closed language sort target :=
  sortedStep_preserves ((types.step_iff_sortedStep valid choice evaluator empty closed).mp step)

/-- The same constructors have the same closed terms. -/
theorem closed_terms {other : LanguageDef.Source} (terms : other.terms = language.terms) {term : Pattern} :
    Closed other sort term ↔ Closed language sort term := by
  unfold Closed OpenPatternWellSorted
  exact and_congr ⟨fun typed => typed.of_terms_subset (by rw [terms]),
    fun typed => typed.of_terms_subset (by rw [terms])⟩ Iff.rfl

/-- **What a transform makes of closed atoms is closed**, if the rewrites that are read as transforms are typed, in a
definition `typed` with the same constructors, where each has the same two sides and the types of its variables. -/
theorem keeps_of_types (own : OwnSpace language sort unit reactions) {typed : LanguageDef.Source}
    (terms : typed.terms = language.terms)
    (rewrites : ∀ rewrite ∈ language.rewrites, rewrite.premises = [] → ∃ other ∈ typed.rewrites,
      other.premises = [] ∧ other.left = rewrite.left ∧ other.right = rewrite.right)
    (types : TypesRedexesAt signatures typed FreeTypeContext.empty contexts (.base sort))
    (valid : typed.validate = []) (choice : CollectionChoiceDeterministic typed) (empty : [] ∈ contexts) :
    ∀ reaction ∈ reactions, ∀ {taken made : List Pattern}, LanguageSteps.Takes reaction.take reaction.make taken made →
      (∀ term ∈ taken, Closed language sort term) → ∀ term ∈ made, Closed language sort term := by
  intro reaction known taken made fits closed
  have go : ∀ {source target : Pattern}, Closed language sort source → Step noAnswers typed source target →
      Closed language sort target := fun closed step => (closed_terms terms).mp (closed_of_step types valid choice
    (noAnswers_sorted signatures typed _) empty ((closed_terms terms).mpr closed) step)
  obtain ⟨rewrite, listed, reads⟩ := own.listed reaction known
  obtain ⟨other, listed, free, one, two⟩ := rewrites rewrite listed reads.free
  have bagged := own.parallel.bagged
  cases reads.form with
  | beside rest _ left right fresh =>
    obtain ⟨still, order, step⟩ := LanguageSteps.bag_fires (base := noAnswers) listed free (one.trans left)
      (two.trans right) fresh fits
      (others := []) (members := taken) (by simp)
    obtain rfl := order.eq_nil
    have there := go ((bag_closed bagged).mpr closed) step
    rw [List.append_nil] at there
    exact (bag_closed bagged).mp there
  | one _ left right =>
    rw [left, right, ← one, ← two] at fits
    obtain ⟨source, target, rfl, rfl, step⟩ := LanguageSteps.one_fires (base := noAnswers) listed free fits
    intro term inside
    rw [List.mem_singleton.mp inside]
    exact go (closed source (List.mem_singleton_self _)) step
  | whole _ left right =>
    rw [right, ← two] at fits
    obtain ⟨target, rfl, step⟩ := LanguageSteps.closed_fires (base := noAnswers) listed free (one.trans left) fits
    intro term inside
    rw [List.mem_singleton.mp inside]
    exact go ((bag_closed bagged).mpr closed) step

/-- The same for the tokens of a marking. -/
theorem keeps_of_marking_types (own : OwnMarkings language sort member reactions)
    (types : TypesRedexesAt signatures language FreeTypeContext.empty contexts (.base sort))
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language) (empty : [] ∈ contexts) :
    ∀ reaction ∈ reactions, ∀ {taken made : List Pattern}, LanguageSteps.Takes reaction.take reaction.make taken made →
      (∀ term ∈ taken, Closed language member term) → ∀ term ∈ made, Closed language member term := by
  intro reaction known taken made fits closed
  obtain ⟨rewrite, listed, free, rest, _, left, right, fresh⟩ := own.listed reaction known
  obtain ⟨still, order, step⟩ := LanguageSteps.bag_fires (base := noAnswers) listed free left right fresh fits
    (others := []) (members := taken) (by simp)
  obtain rfl := order.eq_nil
  have there := closed_of_step types valid choice (noAnswers_sorted signatures language _) empty
    ((bag_closed own.bagged).mpr closed) step
  rw [List.append_nil] at there
  exact (bag_closed own.bagged).mp there

/-- **The steps of a definition that types its rewrites are its sorted steps**, those of `objectGSLT`. -/
theorem own_iff_object {base : BasePremiseEvaluator}
    (types : TypesRedexesAt signatures language FreeTypeContext.empty contexts (.base sort))
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (evaluator : SortedEvaluator signatures base language FreeTypeContext.empty) (empty : [] ∈ contexts)
    (first second : ObjectTerm language [] (.base sort)) :
    (ownTheory base language sort).Step first second ↔
      (objectGSLT base language [] (.base sort)).Step first second := by
  constructor
  · rintro ⟨source, target, starts, step, ends⟩
    have here : Closed language sort source := (sortedPath_carrier_iff starts).mp first.2
    have there : Closed language sort target := (sortedPath_carrier_iff ends).mpr second.2
    exact ⟨⟨source, here⟩, ⟨target, there⟩, (objectEquations_iff _ _).mpr starts,
      (types.step_iff_sortedStep valid choice evaluator empty here).mp step, (objectEquations_iff _ _).mpr ends⟩
  · rintro ⟨source, target, starts, step, ends⟩
    exact ⟨source.1, target.1, (objectEquations_iff _ _).mp starts, step_of_sortedStep step,
      (objectEquations_iff _ _).mp ends⟩

end Types

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
