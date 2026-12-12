module

public import Mettapedia.GSLT.Compilation.Hosting.Limits.Decision
public import Mettapedia.GSLT.Compilation.Hosting.LimitsControls
public import Mettapedia.GSLT.Compilation.Hosting.Limits.Undecidable
public import Mettapedia.GSLT.Compilation.Hosting.Limits.FlatRootControl
public import Mettapedia.GSLT.Compilation.Hosting.Limits.Uniformity
public import Mettapedia.GSLT.Compilation.Hosting.Limits.MayGrade

/-!
# The limits of structural hosting

`Limits` collects the theorems on what a hosting cannot do, each field one theorem.

* **Decision** (`Limits.Decision`). A weak correspondence into a target whose successors are listed, at every state
  related to a source state, by a function computable on codes, with computable data (a computable related state for
  every source term, `related` and `shows` decidable on codes, `potential` computable on codes), decides the one-step
  relation of its source (`decidable`, `decidableSteps`). For a strict correspondence, a computable related state, the
  successors of those states and a decidable `shows` are enough (`strict`, `strictSteps`). When the codes of both sides
  are encodings, a computable related state follows from a decidable `related` (`encoded`).
* **Each hypothesis is needed** (`LimitsControls`): for each hypothesis, a weak correspondence meets the others and
  its source has a one-step relation that is not decidable (`listsNeeded`, `relatedNeeded`, `showsNeeded`,
  `potentialNeeded`, `hostNeeded`).
* **Undecidable sources** (`Limits.Undecidable`). The language of `LanguageClasses.undecidable_steps` has no hosting
  with computable data on any target with computable successor lists (`unhosted`; strict case `strictUnhosted`), in
  particular on the reference step of a language whose premises never ask the step (`noStepPremises`), such as the
  ground program `A ~> B` (`groundSuccessors`, `ground`).
* **The may grade** (`mayGrade`): a presentation that `ModuleProgram.compileAt` accepts is hosted in the may sense, and
  when the moves of its object terms are not decidable on codes it has no weak correspondence with computable data
  into any target with computable successor lists. The compiler accepts such a presentation, with no relation
  environment (`Limits.MayGrade`): the module of judgments of partial recursive functions (`judgmentsAccepted`), where
  the judgment that a code halts moves to `true` exactly when the code halts (`judgmentSteps`), so its moves are not
  decidable (`judgmentsUndecidable`, `mayGradeJudgments`).
* **The hypotheses hold together** (`flatRoot`, `Limits.FlatRootControl`): the flat root hosting of the ground program
  meets every hypothesis of `decidable`.
* **Uniformity** (`Limits.Uniformity`): uniform translations and parallel-is-union relations agree under stated
  conditions (`uniform`, `uniformParallelIsUnion`) and differ by the success clauses (`notUniform`); the separation in
  the hosting theory's terms (`separation`, `separationRho`, `separationBag`, `characteristic`); composability for the
  soup, bag and restriction hostings (`rho`, `bag`, `restriction`, `occurrencesApart`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Limits

open Mettapedia.Computability
open Mettapedia.GSLT
open Mettapedia.GSLT.ComputabilityClasses
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)

/-! ## Each hypothesis is needed, as one statement per hypothesis -/

/-- **Successor lists are needed.** The fuel hosting has computable data and a finitely branching target, its target's
successors are listed at the related states by no function computable on codes, and its source is not decidable. -/
theorem lists_needed :
    ComputableData Controls.fuelHosting ∧ (∀ t : fuelTheory.Term, {t' | fuelTheory.Step t t'}.Subsingleton) ∧
      (¬ ∃ next : fuelTheory.Term → List fuelTheory.Term, CodeComputable next ∧
        ∀ ⦃a : haltingTheory.Term⦄ ⦃t : fuelTheory.Term⦄, Controls.fuelHosting.related a t →
          ∀ t', t' ∈ next t ↔ fuelTheory.Step t t') ∧
      ¬ DecidableSteps haltingTheory :=
  ⟨⟨⟨_, Controls.fuelHosting_host.1, Controls.fuelHosting_host.2⟩, Controls.fuelHosting_related_decidable,
    Controls.fuelHosting_shows_decidable, Controls.fuelHosting_potential_computable⟩,
    Controls.fuelTheory_branching, Controls.fuel_no_lists, haltingTheory_not_decidable⟩

/-- **`related` is needed.** The mark hosting meets every other hypothesis, its `related` is not decidable on codes,
and its source is not decidable. -/
theorem related_needed :
    ComputableSuccessors Controls.markTheory ∧
      (∃ host : haltingTheory.Term → Controls.markTheory.Term, CodeComputable host ∧
        ∀ a, Controls.markHosting.related a (host a)) ∧
      DecidableOnCodes Controls.markHosting.shows ∧ CodeComputable₂ Controls.markHosting.potential ∧
      ¬ DecidableOnCodes Controls.markHosting.related ∧ ¬ DecidableSteps haltingTheory :=
  ⟨Controls.markTheory_successors, ⟨_, Controls.markHosting_host.1, Controls.markHosting_host.2⟩,
    Controls.markHosting_shows_decidable, Controls.markHosting_potential_computable,
    Controls.mark_related_not_decidable, haltingTheory_not_decidable⟩

/-- **`shows` is needed.** The choice hosting is strict and meets every other hypothesis, its `shows` is not
decidable on codes, and its source is not decidable. -/
theorem shows_needed :
    ComputableSuccessors Controls.markTheory ∧ Strict Controls.choiceHosting ∧
      (∃ host : Controls.choiceTheory.Term → Controls.markTheory.Term, CodeComputable host ∧
        ∀ a, Controls.choiceHosting.related a (host a)) ∧
      DecidableOnCodes Controls.choiceHosting.related ∧ CodeComputable₂ Controls.choiceHosting.potential ∧
      ¬ DecidableOnCodes Controls.choiceHosting.shows ∧ ¬ DecidableSteps Controls.choiceTheory :=
  ⟨Controls.markTheory_successors, Controls.choiceHosting_strict,
    ⟨_, Controls.choiceHosting_host.1, Controls.choiceHosting_host.2⟩, Controls.choiceHosting_related_decidable,
    Controls.choiceHosting_potential_computable, Controls.choice_shows_not_decidable,
    Controls.choiceTheory_not_decidable⟩

/-- **`potential` is needed.** The search hosting meets every other hypothesis, its potential is not computable on
codes, and its source is not decidable. -/
theorem potential_needed :
    ComputableSuccessors Controls.searchTheory ∧
      (∃ host : Controls.loopTheory.Term → Controls.searchTheory.Term, CodeComputable host ∧
        ∀ a, Controls.searchHosting.related a (host a)) ∧
      DecidableOnCodes Controls.searchHosting.related ∧ DecidableOnCodes Controls.searchHosting.shows ∧
      ¬ CodeComputable₂ Controls.searchHosting.potential ∧ ¬ DecidableSteps Controls.loopTheory :=
  ⟨Controls.searchTheory_successors, ⟨_, Controls.searchHosting_host.1, Controls.searchHosting_host.2⟩,
    Controls.searchRelated_decidable, Controls.searchRelated_decidable, Controls.search_potential_not_computable,
    Controls.loopTheory_not_decidable⟩

/-- **A computable related state is needed.** The hidden hosting is strict, every term has a related state, `related`
and `shows` are decidable on codes and the potential is computable, no function computable on codes gives related
states, and its source is not decidable. -/
theorem host_needed :
    ComputableSuccessors Controls.hiddenTheory ∧ Strict Controls.hiddenHosting ∧
      (∀ a, ∃ t, Controls.hiddenHosting.related a t) ∧ DecidableOnCodes Controls.hiddenHosting.related ∧
      DecidableOnCodes Controls.hiddenHosting.shows ∧ CodeComputable₂ Controls.hiddenHosting.potential ∧
      (¬ ∃ host : haltingTheory.Term → Controls.hiddenTheory.Term, CodeComputable host ∧
        ∀ a, Controls.hiddenHosting.related a (host a)) ∧
      ¬ DecidableSteps haltingTheory :=
  ⟨Controls.hiddenTheory_successors, Controls.hiddenHosting_strict, Controls.hiddenHosting_hosted,
    Controls.hiddenHosting_related_decidable, Controls.hiddenHosting_related_decidable,
    Controls.hiddenHosting_potential_computable, Controls.hidden_no_host, haltingTheory_not_decidable⟩

end Mettapedia.GSLT.Compilation.Hosting.Limits

/-! ## The structure -/

namespace Mettapedia.GSLT.Compilation.Hosting

open Limits

universe u v w

/-- **The limits of structural hosting**: each field is one theorem. -/
structure Limits : Prop where
  /-- A computable weak hosting decides its source. -/
  decidable : type_of% @decidable_of_weak
  /-- The same, for a target with computable successor lists. -/
  decidableSteps : type_of% @decidableSteps_of_weak
  /-- A computable strict hosting decides its source. -/
  strict : type_of% @decidable_of_strict
  /-- The same, for a target with computable successor lists. -/
  strictSteps : type_of% @decidableSteps_of_strict
  /-- With encodings on both sides, a decidable `related` gives a computable related state. -/
  encoded : type_of% @decidable_of_weak_encoded
  /-- The decision theorem, with the data bundled. -/
  data : type_of% @ComputableData.decidableSteps
  /-- Successor lists are needed. -/
  listsNeeded : type_of% @lists_needed
  /-- `related` is needed. -/
  relatedNeeded : type_of% @related_needed
  /-- `shows` is needed. -/
  showsNeeded : type_of% @shows_needed
  /-- `potential` is needed. -/
  potentialNeeded : type_of% @potential_needed
  /-- A computable related state is needed. -/
  hostNeeded : type_of% @host_needed
  /-- A source with undecidable steps has no weak correspondence with computable data. -/
  undecidable : type_of% @not_computableData
  /-- The language of `undecidable_steps` has no hosting with computable data. -/
  unhosted : type_of% @undecidableLanguage_unhosted
  /-- The strict case. -/
  strictUnhosted : type_of% @undecidableLanguage_strict_unhosted
  /-- None on the reference step of a language whose premises never ask the step. -/
  noStepPremises : type_of% @noStepPremises_unhosted
  /-- The ground program `A ~> B` is finitely branching with computable successor lists. -/
  groundSuccessors : type_of% @groundProgram_successors
  /-- None on the step of the ground program. -/
  ground : type_of% @ground_unhosted
  /-- The may grade is needed. -/
  mayGrade : type_of% @may_grade_necessary
  /-- The compiler accepts the module of judgments. -/
  judgmentsAccepted : type_of% @judgment_compiled
  /-- In it, the judgment that a code halts moves to `true` exactly when the code halts. -/
  judgmentSteps : type_of% @judgment_step_iff
  /-- Its moves are not decidable on codes. -/
  judgmentsUndecidable : type_of% @judgmentMoves_undecidable
  /-- The may grade is needed on it. -/
  mayGradeJudgments : type_of% @judgments_may_grade
  /-- The flat root hosting meets every hypothesis of the decision theorem. -/
  flatRoot : type_of% @flatRoot_computable
  /-- The relation of a uniform translation is parallel-is-union. -/
  uniformParallelIsUnion : type_of% @parallelIsUnion_of_uniform.{u, v}
  /-- Uniform translations are the maps whose relation is parallel-is-union and that preserve and reflect reachable
  success, under stated conditions. -/
  uniform : type_of% @uniform_iff_parallelIsUnion.{u, v}
  /-- Parallel-is-union says nothing of success. -/
  notUniform : type_of% @parallelIsUnion_not_uniform
  /-- The separation, in the hosting theory's terms. -/
  separation : type_of% @no_parallelIsUnion_hosting.{u, v}
  /-- Its instance on the reduction of a rho rule set. -/
  separationRho : type_of% @positiveStep_not_parallelIsUnion_rho.{w}
  /-- Its instance on positive bag rules. -/
  separationBag : type_of% @positiveStep_not_parallelIsUnion_bag
  /-- Success-sensitive hostings exist, and are not parallel-is-union. -/
  characteristic : type_of% @characteristic_hosting
  /-- The soup compiler's rho hosting and composability. -/
  rho : type_of% @rho_composability
  /-- The bag compiler's hosting and composability. -/
  bag : type_of% @bag_composability
  /-- Restriction as issued names and composability. -/
  restriction : type_of% @restriction_ledgers_apart
  /-- For restriction, occurrences apart are not enough. -/
  occurrencesApart : type_of% @occurrences_apart_not_enough

/-- **The limits hold.** -/
theorem Limits.limits : Limits.{u, v, w} where
  decidable := @decidable_of_weak
  decidableSteps := @decidableSteps_of_weak
  strict := @decidable_of_strict
  strictSteps := @decidableSteps_of_strict
  encoded := @decidable_of_weak_encoded
  data := @ComputableData.decidableSteps
  listsNeeded := lists_needed
  relatedNeeded := related_needed
  showsNeeded := shows_needed
  potentialNeeded := potential_needed
  hostNeeded := host_needed
  undecidable := @not_computableData
  unhosted := @undecidableLanguage_unhosted
  strictUnhosted := @undecidableLanguage_strict_unhosted
  noStepPremises := @noStepPremises_unhosted
  groundSuccessors := groundProgram_successors
  ground := @ground_unhosted
  mayGrade := @may_grade_necessary
  judgmentsAccepted := judgment_compiled
  judgmentSteps := @judgment_step_iff
  judgmentsUndecidable := @judgmentMoves_undecidable
  mayGradeJudgments := judgments_may_grade
  flatRoot := @flatRoot_computable
  uniformParallelIsUnion := @parallelIsUnion_of_uniform
  uniform := @uniform_iff_parallelIsUnion
  notUniform := parallelIsUnion_not_uniform
  separation := @no_parallelIsUnion_hosting
  separationRho := @positiveStep_not_parallelIsUnion_rho
  separationBag := @positiveStep_not_parallelIsUnion_bag
  characteristic := characteristic_hosting
  rho := rho_composability
  bag := @bag_composability
  restriction := restriction_ledgers_apart
  occurrencesApart := @occurrences_apart_not_enough

#print axioms Limits.lists_needed
#print axioms Limits.related_needed
#print axioms Limits.shows_needed
#print axioms Limits.potential_needed
#print axioms Limits.host_needed
#print axioms Limits.limits

end Mettapedia.GSLT.Compilation.Hosting
