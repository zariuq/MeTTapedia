module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.CheckStability
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GuardFreeProcessOrders
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Exactness

/-!
# Independently ready firings commute: the guarded diamond at one frame

Two firings of the occurrence step, at one frame action of substitutions, commute when each is
admitted at the configuration both start from, their joint equations are consistent, their commits
are independent, and the other firing's writes cannot match an occurrence-dependent guard
(`independently_ready_commute`). Equations may be nontrivial and share variables. Disjoint
resources alone do not establish these information conditions. After the diamond, every fixed
continuation schedule sees the same solutions and occurrences (`continuation_after_commuting`).
The theorem does not erase intermediate effects or authorize the fusion of rules.

`PredicateQueryComposition` extends the diamond to firings admitted with predicate queries, and
`NamedSpacesComposition` specializes it to located firings at disjoint spaces. The controls are in
`OneFrameDiamondControls`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.OneFrameDiamond

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open GuardFreeProcessOrders

universe uT uS uO
variable {T : Type uT} {S : Type uS} {O : Type uO} [DecidableEq O]
  (A : SubstitutionAction T S) (label : O → T)

/-- Independently admitted events can compose when their information and
resource obligations remain compatible. Both executions are constructed. -/
theorem independently_ready_commute
    (first second : ConditionalSchedule.Firing T O) (before : Configuration T O)
    (firstReady : first.2.Valid A label first.1 before)
    (secondReady : second.2.Valid A label second.1 before)
    (resources : Independent label first.2.commit second.2.commit)
    (joint : A.Consistent ((before.equations ++ added label first.1 first.2) ++ added label second.1 second.2))
    (firstChecks : ∀ check ∈ first.1.checks,
      Check.IgnoresWrites A ((before.equations ++ added label first.1 first.2) ++ added label second.1 second.2)
        label second.2 check)
    (secondChecks : ∀ check ∈ second.1.checks,
      Check.IgnoresWrites A ((before.equations ++ added label first.1 first.2) ++ added label second.1 second.2)
        label first.2 check) :
    second.2.Valid A label second.1 (first.2.result label first.1 before) ∧
    first.2.Valid A label first.1 (second.2.result label second.1 before) ∧
    SameUpTo A (second.2.result label second.1 (first.2.result label first.1 before))
      (first.2.result label first.1 (second.2.result label second.1 before)) := by
  have physical := (independent_iff_both_orders firstReady.occurrences secondReady.occurrences).mp resources
  have jointModels (σ : S) :
      A.Models σ ((before.equations ++ added label first.1 first.2) ++ added label second.1 second.2) ↔
        A.Models σ ((before.equations ++ added label second.1 second.2) ++ added label first.1 first.2) := by
    simp only [A.models_append]
    tauto
  have secondAfter : second.2.Valid A label second.1 (first.2.result label first.1 before) := by
    refine ⟨secondReady.take_distinct, secondReady.output_distinct, secondReady.take_length,
      secondReady.read_length, secondReady.outputs, physical.1, ?_, ?_⟩
    · simpa only [problem_eq, result_equations] using joint
    · intro check member σ model
      rw [problem_eq, result_equations] at model
      have old : A.Models σ (second.2.problem label second.1 before) := by
        rw [problem_eq]
        exact (A.models_append _ _ _).mpr
          ⟨((A.models_append _ _ _).mp ((A.models_append _ _ _).mp model).1).1,
            ((A.models_append _ _ _).mp model).2⟩
      exact (Check.holds_fire_iff_of_ignored A before.present first.2 check
        (secondChecks check member) σ model).mpr (secondReady.checks check member σ old)
  have firstAfter : first.2.Valid A label first.1 (second.2.result label second.1 before) := by
    refine ⟨firstReady.take_distinct, firstReady.output_distinct, firstReady.take_length,
      firstReady.read_length, firstReady.outputs, physical.2, ?_, ?_⟩
    · rw [problem_eq, result_equations]
      exact (A.equivalent_consistent jointModels).mp joint
    · intro check member σ model
      rw [problem_eq, result_equations] at model
      have original := (jointModels σ).mpr model
      have old : A.Models σ (first.2.problem label first.1 before) := by
        rw [problem_eq]
        exact ((A.models_append _ _ _).mp original).1
      exact (Check.holds_fire_iff_of_ignored A before.present second.2 check
        (firstChecks check member) σ original).mpr (firstReady.checks check member σ old)
  refine ⟨secondAfter, firstAfter, ?_, fire_comm firstReady.occurrences secondReady.occurrences⟩
  intro σ
  simpa only [result_equations] using jointModels σ

/-- Equal endpoint observations preserve admission of arbitrary fixed
continuations, including their later equality, absence and count checks. -/
theorem continuation_after_commuting
    (first second : ConditionalSchedule.Firing T O) (before : Configuration T O)
    (same : SameUpTo A (second.2.result label second.1 (first.2.result label first.1 before))
      (first.2.result label first.1 (second.2.result label second.1 before)))
    (continuation : List (ConditionalSchedule.Firing T O)) :
    ConditionalSchedule.Executable A label
        (second.2.result label second.1 (first.2.result label first.1 before)) continuation ↔
      ConditionalSchedule.Executable A label
        (first.2.result label first.1 (second.2.result label second.1 before)) continuation :=
  executable_congr A label continuation same

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.OneFrameDiamond
