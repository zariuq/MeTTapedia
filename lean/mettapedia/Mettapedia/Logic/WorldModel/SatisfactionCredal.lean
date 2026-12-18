module

public import Mettapedia.Logic.WorldModel.Satisfaction
public import Mettapedia.Enactive.CredalWeakness

/-!
# Credal width of a query in the world model of a satisfaction relation

A finite catalog of structures, indexed by a finite type (`catalog : U → Str`), serves as the
outcomes of a completion system (`CredalWeakness.CompletionSystem`): the completions of a query are
the catalogued structures satisfying it (`querySystem`).  A credal state about which catalogued
structure is actual is admitted by a base when its distributions put mass only on catalogued models
of the base (`Admitted`).  Under an admitted credal state, the lower and upper scores of a query are
its robust lower and upper probability given the base; their difference is its credal width.

* **Supported queries are robustly certain** (`lowerScore_eq_one_of_supports`,
  `upperScore_eq_one_of_supports`, `width_eq_zero_of_supports`): if no admitted catalogued structure
  refutes the query, both scores are one under every nonempty admitted credal state, and the width is
  zero.
* **Exactly then** (`lowerScore_one_iff_supports`): when every nonempty admitted credal state gives
  lower score one, the catalog supports the query; the point mass at an admitted refuter gives zero.
* **The vacuous credal state** of a base holds every distribution on its admitted catalogued
  structures (`vacuous`).  Its lower score is zero exactly when some admitted structure refutes the
  query, and its upper score is one exactly when some admitted structure satisfies it
  (`vacuous_lowerScore_eq_zero`, `vacuous_upperScore_eq_one`, `upperScore_eq_zero_of_unsupported`).
  So its width is one exactly for open queries, those with both (`vacuous_width_eq_one_iff`), and zero
  for queries all admitted structures decide alike (`width_eq_zero_of_supports`,
  `vacuous_width_eq_zero_of_refuted`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.SatisfactionCredal

open Set
open Mettapedia.Logic.TheoryModel
open Mettapedia.Logic.WorldModel.Satisfaction
open Mettapedia.Enactive.CredalWeakness
open Mettapedia.ProbabilityTheory.ImpreciseProbability.DesirableGambles

universe uStr uSent uU

variable {Str : Type uStr} {Sent : Type uSent} (Sat : Str → Sent → Prop)
variable {U : Type uU} [Fintype U] [DecidableEq U] (catalog : U → Str)

/-- The catalogued structures satisfying a query, as the completions of a completion system. -/
noncomputable def querySystem : CompletionSystem Sent U := by
  classical
  exact ⟨fun query => Finset.univ.filter fun i => Sat (catalog i) query⟩

/-- A credal state is admitted by a base when its distributions put mass only on catalogued models
of the base. -/
def Admitted (base : Set Sent) (credal : CredalSetFinite U) : Prop :=
  ∀ P ∈ credal, ∀ i, P.prob i ≠ 0 → catalog i ∈ models Sat base

/-- The point mass at a catalogued structure. -/
noncomputable def pointMass (i : U) : ProbDist U where
  prob j := if j = i then 1 else 0
  non_neg j := by split <;> norm_num
  sum_one := by simp

/-- The point mass at an admitted structure puts mass only on admitted structures. -/
theorem pointMass_admitted {base : Set Sent} {i : U} (model : catalog i ∈ models Sat base) :
    ∀ j, (pointMass i).prob j ≠ 0 → catalog j ∈ models Sat base := by
  intro j nonzero
  have same : j = i := by
    by_contra different
    exact nonzero (by simp [pointMass, different])
  subst same
  exact model

theorem expectedValue_pointMass_of_sat {i : U} {query : Sent} (holds : Sat (catalog i) query) :
    expectedValue (pointMass i) ((querySystem Sat catalog).successGamble query) = 1 := by
  classical
  simp only [expectedValue, pointMass, CompletionSystem.successGamble, querySystem, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [Finset.sum_eq_single i (fun j _ different => by simp [different])
    (fun absent => absurd (Finset.mem_univ i) absent)]
  simp [holds]

theorem expectedValue_pointMass_of_not_sat {i : U} {query : Sent} (refutes : ¬ Sat (catalog i) query) :
    expectedValue (pointMass i) ((querySystem Sat catalog).successGamble query) = 0 := by
  classical
  simp only [expectedValue, pointMass, CompletionSystem.successGamble, querySystem, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [Finset.sum_eq_single i (fun j _ different => by simp [different])
    (fun absent => absurd (Finset.mem_univ i) absent)]
  simp [refutes]

/-- Under a distribution admitted by the base, a supported query succeeds with probability one. -/
theorem expectedValue_eq_one_of_supports {base : Set Sent} {query : Sent} {P : ProbDist U}
    (admitted : ∀ i, P.prob i ≠ 0 → catalog i ∈ models Sat base)
    (supports : CatalogSupports Sat (range catalog) base query) :
    expectedValue P ((querySystem Sat catalog).successGamble query) = 1 := by
  classical
  unfold expectedValue
  rw [← P.sum_one]
  apply Finset.sum_congr rfl
  intro i _
  by_cases zero : P.prob i = 0
  · simp [zero]
  · have holds := supports ⟨i, rfl⟩ (admitted i zero)
    simp [CompletionSystem.successGamble, querySystem, holds]

/-- Every admitted distribution gives a supported query probability one. -/
theorem image_eq_one_of_supports {base : Set Sent} {query : Sent} {credal : CredalSetFinite U}
    (nonempty : credal.Nonempty) (admitted : Admitted Sat catalog base credal)
    (supports : CatalogSupports Sat (range catalog) base query) :
    (fun P => expectedValue P ((querySystem Sat catalog).successGamble query)) '' credal = {1} := by
  ext value
  constructor
  · rintro ⟨P, member, rfl⟩
    exact expectedValue_eq_one_of_supports Sat catalog (admitted P member) supports
  · rintro rfl
    obtain ⟨P, member⟩ := nonempty
    exact ⟨P, member, expectedValue_eq_one_of_supports Sat catalog (admitted P member) supports⟩

/-- **A supported query has lower score one** under every nonempty admitted credal state. -/
theorem lowerScore_eq_one_of_supports {base : Set Sent} {query : Sent} {credal : CredalSetFinite U}
    (nonempty : credal.Nonempty) (admitted : Admitted Sat catalog base credal)
    (supports : CatalogSupports Sat (range catalog) base query) :
    (querySystem Sat catalog).lowerScore credal query = 1 := by
  unfold CompletionSystem.lowerScore lowerProb
  rw [image_eq_one_of_supports Sat catalog nonempty admitted supports, csInf_singleton]

/-- **And upper score one.** -/
theorem upperScore_eq_one_of_supports {base : Set Sent} {query : Sent} {credal : CredalSetFinite U}
    (nonempty : credal.Nonempty) (admitted : Admitted Sat catalog base credal)
    (supports : CatalogSupports Sat (range catalog) base query) :
    (querySystem Sat catalog).upperScore credal query = 1 := by
  unfold CompletionSystem.upperScore upperProb
  rw [image_eq_one_of_supports Sat catalog nonempty admitted supports, csSup_singleton]

/-- **A supported query has credal width zero.** -/
theorem width_eq_zero_of_supports {base : Set Sent} {query : Sent} {credal : CredalSetFinite U}
    (nonempty : credal.Nonempty) (admitted : Admitted Sat catalog base credal)
    (supports : CatalogSupports Sat (range catalog) base query) :
    (querySystem Sat catalog).upperScore credal query - (querySystem Sat catalog).lowerScore credal query =
      0 := by
  rw [upperScore_eq_one_of_supports Sat catalog nonempty admitted supports,
    lowerScore_eq_one_of_supports Sat catalog nonempty admitted supports, sub_self]

/-- **Robust certainty is catalog support**: every nonempty admitted credal state gives a query lower
score one exactly when no admitted catalogued structure refutes it. -/
theorem lowerScore_one_iff_supports {base : Set Sent} {query : Sent} :
    (∀ credal : CredalSetFinite U, credal.Nonempty → Admitted Sat catalog base credal →
        (querySystem Sat catalog).lowerScore credal query = 1) ↔
      CatalogSupports Sat (range catalog) base query := by
  classical
  constructor
  · rintro robust _ ⟨i, rfl⟩ model
    by_contra refutes
    have admitted : Admitted Sat catalog base {pointMass i} := by
      intro P member
      rw [mem_singleton_iff] at member
      subst member
      exact pointMass_admitted Sat catalog model
    have score := robust {pointMass i} (singleton_nonempty _) admitted
    have value : lowerProb ({pointMass i} : CredalSetFinite U)
        ((querySystem Sat catalog).successGamble query) =
          expectedValue (pointMass i) ((querySystem Sat catalog).successGamble query) :=
      lowerProb_singleton_eq_expectedValue (pointMass i) _
    rw [CompletionSystem.lowerScore, value, expectedValue_pointMass_of_not_sat Sat catalog refutes] at score
    exact zero_ne_one score
  · intro supports credal nonempty admitted
    exact lowerScore_eq_one_of_supports Sat catalog nonempty admitted supports

/-! ## The vacuous credal state -/

/-- **The vacuous credal state of a base**: every distribution on the catalog with mass only on
catalogued models of the base. -/
def vacuous (base : Set Sent) : CredalSetFinite U :=
  {P | ∀ i, P.prob i ≠ 0 → catalog i ∈ models Sat base}

omit [DecidableEq U] in
theorem vacuous_admitted (base : Set Sent) : Admitted Sat catalog base (vacuous Sat catalog base) :=
  fun _ member => member

theorem pointMass_mem_vacuous {base : Set Sent} {i : U} (model : catalog i ∈ models Sat base) :
    pointMass i ∈ vacuous Sat catalog base :=
  pointMass_admitted Sat catalog model

theorem vacuous_nonempty {base : Set Sent} {i : U} (model : catalog i ∈ models Sat base) :
    (vacuous Sat catalog base).Nonempty :=
  ⟨pointMass i, pointMass_mem_vacuous Sat catalog model⟩

/-- **An admitted refuter brings the vacuous lower score to zero.** -/
theorem vacuous_lowerScore_eq_zero {base : Set Sent} {query : Sent} {i : U}
    (model : catalog i ∈ models Sat base) (refutes : ¬ Sat (catalog i) query) :
    (querySystem Sat catalog).lowerScore (vacuous Sat catalog base) query = 0 := by
  unfold CompletionSystem.lowerScore lowerProb
  apply IsLeast.csInf_eq
  refine ⟨⟨pointMass i, pointMass_mem_vacuous Sat catalog model,
    expectedValue_pointMass_of_not_sat Sat catalog refutes⟩, ?_⟩
  rintro value ⟨P, _, rfl⟩
  exact (expectedValue_mem_unit_of_unit_gamble P _
    (CompletionSystem.successGamble_mem_unit (querySystem Sat catalog) query)).1

/-- **An admitted supporter brings the vacuous upper score to one.** -/
theorem vacuous_upperScore_eq_one {base : Set Sent} {query : Sent} {i : U}
    (model : catalog i ∈ models Sat base) (holds : Sat (catalog i) query) :
    (querySystem Sat catalog).upperScore (vacuous Sat catalog base) query = 1 := by
  unfold CompletionSystem.upperScore upperProb
  apply IsGreatest.csSup_eq
  refine ⟨⟨pointMass i, pointMass_mem_vacuous Sat catalog model,
    expectedValue_pointMass_of_sat Sat catalog holds⟩, ?_⟩
  rintro value ⟨P, _, rfl⟩
  exact (expectedValue_mem_unit_of_unit_gamble P _
    (CompletionSystem.successGamble_mem_unit (querySystem Sat catalog) query)).2

/-- Under a distribution admitted by the base, a query no admitted structure satisfies succeeds with
probability zero. -/
theorem expectedValue_eq_zero_of_unsupported {base : Set Sent} {query : Sent} {P : ProbDist U}
    (admitted : ∀ i, P.prob i ≠ 0 → catalog i ∈ models Sat base)
    (unsupported : ∀ i, catalog i ∈ models Sat base → ¬ Sat (catalog i) query) :
    expectedValue P ((querySystem Sat catalog).successGamble query) = 0 := by
  classical
  unfold expectedValue
  apply Finset.sum_eq_zero
  intro i _
  by_cases zero : P.prob i = 0
  · simp [zero]
  · have refutes := unsupported i (admitted i zero)
    simp [CompletionSystem.successGamble, querySystem, refutes]

/-- **With no admitted supporter the upper score is zero** under every nonempty admitted state. -/
theorem upperScore_eq_zero_of_unsupported {base : Set Sent} {query : Sent} {credal : CredalSetFinite U}
    (nonempty : credal.Nonempty) (admitted : Admitted Sat catalog base credal)
    (unsupported : ∀ i, catalog i ∈ models Sat base → ¬ Sat (catalog i) query) :
    (querySystem Sat catalog).upperScore credal query = 0 := by
  unfold CompletionSystem.upperScore upperProb
  have image : (fun P => expectedValue P ((querySystem Sat catalog).successGamble query)) '' credal = {0} := by
    ext value
    constructor
    · rintro ⟨P, member, rfl⟩
      exact expectedValue_eq_zero_of_unsupported Sat catalog (admitted P member) unsupported
    · rintro rfl
      obtain ⟨P, member⟩ := nonempty
      exact ⟨P, member, expectedValue_eq_zero_of_unsupported Sat catalog (admitted P member) unsupported⟩
  rw [image, csSup_singleton]

/-- **A query every admitted structure refutes has vacuous width zero.** -/
theorem vacuous_width_eq_zero_of_refuted {base : Set Sent} {query : Sent} {k : U}
    (model : catalog k ∈ models Sat base)
    (unsupported : ∀ i, catalog i ∈ models Sat base → ¬ Sat (catalog i) query) :
    (querySystem Sat catalog).upperScore (vacuous Sat catalog base) query -
        (querySystem Sat catalog).lowerScore (vacuous Sat catalog base) query = 0 := by
  rw [upperScore_eq_zero_of_unsupported Sat catalog (vacuous_nonempty Sat catalog model)
      (vacuous_admitted Sat catalog base) unsupported,
    vacuous_lowerScore_eq_zero Sat catalog model (unsupported k model), sub_self]

/-- **Vacuous width is one exactly for open queries**: those that some admitted structure satisfies
and some admitted structure refutes. -/
theorem vacuous_width_eq_one_iff {base : Set Sent} {query : Sent} {k : U}
    (model : catalog k ∈ models Sat base) :
    (querySystem Sat catalog).upperScore (vacuous Sat catalog base) query -
        (querySystem Sat catalog).lowerScore (vacuous Sat catalog base) query = 1 ↔
      (∃ i, catalog i ∈ models Sat base ∧ Sat (catalog i) query) ∧
        ∃ j, catalog j ∈ models Sat base ∧ ¬ Sat (catalog j) query := by
  have nonempty := vacuous_nonempty Sat catalog model
  constructor
  · intro width
    refine ⟨?_, ?_⟩
    · by_contra none
      push Not at none
      have upper := upperScore_eq_zero_of_unsupported Sat catalog nonempty
        (vacuous_admitted Sat catalog base) none
      have lower : 0 ≤ (querySystem Sat catalog).lowerScore (vacuous Sat catalog base) query :=
        (lowerProb_mem_unit_of_unit_gamble _ nonempty _
          (CompletionSystem.successGamble_mem_unit (querySystem Sat catalog) query)).1
      rw [upper] at width
      linarith
    · by_contra none
      push Not at none
      have supports : CatalogSupports Sat (range catalog) base query := by
        rintro _ ⟨j, rfl⟩ jModel
        exact none j jModel
      rw [width_eq_zero_of_supports Sat catalog nonempty (vacuous_admitted Sat catalog base) supports]
        at width
      norm_num at width
  · rintro ⟨⟨i, iModel, holds⟩, j, jModel, refutes⟩
    rw [vacuous_upperScore_eq_one Sat catalog iModel holds,
      vacuous_lowerScore_eq_zero Sat catalog jModel refutes]
    norm_num

end Mettapedia.Logic.WorldModel.SatisfactionCredal
