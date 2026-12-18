module

public import Mettapedia.Logic.TheoryModel.CommitmentFrontier
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Index.Requirements
public import Mettapedia.GSLT.Dynamics.RequiredObservers

/-!
# Comparing admissible configurations by excluded behaviour

Weakest commitments is a comparison between solutions of a specification,
not a new property of an isolated language definition. The comparison
is relative to an independently declared observable domain. The consuming
reader below instantiates just the observer component, not the entire
cognitive-language specification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CommitmentChoice

open Mettapedia.Enactive.Razor
open Mettapedia.Logic.TheoryModel CommitmentFrontier
open Mettapedia.Languages.MeTTa.PrimeCandidates.Requirements

section Comparison

variable {C R B : Type*} (spec : Specification C R) (permits : C → Set B)

def study : FormalizationSpace C B R where
  models := permits
  satisfies c r := spec.holds r c
  required := {r | r ∈ spec.required}

def viable := {c | spec.Satisfies c}

def excludes (c : C) (b : B) := b ∉ permits c

theorem member {c : C} : (study spec permits).Admissible c ↔ spec.Satisfies c := Iff.rfl

theorem order_iff (x y : C) :
    profile (excludes permits) x ⊆ profile (excludes permits) y ↔
      permits y ⊆ permits x := by
  constructor
  · intro le b h
    by_contra no
    exact (le no) h
  exact fun le _ no h => no (le h)

theorem optimum_iff (c : C) :
    (study spec permits).semanticCriterion.IsOptimal c ↔
      spec.Satisfies c ∧ profile (excludes permits) c =
        theoryOf (excludes permits) (viable spec) := by
  rw [FormalizationSpace.isOptimal_semanticCriterion_iff,member]
  apply and_congr_right
  intro admitted
  rw [← least_iff _ _ (show c ∈ viable spec from admitted)]
  constructor
  · intro best
    refine ⟨⟨c,admitted,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (order_iff ..).mpr (best y hy)
  exact fun h y hy => (order_iff ..).mp (h.2 ⟨y,hy,rfl⟩)

theorem minimal_iff (c : C) :
    (study spec permits).semanticCriterion.IsMaximal c ↔
      spec.Satisfies c ∧ profile (excludes permits) c ∈
        frontier (excludes permits) (viable spec) := by
  constructor
  · rintro ⟨good,ok⟩
    refine ⟨good,⟨c,good,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩ le
    exact (order_iff ..).mpr (by_contra fun no =>
      ok ⟨y,hy,(order_iff ..).mp le,no⟩)
  rintro ⟨good,_,m⟩
  refine ⟨good,?_⟩
  rintro ⟨y,hy,le,no⟩
  exact no ((order_iff ..).mp (m ⟨y,hy,rfl⟩ ((order_iff ..).mpr le)))

end Comparison

namespace Readers

open Mettapedia.GSLT.Dynamics ObserverAccess ObserverAccess.Archive
open ObserverPolicies RequiredObservers

inductive Clause where
  | oneUse
  | required

def obligations (F : Set Event) : Specification Theory Clause where
  required := [.oneUse,.required]
  holds
    | .oneUse => Feasible
    | .required => Covers F

variable (F : Set Event)

def tests (L : Theory) := {A : Event | A ∈ L}

def space := study (obligations F) tests

theorem satisfies (L : Theory) :
    (obligations F).Satisfies L ↔ admissible F L := by
  constructor
  · intro ok
    exact ⟨ok .oneUse (by simp [obligations]),ok .required (by simp [obligations])⟩
  rintro h (_|_) _
  · exact h.1
  exact h.2

theorem optimal_iff :
    (∃ L, (space F).semanticCriterion.IsOptimal L) ↔ compatible F ∧ dense F := by
  rw [← determined]
  apply exists_congr
  intro L
  rw [FormalizationSpace.isOptimal_semanticCriterion_iff]
  change ((obligations F).Satisfies L ∧ ∀ K, (obligations F).Satisfies K → K ≤ L) ↔ _
  simp only [satisfies]

theorem maximal (L : Theory) :
    (space F).semanticCriterion.IsMaximal L ↔ Maximal (admissible F) L := by
  change ((obligations F).Satisfies L ∧ ¬∃ K, (obligations F).Satisfies K ∧
    L ≤ K ∧ ¬ K ≤ L) ↔ _
  simp only [satisfies]
  constructor
  · exact fun h => ⟨h.1,fun K ok le => by_contra fun no => h.2 ⟨K,ok,le,no⟩⟩
  rintro ⟨ok,m⟩
  refine ⟨ok,?_⟩
  rintro ⟨K,g,a,b⟩
  exact b (m g a)

theorem frontier_iff (L : Theory) :
    ((obligations F).Satisfies L ∧ profile (excludes tests) L ∈
      frontier (excludes tests) (viable (obligations F))) ↔
      ∃ σ, Saturated σ ∧ L = language σ ∧ Covers F L := by
  rw [← minimal_iff]
  exact (maximal F L).trans (RequiredObservers.maximal_iff F)

theorem classification_iff (L : Theory) :
    (obligations F).Satisfies L ↔ Covers F L ∧
      ∃ K, L ≤ K ∧ (space F).semanticCriterion.IsMaximal K := by
  rw [satisfies]
  constructor
  · rintro ⟨ok,has⟩
    obtain ⟨K,le,m⟩ := RequiredObservers.extend L ok
    exact ⟨has,K,le,(maximal F K).mpr ⟨⟨m.1,fun _ h => le (has _ h)⟩,
      fun _ h hle => m.2 h.1 hle⟩⟩
  rintro ⟨has,K,le,g⟩
  exact ⟨fun _ h => ((maximal F K).mp g).1.1 _ (le h),has⟩

theorem signal_selected (b : ℕ) :
    (space signals).semanticCriterion.IsOptimal (language (firstOr b)) := by
  have g := unique_signal b
  exact ⟨(satisfies signals _).mpr g.1,fun K h => g.2 ((satisfies signals K).mp h)⟩

theorem no_finite_substitute (b : ℕ) (few : F.Finite)
    (has : Covers F (language (firstOr b))) :
    ¬∃ L, (space F).semanticCriterion.IsOptimal L :=
  fun best => finite_cannot_select_signal F b few has
    ((determined F).mpr ((optimal_iff F).mp best))

end Readers

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CommitmentChoice
