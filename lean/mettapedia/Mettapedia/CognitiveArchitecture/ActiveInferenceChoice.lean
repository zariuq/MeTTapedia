module

public import Mettapedia.CognitiveArchitecture.EmbodiedChoice
public import Mettapedia.ProbabilityTheory.BayesianInference.PolicyObjective
public import Mettapedia.ProbabilityTheory.BayesianInference.Variational

/-! # Active inference as a situated choice of controller

A forecast describes the continuation after a candidate move. It assigns
predictive and preferred joint laws. Support compatibility is part of the
model interface since the score here is real-valued. Expected free energy
can rank a finite authorized menu. Exact ties remain available prior to a
selection convention. On receiving an observation, conditioning either
returns a posterior or reports zero evidence in the stated model.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.ActiveInferenceChoice
open Mettapedia.Ethics.ContingentChoice Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.GSLT.ResolverAttainment
open EmbodiedChoice

variable {S O : Type*} [Fintype S] [Fintype O]

structure Forecast (S O : Type*) [Fintype S] [Fintype O] where
  prior : Prob S
  sensor : S → Prob O
  preferred : Prob S
  preferredSensor : S → Prob O
  support : ∀ s o, 0 < (joint prior sensor).1 (s,o) → 0 < (joint preferred preferredSensor).1 (s,o)

noncomputable def Forecast.score (f : Forecast S O) : ℝ :=
  expectedFreeEnergy f.prior f.sensor f.preferred f.preferredSensor

theorem Forecast.score_terms (f : Forecast S O) :
    f.score = outcomeSurprise f.prior f.sensor f.preferred f.preferredSensor +
      expectedPosteriorMismatch f.prior f.sensor f.preferred f.preferredSensor -
      expectedInformationGain f.prior f.sensor :=
  expectedFreeEnergy_decomposition _ _ _ _ f.support

variable {Action : Type*}

/-- Deterministic minimum over scored policies. The incoming order decides
exact ties for this particular resolver. Sampling is a separate choice. -/
noncomputable def minimize (f : Action → Forecast S O) : Pick Action :=
  Pick.byScore (fun a => -(f a).score)

theorem minimizes (f : Action → Forecast S O) (a : Action) (as : List Action) :
    ∀ x ∈ a :: as, (f (minimize f a as).val).score ≤ (f x).score := by
  intro x member
  exact neg_le_neg_iff.mp ((best_spec (fun a => -(f a).score) a as).2 x member)

/-- Without an enacted tie policy, retain the whole minimizing set. -/
def optima (menu : Set Action) (f : Action → Forecast S O) : Set Action :=
  {a | a ∈ menu ∧ ∀ x ∈ menu, (f a).score ≤ (f x).score}

/-- Transport of the optimal menu only needs comparisons on eligible
candidates. Multiple source occurrences can have the same target image. -/
theorem optima_image {Action' S' O' : Type*} [Fintype S'] [Fintype O']
    (map : Action → Action') (menu : Set Action) (f : Action → Forecast S O) (g : Action' → Forecast S' O')
    (order : ∀ a ∈ menu, ∀ b ∈ menu, (f a).score ≤ (f b).score ↔ (g (map a)).score ≤ (g (map b)).score) :
    map '' optima menu f = optima (map '' menu) g := by
  ext y
  constructor
  · rintro ⟨a,⟨eligible,best⟩,rfl⟩
    refine ⟨⟨a,eligible,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact (order a eligible b hb).mp (best b hb)
  · rintro ⟨⟨a,eligible,rfl⟩,best⟩
    exact ⟨a,⟨eligible,fun b hb => (order a eligible b hb).mpr (best _ ⟨b,hb,rfl⟩)⟩,rfl⟩

/-- Normalize only when the observed event has positive marginal mass. -/
noncomputable def observe (prior : Prob S) (likelihood : S → Prob O) (o : O) : Option (Prob S) :=
  if possible : 0 < evidence prior (fun s => (likelihood s).1 o) then
    some (posterior prior _ (fun s => (likelihood s).2.1 o) possible)
  else none

theorem observe_none_iff (prior : Prob S) (likelihood : S → Prob O) (o : O) :
    observe prior likelihood o = none ↔ evidence prior (fun s => (likelihood s).1 o) = 0 := by
  unfold observe
  have nonneg := evidence_nonneg prior (fun s => (likelihood s).1 o) (fun s => (likelihood s).2.1 o)
  split <;> simp_all <;> linarith

theorem observed_minimizes_variational (prior : Prob S) (likelihood : S → Prob O) (o : O) {next : Prob S}
    (seen : observe prior likelihood o = some next) (trial : Prob S)
    (support : SupportedBy trial (fun s => prior.1 s * (likelihood s).1 o)) :
    variationalFreeEnergy prior (fun s => (likelihood s).1 o) next ≤
      variationalFreeEnergy prior (fun s => (likelihood s).1 o) trial := by
  unfold observe at seen
  split at seen
  next possible =>
    cases seen
    rw [variationalFreeEnergy_posterior]
    exact neg_log_evidence_le_variationalFreeEnergy _ _ _ (fun s => (likelihood s).2.1 o) possible support
  next => contradiction

variable {X Y A Q : Type*} [DecidableEq O]

/-- At each observation the agent can rerank its menu under its revised law.
The model's success contract transfers to a covered real environment. -/
theorem policy_works_in_world (world : Problem X A Q O) (model : Problem Y A Q O) {R : X → Y → Prop}
    (bridge : Covers world model R)
    (forecasts : Prob S → List Y → Move A Q → Forecast S O)
    (likelihood : Q → S → Prob O) (consistent : Prob S → List Y → Prop)
    (supported : ∀ m c, consistent m c → ∀ n q, q ∈ model.goodQuestions (model.solvable n) c →
      ∀ o ∈ model.replies c q, ∃ next, observe m (likelihood q) o = some next ∧
        consistent next (model.posterior c q o))
    (n : ℕ) (cell : List Y) (belief : Prob S) (ok : consistent belief cell)
    (solves : model.solvable n cell = true) {x : X} (covered : ∃ y ∈ cell, R x y) :
    world.works (model.realizeWith (fun m c => minimize (forecasts m c))
      (fun m q => observe m (likelihood q)) n cell belief) x := by
  obtain ⟨y,mem,related⟩ := covered
  exact bridge.transfer _ related
    (model.realizeWith_works _ _ consistent supported n cell belief ok solves y mem)

end Mettapedia.CognitiveArchitecture.ActiveInferenceChoice
