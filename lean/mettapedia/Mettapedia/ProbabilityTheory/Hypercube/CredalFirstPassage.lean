module

public import Mettapedia.ProbabilityTheory.Hypercube.FirstPassagePathLaw
public import Mettapedia.ProbabilityTheory.Hypercube.FocalExpectations

/-! # First-passage laws for imprecise initial distributions

Initial uncertainty may be specified by a Dempster–Shafer mass assignment.
Sampling the initial state and then running a fixed kernel gives a mixture
of its canonical path laws. The resulting interval includes every
intermediate probability. Coarsening states preserves the interval when
each row projects to the declared coarse kernel and the target is observable.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.CredalFirstPassage

open MeasureTheory Filter Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiHard
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel
open Mettapedia.ProbabilityTheory.BeliefFunctions
open QualitativeFirstPassage
open scoped ENNReal
variable {k : Nat}

noncomputable def fromPrior (p : Prob (Fin k)) (K : Fin k → Prob (Fin k)) : MarkovParam k where
  init := ⟨(MeasurableModels.toPMF p).toMeasure,inferInstance⟩
  trans x := ⟨(MeasurableModels.toPMF (K x)).toMeasure,inferInstance⟩

private theorem initial_mixture (p : Prob (Fin k)) :
    (MeasurableModels.toPMF p).toMeasure = ∑ x, ENNReal.ofReal (p.1 x) • Measure.dirac x := by
  ext event measurable
  rw [PMF.toMeasure_apply _ measurable,tsum_fintype,sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases member : x ∈ event <;> simp [Measure.dirac_apply' _ measurable,member]

private noncomputable def evolve (p : Prob (Fin k)) (K : Fin k → Prob (Fin k)) (μ : Measure (Fin k)) :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ : Nat => Fin k) μ (nextKernel (fromPrior p K))

private theorem evolve_add (p : Prob (Fin k)) (K : Fin k → Prob (Fin k)) (μ ν : Measure (Fin k)) :
    evolve p K (μ+ν) = evolve p K μ + evolve p K ν := by
  unfold evolve ProbabilityTheory.Kernel.trajMeasure
  rw [Measure.map_add μ ν (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => Fin k)).symm.measurable,
    Measure.comp_add]

private theorem evolve_smul (p : Prob (Fin k)) (K : Fin k → Prob (Fin k)) (c : ℝ≥0∞) (μ : Measure (Fin k)) :
    evolve p K (c • μ) = c • evolve p K μ := by
  unfold evolve ProbabilityTheory.Kernel.trajMeasure
  rw [Measure.map_smul,Measure.comp_smul]
  exact (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => Fin k)).symm.measurable.aemeasurable

private theorem same_trajectory (μ : Measure (Fin k)) {κ η : (n : Nat) →
    ProbabilityTheory.Kernel (PrefixState k n) (Fin k)}
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] [∀ n, ProbabilityTheory.IsMarkovKernel (η n)]
    (same : κ = η) :
    ProbabilityTheory.Kernel.trajMeasure (X := fun _ : Nat => Fin k) μ κ =
      ProbabilityTheory.Kernel.trajMeasure (X := fun _ : Nat => Fin k) μ η := by
  subst η
  rfl

private theorem same_transitions (θ η : MarkovParam k) (same : θ.trans = η.trans) :
    nextKernel θ = nextKernel η := by
  funext tick
  unfold nextKernel
  exact congrArg ProbabilityTheory.Kernel.ofFunOfCountable
    (funext fun w => congrArg (fun t : Fin k → ProbabilityMeasure (Fin k) =>
      (t (lastCoord tick w) : Measure (Fin k))) same)

private theorem evolve_dirac (p : Prob (Fin k)) (K : Fin k → Prob (Fin k)) (s : Fin k) :
    evolve p K (Measure.dirac s) = markovSequenceMeasure (FirstPassagePathLaw.model K s) := by
  unfold evolve markovSequenceMeasure
  exact same_trajectory (Measure.dirac s) (same_transitions _ _ rfl)

/-- Equality of the entire path measures, including all measurable
observations, after drawing the initial state from the prior. -/
theorem path_mixture (p : Prob (Fin k)) (K : Fin k → Prob (Fin k)) :
    markovSequenceMeasure (fromPrior p K) =
      ∑ x, ENNReal.ofReal (p.1 x) • markovSequenceMeasure (FirstPassagePathLaw.model K x) := by
  change evolve p K (MeasurableModels.toPMF p).toMeasure = _
  rw [initial_mixture]
  have finite (F : Finset (Fin k)) :
      evolve p K (∑ x ∈ F, ENNReal.ofReal (p.1 x) • Measure.dirac x) =
        ∑ x ∈ F, ENNReal.ofReal (p.1 x) • markovSequenceMeasure (FirstPassagePathLaw.model K x) := by
    induction F using Finset.induction_on with
    | empty => simp [evolve,ProbabilityTheory.Kernel.trajMeasure]
    | @insert a F fresh ih =>
      rw [Finset.sum_insert fresh, Finset.sum_insert fresh, evolve_add, ih, evolve_smul, evolve_dirac]
  exact finite Finset.univ

theorem probability_of_prior (p : Prob (Fin k)) (K : Fin k → Prob (Fin k)) (goal : Fin k → Bool) :
    (markovSequenceMeasure (fromPrior p K)).real {ω | ∃ t, goal (ω t) = true} =
      FiniteCredal.expectation p (limit K goal) := by
  rw [Measure.real, path_mixture,sum_apply]
  simp only [smul_apply,smul_eq_mul,FirstPassagePathLaw.event_law,
    ← ENNReal.ofReal_mul (p.2.1 _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (p.2.1 x) (limit_range K goal x).1),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => mul_nonneg (p.2.1 x) (limit_range K goal x).1)]
  rfl

theorem interval (m : MassFunction (Fin k)) (K : Fin k → Prob (Fin k)) (goal : Fin k → Bool) :
    (fun p => (markovSequenceMeasure (fromPrior p K)).real {ω | ∃ t, goal (ω t) = true}) '' credalSet m =
      Set.Icc (FocalExpectations.lower m (limit K goal)) (FocalExpectations.upper m (limit K goal)) := by
  simp only [probability_of_prior]
  exact FocalExpectations.range_eq_interval ..

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem limit_coarsen (view : X → Y) (K : X → Prob X) (L : Y → Prob Y) (goal : Y → Bool)
    (projects : ∀ x, Prob.coarsen (K x) view = L (view x)) (x : X) :
    limit K (goal ∘ view) x = limit L goal (view x) := by
  have same (n : Nat) : byTime K (goal ∘ view) n x = byTime L goal n (view x) := by
    have schedule : List.Forall₂ (fun k l => ∀ z, Prob.coarsen (k z) view = l (view z))
        (List.replicate n K) (List.replicate n L) := by
      induction n with
      | zero => exact .nil
      | succ n ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons projects ih
    exact congrArg (fun q : Prob Bool => q.1 true) (FiniteStopping.seek_coarsen view goal schedule x)
  unfold limit
  exact congrArg iSup (funext same)

theorem coarsen_interval [DecidableEq X] (m : MassFunction X) (view : X → Y)
    (K : X → Prob X) (L : Y → Prob Y) (goal : Y → Bool)
    (projects : ∀ x, Prob.coarsen (K x) view = L (view x)) :
    Set.Icc (FocalExpectations.lower m (limit K (goal ∘ view))) (FocalExpectations.upper m (limit K (goal ∘ view))) =
      Set.Icc (FocalExpectations.lower (m.pushforward view) (limit L goal))
        (FocalExpectations.upper (m.pushforward view) (limit L goal)) := by
  rw [← FocalExpectations.range_eq_interval, ← FocalExpectations.range_eq_interval, ← credal_pushforward,
    Set.image_image]
  apply congrArg (· '' credalSet m)
  funext p
  change (∑ x, p.1 x * limit K (goal ∘ view) x) = _
  simp only [limit_coarsen view K L goal projects]
  exact (Prob.coarsen_expectation p view (limit L goal)).symm

end Mettapedia.ProbabilityTheory.Hypercube.CredalFirstPassage
