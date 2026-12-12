module

public import Mettapedia.ProbabilityTheory.Hypercube.FirstPassagePathLaw
public import Mettapedia.ProbabilityTheory.Hypercube.ObserverPathMeasure

/-! # First passage after any observed finite prefix

Within a specified cylinder ending in state x, the mass of seeing a
future goal is the cylinder's mass times the hitting probability from x.
This formulation is valid on zero-mass cylinders as well.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.ProbabilityTheory.Hypercube.MarkovAfterPrefix
open MeasureTheory Filter Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiRecurrence (cylinder)
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open FirstPassagePathLaw (Path model window window_spec window_law measurable_window)
open QualitativeFirstPassage (limit)
open scoped ENNReal

variable {k : Nat}

def HitFrom (g : Fin k → Bool) (t : Nat) : Set (Path k) := {w | ∃ d, g (w (t+d)) = true}

theorem measurable_hitFrom (g : Fin k → Bool) (t : Nat) : MeasurableSet (HitFrom g t) := by
  simp only [HitFrom,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun d => measurableSet_eq_fun ((measurable_of_countable g).comp (measurable_pi_apply (t+d))) measurable_const

theorem cylinder_future (K : Fin k → Prob (Fin k)) (s : Fin k) (g : Fin k → Bool) (past : List (Fin k)) (x : Fin k) :
    let μ := markovSequenceMeasure (model K s)
    μ (cylinder (past ++ [x]) ∩ HitFrom g past.length) = μ (cylinder (past ++ [x])) * ENNReal.ofReal (limit K g x) := by
  let μ := markovSequenceMeasure (model K s)
  let windows n := window g n past x
  have inc : Monotone windows := by
    intro n m le w hit
    obtain ⟨initialWord,j,lt,found⟩ := (window_spec ..).mp hit
    exact (window_spec ..).mpr ⟨initialWord,j,lt.trans le,found⟩
  have all : (⋃ n,windows n) = cylinder (past ++ [x]) ∩ HitFrom g past.length := by
    ext w
    constructor
    · intro inside
      obtain ⟨n,hit⟩ := Set.mem_iUnion.mp inside
      obtain ⟨initialWord,j,_,found⟩ := (window_spec ..).mp hit
      exact ⟨initialWord,j,found⟩
    · rintro ⟨initialWord,j,hit⟩
      exact Set.mem_iUnion.mpr ⟨j,(window_spec ..).mpr ⟨initialWord,j,le_rfl,hit⟩⟩
  have measured := tendsto_measure_iUnion_atTop (μ := μ) inc
  rw [all] at measured
  have equality : (μ ∘ windows) = fun n => μ (cylinder (past ++ [x])) * ENNReal.ofReal (QualitativeFirstPassage.byTime K g n x) :=
    funext fun n => window_law K s g n past x
  rw [equality] at measured
  exact tendsto_nhds_unique measured (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (QualitativeFirstPassage.tends K g x))
    (Or.inr (measure_ne_top _ _)))

private theorem restart_prefix (K : Fin k → Prob (Fin k)) (s : Fin k) (g : Fin k → Bool) (past : List (Fin k)) (x : Fin k) :
    ∀ᵐ w ∂markovSequenceMeasure (model K s), w ∈ cylinder (past ++ [x]) →
      (limit K g x = 1 → w ∈ HitFrom g past.length) ∧ (limit K g x = 0 → w ∉ HitFrom g past.length) := by
  let μ := markovSequenceMeasure (model K s)
  let C := cylinder (past ++ [x])
  let H := HitFrom g past.length
  have hm : MeasurableSet C := MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply i.val) measurable_const
  have hh : MeasurableSet H := measurable_hitFrom ..
  have law := cylinder_future K s g past x
  have one (h : limit K g x = 1) : ∀ᵐ w ∂μ, w ∈ C → w ∈ H := by
    have eq : μ (C ∩ H) = μ C := by simpa [μ,C,H,h] using law
    have bad : μ (C \ (C ∩ H)) = 0 := by rw [measure_sdiff Set.inter_subset_left (hm.inter hh).nullMeasurableSet (measure_ne_top _ _),eq,tsub_self]
    apply (show ∀ᵐ w ∂μ, w ∉ C \ (C ∩ H) from compl_mem_ae_iff.mpr bad).mono
    intro w good inside
    by_contra missed
    exact good ⟨inside,fun both => missed both.2⟩
  have zero (h : limit K g x = 0) : ∀ᵐ w ∂μ, w ∈ C → w ∉ H := by
    have bad : μ (C ∩ H) = 0 := by simpa [μ,C,H,h] using law
    filter_upwards [show ∀ᵐ w ∂μ, w ∉ C ∩ H from compl_mem_ae_iff.mpr bad] with w good inside hit
    exact good ⟨inside,hit⟩
  by_cases h : limit K g x = 1
  · filter_upwards [one h] with w good inside
    exact ⟨fun _ => good inside,fun empty => by linarith⟩
  · by_cases h' : limit K g x = 0
    · filter_upwards [zero h'] with w good inside
      exact ⟨fun c => (h c).elim,fun _ => good inside⟩
    · exact Filter.Eventually.of_forall (fun _ _ => ⟨fun c => (h c).elim,fun c => (h' c).elim⟩)

/-- Simultaneously for every deterministic Boolean goal and every actual
time, almost-sure and impossible continuations hold along the sampled path. -/
theorem restart (K : Fin k → Prob (Fin k)) (s : Fin k) :
    ∀ᵐ w ∂markovSequenceMeasure (model K s), ∀ (g : Fin k → Bool) (t : Nat),
      (limit K g (w t) = 1 → w ∈ HitFrom g t) ∧ (limit K g (w t) = 0 → w ∉ HitFrom g t) := by
  have all : ∀ᵐ w ∂markovSequenceMeasure (model K s), ∀ (g : Fin k → Bool) (past : List (Fin k)) (x : Fin k),
      w ∈ cylinder (past ++ [x]) → (limit K g x = 1 → w ∈ HitFrom g past.length) ∧
        (limit K g x = 0 → w ∉ HitFrom g past.length) := by
    exact ae_all_iff.mpr fun g => ae_all_iff.mpr fun past => ae_all_iff.mpr fun x => restart_prefix K s g past x
  filter_upwards [all] with w ok g t
  let past := ObserverPathMeasure.wordAt w t
  have inside : w ∈ cylinder (past ++ [w t]) := by
    rw [← ObserverPathMeasure.prefix_succ]
    simp only [Exchangeability.MarkovDeFinettiRecurrence.cylinder,Set.mem_iInter,Set.mem_ofPred_eq]
    intro i
    simp only [ObserverPathMeasure.wordAt,List.getElem_ofFn]
  simpa [past] using ok g past (w t) inside

end Mettapedia.ProbabilityTheory.Hypercube.MarkovAfterPrefix
