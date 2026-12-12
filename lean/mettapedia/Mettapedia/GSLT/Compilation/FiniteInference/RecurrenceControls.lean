module

public import Mettapedia.ProbabilityTheory.Hypercube.MarkovBottomClasses
public import Mettapedia.GSLT.Compilation.FiniteInference.GaussianFirstPassage
public import Mettapedia.Logic.Relation.GeneralizedBuchi

/-! # Support lassos and quantitative recurrence

At state zero each step either repeats or goes to the absorbing state
one, each with probability one half. Repeating forever is a legal
accepting lasso for one recurrence condition and violates the other.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteInference.RecurrenceControls
open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.Hypercube
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open ExactFirstPassage (Table Stochastic realRows support)
open MarkovBottomClasses (Accepts accepting)
open scoped ENNReal Matrix

def escape : Table 2 := !![1/2,1/2; 0,1]
theorem stochastic : Stochastic escape := by decide +kernel

noncomputable def kernel := realRows escape stochastic

def mark (x : Fin 2) (_ : Unit) (y : Fin 2) := decide (y = x)

private theorem support_exact (x y : Fin 2) : y ∈ support escape x ↔ 0 < (kernel x).1 y := by
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
  exact Rat.cast_pos.symm

def gaussian (x : Fin 2) :=
  (GaussianFirstPassage.answer? escape (accepting (support escape) (mark x))).map (fun v => v.get 0)

theorem gaussian_scores : gaussian 0 = some 0 ∧ gaussian 1 = some 1 := by decide +kernel

private theorem scored (x : Fin 2) (q : ℚ) (answer : gaussian x = some q) :
    markovSequenceMeasure (FirstPassagePathLaw.model kernel 0) {w | Accepts (mark x) w} = ENNReal.ofReal (q : ℝ) := by
  rw [MarkovBottomClasses.buchi_probability kernel (support escape) support_exact]
  congr 1
  exact ((GaussianFirstPassage.limit_iff escape _ stochastic kernel (fun _ _ => rfl) 0 q).mp answer).symm

/-- The constant-zero path is a supported lasso with infinitely many
zeroes. The entire set of paths with infinitely many zeroes has mass zero. -/
theorem possible_with_probability_zero :
    Mettapedia.Logic.Relation.GeneralizedBuchi.check (support escape) {0} (mark 0) = true ∧
    markovSequenceMeasure (FirstPassagePathLaw.model kernel 0) {w | Accepts (mark 0) w} = 0 := by
  refine ⟨?_,by simpa using scored 0 0 gaussian_scores.1⟩
  exact (Mettapedia.Logic.Relation.GeneralizedBuchi.check_iff ..).mpr
    ⟨fun _ => 0,by simp,fun _ => (by decide +kernel : (0 : Fin 2) ∈ support escape 0),fun _ N => ⟨N,le_rfl,rfl⟩⟩

/-- Infinite visits to one occur almost surely, although the concrete
supported path that stays at zero violates the property. -/
theorem almost_sure_with_counterpath :
    markovSequenceMeasure (FirstPassagePathLaw.model kernel 0) {w | Accepts (mark 1) w} = 1 ∧
    ∃ w : Nat → Fin 2, w 0 = 0 ∧ (∀ t, w (t+1) ∈ support escape (w t)) ∧ ¬Accepts (mark 1) w := by
  refine ⟨by simpa using scored 1 1 gaussian_scores.2,fun _ => 0,rfl,fun _ => (by decide +kernel : (0 : Fin 2) ∈ support escape 0),?_⟩
  intro good
  obtain ⟨_,_,hit⟩ := good () 0
  contradiction

/-- The same two scores occur as firings of the rational Transform program. -/
theorem emitted :
    let run (x : Fin 2) (q : ℚ) := Relation.ReflTransGen Transform.Firing
      (singleton (Transform.Fact.running
        (Instruction.compile (ExactFirstPassage.request escape (accepting (support escape) (mark x)) 0)) []))
      (singleton (.answer (.value q)))
    run 0 0 ∧ run 1 1 :=
  ⟨(GaussianFirstPassage.agrees_transform escape _ stochastic 0 0).mp gaussian_scores.1,
    (GaussianFirstPassage.agrees_transform escape _ stochastic 0 1).mp gaussian_scores.2⟩

end Mettapedia.GSLT.Compilation.FiniteInference.RecurrenceControls
