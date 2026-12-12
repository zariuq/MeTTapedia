module

public import Mettapedia.GSLT.Compilation.FiniteInference.RegularObservationLaw
public import Mettapedia.ProbabilityTheory.Hypercube.MarkovBottomClasses

/-! # Exact probability for infinite deterministic monitor observations

A Muller family selects which sets of infinitely recurring memory states
are accepting. On a finite rational chain, an arithmetic program computes
the probability of this event on the original stream. Its reachability
target is determined by the bottom components of the support graph of
the chain paired with the monitor.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference.MullerObservationLaw

open MeasureTheory Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open MarkovBottomClasses (recurrentStates)
open ExactFirstPassage (Table Represents)
open scoped ENNReal
variable {n m : Nat}

/-- On a finite alphabet every infinitely repeated projected letter
has an infinitely repeated preimage letter on the same stream. -/
theorem image_recurrent (w : Nat → Fin n) (f : Fin n → Fin m) :
    recurrentStates (fun t => f (w t)) = (recurrentStates w).image f := by
  ext y
  rw [MarkovBottomClasses.mem_recurrentStates,Finset.mem_image]
  have mark := MarkovBottomClasses.recurrent_mark w (fun x => decide (f x = y))
  simpa only [decide_eq_true_eq,MarkovBottomClasses.Recurs] using mark

def familyOnPairs (family : Finset (Fin m) → Bool) (seen : Finset (Fin (n*m))) :=
  family (seen.image (fun z => (finProdFinEquiv.symm z).2))

def target (a : Table n) (δ : Fin m → Fin n → Fin m) (family : Finset (Fin m) → Bool) :=
  MarkovBottomClasses.mullerGoal (ExactFirstPassage.support (RegularFirstPassage.table a δ))
    (familyOnPairs family)

def memory (δ : Fin m → Fin n → Fin m) (q : Fin m) (w : Nat → Fin n) (t : Nat) :=
  ((ObserverPathMeasure.wordAt w (t+1)).foldl δ q)

def compile? (a : Table n) (δ : Fin m → Fin n → Fin m) (q : Fin m) (s : Fin n) (family : Finset (Fin m) → Bool) :=
  ExactFirstPassage.compile? (RegularFirstPassage.table a δ) (target a δ family) (RegularFirstPassage.start δ q s)

theorem compiled (a : Table n) (K : Fin n → Prob (Fin n)) (rep : Represents a K)
    (δ : Fin m → Fin n → Fin m) (q : Fin m) (s : Fin n) (family : Finset (Fin m) → Bool) :
    ∃ program, compile? a δ q s family = some program ∧ ∀ v : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running program []} {.answer (.value v)} ↔
      (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model K s)
        {w | family (recurrentStates (memory δ q w)) = true}).toReal := by
  let a' := RegularFirstPassage.table a δ
  let K' := RegularFirstPassage.rows K δ
  let s' := RegularFirstPassage.start δ q s
  have represents : Represents a' K' := RegularFirstPassage.represents a K rep δ
  have graph (x y : Fin (n*m)) : y ∈ ExactFirstPassage.support a' x ↔ 0 < (K' x).1 y := by
    simp only [ExactFirstPassage.support,Finset.mem_filter,Finset.mem_univ,true_and,← represents x y,Rat.cast_pos]
  have semantics := MarkovBottomClasses.muller_probability K' _ graph s' (familyOnPairs family)
  have product := RegularObservationLaw.path_law K δ q s
  rw [← product,Measure.map_apply (RegularObservationLaw.measurable_encode δ q)
    (MarkovBottomClasses.measurable_muller _)] at semantics
  have project (w : Nat → Fin n) : memory δ q w = fun t =>
      (finProdFinEquiv.symm (RegularObservationLaw.encode δ q w t)).2 := by
    funext t
    simp [memory,ObserverPathMeasure.prefix_succ,RegularObservationLaw.encode,MarkovObserverProduct.rename,
      ObserverPathMeasure.recorded]
  have events : (RegularObservationLaw.encode δ q) ⁻¹' {w | familyOnPairs family (recurrentStates w) = true} =
      {w | family (recurrentStates (memory δ q w)) = true} := by
    ext w
    change familyOnPairs family (recurrentStates (RegularObservationLaw.encode δ q w)) = true ↔ _
    rw [Set.mem_ofPred_eq,project]
    exact iff_of_eq (congrArg (fun seen => family seen = true)
      (image_recurrent (RegularObservationLaw.encode δ q w) (fun z => (finProdFinEquiv.symm z).2)).symm)
  rw [events] at semantics
  refine ⟨Instruction.compile (ExactFirstPassage.request a' (target a δ family) s'),?_,?_⟩
  · simp [compile?,ExactFirstPassage.compile?,a',s',RegularFirstPassage.stochastic a δ (ExactFirstPassage.stochastic_of_represents rep)]
  · intro v
    rw [semantics,ENNReal.toReal_ofReal (QualitativeFirstPassage.limit_range ..).1]
    exact ExactFirstPassage.transform_answer a' _ K' represents s' v

end Mettapedia.GSLT.Compilation.FiniteInference.MullerObservationLaw
