module

public import Mettapedia.GSLT.Compilation.FiniteInference.RegularFirstPassage
public import Mettapedia.ProbabilityTheory.Hypercube.MarkovObserverProduct
public import Mettapedia.GSLT.Core.StoppingMonitor

/-! # Probability of a regular stopping query on the original trajectory

The same finite automaton can observe a word of GSLT moves or a
stochastic trajectory. The emitted arithmetic computes the probability
that some observed nonempty prefix is accepted. The law is evaluated
on the original state stream, with the initial state as the first letter.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference.RegularObservationLaw

open MeasureTheory Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube
open ObserverPathMeasure (recorded wordAt)
open MarkovObserverProduct (rename homogeneous productRows)
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open ExactFirstPassage (Table Represents Stochastic)
open RegularFirstPassage (start goal rows)
open scoped ENNReal

variable {n m : Nat} {A : Type*}

def encode (δ : Fin m → Fin n → Fin m) (q : Fin m) :=
  rename finProdFinEquiv ∘ recorded δ q

theorem measurable_encode (δ : Fin m → Fin n → Fin m) (q : Fin m) : Measurable (encode δ q) := by
  have turn := MarkovObserverProduct.measurable_rename (finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m))
  exact turn.comp (ObserverPathMeasure.measurable_recorded δ q)

theorem path_law (K : Fin n → Prob (Fin n)) (δ : Fin m → Fin n → Fin m) (q : Fin m) (s : Fin n) :
    (markovSequenceMeasure (FirstPassagePathLaw.model K s)).map (encode δ q) =
      markovSequenceMeasure (FirstPassagePathLaw.model (rows K δ) (start δ q s)) := by
  have turn := MarkovObserverProduct.measurable_rename (finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m))
  have rowEq : (fun z : Fin (n*m) => Prob.coarsen (productRows δ K (finProdFinEquiv.symm z)) finProdFinEquiv) =
      rows K δ := by
    funext z
    exact Prob.coarsen_comp _ _ _
  rw [← MarkovObserverProduct.chain_law,encode,← Measure.map_map turn (ObserverPathMeasure.measurable_recorded δ q),
    MarkovObserverProduct.product_law,MarkovObserverProduct.rename_homogeneous,rowEq]
  apply MarkovObserverProduct.chain_law

/-- A finite-state stopping predicate may remember any chosen function
of the preceding observations. -/
theorem event (K : Fin n → Prob (Fin n)) (δ : Fin m → Fin n → Fin m) (q : Fin m) (s : Fin n)
    (accept : Fin m → Bool) :
    markovSequenceMeasure (FirstPassagePathLaw.model (rows K δ) (start δ q s))
        {ω | ∃ t, goal accept (ω t) = true} =
      markovSequenceMeasure (FirstPassagePathLaw.model K s)
        {ω | ∃ t, accept ((wordAt ω (t+1)).foldl δ q) = true} := by
  have measurableEvent : MeasurableSet {ω : Nat → Fin (n*m) | ∃ t, goal accept (ω t) = true} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun t => (Set.toFinite {x | goal accept x = true}).measurableSet.preimage (measurable_pi_apply t))
  rw [← path_law,Measure.map_apply (measurable_encode δ q) measurableEvent]
  congr 1
  ext ω
  change (∃ t, goal accept (encode δ q ω t) = true) ↔ _
  simp [encode,rename,recorded,goal,ObserverPathMeasure.prefix_succ]

theorem compiled (a : Table n) (K : Fin n → Prob (Fin n)) (rep : Represents a K)
    (δ : Fin m → Fin n → Fin m) (q : Fin m) (s : Fin n) (accept : Fin m → Bool) :
    ∃ code, RegularFirstPassage.compile? a δ q s accept = some code ∧ ∀ v : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running code []} {.answer (.value v)} ↔
      (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model K s)
        {ω | ∃ t, accept ((wordAt ω (t+1)).foldl δ q) = true}).toReal := by
  simpa only [event K δ q s accept] using RegularFirstPassage.trajectory a K rep δ q s accept

/-- A GSLT finite-word monitor can be applied to any observation of the
underlying stochastic states. Accepting the empty word is a separate,
initial query. Here at least the initial state is observed. -/
theorem dfa (a : Table n) (K : Fin n → Prob (Fin n)) (rep : Represents a K)
    (monitor : DFA A (Fin m)) [DecidablePred (· ∈ monitor.accept)] (read : Fin n → A) (s : Fin n) :
    ∃ code, RegularFirstPassage.compile? a (fun q x => monitor.step q (read x)) monitor.start s
      (fun q => decide (q ∈ monitor.accept)) = some code ∧ ∀ v : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running code []} {.answer (.value v)} ↔
      (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model K s)
        {ω | ∃ t, (wordAt ω (t+1)).map read ∈ monitor.accepts}).toReal := by
  have evalWord (w : List (Fin n)) (q : Fin m) :
      w.foldl (fun m x => monitor.step m (read x)) q = monitor.evalFrom q (w.map read) := by
    induction w generalizing q with
    | nil => rfl
    | cons x w ih => exact ih _
  simpa only [evalWord,decide_eq_true_eq,DFA.mem_accepts,DFA.eval] using
    compiled a K rep (fun q x => monitor.step q (read x)) monitor.start s (fun q => decide (q ∈ monitor.accept))

end Mettapedia.GSLT.Compilation.FiniteInference.RegularObservationLaw
