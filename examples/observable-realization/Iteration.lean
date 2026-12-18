import Mettapedia.Computability.FiniteIterationExperiments
import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.MaterialIteration

/-!
Run from the Lean project after building the two imports.
A bound counts deterministic states, not interpreter steps.
-/

open Mettapedia.Computability.FiniteIteration
open Mettapedia.Computability.FiniteIteration.Question
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC

#eval (List.range 9).map (fun d => (d, width d))
#eval (compress 4 1000000, compress 4 3, compress 4 15)
#eval find (finite 3) (finite 15) 4
#eval find (finite 3) (finite 15) 5
#eval find (finite 12) zeroLimit 4
#eval find (finite 12) zeroLimit 5

-- A higher-order program is supplied to the same test.
#eval Iteration.length ProofByReflection.twoPlusTwo
#eval find (finite (Iteration.length ProofByReflection.twoPlusTwo)) (finite 1000000) 4

example : ∀ p : Probe, size p ≤ 4 → run p 3 = run p 15 :=
  four_states.2.2.1

example : ¬ ∃ p : Iteration.Program, Iteration.tested p = zeroPhase.response :=
  Iteration.coherent_not_definable.2

#check capacity
#check minimal_experiment
#check classification
#check Iteration.approximation
#check MaterialIteration.transportable_iff
#check MaterialIteration.finite_only
