module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCheckpointPacking
public import Mettapedia.Logic.LP.RuntimeUnifierPackedStep

@[expose] public section

/-!
# The running-unifier move in PeTTa after packing

The running branch performs a source unifier microstep. It does not
repeat registration or inspect a terminal answer. Its receipt includes
the heap reached by that microstep, not the heap of a waiting task.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphPackedUnification

open Mettapedia.Logic.LP
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Machines.CellHeapPacking (rank)
open MainlineGraphReduce (Encoding Task moveWithMemory nextMove unifierMemory)
open MainlineGraphCheckpointPacking (packUnifier packed_unifier_memory)
open RuntimeUnifierPackedStep (Ready packed_run_from_ready)
open RuntimeMemoryPacking (packMemory)

variable {Fault : Type}

/-- An actual PeTTa running-unifier move consumes one logical tick on
both heaps and carries forward the same pending comparison problem.
Neither the scope count nor agenda order includes a collection tick. -/
theorem packed_running_unifier_move (retained : Finset Nat) (encoding : Encoding Sigma)
    (registry movedRegistry : Nat → MainlineReachedDispatch.Registry)
    (fresh : Nat → MainlineReachedLength.Names Sigma) (scope destination : Nat)
    (waiting movedWaiting : List (Task Sigma)) (active : RuntimeUnification.Configuration Sigma.scoped)
    (ready : Ready retained active) :
    let next := RuntimeUnification.runSteps 1 (.running active)
    moveWithMemory (Fault := Fault) encoding registry fresh
      ⟨.unifyData destination (.running active) :: waiting,scope⟩ =
      (.advance ⟨.unifyData destination next :: waiting,scope + 1⟩,some (unifierMemory next)) ∧
    moveWithMemory (Fault := Fault) encoding movedRegistry fresh
      ⟨.unifyData (rank retained destination) (packUnifier retained (.running active)) :: movedWaiting,scope⟩ =
      (.advance ⟨.unifyData (rank retained destination) (packUnifier retained next) :: movedWaiting,scope + 1⟩,
        some (packMemory retained (unifierMemory next))) := by
  have runs : RuntimeUnification.runSteps 1 (packUnifier retained (.running active)) =
      packUnifier retained (RuntimeUnification.runSteps 1 (.running active)) :=
    packed_run_from_ready retained 1 (.running active) (fun initial equal => (RuntimeUnification.Machine.running.inj equal) ▸ ready)
  constructor
  · rfl
  · change
      (MainlineGraphReduce.Move.advance (Fault := Fault) ⟨.unifyData (rank retained destination)
          (RuntimeUnification.runSteps 1 (packUnifier retained (.running active))) :: movedWaiting,scope + 1⟩,
        some (unifierMemory (RuntimeUnification.runSteps 1 (packUnifier retained (.running active))))) = _
    rw [runs,packed_unifier_memory]

#print axioms packed_running_unifier_move

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphPackedUnification

end
