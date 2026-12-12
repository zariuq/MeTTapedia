module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduce
public import Mettapedia.Logic.LP.RuntimePackedAcyclic
public import Mettapedia.Logic.Prolog.SourceRuntime

/-!
# PeTTa data publication across collection

The data branch tests the reached result, not the input graph.
A clear graph publishes at the moved root; a cyclic result still
advances to the next alternative without publishing. The cycle
witness itself is preserved after address renaming.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphPackedData

open Mettapedia.Logic.LP
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Machines.CellHeapPacking (rank)
open RuntimeTerm (Memory)
open RuntimeTermAcyclic (check)
open RuntimeMemoryPacking (packMemory)
open RuntimePackedDeref (moveError)
open RuntimePackedAcyclic (packed_graph_check)
open RuntimeCheckpointPacking (ReachedEdges)
open MainlineGraphReduce (Encoding Task moveWithMemory nextMove)

variable {σ : LPSignature.{0,0,0,0}} {Fault : Type}

def packOutcome (retained : Finset Nat) : MainlineGraphData.Outcome σ → MainlineGraphData.Outcome σ
  | .publish result => .publish ⟨packMemory retained result.memory,rank retained result.root⟩
  | .refuse .unification => .refuse .unification
  | .refuse (.cycle witness) => .refuse (.cycle (rank retained witness))
  | .memoryError reason => .memoryError (moveError (rank retained) reason)
  | .invalidAddress address => .invalidAddress (rank retained address)
  | .depthLimit => .depthLimit

theorem packed_data_finish {retained : Finset Nat} {memory : Memory σ.scoped} {root : Nat}
    (closed : ReachedEdges retained memory.heap) (allocated : ∀ address ∈ retained, address < memory.heap.size)
    (kept : root ∈ retained) :
    MainlineGraphData.finish (σ := σ) (rank retained root) (.success (packMemory retained memory)) =
      packOutcome retained (MainlineGraphData.finish root (.success memory)) := by
  have moved := packed_graph_check closed allocated kept
  change check (packMemory retained memory).heap (rank retained root) = _ at moved
  simp only [MainlineGraphData.finish,moved]
  cases check memory.heap root <;> rfl

/-- The actual reducer publishes the same observation after relocating
the result and advancing the same logical scope. -/
theorem packed_publication_move {retained : Finset Nat} {memory : Memory Sigma.scoped} {root : Nat}
    (closed : ReachedEdges retained memory.heap) (allocated : ∀ address ∈ retained, address < memory.heap.size)
    (kept : root ∈ retained) (clear : check memory.heap root = .clear)
    (encoding : Encoding Sigma) (registry movedRegistry : Nat → MainlineReachedDispatch.Registry)
    (fresh : Nat → MainlineReachedLength.Names Sigma) (scope : Nat) (waiting movedWaiting : List (Task Sigma)) :
    moveWithMemory (Fault := Fault) encoding registry fresh ⟨.unifyData root (.terminal (.success memory)) :: waiting,scope⟩ =
      (.publish ⟨memory,root⟩ ⟨waiting,scope + 1⟩,some memory) ∧
    moveWithMemory (Fault := Fault) encoding movedRegistry fresh
      ⟨.unifyData (rank retained root) (.terminal (.success (packMemory retained memory))) :: movedWaiting,scope⟩ =
      (.publish ⟨packMemory retained memory,rank retained root⟩ ⟨movedWaiting,scope + 1⟩,some (packMemory retained memory)) := by
  have before : MainlineGraphData.finish (σ := Sigma) root (.success memory) = .publish ⟨memory,root⟩ := by
    simp only [MainlineGraphData.finish,clear]
  have after := packed_data_finish (σ := Sigma) closed allocated kept
  rw [before] at after
  constructor
  · simp only [moveWithMemory,nextMove,before]
  · simp only [moveWithMemory,nextMove,after,packOutcome]

/-- A rejected rational graph consumes the same step without an answer;
the witness used by that decision still names the same retained cell. -/
theorem packed_cycle_refusal_move {retained : Finset Nat} {memory : Memory Sigma.scoped} {root witness : Nat}
    (closed : ReachedEdges retained memory.heap) (allocated : ∀ address ∈ retained, address < memory.heap.size)
    (kept : root ∈ retained) (cyclic : check memory.heap root = .cycle witness)
    (encoding : Encoding Sigma) (registry movedRegistry : Nat → MainlineReachedDispatch.Registry)
    (fresh : Nat → MainlineReachedLength.Names Sigma) (scope : Nat) (waiting movedWaiting : List (Task Sigma)) :
    MainlineGraphData.finish (σ := Sigma) (rank retained root) (.success (packMemory retained memory)) =
      .refuse (.cycle (rank retained witness)) ∧
    moveWithMemory (Fault := Fault) encoding registry fresh ⟨.unifyData root (.terminal (.success memory)) :: waiting,scope⟩ =
      (.advance ⟨waiting,scope + 1⟩,none) ∧
    moveWithMemory (Fault := Fault) encoding movedRegistry fresh
      ⟨.unifyData (rank retained root) (.terminal (.success (packMemory retained memory))) :: movedWaiting,scope⟩ =
      (.advance ⟨movedWaiting,scope + 1⟩,none) := by
  have before : MainlineGraphData.finish (σ := Sigma) root (.success memory) = .refuse (.cycle witness) := by
    simp only [MainlineGraphData.finish,cyclic]
  have after := packed_data_finish (σ := Sigma) closed allocated kept
  rw [before] at after
  refine ⟨after,?_,?_⟩
  · simp only [moveWithMemory,nextMove,before]
  · simp only [moveWithMemory,nextMove,after,packOutcome]

#print axioms packed_data_finish
#print axioms packed_publication_move
#print axioms packed_cycle_refusal_move

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphPackedData
