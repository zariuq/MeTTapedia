module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeFiringObservation
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObservationEntry

@[expose] public section

/-!
# Solver output is the observation tape's input

The selected premises and tells determine one equation
problem. Its roots are chosen before solving, independent
of the principal answer. The native continuation reads
those roots, with the same store and resolved local frame.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.FiringResolutionInput

open Mettapedia.Logic.LP
open _root_.X86Registers X86RegisterRefinement
open X86PlacedInstruction (At)
open NativeArenaGeometry (Region)
open NativeObserverTape (Entry)
open NativeFiringObservation (source)
open NativeObservationEntry (Routed sourceResult observerAt)
open SymbolicExecution (enter storeOf)
open Derivation.SymbolicFiring (Attempt LiveWorld Rules problem)
open FiringObserverProgram (compile native)
open MemoryBinding (Native)

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}

def pending (trial : Attempt rules world) (machine : WordExecution.State) : SymbolicExecution.Frame σ :=
  (enter machine world).setLevel (SymbolicPrepared.level trial) (SymbolicFiringCode.beforeSolve trial)

def operands (trial : Attempt rules world) : List (Term σ) :=
  RootedObserverLayout.operands (compile trial).roots (storeOf world).occurrences

theorem source_operands (trial : Attempt rules world) (machine : WordExecution.State) (answer : Subst σ) :
    (source trial machine answer).operands = operands trial := rfl

theorem equation_problem (trial : Attempt rules world) (machine : WordExecution.State) :
    ((pending trial machine).levels (SymbolicPrepared.level trial)).bindings.problem world.state.knowledge =
      problem trial.seed := by
  simpa only [pending, StoreInstructions.State.setLevel, Function.update_self] using SymbolicFiringCode.beforeSolve_problem trial

theorem same_level (trial : Attempt rules world) (machine : WordExecution.State) (answer : Subst σ) :
    (sourceResult (pending trial machine) (SymbolicPrepared.level trial) SymbolicPortCode.passReg (some answer)).levels
      (SymbolicPrepared.level trial) = ((source trial machine answer).frame.levels (SymbolicPrepared.level trial)) := by
  simp only [sourceResult, source, pending, SymbolicFiringCode.checked, StoreInstructions.State.setLevel,
    StoreInstructions.State.write, Function.update_self]

variable {nc ec mc ac tc rc : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc} {layout : NativeObserverScratch.Layout}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc} {roots : Region rc}
variable {image : NativeImage.View} {base : BitVec 48}

/-- The actual root decoder determines the length of the
    observation input. Even an empty tape retains its
    roots and zero/one register palette. -/
theorem ready {state : Native} {start refused : ℕ} {sourceGraph : PackedTerms.Arena}
    (trial : Attempt rules world) (machine : WordExecution.State)
    (symbols : UnifierHeaders.Symbols σ) (answer : Subst σ)
    (arrived : Routed symbols layout.rootDescriptor roots term map agenda trail image base start refused
        (operands trial) sourceGraph state (some answer)) :
    ∃ (graph : PackedTerms.Arena) (words : Array Word) (fit : words.size ≤ rc)
      (size : words.size = (compile trial).roots.length + (storeOf world).occurrences.length),
      PackedRootedMeaning.roots symbols graph words = some ((source trial machine answer).operands.map answer.applyTerm) ∧
      Entry (source trial machine answer) size term map layout agenda trail roots fit graph state (native trial) .first ∧
      Nonempty (At image state base (observerAt start)) := by
  obtain ⟨graph, words, physical, read, _, entered⟩ := arrived
  have size := RootedObserverLayout.read_width symbols graph words (compile trial).roots (storeOf world).occurrences answer read
  have fit := physical.roots.words.fits
  refine ⟨graph, words, fit, size, read, ?_, entered⟩
  cases native trial with
  | nil => exact ⟨physical.roots, physical.zero, physical.one, NativeObserverTape.Persistent.fromInput physical⟩
  | cons first rest => exact .first physical

end Mettapedia.Machines.TIsa.StoreInstructions.FiringResolutionInput

end
