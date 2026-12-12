module

public import Mettapedia.Machines.TIsa.StoreInstructions.FiringObserverProgram
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverTape

@[expose] public section

/-!
# The actual firing verdict at the native observation exit

Code is generated from the selected firing's opened tests.
A successful exit hands the original occurrence claims
and the same bit as the source firing decision to publication.
No observer or solver is re-run at this handoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeFiringObservation

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeBindingRootMemory (Covered)
open NativeObserverSelect (Mode)
open NativeObserverInstruction (Banks)
open NativeObserverTape (Entry Fitted Claims banksUsed MaskWrites)
open NativeLiveRootEntry (Held)
open NativeSolverStep (Writes)
open Derivation.SymbolicFiring (Attempt LiveWorld Rules evaluateInferred problem)
open SymbolicExecution (storeOf enter)
open FiringObserverProgram (compile native)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}

def source (trial : Attempt rules world) (machine : WordExecution.State) (answer : Subst σ) :
    NativeObserverStep.Source σ where
  frame := (enter machine world).setLevel (SymbolicPrepared.level trial) (SymbolicFiringCode.checked trial answer)
  equations := world.state.knowledge
  answer := answer
  level := SymbolicPrepared.level trial
  destination := SymbolicPortCode.passReg
  resolved := by simp [StoreInstructions.State.setLevel, SymbolicFiringCode.checked]
  patterns := (compile trial).roots

def bankCount (trial : Attempt rules world) : ℕ := NativeObserverInstruction.count (compile trial).operations

def emit (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (accepted refused exhausted malformed start : ℕ) : List ℕ :=
  NativeObserverCode.emit banks (compile trial).roots.length (storeOf world).occurrences.length
    accepted refused exhausted malformed (native trial) .first start

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {nc ec mc ac tc rc : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc} {layout : NativeObserverScratch.Layout}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {roots : Region rc} {words : Array Word} {fit : words.size ≤ rc} {graph : PackedTerms.Arena}
variable {image : NativeImage.View} {base : BitVec 48}

abbrev clobbers := NativeObserverStep.clobbers
noncomputable abbrev handlers := X86IndexedAddress.handlers

/-- The emitted observer tape computes exactly the bit
needed by the funded publication. Claim support is still
resident at this point. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {accepted refused exhausted malformed start : ℕ} {before : Native}
    (trial : Attempt rules world) (machine : WordExecution.State) (answer : Subst σ)
    (principal : unifyTotal (problem trial.seed) = some answer)
    (symbols : UnifierHeaders.Symbols σ) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (size : words.size = (compile trial).roots.length + (storeOf world).occurrences.length)
    (decoded : PackedRootedMeaning.roots symbols graph words = some ((source trial machine answer).operands.map answer.applyTerm))
    (space : NativeObserverStep.Geometry (source trial machine answer) words size term map layout agenda trail roots fit banks image base)
    (bankFrame : ∀ i, Separated (banks i) layout.region)
    (bankApart : ∀ i j, i ≠ j → Separated (banks i) (banks j))
    (room : 0 < ac)
    (plans : Fitted (NativeObserverStep.Plan (source trial machine answer) size graph nc ec mc ac tc)
      (source trial machine answer).report (native trial))
    (stamp : NativeObserverCode.Placed image banks (compile trial).roots.length (storeOf world).occurrences.length accepted refused exhausted malformed
      (native trial) .first start)
    (point : At image before base start) (controls : Controls before)
    (input : Entry (source trial machine answer) size term map layout agenda trail roots fit graph before (native trial) .first) :
    let src := source trial machine answer
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps work header marks, (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers ((work ∪ header) ∪ marks) before after ∧
      Writes term map layout.guard.solver agenda trail work ∧ Covered layout.region header ∧ MaskWrites banks (banksUsed (native trial)) marks ∧
      Held layout.rootDescriptor roots words after ∧
      lookup after 12 = some 0 ∧ lookup after 13 = some 1 ∧
      lookup after 0 = some (booleanWord (evaluateInferred trial.seed).isSome) ∧
      if SymbolicFiringCode.accepts trial answer then
        Claims banks src.ids after (banksUsed (native trial)) (SymbolicFiringCode.seen trial answer) ∧ Nonempty (At image after base accepted)
      else Nonempty (At image after base refused) := by
  let src := source trial machine answer
  have distinct : (banksUsed (native trial)).Nodup := NativeObserverTape.allocated_distinct _ _ _
  obtain ⟨after, steps, work, header, marks, ran, framed, writes, localWrites, marked, held, zero, one, _, found, _⟩ :=
    NativeObserverTape.fetched other extra vector src symbols banks size decoded space bankFrame bankApart room (native trial)
      distinct plans .first start stamp point controls input
  have reference := FiringObserverProgram.report trial answer
  have verdict := FiringObserverProgram.verdict trial answer principal
  change NativeObserverTape.Result banks src.ids (banksUsed (native trial)) image base accepted refused after
    (ObserverTape.observe (patterns := (compile trial).roots) answer (storeOf world).occurrences ((native trial).map NativeObserverInstruction.Instruction.op)) at found
  rw [reference] at found
  rw [reference] at verdict
  refine ⟨after, steps, work, header, marks, ran, framed, writes, localWrites, marked, held, zero, one, ?_, ?_⟩
  · rw [← verdict]
    cases allowed : SymbolicFiringCode.accepts trial answer
    · simp only [allowed, Bool.false_eq_true, if_false] at found ⊢
      exact found.1
    · simp only [allowed, if_true] at found ⊢
      exact found.1
  · cases allowed : SymbolicFiringCode.accepts trial answer
    · simp only [allowed, Bool.false_eq_true, if_false] at found ⊢
      exact found.2
    · simp only [allowed, if_true] at found ⊢
      exact found.2

end Mettapedia.Machines.TIsa.StoreInstructions.NativeFiringObservation

end
