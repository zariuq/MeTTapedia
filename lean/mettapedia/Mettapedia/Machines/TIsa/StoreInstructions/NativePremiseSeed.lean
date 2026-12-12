module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseRun
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseToResolve

@[expose] public section

/-!
# The resolver seed read from the completed premise tape

The result uses the actual tip and arena of the fetched
tape. Different word codes for the same term need not
produce the same raw chain; the interpretation, number of
records, and older handles are the required invariants.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseSeed

open Mettapedia.Logic.LP
open Derivation.SymbolicFiring (Attempt Rules LiveWorld)
open NativePremisePlan (Context Cursor Tape)
open NativePremiseRun (Resident)
open NativePremiseProgram (Instruction)
open NativeRoleGate (WordAt)
open PackedEquations (Arena readWords)
open PackedPremiseTape (Result Shape)
open MemoryBinding (Native)

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}
variable {capacity : ℕ} {slot : Word} {context : Context σ capacity} {last : Cursor σ slot}

def packed (last : Cursor σ slot) : Result :=
  ⟨(readWords last.arena last.head).getD [], last.arena, last.head⟩

theorem level (trial : Attempt rules world) (prior : Arena) (first : WordAt slot)
    (tape : Tape context (Cursor.opened prior first) last)
    (program : tape.instructions.map Instruction.source = FiringPremiseTape.compile trial) :
    last.level = SymbolicPrepared.level trial := by
  have numbered := tape.level
  rw [program, NativePremisePlan.compiled_levels] at numbered
  simpa only [NativePremisePlan.Cursor.opened, Nat.zero_add] using numbered

theorem shape (trial : Attempt rules world) (prior : Arena) (first : WordAt slot)
    (tape : Tape context (Cursor.opened prior first) last)
    (store : context.store = SymbolicExecution.storeOf world)
    (program : tape.instructions.map Instruction.source = FiringPremiseTape.compile trial)
    {native : Native} (resident : Resident context last native) :
    Shape context.codes trial prior (packed last) := by
  have same := tape.source
  rw [store, program] at same
  change FiringPremiseTape.run (SymbolicExecution.storeOf world) (SymbolicExecution.initial σ)
    (FiringPremiseTape.compile trial) = _ at same
  rw [FiringPremiseTape.compile_exact] at same
  have reached := (Prod.mk.inj (Option.some.inj same)).1
  have read := resident.history.1
  rw [← reached] at read
  have decoded := PackedEquations.read_words_exact context.codes last.arena last.head
  rw [read] at decoded
  obtain ⟨words, raw, _⟩ := Option.bind_eq_some_iff.mp decoded
  have length := congrArg List.length program
  rw [List.length_map] at length
  have emptiness := congrArg List.isEmpty program
  simp only [List.isEmpty_map] at emptiness
  refine ⟨read, ?_, tape.size.trans (congrArg (prior.size + ·) length), tape.older, ?_⟩
  · simp only [packed, raw, Option.getD_some]
  · have endForm := tape.end_shape
    rw [emptiness] at endForm
    by_cases empty : (FiringPremiseTape.compile trial).isEmpty = true
    · rw [PackedPremiseTape.mode, if_pos empty]
      rw [if_pos empty] at endForm
      cases endForm
      exact ⟨rfl, rfl⟩
    · rw [PackedPremiseTape.mode, if_neg empty]
      rw [if_neg empty] at endForm
      exact endForm

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseSeed

end
