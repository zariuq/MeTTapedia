module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaBindingEntry
public import Mettapedia.Machines.TIsa.StoreInstructions.PackedPremiseTape
public import Mettapedia.Machines.TIsa.StoreInstructions.FiringResolutionInput

@[expose] public section

/-!
# Native entry to the resolver from the constructed premise chain

The encoded problem is obtained from the records on
the successful premise path, not rebuilt at the boundary.
The guide to interpretation is the ordered typed history
of the tape. The original shared chain remains available.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseToResolve

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads footprint)
open NativeArenaGeometry (Region)
open NativeBindingRootMemory (Covered Geometry)
open NativeLiveRootEntry (Descriptor Held)
open NativeAgendaBindingEntry (Support)
open NativeAgendaEntrySeal (Placed clobbers handlers bytes)
open NativeRoleGate (WordAt)
open NativeObservationEntry (Encoded)
open FiringResolutionInput (pending operands)
open Derivation.SymbolicFiring (Attempt Rules LiveWorld)
open PackedEquations (Arena readWords)
open PackedPremiseTape (Result Shape mode)
open NativeGuardInstall (guardFrame)
open NativeSolverResources (Budget)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {nc ec mc ac tc rc : ℕ} {term : NativeTermArena.Layout nc ec} {map : Region mc} {d : Descriptor}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc} {roots : Region rc}
variable {image : NativeImage.View} {base : BitVec 48}

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start next : ℕ} {before : Native} {slot : Word} (current shared : WordAt slot) (baseRoot : Word)
    (trial : Attempt rules world) (machine : WordExecution.State) (symbols : UnifierHeaders.Symbols σ)
    (terms : PackedTerms.Arena) (prior oldTrail : Arena) (result : Result)
    {interned : Array (Term σ)} (termRead : PackedTerms.decode symbols terms = some interned)
    (shape : Shape (PackedTerms.codebook interned) trial prior result)
    (positive : 0 < ac) (shortAgenda : 24 * ac ≤ 2 ^ 31)
    (point : At image before base start) (controls : Controls before)
    (code : Placed image start next current.offset shared.offset (mode trial))
    (slotPointer : lookup before 6 = some slot)
    (currentRead : Reads before current.cell.address result.root) (sharedRead : Reads before shared.cell.address baseRoot)
    (records : NativeEquationAppend.Represents (NativeEquationAgenda.bank agenda positive shortAgenda) result.arena before)
    (oldCount : Reads before (agenda.header.cell 0).address (BitVec.ofNat 64 prior.size))
    (support : Support term map d.solver agenda trail terms oldTrail before)
    (space : NativeBindingMemory.Geometry term map d.solver agenda trail image base)
    (rootSpace : Geometry roots d term map agenda trail image base)
    (baseWords : PackedWorklist.Words) (baseChain : readWords prior baseRoot = some baseWords.reverse)
    (baseRead : PackedWorklist.readEquations symbols terms baseWords = some world.state.knowledge)
    (emptyTrail : readWords oldTrail (NativeBindingTrail.root oldTrail) = some [])
    (sourceRoots : Array Word) (retained : Held d roots sourceRoots before)
    (readRoots : PackedRootedMeaning.roots symbols terms sourceRoots = some (operands trial))
    (savedAgenda : Reads before ((guardFrame d).cell 10).address agenda.words.pointer)
    (fuel : ℕ) (wordBudget : PackedWorklist.Reserve fuel terms.nodes.size terms.children.size)
    (needed : Budget)
    (plan : NativeSolverResources.planned fuel (result.arena.size + (result.newer.length + baseWords.length)) oldTrail.size
      (.working ⟨terms, baseWords ++ result.newer.reverse, []⟩) = some needed)
    (fits : needed.Within ⟨nc, ec, mc, ac, tc⟩) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (mode trial).steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (bytes agenda (mode trial)) before after ∧
      Nonempty (Encoded term map d agenda trail roots symbols world.state.knowledge (pending trial machine)
        (SymbolicPrepared.level trial) (operands trial) after) ∧ Nonempty (At image after base next) := by
  have ready := PackedPremiseTape.to_resolution agenda positive shortAgenda shape records oldCount
  obtain ⟨after, ran, changed, live, pointer, endpoint⟩ := NativeAgendaBindingEntry.fetched other extra vector
    current shared result.root baseRoot (mode trial) code point controls slotPointer currentRead sharedRead ready support space
  have avoids {held : Finset ℕ} (safe : Disjoint held (NativeBindingPublish.header agenda)) :
      Disjoint held (bytes agenda (mode trial)) := by
    cases mode trial
    · simp [bytes]
    · exact safe
  have fields (i : Fin 18) : Disjoint (footprint (d.cell i).address) (bytes agenda (mode trial)) :=
    avoids (Covered.separate rootSpace.descriptor.agenda (Covered.field d i) (Covered.header agenda))
  have here : Held d roots sourceRoots after :=
    ⟨retained.descriptor.kept changed (fields 16) (fields 17), retained.words.kept changed
      (fun i => avoids (Covered.separate rootSpace.rootSpace.agenda (Covered.word roots i) (Covered.header agenda)))⟩
  have saved : Reads after ((guardFrame d).cell 10).address agenda.words.pointer := by
    rw [NativeGuardInstall.guard_field] at savedAgenda ⊢
    exact savedAgenda.preserved changed (fields 10)
  have oldBound := PackedEquations.read_bound PackedEquations.wordCodes prior baseRoot baseChain
  have chain : readWords result.arena baseRoot = some baseWords.reverse :=
    (shape.older _ oldBound).trans baseChain
  have localRead : PackedEquations.read (PackedTerms.codebook interned) result.arena result.root =
      some (((pending trial machine).levels (SymbolicPrepared.level trial)).bindings.newer) := by
    simpa only [pending, StoreInstructions.State.setLevel, Function.update_self] using shape.read
  exact ⟨after, ran, changed, ⟨⟨terms, result.arena, oldTrail, result.root, baseRoot, result.newer, baseWords,
    live, pointer, shape.raw, chain, emptyTrail, interned, termRead, baseRead, localRead,
    sourceRoots, here, readRoots, saved, fuel, wordBudget, needed, plan, fits⟩⟩, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseToResolve

end
