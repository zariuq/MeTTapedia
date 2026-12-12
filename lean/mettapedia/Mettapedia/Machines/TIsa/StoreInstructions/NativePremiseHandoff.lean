module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseSeed

@[expose] public section

/-!
# Resources retained while recording premises

Resolving a completed tape uses the old term graph, the
held roots, and the original shared knowledge handle. The
premise prefix writes in its local arena and use cells.
Only the resolver's argument registers are reinstalled.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseHandoff

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Reads footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeLiveRootEntry (Descriptor Held)
open NativeRoleGate (WordAt)
open NativeGuardInstall (guardFrame)
open PackedEquations (Arena)
open MemoryBinding (Native)

variable {nc ec mc ac tc rc : ℕ} {term : NativeTermArena.Layout nc ec} {map : Region mc} {d : Descriptor}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {roots : Region rc} {terms : PackedTerms.Arena} {prior oldTrail : Arena} {sourceRoots : Array Word}
variable {slot : Word} {shared : WordAt slot} {baseRoot : Word}

structure HeldData (term : NativeTermArena.Layout nc ec) (map : Region mc) (d : Descriptor)
    (agenda : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc) (roots : Region rc)
    (terms : PackedTerms.Arena) (prior oldTrail : Arena) (sourceRoots : Array Word)
    (shared : WordAt slot) (baseRoot : Word) (state : Native) : Prop where
  termsReady : NativeTermArena.Ready term terms state
  stage : NativeSubstitutionFrame.Ready term map d.solver.substitution terms state
  trailReady : NativeAgendaRecords.Ready trail oldTrail state
  aux : NativeBindingStep.Aux term d.solver agenda trail state
  sharedRead : Reads state shared.cell.address baseRoot
  oldCount : Reads state (agenda.header.cell 0).address (BitVec.ofNat 64 prior.size)
  liveRoots : Held d roots sourceRoots state
  savedAgenda : Reads state ((guardFrame d).cell 10).address agenda.words.pointer

structure Apart (term : NativeTermArena.Layout nc ec) (d : Descriptor) (agenda : NativeAgendaRecords.Layout ac)
    (trail : NativeAgendaRecords.Layout tc) (roots : Region rc) (shared : WordAt slot) (bytes : Finset ℕ) : Prop where
  nodes : ∀ i j, Disjoint (footprint ((term.record i).cell j).address) bytes
  edges : ∀ i, Disjoint (footprint ((term.child i).cell 0).address) bytes
  table : ∀ i, Disjoint (footprint (d.solver.substitution.cell i).address) bytes
  trailCount : Disjoint (footprint (trail.header.cell 0).address) bytes
  trailNodes : ∀ i j, Disjoint (footprint ((trail.record i).cell j).address) bytes
  agendaMeta : ∀ i, Disjoint (footprint (agenda.metadata.cell i).address) bytes
  trailMeta : ∀ i, Disjoint (footprint (trail.metadata.cell i).address) bytes
  trailPointer : Disjoint (footprint (d.solver.cell 7).address) bytes
  sharedRoot : Disjoint (footprint shared.cell.address) bytes
  agendaCount : Disjoint (footprint (agenda.header.cell 0).address) bytes
  rootFields : ∀ i, Disjoint (footprint (d.cell i).address) bytes
  rootCells : ∀ i, Disjoint (footprint ((roots.wordCell i).cell 0).address) bytes

theorem HeldData.kept {regs : Finset Register} {bytes : Finset ℕ} {before after : Native}
    (held : HeldData term map d agenda trail roots terms prior oldTrail sourceRoots shared baseRoot before)
    (frame : X86StateFrame.Frame regs bytes before after) (stack : key (4 : Fin 16) ∉ regs)
    (apart : Apart term d agenda trail roots shared bytes) :
    HeldData term map d agenda trail roots terms prior oldTrail sourceRoots shared baseRoot after :=
  ⟨held.termsReady.kept frame apart.nodes apart.edges,
    held.stage.kept frame stack apart.table,
    ⟨held.trailReady.fits, held.trailReady.count.preserved frame apart.trailCount,
      fun i j => (held.trailReady.node i j).preserved frame (apart.trailNodes _ j)⟩,
    ⟨held.aux.pool.preserved frame (apart.agendaMeta 1),
      held.aux.agendaLimit.preserved frame (apart.agendaMeta 2),
      held.aux.trailLimit.preserved frame (apart.trailMeta 2),
      held.aux.trailPtr.preserved frame apart.trailPointer⟩,
    held.sharedRead.preserved frame apart.sharedRoot, held.oldCount.preserved frame apart.agendaCount,
    ⟨held.liveRoots.descriptor.kept frame (apart.rootFields 16) (apart.rootFields 17),
      held.liveRoots.words.kept frame apart.rootCells⟩,
    held.savedAgenda.preserved frame (by rw [NativeGuardInstall.guard_field]; exact apart.rootFields 10)⟩

def restore (slot : Word) (term : NativeTermArena.Layout nc ec) (agenda : NativeAgendaRecords.Layout ac)
    (terms : PackedTerms.Arena) : List NativeRegisterLiterals.Literal :=
  [⟨6, slot⟩, ⟨5, agenda.words.pointer⟩, ⟨3, term.nodes.pointer⟩, ⟨15, BitVec.ofNat 64 terms.nodes.size⟩]

abbrev restoredRegisters : Finset Register := {.rsi, .rbp, .rbx, .r15, .rip}
theorem restored_data : restoredRegisters ⊆ dataRegisters := by decide
noncomputable abbrev handlers := X86IndexedAddress.handlers

structure Restored (slot : Word) (term : NativeTermArena.Layout nc ec) (agenda : NativeAgendaRecords.Layout ac)
    (terms : PackedTerms.Arena) (state : Native) : Prop where
  slotPointer : lookup state 6 = some slot
  agendaBase : lookup state 5 = some agenda.words.pointer
  termBase : lookup state 3 = some term.nodes.pointer
  termCount : lookup state 15 = some (BitVec.ofNat 64 terms.nodes.size)

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (point : At image before base start) (slot : Word)
    (room : start + 40 ≤ image.size) (code : Code image start (NativeRegisterLiterals.emit (restore slot term agenda terms))) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 4).run before = .ok () after ∧
      X86StateFrame.Frame restoredRegisters ∅ before after ∧ Restored slot term agenda terms after ∧
      Nonempty (At image after base (start + 40)) := by
  obtain ⟨after, ran, frame, installed, endpoint⟩ :=
    NativeRegisterLiterals.fetched other extra vector point (restore slot term agenda terms) room code (fun _ => none)
      (NativeRegisterCopies.Ready.empty before)
  have allowed : NativeRegisterLiterals.clobbers (restore slot term agenda terms) ⊆ restoredRegisters := by
    simp only [restore, NativeRegisterLiterals.clobbers, X86Immediate32.writes, Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  exact ⟨after, ran, frame.mono allowed (Finset.Subset.refl _),
    ⟨installed 6 _ rfl, installed 5 _ rfl, installed 3 _ rfl, installed 15 _ rfl⟩, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseHandoff

end
