module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaEntrySeal
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeBindingRootMemory

/-!
# The premise continuation establishes the solver's live view

The extent publication affects neither the term graph nor
the substitution frame or trail. The solver's local and
shared knowledge cursors are the actual fetched handles.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaBindingEntry

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart Reads footprint)
open NativeArenaGeometry (Region)
open NativeBindingRootMemory (Covered)
open NativeAgendaEntrySeal (Mode Pending Placed clobbers handlers bytes)
open NativeRoleGate (WordAt)
open NativeBindingStep (Live Aux)
open PackedEquations (Arena)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {nc ec mc ac tc : ℕ} {term : NativeTermArena.Layout nc ec} {map : Region mc}
variable {d : NativeTrailReserve.Descriptor} {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {image : NativeImage.View} {base : BitVec 48} {terms : PackedTerms.Arena} {equations bindings : Arena}

structure Support (term : NativeTermArena.Layout nc ec) (map : Region mc) (d : NativeTrailReserve.Descriptor)
    (agenda : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc)
    (terms : PackedTerms.Arena) (bindings : Arena) (before : Native) : Prop where
  termsReady : NativeTermArena.Ready term terms before
  stage : NativeSubstitutionFrame.Ready term map d.substitution terms before
  trailReady : NativeAgendaRecords.Ready trail bindings before
  aux : Aux term d agenda trail before
  agendaBase : lookup before 5 = some agenda.words.pointer
  termBase : lookup before 3 = some term.nodes.pointer
  termCount : lookup before 15 = some (BitVec.ofNat 64 terms.nodes.size)
  zero : lookup before 12 = some 0
  one : lookup before 13 = some 1

private theorem avoidsHeader (mode : Mode) {read : Finset ℕ}
    (safe : Disjoint read (NativeBindingPublish.header agenda)) : Disjoint read (bytes agenda mode) := by
  cases mode
  · simp [bytes]
  · exact safe

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start next : ℕ} {before : Native} {slot : Word} (current shared : WordAt slot) (root baseRoot : Word)
    (mode : Mode) (code : Placed image start next current.offset shared.offset mode)
    (point : At image before base start) (controls : Controls before)
    (source : lookup before 6 = some slot) (currentRead : Reads before current.cell.address root)
    (sharedRead : Reads before shared.cell.address baseRoot)
    (pending : Pending agenda equations root before mode) (support : Support term map d agenda trail terms bindings before)
    (space : NativeBindingMemory.Geometry term map d agenda trail image base) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches mode.steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (bytes agenda mode) before after ∧
      Live term map d agenda trail terms equations root bindings after ∧ lookup after 7 = some baseRoot ∧
      Nonempty (At image after base next) := by
  have codeApart : CodeApart image base (bytes agenda mode) := by
    cases mode
    · intro i byte contained
      simp [bytes]
    · exact space.agendaHeader
  obtain ⟨after, ran, written, ready, cursor, sharedHere, two, endpoint⟩ :=
    NativeAgendaEntrySeal.fetched other extra vector current shared root baseRoot mode code point controls source support.agendaBase
      currentRead sharedRead pending codeApart
  have graph := support.termsReady.kept written
    (fun i j => avoidsHeader mode (Covered.separate space.substitute.agendaNode.symm (Covered.node term i j) (Covered.header agenda)))
    (fun i => avoidsHeader mode (Covered.separate space.substitute.agendaEdge.symm (Covered.edge term i) (Covered.header agenda)))
  have stage := support.stage.kept written (by decide) (fun j => by
    rw [d.substitution_cell]
    exact avoidsHeader mode (NativeBindingMemory.frame_header space.agendaFrame _))
  have trailReady : NativeAgendaRecords.Ready trail bindings after :=
    ⟨support.trailReady.fits, support.trailReady.count.preserved written
      (avoidsHeader mode (NativeBindingMemory.header_apart space.trailAgenda)),
      fun i j => (support.trailReady.node i j).preserved written
        (avoidsHeader mode (NativeBindingMemory.record_header_apart space.trailAgenda _ j))⟩
  have auxiliary : Aux term d agenda trail after := by
    cases mode
    · exact support.aux.preserved written
    · exact support.aux.publishAgenda space written
  exact ⟨after, ran, written, ⟨⟨ready, graph, (written.lookup 5 (by decide)).trans support.agendaBase,
    (written.lookup 3 (by decide)).trans support.termBase, cursor, (written.lookup 15 (by decide)).trans support.termCount,
    (written.lookup 12 (by decide)).trans support.zero, (written.lookup 13 (by decide)).trans support.one, two⟩,
    stage, trailReady, auxiliary⟩, sharedHere, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaBindingEntry
