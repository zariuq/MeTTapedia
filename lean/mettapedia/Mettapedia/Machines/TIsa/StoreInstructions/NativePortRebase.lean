module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePortScope

/-!
# Reuse one port image at a depth

The previously appended equations can differ between
siblings. Emission uses their extent, not their contents.
Whether a given equation holds remains a runtime matter.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePortRebase

open NativeCursorMatch (Body)
open NativePortScope (Port)
open PackedEquations (Arena Node)

variable {packed : PackedOccurrences.Layout} {index : PackedIndex.Layout} {queryKey postsCap capacity : ℕ}
variable {slot : Word} {older newer : Arena}

def Body.rebase (body : Body packed slot capacity older) (newer : Arena) (room : newer.size < capacity) :
    Body packed slot capacity newer :=
  ⟨body.placement, body.reference, body.uses, body.mark, body.previous, body.target, body.pattern,
    body.bank, room, body.referenceNode, body.role⟩

theorem Body.same_image (body : Body packed slot capacity older) (room : newer.size < capacity)
    (same : older.size = newer.size) (start refused : ℕ) :
    body.native start refused = (Body.rebase body newer room).native start refused := by
  have position : (⟨older.size, body.room⟩ : Fin capacity) = ⟨newer.size, room⟩ := Fin.ext same
  have head : PackedEquations.next older = PackedEquations.next newer := congrArg (fun n => BitVec.ofNat 64 (n + 1)) same
  simp only [Body.native, NativePostingMatch.emit, Body.rebase, head, NativeSymbolicEmission.emit,
    NativePostingMatch.chosen, NativePremiseInstruction.layout, NativeEquationEmission.emit, NativeEquationEmission.loads,
    NativeEquationEmission.stores, NativeEquationEffect.Destination.moves, NativePremiseInputs.destination, position]

theorem Body.same_writes (body : Body packed slot capacity older) (room : newer.size < capacity)
    (same : older.size = newer.size) (parent : Word) (i : Fin packed.occurrences.size) :
    body.writes parent i = (Body.rebase body newer room).writes parent i := by
  have position : (⟨older.size, body.room⟩ : Fin capacity) = ⟨newer.size, room⟩ := Fin.ext same
  simp only [Body.writes, Body.node, Body.chosen, NativePostingMatch.chosen, NativeSymbolicPremise.Layout.writes,
    NativePremiseInstruction.layout, NativeEquationEffect.Destination.writes, NativeEquationEffect.Destination.moves,
    NativePremiseInputs.destination, Body.rebase, position]

def Port.rebase (port : Port packed index queryKey postsCap slot capacity older) (newer : Arena) (room : newer.size < capacity) :
    Port packed index queryKey postsCap slot capacity newer :=
  ⟨port.window, port.postings, port.header, Body.rebase port.body newer room⟩

theorem Port.same_image (port : Port packed index queryKey postsCap slot capacity older) (room : newer.size < capacity)
    (same : older.size = newer.size) (start done invalid refused : ℕ) :
    port.body.emit start done invalid refused = (Port.rebase port newer room).body.emit start done invalid refused := by
  unfold Body.emit
  rw [Body.same_image port.body room same]
  rfl

theorem Port.same_writes (port : Port packed index queryKey postsCap slot capacity older) (room : newer.size < capacity)
    (same : older.size = newer.size) (parent : Word) :
    port.trialBytes parent = (Port.rebase port newer room).trialBytes parent := by
  unfold Port.trialBytes
  rw [Body.same_writes port.body room same]
  rfl

end Mettapedia.Machines.TIsa.StoreInstructions.NativePortRebase
