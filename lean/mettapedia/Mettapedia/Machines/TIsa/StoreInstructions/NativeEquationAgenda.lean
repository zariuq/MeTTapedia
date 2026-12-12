module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeEquationAppend
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaRecords

/-!
# Premises and resolution share one equation arena

Premises append persistent triples and keep separate
handles for different alternatives. Resolution additionally
needs the published extent of those triples. Both read the
same physical cells; conversion does not copy an equation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeEquationAgenda

open X86PlacedMemory (footprint)
open NativeArenaGeometry (Region)
open PackedEquations (Arena)
open NativeAgendaRecords (Layout Records Ready)
open NativeEquationAppend (Bank Represents)
open MemoryBinding (Native)

variable {capacity : ℕ}

def bank (layout : Layout capacity) (positive : 0 < capacity) (short : 24 * capacity ≤ 2 ^ 31) : Bank capacity :=
  layout.words.slice 3 (3 * capacity) (by omega) (by omega) (by omega)

theorem address (layout : Layout capacity) (positive : 0 < capacity) (short : 24 * capacity ≤ 2 ^ 31)
    (i : Fin capacity) (j : Fin 3) :
    NativeEquationAppend.location (bank layout positive short) i j = ((layout.record i).cell j).address := by
  rw [NativeEquationAppend.location, bank, Region.slice_address, Layout.record, Region.slice_address]
  have coordinate : 3 + (NativeEquationAppend.position i j).val = 3 * (i.val + 1) + j.val := by
    change 3 + (3 * i.val + j.val) = 3 * (i.val + 1) + j.val
    omega
  rw [coordinate]

theorem reserved_header (layout : Layout capacity) (positive : 0 < capacity) (short : 24 * capacity ≤ 2 ^ 31)
    (i : Fin capacity) (j : Fin 3) :
    Disjoint (footprint (layout.header.cell 0).address) (footprint (NativeEquationAppend.location (bank layout positive short) i j)) := by
  rw [address]
  exact layout.header_apart i j

theorem field_eq (node : PackedEquations.Node) (j : Fin 3) :
    NativeEquationAppend.data node j = NativeAgendaRecords.field node j := rfl

/-- The record predicate is usable while the extent is still private. -/
theorem records_iff (layout : Layout capacity) (positive : 0 < capacity) (short : 24 * capacity ≤ 2 ^ 31)
    (arena : Arena) (state : Native) : Represents (bank layout positive short) arena state ↔ Records layout arena state := by
  constructor
  · intro present
    refine ⟨present.1, ?_⟩
    intro i j
    have index : i.val < capacity := i.isLt.trans_le present.1
    have found := present.2 ⟨i.val, index⟩ arena[i] (Array.getElem?_eq_getElem i.isLt) j
    simpa only [address, field_eq] using found
  · intro present
    refine ⟨present.fits, ?_⟩
    intro i node read j
    obtain ⟨inside, value⟩ := Array.getElem?_eq_some_iff.mp read
    have found := present.node ⟨i.val, inside⟩ j
    simpa only [address, field_eq, Fin.getElem_fin, value] using found

theorem ready_records (layout : Layout capacity) (positive : 0 < capacity) (short : 24 * capacity ≤ 2 ^ 31)
    {arena : Arena} {state : Native} (ready : Ready layout arena state) : Represents (bank layout positive short) arena state :=
  (records_iff layout positive short arena state).mpr ready.records

end Mettapedia.Machines.TIsa.StoreInstructions.NativeEquationAgenda
