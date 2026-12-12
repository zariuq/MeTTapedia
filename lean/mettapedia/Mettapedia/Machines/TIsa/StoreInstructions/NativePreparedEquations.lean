module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeLiteralBlock
public import Mettapedia.Machines.TIsa.StoreInstructions.PackedSnapshotAppend
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaFloor

/-!
# Prepare only the new equation records

The publication root selects the tape and its extent.
Preparing the tape writes the newly allocated records,
not the previous graph or even its physical count word.
Two snapshots can share the old equation arena.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePreparedEquations

open _root_.X86Registers X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86PlacedMemory (Controls Reads CodeApart footprint)
open NativeLiteralBlock (Block)
open NativeAgendaRecords (Records field)
open NativeAgendaRecords renaming Layout → EquationLayout
open NativeBacktrackArena (Extends)
open PackedEquations (Arena)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {cap : ℕ}

def whole (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) :
    WordRegion.Region (3 * (cap + 1)) :=
  ⟨layout.words.pointer, layout.words.aligned, layout.words.area, short⟩

def coordinate (i : Fin cap) (col : Fin 3) : Fin (3 * (cap + 1)) :=
  ⟨3 * (i.val + 1) + col.val, by have a := i.isLt; have b := col.isLt; omega⟩

theorem at_record (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) (i : Fin cap) (col : Fin 3) :
    ((whole layout short).cell (coordinate i col)).address = ((layout.record i).cell col).address := by
  simp only [NativeAgendaRecords.Layout.record, NativeArenaGeometry.Region.slice_address]
  rfl

def added (old next : Arena) (i : Fin (3 * (cap + 1))) : Bool :=
  decide (3 * (old.size + 1) ≤ i.val ∧ i.val < 3 * (next.size + 1))

def value (next : Arena) (i : Fin (3 * (cap + 1))) : Word :=
  (next[i.val / 3 - 1]?).map (fun node => field node ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩) |>.getD 0

def changes (old next : Arena) : List (Fin (3 * (cap + 1)) × Word) :=
  ((List.finRange (3 * (cap + 1))).filter (added old next)).map fun i => (i, value next i)

theorem value_at (next : Arena) (i : Fin cap) (col : Fin 3) {node : PackedEquations.Node}
    (seen : next[i.val]? = some node) : value next (coordinate i col) = field node col := by
  have below := col.isLt
  have quotient : (coordinate i col).val / 3 - 1 = i.val := by change (3 * (i.val + 1) + col.val) / 3 - 1 = _; omega
  have remainder : (⟨(coordinate i col).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = col := by
    apply Fin.ext
    change (3 * (i.val + 1) + col.val) % 3 = _
    omega
  simp only [value, quotient, seen, remainder, Option.map_some, Option.getD_some]

def block (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) (old next : Arena) : Block :=
  ⟨_, whole layout short, changes (cap := cap) old next, by
    have distinct := (List.nodup_finRange (3 * (cap + 1))).filter (added old next)
    rw [changes, List.map_map]
    change ((List.finRange (3 * (cap + 1))).filter (added old next) |>.map id).Nodup
    rw [List.map_id]
    exact distinct⟩

def emit (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) (old next : Arena) :=
  (block layout short old next).code

def bytes (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) (old next : Arena) :=
  (block layout short old next).writes

theorem writes_after_prefix (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) (old next : Arena) :
    NativeAgendaLoop.Within layout old.size next.size (bytes layout short old next) := by
  intro byte touch
  obtain ⟨index, word, member, wrote⟩ := NativeLiteralBlock.written_at (whole layout short) touch
  change (index, word) ∈ changes (cap := cap) old next at member
  obtain ⟨j, uses, pair⟩ := List.mem_map.mp member
  obtain rfl := (Prod.mk.inj pair).1
  have bound := (List.mem_filter.mp uses).2
  have near := j.isLt
  have lo : 3 * (old.size + 1) ≤ j.val := (of_decide_eq_true bound).1
  have hi : j.val < 3 * (next.size + 1) := (of_decide_eq_true bound).2
  let i : Fin cap := ⟨j.val / 3 - 1, by omega⟩
  let col : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
  have exact : coordinate i col = j := Fin.ext (by change 3 * (j.val / 3 - 1 + 1) + j.val % 3 = j.val; omega)
  refine ⟨i, col, by dsimp [i]; omega, by dsimp [i]; omega, ?_⟩
  rw [← at_record layout short, exact]
  exact wrote

theorem header_kept (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) (old next : Arena) :
    Disjoint (footprint (layout.header.cell 0).address) (bytes layout short old next) :=
  NativePendingFill.Within.separate (writes_after_prefix layout short old next) _
    (fun i col _ _ => layout.header_apart i col)

/-- x86 stages the appended words in the same arena without
    changing the old equation count or any of its records. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) (old next : Arena)
    (extension : Extends old next) (room : next.size ≤ cap)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (source : Records layout old before) (point : At image before base start) (controls : Controls before)
    (extent : start + (emit layout short old next).length ≤ image.size)
    (code : Code image start (emit layout short old next))
    (safe : CodeApart image base (bytes layout short old next)) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after,
      (X86FuelPrefix.fetches (block layout short old next).instructions).run before = .ok () after ∧
      X86StateFrame.Frame NativeLiteralBlock.clobbers (bytes layout short old next) before after ∧
      Records layout old after ∧ Records layout next after ∧
      Nonempty (At image after base (start + (emit layout short old next).length)) := by
  let moves := block layout short old next
  obtain ⟨after, ran, frame, stored, endpoint⟩ := NativeLiteralBlock.fetched other extra vector moves.bank moves.changes
    point controls extent code moves.distinct safe
  have retained := NativeAgendaFloor.saved source frame (NativeAgendaFloor.pending (writes_after_prefix layout short old next))
  refine ⟨after, ran, frame, retained, ⟨room, ?_⟩, endpoint⟩
  intro i col
  by_cases earlier : i.val < old.size
  · have exactOld := retained.node ⟨i.val, earlier⟩ col
    have same := extension.2 i.val earlier
    rw [Array.getElem?_eq_getElem earlier, Array.getElem?_eq_getElem i.isLt] at same
    exact Option.some.inj same ▸ exactOld
  · let index : Fin cap := ⟨i.val, i.isLt.trans_le room⟩
    let raw := coordinate index col
    have finish : added old next raw = true := by
      apply decide_eq_true
      have j := i.isLt
      have k := col.isLt
      change 3 * (old.size + 1) ≤ 3 * (i.val + 1) + col.val ∧ 3 * (i.val + 1) + col.val < 3 * (next.size + 1)
      omega
    have included : (raw, value next raw) ∈ moves.changes := by
      apply List.mem_map_of_mem
      exact List.mem_filter.mpr ⟨List.mem_finRange raw, finish⟩
    have written := stored raw (value next raw) included
    change Reads after ((whole layout short).cell raw).address (value next raw) at written
    rw [value_at next index col (Array.getElem?_eq_getElem i.isLt), at_record layout short index col] at written
    exact written

end Mettapedia.Machines.TIsa.StoreInstructions.NativePreparedEquations
