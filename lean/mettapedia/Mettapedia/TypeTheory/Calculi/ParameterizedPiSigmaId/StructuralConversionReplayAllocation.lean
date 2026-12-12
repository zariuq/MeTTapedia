module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionReplaySlots

/-!
# Allocating checked conversion slots from an ordered row table

The allocator releases slots at their last use. Its output carries the
original ordered rows and requested roots, as well as a checked ownership
certificate for the physical slots.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace StructuralConversionCode.ConversionRow

variable {Head : Type} {RootCode : Nat → Type} {n : Nat}

def Addressed.address (findSlot : Nat → Option Nat) (row : ConversionRow Head RootCode n) :
    Option {code : Addressed Head RootCode n // code.toRow Address.row = row} :=
  match row with
  | .single step => some ⟨.single step, rfl⟩
  | .refl term => some ⟨.refl term, rfl⟩
  | .symm input => do
      let slot ← findSlot input
      return ⟨.symm ⟨input, slot⟩, rfl⟩
  | .trans first second => do
      let left ← findSlot first
      let right ← findSlot second
      return ⟨.trans ⟨first, left⟩ ⟨second, right⟩, rfl⟩

namespace SlotAllocation

structure State where
  available : List Nat
  live : Std.HashMap Nat Nat

def State.release (state : State) (row : Nat) : State :=
  match state.live[row]? with
  | none => state
  | some slot => ⟨slot :: state.available, state.live.erase row⟩

def placeRowsUsing (reclaimInputs : Bool) (rows : List (ScheduledRow Head RootCode n))
    (next : Nat) (state : State) :
    Option ({placed : List (PlacedRow Head RootCode n) //
      placed.map (fun entry => entry.code.toRow Address.row) = rows.map ScheduledRow.row} × State) :=
  match rows with
  | [] => some (⟨[], rfl⟩, state)
  | entry :: rest =>
      let writable := if reclaimInputs && state.available.isEmpty
        then entry.retire.foldl State.release state else state
      match writable.available with
      | [] => none
      | slot :: free => do
          -- The evaluator reads every input before writing this destination.
          let code ← Addressed.address (fun row => state.live[row]?) entry.row
          let written : State := ⟨free, writable.live.insert next slot⟩
          let remaining := entry.retire.foldl State.release written
          let (suffix, final) ← placeRowsUsing reclaimInputs rest (next + 1) remaining
          return (⟨⟨code.val, slot⟩ :: suffix.val,
            by simp only [List.map_cons, code.property, suffix.property]⟩, final)

def placeRows := @placeRowsUsing Head RootCode n false

def placeOutputs (count : Nat) (state : State) (roots : List Nat) :
    Option {outputs : List Address // outputs.map Address.row = roots} :=
  match roots with
  | [] => some ⟨[], rfl⟩
  | row :: rest => do
      let slot ← if row < count then state.live[row]? else some 0
      let suffix ← placeOutputs count state rest
      return ⟨⟨row, slot⟩ :: suffix.val, by simp only [List.map_cons, suffix.property]⟩

end SlotAllocation

structure PreparedPlacement (roots : List Nat) (rows : List (ConversionRow Head RootCode n)) where
  checked : {placement : Placement Head RootCode n // placement.valid = true}
  original : checked.val.original = rows
  outputs : checked.val.outputs.map Address.row = roots

def preparePlacementUsing (reclaimInputs : Bool) (width : Nat) (roots : List Nat)
    (rows : List (ConversionRow Head RootCode n)) :
    Option (PreparedPlacement roots rows) := do
  let schedule := (scheduleFrom roots 0 rows).1
  let (placed, final) ← SlotAllocation.placeRowsUsing reclaimInputs schedule 0 ⟨List.range width, ∅⟩
  let outputs ← SlotAllocation.placeOutputs rows.length final roots
  let placement : Placement Head RootCode n := ⟨width, placed.val, outputs.val⟩
  if valid : placement.valid = true then
    some ⟨⟨placement, valid⟩,
      placed.property.trans (scheduleFrom_spec roots 0 rows).1, outputs.property⟩
  else none

/-- Allocate a destination before releasing that row's last-used inputs. -/
def preparePlacement (width : Nat) (roots : List Nat) (rows : List (ConversionRow Head RootCode n)) :
    Option (PreparedPlacement roots rows) :=
  preparePlacementUsing false width roots rows

/-- Use an input's slot at its last read if no free slot remains. Keep the
same ownership check and output order as an ordinary placement. -/
def prepareReclaimedPlacement (width : Nat) (roots : List Nat)
    (rows : List (ConversionRow Head RootCode n)) : Option (PreparedPlacement roots rows) :=
  preparePlacementUsing true width roots rows

variable [DecidableEq Head] (headEq : Head → Head → Prop) [DecidableRel headEq]
  (decodeRoot : {scope : Nat} → RootCode scope → Option (Tm Head scope × Tm Head scope))

theorem evaluatePreparedPlacement_agrees {roots : List Nat} {rows : List (ConversionRow Head RootCode n)}
    (prepared : PreparedPlacement roots rows) :
    evaluatePlaced headEq decodeRoot prepared.checked =
      (evaluateTable headEq decodeRoot rows #[]).map (fun table => roots.map (fun row => table[row]?)) := by
  rw [evaluatePlaced_agrees, prepared.original]
  congr 1
  funext table
  calc
    _ = (prepared.checked.val.outputs.map Address.row).map (fun row => table[row]?) := by
      simp [List.map_map, Function.comp_def]
    _ = _ := congrArg (List.map (fun row => table[row]?)) prepared.outputs

end StructuralConversionCode.ConversionRow
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
