module

public import Mettapedia.Machines.TIsa.Places.Operands
public import Mettapedia.Machines.TIsa.Places.Pause

/-!
# Controls for live value placement

The first word is read via `base + 2 * index - 4`. Two capabilities
refer to the same bytes. A write through the second one would change
the delayed value in the first. Copies use one of four physical registers.
-/

@[expose] public section

namespace Mettapedia.Machines.TIsa.Places.Controls

open SourceSyntax WordExecution

inductive Flag where
  | carry | zero
  deriving DecidableEq

abbrev M := Machine (Fin 4) Flag
abbrev V := Place (Fin 4) Flag

def start : M := ⟨fun p => if p = 1 then 64 else if p = 2 then 2 else 0,
  fun f => f == .zero, WordExecution.Controls.start.memory⟩

def addr : View (Fin 4) Flag Word :=
  address (View.reg 1) (View.reg 2) 1 (-4)

def load : V := memory .u64 .word64 addr

def slots : Layout (Fin 4) Flag := fun r =>
  if r = 0 then load
  else if r = 1 then condition [.zero] (fun xs => xs.headD false)
  else if r = 2 then register 3
  else literal 7

def atRisk (writes : Finset (Key (Fin 4) Flag)) : Finset Reg :=
  risk slots start {0,1,2,3} writes

/-- All the displayed resources are live, but only one word uses byte 65.
The adjacent byte after the word is safe. -/
theorem one_overlap :
    atRisk (byteKeys 65 1) = {0} ∧ atRisk (byteKeys 72 1) = ∅ ∧
    atRisk {.reg 1} = {0} ∧ atRisk {.reg 2} = {0} ∧
    atRisk {.flag .zero} = {1} ∧ atRisk {.flag .carry} = ∅ := by decide

/-- Preserving all bytes alone is insufficient if the index changes. -/
theorem index_counterexample :
    load.get start = some 0x0807060504030201 ∧
    load.get (start.put 2 3) = some 0x0a09080706050403 := by decide

def aliasCap : Capability := ⟨65,4,.readWrite⟩

theorem alias_address :
    destination aliasCap 65 0 .byte = some 65 ∧
    destination (WordExecution.Controls.start.regions 0) 64 1 .byte = some 65 := by decide

theorem forgotten_overlap :
    load.get (start.putBytes 65 [0x88]) = some 0x0807060504038801 ∧
    load.get (start.putBytes 65 [0x88]) ≠ load.get start := by decide

/-- Materialize into the free register 0 before changing byte 65. -/
def savedValue : Option Word := do
  let (layout,m) ← save (fun _ => 0) (order (atRisk (byteKeys 65 1))) slots start
  (layout 0).get (m.putBytes 65 [0x88])

theorem captured : savedValue = some 0x0807060504030201 := by decide

/-- Saving into register 3 instead would destroy a different live value. -/
def damaged : Option Word := do
  let (layout,m) ← save (fun _ => 3) [0] slots start
  (layout 2).get m

theorem bad_destination : damaged ≠ (slots 2).get start := by decide

theorem lost_condition :
    (slots 1).get (start.put 3 21) = (slots 1).get start ∧
    (slots 1).get (start.putFlag .zero false) ≠ (slots 1).get start := by decide

def kind : Issue (Fin 4) Flag → Nat
  | .refused => 0
  | .now _ => 1
  | .later _ => 2

/-- An invalid Boolean and an invalid address are both rejected at
the original load, even if a later consumer ignores the result. -/
theorem check_time :
    let cap := WordExecution.Controls.start.regions 0
    kind (issue cap .boolean .byte 0 (View.reg 1) start) = 1 ∧
    kind (issue cap .boolean .byte 1 (View.reg 1) start) = 0 ∧
    kind (issue cap .u64 .word64 9 (View.reg 1) start) = 0 ∧
    kind (issue cap .u64 .word64 8 (View.reg 1) start) = 2 := by decide

/-- Both effective addresses are 64. One indexed intermediate leaves
the capability before returning to it. -/
theorem address_checks :
    MemoryInstructions.address? ⟨64,16⟩ 64 2 1 (-4) = some 64 ∧
    MemoryInstructions.address? ⟨64,16⟩ 64 16 1 (-32) = none := by decide

end Mettapedia.Machines.TIsa.Places.Controls
