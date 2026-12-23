module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptControls
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptRanks

/-!
# Relocation, growth and an identification of justifications

The image that replaces A by C preserves each proof key. Inserting a
new fact changes the raw row of the old ticket. Another interpretation
identifies the first two fact sites. All source proofs still have
checked images and the ordered replies still agree, but a rank in the
image key can now retrieve the descendant of a different proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open AuthoredStages.Derived.Ordered
open Phase (framework batch provider stage)

def savedKey : Key := (Phase.start.target,alternative)
def ticket : Ticket := (savedKey,0)

/-- Map Again onto First instead of preserving the two positions. -/
def identify : Change := { shift with inference := fun i =>
  if i = 1 then 0 else shift.inference i }

section
set_option maxHeartbeats 0

theorem sublist : (batch .later).Sublist (batch .grown) := by
  rw [Phase.all_proofs,Phase.all_proofs]
  decide +kernel

theorem before : (framework .start).fetch (batch .start) ticket = some 6 := by
  kernel_reflexivity

theorem reflects : Reflects shift (framework .start) (batch .start) savedKey := by
  rw [← transferred.1.positions_iff]
  kernel_reflexivity

theorem middle : (framework .later).fetch (batch .later) (shift.ticket ticket) = some 6 := by
  rw [← Phase.carried,transferred.1.natural ticket reflects,before]

theorem after : (framework .grown).fetch (batch .grown) (shift.ticket ticket) = some 9 := by
  kernel_reflexivity

theorem survives :
    ((framework .grown).fetch (batch .grown) (shift.ticket ticket)).isSome := by
  have old : ((framework .later).fetch (batch .later) (shift.ticket ticket)).isSome := by
    rw [middle]
    rfl
  have increase : ((batch .later).map Change.identity.send).Sublist (batch .grown) := by
    rw [show Change.identity.send = id from funext Change.send_id,List.map_id]
    exact sublist
  have moved := retained.1.survives (shift.ticket ticket) increase old
  rwa [Change.ticket_id] at moved

theorem merged :
    (batch .start).all (accepts identify (framework .start) (framework .later)) := by
  kernel_reflexivity

theorem merged_positions :
    (framework .later).positions ((batch .start).map identify.send) (identify.key savedKey) =
      [2,3,6,7] := by
  kernel_reflexivity

theorem different_proof :
    (framework .later).fetch ((batch .start).map identify.send) (identify.ticket ticket) = some 2 ∧
    (framework .later).fetch ((batch .start).map identify.send) (identify.key savedKey,2) = some 6 := by
  constructor <;> kernel_reflexivity

theorem identifies : ¬ Reflects identify (framework .start) (batch .start) savedKey := by
  intro reflect
  have move : Carries identify (framework .start) (framework .later) (batch .start) :=
    fun p h => accepts_iff.mp (List.all_eq_true.mp merged _ h)
  have old := move.natural ticket reflect
  rw [different_proof.1,before] at old
  contradiction

theorem observations_agree :
    (framework .later).provider ((batch .start).map identify.send) = provider .later := by
  have outputs :
      ((framework .later).rows ((batch .start).map identify.send)).map Row.toAnswer =
        ((framework .later).rows (batch .later)).map Row.toAnswer := by
    kernel_reflexivity
  have function (l : List Row) (name : String) :
      ((l.filter (·.head == name)).map (·.tuple)) =
        (((l.map Row.toAnswer).filter (·.head == name)).map (·.tuple)) := by
    rw [List.filter_map,List.map_map]
    rfl
  unfold Phase.provider Family.provider Family.table
  simp only [function,outputs]

theorem all_rows :
    Acts .rows identify (framework .start) (stage .start).definition
      (framework .later) (stage .later).definition (batch .start) call := by
  refine ⟨fun p h => accepts_iff.mp (List.all_eq_true.mp merged _ h),?_⟩
  rw [observations_agree]
  have linked := transferred.2
  rw [Phase.carried] at linked
  exact linked

end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
