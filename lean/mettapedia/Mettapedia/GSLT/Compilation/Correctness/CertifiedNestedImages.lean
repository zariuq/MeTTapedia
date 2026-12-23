module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNestedChoices
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveChoices
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords

/-!
# Checked change of all eight proof records

The operation, rewrite indices, inference indices, formal names,
judgment labels, conversion boundary and path positions all change.
The receiving search naturally visits these records in reverse order.
Its ordered tuples still coincide with the transported ones.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers

open Mettapedia.OSLF.MeTTaIL Syntax
open Paths (Mode)

def change : Change where
  image := ⟨.templates [⟨"A",0,C,by decide +kernel⟩] (fun i => if i = 2 then 0 else i+1),
     fun s => if s = "valid" then "accepted" else if s = "mark" then "seen" else s⟩
  inference i := if i = 0 then 1 else 0
  formal s := if s = "z" then "w" else s

def moveLine : Line → Line
  | (.conv x y,.refl) => (.conv (change.image.plan.term x) (change.image.plan.term y),.refl)
  | other => other

def shift : Image .presentation .presentation :=
  Image.along .presentation change moveLine id
    (fun claim i => if claim = .path then 1-i else i)

def sent := batch.map shift.send
def generated := receiving.expand target

def selected := record 1 0 1
def arrived := shift.send selected
def sourceKey : Key .presentation := (out,selected)
def targetKey : Key .presentation := (reply,arrived)
def destination := change.image.plan.send operation

set_option maxHeartbeats 1500000

theorem moved : change.send raw = target ∧ shift.key sourceKey = targetKey ∧
    sent = generated.reverse := by
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem retained :
    receiving.positions sent targetKey = [5] ∧ receiving.positions generated targetKey = [2] ∧
    (generated[5]?).map Record.receipt = some target ∧ (sent[5]?).map Record.receipt = some target ∧
    generated[5]? ≠ sent[5]? := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  · decide +kernel

theorem transported : transport .rows appearance receiving shift batch operation := by
  kernel_reflexivity

theorem carried : Acts .rows appearance receiving shift batch operation := transport_iff.mp transported

theorem reflects : appearance.Reflects batch sourceKey shift.key := by
  apply (carried.1.positions_iff _).mp
  change receiving.positions sent (shift.key sourceKey) = appearance.positions batch sourceKey
  rw [moved.2.1,retained.1]
  exact raw_rank.1.symm

theorem natural :
    receiving.fetch sent (targetKey,0) = appearance.fetch batch (sourceKey,0) :=
  (show shift.key sourceKey = targetKey from moved.2.1) ▸
    carried.1.natural (sourceKey,0) reflects

theorem identical_rows :
    receiving.provider sent = receiving.provider generated := by
  have yes : receiving.Active generated := fun r mem => ((receiving.expand_iff ..).mp mem).2
  have issued : receiving.Active sent := carried.1.active.2
  rw [receiving.erase_provider yes,receiving.erase_provider issued]
  have same : sent.map Record.receipt = generated.map Record.receipt := by kernel_reflexivity
  exact congrArg receiving.family.provider same

theorem fresh :
    AuthoredStages.Derived.Ordered.Native.Linked .rows change.image
      (appearance.provider batch) appearance.source.language
      (receiving.provider generated) receiving.source.language operation := by
  rw [← identical_rows]
  exact carried.2

def damaged : List (Image .presentation .presentation) :=
  [{shift with position := fun _ => id},
   {shift with line := id},
   {shift with step := id},
   {shift with sort := fun _ => .base "Other"},
   {shift with change.formal := id},
   {shift with change.inference := id},
   {shift with change.image.relation := id},
   {shift with change.image.plan.site := id}]

theorem rejects :
    damaged.map (fun f => transport .rows appearance receiving f batch operation) =
      List.replicate 8 false := by kernel_reflexivity

/-- Ignoring path positions passes every check in the ordinary
inference and ordered operational comparison. -/
theorem forgotten :
    Inference.Acts .rows change appearance.family appearance.source.language
      receiving.family receiving.source.language (batch.map Record.receipt) operation ∧
    ¬ Acts .rows appearance receiving {shift with position := fun _ => id} batch operation := by
  refine ⟨carried.erase,?_⟩
  intro valid
  have impossible := transport_iff.mpr valid
  have denied : transport .rows appearance receiving {shift with position := fun _ => id}
      batch operation = false := by kernel_reflexivity
  rw [denied] at impossible
  contradiction

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers
