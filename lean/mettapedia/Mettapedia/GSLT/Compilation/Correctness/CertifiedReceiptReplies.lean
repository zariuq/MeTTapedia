module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptGrowth
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceOrigins
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Reading the proof behind each native reply

The exported tuple and its binding extension agree at the old and
new position. The authored tree moves from six to nine. The old
position now cites the other local hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open AuthoredStages.Derived.Ordered
open Phase (framework batch provider stage)

/-- Reconstruct the native query frame at the chosen rule occurrence.
No result is returned for another premise interface. -/
def trace (i : Phase) (l : LanguageDef.Source) : Option (List Tagged) := do
  let slot := if i = .start then 0 else 1
  let r ← l.rewrites[slot]?
  let [.relationQuery name args] := r.premises | none
  let bs := [("x",i.value)]
  return (framework i).replies (batch i) l (schematic.start r) bs name args bs

def tagged (i : Phase) :=
  (batch i).zipIdx.map fun (p,n) => Tagged.mk (some ⟨n,p⟩) ⟨[i.value],[]⟩

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem ledger (i : Phase) : trace i (stage i).definition = some (tagged i) := by
  have eq : i.image.bind (fun x => trace i x.program) = some (tagged i) := by
    cases i <;> kernel_reflexivity
  rw [Phase.snapshot_eq,Option.bind_some] at eq
  exact eq

theorem same_value :
    (trace .later (stage .later).definition).bind (·[6]?) =
      some ⟨some previous,⟨[c],[]⟩⟩ ∧
    (trace .grown (stage .grown).definition).bind (·[6]?) =
      some ⟨some rival,⟨[c],[]⟩⟩ ∧
    (trace .grown (stage .grown).definition).bind (·[9]?) =
      some ⟨some current,⟨[c],[]⟩⟩ := by
  rw [ledger,ledger]
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem local_difference :
    ((framework .grown).inspect rival.receipt).bind (fun r => r.visits[2]?) = some (localVisit 0) ∧
    ((framework .grown).inspect current.receipt).bind (fun r => r.visits[2]?) = some (localVisit 1) := by
  constructor <;> kernel_reflexivity

end

theorem source_occurrence :
    let a := stage .start
    ∃ (origin : ModuleGrammar.Proofs.Location) (k : FamilyFormation.Site a.signature),
      a.family.origins[2]? = some origin ∧ k.position.val = 2 ∧
      (a.signature.rules.get k.position).body.label = origin.inference.name ∧
      (a.family.inferences.map ModuleGrammar.Proofs.signature)[2]? =
        some (ModuleGrammar.Proofs.signature origin.inference) := by
  intro X
  have proof := inspected
  rw [← Phase.selected_family] at proof
  exact source_site X proof (v := ⟨.inr 2,3,0,[],⟨"valid",[a]⟩⟩) List.mem_cons_self rfl

theorem receiving_occurrence :
    let t := stage .later
    ∃ (origin : ModuleGrammar.Proofs.Location) (k : FamilyFormation.Site t.signature),
      t.family.origins[3]? = some origin ∧ k.position.val = 3 ∧
      (t.signature.rules.get k.position).body.label = origin.inference.name ∧
      (t.family.inferences.map ModuleGrammar.Proofs.signature)[3]? =
        some (ModuleGrammar.Proofs.signature origin.inference) := by
  intro Y
  have proof := moved
  rw [← Phase.selected_family] at proof
  exact source_site Y proof (v := ⟨.inr 3,3,0,[],⟨"accepted",[c]⟩⟩) List.mem_cons_self rfl

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
