import Mettapedia.GSLT.Compilation.Correctness.CertifiedEvidence

/-!
# Inference positions of the installed partition theories

Each citation contains a validated formation at the specific position.
The indices are those of the selected theory before compilation.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open ModuleGrammar
open Mettapedia.GSLT.LanguageDef.ModuleSource

theorem citation {n : String} (a : ModuleAt files (request n)) (i : Nat) (label : String)
    (h : (a.family.origins.map (·.inference.name))[i]? = some label) :
    ∃ k : FamilyFormation.Site a.signature, k.position.val = i ∧
      (a.signature.rules.get k.position).body.label = label := by
  rw [List.getElem?_map] at h
  obtain ⟨row,here,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨bound,same⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨k,index,name,_⟩ := a.inference ⟨i,bound⟩
  exact ⟨k,index,name.trans (congrArg (fun r : Proofs.Location => r.inference.name) same)⟩

theorem verified {source : Files String} {q : Request} {p : Reader.Parse}
    {a : ModuleAt source q} {t : Files Mettapedia.Languages.MeTTa.OSLFCore.Atom}
    (hit : (verify source q p).head? = some a)
    (parsed : Notation.reader.fileTrees source p = some t) : read q t = some a.family := by
  unfold verify at hit
  split at hit
  · contradiction
  rename_i tree checked
  obtain rfl := Option.some.inj (checked.symm.trans parsed)
  split at hit
  · contradiction
  rename_i s seen
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hit)
  exact seen

theorem names {n : String} (a : ModuleAt files (request n)) (hit : first n = some a)
    (labels : List String)
    (h : (before inferInstance (chosen n)).map
      (fun p => (p.2.flatMap Judgments.Blocks.inferences).map (·.name)) = some labels) :
    a.family.origins.map (·.inference.name) = labels := by
  have selected : read (request n) trees = some a.family := verified hit parsed
  rw [at_name] at selected
  have sel : Proofs.select (chosen n) = some a.family := (Option.filter_eq_some_iff.mp selected).1
  rw [input_of_selection sel,Option.map_some,Option.some.injEq] at h
  rw [← Proofs.labels]
  exact h

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem frame_names (a : ModuleAt files (request "Flat")) (hit : first "Flat" = some a) :
    a.family.origins.map (·.inference.name) = ["OkA","OkB","OkUnit","OkPair","Both"] := by
  apply names a hit
  rw [dataFlat]
  kernel_reflexivity

theorem proof_name (a : ModuleAt files (request "Claims")) (hit : first "Claims" = some a) :
    a.family.origins.map (·.inference.name) = ["Proof"] := by
  apply names a hit
  kernel_reflexivity

end

theorem both (a : ModuleAt files (request "Flat")) (hit : first "Flat" = some a) :
    ∃ k : FamilyFormation.Site a.signature, k.position.val = 4 ∧
      (a.signature.rules.get k.position).body.label = "Both" := by
  apply citation a 4 "Both"
  rw [frame_names a hit]
  rfl

theorem okPair (a : ModuleAt files (request "Flat")) (hit : first "Flat" = some a) :
    ∃ k : FamilyFormation.Site a.signature, k.position.val = 3 ∧
      (a.signature.rules.get k.position).body.label = "OkPair" := by
  apply citation a 3 "OkPair"
  rw [frame_names a hit]
  rfl

theorem conditional_site (a : ModuleAt files (request "Claims")) (hit : first "Claims" = some a) :
    ∃ k : FamilyFormation.Site a.signature, k.position.val = 0 ∧
      (a.signature.rules.get k.position).body.label = "Proof" := by
  apply citation a 0 "Proof"
  rw [proof_name a hit]
  rfl

theorem flat_both :
    ∃ k : FamilyFormation.Site flat.signature, k.position.val = 4 ∧
      (flat.signature.rules.get k.position).body.label = "Both" :=
  both flat (issued_eq "Flat" flat_installed)

theorem claims_proof :
    ∃ k : FamilyFormation.Site conditional.signature, k.position.val = 0 ∧
      (conditional.signature.rules.get k.position).body.label = "Proof" :=
  conditional_site conditional (issued_eq "Claims" claims_installed)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
