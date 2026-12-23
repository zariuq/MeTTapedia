module

public import Mettapedia.SetTheory.Profiles.ProfileGraphReadoutPresentations

/-!
# Numbering a finite incidence presentation

Given a numbering of its nodes, an ordered list of ports at each node
becomes a finite pointed picture. Port order and repetition survive
indexing. The decoration depends only on the incidence relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations

open Mettapedia.TypeTheory.MaterialSets.Hypersets

namespace Numbering

variable {A : Type} {m : ℕ} (e : A ≃ Fin m) (x : A) (ports : A → List A)

def portNumber (a : A) := (e a).val

def table : Raw :=
  ⟨portNumber e x,List.ofFn fun i : Fin m => (ports (e.symm i)).map (portNumber e)⟩

theorem legal : Valid (table e x ports) := by
  constructor
  · simpa only [table,List.length_ofFn,portNumber] using (e x).isLt
  · intro r hr k hk
    simp only [table,List.mem_ofFn] at hr
    obtain ⟨i,rfl⟩ := hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hk
    simpa only [table,List.length_ofFn,portNumber] using (e a).isLt

def picture : Checked := ⟨table e x ports,legal e x ports⟩

def address : A ≃ Node (picture e x ports) :=
  e.trans (finCongr (by simp [picture,table]))

theorem address_val (a : A) : (address e x ports a).val = (e a).val := rfl

theorem address_root : address e x ports x = root (picture e x ports) :=
  Fin.ext rfl

theorem port_list (a : A) :
    row (picture e x ports) (address e x ports a) = (ports a).map (portNumber e) := by
  simp only [row,picture,table,List.getElem_ofFn]
  change (ports (e.symm (e a))).map (portNumber e) = _
  rw [e.symm_apply_apply]

theorem incident (a b : A) :
    edge (picture e x ports) (address e x ports a) (address e x ports b) ↔ b ∈ ports a := by
  rw [edge,address_val,port_list,List.mem_map]
  exact ⟨fun ⟨y,h,eq⟩ => e.injective (Fin.ext eq : e y = e b) ▸ h,fun h => ⟨b,h,rfl⟩⟩

theorem maps (r : A → A → Prop) (agree : ∀ a b, b ∈ ports a ↔ r a b) :
    IsBoundedMorphism r (edge (picture e x ports)) (address e x ports) := by
  constructor
  · intro a b h
    exact (incident e x ports a b).mpr ((agree a b).mpr h)
  · intro a b h
    obtain ⟨y,rfl⟩ := (address e x ports).surjective b
    exact ⟨y,(agree a y).mp ((incident e x ports a y).mp h),rfl⟩

theorem decoration (r : A → A → Prop) (agree : ∀ a b, b ∈ ports a ↔ r a b) :
    material (picture e x ports) = HSet.decorate r x := by
  rw [material,← address_root]
  exact (maps e x ports r agree).decorate_apply x

theorem realizable [Finite A] (r : A → A → Prop) (a : A) :
    ∃ p : Checked, material p = HSet.decorate r a := by
  classical
  let _ := Fintype.ofFinite A
  let links := fun u => (Finset.univ.filter (r u)).toList
  exact ⟨_,decoration (Fintype.equivFin A) a links r (by simp [links])⟩

end Numbering

end Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
