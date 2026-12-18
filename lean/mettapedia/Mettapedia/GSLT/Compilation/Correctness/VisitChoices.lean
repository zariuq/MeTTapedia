module

public import Mettapedia.GSLT.Compilation.Correctness.StructuralVisits

/-!
# Finding the receiving formations of a typed observation

At each source visit inspect just its image position. An interpretation
need not choose among equally valid formations. The product of these
independent finite lists gives all certificates at the current depth,
including different choices on repeated visits. Every legal certificate
is present from some depth onward.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.SymbolMap

open ModuleReplay (accept record accept_all)
open FormationImages (formation)
open FormationChoices (authored all_visits)

variable {A B : Stage} (f : SymbolMap A B)

def destination (i : Choice A) : Fin B.definition.rewrites.length :=
  ⟨f.presentation.rules.index i.position.val,by
    have target := f.presentation.rules.lookup i.position.val
      (A.definition.rewrites.get i.position) (List.getElem?_eq_some_iff.mpr ⟨i.position.isLt,rfl⟩)
    exact (List.getElem?_eq_some_iff.mp target).choose⟩

def menu (n : Nat) (i : Choice A) : List (Choice B) :=
  (authored (reader B) B.entry.source (f.destination i) n).filter fun j =>
    decide (j.position = f.destination i) &&
      decide (j.result.formation = formation f.presentation.symbols i.result.formation)

theorem menu_iff (n : Nat) (i : Choice A) (j : Choice B) :
    j ∈ f.menu n i ↔
      f.matching i j ∧ j ∈ authored (reader B) B.entry.source j.position n := by
  simp only [menu,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,eq,valid⟩
    rw [eq]
    exact ⟨FormationImages.aligned_of_direct f.presentation _ _ (fun _ => rfl) (fun _ => rfl)
      (congrArg Fin.val eq) valid,h⟩
  · rintro ⟨⟨eq,valid⟩,h⟩
    have pos : j.position = f.destination i := Fin.ext eq
    rw [pos] at h
    exact ⟨h,pos,valid.1⟩

def choices (xs : List (Ticket A)) (n : Nat) : List (List (Ticket B)) :=
  match xs.mapM (accept (reader A)) with
  | none => []
  | some a => (a.map (f.menu n)).sections.map (List.map (record (reader B)))

theorem chosen_iff {n : Nat} {xs : List (Choice A)} {ys : List (Choice B)} :
    ys ∈ (xs.map (f.menu n)).sections ↔ List.Forall₂ f.matching xs ys ∧
      ∀ j ∈ ys, j ∈ authored (reader B) B.entry.source j.position n := by
  rw [List.mem_sections,List.forall₂_map_right_iff]
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons i xs ih =>
    cases ys with
    | nil => simp
    | cons j ys =>
      rw [List.forall₂_cons,List.forall₂_cons,List.forall_mem_cons,ih,menu_iff]
      tauto

theorem chosen {xs ys} {n : Nat} (h : ys ∈ f.choices xs n) :
    f.sends xs ys := by
  unfold choices at h
  split at h
  · contradiction
  · rename_i a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨fits,kept⟩ := (f.chosen_iff).mp hb
    refine (f.sends_iff _ _).mpr ⟨a,b,(accept_all _ _ _).mp ha,rfl,?_,fits⟩
    exact fun j mem => (FormationChoices.authored_iff _ _ _).mp ⟨n,kept j mem⟩

theorem supplied {xs ys} (ok : f.sends xs ys) :
    ∃ k, ∀ n ≥ k, ys ∈ f.choices xs n := by
  obtain ⟨a,b,ha,rfl,kept,fits⟩ := (f.sends_iff _ _).mp ok
  obtain ⟨k,ready⟩ := all_visits (reader B) B.entry.source b kept
  refine ⟨k,fun n le => ?_⟩
  rw [choices,(accept_all _ _ _).mpr ha]
  exact List.mem_map.mpr ⟨b,(f.chosen_iff).mpr ⟨fits,ready n le⟩,rfl⟩

/-- All legal alternatives are found, including the receiving proof,
without supplying any candidate target trace to the search. -/
theorem discover (p : A.Visit) {n : Nat} (source : p.verify n) (ys : List (Ticket B)) :
    f.sends p.sites ys ↔
    ∃ k, ∀ m ≥ k, ys ∈ f.choices p.sites m ∧ B.Offered m B.result ∧ (f.send p ys).verify m := by
  constructor
  · intro h
    obtain ⟨i,found⟩ := f.supplied h
    obtain ⟨j,verified⟩ := f.transfer p ys source h
    exact ⟨max i j,fun m le =>
      ⟨found m (le_trans (le_max_left ..) le),verified m (le_trans (le_max_right ..) le)⟩⟩
  · rintro ⟨k,ready⟩
    exact f.chosen (ready k le_rfl).1

#print axioms chosen
#print axioms discover

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.SymbolMap
