module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementVisits

/-!
# Enumerating all images of a typed observation

At a given bound, enumerate only formations at the destination of
each visited rule. Each simultaneous alternative retains all the
proof choices of the original occurrence. Every legal list of
receiving annotations is available from some bound onward.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.ReplacementMap

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages (Stage)
open AuthoredStages.SymbolMap (reader Choice Ticket)
open Control.OperatorTemplates (term)
open ModuleReplay (accept record accept_all)
open TypedFirings (visits)
open FormationChoices (authored all_visits)

variable {A B : Stage} (m : ReplacementMap A B)

def position (i : Choice A) : Fin B.definition.rewrites.length :=
  ⟨m.checked.rules.index i.position.val,by
    obtain ⟨_,_,target⟩ := m.checked.rules.lookup i.position.val
      (A.definition.rewrites.get i.position) (List.getElem?_eq_some_iff.mpr ⟨i.position.isLt,rfl⟩)
    exact (List.getElem?_eq_some_iff.mp target).choose⟩

/-- Use the very same comparison as replay, including the selected
rule and the order in which the caller's variables are looked up. -/
instance decidableMatching (i : Choice A) (j : Choice B) : Decidable (m.matching i j) := by
  unfold matching Visits.respects
  infer_instance

def menu (n : Nat) (i : Choice A) : List (Choice B) :=
  (authored (reader B) B.entry.source (m.position i) n).filter fun j => decide (m.matching i j)

theorem menu_iff (n : Nat) (i : Choice A) (j : Choice B) :
    j ∈ m.menu n i ↔ m.matching i j ∧ j ∈ authored (reader B) B.entry.source j.position n := by
  simp only [menu,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,ok⟩
    have pos : j.position = m.position i := Fin.ext ok.1
    exact ⟨ok, pos.symm ▸ h⟩
  · rintro ⟨ok,h⟩
    have pos : j.position = m.position i := Fin.ext ok.1
    exact ⟨pos ▸ h,ok⟩

def choices (xs : List (Ticket A)) (n : Nat) : List (List (Ticket B)) :=
  match xs.mapM (accept (reader A)) with
  | none => []
  | some a => (a.map (m.menu n)).sections.map (List.map (record (reader B)))

theorem chosen_iff {n : Nat} {xs : List (Choice A)} {ys : List (Choice B)} :
    ys ∈ (xs.map (m.menu n)).sections ↔ List.Forall₂ m.matching xs ys ∧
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

theorem chosen {xs ys} {n : Nat} (h : ys ∈ m.choices xs n) : m.sends xs ys := by
  unfold choices at h
  split at h
  · contradiction
  · rename_i a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨fits,kept⟩ := (m.chosen_iff).mp hb
    refine ⟨a,b,(accept_all _ _ _).mp ha,rfl,?_,fits⟩
    exact fun j mem => (FormationChoices.authored_iff _ _ _).mp ⟨n,kept j mem⟩

theorem supplied {xs ys} (ok : m.sends xs ys) : ∃ k, ∀ n ≥ k, ys ∈ m.choices xs n := by
  obtain ⟨a,b,ha,rfl,kept,fits⟩ := ok
  obtain ⟨k,ready⟩ := all_visits (reader B) B.entry.source b kept
  refine ⟨k,fun n le => ?_⟩
  rw [choices,(accept_all _ _ _).mpr ha]
  exact List.mem_map.mpr ⟨b,(m.chosen_iff).mpr ⟨fits,ready n le⟩,rfl⟩

def images (p : A.Visit) (n : Nat) : List B.Visit :=
  (m.choices p.sites n).filterMap (m.move p)

theorem member {p : A.Visit} {q : B.Visit} {n : Nat} (h : q ∈ m.images p n) :
    m.sends p.sites q.sites ∧ m.move p q.sites = some q := by
  obtain ⟨ys,considered,hit⟩ := List.mem_filterMap.mp h
  have eq : q.sites = ys := by
    obtain ⟨_,_,assigned⟩ := Option.bind_eq_some_iff.mp hit
    cases assigned
    rfl
  rw [eq]
  exact ⟨m.chosen considered,hit⟩

theorem discover (supply : Supplies m.image.action A.provider B.provider)
    (p : A.Visit) {n : Nat} (source : p.verify n) (ys : List (Ticket B)) :
    m.sends p.sites ys ↔
    ∃ q : B.Visit, q.sites = ys ∧ Carries m.image.action m.checked.rules.index p.proof q.proof ∧
      ∃ k, ∀ j ≥ k, q ∈ m.images p j ∧ B.Offered j B.result ∧ q.verify j := by
  constructor
  · intro h
    obtain ⟨i,found⟩ := m.supplied h
    obtain ⟨q,read,how,t,verified⟩ := m.transfer supply p ys source h
    have key : q.sites = ys := by
      obtain ⟨_,_,assigned⟩ := Option.bind_eq_some_iff.mp read
      cases assigned
      rfl
    refine ⟨q,key,how,max i t,fun j le => ⟨?_,verified j (le_trans (le_max_right ..) le)⟩⟩
    exact List.mem_filterMap.mpr ⟨ys,found j (le_trans (le_max_left ..) le),read⟩
  · rintro ⟨q,rfl,_,a,ready⟩
    exact (m.member (ready a le_rfl).1).1

#print axioms discover

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.ReplacementMap
