module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallSteps

/-!
# Reading the executing population

The same book can serve different tasks. A step leaves all books
unchanged and replaces one occurrence in the population. A multiset
remembers repeated equal tasks. Their live addresses can be recovered
before choosing which one fires.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls

open Interface (Frames)
open Worlds.Packages (Term extend)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {O P Q Y S G : Type}

open LocalProgram (consistent)
open MeTTaCalculus.OccurrenceCommits (fire)
variable [DecidableEq O] (X : Frames Tm Hom) (s : World Tm O P Q Y S G)

def books (j : O) := read ((Access.atCut s).slot j)

def active {T : Type} : T ⊕ Row O P Q Y S → Option (O × S)
  | .inr (.task j x) => some (j,x)
  | _ => none

def tasks : Multiset (O × S) := (s.present.val.map s.label).filterMap active

def valid := consistent (extend X _) s.frame s.facts

theorem books_iff (j : O) (b : Book P Q Y) :
    books s j = some b ↔ (Access.atCut s).slot j = some (.inr (.library b)) := by
  unfold books
  cases (Access.atCut s).slot j with
  | none => simp [read]
  | some t =>
    cases t with
    | inl => simp [read]
    | inr r => cases r <;> simp [read]

theorem member (j : O) (x : S) :
    (j,x) ∈ tasks s ↔ ∃ i, (Access.atCut s).slot i = some (.inr (.task j x)) := by
  rw [tasks,Multiset.mem_filterMap]
  constructor
  · rintro ⟨t,h,a⟩
    obtain ⟨i,hi,found⟩ := Multiset.mem_map.mp h
    refine ⟨i,(live_slot ..).mpr ⟨hi,?_⟩⟩
    rw [found]
    cases t with
    | inl => contradiction
    | inr r =>
      cases r with
      | library => contradiction
      | task => cases a; rfl
  · rintro ⟨i,h⟩
    obtain ⟨hi,found⟩ := (live_slot ..).mp h
    exact ⟨_,Multiset.mem_map.mpr ⟨i,hi,found⟩,rfl⟩

abbrev rest (i : O) :=
  (((s.present.erase i).val.map s.label).filterMap active)

theorem chosen {i j : O} {x : S} (job : (Access.atCut s).slot i = some (.inr (.task j x))) :
    tasks s = (j,x) ::ₘ rest s i := by
  obtain ⟨hi,hx⟩ := (live_slot ..).mp job
  have split : s.present.val = i ::ₘ (s.present.erase i).val := by
    exact (congrArg Finset.val (Finset.insert_erase hi)).symm.trans
      (Finset.insert_val_of_notMem (Finset.notMem_erase i s.present))
  unfold tasks
  rw [split,Multiset.map_cons,hx]
  exact Multiset.filterMap_cons_some _ _ _ rfl

theorem present (arg : Args O P) (r : O × S) :
    (next X s arg r).present = insert arg.2.1 (s.present.erase arg.1) := by
  ext i
  simp [next,publish,change,edit,Selection.commit,fire,and_comm]

theorem created (arg : Args O P) (j : O) (z : S) :
    (next X s arg (j,z)).label arg.2.1 = .inr (.task j z) := by
  simp [next,publish,relabel,change,edit]

theorem untouched (arg : Args O P) (r : O × S) {i : O} (h : i ≠ arg.2.1) :
    (next X s arg r).label i = s.label i := by
  simp only [next,publish,change,edit,relabel,h,↓reduceIte]
  exact (extend X _).act_id _

theorem populated {i o : O} (p : Option P) (j : O) (z : S) (fresh : o ∉ s.present) :
    tasks (next X s (i,o,p) (j,z)) = (j,z) ::ₘ rest s i := by
  have free : o ∉ s.present.erase i := fun h => fresh (Finset.mem_erase.mp h).2
  have other : (s.present.erase i).val.map (next X s (i,o,p) (j,z)).label =
      (s.present.erase i).val.map s.label := by
    apply Multiset.map_congr rfl
    intro k live
    have different : k ≠ o := fun h => free (h ▸ live)
    exact untouched X s _ _ different
  unfold tasks
  erw [present,Finset.insert_val_of_notMem free, Multiset.map_cons,other,created]
  exact Multiset.filterMap_cons_some _ _ _ rfl

theorem directory {i o j : O} {x : S} (p : Option P) (z : S)
    (job : (Access.atCut s).slot i = some (.inr (.task j x))) (fresh : o ∉ s.present) :
    books (next X s (i,o,p) (j,z)) = books s := by
  funext k
  obtain ⟨live,task⟩ := (live_slot ..).mp job
  have ne : i ≠ o := fun h => fresh (h ▸ live)
  by_cases out : k = o
  · subst k
    unfold books
    simp only [Access.atCut]
    erw [present, ite_eq_left (Finset.mem_insert_self _ _),ite_eq_right fresh,created]
    rfl
  by_cases gone : k = i
  · subst k
    unfold books
    simp only [Access.atCut]
    erw [present,ite_eq_left live,task]
    simp [read,ne]
  · unfold books
    simp only [Access.atCut]
    erw [present,untouched X s _ _ out]
    simp [out,gone]
    rfl

theorem valid_next (args : Args O P) (r : O × S) :
    valid X (next X s args r) ↔ valid X s := by
  unfold valid
  change consistent (extend X _) s.frame ((change X s args r).facts (extend X _) s) ↔ _
  rw [facts]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls
