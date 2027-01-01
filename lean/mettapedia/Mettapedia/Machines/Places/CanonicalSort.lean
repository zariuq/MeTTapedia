module

public import Mettapedia.Machines.ImageObservation
public import Mettapedia.Machines.Places.IndexFormation

/-!
# Comparing sort forms without reading back the two trees

A sort position admits the name equation. All arguments below a
family are ordinary term positions, even when those arguments look
like sorts. The mode is carried on the child view, including when
the child is supplied by substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Canonical

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees ImageAgreement Binders

variable {N : Type}

abbrev Place (N : Type) := View (Tree N)
abbrev Request (N : Type) := Bool × Place N

def act (sort : Bool) (x : Tree N) := if sort then form x else x

def name : Bool → Label (Head N) → Label (Head N)
  | true, .node h ds => .node (spell h ds) ds
  | _, l => l

def child : Bool → Label (Head N) → Nat → Bool
  | true, .node h ds, _ => through h ds
  | _, _, _ => false

private theorem indices (xs : Row N) :
    (Images.fields xs).map Prod.fst = scope xs := by
  induction xs using Fields.rec (motive_1 := fun _ => True) with
  | nil => rfl
  | cons _ _ _ _ ih => rw [Images.fields,List.map_cons,scope,ih]
  | idx | node => trivial

private theorem arguments (xs : Row N) :
    (Images.fields (parts xs)).map Prod.snd =
      ((Images.fields xs).map Prod.snd).map form := by
  induction xs using Fields.rec (motive_1 := fun _ => True) with
  | nil => rfl
  | cons _ _ _ _ ih => rw [Images.fields,List.map_cons,List.map_cons,parts,Images.fields,List.map_cons,ih]
  | idx | node => trivial

private theorem children (mode : Bool) (xs : List (Tree N)) :
    (xs.mapIdx (fun _ x => (mode,x))).map (fun p => act p.1 p.2) = xs.map (act mode) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map,List.getElem?_mapIdx,Option.map_map]
  rfl

theorem layer (sort : Bool) (t : Tree N) :
    (decorate name child sort (Images.look t).outer).read (fun v => act v.1 v.2) =
      (Images.look (act sort t)).outer := by
  cases t with
  | idx i => cases sort <;> rfl
  | node h xs =>
    cases sort with
    | false =>
      simp only [decorate,Images.look,Form.outer,name,child,Layer.read,children]
      simp [act]
    | true =>
      simp only [decorate,Images.look,Form.outer,indices,name,child,Layer.read,children]
      cases pass : through h (scope xs) <;>
        simp [act,form,pass,indices,scope_parts,arguments]

variable [DecidableEq N]

def view : Observation (Images.machine (H := Head N)).split Bool :=
  ⟨act,name,child,layer⟩

def machine := Observation.machine Images.machine (view (N := N))

theorem reads (s : Bool) (p : Place N) :
    machine.read (s,p) = act s (Images.read p) := rfl

theorem compares {State : Type} (cache : History (Request N) State)
    (safe : cache.hits ⊆ machine.earlyRegion) (x y : Place N) :
    (∃ limit, machine.attempt cache limit limit (true,x) (true,y)) ↔
      Same (Images.read x) (Images.read y) := by
  rw [Machine.some_budget_iff _ _ safe,reads,reads,← form_iff]
  rfl

end Mettapedia.Machines.SortSpelling.Canonical
