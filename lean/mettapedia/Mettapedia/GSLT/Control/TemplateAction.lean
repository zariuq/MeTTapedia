module

public import Mettapedia.GSLT.Control.TemplatePositions

/-!
# Lifting a selected occurrence through a template

An argument update is transported once at its computed address. The
final selector may require a binder body, whereas earlier selectors
only enter an application. The same proof applies to congruence and
to any addressed operational relation admitting these positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment substitute substituteList_eq_map)

def position (f : Action) (c : String) (n i : Nat) : List Nat :=
  match lookup f c n with
  | none => [i]
  | some a => (find i a.image).getD []

abbrev Linear (f : Action) := f.all linear = true

theorem locatedAt {f : Action} (h : Linear f) {c : String} {i n : Nat} (inside : i < n)
    {a : Rule} (ok : lookup f c n = some a) :
    Visit i a.image (position f c n i) ∧ position f c n i ≠ [] := by
  have good := List.all_eq_true.mp h a (List.mem_of_find?_eq_some ok)
  obtain ⟨p,seen,ne⟩ := (linear_iff a).mp good i (by rwa [size ok])
  simp only [position,ok,found seen,Option.getD_some]
  exact ⟨seen,ne⟩

section Lift

variable {α : Type} {R : Pattern → List α → Pattern → Prop}
  (arg last : Nat → α)
  (outer : ∀ c pre post x y p, R x p y →
    R (.apply c (pre ++ x :: post)) (arg pre.length :: p) (.apply c (pre ++ y :: post)))

private theorem neighboring {i : Nat} {xs : List Pattern} {σ τ : Assignment}
    (other : ∀ j, j ≠ i → σ j = τ j) (ok : xs.all (independent i)) :
    xs.map (substitute σ) = xs.map (substitute τ) :=
  List.map_congr_left fun x mem => independence (List.all_eq_true.mp ok x mem) other

include outer in
theorem Visit.lift {i : Nat} {x : Pattern} {r : List Nat} (v : Visit i x r) (active : r ≠ [])
    {σ τ : Assignment} (other : ∀ j, j ≠ i → σ j = τ j) {p : List α}
    (inner : ∀ c pre post,
      R (.apply c (pre ++ σ i :: post)) (last pre.length :: p)
        (.apply c (pre ++ τ i :: post))) :
    R (substitute σ x) (path arg last r ++ p) (substitute τ x) := by
  induction v with
  | here => contradiction
  | @through c x left right trail lo hi visit ih =>
    simp only [substitute,substituteList_eq_map,List.map_append,List.map_cons,
      neighboring other lo,neighboring other hi]
    cases trail with
    | nil =>
      cases visit
      simpa only [path,substitute,List.length_map,List.singleton_append] using
        inner c (left.map (substitute τ)) (right.map (substitute τ))
    | cons j rest =>
      simpa only [path,List.length_map,List.cons_append] using
        outer c (left.map (substitute τ)) (right.map (substitute τ)) _ _ _ (ih (by simp))

include outer in
theorem lift_build {f : Action} (h : Linear f) (c : String)
    {xs : List Pattern} {i : Nat} {x y : Pattern} (atArg : xs[i]? = some x) {p : List α}
    (inner : ∀ op pre post,
      R (.apply op (pre ++ x :: post)) (last pre.length :: p) (.apply op (pre ++ y :: post))) :
    R (build f c xs) (path arg last (position f c xs.length i) ++ p) (build f c (xs.set i y)) := by
  have lt := (List.getElem?_eq_some_iff.mp atArg).1
  simp only [build,List.length_set]
  cases used : lookup f c xs.length with
  | none =>
    have before : xs = xs.take i ++ x :: xs.drop (i+1) := by
      conv_lhs => rw [← List.take_append_drop i xs]
      rw [List.drop_eq_getElem_cons lt,(List.getElem?_eq_some_iff.mp atArg).2]
    have after : xs.set i y = xs.take i ++ y :: xs.drop (i+1) := by
      rw [List.set_eq_take_append_cons_drop]
      simp [lt]
    simp only [position,used,path,List.singleton_append,after]
    have lifted := inner c (xs.take i) (xs.drop (i+1))
    rw [← before,List.length_take, min_eq_left lt.le] at lifted
    exact lifted
  | some a =>
    obtain ⟨visit,active⟩ := locatedAt h lt used
    apply visit.lift arg last outer active
    · intro j ne
      simp only [slots,List.getElem?_set_ne (Ne.symm ne)]
    · simp only [slots,atArg,List.getElem?_set_self lt,Option.getD_some]
      exact inner

end Lift

#print axioms lift_build

end Mettapedia.GSLT.Control.OperatorTemplates
