module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedBlockObservations

/-!
# Certifying growth one occurrence at a time

A single action on a leg can have a partial domain and can replace a
primitive step by many. Exactly when it is defined on each admitted
occurrence, the leg carries each nonempty history to a unique history.
No test of the size of the replacement is needed for this property.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Interpretations (Object)

variable {A B : Stage} {f : State A → State B}

def Total (u : Action A B f) :=
  ∀ {x y : State A} (e : Firing A) (h : Edge A x y e), (u e h).isSome = true

theorem Total.walk {u : Action A B f} (total : Total u) {x y : State A} (p : Trace A x y) :
    (Action.walk u p).isSome = true := by
  induction p with
  | nil => rfl
  | @cons _ _ _ e h rest ih =>
    obtain ⟨first,ok⟩ := Option.isSome_iff_exists.mp (total e h)
    obtain ⟨later,more⟩ := Option.isSome_iff_exists.mp ih
    refine Option.isSome_iff_exists.mpr ⟨first.val.append _ later,?_⟩
    rw [Action.walk]
    exact Option.bind_eq_some_iff.mpr ⟨first,ok,Option.map_eq_some_iff.mpr ⟨later,more,rfl⟩⟩

theorem Total.image {u : Action A B f} (total : Total u) (p : History A) :
    (imageOf u p).isSome = true := by
  have mapped := congrArg Option.isSome (Action.carry_val u p.block)
  rw [Option.isSome_map, total.walk] at mapped
  rw [imageOf, Option.isSome_map]
  exact mapped

theorem total_iff (u : Action A B f) :
    Total u ↔ ∀ p : History A, ∃! q, (one (X := ⟨A⟩) (Y := ⟨B⟩) f u).carries p q := by
  constructor
  · intro total p
    obtain ⟨y,h⟩ := Option.isSome_iff_exists.mp (total.image p)
    exact ⟨y,h,fun _ k => Option.some.inj (Eq.trans (Eq.symm k) h)⟩
  · intro covers x y e h
    let d := single (x := x) (y := y) e h.down
    obtain ⟨q,hq,_⟩ := covers ⟨x,y,d⟩
    have sent : (imageOf u ⟨x,y,d⟩).isSome = true := Option.isSome_of_eq_some hq
    have same := congrArg Option.isSome (Action.carry_val u d)
    rw [imageOf,Option.isSome_map] at sent
    rw [Option.isSome_map] at same
    have ok : (Action.walk u d.val).isSome = true := same.symm.trans sent
    have h' : Edge A x y e := ⟨h.down⟩
    have atHead : (u e h').isSome = true := by
      obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ok
      unfold d single at hr
      erw [Action.walk.eq_2] at hr
      obtain ⟨q',first,_⟩ := Option.bind_eq_some_iff.mp hr
      exact Option.isSome_of_eq_some first
    have eq : h' = h := by cases h; rfl
    rw [eq] at atHead
    exact atHead

theorem strict_total {X Y : Object} (a : X ⟶ Y) : Total (Action.strict a) :=
  fun _ _ => rfl

theorem total_comp {C : Stage} {g : State B → State C}
    {u : Action A B f} {v : Action B C g} (left : Total u) (right : Total v) :
    Total (Action.compose u v) := by
  apply (total_iff _).mpr
  intro p
  obtain ⟨q,a⟩ := Option.isSome_iff_exists.mp (left.image p)
  obtain ⟨r,b⟩ := Option.isSome_iff_exists.mp (right.image q)
  have both : imageOf (Action.compose u v) p = some r := by
    rw [image_comp,a]; exact b
  exact ⟨r,both,fun _ k => Option.some.inj (Eq.trans (Eq.symm k) both)⟩

theorem Growth.of_occurrences (D : IndDiagram Language)
    (action : ∀ {i j : D.I} (u : i ⟶ j),
      Action (D.F.obj i).stage (D.F.obj j).stage (D.F.map u).term)
    (rep : ∀ {i j : D.I} (u : i ⟶ j), D.F.map u = one (D.F.map u).term (action u))
    (ok : ∀ {i j : D.I} (u : i ⟶ j), Total (action u)) : Growth.Unique D := by
  intro i j u p
  have result := (total_iff (action u)).mp (ok u) p
  exact (show (fun a : D.F.obj i ⟶ D.F.obj j => ∃! q, a.carries p q) (D.F.map u) from
    (congrArg (fun a : D.F.obj i ⟶ D.F.obj j => ∃! q, a.carries p q) (rep u)).mpr result)

#print axioms total_iff
#print axioms total_comp
#print axioms Growth.of_occurrences

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived
