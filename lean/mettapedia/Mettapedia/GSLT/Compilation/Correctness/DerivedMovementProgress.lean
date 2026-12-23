module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementRunning

/-!
# Exact criterion for preserving visible progress

A hidden stretch may contain administrative conversions before,
after and between the firings. It must include a proper source firing.
An infinite sequence of such stretches is exactly the obstruction.
Both tests range over actual permitted images of the interpretation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Map

variable {X Y Z : Object} (r : Map X Y)

/-- Arguments are reversed for the accessibility order. -/
def Hidden (last first : Pattern) : Prop :=
  ∃ xs ys, Checked X.stage first last xs ∧ ¬ Silent xs ∧ r.along xs ys ∧ Silent ys

theorem preserves (halts : WellFounded r.Hidden) : r.PreservesProgress := by
  intro x y ok alive k
  by_contra! silent
  suffices impossible : ∀ a, ∀ i, k ≤ i → x.state i = a → False from
    impossible _ k le_rfl rfl
  intro a
  induction a using halts.induction with
  | h a ih =>
    rintro i after rfl
    obtain ⟨j,later,live⟩ := alive i
    let n := j - i + 1
    have appears : ¬ Silent (x.segment i n) := fun none =>
      live ((x.silence ..).mp none j later (by unfold n;omega))
    have gone : Silent (y.segment i n) :=
      (y.silence ..).mpr (fun t lo _ => silent _ (after.trans lo))
    have edge : r.Hidden (x.state (i+n)) (x.state i) :=
      ⟨_,_,x.legal i n,appears,(r.piece ok i n).2.2,gone⟩
    exact ih _ edge (i+n) (by omega) rfl

theorem stops (productive : r.PreservesProgress) : WellFounded r.Hidden := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨states,edges⟩
  choose src dst checked live along silent using edges
  let x : Run X := ⟨states,src,checked⟩
  let y : Run Y := ⟨_,dst,fun i => r.run (checked i) (along i)⟩
  have yes := productive x y ⟨fun _ => rfl,along⟩ fun n => ⟨n,le_rfl,live n⟩
  obtain ⟨k,_,moves⟩ := yes 0
  exact moves (silent k)

theorem progress_iff : r.PreservesProgress ↔ WellFounded r.Hidden :=
  ⟨r.stops,r.preserves⟩

theorem hidden_trans {x y z : Pattern} (first : r.Hidden y x) (second : r.Hidden z y) :
    r.Hidden z x := by
  obtain ⟨a,b,u,p,m,l⟩ := first
  obtain ⟨c,d,v,_,n,t⟩ := second
  refine ⟨a++c,b++d,(split ..).mpr ⟨_,u,v⟩,?_,(r.cut ..).mpr ⟨_,_,m,n,rfl⟩,?_⟩
  · intro h
    exact p (List.append_eq_nil_iff.mp ((List.filterMap_append ..).symm.trans h)).1
  · exact (List.filterMap_append ..).trans (congrArg₂ List.append l t)

/-- A single actual loop is already fatal. Equality by conversion of
the loop's endpoints suffices when that conversion itself has an image. -/
theorem obstruction {x y : Pattern} (loop : r.Hidden y x) {xs ys : Word}
    (back : Checked X.stage y x xs) (joins : r.along xs ys) (quiet : Silent ys) :
    ¬r.PreservesProgress := by
  obtain ⟨a,b,u,p,m,l⟩ := loop
  intro works
  refine (r.stops works).irrefl.irrefl x ⟨a++xs,b++ys,(split ..).mpr ⟨_,u,back⟩,?_,
    (r.cut ..).mpr ⟨_,_,m,joins,rfl⟩,?_⟩
  · intro h
    exact p (List.append_eq_nil_iff.mp ((List.filterMap_append ..).symm.trans h)).1
  · exact (List.filterMap_append ..).trans (congrArg₂ List.append l quiet)

end Map

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
