module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementMaps

/-!
# Composition through an intermediate history, including silence

Substitute a whole word of commands for each command. A missing
image halts that translation. An empty image succeeds and contributes
the empty word at the indicated term. The intermediate itinerary
exists even when every input command disappears.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (LaxRelFunctor)

variable {X Y Z : Object}

namespace Map

variable (r : Map X Y) (s : Map Y Z)

theorem composition (xs zs : Word) :
    (r.comp s).along xs zs ↔ ∃ ys, r.along xs ys ∧ s.along ys zs := by
  induction xs generalizing zs with
  | nil => simp [along]
  | cons c cs ih =>
    rw [along]
    constructor
    · rintro ⟨a,b,⟨d,l,t⟩,more,rfl⟩
      obtain ⟨ys,lp,rp⟩ := (ih _).mp more
      exact ⟨d++ys,⟨d,ys,l,lp,rfl⟩,(s.cut ..).mpr ⟨a,b,t,rp,rfl⟩⟩
    · rintro ⟨_,⟨a,b,left,right,rfl⟩,all⟩
      obtain ⟨d,e,l,t,rfl⟩ := (s.cut ..).mp all
      exact ⟨d,e,⟨a,left,l⟩,(ih _).mpr ⟨b,right,t⟩,rfl⟩

theorem id_left : (identity X).comp r = r := by
  refine Map.ext rfl ?_
  funext c ys
  apply propext
  constructor
  · rintro ⟨_,⟨_,rfl⟩,image⟩
    exact (r.once ..).mp image
  intro hit
  exact ⟨[c],⟨r.source hit,rfl⟩,(r.once ..).mpr hit⟩

theorem id_right : r.comp (identity Y) = r := by
  refine Map.ext rfl ?_
  funext c ys
  apply propext
  constructor
  · rintro ⟨_,hit,all⟩
    obtain ⟨_,rfl⟩ := (same ..).mp all
    exact hit
  intro hit
  exact ⟨_,hit,(same ..).mpr ⟨(r.image hit).2,rfl⟩⟩

theorem assoc {V : Object} (t : Map Z V) :
    (r.comp s).comp t = r.comp (s.comp t) := by
  refine Map.ext rfl ?_
  funext c zs
  apply propext
  constructor
  · rintro ⟨ys,⟨xs,a,b⟩,d⟩
    exact ⟨xs,a,(s.composition t ..).mpr ⟨ys,b,d⟩⟩
  rintro ⟨xs,a,h⟩
  obtain ⟨ys,b,d⟩ := (s.composition t ..).mp h
  exact ⟨ys,⟨xs,a,b⟩,d⟩

def carries (p : Path X.stage) (q : Path Y.stage) :=
  q.start = r.term p.start ∧ q.finish = r.term p.finish ∧ r.along p.steps q.steps

theorem identity_iff (p q : Path X.stage) :
    (identity X).carries p q ↔ p = q := by
  rw [carries,same]
  constructor
  · rintro ⟨x,_,_,es⟩
    exact Path.agree _ _ x.symm es.symm
  rintro rfl
  exact ⟨rfl,rfl,p.checked.2,rfl⟩

theorem carries_comp (p : Path X.stage) (q : Path Z.stage) :
    (r.comp s).carries p q ↔ ∃ b, r.carries p b ∧ s.carries b q := by
  constructor
  · rintro ⟨first,last,both⟩
    obtain ⟨ys,l,t⟩ := (r.composition s ..).mp both
    exact ⟨⟨_,_,ys,r.run p.checked l⟩,⟨rfl,rfl,l⟩,first,last,t⟩
  · rintro ⟨d,⟨x,y,l⟩,a,b,t⟩
    exact ⟨a.trans (congrArg s.term x),b.trans (congrArg s.term y),
      (r.composition s ..).mpr ⟨_,l,t⟩⟩

end Map

instance : Category Object where
  Hom := Map
  id := Map.identity
  comp := Map.comp
  id_comp := Map.id_left
  comp_id := Map.id_right
  assoc f g h := Map.assoc f g h

def paths : LaxRelFunctor.{0} Object where
  obj X := Path X.stage
  rel r := Map.carries r
  rel_id _ _ := (Map.identity_iff ..).mpr rfl
  rel_comp _ _ _ _ _ x y := (Map.carries_comp ..).mpr ⟨_,x,y⟩

theorem strict : paths.Strict where
  normal _ _ _ := (Map.identity_iff ..).mp
  factor _ _ _ _ := (Map.carries_comp ..).mp

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
