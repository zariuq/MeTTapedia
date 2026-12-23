module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementProgress

/-!
# Which cycle hides a firing?

Look only at commands admitting an image with no proper event.
Conversions can connect two states but cannot by themselves witness
failure. A hidden loop must use a real source firing along the way.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Map

open Relation (ReflTransGen)

variable {X Y : Object} (r : Map X Y)

def suppressed (c : Command) := ∃ ys, r.sends c ys ∧ Silent ys
def leads (x y : Pattern) := ∃ c, r.suppressed c ∧ c.first = x ∧ c.last = y
def passage (x y : Pattern) :=
  ∃ xs ys, Checked X.stage x y xs ∧ r.along xs ys ∧ Silent ys

theorem single_passage {c : Command} (yes : r.suppressed c) :
    r.passage c.first c.last := by
  obtain ⟨ys,sent,quiet⟩ := yes
  exact ⟨[c],ys,(Path.single c (r.source sent)).checked,
    (r.once ..).mpr sent,quiet⟩

theorem empty_passage (x : Pattern) : r.passage x x :=
  ⟨[],[],(nil ..).mpr rfl,rfl,rfl⟩

theorem transit {x y z : Pattern} (l : r.passage x y) (m : r.passage y z) :
    r.passage x z := by
  obtain ⟨a,b,u,i,p⟩ := l
  obtain ⟨c,d,v,j,q⟩ := m
  exact ⟨a++c,b++d,(split ..).mpr ⟨_,u,v⟩,(r.cut ..).mpr ⟨_,_,i,j,rfl⟩,
    (List.filterMap_append ..).trans (congrArg₂ List.append p q)⟩

theorem decomposed {xs ys : Word} : Silent (xs ++ ys) ↔ Silent xs ∧ Silent ys := by
  simp only [Silent,proper,List.filterMap_append,List.append_eq_nil_iff]

theorem passage_iff (x y : Pattern) :
    r.passage x y ↔ ReflTransGen r.leads x y := by
  constructor
  · rintro ⟨xs,ys,checked,sent,gone⟩
    induction xs generalizing x ys with
    | nil =>
      obtain rfl := (nil ..).mp checked
      exact .refl
    | cons c cs ih =>
      obtain ⟨rfl,_,tail⟩ := (cons ..).mp checked
      obtain ⟨a,b,one,more,rfl⟩ := sent
      obtain ⟨hidden,silent⟩ := decomposed.mp gone
      exact .head ⟨c,⟨a,one,hidden⟩,rfl,rfl⟩ (ih _ _ tail more silent)
  · intro steps
    induction steps with
    | refl => exact r.empty_passage _
    | tail _ edge ih =>
      obtain ⟨_,hidden,rfl,rfl⟩ := edge
      exact r.transit ih (r.single_passage hidden)

theorem cause {x y : Pattern} (h : r.Hidden y x) (back : r.passage y x) :
    ∃ c, r.suppressed c ∧ c.event.isSome ∧ r.passage c.last c.first := by
  obtain ⟨xs,ys,checked,active,sent,gone⟩ := h
  induction xs generalizing x ys with
  | nil => exact (active rfl).elim
  | cons c cs ih =>
    obtain ⟨rfl,_,tail⟩ := (cons ..).mp checked
    obtain ⟨a,b,one,more,rfl⟩ := sent
    obtain ⟨hidden,silent⟩ := decomposed.mp gone
    have first : r.suppressed c := ⟨a,one,hidden⟩
    cases t : c.event with
    | some e => exact ⟨c,first,Option.isSome_of_eq_some t,r.transit ⟨cs,b,tail,more,silent⟩ back⟩
    | none =>
      have live : ¬ Silent cs := by simpa [Silent,proper,t] using active
      exact ih (r.transit back (r.single_passage first)) _ tail live more silent

theorem loop_iff :
    (∃ x, r.Hidden x x) ↔
      ∃ c, r.suppressed c ∧ c.event.isSome ∧ ReflTransGen r.leads c.last c.first := by
  constructor
  · rintro ⟨x,edge⟩
    obtain ⟨c,quiet,active,back⟩ := r.cause edge (r.empty_passage x)
    exact ⟨c,quiet,active,(r.passage_iff ..).mp back⟩
  rintro ⟨c,⟨a,one,quiet⟩,active,back⟩
  obtain ⟨cs,ys,tail,sent,silent⟩ := (r.passage_iff ..).mpr back
  refine ⟨c.first,c::cs,a++ys,(cons ..).mpr ⟨rfl,r.source one,tail⟩,?_,
    ⟨_,_,one,sent,rfl⟩,decomposed.mpr ⟨quiet,silent⟩⟩
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp active
  simp [Silent,proper,he]

end Map

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
