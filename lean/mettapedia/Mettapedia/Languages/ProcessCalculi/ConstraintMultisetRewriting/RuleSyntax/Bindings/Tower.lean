module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Nesting

/-!
# Iterating world receipt

A site presentation lets the same construction take its own output as
input. Each layer has one receiver regardless of private program size,
path length or the number of possible private worlds. The interpreter
for the run premise remains a parameter.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Tower

open Interface (Frames)
open Worlds.Packages
open Nesting (Sites inside)

structure Layer {Obj : Type} (Hom : Obj → Obj → Type) (Q : Type) where
  Tm : Obj → Type
  frames : Frames Tm Hom
  Slot : Type
  dec : DecidableEq Slot
  Arg : Type
  Ops : Obj → Type → Type → Type 1
  language : Language Ops Tm Hom Slot Q Arg
  sites : Sites language

attribute [local instance] Layer.dec
variable {Obj Q : Type} {Hom : Obj → Obj → Type} (D : Layer Hom Q)

abbrev World := Snapshot D.Tm D.Slot Q
abbrev run := inside D.frames D.language D.sites

variable (permit : Policy D.frames (run D)) (q weight : Q)

def surround : Layer Hom Q where
  Tm := Term D.Tm (World D)
  frames := extend D.frames _
  Slot := ℕ
  dec := inferInstance
  Arg := ℕ × ℕ
  Ops := WorldStep.Ops Hom D.Tm ℕ (World D) (Trial (run D) permit) Q
  language := WorldStep.language .move ℕ (run D) permit q weight
  sites := {
    Key := fun _ => Unit
    choose := fun _ =>
      ⟨fun _ => PUnit.unit,fun _ => (),fun _ => rfl,fun _ => rfl⟩ }

def tower (test : (inner : Layer Hom Q) → Policy inner.frames (run inner)) :
    ℕ → Layer Hom Q
  | 0 => D
  | n+1 =>
    let lower := tower test n
    surround lower (test lower) q weight

theorem single_site (s : World (surround D permit q weight)) :
    Nonempty ((surround D permit q weight).language.Site s) ∧
    Subsingleton ((surround D permit q weight).language.Site s) :=
  ⟨⟨PUnit.unit⟩,⟨fun _ _ => rfl⟩⟩

def inbox (a : Obj) (w : World D) : Snapshot (Term D.Tm (World D)) ℕ Q :=
  ⟨a,[],{0},fun _ => .inr w⟩

/-- A private execution of any finite length can be published by one
outer move when the policy authorizes that path. -/
theorem enter (a : Obj) (x y : World D) (path : (run D).Path x y)
    (right : permit .move x y path) :
    ∃ t : World (surround D permit q weight),
      (run (surround D permit q weight)).Moves (inbox D a x) t ∧
      t.present = {(1 : ℕ)} ∧ t.label (1 : ℕ) = .inr y := by
  let p : Trial (run D) permit := ⟨.move,x,y,path,right⟩
  let s := (inbox D a x).erase
  have ok : (offer a p 0 1).Admits (extend D.frames _) s :=
    (Worlds.Packages.admits_iff ..).mpr
      ⟨⟨a,D.frames.id a,Interface.Frames.models_nil _⟩,rfl,by simp [s,inbox,Snapshot.erase],
        fun _ => by simp [s,inbox,Snapshot.erase]⟩
  have move := (WorldStep.correspondence (A := run D) (permit := permit)
    (inbox D a x) .move q weight (commit s p 0 1)).mpr
      ((Receive.moves_iff ..).mpr ⟨p,0,1,rfl,ok,rfl⟩)
  obtain ⟨t,h,eq⟩ := move
  refine ⟨t,(Nesting.exact_moves ..).mpr h,?_⟩
  change t.erase.present = {1} ∧ t.erase.label 1 = .inr y
  rw [eq]
  obtain ⟨present,label⟩ := moved s p 0 1 rfl
  exact ⟨by rw [present]; simp [s,inbox,Snapshot.erase],label⟩

/-- Conversely no further state at the prescribed output slot can
be obtained by a successful transmission. -/
theorem enter_iff (a : Obj) (x y : World D) :
    (∃ t : World (surround D permit q weight),
      (run (surround D permit q weight)).Moves (inbox D a x) t ∧
      t.present = {(1 : ℕ)} ∧ t.label (1 : ℕ) = .inr y) ↔
    ∃ path : (run D).Path x y, Nonempty (permit .move x y path) := by
  constructor
  · rintro ⟨t,h,live,val⟩
    have e := (Nesting.exact_moves ..).mp h
    have low := (WorldStep.correspondence (A := run D) (permit := permit)
      (inbox D a x) .move q weight t.erase).mp ⟨t,e,rfl⟩
    obtain ⟨⟨mode,u,v,path,right⟩,i,j,rfl,good,eq⟩ := (Receive.moves_iff ..).mp low
    obtain ⟨_,src,here,_⟩ := (Worlds.Packages.admits_iff ..).mp good
    have hu : x = u := Sum.inr.inj src
    subst u
    let s := (inbox D a x).erase
    let p : Trial (run D) permit := ⟨.move,x,v,path,right⟩
    have hi : i = 0 := Finset.mem_singleton.mp here
    subst i
    have fin : (commit s p 0 j).present = {(1 : ℕ)} ∧ (commit s p 0 j).label 1 = .inr y := by
      have equal : commit s p 0 j = t.erase := eq
      rw [equal]
      exact ⟨live,val⟩
    obtain ⟨keys,out⟩ := moved s p 0 j rfl
    have hj : j = 1 := Finset.mem_singleton.mp (show j ∈ ({1} : Finset ℕ) by
      rw [← fin.1,keys]; simp)
    subst j
    have hv : v = y := Sum.inr.inj (out.symm.trans fin.2)
    subst v
    exact ⟨path,⟨right⟩⟩
  · rintro ⟨path,⟨right⟩⟩
    exact enter D permit q weight a x y path right

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Tower
