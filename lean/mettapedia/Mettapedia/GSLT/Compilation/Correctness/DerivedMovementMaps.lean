module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementQuiet

/-!
# Partial interpretations allowing empty images

Every offered image connects the interpreted endpoints and is
checked. A change of representative must have a silent image.
Only firing commands are allowed to produce new commitments.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

structure Object where
  stage : Stage

/-- A proof interpretation chooses one complete image per command.
Either kind of command may lack an image. An equation may never
be turned into a proper firing by this interpretation. -/
@[ext] structure Map (X Y : Object) where
  term : Pattern → Pattern
  sends : Command → Word → Prop
  source : ∀ {c ys}, sends c ys → c.valid X.stage
  image : ∀ {c ys}, sends c ys → Checked Y.stage (term c.first) (term c.last) ys
  quiet : ∀ {c ys}, sends c ys → c.event = none → Silent ys

namespace Map

variable {X Y Z : Object} (r : Map X Y) (s : Map Y Z)

def along : Word → Word → Prop
  | [],ys => ys = []
  | c::cs,ys => ∃ a b, r.sends c a ∧ along cs b ∧ ys = a ++ b

theorem once (c : Command) (ys : Word) : r.along [c] ys ↔ r.sends c ys := by
  simp only [along]
  constructor
  · rintro ⟨a,_,yes,rfl,rfl⟩
    rwa [List.append_nil]
  exact fun h => ⟨_,[],h,rfl,(List.append_nil _).symm⟩

theorem cut (xs ys zs : Word) :
    r.along (xs ++ ys) zs ↔ ∃ a b, r.along xs a ∧ r.along ys b ∧ zs = a ++ b := by
  induction xs generalizing zs with
  | nil =>
    constructor
    · exact fun h => ⟨[],_,rfl,h,rfl⟩
    · rintro ⟨a,b,t,h,rfl⟩
      change a = [] at t
      subst a
      exact h
  | cons c cs ih =>
    rw [List.cons_append,along]
    constructor
    · rintro ⟨a,bs,head,tail,rfl⟩
      obtain ⟨left,right,l,k,rfl⟩ := (ih _).mp tail
      exact ⟨a++left,right,⟨a,left,head,l,rfl⟩,k,(List.append_assoc ..).symm⟩
    · rintro ⟨a,b,⟨x,y,h,rst,rfl⟩,other,rfl⟩
      exact ⟨x,y++b,h,(ih _).mpr ⟨_,_,rst,other,rfl⟩,List.append_assoc ..⟩

theorem run {x y : Pattern} {xs ys : Word} (ok : Checked X.stage x y xs)
    (steps : r.along xs ys) : Checked Y.stage (r.term x) (r.term y) ys := by
  induction xs generalizing x ys with
  | nil =>
    obtain rfl := (nil ..).mp ok
    change ys = [] at steps
    subst ys
    exact (nil ..).mpr rfl
  | cons c cs ih =>
    obtain ⟨rfl,_,tail⟩ := (cons ..).mp ok
    obtain ⟨a,b,first,more,rfl⟩ := steps
    exact (split ..).mpr ⟨_,r.image first,ih tail more⟩

theorem silent {xs ys : Word} (steps : r.along xs ys) (quiet : Silent xs) : Silent ys := by
  induction xs generalizing ys with
  | nil =>
    change ys = [] at steps
    exact steps.symm ▸ rfl
  | cons c cs ih =>
    obtain ⟨a,b,first,more,rfl⟩ := steps
    cases t : c.event with
    | some e => simp [Silent,proper,t] at quiet
    | none =>
      have endAt : Silent cs := by simpa [Silent,proper,t] using quiet
      exact (List.filterMap_append ..).trans (congrArg₂ List.append (r.quiet first t) (ih more endAt))

def identity (X : Object) : Map X X where
  term := id
  sends c ys := c.valid X.stage ∧ ys = [c]
  source h := h.1
  image := by
    rintro c _ ⟨ok,rfl⟩
    exact (cons ..).mpr ⟨rfl,ok,(nil ..).mpr rfl⟩
  quiet := by
    rintro c _ ⟨_,rfl⟩ silent
    simp [Silent,proper,silent]

theorem same (X : Object) (xs ys : Word) :
    (identity X).along xs ys ↔ (∀ c ∈ xs, c.valid X.stage) ∧ ys = xs := by
  induction xs generalizing ys with
  | nil => simp [along]
  | cons c cs ih =>
    constructor
    · rintro ⟨a,b,⟨ok,rfl⟩,tail,rfl⟩
      obtain ⟨rest,rfl⟩ := (ih _).mp tail
      exact ⟨List.forall_mem_cons.mpr ⟨ok,rest⟩,rfl⟩
    · rintro ⟨ok,rfl⟩
      have h := List.forall_mem_cons.mp ok
      exact ⟨[c],cs,⟨h.1,rfl⟩,(ih _).mpr ⟨h.2,rfl⟩,rfl⟩

def comp : Map X Z where
  term := s.term ∘ r.term
  sends c ys := ∃ xs, r.sends c xs ∧ s.along xs ys
  source := by rintro c _ ⟨_,h,_⟩;exact r.source h
  image := by rintro c _ ⟨_,h,k⟩;exact s.run (r.image h) k
  quiet := by rintro c _ ⟨_,h,k⟩ yes;exact s.silent k (r.quiet h yes)

end Map

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
