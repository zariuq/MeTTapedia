module

public import Mettapedia.GSLT.Core.CoveredObservations

/-!
# When the chosen representatives of states suffice

Send states to codes in any type. At each code keep the steps and
observations of its representatives. This gives exactly the answers of
each individual representative precisely when equality of codes is a
bisimulation respecting the observations. No computability or branching
assumption is needed. A finite presentation also gives a decision test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.ObservedGSLT

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Ultrainfinite (StepCover)
open IndexedOperational (CoveredTranslation)

universe u v w

variable {S : GSLT.{u}} {Code : Type v} (O : ObservedGSLT.{w} S) (f : S.Term → Code)

/-- Project each actual edge, retaining every possible destination. -/
def image (S : GSLT.{u}) (f : S.Term → Code) := equalityGSLT Code fun c d =>
  ∃ x y, f x = c ∧ f y = d ∧ S.Step x y

def observesAt (a : O.Atom) (c : Code) := ∃ x, f x = c ∧ O.observes a x

def Exact :=
  (∀ x c, (image S f).Step (f x) c ↔ ∃ y, S.Step x y ∧ f y = c) ∧
  ∀ a x, O.observesAt f a (f x) ↔ O.observes a x

theorem exact_iff : O.Exact f ↔ O.IsBisimulation (fun x y => f x = f y) := by
  constructor
  · rintro ⟨step,read⟩
    have move {x y z : S.Term} (e : f x = f y) (h : S.Step x z) :
        ∃ w, S.Step y w ∧ f w = f z :=
      (step y _).mp ⟨x,z,e,rfl,h⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x y e z h
      obtain ⟨w,ok,same⟩ := move e h
      exact ⟨w,ok,same.symm⟩
    · intro x y e z h
      exact move e.symm h
    · intro x y e a
      rw [← read,← read,show f x = f y from e]
  · rintro ⟨⟨forth,_⟩,atoms⟩
    constructor
    · intro x c
      constructor
      · rintro ⟨y,z,same,rfl,h⟩
        obtain ⟨u,step,e⟩ := forth same h
        exact ⟨u,step,e.symm⟩
      · rintro ⟨z,h,rfl⟩
        exact ⟨x,z,rfl,rfl,h⟩
    · intro a x
      exact ⟨fun ⟨_,e,v⟩ => (atoms e a).mp v,fun h => ⟨x,rfl,h⟩⟩

variable {O}

theorem Exact.outcomes {f : S.Term → Code} (exactAt : O.Exact f) (x : S.Term) :
    (image S f).IsNormalForm (f x) ↔ S.IsNormalForm x := by
  change (¬ ∃ y, (image S f).Step (f x) y) ↔ ¬ ∃ y, S.Step x y
  apply not_congr
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨t,move,_⟩ := (exactAt.1 x y).mp h
    exact ⟨t,move⟩
  · rintro ⟨y,move⟩
    exact ⟨f y,(exactAt.1 _ _).mpr ⟨y,move,rfl⟩⟩

theorem Exact.cover {f : S.Term → Code} (exactAt : O.Exact f) : StepCover S (image S f) f where
  mapStep := fun {x y} h => ⟨x,y,rfl,rfl,h⟩
  liftStep := fun {x c} h => (exactAt.1 x c).mp h

/-- A map of theories also has to respect the source equations. -/
def Exact.translation {D : Type u} {code : S.Term → D} (exactAt : O.Exact code)
    (invariant : ∀ {x y}, S.Equiv x y → code x = code y) : CoveredTranslation S (image S code) where
  mapTerm := code
  mapEquiv := fun h => invariant h
  cover := exactAt.cover

variable (O)

theorem classes (invariant : ∀ {x y}, S.Equiv x y → ∀ a, O.observes a x ↔ O.observes a y) :
    O.Exact (Quotient.mk S.equations) := by
  rw [exact_iff]
  have same {x y : S.Term} : Quotient.mk S.equations x = Quotient.mk _ y ↔ S.Equiv x y :=
    ⟨Quotient.exact,Quotient.sound⟩
  refine ⟨⟨?_,?_⟩,fun _ _ h => invariant (same.mp h)⟩
  · intro x y h z step
    obtain ⟨u,s,e⟩ := S.rewrites_resp_left (same.mp h) step
    exact ⟨u,s,same.mpr e⟩
  · intro x y h z step
    obtain ⟨u,s,e⟩ := S.rewrites_resp_left (same.mp h.symm) step
    exact ⟨u,s,(same.mpr e).symm⟩

section Decision

variable [DecidableEq Code] [DecidableRel S.Step] [∀ a, DecidablePred (O.observes a)]

/-- Testing both orders of each pair supplies both directions. -/
def check (states : List S.Term) (atoms : List O.Atom) : Bool :=
  states.all fun x => states.all fun y =>
    if f x = f y then
      (atoms.all fun a => decide (O.observes a x ↔ O.observes a y)) &&
      states.all fun z => if S.Step x z then
        states.any fun t => decide (S.Step y t ∧ f z = f t)
      else true
    else true

theorem check_iff (states : List S.Term) (atoms : List O.Atom)
    (all : ∀ x, x ∈ states) (listed : ∀ a, a ∈ atoms) :
    O.check f states atoms ↔ O.Exact f := by
  rw [exact_iff]
  have active (p : Prop) [Decidable p] (b : Bool) : (if p then b else true) = true ↔ (p → b) := by
    by_cases h : p <;> simp [h]
  simp only [check, active, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have move {x y z} (same : f x = f y) (step : S.Step x z) :
        ∃ u, S.Step y u ∧ f z = f u := by
      obtain ⟨u,_,occupied⟩ := (h x (all x) y (all y) same).2 z (all z) step
      exact ⟨u,occupied⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x y e z m
      exact move e m
    · intro x y e z h
      obtain ⟨u,go,v⟩ := move e.symm h
      exact ⟨u,go,v.symm⟩
    · intro x y e a
      exact (h x (all x) y (all y) e).1 a (listed a)
  · rintro ⟨⟨move,_⟩,seen⟩ x _ y _ same
    refine ⟨fun a _ => seen same a,?_⟩
    intro z _ h
    obtain ⟨u,go,v⟩ := move same h
    exact ⟨u,all u,go,v⟩

end Decision

end Mettapedia.GSLT.ObservedGSLT
