module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedEventPaths
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality

/-! # Partial actions at a specific root occurrence -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)

def rootEq (e : Event) (x : Pattern) (w : Witness) (y : Pattern) :
    Decidable (e = root x w y) := by
  letI : DecidableEq Witness := witnessEq
  obtain ⟨s,a,p,⟨xs,b,d,c⟩,m,t,i,j⟩ := e
  cases p with
  | cons => exact isFalse (fun h => nomatch h)
  | nil =>
    exact decidable_of_iff (s = x ∧ a = x ∧ xs = [] ∧ b = x ∧ d = w ∧ c = y ∧
      m = y ∧ t = y ∧ i = 0 ∧ j = 0) (by
        constructor
        · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩; rfl
        · intro h; cases h; simp)

variable {A B : Stage} {f : State A → State B} {x y : State A}

/-- Commit the supplied path only at this exact proof tree. The test
includes the premise witnesses and the external conversion levels. -/
def Action.selected (w : Witness) (p : Block B (f x) (f y)) : Action A B f :=
  fun {a b} e h =>
    letI := rootEq e.val x w y
    if eq : e.val = root x w y then
      have ends : (a,b) = (x,y) :=
        h.down.symm.trans (congrArg (fun e : Event => (e.start,e.finish)) eq)
      some ((Prod.mk.inj ends).1.symm ▸ (Prod.mk.inj ends).2.symm ▸ p)
    else none

theorem Action.chosen (w : Witness) (p : Block B (f x) (f y))
    {a b : State A} (e : Firing A) (h : Edge A a b e) :
    (selected (f := f) w p e h).isSome ↔ e.val = root x w y := by
  unfold selected
  split <;> simp_all

theorem Action.applied (w : Witness) (p : Block B (f x) (f y))
    (ok : Event.program A (root x w y)) :
    walk (selected (f := f) w p) (single (A := A) (x := x) (y := y) ⟨_,ok⟩ rfl).val =
      some p.val := by
  simp only [single]
  erw [walk.eq_2]
  simp [selected,walk]

#print axioms Action.applied
#print axioms Action.chosen

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived
