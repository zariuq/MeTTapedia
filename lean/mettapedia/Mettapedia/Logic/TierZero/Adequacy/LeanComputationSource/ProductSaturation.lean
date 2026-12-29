module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductRefinements

/-!
# Closing a request family under its typing witnesses

A caller can offer a family drawn from its observations.
For each offered member, add witnesses for all changes of the
actual arguments along the output spine. Iterate this operation
and combine the families. Every request in the result has its
typing witness at the next stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace ProductObservation

variable {w : Target} {B a : Expr} {i : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}

theorem Witness.include (h : Witness w (Given w I) X p) (le : Extends I J) :
    Witness w (Given w J) X p := by
  obtain ⟨_,_,read,above,kind,ty⟩ := h
  exact ⟨_,_,le.given _ _ read,above,kind,ty⟩

def Provides (w : Target) (I : Inputs) (Y : Data) (p : Probe) :=
  ∀ k, Covers w p (vary k p) → Witness w (Given w I) Y (vary k p)

theorem Realizes.provides (live : Realizes w X Y) (closed : Closed w X) (seen : X p) :
    ∃ I, Supplies X I ∧ Provides w I Y p := by
  obtain ⟨I,ok,parts⟩ := gather (X := X) (R := fun k I =>
    Covers w p (vary k p) → Witness w (Given w I) Y (vary k p)) (by
      intro k
      by_cases cover : Covers w p (vary k p)
      · obtain ⟨r,q,h,less,typeOf,value⟩ := live (closed cover seen)
        exact ⟨Single r,Supplies.one.mpr h,
          fun _ => ⟨r,q,Given.supplies _ _ (single.mpr rfl),less,typeOf,value⟩⟩
      exact ⟨Empty,empty _,fun bad => (cover bad).elim⟩)
  refine ⟨I,ok,?_⟩
  intro k cover
  obtain ⟨_,le,h⟩ := parts k
  exact (h cover).include le

theorem Realizes.step (live : Realizes w X Y) (closed : Closed w X) (old : Supplies X I) :
    ∃ J, Supplies X J ∧ ∀ p, Inputs.member I p → Provides w J Y p := by
  obtain ⟨J,ok,parts⟩ := gather_members (I := I) (R := fun p K => Provides w K Y p)
    (fun p member => live.provides closed (old member))
  refine ⟨J,ok,?_⟩
  intro p member k cover
  obtain ⟨_,le,h⟩ := parts p member
  exact (h k cover).include le

def Index.count : Index → Nat
  | .root | .term _ => 0
  | .pair a _ => a.count + 1

theorem Index.onto (n : Nat) : ∃ k : Index, k.count = n := by
  induction n with
  | zero => exact ⟨.root,rfl⟩
  | succ n ih =>
    obtain ⟨i,rfl⟩ := ih
    exact ⟨.pair i .root,rfl⟩

theorem Realizes.saturate (live : Realizes w X Y) (closed : Closed w X) (old : Supplies X I) :
    ∃ J, Supplies X J ∧ Extends I J ∧ Realizes w (Given w J) Y := by
  let B := {L : Inputs // Supplies X L}
  let next : B → B := fun L => ⟨(live.step closed L.2).choose,(live.step closed L.2).choose_spec.1⟩
  let series : Nat → B := Nat.rec ⟨I,old⟩ (fun _ => next)
  let family (i : Index) := (series i.count).1
  let J := collect family
  have reached (n : Nat) : Extends (series n).1 J := by
    obtain ⟨i,rfl⟩ := Index.onto n
    exact fun _ h => collect_member.mpr ⟨i,h⟩
  refine ⟨J,?_,reached 0,Realizes.inputs ?_⟩
  · intro p h
    obtain ⟨i,hit⟩ := collect_member.mp h
    exact (series i.count).2 hit
  · intro p h k cover
    obtain ⟨i,hit⟩ := collect_member.mp h
    have result := (live.step closed (series i.count).2).choose_spec.2 p hit k cover
    exact result.include (reached (i.count+1))

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
