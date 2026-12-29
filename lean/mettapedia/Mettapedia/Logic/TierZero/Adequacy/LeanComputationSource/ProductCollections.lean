module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductWeakening

/-!
# Collecting the requests used by a derivation

The index type admits disjoint sums, families indexed by an
expression, and families indexed by the positions in another
request. This lets one binder record all of its uses without
assuming a finite set of representatives of a typed argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace ProductObservation

variable {w : Target} {a b : Expr} {i j : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}

def Extends (I J : Inputs) := ∀ ⦃p⦄, Inputs.member I p → Inputs.member J p

theorem Extends.use (h : Extends I J) (seen : Supplies X J) : Supplies X I :=
  fun _ m => seen (h m)

theorem Extends.given (h : Extends I J) (w : Target) : Given w I ≤ Given w J := by
  rintro p ⟨q,m,r⟩
  exact ⟨q,h m,r⟩

def collect (f : Index → Inputs) : Inputs
  | .pair i j => f i j
  | _ => none

theorem collect_member {f : Index → Inputs} :
    Inputs.member (collect f) p ↔ ∃ i, Inputs.member (f i) p := by
  constructor
  · rintro ⟨i,h⟩
    cases i with
    | pair a b => exact ⟨a,b,h⟩
    | _ => cases h
  · rintro ⟨a,b,h⟩
    exact ⟨.pair a b,h⟩

theorem union (left : Supplies X I) (right : Supplies X J) :
    ∃ K, Supplies X K ∧ Extends I K ∧ Extends J K := by
  let f : Index → Inputs
    | .root => I
    | _ => J
  refine ⟨collect f,?_,fun _ h => collect_member.mpr ⟨.root,h⟩,
    fun _ h => collect_member.mpr ⟨.pair .root .root,h⟩⟩
  intro p h
  obtain ⟨i,there⟩ := collect_member.mp h
  cases i with
  | root => exact left there
  | _ => exact right there

theorem gather {R : Index → Inputs → Prop}
    (points : ∀ i, ∃ J, Supplies X J ∧ R i J) :
    ∃ J, Supplies X J ∧ ∀ i, ∃ I, Extends I J ∧ R i I := by
  let f := fun i => (points i).choose
  have supported (i) : Supplies X (f i) := (points i).choose_spec.1
  have here (i) : R i (f i) := (points i).choose_spec.2
  refine ⟨collect f,?_,fun i => ⟨f i,fun _ h => collect_member.mpr ⟨i,h⟩,here i⟩⟩
  intro p h
  obtain ⟨i,there⟩ := collect_member.mp h
  exact supported i there

theorem gather_members {R : Probe → Inputs → Prop}
    (points : ∀ p, Inputs.member I p → ∃ J, Supplies X J ∧ R p J) :
    ∃ J, Supplies X J ∧ ∀ p, Inputs.member I p → ∃ K, Extends K J ∧ R p K := by
  obtain ⟨J,ok,use⟩ := gather (X := X) (R := fun i K => ∀ p, I i = some p → R p K) (by
    intro i
    cases e : I i with
    | none => exact ⟨Empty,empty X,by nofun⟩
    | some p =>
      obtain ⟨K,valid,there⟩ := points p ⟨i,e⟩
      exact ⟨K,valid,by rintro _ h; cases h; exact there⟩)
  refine ⟨J,ok,?_⟩
  rintro p ⟨i,h⟩
  obtain ⟨_,more,point⟩ := use i
  exact ⟨_,more,point _ h⟩

theorem gather_terms {allowed : Expr → Prop} {R : Expr → Inputs → Prop}
    (points : ∀ a, allowed a → ∃ J, Supplies X J ∧ R a J) :
    ∃ J, Supplies X J ∧ ∀ a, allowed a → ∃ K, Extends K J ∧ R a K := by
  let Q : Index → Inputs → Prop
    | .term a,K => allowed a → R a K
    | _,K => K = Empty
  obtain ⟨J,ok,use⟩ := gather (X := X) (R := Q) (by
    intro i
    cases i with
    | term a =>
      by_cases good : allowed a
      · obtain ⟨_,h,r⟩ := points a good
        exact ⟨_,h,fun _ => r⟩
      exact ⟨Empty,empty X,fun bad => (good bad).elim⟩
    | _ => exact ⟨Empty,empty X,rfl⟩)
  refine ⟨J,ok,fun a h => ?_⟩
  obtain ⟨_,more,point⟩ := use (.term a)
  exact ⟨_,more,point h⟩

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
