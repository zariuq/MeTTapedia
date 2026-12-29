module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductCollections
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductMonotone

/-!
# Support for a single observed row

The domain uses at most the requests in the input family.
Each acceptable representative can require different observations
in the body. Collecting these two families yields a single support
for the whole binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace ProductObservation

variable {w : Target} {A D x a : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {m : Nat}
variable {f g : Inputs → Data} {seed : Data}

structure Supported (seed X : Data) (f : Inputs → Data) : Prop where
  increase : ∀ ⦃I J⦄, Extends I J → f I ≤ f J
  capture : ∀ ⦃p⦄, X p → ∃ I, Supplies seed I ∧ f I p

theorem Supported.constant (seed X : Data) : Supported seed X (fun _ => X) :=
  ⟨fun _ _ _ _ h => h,fun _ h => ⟨Empty,empty _,h⟩⟩

theorem Supported.input (w : Target) (X : Data) : Supported X X (Given w) where
  increase _ _ more := more.given w
  capture p h := ⟨Single p,Supplies.one.mpr h,Given.supplies _ _ (single.mpr rfl)⟩

theorem Supported.all (h : Supported seed X f) (seen : Supplies X I) :
    ∃ J, Supplies seed J ∧ Supplies (f J) I := by
  obtain ⟨J,ok,parts⟩ := gather_members (I := I) (R := fun p K => f K p)
    (fun _ m => h.capture (seen m))
  refine ⟨J,ok,?_⟩
  intro p m
  obtain ⟨_,more,yes⟩ := parts p m
  exact h.increase more p yes

theorem Supported.member (h : Supported seed X f) (typed : Realizes w (Given w I) X)
    (present : Inputs.member I p) :
    ∃ J, Supplies seed J ∧ ∀ k, Covers w p (vary k p) → Witness w (Given w I) (f J) (vary k p) := by
  obtain ⟨J,ok,parts⟩ := gather (X := seed) (R := fun k K =>
    Covers w p (vary k p) → Witness w (Given w I) (f K) (vary k p)) (by
      intro k
      by_cases cover : Covers w p (vary k p)
      · obtain ⟨r,q,seen,tight,kind,value⟩ := typed ⟨p,present,cover⟩
        obtain ⟨K,supplies,read⟩ := h.capture value
        exact ⟨K,supplies,fun _ => ⟨r,q,seen,tight,kind,read⟩⟩
      exact ⟨Empty,empty _,fun bad => (cover bad).elim⟩)
  refine ⟨J,ok,?_⟩
  intro k cover
  obtain ⟨_,le,held⟩ := parts k
  obtain ⟨r,q,seen,tight,kind,value⟩ := held cover
  exact ⟨r,q,seen,tight,kind,h.increase le q value⟩

theorem Supported.domain (h : Supported seed X f) (typed : Realizes w (Given w I) X) :
    ∃ J, Supplies seed J ∧ Realizes w (Given w I) (f J) := by
  obtain ⟨J,ok,parts⟩ := gather_members (X := seed) (I := I)
    (R := fun p K => ∀ k, Covers w p (vary k p) → Witness w (Given w I) (f K) (vary k p))
    (fun _ m => h.member typed m)
  refine ⟨J,ok,Realizes.inputs ?_⟩
  intro p m k cover
  obtain ⟨_,le,held⟩ := parts p m
  obtain ⟨r,q,seen,tight,kind,value⟩ := held k cover
  exact ⟨r,q,seen,tight,kind,h.increase le q value⟩

theorem Supported.response (h : Supported seed X f) (seen : Response s p X) :
    ∃ J, Supplies seed J ∧ Response s p (f J) := by
  cases s with
  | value => exact h.capture seen
  | type =>
    obtain ⟨q,kind,read⟩ := seen
    obtain ⟨J,ok,yes⟩ := h.capture read
    exact ⟨J,ok,q,kind,yes⟩

theorem Supported.apply (fn : Supported seed X f) (arg : Supported seed Y g)
    (seen : Apply w X a Y p) : ∃ J, Supplies seed J ∧ Apply w (f J) a (g J) p := by
  obtain ⟨_,_,_,row,typed,use⟩ := seen
  obtain ⟨_,first,read⟩ := fn.capture row
  obtain ⟨_,second,input⟩ := arg.all use
  obtain ⟨_,allowed,l,r⟩ := union first second
  exact ⟨_,allowed,_,_,_,fn.increase l _ read,typed,fun q h => arg.increase r q (input h)⟩

theorem Supported.binder {body : Data → Expr → Data} {inside : Inputs → Data → Expr → Data}
    (dom : Supported seed X f)
    (supports : ∀ J a, Supported seed (body (Given w J) a) (fun K => inside K (Given w J) a))
    (seen : Accepts w s A X body D x I p) :
    ∃ K, Supplies seed K ∧ Accepts w s A (f K) (inside K) D x I p := by
  obtain ⟨path,val,J,small,typed,every⟩ := seen
  obtain ⟨_,first,read⟩ := dom.domain typed
  obtain ⟨_,second,parts⟩ := gather_terms (allowed := Representative w s D x)
    (R := fun a K => Response s p (inside K (Given w J) a))
    (fun a h => (supports J a).response (every a h))
  obtain ⟨_,all,l,r⟩ := union first second
  refine ⟨_,all,path,val,J,small,read.mono (dom.increase l),?_⟩
  intro a arg
  obtain ⟨_,le,h⟩ := parts a arg
  exact (h.mono ((supports J a).increase le)).mono ((supports J a).increase r)

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
