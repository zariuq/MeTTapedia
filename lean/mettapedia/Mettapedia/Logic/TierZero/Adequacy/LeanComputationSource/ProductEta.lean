module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductWitnesses

/-!
# Eta expansion at arbitrary functions

Each supported call of the function has a tightened witness.
That witness supplies a legitimate input for the fresh variable.
Conversely, using the representative of an observed eta expansion
in its body gives a call of the original function, possibly at
an equivalent domain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)

namespace ProductObservation

variable {w : Target} {A B D E x y a : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ τ : Subst}
variable {Γ : List LocalDecl}

theorem Realizes.expanded {body : Data → Expr → Data}
    (typed : Realizes w X (Product w A B Y body)) (closed : Closed w X)
    (given : X p) : Function w A Y (fun input a => Apply w X a input) p := by
  cases p with
  | level | product =>
    obtain ⟨_,_,_,tight,kind,seen⟩ := typed given
    cases tight
    cases kind
    exact False.elim seen
  | row s D x I o =>
    cases s with
    | type =>
      obtain ⟨_,_,_,tight,kind,seen⟩ := typed given
      cases tight
      cases kind
      exact False.elim seen
    | value =>
      obtain ⟨J,r,call,low,answer,path,allowed,K,h,valid,_⟩ := typed.request given
      change J = K at h
      subst K
      rw [Function]
      refine ⟨path,allowed,J,low,valid,?_⟩
      intro a arg
      exact ⟨D,x,J,closed (.relax .same (.inl rfl) (Given.supplies _ _) answer.covers) call,
        arg.1.symm,Given.supplies _ _⟩

theorem Realizes.eta {body : Data → Expr → Data}
    (typed : Realizes w X (Product w A B Y body)) (closed : Closed w X) :
    Function w A Y (fun input a => Apply w X a input) = X := by
  funext p
  apply propext
  refine ⟨?_,typed.expanded closed⟩
  intro seen
  cases p with
  | level | product => exact False.elim seen
  | row s D x I p =>
    cases s with
    | type => exact False.elim seen
    | value =>
      rw [Function] at seen
      obtain ⟨dom,allowed,J,prior,_,out⟩ := seen
      obtain ⟨E,y,K,row,arg,use⟩ := out x ⟨allowed,by nofun⟩
      have move := (typed.domain row).symm.trans dom
      exact closed (.relax move (.inr arg.symm)
        (Supplies.trans prior (Given.closed _ _) use) (.refl _)) row

theorem Valid.eta (ok : Stable w C) (fn : Valid w C Γ x x (.forallE A B)) :
    Valid w C Γ (.lam A (.app x.lift (.bvar 0))) x (.forallE A B) := by
  intro ρ σ τ pair
  obtain ⟨eq,typed⟩ := fn pair
  rw [Read] at typed
  have same := typed.eta (Read.closed ok pair.sealed σ x)
  have change : Read w C ρ σ (.lam A (.app x.lift (.bvar 0))) = Read w C ρ σ x := by
    rw [Read]
    simp only [Read,Read.shift,esubst,Subst.cons,push]
    exact same
  rw [change,Read]
  exact ⟨eq,typed⟩

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
