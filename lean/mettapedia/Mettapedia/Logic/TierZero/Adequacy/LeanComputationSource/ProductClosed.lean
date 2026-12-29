module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSemantics

/-!
# Closure of observations under weakening

The same argument change is used for a function and for its
dependent type. When a producer needed fewer inputs than the
caller offered, the producer's original set still suffices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)

namespace ProductObservation

variable {w : Target} {A B D E x y a : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ : Subst}
variable {body : Data → Expr → Data}

theorem Accepts.weaken (h : Accepts w .value A X body D x I p)
    (under : ∀ J a, Closed w (body (Given w J) a))
    (dom : w.path D E) (arg : SameArgument w D x y)
    (inputs : Supplies (Given w J) I) (result : Covers w p q) :
    Accepts w .value A X body E y J q := by
  obtain ⟨path,allowed,K,prior,valid,read⟩ := h
  have move := arg.change allowed
  refine ⟨path.trans dom,dom.cast (move.trans move.symm),K,
    inputs.trans (Given.closed _ _) prior,valid,?_⟩
  intro a typed
  exact under K a result (read a ⟨move.symm.trans (dom.symm.cast typed.1),by nofun⟩)

theorem Function.closed (under : ∀ J a, Closed w (body (Given w J) a)) :
    Closed w (Function w A X body) := by
  intro p q low seen
  cases p with
  | row s D x I out =>
    cases s with
    | value =>
      obtain ⟨_,_,_,_,rfl,dom,arg,inputs,result⟩ := low.inspect rfl
      exact Accepts.weaken seen under dom arg inputs result
    | type => exact False.elim seen
  | _ => exact False.elim seen

theorem Product.closed :
    Closed w (Product w A B X body) := by
  intro p q low seen
  cases p with
  | product => rw [low.product]; exact seen
  | row s D x I out =>
    cases s with
    | type => rw [low.request]; exact seen
    | value => exact False.elim seen
  | level => exact False.elim seen

theorem Read.closed (ok : Stable w C) (env : Sealed w ρ) (σ : Subst) (e : Expr) :
    Closed w (Read w C ρ σ e) := by
  induction e generalizing ρ σ with
  | bvar => exact env _
  | sort l =>
    intro p q low seen
    change p = .level _ at seen
    subst p
    exact low.level
  | const => exact ok _ _
  | app _ _ ih => exact Apply.closed (ih env σ)
  | lam _ _ _ ih => exact Function.closed (fun J a => ih (env.push (Given.closed _ J)) (σ.cons a))
  | forallE => exact Product.closed
  | letE _ v _ _ val body => exact body (env.push (val env σ)) (σ.cons (esubst σ v))
  | lit l =>
    cases l with
    | natVal => exact number_closed ok
    | strVal => exact fun _ _ _ h => False.elim h
  | proj => exact fun _ _ _ h => False.elim h

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
