module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductBinders
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductApproximation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSaturation

/-!
# The beta rule with open and dependent arguments

In one direction substitute the argument's full family of
observations. In the converse direction collect the demands of
the body and close them under typing witnesses. The paired
substitution theorem for the body then justifies the answer at
every representative of the actual argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)

namespace ProductObservation

open ProjectionShapes (Constant)
variable {w : Target} {A B D x a b : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ τ : Subst}
variable {Γ : List LocalDecl} {c : Constant} {T : Expr}

variable {f : Operation} {u : Lean4Lean.VLevel}

theorem Continuous.contract (op : Continuous w f) (closed : Closed w X)
    (read : Apply w (ProductObservation.bind w C A f ρ σ) a X p) : f (push ρ X) (σ.cons a) p := by
  obtain ⟨D,x,I,row,term,supplies⟩ := read
  rw [ProductObservation.bind,Function] at row
  obtain ⟨_,_,J,demand,_,out⟩ := row
  have available := supplies.trans closed demand
  exact op.mono ((Includes.same ρ).push (X := Given w J)
    (fun _ h => available.use closed h)) (σ.cons a) p (out _ ⟨term.symm,by nofun⟩)

variable (model : w.model c)
include model

theorem Models.apply (op : Continuous w f)
    (formed : w.judges Γ A A (.sort u)) (body : Models w C (.cdecl A :: Γ) f f T)
    (pair : Pair w C Γ ρ σ σ) (arg : w.typed a a (esubst σ A))
    (closed : Closed w X) (typed : Realizes w X (Read w C ρ σ A)) :
    Apply w (ProductObservation.bind w C A f ρ σ) a X = f (push ρ X) (σ.cons a) := by
  funext p
  apply propext
  refine ⟨op.contract closed,?_⟩
  intro seen
  have compact := op.supported
    (SupportedEnv.push (f := fun _ => ρ) (fun i => Supported.constant X (ρ i))
      (Supported.input w X)) (σ.cons a)
  obtain ⟨I,input,part⟩ := compact.capture seen
  obtain ⟨J,allowed,more,valid⟩ := typed.saturate closed input
  have promoted := op.mono ((Includes.same ρ).push (more.given w)) (σ.cons a) p part
  refine ⟨esubst σ A,a,J,?_,arg,allowed⟩
  rw [ProductObservation.bind,Function]
  refine ⟨.same,arg,J,Given.supplies _ _,valid,?_⟩
  intro b term
  have step := pair.supply model formed rfl valid term.1
  rw [(body step).1] at promoted
  exact promoted

theorem Valid.beta (ok : Stable w C) (value : w.judges Γ a a A)
    (supplied : Valid w C Γ a a A) (body : Valid w C (.cdecl A :: Γ) B B T) :
    Valid w C Γ (.app (.lam A B) a) (B.inst a) (T.inst a) := by
  intro ρ σ τ pair
  obtain ⟨_,formed⟩ := model.validity value pair.terms.ctx
  have first := (supplied (pair.left model)).2
  have second := (supplied (pair.right model)).2
  have same := (supplied pair).1
  have left : Read w C ρ σ (.app (.lam A B) a) = Read w C ρ σ (B.inst a) := by
    rw [Read.inst]
    exact Models.apply (T := T) model (.term ok B) formed body (pair.left model)
      ((pair.left model).terms.congr value) (Read.closed ok pair.sealed σ a) first
  rw [left,Read.inst,Read.inst,Read.inst,← same]
  rw [← same] at second
  exact body (pair.assume model formed (pair.terms.congr value)
    (Read.closed ok pair.sealed σ a) first second)

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
