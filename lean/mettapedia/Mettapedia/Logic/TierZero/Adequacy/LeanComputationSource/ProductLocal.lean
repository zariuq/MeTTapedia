module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductBeta

/-!
# Definitions and inhabited propositions

A local definition can change its type, value and body in the
same conversion. Both fitted substitutions still give the same
observations of its value. A proof has no positive observations.
The two-variable uniqueness rule has the same consequence, by
using the full family for one variable and none for the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst)

namespace ProductObservation

open ProjectionShapes (Constant)
variable {w : Target} {A x y a b : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ τ : Subst}
variable {Γ : List LocalDecl} {c : Constant} {A' T : Expr}

def silent : Data := fun _ => False

theorem Realizes.silent (value : Realizes w X Y) (proposition : Realizes w Y (· = .level false)) :
    X = ProductObservation.silent := by
  funext p
  apply propext
  refine ⟨?_,fun bad => False.elim bad⟩
  intro seen
  obtain ⟨_,_,_,_,kind,present⟩ := value seen
  obtain ⟨_,_,_,low,typeOf,rfl⟩ := proposition present
  cases kind.fixed low
  exact kind.no_proof typeOf

theorem Valid.proof (pair : Pair w C Γ ρ σ σ)
    (small : Valid w C Γ A A (.sort .zero)) (typed : Valid w C Γ x x A) :
    Read w C ρ σ x = silent := by
  have prop := (small pair).2
  rw [Read,NatShapeLattice.vlevelNonZero_zero] at prop
  exact (typed pair).2.silent prop

variable (model : w.model c)
include model

theorem Valid.proofIrrel (small : Valid w C Γ A A (.sort .zero))
    (l : Valid w C Γ x x A) (r : Valid w C Γ y y A) : Valid w C Γ x y A := by
  intro ρ σ τ pair
  exact ⟨(Valid.proof (pair.left model) small l).trans (Valid.proof (pair.right model) small r).symm,
    (l pair).2⟩

variable (ok : Stable w C)
include ok

theorem Valid.letE (hv : w.judges Γ a b A)
    (value : Valid w C Γ a b A) (body : Valid w C (.ldecl A a :: Γ) x y T) :
    Valid w C Γ (.letE A a x) (.letE A' b y) (T.inst a) := by
  intro ρ σ τ pair
  obtain ⟨_,dom⟩ := model.validity hv pair.terms.ctx
  have same := (value.self model pair).1
  have other := (value (pair.right model)).2
  rw [← same] at other
  have left := (pair.left model).terms.congr (hv.trans hv.symm)
  have right := (pair.right model).terms.congr hv.symm
  have inside := pair.define model dom (hv.trans hv.symm) left right
    (Read.closed ok pair.sealed σ a) (value pair).2 other rfl same
  rw [Read,Read,Read.inst,← (value pair).1]
  exact body inside

theorem Valid.zeta (hv : w.judges Γ a a A)
    (value : Valid w C Γ a a A) (body : Valid w C (.ldecl A a :: Γ) x x T) :
    Valid w C Γ (.letE A a x) (x.inst a) (T.inst a) := by
  intro ρ σ τ pair
  have both := Valid.letE (A' := A) model ok hv value body pair
  rw [Read.inst]
  exact both

theorem Valid.empty_of_generic (pair : Pair w C Γ ρ σ σ)
    (generic : Valid w C (GenericPair.context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2))
    (hx : w.judges Γ x x A) (term : Valid w C Γ x x A) : Read w C ρ σ x = silent := by
  obtain ⟨_,dom⟩ := model.validity hx pair.terms.ctx
  have first := pair.assume model dom (pair.terms.congr hx) (Read.closed ok pair.sealed σ x)
    (term pair).2 (term pair).2
  have shifted := dom.weak w.closed (.cdecl A)
  have emptyAt : ∀ X, Realizes w silent X := fun _ _ bad => False.elim bad
  have quiet : Closed w silent := fun _ _ _ bad => False.elim bad
  have second := first.assume model shifted (first.terms.congr (.bvar .zeroC)) quiet
    (emptyAt _) (emptyAt _)
  exact (generic second).1

theorem Valid.unique (hx : w.judges Γ x x A) (hy : w.judges Γ y y A)
    (l : Valid w C Γ x x A) (r : Valid w C Γ y y A)
    (generic : Valid w C (GenericPair.context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2)) :
    Valid w C Γ x y A := by
  intro ρ σ τ pair
  exact ⟨(Valid.empty_of_generic model ok (pair.left model) generic hx l).trans
    (Valid.empty_of_generic model ok (pair.right model) generic hy r).symm,(l pair).2⟩

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
