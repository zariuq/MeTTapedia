module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortSubstitution

/-!
# The binder and computation rules preserve observations

Instantiating a binder changes the simultaneous substitution by
a single entry. This accounts for every binder of all three
primitive equations, including arbitrary surrounding substitutions
and further arguments after the recursor call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel)

namespace SortObservation

open ProjectionShapes (Constant)
open NatWeakHead
variable {C : Constant} {ρ : Valuation} {σ τ : Subst} {m : TShape}
  {x y a b F A : Expr}

def Always (x y : Expr) := ∀ σ, Same (esubst σ x) (esubst σ y)

theorem Always.beta (A F a : Expr) :
    Always (.app (.lam A F) a) (F.inst a) := by
  intro σ
  rw [esubst_inst]
  exact Same.beta _ _ _

theorem Always.bind {A B : Expr} (body : Always x y) :
    Always (.lam A x) (.lam B y) := by
  intro σ xs out
  rw [esubst,esubst]
  cases xs with
  | nil => constructor <;> intro h <;> cases h
  | cons a xs =>
    have inside := body (σ.cons a) xs out
    rw [← inst_lift_cons,← inst_lift_cons] at inside
    constructor
    · intro left
      cases left with
      | beta h => exact .beta (inside.mp h)
    · intro right
      cases right with
      | beta h => exact .beta (inside.mpr h)

def Agrees (d : Equation) :=
  ∀ (ls : List VLevel), ls.length = d.uvars →
    Always (zetaErase (d.lhs.instL ls)) (zetaErase (d.rhs.instL ls))

theorem equality_rule : Agrees eqIotaEqn := by
  intro ls len
  rcases ls with _ | ⟨v,_ | ⟨u,_ | ⟨_,_⟩⟩⟩ <;> cases len
  apply Always.bind
  apply Always.bind
  apply Always.bind
  apply Always.bind
  intro σ
  exact Same.equality v u (σ 3) (σ 2) (σ 1) (σ 0) (σ 2)
    (.app (.app (.const eqReflName [u]) (σ 3)) (σ 2))

theorem initial_rule : Agrees natRecZeroEq := by
  intro ls len
  rcases ls with _ | ⟨l,_ | ⟨_,_⟩⟩ <;> cases len
  apply Always.bind
  apply Always.bind
  apply Always.bind
  intro σ
  exact Same.initial l (σ 2) (σ 1) (σ 0) _ .zero

theorem step_rule : Agrees natRecSuccEq := by
  intro ls len
  rcases ls with _ | ⟨l,_ | ⟨_,_⟩⟩ <;> cases len
  apply Always.bind
  apply Always.bind
  apply Always.bind
  apply Always.bind
  intro σ
  exact Same.step l (σ 3) (σ 2) (σ 1) _ (σ 0) (.apply .succ)

theorem Supports.eta (constants : Supports C)
    (seen : LE_InterpWith C ρ m (.lam A (.app x.lift (.bvar 0))))
    (pair : Paired ρ σ τ) :
    Related m (esubst σ (.lam A (.app x.lift (.bvar 0)))) (esubst τ x) := by
  cases seen with
  | bot low => exact Related.bottom low
  | lam _ supported body low =>
    apply Related.lower low
    apply Related.abstraction supported
    intro i typed a b h
    have result := constants.substitution (body i typed) (pair.cons h)
    have right : esubst (τ.cons b) (.app x.lift (.bvar 0)) = (esubst τ x).app b := by
      rw [esubst,lift_esubst_cons]
      rfl
    rw [right] at result
    exact result.change (Same.substituted σ A _ a).symm (.refl _)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
