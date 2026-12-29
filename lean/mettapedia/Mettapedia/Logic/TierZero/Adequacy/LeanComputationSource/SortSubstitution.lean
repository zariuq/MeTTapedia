module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortEquality

/-!
# Substitution for universe tests

A valuation says what each free variable may be asked for.
Substitutions may differ whenever they satisfy those tests
pointwise. This includes fresh arguments supplied under a
lambda and values substituted at a local definition.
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
variable {C : Constant} {ρ : Valuation} {σ τ : Subst} {m k : TShape}
  {x y a b F A : Expr}

def Paired (ρ : Valuation) (σ τ : Subst) := ∀ i, Related (ρ i) (σ i) (τ i)

theorem Paired.empty (σ τ : Subst) : Paired Valuation.nil σ τ :=
  fun _ => Test.bot

theorem Paired.cons (outer : Paired ρ σ τ) (argument : Related m a b) :
    Paired (ρ.push m) (σ.cons a) (τ.cons b) := by
  intro i
  cases i with
  | zero => exact argument
  | succ i => exact outer i

theorem Paired.left (h : Paired ρ σ τ) : Paired ρ σ σ :=
  fun i => (h i).trans (h i).symm

theorem Same.substituted (σ : Subst) (A F a : Expr) :
    Same (.app (esubst σ (.lam A F)) a) (esubst (σ.cons a) F) := by
  rw [← inst_lift_cons]
  exact Same.beta _ _ _

theorem Related.product_substituted {n : Nat} {d domain : WShape n} {g : WShapeFun n}
    {B A' B' : Expr} (dom : Related d.T (esubst σ A) (esubst τ A')) (supported : WShape.HasDom g domain)
    (body : ∀ i : WShape n, i.HasType domain →
      ∀ ⦃a b⦄, Related i.T a b → Related (g.app i).T (esubst (σ.cons a) B) (esubst (τ.cons b) B')) :
    Related (WShape.forallE d g).T (esubst σ (.forallE A B)) (esubst τ (.forallE A' B')) := by
  rw [esubst,esubst]
  apply Related.product dom supported
  intro i typed a b rel
  rw [inst_lift_cons,inst_lift_cons]
  exact body i typed rel

theorem Supports.substitution (constants : Supports C) (seen : LE_InterpWith C ρ m x)
    (pair : Paired ρ σ τ) : Related m (esubst σ x) (esubst τ x) := by
  induction seen generalizing σ τ with
  | bot low => exact Related.bottom low
  | bvar low => exact Related.lower low (pair _)
  | @sort _ _ l low =>
    exact Related.lower low (Related.sort.mpr (.inr ⟨l,l,.sort,.sort,VLevel.equiv_def.mpr fun _ => rfl⟩))
  | const entry => exact constants entry rfl
  | app _ _ low fn arg => exact Related.lower low ((fn pair).app (arg pair))
  | lam _ supported _ low _ body =>
    apply Related.lower low
    apply Related.abstraction supported
    intro i typed a b h
    exact (body i typed (pair.cons h)).change
      (Same.substituted σ _ _ a).symm (Same.substituted τ _ _ b).symm
  | forallE _ _ supported _ low dom _ body =>
    exact Related.lower low (Related.product_substituted (dom pair) supported
      (fun i typed _ _ h => body i typed (pair.cons h)))

theorem Supports.inst (constants : Supports C) (seen : LE_InterpWith C (ρ.push m) k F)
    (pair : Paired ρ σ τ) (argument : Related m (esubst σ a) (esubst τ b)) :
    Related k (esubst σ (F.inst a)) (esubst τ (F.inst b)) := by
  rw [esubst_inst,esubst_inst,inst_lift_cons,inst_lift_cons]
  exact constants.substitution seen (pair.cons argument)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
