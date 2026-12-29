module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortLevels

/-!
# Transporting finite requests between types

For each request on the first type, the other type supports
the same request and related substitutions give related results.
This directed relation composes and is preserved by construction
of a dependent product.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice

namespace SortObservation

open ProjectionShapes (Constant)
open NatWeakHead
open LE_InterpWith (FitsWith)
open Revision (Theory)
open ShapeLogRelCore (SafeCtx)

variable {C : Constant} {t : Theory} {Γ : List LocalDecl} {U : Nat}
  {ρ : Valuation} {σ τ : Subst} {m i d : TShape} {x y z A B A' B' : Expr}

/-- Transport of observations at a fixed valuation. -/
def Examines (C : Constant) (ρ : Valuation) (x y : Expr) :=
  ∀ ⦃m⦄, LE_InterpWith C ρ m x → LE_InterpWith C ρ m y ∧
    ∀ ⦃σ τ⦄, Paired ρ σ τ → Related m (esubst σ x) (esubst τ y)

theorem Examines.trans (first : Examines C ρ x y) (next : Examines C ρ y z) :
    Examines C ρ x z := by
  intro m seen
  obtain ⟨mid,f⟩ := first seen
  obtain ⟨last,g⟩ := next mid
  exact ⟨last,fun _ _ pair => (f pair.left).trans (g pair)⟩

theorem Examines.product (constants : Supports C)
    (under : ∀ ⦃d i : TShape⦄, LE_InterpWith C ρ d A → i.HasType d →
      Examines C (ρ.push i) B B') : Examines C ρ (.forallE A B) (.forallE A B') := by
  intro m seen
  cases seen with
  | bot low => exact ⟨.bot low,fun _ _ _ => Related.bottom low⟩
  | forallE first domain supported tests low =>
    have inside := fun i typed =>
      under domain (TShape.HasType.T_iff.mpr typed) (tests i typed)
    refine ⟨.forallE first domain supported (fun i typed => (inside i typed).1) low,?_⟩
    intro σ τ pair
    apply Related.lower low
    apply Related.product_substituted (constants.substitution first pair) supported
    intro i typed a b rel
    exact (inside i typed).2 (pair.cons rel)

/-- Both directions are required to compare a type after a change
of the conversion path by which it was obtained. -/
def Compares (C : Constant) (ρ : Valuation) (x y : Expr) :=
  Examines C ρ x y ∧ Examines C ρ y x

theorem Compares.symm (h : Compares C ρ x y) : Compares C ρ y x := And.symm h

theorem Compares.trans (first : Compares C ρ x y) (next : Compares C ρ y z) :
    Compares C ρ x z :=
  ⟨first.1.trans next.1,next.2.trans first.2⟩

theorem Paired.identity (ρ : Valuation) : Paired ρ Subst.id Subst.id := by
  intro i
  have quiet : Blocked (.bvar i) := by intro _ _ report; cases report
  exact Test.blocked quiet quiet

theorem Sound.compares (model : Sound C t) (ctx : SafeCtx t U Γ) (p : TypePath t U .safe Γ x y)
    (fit : FitsWith C Γ ρ) : Compares C ρ (stripExpr Γ x) (stripExpr Γ y) := by
  have move : ∀ ⦃a b⦄, TypePath t U .safe Γ a b → Examines C ρ (stripExpr Γ a) (stripExpr Γ b) := by
    intro a b path m seen
    have self := model.path ctx path fit (Paired.identity ρ) seen
    exact ⟨self.1,fun _ _ pair => (model.path ctx path fit pair seen).2⟩
  exact ⟨move p,move p.symm⟩

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
