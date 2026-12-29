module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortSoundness
public import Mettapedia.Languages.Lean.Spec.EqualityModel

/-!
# Universe labels on heterogeneous paths with active transport

A path out of a sort admits a level report for every substitution
of the remaining variables. The reported level is equivalent to
the initial one. Distinct positive levels can therefore be separated
even when the finite shapes assign them the same Boolean tag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel)

namespace SortObservation

open ProjectionShapes (Constant)
open ShapeCalculus (Model)
open NatWeakHead
open LE_InterpWith (FitsWith)
open Revision (Theory)
open ShapeLogRelCore (SafeCtx)

variable {C : Constant} {t : Theory} {Γ : List LocalDecl} {U : Nat}
  {ρ : Valuation} {σ τ : Subst} {m : TShape} {x y A : Expr}

variable {l k : VLevel} {B : Expr}

theorem Sound.path (model : Sound C t) (ctx : SafeCtx t U Γ) (p : TypePath t U .safe Γ x y)
    (fit : FitsWith C Γ ρ) (pair : Paired ρ σ τ) (seen : LE_InterpWith C ρ m (stripExpr Γ x)) :
    LE_InterpWith C ρ m (stripExpr Γ y) ∧
    Related m (esubst σ (stripExpr Γ x)) (esubst τ (stripExpr Γ y)) := by
  induction p with
  | same => exact ⟨seen,model.constants_ok.substitution seen pair⟩
  | next _ step ih =>
    exact ⟨(model.sound_ctx ctx step fit).1.mp ih.1,
      ih.2.trans (model.tests step ctx fit pair.symm.left ih.1)⟩

theorem Sound.reads (model : Sound C t) (ctx : SafeCtx t U Γ)
    (p : TypePath t U .safe Γ (.sort l) x) (σ : Subst) :
    ∃ k, Report (esubst σ (stripExpr Γ x)) [] (.level k) ∧ l ≈ k := by
  have seen : LE_InterpWith C Valuation.nil (TShape.sort (vlevelNonZero l)) (stripExpr Γ (.sort l)) :=
    .sort (TShape.le_refl _)
  have both := model.path ctx p (model.fits ctx) (Paired.empty σ σ) seen
  rcases Related.sort.mp both.2 with ⟨empty,_⟩ | ⟨_,_,a,b,e⟩
  · exact (empty _ .sort).elim
  have left : Report (.sort l) [] _ := a
  cases left
  exact ⟨_,b,e⟩

theorem Sound.sorts (model : Sound C t) (ctx : SafeCtx t U Γ)
    (p : TypePath t U .safe Γ (.sort l) (.sort k)) : l ≈ k := by
  obtain ⟨_,r,e⟩ := model.reads ctx p Subst.id
  have right : Report (.sort k) [] _ := r
  cases right
  exact e

theorem Sound.apart (model : Sound C t) (ctx : SafeCtx t U Γ)
    (p : TypePath t U .safe Γ (.sort l) (.forallE A B)) : False := by
  obtain ⟨_,r,_⟩ := model.reads ctx p Subst.id
  rw [esubst_id,stripExpr_forallE] at r
  cases r

theorem positive_levels : ¬ (VLevel.succ .zero ≈ .succ (.succ .zero)) := by
  intro eq
  have ne : (1 : Nat) = 2 := VLevel.equiv_def.mp eq []
  contradiction

theorem Sound.separate (model : Sound C t) (ctx : SafeCtx t U Γ) :
    ¬ TypePath t U .safe Γ (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
  fun p => positive_levels (model.sorts ctx p)

theorem equality_only (model : Model EqualityModel.plain t)
    (laws : ∀ ⦃d⦄, t.equations d → d = eqIotaEqn) :
    Sound EqualityModel.plain t := by
  refine ⟨model,Supports.withRec ?_,?_⟩
  · intro _ _ _ impossible
    contradiction
  · intro d active
    rw [laws active]
    exact equality_rule

theorem equality_base : Sound EqualityModel.plain EqualityModel.base :=
  equality_only EqualityModel.plain_eq (fun _ h => EqualityModel.base_law.mp h)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
