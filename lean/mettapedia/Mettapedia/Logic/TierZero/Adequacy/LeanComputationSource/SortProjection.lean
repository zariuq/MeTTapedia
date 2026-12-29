module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortTyping

/-!
# Components and single judgments on open type paths

An agreement between products induces agreement between their
codomains in the left extended context. A formed domain can also
be tested directly. For a heterogeneous type path, universe
uniqueness turns all its steps into one comparison at a common
sort. Component agreement concerns the observations, whereas the
single comparison of the original products is a typed judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace SortObservation

open ProjectionShapes (Constant)
open NatWeakHead
open LE_InterpWith (FitsWith)
open Revision (Theory)
open ShapeLogRelCore (SafeCtx)

variable {C : Constant} {t : Theory} {Γ : List LocalDecl} {U : Nat}
  {ρ : Valuation} {σ τ : Subst} {m i d : TShape} {x y z A B A' B' : Expr}
open TypeGeneration (Generation SortsUnique Path)
open ReadbackTerms (Entered)
variable {P : Name → Prop} {l k : VLevel}

variable (model : Sound C t)
include model

theorem Agreement.body (products : Agreement C t U P Γ (.forallE A B) (.forallE A' B')) :
    Agreement C t U P (.cdecl A :: Γ) B B' := by
  intro ρ ctx fit
  have before : Entered .introduced U P t .safe Γ := by
    cases ctx with
    | external bad => cases bad
    | formed prior | inhabited prior | domain prior => exact prior
  cases fit with
  | cdecl old dom input =>
    have both := products before old
    rw [stripExpr_forallE,stripExpr_forallE] at both
    have right := (both.1.request model dom input (.bot (TShape.le_refl _))).1
    exact ⟨both.1.body model dom input,both.2.body model right input⟩

theorem Agreement.domain (ctx : SafeCtx t U Γ) (fit : FitsWith C Γ ρ)
    (products : Compares C ρ (stripExpr Γ (.forallE A B)) (stripExpr Γ (.forallE A' B')))
    (first : RevisionProducts.Formed t .safe U Γ A) (second : RevisionProducts.Formed t .safe U Γ A') :
    Compares C ρ (stripExpr Γ A) (stripExpr Γ A') := by
  rw [stripExpr_forallE,stripExpr_forallE] at products
  obtain ⟨l,a⟩ := first
  obtain ⟨k,b⟩ := second
  exact ⟨products.1.domain (l := l) model (model.sound_ctx ctx a fit).2,
    products.2.domain (l := k) model (model.sound_ctx ctx b fit).2⟩

variable (ok : Generation t .safe)
include ok

theorem Sound.collapse (ctx : Entered .introduced U P t .safe Γ) (path : Path t U .safe Γ A B) :
    TypedProjection.Equivalent t U .safe Γ A B :=
  SortsUnique.collapse ok ctx (model.unique ok) path

theorem Sound.split (path : Path t U .safe Γ (.forallE A B) (.forallE A' B')) :
    Agreement C t U P Γ A A' ∧ Agreement C t U P (.cdecl A :: Γ) B B' := by
  have pair := model.agreement (P := P) ok path
  refine ⟨?_,pair.body model⟩
  intro ρ ctx fit
  cases model.collapse ok ctx path with
  | same => exact model.agreement ok .same ctx fit
  | atSort step =>
    have formed := TypeFormation.entered ok.closed ok.types ctx
    exact Agreement.domain model (safe (UniverseObservation.entered ok ctx)) fit (pair ctx fit)
      (TypeFormation.product ok.closed ok.types formed ⟨_,step.trans step.symm⟩).1
      (TypeFormation.product ok.closed ok.types formed ⟨_,step.symm.trans step⟩).1

theorem Sound.arguments (ctx : Entered .introduced U P t .safe Γ)
    (first : Revision.Derives t U .safe Γ x x (.forallE A B))
    (second : Revision.Derives t U .safe Γ x x (.forallE A' B')) :
    Agreement C t U P Γ A A' ∧ Agreement C t U P (.cdecl A :: Γ) B B' := by
  have pair := model.same_subject ok ctx first second
  refine ⟨?_,pair.body model⟩
  intro ρ localCtx fit
  have formed := TypeFormation.entered ok.closed ok.types localCtx
  exact Agreement.domain model (safe (UniverseObservation.entered ok localCtx)) fit (pair localCtx fit)
    (TypeFormation.product ok.closed ok.types formed
      (TypeFormation.validity ok.closed ok.types first formed)).1
    (TypeFormation.product ok.closed ok.types formed
      (TypeFormation.validity ok.closed ok.types second formed)).1

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
