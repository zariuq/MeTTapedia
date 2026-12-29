module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortReductions
public import Mettapedia.Languages.Lean.Spec.ShapeCalculus

/-!
# Definitional equality preserves the universe tests

The finite interpretation says which tests are demanded.
The induction follows both sides of a conversion under any
pair of substitutions meeting the demands of each variable.
In particular a local definition can change both its value
and its body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice

namespace SortObservation

open ProjectionShapes (Constant)
open ShapeCalculus (Model)
open NatWeakHead
open LE_InterpWith (FitsWith)
open Revision (Theory Derives)
open ShapeLogRelCore (SafeCtx)

variable {C : Constant} {t : Theory} {Γ : List LocalDecl} {U : Nat}
  {ρ : Valuation} {σ τ : Subst} {m : TShape} {x y A : Expr}

/-- All constant observations and all registered computation laws
are checked separately from the language rules. -/
structure Sound (C : Constant) (t : Theory) : Prop extends Model C t where
  constants_ok : Supports C
  rules_ok : ∀ ⦃d⦄, t.equations d → Agrees d

theorem Paired.symm (h : Paired ρ σ τ) : Paired ρ τ σ :=
  fun i => (h i).symm

theorem Sound.tests (model : Sound C t) (h : Derives t U .safe Γ x y A)
    (ctx : SafeCtx t U Γ) (fit : FitsWith C Γ ρ) (pair : Paired ρ σ τ)
    (seen : LE_InterpWith C ρ m (stripExpr Γ x)) :
    Related m (esubst σ (stripExpr Γ x)) (esubst τ (stripExpr Γ y)) := by
  have constants := model.constants_ok
  have scope := fun {Γ : List LocalDecl} (ok : SafeCtx t U Γ) =>
    ShapeSoundCore.InertCtx.levelScope_of_closed model.closed (ShapeCalculus.context ok)
  induction h generalizing m ρ σ τ with
  | bvar => exact constants.substitution seen pair
  | bvarZeta hv =>
    rw [stripExpr_bvarZeta hv] at seen ⊢
    exact constants.substitution seen pair
  | symm h ih =>
    exact (ih ctx fit pair.symm ((model.sound_ctx ctx h fit).1.mpr seen)).symm
  | trans h _ first next =>
    exact (first ctx fit pair.left seen).trans
      (next ctx fit pair ((model.sound_ctx ctx h fit).1.mp seen))
  | sortDF _ _ same =>
    exact Related.lower (LE_InterpWith.sort_le seen)
      (Related.sort.mpr (.inr ⟨_,_,.sort,.sort,same⟩))
  | constDF _ _ _ _ _ _ levels =>
    rw [stripExpr_const] at seen
    cases seen with
    | bot low => exact Related.bottom low
    | const entry => exact constants entry levels.length_eq.symm
  | appDF _ _ fn arg =>
    rw [stripExpr_app] at seen
    cases seen with
    | bot low => exact Related.bottom low
    | app f a low => exact Related.lower low ((fn ctx fit pair f).app (arg ctx fit pair a))
  | @lamDF Γ A A' u body body' B hA _ _ result =>
    rw [stripExpr_lam] at seen
    cases seen with
    | bot low => exact Related.bottom low
    | lam domain supported tests low =>
      apply Related.lower low
      apply Related.abstraction supported
      intro i typed a b rel
      have inside := result (.cdecl ctx (.trans hA (.symm hA)))
        (fit.cdecl domain (TShape.HasType.T_iff.mpr typed)) (pair.cons rel) (tests i typed)
      exact inside.change
        (Same.substituted σ (stripExpr Γ A) _ a).symm
        (Same.substituted τ (stripExpr Γ A') _ b).symm
  | forallEDF hA _ dom result =>
    rw [stripExpr_forallE] at seen
    rw [stripExpr_forallE,stripExpr_forallE]
    cases seen with
    | bot low => exact Related.bottom low
    | forallE first domain supported tests low =>
      apply Related.lower low
      apply Related.product_substituted (dom ctx fit pair first) supported
      intro i typed a b rel
      exact result (.cdecl ctx (.trans hA (.symm hA)))
        (fit.cdecl domain (TShape.HasType.T_iff.mpr typed)) (pair.cons rel) (tests i typed)
  | defeqDF _ _ _ ih => exact ih ctx fit pair seen
  | @beta Γ A body v B =>
    rw [stripExpr_app,stripExpr_lam] at seen ⊢
    rw [stripExpr_inst_cdecl Γ A body v]
    exact (constants.substitution seen pair).change (.refl _) (Always.beta _ _ _ τ)
  | eta =>
    rw [stripExpr_lam,stripExpr_app,stripExpr_lift_cdecl,stripExpr_bvar_zero_cdecl] at seen ⊢
    exact constants.eta seen pair
  | proofIrrel hp hx _ =>
    exact Related.bottom (model.proof_zero (scope ctx) fit hp hx seen)
  | delta hit _ value =>
    rw [model.noDelta hit] at value
    contradiction
  | @extra Γ d ls law _ _ _ _ _ len =>
    obtain ⟨cl,cr,_⟩ := model.closed.eqn_closed law
    rw [stripExpr_closed (cl.instL _)] at seen ⊢
    rw [stripExpr_closed (cr.instL _)]
    exact (constants.substitution seen pair).change (.refl _) (model.rules_ok law ls len τ)
  | @letDF Γ A A' _ v v' b b' B hA hv hb _ value body =>
    rw [stripExpr_letE] at seen
    rw [stripExpr_letE,stripExpr_letE]
    have inner := SafeCtx.ldecl ctx (.trans hA (.symm hA)) (.trans hv (.symm hv))
    have valid := fit.ldecl (model.sound_ctx ctx hv fit).2
    have right := (model.sound_ctx inner hb valid).1.mp seen
    refine (body inner valid pair.left seen).trans ?_
    rw [stripExpr_inst_ldecl,stripExpr_inst_cdecl Γ A b' v] at right
    rw [stripExpr_inst_ldecl,stripExpr_inst_ldecl,stripExpr_inst_cdecl Γ A b' v,
      stripExpr_inst_cdecl Γ A b' v']
    obtain ⟨k,saved,entry⟩ := (LE_InterpWith.inst_iff model.lower model.joined).mp right
    exact constants.inst saved pair (value ctx fit pair entry)
  | zeta =>
    rw [stripExpr_letE,stripExpr_inst_ldecl] at seen ⊢
    exact constants.substitution seen pair
  | natLitDF =>
    rw [stripExpr_natLit] at seen ⊢
    rw [stripExpr_natLitToConstructor]
    exact constants.substitution seen pair
  | strLitDF rev => rw [model.revision] at rev; contradiction
  | projDF grant | projBeta grant => rw [model.noProject] at grant; contradiction
  | structEta grant => rw [model.noExpand] at grant; contradiction
  | unique _ hx _ generic =>
    exact Related.bottom (model.unique_zero (scope ctx) fit generic hx seen)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
