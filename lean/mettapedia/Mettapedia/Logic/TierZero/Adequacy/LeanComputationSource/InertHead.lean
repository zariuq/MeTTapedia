module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalDiscrimination
public import Mettapedia.Languages.Lean.Spec.InversionTransfer

/-!
# Computing a sort forces an observable translated head

A bare constant with arguments cannot reduce to a sort in an
inert signature. Any map preserving applications and typed
conversions into that signature must therefore give an observable
interpretation to the source head of such a computation.
The large natural recursor already imposes this restriction.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open _root_.Lean (Name)

namespace InertHead

open InertShapeInversion (InertLE PropStructTheory)
open InversionTransfer (SortMorphism ConservativeRetraction)
open Lean4Lean (VLevel)
open NatShapeLattice
open NatWeakHead (natTheory natRecName)
open NatLitArith (zeroE)
open NaturalCases (Cases one two motive next)

variable {a t : Theory} {U : Nat} {f T : Expr} {xs : List Expr} {l : VLevel} {τ : Expr → Expr}
    {n : Name} {ls : List VLevel}

theorem applied_bottom {m : TShape} {ρ : Valuation}
    (inactive : ∀ ⦃k⦄, InertLE ρ k f → k ≤ TShape.bot)
    (seen : InertLE ρ m (f.appN xs)) : m ≤ TShape.bot := by
  induction xs generalizing f with
  | nil => exact inactive seen
  | cons x rest ih =>
    refine ih (f := .app f x) ?_ seen
    intro k hit
    cases hit with
    | bot low => exact low
    | @app _ _ arg _ _ _ head _ bound =>
      have lower := TShape.app_mono (inactive head) (TShape.le_refl arg)
      rw [TShape.app_bot_l] at lower
      exact TShape.le_trans bound lower

theorem observes (model : PropStructTheory a)
    (typed : Revision.Derives a U .safe [] (f.appN xs) (.sort l) T) :
    ∃ k, InertLE Valuation.nil k (stripExpr [] f) ∧ ¬ k ≤ TShape.bot := by
  by_contra missing
  have inactive : ∀ ⦃k⦄, InertLE Valuation.nil k (stripExpr [] f) → k ≤ TShape.bot :=
    fun k hit => Classical.byContradiction (fun no => missing ⟨k,hit,no⟩)
  have visible := (InertLE.sound model typed (by nofun) (ρ := Valuation.nil) .nil).1
    (m := TShape.sort (vlevelNonZero l))
  rw [stripExpr_sort,Expr.appN_hom (stripExpr []) (stripExpr_app [])] at visible
  exact TShape.sort_not_le_bot _ (applied_bottom inactive (visible.mpr (.sort (TShape.le_refl _))))

theorem no_constant (model : PropStructTheory a) :
    ¬ Revision.Derives a U .safe [] ((Expr.const n ls).appN xs) (.sort l) T := by
  intro answer
  obtain ⟨_,hit,above⟩ := observes model answer
  exact above (InertLE.const_le hit)

theorem translated (model : PropStructTheory a) (map : SortMorphism t a U τ)
    (application : ∀ f x, τ (.app f x) = .app (τ f) (τ x))
    (typed : Revision.Derives t U .safe [] (f.appN xs) (.sort l) T) :
    ∃ k, InertLE Valuation.nil k (stripExpr [] (τ f)) ∧ ¬ k ≤ TShape.bot := by
  have used := map.map_derives typed
  rw [map.map_sort,Expr.appN_hom τ application] at used
  exact observes model used

theorem natural_cases (U : Nat) :
    Cases U two (.sort one) (.sort .zero) (.sort .zero) where
  level := trivial
  closed := trivial
  kind _ := .sortDF trivial trivial rfl
  zero _ := .sortDF trivial trivial rfl
  succ _ := .sortDF trivial trivial rfl

def arguments : List Expr := [motive (.sort one),.sort .zero,next (.sort one) (.sort .zero),zeroE]

theorem natural (more : Grows natTheory t) (U : Nat) :
    Revision.Derives t U .safe [] ((Expr.const natRecName [two]).appN arguments)
      (.sort .zero) (.sort one) :=
  (natural_cases U).at_zero.weakenTheory more

theorem rename_nat_impossible (more : Grows natTheory t) (model : PropStructTheory a)
    (application : ∀ f x, τ (.app f x) = .app (τ f) (τ x))
    (renamed : τ (.const natRecName [two]) = .const n ls) :
    ¬ SortMorphism t a U τ := by
  intro map
  obtain ⟨_,seen,above⟩ := translated model map application (natural more U)
  rw [renamed] at seen
  exact above (InertLE.const_le seen)

theorem no_identity (more : Grows natTheory t) (model : PropStructTheory a) :
    ¬ ConservativeRetraction t a U id :=
  fun ret => rename_nat_impossible more model (fun _ _ => rfl) rfl ret.forward

end InertHead
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
