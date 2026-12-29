module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductNeutral

/-!
# The first index and a fresh second index are distinct

A valuation distinguishes the original variable from every
later declaration in a telescope. The declarations can contain
an equality hypothesis between the two indices. Therefore a
call at these endpoints has no product observations, regardless
of the motive, minor or arguments following the recursor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open NatWeakHead (Subst)
open Lean4Lean (VLevel)

namespace ProductObservation

open ProjectionShapes (Constant)

namespace Equality

variable {C : Interpretation} {c : Constant} {ρ : Environment} {v : VLevel}

open NatShapeLattice
open LE_InterpWith (FitsWith)

abbrev one : VLevel := .succ .zero
abbrev two : VLevel := .succ one

def indicesContext (ds : List Expr) := ds.map LocalDecl.cdecl ++ atIndex one []

theorem variable_at (ds : List Expr) (i : Nat) :
    stripExpr (indicesContext ds) (.bvar i) = .bvar i := by
  induction ds generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        unfold indicesContext atIndex atCarrier
        simp only [List.map_nil,List.nil_append,stripExpr_bvar_succ_cdecl,stripExpr_nil,
          zetaErase,Expr.lift,Expr.lift_bvar]
  | cons d ds ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change stripExpr (.cdecl d :: indicesContext ds) (.bvar (i+1)) = _
      rw [stripExpr_bvar_succ_cdecl,ih,Expr.lift,Expr.lift_bvar]

theorem distinguish (c : Constant) (ds : List Expr) :
    ∃ ρ, FitsWith c (indicesContext ds) ρ ∧ ρ ds.length = TShape.sort false ∧
      ∀ k, k < ds.length → ρ k = TShape.bot := by
  induction ds with
  | nil =>
    have fit : FitsWith c (atCarrier one []) (Valuation.nil.push TShape.type) :=
      .cdecl .nil (.sort (by
        rw [vlevelNonZero_succ]
        exact TShape.le_refl _)) TShape.HasType.sort_type
    exact ⟨_,fit.cdecl (.bvar (TShape.le_refl _)) TShape.HasType.sort_type,rfl,by nofun⟩
  | cons _ ds ih =>
    obtain ⟨ρ,fit,idx,rest⟩ := ih
    have low : TShape.bot.HasType TShape.bot :=
      TShape.HasType.bot_iff.mpr (TShape.HasType.bot_iff.mpr TShape.HasType.sort_type)
    refine ⟨_,fit.cdecl (.bot (TShape.le_refl _)) low,idx,?_⟩
    intro k h
    cases k with
    | zero => rfl
    | succ k => exact rest k (Nat.lt_of_succ_lt_succ h)

theorem separate {t : Theory} {U k : Nat} {T : Expr} {ds : List Expr}
    (model : ShapeCalculus.Model c t) (scope : ∀ d ∈ indicesContext ds, LocalDecl.LevelWF U d)
    (fresh : k < ds.length) :
    ¬ Revision.Derives t U .safe (indicesContext ds) (.bvar ds.length) (.bvar k) T := by
  intro step
  obtain ⟨ρ,fit,x,rest⟩ := distinguish c ds
  have move := (model.sound step scope fit).1 (m := TShape.sort false)
  rw [variable_at,variable_at,LE_InterpWith.bvar_iff,LE_InterpWith.bvar_iff,x,rest k fresh] at move
  exact TShape.sort_not_le_bot _ (move.mp (TShape.le_refl _))

theorem fresh_neutral {t : Theory} {U k : Nat} {ds : List Expr} {closed : EnvClosed t.visible t.equations}
    {M z h : Expr} {xs : List Expr}
    (model : ShapeCalculus.Model c t) (scope : ∀ d ∈ indicesContext ds, LocalDecl.LevelWF U d)
    (fresh : k < ds.length) (data : Basis ⟨t,U,indicesContext ds,closed⟩ c
      (meaning ⟨t,U,indicesContext ds,closed⟩ C))
    (env : Sealed ⟨t,U,indicesContext ds,closed⟩ ρ) :
    let W : Target := ⟨t,U,indicesContext ds,closed⟩
    Read W (meaning W C) ρ Subst.id
      ((EqualityRecursion.call v one (.bvar (ds.length+1)) (.bvar ds.length)
        M z (.bvar k) h).appN xs) = silent :=
  stuck data env (separate model scope fresh)

end Equality

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
