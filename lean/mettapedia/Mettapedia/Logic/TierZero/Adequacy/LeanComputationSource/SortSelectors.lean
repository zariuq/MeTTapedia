module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortResults
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalSeparation

/-!
# A proof argument cannot select distinct natural values

The proof argument contributes only the bottom observation.
Replacing it by an arbitrary term therefore preserves each
observation of the result, including under further applications.
The two selector equations then give a contradiction using only
zero and one. No typing inversion for the arguments is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (recName)

namespace SortObservation

open ProjectionShapes (Constant)
open EqualityShapes (WithRec naturals)
open NatLitArith (litE)
open NaturalSeparation (amount)
open Revision (Theory)
open Revision.BinaryDigits (choose)
open ShapeLogRelCore (SafeCtx)
open LE_InterpWith (FitsWith)
open TypeGeneration (Proposition)

variable {C : Constant} {t : Theory} {Γ : List LocalDecl} {U i j : Nat} {ρ : Valuation}
    {m : TShape} {A B R v w c : Expr} {xs : List Expr}

theorem peano (ρ : Valuation) (m : TShape) (i : Nat) :
    LE_InterpWith (WithRec naturals) ρ m (natToPeano i) ↔ LE_Interp ρ m (natToPeano i) := by
  have free : (natToPeano i).mentions [recName eqName] = false := by
    induction i with
    | zero => decide
    | succ i ih =>
      change (((Expr.const natSuccName []).mentions [recName eqName]) ||
        (natToPeano i).mentions [recName eqName]) = false
      rw [ih]
      decide
  exact (EqualityShapes.unchanged free).trans LE_InterpWith.iff_LE_InterpGen

theorem literal (ρ : Valuation) (i j : Nat) :
    LE_InterpWith (WithRec naturals) ρ (amount i) (stripExpr Γ (litE j)) ↔ i = j := by
  rw [litE,stripExpr_natLit,peano]
  exact ⟨NaturalSeparation.determines,by rintro rfl; exact (NaturalSeparation.represents _).1⟩

theorem ignore_proof (model : ShapeCalculus.Model C t) (ctx : SafeCtx t U Γ) (fit : FitsWith C Γ ρ)
    (small : Proposition t U .safe Γ R) (typed : Revision.Derives t U .safe Γ v v R)
    (seen : LE_InterpWith C ρ m (stripExpr Γ ((Expr.app c v).appN xs))) :
    LE_InterpWith C ρ m (stripExpr Γ ((Expr.app c w).appN xs)) := by
  induction xs using List.reverseRecOn generalizing m with
  | nil =>
    simp only [Expr.appN,stripExpr_app] at seen ⊢
    cases seen with
    | bot low => exact .bot low
    | app fn arg low =>
      have scope := ShapeSoundCore.InertCtx.levelScope_of_closed model.closed (ShapeCalculus.context ctx)
      exact .app fn (.bot (model.proof_zero scope fit small typed arg)) low
  | append_singleton ys a ih =>
    simp only [Expr.appN_append,Expr.appN,stripExpr_app] at seen ⊢
    cases seen with
    | bot low => exact .bot low
    | app fn arg low => exact .app (ih fn) arg low

variable (model : ShapeCalculus.Model (WithRec naturals) t) (ctx : SafeCtx t U Γ)
include model ctx

theorem numbers (given : Revision.Derives t U .safe Γ (litE i) (litE j) A) : i = j := by
  have move := model.sound_ctx ctx given (model.fits ctx)
  exact (literal _ _ _).mp (move.1.mp ((literal _ _ _).mpr rfl))

theorem same_answer (small : Proposition t U .safe Γ R)
    (typed : Revision.Derives t U .safe Γ v v R)
    (left : Revision.Derives t U .safe Γ ((Expr.app c v).appN xs) (litE i) A)
    (right : Revision.Derives t U .safe Γ ((Expr.app c w).appN xs) (litE j) B) : i = j := by
  have fit := model.fits ctx
  have introLeft := (model.sound_ctx ctx left fit).1.mpr ((literal _ _ _).mpr rfl)
  have read := ignore_proof (w := w) model ctx fit small typed introLeft
  exact (literal _ _ _).mp ((model.sound_ctx ctx right fit).1.mp read)

theorem selector (typed : Revision.Derives t U .safe Γ v v R)
    (first : Revision.Derives t U .safe Γ (choose c w (litE 0) (litE 1)) (litE 0) A)
    (second : Revision.Derives t U .safe Γ (choose c v (litE 0) (litE 1)) (litE 1) B) :
    ¬ Proposition t U .safe Γ R := by
  intro small
  exact Nat.one_ne_zero (same_answer (c := c) (w := w) (xs := [litE 0,litE 1])
    model ctx small typed second first)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
