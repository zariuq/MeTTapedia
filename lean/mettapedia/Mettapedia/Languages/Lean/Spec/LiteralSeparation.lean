module

public import Mettapedia.Languages.Lean.Spec.NatIffInversion
public import Mettapedia.Languages.Lean.Spec.Versions.LiteralFunctions

/-!
# Distinct literal observations exclude conversion

A numeral has a greatest finite observation. Each successor adds one
constructor to it. The order on the resulting observations reflects
equality of natural numbers. The semantic soundness theorem then
separates different numerals in the actual typed conversion judgment,
even through proofs, eliminations and changes of intermediate type.

The first instance is the admitted theory of natural numbers. The
extension theorem uses the precise conditions of LargeNatPropStructTheory,
including the restriction on the equations that have been installed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LiteralSeparation

open NatWeakHead NatShapeLattice NatIffInversion InertShapeInversion NatLitArith
open Revision (Theory Derives)
open Revision.LiteralFunctions (Basis)

def point : Nat → TShape
  | 0 => .zero
  | n+1 => .succ (point n)

theorem typed (n : Nat) : (point n).HasType TShape.nat := by
  induction n with
  | zero => exact TShape.HasType.zero_nat
  | succ n ih => exact TShape.HasType.succ_nat ih

theorem point_le {n k : Nat} : point n ≤ point k ↔ n = k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact iff_of_true (TShape.le_refl _) rfl
    | succ k => exact iff_of_false (TShape.zero_le_succ_false _) (Nat.zero_ne_add_one _)
  | succ n ih =>
    cases k with
    | zero => exact iff_of_false (TShape.succ_le_zero_false _) (Nat.succ_ne_zero _)
    | succ k => rw [point, point, TShape.succ_le_succ_iff, ih, Nat.succ.injEq]

theorem realize (ρ : Valuation) (n : Nat) : LE_Interp ρ (point n) (natToPeano n) := by
  induction n with
  | zero => exact .natZero (TShape.le_refl _)
  | succ n ih => exact LE_InterpGen.natSucc_app_of ih (typed n)

theorem greatest {ρ : Valuation} {s : TShape} {n : Nat}
    (seen : LE_Interp ρ s (natToPeano n)) : s ≤ point n := by
  induction n generalizing s with
  | zero => exact LE_InterpGen.natZero_le seen
  | succ n ih =>
    rcases LE_InterpGen.natSucc_app_inv seen with low | ⟨arg, given, bound⟩
    · exact TShape.le_trans low (TShape.bot_le _)
    · exact TShape.le_trans bound (TShape.succ_le_succ_iff.mpr (ih given))

variable {ρ : Valuation} {Γ : List LocalDecl} {U a b : Nat} {t : Theory} {T : Expr}

theorem point_observed :
    LE_Interp ρ (point a) (stripExpr Γ (litE b)) ↔ a = b := by
  rw [litE, stripExpr_natLit]
  exact ⟨fun h => point_le.mp (greatest h), fun h => h ▸ realize ρ a⟩

theorem literal_eq (ctx : NatCtx U Γ)
    (derived : Derives natTheory U .safe Γ (litE a) (litE b) T) : a = b := by
  have transport := (LE_Interp.sound derived ctx.fits).1 (m := point a)
  exact point_observed.mp (transport.mp (point_observed.mpr rfl))

theorem extended (h : LargeNatPropStructTheory t) (ctx : InertCtx t U Γ)
    (derived : Derives t U .safe Γ (litE a) (litE b) T) : a = b := by
  have transport := (largeNatPropStruct_LE_Interp_sound h derived (h.levelScope ctx)
    (largeNatPropStruct_ctx_fits h ctx)).1 (m := point a)
  exact point_observed.mp (transport.mp (point_observed.mpr rfl))

theorem basis (growth : Revision.Grows natTheory t)
    (closed : EnvClosed t.visible t.equations) : Basis t U .safe Γ where
  closed := closed
  nat := growth.visible.lookup natTheory_lookup_nat
  zero := natZero_typed.weakenTheory growth
  succ := natSucc_typed.weakenTheory growth

theorem literal_iff (ctx : NatCtx U Γ) :
    Derives natTheory U .safe Γ (litE a) (litE b) natE ↔ a = b := by
  refine ⟨literal_eq ctx, ?_⟩
  rintro rfl
  exact (basis (.refl _) natTheory_closed).numeral a

theorem agrees (h : LargeNatPropStructTheory t) (ctx : InertCtx t U Γ) :
    Derives t U .safe Γ (litE a) (litE b) natE ↔ a = b := by
  refine ⟨extended h ctx, ?_⟩
  rintro rfl
  exact (basis h.grows_nat h.closed).numeral a

/-- Two independently justified reductions to different literals
exclude a conversion between the original expressions. -/
theorem ends (h : LargeNatPropStructTheory t) (ctx : InertCtx t U Γ) {x y : Expr}
    (left : Derives t U .safe Γ x (litE a) T) (right : Derives t U .safe Γ y (litE b) T) :
    Derives t U .safe Γ x y T ↔ a = b := by
  constructor
  · intro connect
    exact extended h ctx (.trans (.symm left) (.trans connect right))
  · rintro rfl
    exact .trans left (.symm right)

theorem distinct : ¬ Derives natTheory 0 .safe [] (litE 6) (litE 7) natE :=
  fun wrong => (by decide : 6 ≠ 7) (literal_eq .nil wrong)

end Mettapedia.Languages.Lean.Spec.LiteralSeparation
