module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductCastControl

/-!
# The old fibre rejects the argument at the new fibre

Assign P a singleton graph that observes the first index and
does not observe the second one. Then P x and P y have no
conversion path. Product inversion at Q rules out even a
different typing of its partially applied head that would
permit the argument at the wrong index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)

namespace ProductObservation

open EqualityModel (base)
open Equality (one)
namespace DependentCast

open NatShapeLattice
open TypeGeneration (Principal)
open ReadbackTerms (Entered)
open _root_.Lean (Name)

abbrev point : WShape 0 := WShape.sort false
abbrev test := WShape.lam' (WShapeFun.single point point)
abbrev before := (((Valuation.nil.push TShape.type).push point.T).push TShape.bot).push TShape.bot
abbrev values := ((before.push test.T).push TShape.bot).push TShape.bot

theorem fitted : LE_InterpWith.FitsWith EqualityModel.plain scope values := by
  have p : point.HasType WShape.type := Shape.HasType.sort_type
  have bottom : TShape.bot.HasType TShape.bot :=
    TShape.HasType.bot_iff.mpr (TShape.HasType.bot_iff.mpr TShape.HasType.sort_type)
  have old : LE_InterpWith.FitsWith EqualityModel.plain
      (Equality.indicesContext [H,.bvar 1]) before :=
    .cdecl (.cdecl (.cdecl (.cdecl .nil
      (.sort (by rw [vlevelNonZero_succ]; exact TShape.le_refl _)) TShape.HasType.sort_type)
      (.bvar (TShape.le_refl _)) (TShape.HasType.T_iff.mpr p)) (.bot (TShape.le_refl _)) bottom)
      (.bot (TShape.le_refl _)) bottom
  have sees : LE_InterpWith EqualityModel.plain before
      (WShape.forallE WShape.type (WShapeFun.single point WShape.type)).T P :=
    LE_InterpWith.forallE_single (.bvar (TShape.le_refl _)) p
      (.sort (by rw [vlevelNonZero_succ]; exact TShape.le_refl _))
  have atP : LE_InterpWith.FitsWith EqualityModel.plain
      (Equality.indicesContext [P,H,.bvar 1]) (before.push test.T) :=
    old.cdecl sees (TShape.HasType.T_iff.mpr (WShape.HasType.lam'_single p p))
  exact .cdecl (.cdecl atP (.bot (TShape.le_refl _)) bottom) (.bot (TShape.le_refl _)) bottom

theorem different : ¬ NatWeakHead.TypePath base 0 .safe scope (fiber x) (fiber y) := by
  intro path
  have first : LE_InterpWith EqualityModel.plain values point.T (stripExpr scope (fiber x)) :=
    .app (.bvar (TShape.le_refl test.T)) (.bvar (TShape.le_refl point.T)) TShape.le_app_lam'_single
  have second := (SortObservation.equality_base.path valid path fitted
    (SortObservation.Paired.identity values) first).1
  change LE_InterpWith _ _ _ (.app (.bvar 2) (.bvar 4)) at second
  obtain ⟨_,_,p,i,le⟩ := ProjectionShapes.app_inv second
  have fn : _ ≤ test.T := LE_InterpWith.bvar_iff.mp p
  have atY : _ ≤ TShape.bot := LE_InterpWith.bvar_iff.mp i
  have low := (TShape.app_lam'_single_le (x := point) (v := point) TShape.bot).2
    (TShape.sort_not_le_bot false)
  exact TShape.sort_not_le_bot false (TShape.le_trans le (TShape.le_trans (TShape.app_mono fn atY) low))

abbrev registered (n : Name) := (base.visible.lookup n).isSome = true
theorem entered : Entered .introduced 0 registered base .safe scope :=
  TypeGeneration.entered_of_context (ShapeCalculus.context valid)

theorem wrong_fibre : ¬ J a a (fiber x) := by
  intro proposed
  have ok := (SortObservation.equality_base.regular EqualityModel.Order.base_history).generation
  have fixed : Principal base 0 .safe scope a (fiber y) := .variableAt ok entered .zeroC
  exact different (EliminationInversion.toSpecPath (fixed proposed).symm)

theorem wrong_domain {T : Expr} :
    ¬ J (.app (.app second x) a) (.app (.app second x) a) T := by
  intro supplied
  have ok := (SortObservation.equality_base.regular EqualityModel.Order.base_history).generation
  have split := (equality 0 registered).split entered
  have declared : Principal base 0 .safe scope second
      (.forallE carrier (.forallE (.app (.bvar 3) (.bvar 0)) (.sort one))) :=
    .variableAt ok entered (.succ .zeroC)
  have partly : Principal base 0 .safe scope (.app second x) (.forallE (fiber x) (.sort one)) :=
    declared.apply ok entered split x
  obtain ⟨_,_,fn,input,_⟩ := ok.application entered supplied
  exact wrong_fibre ((split (partly fn)).1.symm.cast input)

end DependentCast

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
