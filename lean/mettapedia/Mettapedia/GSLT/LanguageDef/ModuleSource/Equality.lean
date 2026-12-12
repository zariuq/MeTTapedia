module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax

/-! # Structural equality of parsed modules

Grammar qualification compares every constructor, binder, directive and
argument in the two parsed module values.
-/

@[expose] public section
namespace Mettapedia.GSLT.LanguageDef.ModuleSource

deriving instance DecidableEq for PresentationRows.Row
deriving instance DecidableEq for Block
mutual
  def exprEq (a b : Expr) : Decidable (a = b) := by
    cases a <;> cases b
    case ref.ref => simp only [Expr.ref.injEq]; infer_instance
    case apply.apply p xs q ys =>
      letI := listEq xs ys
      simp only [Expr.apply.injEq]; infer_instance
    case join.join x y u v =>
      letI := exprEq x u
      letI := exprEq y v
      simp only [Expr.join.injEq]; infer_instance
    case extend.extend x bs y cs =>
      letI := optionEq x y
      simp only [Expr.extend.injEq]; infer_instance
    case letIn.letIn k x y l u v =>
      letI := exprEq x u
      letI := exprEq y v
      simp only [Expr.letIn.injEq]; infer_instance
    all_goals exact isFalse (by intro h; cases h)
  termination_by structural a

  def listEq (a b : List Expr) : Decidable (a = b) := by
    cases a <;> cases b
    case nil.nil => exact isTrue rfl
    case cons.cons x xs y ys =>
      letI := exprEq x y
      letI := listEq xs ys
      simp only [List.cons.injEq]; infer_instance
    all_goals exact isFalse (by intro h; cases h)
  termination_by structural a

  def optionEq (a b : Option Expr) : Decidable (a = b) := by
    cases a <;> cases b
    case none.none => exact isTrue rfl
    case some.some x y =>
      letI := exprEq x y
      simp only [Option.some.injEq]; infer_instance
    all_goals exact isFalse (by intro h; cases h)
  termination_by structural a
end

instance : DecidableEq Expr := exprEq
deriving instance DecidableEq for Theory
deriving instance DecidableEq for Module

end Mettapedia.GSLT.LanguageDef.ModuleSource
