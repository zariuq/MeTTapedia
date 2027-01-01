module

public import Mettapedia.Languages.Lean.Spec.LiteralSeparation
public import Mettapedia.Languages.Lean.Spec.LiteralComparison

/-!
# Literal comparison inside a typed context

A context is an expression checked with one more local variable.
It can use that variable under binders, use it more than once, or
never inspect it. A dependent codomain uses the original argument
to state the comparison. The conversion from that argument to its
value must be justified independently of the comparison.

A different numeral in a subexpression gives no negative conclusion.
We obtain a negative conclusion after observing incompatible results
of the two whole expressions. The alternative in which a declared
constant has no arithmetic equations is treated separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LiteralSeparation

open NatWeakHead NatShapeLattice NatIffInversion InertShapeInversion NatLitArith
open Revision (Theory Derives)
open Revision.LiteralFunctions (Laws Basis call)
open Lean4Lean (VLevel)

variable {t : Theory} {Γ : List LocalDecl} {U m n a b k : Nat}
    {x y z A B body f : Expr} {u v : VLevel} {op : NatOp}

local notation "J" => Derives t U _root_.Lean.DefinitionSafety.safe

/-- Transport the comparison in both directions. No assumption of
injectivity of the surrounding function is involved. -/
theorem inside (input : J Γ A A (.sort u)) (step : J Γ x y A)
    (typed : J (.cdecl A :: Γ) body body B)
    (output : J (.cdecl A :: Γ) B B (.sort v)) :
    J Γ (body.inst x) z (B.inst x) ↔ J Γ (body.inst y) z (B.inst x) := by
  have act := InertDerives.inst_congr input step typed output
  exact ⟨fun h => .trans (.symm act) h, fun h => .trans act h⟩

/-- The arithmetic laws are derivations over variables. No restriction
on the implementation of the operation, or even a name for it, is
required. This also applies to the Boolean comparisons. -/
theorem replace_call (data : Basis t U .safe Γ) (laws : Laws t U .safe Γ op f)
    (input : J Γ (.const op.ty []) (.const op.ty []) (.sort u))
    (typed : J (.cdecl (.const op.ty []) :: Γ) body body B)
    (output : J (.cdecl (.const op.ty []) :: Γ) B B (.sort v)) :
    J Γ (body.inst (call f m n)) z (B.inst (call f m n)) ↔
      J Γ (body.inst (op.eval m n)) z (B.inst (call f m n)) :=
  inside input (laws.eval data m n) typed output

/-- An observation after replacement, and an independent one for the
claimed endpoint, decide the original comparison exactly. -/
theorem compare_results (ht : LargeNatPropStructTheory t) (ctx : InertCtx t U Γ)
    (input : J Γ A A (.sort u)) (step : J Γ x y A)
    (typed : J (.cdecl A :: Γ) body body B)
    (output : J (.cdecl A :: Γ) B B (.sort v))
    (left : J Γ (body.inst y) (litE a) (B.inst x))
    (right : J Γ z (litE b) (B.inst x)) :
    J Γ (body.inst x) z (B.inst x) ↔ a = b :=
  (inside input step typed output).trans (ends ht ctx left right)

/-- Any operation whose independently established recurrence computes
a natural number. Here the body can be an unrelated eliminator or even
a constant, so it is crucial to compare a and b instead of m and n. -/
theorem observed_call (ht : LargeNatPropStructTheory t) (ctx : InertCtx t U Γ)
    (laws : Laws t U .safe Γ op f) (result : op.ty = natName)
    (typed : J (.cdecl natE :: Γ) body body natE)
    (left : J Γ (body.inst (op.eval m n)) (litE a) natE)
    (right : J Γ (body.inst (litE k)) (litE b) natE) :
    J Γ (body.inst (call f m n)) (body.inst (litE k)) natE ↔ a = b := by
  have equation := laws.eval (basis ht.grows_nat ht.closed) m n
  rw [result] at equation
  exact compare_results ht ctx (nat_const_typed.weakenTheory ht.grows_nat)
    equation typed (nat_const_typed.weakenTheory ht.grows_nat) left right

/-- No positive witness or even a single observable constructor comes
from a call whose head is inactive in this model. -/
theorem inert_binary (ht : LargeNatPropStructTheory t) (ctx : InertCtx t U Γ)
    {c : _root_.Lean.Name} (nt : c ≠ natName) (nz : c ≠ natZeroName)
    (ns : c ≠ natSuccName) (nr : c ≠ natRecName) :
    ¬ J Γ (app2 c x y) (litE k) A := by
  intro derived
  have seen := (largeNatPropStruct_LE_Interp_sound ht derived (ht.levelScope ctx)
    (largeNatPropStruct_ctx_fits ht ctx)).1 (m := point k)
  have impossible := seen.mpr (point_observed.mpr rfl)
  rw [app2, stripExpr_app, stripExpr_app, stripExpr_const] at impossible
  have low := le_interp_appN_nonNat_const_le (xs := [stripExpr Γ x, stripExpr Γ y])
    nt nz ns nr impossible
  have other := (point_le (n := k) (k := k+1)).mp (TShape.le_trans low (TShape.bot_le _))
  exact Nat.ne_of_lt (Nat.lt_succ_self k) other

theorem unlicensed_operation (ht : LargeNatPropStructTheory t) (ctx : InertCtx t U Γ)
    (op : NatOp) : ¬ J Γ (app2 op.name x y) (litE k) A := by
  cases op <;> apply inert_binary ht ctx <;> intro eq <;>
    have bad := nameEqB_iff.mpr eq <;> revert bad <;> decide

end Mettapedia.Languages.Lean.Spec.LiteralSeparation
