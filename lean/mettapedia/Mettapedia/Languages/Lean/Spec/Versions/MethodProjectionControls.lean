module

public import Mettapedia.Languages.Lean.Spec.Versions.MethodProjection
public import Mettapedia.Languages.Lean.Spec.CheckControls

/-!
# Controls for field projection and its application

A stored Boolean distinguishes two instances with the same constructor
and the same projection. An ill-typed field separates a structural read
from a checking decision. Missing fuel is a third case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.MethodProjection.Controls

open Check CheckControls HeadMachine.Checked

private instance {α : Type} [DecidableEq α] : DecidableEq (Res α)
  | .ok x, .ok y =>
    if h : x = y then isTrue (congrArg Res.ok h) else isFalse fun eq => h (Res.ok.inj eq)
  | .out, .out | .no, .no => isTrue rfl
  | .out, .no | .no, .out | .out, .ok _ | .no, .ok _ | .ok _, .out | .ok _, .no =>
    isFalse fun h => nomatch h

def record (x : Expr) := Expr.app (.const `Pt.mk []) x
def yes := Expr.const `Bool.true []
def no := Expr.const `Bool.false []

def ask (fuel : Nat) (x : Expr) : Res (Expr × Expr) :=
  checkApplication delayed .strictNeverZero ptEnv 0
    (Check.run true .strictNeverZero ptEnv [] [] 0 .safe fuel) [] `Pt 0 (record x) []

theorem first : ask 24 yes = .ok (yes, tB) := by
  unfold ask
  rw [ptEnv_eq]
  decide +kernel

theorem second : ask 24 no = .ok (no, tB) := by
  unfold ask
  rw [ptEnv_eq]
  decide +kernel

theorem implementation_matters : ask 24 yes ≠ ask 24 no := by
  rw [first, second]
  decide

theorem incorrect : field `Pt.mk 0 0 (record tB) = some tB ∧ ask 24 tB = .no := by
  unfold ask
  rw [ptEnv_eq]
  decide +kernel

theorem unknown : ask 0 yes = .out := by
  unfold ask
  rw [ptEnv_eq]
  decide +kernel

/-- The parameter is before the method. The method ignores the second
argument. Applying its arguments in reverse would give a different result. -/
theorem take_left :
    let op := Expr.lam tB (.lam tB (.bvar 1))
    let obj := (Expr.const `Choose.mk []).appN [tB, op]
    (field `Choose.mk 1 0 obj).map (fun f => applyField f [yes, no]) = some yes ∧
    (field `Choose.mk 1 0 obj).map (fun f => applyField f [no, yes]) = some no ∧
    field `Else.mk 1 0 obj = none ∧ field `Choose.mk 1 1 obj = none := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.MethodProjection.Controls
