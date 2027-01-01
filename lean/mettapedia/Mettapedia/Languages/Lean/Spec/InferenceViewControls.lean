module

public import Mettapedia.Languages.Lean.Spec.InferenceView
public import Mettapedia.Languages.Lean.Spec.InferControls

/-!
# Sharing a variable occurrence across a binder

The same row for index zero appears under a lambda, in an argument,
and in the body of a let. The argument belongs to the surrounding
scope. Both bodies have a local variable instead.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ExpressionView.Controls

open Lean4Lean Mettapedia.Machines.SyntaxView

/-- At universe u the expression is
`let x : Sort (u+1) := (fun z : Sort (u+1) => z) a; x`.
The argument row and both bound occurrences share one address. -/
def shared : Rows Layer 5 where
  cell
    | ⟨0, _⟩ => .sort (.succ (.param 0))
    | ⟨1, _⟩ => .bvar 0
    | ⟨2, _⟩ => .lam 0 1
    | ⟨3, _⟩ => .app 2 1
    | ⟨4, _⟩ => .letE 0 3 1
    | ⟨i+5, h⟩ => False.elim (by omega)

def inferShared (u : VLevel) (a : Expr) (fuel : Nat) :=
  atPlace true Env.empty 0 .safe (delayed (levels (shared.access build) [u]))
    fuel [] (.delayed 4 [a] 0 0)

theorem shared_read : shared.decode build 4 =
    let A := Expr.sort (.succ (.param 0))
    let i := Expr.bvar 0
    Expr.letE A (.app (.lam A i) i) i := by
  let A := Expr.sort (.succ (.param 0))
  let i := Expr.bvar 0
  have t : shared.decode build 0 = A := by rw [Rows.decode]; rfl
  have x : shared.decode build 1 = i := by rw [Rows.decode]; rfl
  have f : shared.decode build 2 = .lam A i := by
    rw [Rows.decode]
    exact congr (congrArg Expr.lam t) x
  have a : shared.decode build 3 = .app (.lam A i) i := by
    rw [Rows.decode]
    exact congr (congrArg Expr.app f) x
  rw [Rows.decode]
  change Expr.letE (shared.decode build 0) (shared.decode build 3) (shared.decode build 1) = _
  rw [t, a, x]

theorem right_argument : inferShared .zero (.sort .zero) 4 = some (.sort (.succ .zero)) := by
  rw [inferShared, infer_record, shared_read]
  rfl

theorem wrong_argument : inferShared .zero (.sort (.succ .zero)) 4 = none := by
  rw [inferShared, infer_record, shared_read]
  rfl

theorem wrong_universe : inferShared (.succ .zero) (.sort .zero) 4 = none := by
  rw [inferShared, infer_record, shared_read]
  rfl

theorem more_depth_needed : inferShared .zero (.sort .zero) 3 = none := by
  rw [inferShared, infer_record, shared_read]
  rfl

theorem literal_supplied :
    atPlace true natEnvI 0 .safe (delayed syntaxTree) 8 []
      (.delayed (.bvar 0) [.lit (.natVal 2)] 0 0) = some (.const natName []) := by
  rw [infer_place]
  exact InferControls.nat_lit_two

theorem literal_disabled :
    atPlace false natEnvI 0 .safe (delayed syntaxTree) 4 []
      (.delayed (.bvar 0) [.lit (.natVal 2)] 0 0) = none := by
  rw [infer_place]
  exact InferControls.nat_lit_core_refused

end Mettapedia.Languages.Lean.Spec.ExpressionView.Controls
