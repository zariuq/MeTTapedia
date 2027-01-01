module

public import Mettapedia.Languages.Lean.Spec.DelayedProjection
public import Mettapedia.Languages.Lean.Spec.ProjectionPoint

/-!
# Selection controls with an indexed structure

The first occurrence in the constructor application is a parameter.
The next is its sole field. The distinguished call argument comes from
the caller and its parameter is independent of the declaration's one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.DelayedProjection.Controls

open ProjectionPoint (header)
open Lean4Lean (VLevel)

def caller : Expr := .sort (.param 0)
def operands : List Expr := [.sort (.succ (.param 0)), .bvar 0]

theorem selected :
    read header 0 [.zero] [caller] operands = some caller ∧
    read header 0 [.zero] [caller] operands ≠ some (caller.instL [.zero]) := by
  decide +kernel

theorem limits :
    read header 1 [.zero] [caller] operands = none ∧
    read header 0 [.zero] [caller] [.bvar 0] = none ∧
    read header 0 [.zero] [caller] (.bvar 0 :: operands) = none := by
  decide +kernel

/-- Substitution beneath a binder lifts the chosen argument once.
The proposal that captures it is a different term. -/
theorem avoids_capture :
    let source := Expr.lam (.sort .zero) (.bvar 1)
    read header 0 [.zero] [.bvar 0] [.sort .zero, source] = some source ∧
    read header 0 [.zero] [.bvar 0] [.sort .zero, source] ≠
      some (.lam (.sort .zero) (.bvar 0)) := by decide +kernel

theorem selectively_opened :
    read header 0 [.zero] [.bvar 0, .bvar 1] [.bvar 1, .bvar 0] =
      read header 0 [.zero] [.bvar 3, .bvar 1] [.bvar 1, .bvar 0] ∧
    read header 0 [.zero] [.bvar 0, .bvar 1] [.bvar 1, .bvar 0] ≠
      read header 0 [.zero] [.bvar 0, .bvar 3] [.bvar 1, .bvar 0] := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.DelayedProjection.Controls
