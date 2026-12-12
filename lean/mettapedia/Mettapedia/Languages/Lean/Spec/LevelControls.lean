module

public import Lean4Lean.Theory.LevelDecide

/-!
# Controls for universe-level order and equivalence

The specification states its universe side conditions with lean4lean's semantic order and
equivalence on levels (`VLevel.LE`, `VLevel.Equiv`: for every assignment of the parameters), and
lean4lean decides both (`VLevel.leB_iff`). These controls are decided by `decide`, through that
procedure.

The `imax` cases are the delicate ones. `imax u v` is `0` when `v` is `0` and `max u v` otherwise,
so the order between levels that contain `imax` depends on whether a parameter is zero; Lean's kernel
splits on that case (issue 14613).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-- **Positive control:** `imax 1 0 ≈ 0`. -/
theorem level_imax_one_zero : VLevel.imax (.succ .zero) .zero ≈ .zero := by decide

/-- **Positive control:** `imax u (imax v w) ≈ max (imax u w) (imax v w)`, true in both cases of
`w`. -/
theorem level_imax_imax :
    VLevel.imax (.param 0) (.imax (.param 1) (.param 2)) ≈
      .max (.imax (.param 0) (.param 2)) (.imax (.param 1) (.param 2)) := by decide

/-- **Positive control:** `imax u (v + 1) ≈ max u (v + 1)`: a successor is never zero. -/
theorem level_imax_succ :
    VLevel.imax (.param 0) (.succ (.param 1)) ≈ .max (.param 0) (.succ (.param 1)) := by decide

/-- **Positive control:** `(max u v) + 1 ≈ max (u + 1) (v + 1)`. -/
theorem level_succ_max :
    VLevel.succ (.max (.param 0) (.param 1)) ≈ .max (.succ (.param 0)) (.succ (.param 1)) := by
  decide

/-- **Negative control:** `imax 1 u ≤ 0` fails: at `u = 1` the left side is `1`. -/
theorem level_imax_one_param_not_le_zero :
    ¬ (VLevel.imax (.succ .zero) (.param 0) ≤ .zero) := by decide

/-- **Negative control:** `imax 1 u ≈ 0` fails, though it holds at `u = 0`. -/
theorem level_imax_one_param_not_zero : ¬ (VLevel.imax (.succ .zero) (.param 0) ≈ .zero) := by
  decide

/-- **Negative control:** `imax u v ≈ max u v` fails: they differ at `v = 0`, `u = 1`. -/
theorem level_imax_not_max :
    ¬ (VLevel.imax (.param 0) (.param 1) ≈ .max (.param 0) (.param 1)) := by decide

/-- **Negative control:** `max u v ≈ u` fails. -/
theorem level_max_not_left : ¬ (VLevel.max (.param 0) (.param 1) ≈ .param 0) := by decide

end Mettapedia.Languages.Lean.Spec
