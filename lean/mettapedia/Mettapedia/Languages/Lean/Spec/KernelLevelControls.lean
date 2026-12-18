module

public import Mettapedia.Languages.Lean.Spec.KernelLevel

/-!
# Controls for the kernel's universe instantiation

Each case of `mk_max` and `mk_imax` that `KernelLevel.inst` reproduces, the parameter-free
sub-levels it must leave alone, and the structural instantiation it differs from. All are
decided by the kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.KernelLevel.Controls

open Lean4Lean

/-- The universe of `List (α × β)` inside `Map.{u,v} α β`, instantiated at `0 0`: the kernel
rebuilds the changed `max` and gets `0`. -/
theorem map_field_level :
    inst [.zero, .zero] (.max (.param 0) (.param 1)) = .zero := by decide

/-- Negative: the structural instantiation keeps the `max`. -/
theorem map_field_level_structural :
    VLevel.inst [.zero, .zero] (.max (.param 0) (.param 1)) = .max .zero .zero := by decide

/-- Unchanged stays unchanged: a `max` without parameters is not simplified. -/
theorem unchanged_max : inst [.zero] (.max .zero .zero) = .max .zero .zero := by decide

/-- Negative: simplifying it would give `zero`, which the kernel does not do here. -/
theorem unchanged_max_not_simplified : inst [.zero] (.max .zero .zero) ≠ .zero := by decide

/-- A changed node with an unchanged sibling: only the changed side is rebuilt, and the
rebuild of the `max` sees the sibling as it is. -/
theorem half_changed : inst [.succ .zero] (.max (.param 0) (.max .zero .zero)) =
    .max (.succ .zero) (.max .zero .zero) := by decide

/-- Explicit levels: the deeper one. -/
theorem explicit_deeper :
    inst [.zero, .succ .zero] (.max (.param 0) (.param 1)) = .succ .zero := by decide

/-- Equal arguments. -/
theorem equal_args : inst [.param 7, .param 7] (.max (.param 0) (.param 1)) = .param 7 := by
  decide

/-- `zero` on the right. -/
theorem zero_right : inst [.param 7, .zero] (.max (.param 0) (.param 1)) = .param 7 := by decide

/-- Absorption: `max u (max u v) = max u v`. -/
theorem absorb : inst [.param 3, .max (.param 3) (.param 4)] (.max (.param 0) (.param 1)) =
    .max (.param 3) (.param 4) := by decide

/-- Same base at two offsets: `max (u+1) u = u+1`. -/
theorem offsets : inst [.param 5] (.max (.succ (.param 0)) (.param 0)) = .succ (.param 5) := by
  decide

/-- Different bases stay a `max`. -/
theorem distinct_bases : inst [.param 5, .param 6] (.max (.param 0) (.param 1)) =
    .max (.param 5) (.param 6) := by decide

/-- `imax u 0 = 0`. -/
theorem imax_zero_right : inst [.param 2, .zero] (.imax (.param 0) (.param 1)) = .zero := by
  decide

/-- `imax 1 u = u`. -/
theorem imax_one_left : inst [.succ .zero, .param 9] (.imax (.param 0) (.param 1)) = .param 9 := by
  decide

/-- `imax u v` with `v` never zero is `max u v`, then simplified as `mk_max`. -/
theorem imax_never_zero : inst [.zero, .succ .zero] (.imax (.param 0) (.param 1)) = .succ .zero := by
  decide

/-- `imax u v` with neither rule applicable stays an `imax`. -/
theorem imax_stays : inst [.param 2, .param 3] (.imax (.param 0) (.param 1)) =
    .imax (.param 2) (.param 3) := by decide

/-- `succ` is rebuilt without simplification. -/
theorem succ_rebuilt : inst [.max .zero .zero] (.succ (.param 0)) = .succ (.max .zero .zero) := by
  decide

/-- The Cedar shape at the term level: the field type `List.{max u v} α` instantiated at `0 0`. -/
theorem list_field :
    (Expr.const `List [.max (.param 0) (.param 1)]).instLK [.zero, .zero] =
      .const `List [.zero] := by decide

/-- Negative: the structural instantiation of the same term. -/
theorem list_field_structural :
    (Expr.const `List [.max (.param 0) (.param 1)]).instL [.zero, .zero] =
      .const `List [.max .zero .zero] := by decide

/-- The two agree up to levels, as `instLK_eqUpToLevels` states in general. -/
theorem list_field_equiv :
    EqUpToLevels ((Expr.const `List [.max (.param 0) (.param 1)]).instLK [.zero, .zero])
      ((Expr.const `List [.max (.param 0) (.param 1)]).instL [.zero, .zero]) :=
  Expr.instLK_eqUpToLevels _ _

end Mettapedia.Languages.Lean.Spec.KernelLevel.Controls

#print axioms Mettapedia.Languages.Lean.Spec.KernelLevel.inst_equiv
#print axioms Mettapedia.Languages.Lean.Spec.KernelLevel.mkMax_equiv
#print axioms Mettapedia.Languages.Lean.Spec.KernelLevel.mkIMax_equiv
#print axioms Mettapedia.Languages.Lean.Spec.Expr.instLK_eqUpToLevels
#print axioms Mettapedia.Languages.Lean.Spec.KernelLevel.Controls.map_field_level
#print axioms Mettapedia.Languages.Lean.Spec.KernelLevel.Controls.unchanged_max_not_simplified
#print axioms Mettapedia.Languages.Lean.Spec.KernelLevel.Controls.list_field
