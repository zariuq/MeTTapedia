import Mettapedia.Languages.MeTTa.Relay.ProjectedReadback

/-! Kernel reductions for a dependent application with a stored codomain.
The changed argument is a closed redex. The resulting identity type must
retain that argument in both positions, even though it reduces to zero. -/

set_option autoImplicit false

open Mettapedia.Languages.MeTTa.Relay
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality.Normalization.TowerNumbersModel CheckedApplication.Examples

namespace Mettapedia.Languages.MeTTa.Relay.ProjectedReadback.Controls

theorem cached_application :
    CheckedApplication.Valid (.const 0) (.app binder origin) (.id number origin origin) := by
  refine sound (level := .const 0) (budget := 48)
    (op := binder) (argument := origin) (domain := number) (codomain := dependence)
    (single_valid B (.const zero)) ?_
  decide +kernel

theorem changed_argument :
    run 48 binder exampleInput number dependence =
      some (.app binder exampleInput, .id number exampleInput exampleInput) ∧
    run 48 binder exampleInput number dependence ≠
      some (.app binder exampleInput, .id number origin origin) := by
  decide +kernel

theorem rechecked :
    run 0 binder origin number dependence = none ∧
    run 48 binder (.var 0) number dependence = none ∧
    run 48 binder origin number (.id number (.var 0) origin) = none ∧
    run 48 binder (.lamTyped number (.var 0)) number dependence = none := by
  decide +kernel

end Mettapedia.Languages.MeTTa.Relay.ProjectedReadback.Controls
