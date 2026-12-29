module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleJoin
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryPermissions

/-!
# Names absent from one independently checked component

Every active equation comes from a permitted family or from the
quotient registration. All its terms, including its type, use only
names supplied by that component. A disjoint component can therefore
translate its own heads without altering these declarations or laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NameCoverage (Active)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

variable {xs : List Command} {n : Name} {ci : ConstInfo} {df : Equation}
    {blocked : List Name} {x : Expr} (large : Bool) (good : ordered [] xs = true)
include good

theorem rule_allowed (active : (finalTheory large xs).equations df) : eqAllowed .safe df :=
  NameCoverage.equation_allowed rfl (library large good).2.1 active

variable (apart : List.Disjoint blocked ((published xs).flatMap exports))
include apart

theorem outside (typed : x.NamesIn (Active (finalTheory large xs))) : x.mentions blocked = false :=
  ConstructorSupport.outside (typed.mono fun _ active h => apart h (mentioned large good active))

theorem outside_type (hit : (finalTheory large xs).visible.lookup n = some ci) :
    ci.type.mentions blocked = false :=
  NameCoverage.type_outside rfl (library large good).2.1
    (fun _ used known => apart used (mentioned large good known)) rfl hit

theorem outside_law (active : (finalTheory large xs).equations df) :
    df.lhs.mentions blocked = false ∧ df.rhs.mentions blocked = false ∧ df.type.mentions blocked = false :=
  NameCoverage.equation_outside rfl (library large good).2.1
    (fun _ used known => apart used (mentioned large good known)) active

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
