module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.DecidedStores
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NativeTypesOnTheStep.CrossPostponed

/-! The concrete cross store witnesses solvability without a principal answer. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
namespace NativeTypesOnTheStep

/-- **The cross store is not decided**: it is solvable and has no initial solution. -/
theorem cross_not_decided : ¬ Decided crossSetting.levels ContextualDependentSweep.Witnesses.crossStore := by
  rintro (⟨M, σ, initial⟩ | none)
  · exact cross_no_initial M σ initial
  · exact none ContextualDependentSweep.Witnesses.fragment_without_principal_answer.2.1

end NativeTypesOnTheStep

#print axioms NativeTypesOnTheStep.cross_not_decided

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
