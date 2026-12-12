module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.DependentRunRearrangement

/-!
# The canonical helper diamond from both admitted orders

The existing helper-closing calculation gives agreement along the actual
block exchange. Retaining that conclusion exposes the provenance map needed
by execution coherence. No additional no-query or query-blindness condition
is imposed: both actual orders are the premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.DependentFull

open _root_.CategoryTheory
open Mettapedia.TypeTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization TypedContextual

variable {Head L : Type} [UniverseLevel.LevelOrder L] {rules : Rules Head}
  {levels : LevelModel rules L} {O : Type} [DecidableEq O]

theorem canonical_helper_agreement {s : State rules O} (f g : HelperFiring levels O s)
    (first : (helperStep levels O).Admits f) (second : (helperStep levels O).Admits g)
    (afterFirst : (helperStep levels O).Admits (helperResidual f first g))
    (afterSecond : (helperStep levels O).Admits (helperResidual g second f)) :
    Local.AgreeAlong (levels := levels) (exchange f.helpers g.helpers)
      ((helperStep levels O).result (helperResidual f first g) afterFirst).toLocal
      ((helperStep levels O).result (helperResidual g second f) afterSecond).toLocal :=
  helper_agrees_along_exchange f g first second afterFirst afterSecond


namespace DependentRun

theorem diamond_of_admitted_orders {state : State rules O} (first second : HelperFiring levels O state)
    (accepted : (helperStep levels O).Admits first) (accepted' : (helperStep levels O).Admits second)
    (afterFirst : (helperStep levels O).Admits (helperResidual first accepted second))
    (afterSecond : (helperStep levels O).Admits (helperResidual second accepted' first)) :
    Diamond first second accepted accepted' :=
  ⟨afterFirst, afterSecond, canonical_helper_agreement first second accepted accepted' afterFirst afterSecond⟩

end DependentRun

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.DependentFull

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.DependentFull.canonical_helper_agreement
