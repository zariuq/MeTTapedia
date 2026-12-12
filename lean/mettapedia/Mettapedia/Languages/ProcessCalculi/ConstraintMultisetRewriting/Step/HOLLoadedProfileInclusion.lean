module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionPayloadProjection
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionPayloadProjection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionDefinitions
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionDefinitions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionProfileBodies
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionProfileBodies
public import Mettapedia.Languages.HOLLight.ExactReadbackCache
import all Mettapedia.Languages.HOLLight.ExactReadbackCache
import all Mathlib.Data.Multiset.Defs
/-! # Exact interpretation of the received tc_profile_inclusion definition -/


@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLLoadedProfileInclusion

open Mettapedia.Logic Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight
open HOLAdmissionTypes HOLAdmissionProfileBodies.Inclusion

open DefinitionReplayExtension HOLAdmissionPayloadProjection

private theorem declared_name : "tc_profile_inclusion" ∈ declaredNames := by decide +kernel

private theorem planned_name :
    (planned.1.constants.lookup "tc_profile_inclusion").isSome = true := by decide +kernel

theorem constant_available :
    (List.lookup "tc_profile_inclusion" HOLAdmissionDefinitions.received.symbols.constants).isSome = true := by
  rw [constant_lookup declared_name]
  exact planned_name

@[irreducible] def constant : Const :=
  (List.lookup "tc_profile_inclusion" HOLAdmissionDefinitions.received.symbols.constants).get constant_available

def symbol : Symbol inclusionType := .constant constant (Ty.fromHOL inclusionType) (Ty.toHOL_fromHOL inclusionType)
def definition : HOL.ClosedFormula Symbol := .eq (.const symbol) body

private def plannedFormula (value : Const) : HOL.ClosedFormula Symbol :=
  .eq (.const (.constant value (Ty.fromHOL inclusionType) (Ty.toHOL_fromHOL inclusionType))) body

private theorem checked_payload :
    (projectedDefinition? planned "tc_profile_inclusion" 4 plannedFormula).isSome = true := by decide +kernel

theorem definition_readable :
    (ExactFormulaReadback.read? HOLAdmissionDefinitions.received.received.registered 23 definition).isSome = true := by
  have checked := (congrArg Option.isSome (exact_readback declared_name 4 plannedFormula)).trans checked_payload
  change (ExactFormulaReadback.read? _ 23 (plannedFormula constant)).isSome = true
  unfold constant
  exact read_of_matchDefinition checked

@[irreducible] def readDefinition : ExactFormulaReadback.ReadFact HOLAdmissionDefinitions.received.received.registered definition :=
  (ExactFormulaReadback.read? HOLAdmissionDefinitions.received.received.registered 23 definition).get definition_readable

universe w

variable (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) (full : model.FullDomains)
  (equations : ∀ fact ∈ HOLAdmissionDefinitions.received.received.registered.cache, ∀ substitution : TypeSubst,
    ∃ formula : HOL.ClosedFormula Symbol,
      TranslatesCompositionally []
        ((TermSubst.mk substitution []).applyDB fact.sequent.concl.term) .prop formula ∧ model.models formula)

include full equations in
theorem constant_value : model.constDen symbol = model.denote body (fun index => nomatch index) :=
  ExactReadbackCache.definition_value model full equations symbol body readDefinition

include full equations in
theorem operational_meaning (preparation first second : HOL.Ty.denote.{0,w+1} model.Carrier preparationType) :
    model.constDen symbol preparation first second = ULift.up (∀ s f p, (preparation s f p).down → (first s f p).down → (second s f p).down) := by
  rw [constant_value model full equations]
  exact denote_body model full
    (HOLLoadedBooleans.meanings_of_cache model (HOLAdmissionDefinitions.earlier_equations model equations) full)
    preparation first second

#print axioms definition_readable
#print axioms operational_meaning

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLLoadedProfileInclusion
