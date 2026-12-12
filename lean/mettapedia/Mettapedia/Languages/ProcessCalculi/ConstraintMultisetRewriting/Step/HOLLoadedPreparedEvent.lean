module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionPayloadProjection
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionPayloadProjection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionDefinitions
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionDefinitions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLPreparedEventBody
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLPreparedEventBody
public import Mettapedia.Languages.HOLLight.ExactReadbackCache
import all Mettapedia.Languages.HOLLight.ExactReadbackCache
import all Mathlib.Data.Multiset.Defs
/-! # Exact interpretation of the loaded prepared-event predicate -/


@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLLoadedPreparedEvent

open Mettapedia.Logic Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight
open HOLAdmissionTypes HOLPreparedEventBody

open DefinitionReplayExtension HOLAdmissionPayloadProjection

private theorem declared_name : "tc_prepared_event" ∈ declaredNames := by decide +kernel

theorem planned_name :
    (planned.1.constants.lookup "tc_prepared_event").isSome = true := by decide +kernel

theorem constant_available :
    (List.lookup "tc_prepared_event" HOLAdmissionDefinitions.received.symbols.constants).isSome = true := by
  rw [constant_lookup declared_name]
  exact planned_name

@[irreducible] def constant : Const :=
  (List.lookup "tc_prepared_event" HOLAdmissionDefinitions.received.symbols.constants).get constant_available

def symbol : Symbol preparedEventType := .constant constant (Ty.fromHOL preparedEventType) (Ty.toHOL_fromHOL preparedEventType)
def definition : HOL.ClosedFormula Symbol := .eq (.const symbol) body

def plannedConstant : Const :=
  (planned.1.constants.lookup "tc_prepared_event").get planned_name

theorem constant_eq_planned : constant = plannedConstant := by
  unfold constant plannedConstant
  exact Option.some.inj ((Option.some_get constant_available).trans
    ((constant_lookup declared_name).trans (Option.some_get planned_name).symm))

private def plannedFormula (value : Const) : HOL.ClosedFormula Symbol :=
  .eq (.const (.constant value (Ty.fromHOL preparedEventType) (Ty.toHOL_fromHOL preparedEventType))) body

private theorem checked_payload :
    (projectedDefinition? planned "tc_prepared_event" 0 plannedFormula).isSome = true := by decide +kernel

theorem definition_readable :
    (ExactFormulaReadback.read? HOLAdmissionDefinitions.received.received.registered 19 definition).isSome = true := by
  have checked := (congrArg Option.isSome (exact_readback declared_name 0 plannedFormula)).trans checked_payload
  change (ExactFormulaReadback.read? _ 19 (plannedFormula constant)).isSome = true
  unfold constant
  exact read_of_matchDefinition checked

@[irreducible] def readDefinition : ExactFormulaReadback.ReadFact HOLAdmissionDefinitions.received.received.registered definition :=
  (ExactFormulaReadback.read? HOLAdmissionDefinitions.received.received.registered 19 definition).get definition_readable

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
theorem operational_meaning (preparation : HOL.Ty.denote.{0,w+1} model.Carrier preparationType)
    (result : HOL.Ty.denote.{0,w+1} model.Carrier resultType)
    (s t : HOL.Ty.denote.{0,w+1} model.Carrier stateType)
    (f : HOL.Ty.denote.{0,w+1} model.Carrier firingType)
    (p : HOL.Ty.denote.{0,w+1} model.Carrier witnessType) :
    model.constDen symbol preparation result s f p t = ULift.up ((preparation s f p).down ∧ t = result s f p) := by
  rw [constant_value model full equations]
  exact denote_body model full
    (HOLLoadedBooleans.meanings_of_cache model (HOLAdmissionDefinitions.earlier_equations model equations) full)
    preparation result s t f p

#print axioms definition_readable
#print axioms operational_meaning

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLLoadedPreparedEvent
