module

public import Mettapedia.Languages.HOLLight.DefinitionPayloadProjection
import all Mettapedia.Languages.HOLLight.DefinitionPayloadProjection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionDefinitions
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLAdmissionDefinitions
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all Mathlib.Data.Multiset.Defs
/-! # Source payloads for the received preparation and admission definitions -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLAdmissionPayloadProjection

open Mettapedia.Languages.OpenTheory Mettapedia.Logic
open Mettapedia.Languages.HOLLight
open ExportCodec DefinitionReplayExtension
open StandardTheoryInterpretation.Source

def declaredNames : List String :=
  ["tc_prepared_event", "tc_admitted_event", "tc_solution_preparation",
    "tc_guard_profile", "tc_profile_inclusion"]

def sourceSymbols : ExportCodec.Symbols :=
  ⟨SourceProfile.primitiveBasis.symbols.operators,
    [("/\\", conjunctionConstant), ("=", Const.equality), ("?", existentialConstant),
      ("!", universalConstant), ("==>", implicationConstant)]⟩

private def observedKeys : List LookupKey :=
  [.operator "fun", .operator "bool", .constant "/\\", .constant "=",
    .constant "?", .constant "!", .constant "==>"] ++ declaredNames.map LookupKey.constant

private theorem declared_absent_from_seed (key : String) (declared : key ∈ declaredNames) :
    HOLSemanticDefinitions.received.symbols.constants.lookup key = sourceSymbols.constants.lookup key := by
  have checked : declaredNames.all (fun name =>
      HOLSemanticDefinitionData.records.all (fun row => decide (declarationName? row ≠ some name)) &&
      (SourceProfile.primitiveBasis.symbols.constants.lookup name).isNone &&
      (sourceSymbols.constants.lookup name).isNone) = true := by decide +kernel
  have observed := List.all_eq_true.mp checked key declared
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at observed
  have noDeclaration : ∀ row ∈ HOLSemanticDefinitionData.records, declarationName? row ≠ some key :=
    fun row member => of_decide_eq_true (List.all_eq_true.mp observed.1.1 row member)
  rw [lookup_constant_kept HOLSemanticDefinitions.received_exact key noDeclaration,
    observed.1.2, observed.2]

private theorem agreement (key : LookupKey) (member : key ∈ observedKeys) :
    HOLSemanticDefinitions.received.symbols.lookupAgrees sourceSymbols key := by
  cases key with
  | operator name =>
      exact congrArg (List.lookup name) (symbol_observations_kept HOLSemanticDefinitions.received_exact).1
  | constant name =>
      simp [observedKeys] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | key
      · exact HOLSemanticDefinitions.standard_boolean_identities.2.1
      · have checked : HOLSemanticDefinitionData.records.all
            (fun row => decide (declarationName? row ≠ some "=")) = true := by decide +kernel
        exact lookup_constant_kept HOLSemanticDefinitions.received_exact "="
          (fun row here => of_decide_eq_true (List.all_eq_true.mp checked row here))
      · exact HOLSemanticDefinitions.standard_boolean_identities.2.2.2.2.1
      · exact HOLSemanticDefinitions.standard_boolean_identities.2.2.2.1
      · exact HOLSemanticDefinitions.standard_boolean_identities.2.2.1
      · exact declared_absent_from_seed name key

private theorem coverage (row : Lean.Json) (present : row ∈ HOLAdmissionDefinitionData.records)
    (key : LookupKey) (observed : key ∈ definitionReads row) : key ∈ observedKeys := by
  have checked : HOLAdmissionDefinitionData.records.all (fun input =>
      (definitionReads input).all (fun asked =>
        observedKeys.any (fun available => decide (asked = available)))) = true := by decide +kernel
  obtain ⟨available, retained, same⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked row present) key observed)
  exact (of_decide_eq_true same : key = available).symm ▸ retained

theorem plan_available :
    (definitionPayloads? sourceSymbols HOLAdmissionDefinitionData.records).isSome = true := by
  decide +kernel

def planned : ExportCodec.Symbols × List DefinitionPayload :=
  (definitionPayloads? sourceSymbols HOLAdmissionDefinitionData.records).get plan_available

theorem plan_exact : definitionPayloads? sourceSymbols HOLAdmissionDefinitionData.records = some planned :=
  (Option.some_get plan_available).symm

private theorem supported_projection :
    (∀ key ∈ observedKeys, HOLAdmissionDefinitions.received.symbols.lookupAgrees planned.1 key) ∧
    HOLAdmissionDefinitions.received.received.registered.cache.toList =
      HOLSemanticDefinitions.received.received.registered.cache.toList ++ planned.2.map (·.2.definitionTheorem) := by
  obtain ⟨final, payloads, computed, symbols, cache⟩ :=
    reference_payloads HOLAdmissionDefinitions.received_exact agreement coverage
  have equal := Option.some.inj (computed.symm.trans plan_exact)
  rw [← equal]
  exact ⟨symbols, cache⟩

private theorem seed_size : HOLSemanticDefinitions.received.received.registered.cache.size = 19 :=
  (reference_cache_size HOLSemanticDefinitions.received_exact).trans HOLSemanticDefinitions.definition_inventory

theorem constant_lookup {name : String} (declared : name ∈ declaredNames) :
    HOLAdmissionDefinitions.received.symbols.constants.lookup name = planned.1.constants.lookup name :=
  supported_projection.1 (.constant name)
    (List.mem_append_right _ (List.mem_map.mpr ⟨name, declared, rfl⟩))

theorem exact_readback {key : String} (declared : key ∈ declaredNames)
    (ordinal : Nat) (formula : Const → HOL.ClosedFormula Symbol) :
    matchDefinition? HOLAdmissionDefinitions.received key (19 + ordinal) formula =
      projectedDefinition? planned key ordinal formula := by
  have result := matchDefinition_eq_projected (constant_lookup declared) supported_projection.2 ordinal formula
  rw [seed_size] at result
  exact result

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLAdmissionPayloadProjection

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLAdmissionPayloadProjection.exact_readback
