module

public import Mettapedia.GSLT.LanguageDef.InferenceLanguageWireFormat

/-!
# Adequacy of the closed-payload inference runtime

The catalog runtime checks one property beyond the foundation-neutral
inference checker: each application in the article's arguments must
satisfy the catalog's arity policy. Undeclared nullary applications are
opaque atoms; a declared head must have exactly the declared arity.
Acceptance is equivalent to that condition and a derivation erasing to
this exact article.

Consequently, a proof whose complete argument payload is closed under the
catalog vocabulary is accepted by runtime replay exactly when it is accepted
by the validated generic definition.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.InferenceLanguageWire

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef.InferenceLanguageWire

namespace RuntimeInferenceLanguage

mutual

/-- Every rule argument satisfies the structural and open-atom policy. -/
def proofPayloadsValid (definition : RuntimeInferenceLanguage) :
    RawProof → Bool
  | .node ruleInstance children =>
      definition.fixedConstructorListsValid ruleInstance.arguments &&
        definition.proofPayloadListsValid children
termination_by proof => sizeOf proof

def proofPayloadListsValid (definition : RuntimeInferenceLanguage) :
    List RawProof → Bool
  | [] => true
  | proof :: proofs =>
      definition.proofPayloadsValid proof &&
        definition.proofPayloadListsValid proofs
termination_by proofs => sizeOf proofs

end

/-- Generic binder validity plus closed constructor vocabulary is exactly the
runtime argument profile. -/
theorem argumentsValidAt_complete (definition : RuntimeInferenceLanguage) :
    ∀ (formals : List (String × Nat)) (arguments : List Pattern),
      InferenceChecker.argumentsValidAt formals arguments = true →
      definition.fixedConstructorListsValid arguments = true →
      definition.argumentsValidAt formals arguments = true := by
  intro formals
  induction formals with
  | nil =>
      intro arguments genericValid constructorsValid
      cases arguments with
      | nil => rfl
      | cons argument arguments =>
          simp [InferenceChecker.argumentsValidAt] at genericValid
  | cons formal formals inductionHypothesis =>
      intro arguments genericValid constructorsValid
      cases arguments with
      | nil =>
          simp [InferenceChecker.argumentsValidAt] at genericValid
      | cons argument arguments =>
          simp only [InferenceChecker.argumentsValidAt, Bool.and_eq_true]
            at genericValid
          simp only [RuntimeInferenceLanguage.fixedConstructorListsValid,
            Bool.and_eq_true] at constructorsValid
          simp only [RuntimeInferenceLanguage.argumentsValidAt,
            RuntimeInferenceLanguage.argumentValidAt, Bool.and_eq_true]
          exact
            ⟨⟨genericValid.1, constructorsValid.1⟩,
              inductionHypothesis arguments genericValid.2
                constructorsValid.2⟩

/-- A generic local rule application whose payload is vocabulary-closed is
replayed identically by the stricter runtime projection. -/
theorem instantiateRule?_complete
    (definition : ValidatedCalculusLanguageDef) (ruleInstance : RuleInstance)
    (premises : List Pattern) (conclusion : Pattern)
    (genericResult :
      InferenceChecker.instantiateRule? definition ruleInstance =
        some (premises, conclusion))
    (payloadValid :
      (RuntimeInferenceLanguage.ofDefinition definition.1).fixedConstructorListsValid
        ruleInstance.arguments = true) :
    (RuntimeInferenceLanguage.ofDefinition definition.1).instantiateRule?
        ruleInstance = some (premises, conclusion) := by
  simp only [InferenceChecker.instantiateRule?] at genericResult
  cases lookup : definition.1.lookupRule? ruleInstance.ruleId with
  | none => simp [lookup] at genericResult
  | some rule =>
      rw [lookup] at genericResult
      cases genericArguments :
          InferenceChecker.argumentsValidAt
            rule.metavariables ruleInstance.arguments with
      | false => simp [genericArguments] at genericResult
      | true =>
          have runtimeArguments :
              (RuntimeInferenceLanguage.ofDefinition definition.1).argumentsValidAt
                  rule.metavariables ruleInstance.arguments = true :=
            RuntimeInferenceLanguage.argumentsValidAt_complete
              (RuntimeInferenceLanguage.ofDefinition definition.1)
              rule.metavariables ruleInstance.arguments genericArguments
              payloadValid
          simpa [RuntimeInferenceLanguage.instantiateRule?,
            RuntimeInferenceLanguage.ofDefinition_lookupRule?, lookup,
            genericArguments, runtimeArguments] using genericResult

mutual

/-- On a vocabulary-closed article, generic acceptance is complete for the
closed-payload runtime checker. -/
theorem checkRaw_complete
    (definition : ValidatedCalculusLanguageDef) (goal : Pattern) (proof : RawProof)
    (genericAccepted :
      InferenceChecker.checkRaw definition goal proof = true)
    (payloadValid :
      (RuntimeInferenceLanguage.ofDefinition definition.1).proofPayloadsValid
        proof = true) :
    (RuntimeInferenceLanguage.ofDefinition definition.1).checkRaw
        goal proof = true := by
  cases proof with
  | node ruleInstance children =>
      simp only [InferenceChecker.checkRaw] at genericAccepted
      simp only [RuntimeInferenceLanguage.proofPayloadsValid, Bool.and_eq_true]
        at payloadValid
      cases genericResult :
          InferenceChecker.instantiateRule? definition ruleInstance with
      | none => simp [genericResult] at genericAccepted
      | some result =>
          rcases result with ⟨premises, conclusion⟩
          simp only [genericResult, Bool.and_eq_true, decide_eq_true_eq]
            at genericAccepted
          have runtimeResult := RuntimeInferenceLanguage.instantiateRule?_complete
            definition ruleInstance premises conclusion genericResult
              payloadValid.1
          simp only [RuntimeInferenceLanguage.checkRaw, runtimeResult,
            Bool.and_eq_true, decide_eq_true_eq]
          exact
            ⟨genericAccepted.1,
              RuntimeInferenceLanguage.checkRawChildren_complete definition
                premises children genericAccepted.2 payloadValid.2⟩
termination_by sizeOf proof

theorem checkRawChildren_complete
    (definition : ValidatedCalculusLanguageDef) (premises : List Pattern)
    (proofs : List RawProof)
    (genericAccepted :
      InferenceChecker.checkRawChildren definition premises proofs = true)
    (payloadValid :
      (RuntimeInferenceLanguage.ofDefinition definition.1).proofPayloadListsValid
        proofs = true) :
    (RuntimeInferenceLanguage.ofDefinition definition.1).checkRawChildren
        premises proofs = true := by
  cases premises with
  | nil =>
      cases proofs with
      | nil => simp [RuntimeInferenceLanguage.checkRawChildren]
      | cons proof proofs =>
          simp [InferenceChecker.checkRawChildren] at genericAccepted
  | cons premise premises =>
      cases proofs with
      | nil =>
          simp [InferenceChecker.checkRawChildren] at genericAccepted
      | cons proof proofs =>
          simp only [InferenceChecker.checkRawChildren, Bool.and_eq_true]
            at genericAccepted
          simp only [RuntimeInferenceLanguage.proofPayloadListsValid,
            Bool.and_eq_true] at payloadValid
          simp only [RuntimeInferenceLanguage.checkRawChildren, Bool.and_eq_true]
          exact
            ⟨RuntimeInferenceLanguage.checkRaw_complete definition premise proof
                genericAccepted.1 payloadValid.1,
              RuntimeInferenceLanguage.checkRawChildren_complete definition
                premises proofs genericAccepted.2 payloadValid.2⟩
termination_by sizeOf proofs

end


theorem arguments_closed (d : RuntimeInferenceLanguage)
    {formals : List (String × Nat)} {arguments : List Pattern}
    (ok : d.argumentsValidAt formals arguments = true) :
    d.fixedConstructorListsValid arguments = true := by
  induction formals generalizing arguments with
  | nil => cases arguments <;> simp_all [argumentsValidAt, fixedConstructorListsValid]
  | cons h formals ih =>
    cases arguments with
    | nil => rw [fixedConstructorListsValid]
    | cons x xs =>
      simp only [argumentsValidAt, argumentValidAt, Bool.and_eq_true] at ok
      rw [fixedConstructorListsValid, Bool.and_eq_true]
      exact ⟨ok.1.2, ih ok.2⟩

theorem instance_closed (d : RuntimeInferenceLanguage)
    {inst : RuleInstance} {premises : List Pattern} {conclusion : Pattern}
    (ok : d.instantiateRule? inst = some (premises, conclusion)) :
    d.fixedConstructorListsValid inst.arguments = true := by
  unfold instantiateRule? at ok
  split at ok
  · contradiction
  · split at ok
    · exact arguments_closed _ ‹_›
    · contradiction

mutual

/-- Acceptance supplies payload validity, including off the root. -/
theorem checkRaw_closed (d : RuntimeInferenceLanguage) (goal : Pattern) (p : RawProof)
    (ok : d.checkRaw goal p = true) : d.proofPayloadsValid p = true := by
  cases p with
  | node inst children =>
    rw [checkRaw] at ok
    cases hit : d.instantiateRule? inst with
    | none => simp [hit] at ok
    | some result =>
      obtain ⟨premises, conclusion⟩ := result
      simp only [hit, Bool.and_eq_true] at ok
      rw [proofPayloadsValid, Bool.and_eq_true]
      exact ⟨d.instance_closed hit, d.checkRawChildren_closed premises children ok.2⟩
termination_by sizeOf p

theorem checkRawChildren_closed (d : RuntimeInferenceLanguage)
    (goals : List Pattern) (ps : List RawProof)
    (ok : d.checkRawChildren goals ps = true) : d.proofPayloadListsValid ps = true := by
  cases ps with
  | nil => rw [proofPayloadListsValid]
  | cons p ps =>
    cases goals with
    | nil => simp [checkRawChildren] at ok
    | cons g gs =>
      rw [checkRawChildren, Bool.and_eq_true] at ok
      rw [proofPayloadListsValid, Bool.and_eq_true]
      exact ⟨d.checkRaw_closed g p ok.1, d.checkRawChildren_closed gs ps ok.2⟩
termination_by sizeOf ps

end

theorem checkRaw_iff (d : ValidatedCalculusLanguageDef) (goal : Pattern) (p : RawProof) :
    (ofDefinition d.1).checkRaw goal p = true ↔
      (ofDefinition d.1).proofPayloadsValid p = true ∧
        ∃ derivation : Derivation d goal, derivation.erase = p := by
  rw [← G2_checkRaw_iff_exists_derivation_erases_to]
  exact ⟨fun ok => ⟨checkRaw_closed _ goal p ok, checkRaw_sound d goal p ok⟩,
    fun ⟨valid, generic⟩ => checkRaw_complete d goal p generic valid⟩

/-- The closed-payload runtime and generic SemanticService replay agree exactly whenever
the article satisfies the constructor policy. -/
theorem checkRaw_iff_generic_of_payloadsValid
    (definition : ValidatedCalculusLanguageDef) (goal : Pattern) (proof : RawProof)
    (payloadValid :
      (RuntimeInferenceLanguage.ofDefinition definition.1).proofPayloadsValid
        proof = true) :
    (RuntimeInferenceLanguage.ofDefinition definition.1).checkRaw
          goal proof = true ↔
      InferenceChecker.checkRaw definition goal proof = true := by
  rw [checkRaw_iff, payloadValid, eq_self, true_and, G2_checkRaw_iff_exists_derivation_erases_to]

def payloadCanaryPresentation : RuntimeInferenceLanguage :=
  { constructors :=
      [{ head := "Declared", arity := 0 }, { head := "Unary", arity := 1 }]
    judgments := []
    rules := []
    conversion := none }

def payloadCanaryProof (constructor : String) : RawProof :=
  .node ⟨⟨"canary"⟩, [.apply constructor []]⟩ []

/-- A declared nullary atom is retained by the closed-payload profile. -/
theorem declared_payload_is_valid :
    payloadCanaryPresentation.proofPayloadsValid
      (payloadCanaryProof "Declared") = true := by
  simp [payloadCanaryPresentation, payloadCanaryProof,
    RuntimeInferenceLanguage.proofPayloadsValid,
    RuntimeInferenceLanguage.proofPayloadListsValid,
    RuntimeInferenceLanguage.fixedConstructorListsValid,
    RuntimeInferenceLanguage.fixedConstructorsValid,
    RuntimeInferenceLanguage.constructorApplicationValid]

/-- Open atom data does not enlarge the authority's structural vocabulary. -/
theorem opaque_nullary_payload_is_valid :
    payloadCanaryPresentation.proofPayloadsValid
      (payloadCanaryProof "OpaqueAtom") = true := by
  simp [payloadCanaryPresentation, payloadCanaryProof,
    RuntimeInferenceLanguage.proofPayloadsValid,
    RuntimeInferenceLanguage.proofPayloadListsValid,
    RuntimeInferenceLanguage.fixedConstructorListsValid,
    RuntimeInferenceLanguage.fixedConstructorsValid,
    RuntimeInferenceLanguage.constructorApplicationValid]

/-- A declared structural head cannot be reinterpreted as nullary atom data. -/
theorem declared_wrong_arity_payload_is_invalid :
    payloadCanaryPresentation.proofPayloadsValid
      (payloadCanaryProof "Unary") = false := by
  simp [payloadCanaryPresentation, payloadCanaryProof,
    RuntimeInferenceLanguage.proofPayloadsValid,
    RuntimeInferenceLanguage.proofPayloadListsValid,
    RuntimeInferenceLanguage.fixedConstructorListsValid,
    RuntimeInferenceLanguage.fixedConstructorsValid,
    RuntimeInferenceLanguage.constructorApplicationValid]

def payloadCanaryStructuralProof : RawProof :=
  .node ⟨⟨"canary"⟩,
    [.apply "Undeclared" [.apply "OpaqueAtom" []]]⟩ []

/-- The extra runtime premise remains substantive: an undeclared structural
constructor is rejected before rule replay. -/
theorem undeclared_structural_payload_is_invalid :
    payloadCanaryPresentation.proofPayloadsValid
      payloadCanaryStructuralProof = false := by
  simp [payloadCanaryPresentation, payloadCanaryStructuralProof,
    RuntimeInferenceLanguage.proofPayloadsValid,
    RuntimeInferenceLanguage.proofPayloadListsValid,
    RuntimeInferenceLanguage.fixedConstructorListsValid,
    RuntimeInferenceLanguage.fixedConstructorsValid,
    RuntimeInferenceLanguage.constructorApplicationValid]

end RuntimeInferenceLanguage

end Mettapedia.GSLT.LanguageDef.InferenceLanguageWire
