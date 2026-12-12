module

public import Mettapedia.Languages.HOLLight.ExportCodecLookup
public import Mettapedia.Languages.HOLLight.DefinitionReplayExtension
public import Mettapedia.Languages.HOLLight.ExactFormulaReadback

/-! # Exact observations of an accepted source definition -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.DefinitionReplayExtension

open Mettapedia.Languages.OpenTheory Mettapedia.Logic
open DefinitionAdapters ProofExecution Lean

def rawName (arguments : List Json) : Option String :=
  arguments[1]?.bind ExportCodec.string?

def rawBody (arguments : List Json) : Option Json :=
  arguments[0]?.bind ExportCodec.definitionBody?

def definitionBodyFromRecord? (json : Json) : Option Json := do
  let arguments ← (ExportCodec.field? json "arguments").bind ExportCodec.array?
  rawBody arguments

def definitionSource? (symbols : ExportCodec.Symbols) (json : Json) : Option SourceTerm :=
  (definitionBodyFromRecord? json).bind (ExportCodec.sourceTerm? symbols)

private theorem prepared_constant_payload {before : ExportCodec.State}
    {id : Nat} {arguments : List Json} {claim : Json} {packet : ExportCodec.Prepared}
    (accepted : ExportCodec.constant? before id arguments claim = some packet) :
    ∃ name body instances intrinsic,
      rawName arguments = some name ∧
      (rawBody arguments).bind (ExportCodec.sourceTerm? before.symbols) = some body ∧
      packet.event.command = .constant (before.sourceOrigin, id) (.global name) body instances ∧
      checkConstantDefinition (.global name) body = some intrinsic ∧
      packet.symbols.constants = (name, intrinsic.constant) :: before.symbols.constants ∧
      packet.symbols.operators = before.symbols.operators := by
  unfold ExportCodec.constant? at accepted
  simp only [bind, Option.bind] at accepted
  repeat' first | contradiction | ((try dsimp only at accepted); split at accepted)
  all_goals
    cases Option.some.inj accepted
    refine ⟨_, _, _, _, ?_, ?_, rfl, ?_, rfl, rfl⟩
    · simp only [rawName, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind]
      assumption
    · simp_all [rawBody]
    · exact (admitConstantInTheory_result (by assumption)).2.2.2.2.1

/-- The raw decoded source, exact proof payload, and its original cache
slot are all observations of the same accepted registration. -/
theorem received_constant_payload {before after : ExportCodec.State} {json : Json}
    (tag : (ExportCodec.field? json "rule").bind ExportCodec.string? = some "DEFINITION")
    (accepted : ExportCodec.receive? emptyAxiomPolicy before json = some after) :
    ∃ name body intrinsic,
      (do
        let arguments ← (ExportCodec.field? json "arguments").bind ExportCodec.array?
        rawName arguments) = some name ∧
      definitionSource? before.symbols json = some body ∧
      checkConstantDefinition (.global name) body = some intrinsic ∧
      after.symbols.constants = (name, intrinsic.constant) :: before.symbols.constants ∧
      after.symbols.operators = before.symbols.operators ∧
      after.received.registered.cache.toList =
        before.received.registered.cache.toList ++ [intrinsic.definitionTheorem] := by
  unfold ExportCodec.receive? at accepted
  cases prepared : ExportCodec.prepare? emptyAxiomPolicy before json with
  | none => simp [prepared] at accepted
  | some packet =>
      simp only [prepared, bind, Option.bind] at accepted
      cases replayed : ExportReplay.apply emptyAxiomPolicy before.received packet.event with
      | none => simp [replayed] at accepted
      | some state =>
          have equal := Option.some.inj (by simpa [replayed] using accepted)
          subst after
          cases ruleField : ExportCodec.field? json "rule" with
          | none => simp [ruleField] at tag
          | some rawRule =>
              have decodedRule : ExportCodec.string? rawRule = some "DEFINITION" := by
                simpa only [ruleField, Option.bind] using tag
              unfold ExportCodec.prepare? at prepared
              simp only [ruleField, decodedRule, bind, Option.bind] at prepared
              repeat' first | contradiction | ((try dsimp only at prepared); split at prepared)
              all_goals
                obtain ⟨name, body, _, intrinsic, named, decoded, command, intrinsicCheck,
                   constants, operators⟩ := prepared_constant_payload prepared
                have registered := (ExportReplay.apply_checked emptyAxiomPolicy replayed).1
                rw [command] at registered
                obtain ⟨result, admitted, _, cache⟩ := DefinitionReplayModels.constant_step registered
                have output : result.output = intrinsic := Option.some.inj
                  ((admitConstantInTheory_result admitted).2.2.2.2.1.symm.trans intrinsicCheck)
                rw [output] at cache
                exact ⟨name, body, intrinsic, by simp_all,
                  by simp_all [definitionSource?, definitionBodyFromRecord?],
                  intrinsicCheck, constants, operators, cache⟩

theorem reference_cons_accepted {before after : ExportCodec.State}
    {input : Json} {rest : List Json}
    (accepted : SourceProfile.referenceDefinitions? before (input :: rest) = some after) :
    (ExportCodec.field? input "rule").bind ExportCodec.string? = some "DEFINITION" ∧
      ∃ middle, ExportCodec.receive? emptyAxiomPolicy before input = some middle ∧
        SourceProfile.referenceDefinitions? middle rest = some after := by
  unfold SourceProfile.referenceDefinitions? at accepted
  split at accepted
  · contradiction
  · rename_i tagged
    refine ⟨not_not.mp tagged, ?_⟩
    cases head : ExportCodec.receive? emptyAxiomPolicy before input with
    | none => simp [head] at accepted
    | some middle =>
        exact ⟨middle, rfl, by simpa only [head, bind, Option.bind] using accepted⟩

theorem reference_cache_size {before after : ExportCodec.State} {inputs : List Json}
    (accepted : SourceProfile.referenceDefinitions? before inputs = some after) :
    after.received.registered.cache.size = before.received.registered.cache.size + inputs.length := by
  induction inputs generalizing before with
  | nil => cases Option.some.inj accepted; simp
  | cons input rest ih =>
      obtain ⟨tag, middle, head, tail⟩ := reference_cons_accepted accepted
      obtain ⟨_, _, _, _, _, _, _, _, appended⟩ := received_constant_payload tag head
      have size := congrArg List.length appended
      rw [ih tail]
      simp at size
      simp only [List.length_cons]
      omega


/-- The spelling of a declaration is read from the actual source record. -/
def declarationName? (json : Lean.Json) : Option String := do
  let arguments ← (ExportCodec.field? json "arguments").bind ExportCodec.array?
  let name ← arguments[1]?
  ExportCodec.string? name

/-- Definition-only histories preserve type operators and the bindings of
constant names untouched by the source records. -/
theorem symbol_observations_kept {before after : ExportCodec.State} {inputs : List Lean.Json}
    (accepted : SourceProfile.referenceDefinitions? before inputs = some after)
    : after.symbols.operators = before.symbols.operators ∧
      ∀ key, (∀ input ∈ inputs, declarationName? input ≠ some key) →
        after.symbols.constants.lookup key = before.symbols.constants.lookup key := by
  induction inputs generalizing before with
  | nil =>
      cases Option.some.inj accepted
      exact ⟨rfl, fun _ _ => rfl⟩
  | cons input inputs ih =>
      obtain ⟨tag, middle, head, tail⟩ := reference_cons_accepted accepted
      obtain ⟨name, _, result, rawName, _, _, symbols, operators, _⟩ :=
        received_constant_payload tag head
      have present : declarationName? input = some name := rawName
      obtain ⟨operatorsLater, lookupLater⟩ := ih tail
      refine ⟨operatorsLater.trans operators, ?_⟩
      intro key other
      have distinct : key ≠ name := fun equal =>
        other input List.mem_cons_self (equal.symm ▸ present)
      rw [lookupLater key (fun row member => other row (List.mem_cons_of_mem _ member)), symbols]
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr distinct]

theorem lookup_constant_kept {before after : ExportCodec.State} {inputs : List Lean.Json}
    (accepted : SourceProfile.referenceDefinitions? before inputs = some after)
    (key : String) (other : ∀ input ∈ inputs, declarationName? input ≠ some key) :
    after.symbols.constants.lookup key = before.symbols.constants.lookup key :=
  (symbol_observations_kept accepted).2 key other

end Mettapedia.Languages.HOLLight.DefinitionReplayExtension

namespace Mettapedia.Languages.HOLLight.ExactFormulaReadback

open Mettapedia.Languages.OpenTheory Mettapedia.Logic
open ProofExecution

/-- The projected readback tests the requested formula at the exact slot. -/
theorem read_fact_projection (state : Registered.State)
    (index : Nat) (formula : HOL.ClosedFormula Symbol) :
    (read? state index formula).map ReadFact.fact =
      (state.cache[index]?).filter (matchesB · formula) := by
  unfold read?
  split
  · rename_i absent
    simp [absent]
  · rename_i fact present
    simp only [present, Option.filter_some]
    split <;> simp_all

end Mettapedia.Languages.HOLLight.ExactFormulaReadback

namespace Mettapedia.Languages.HOLLight.DefinitionReplayExtension

open Mettapedia.Languages.OpenTheory Mettapedia.Logic
open ExportCodec ExactFormulaReadback Lean

def definitionReads (record : Json) : List LookupKey :=
  ((definitionBodyFromRecord? record).map lookupKeys).getD []

theorem definitionSource_agreement (left right : Symbols) (record : Json)
    (agree : ∀ key ∈ definitionReads record, left.lookupAgrees right key) :
    definitionSource? left record = definitionSource? right record := by
  unfold definitionSource?
  cases found : definitionBodyFromRecord? record with
  | none => rfl
  | some body =>
      simp only [definitionReads, found, Option.map_some, Option.getD_some] at agree
      simp only [Option.bind_some, sourceTerm?, decodeValue_lookup_agreement left right body agree]


/-- Match a declared constant and return its exact hypothesis-free cache entry. -/
def matchDefinition? (state : ExportCodec.State) (key : String) (index : Nat)
    (formula : Const → HOL.ClosedFormula Symbol) : Option Theorem :=
  (state.symbols.constants.lookup key).bind fun constant =>
    (read? state.received.registered index (formula constant)).map ReadFact.fact

theorem named_of_matchDefinition {state : ExportCodec.State} {key : String} {index : Nat}
    {formula : Const → HOL.ClosedFormula Symbol}
    (found : (matchDefinition? state key index formula).isSome = true) :
    (state.symbols.constants.lookup key).isSome = true := by
  cases named : state.symbols.constants.lookup key with
  | none => simp [matchDefinition?, named] at found
  | some constant => rfl

theorem read_of_matchDefinition {state : ExportCodec.State} {key : String} {index : Nat}
    {formula : Const → HOL.ClosedFormula Symbol}
    (found : (matchDefinition? state key index formula).isSome = true) :
    (read? state.received.registered index
      (formula ((state.symbols.constants.lookup key).get (named_of_matchDefinition found)))).isSome = true := by
  have observed := congrArg
    (fun named : Option Const => (named.bind (fun constant =>
      (read? state.received.registered index (formula constant)).map ReadFact.fact)).isSome)
    (Option.some_get (named_of_matchDefinition found))
  simpa only [Option.bind_some, Option.isSome_map] using observed.trans found


abbrev DefinitionPayload := String × ConstantDefinitionResult

def definitionPayload? (symbols : Symbols) (record : Json) : Option DefinitionPayload := do
  if (field? record "rule").bind string? ≠ some "DEFINITION" then none else
    let name ← declarationName? record
    let body ← definitionSource? symbols record
    let result ← checkConstantDefinition (.global name) body
    pure (name, result)

def Symbols.bindDefinition (symbols : Symbols) (payload : DefinitionPayload) : Symbols :=
  { symbols with constants := (payload.1, payload.2.constant) :: symbols.constants }

/-- Project the defining payloads and symbol bindings in source order. -/
def definitionPayloads? : Symbols → List Json → Option (Symbols × List DefinitionPayload)
  | symbols, [] => some (symbols, [])
  | symbols, record :: rest => do
      let payload ← definitionPayload? symbols record
      let (final, remaining) ← definitionPayloads? (Symbols.bindDefinition symbols payload) rest
      pure (final, payload :: remaining)

private theorem payload_binding_agrees {before after compact : Symbols} {keys : List LookupKey}
    (agree : ∀ key ∈ keys, before.lookupAgrees compact key)
    (payload : DefinitionPayload)
    (operators : after.operators = before.operators)
    (constants : after.constants = (payload.1, payload.2.constant) :: before.constants) :
    ∀ key ∈ keys, after.lookupAgrees (Symbols.bindDefinition compact payload) key := by
  intro key member
  have earlier := agree key member
  cases key with
  | operator name =>
      simpa only [Symbols.lookupAgrees, operators, Symbols.bindDefinition] using earlier
  | constant name =>
      simp only [Symbols.lookupAgrees] at earlier
      simp only [Symbols.lookupAgrees, constants, Symbols.bindDefinition, List.lookup_cons, earlier]

/-- A registered replay supplies admission. Its observable payloads can be
computed from the symbol bindings used by the source definitions. -/
theorem reference_payloads {before after : ExportCodec.State} {inputs : List Json}
    (accepted : SourceProfile.referenceDefinitions? before inputs = some after)
    {compact : Symbols} {keys : List LookupKey}
    (agree : ∀ key ∈ keys, before.symbols.lookupAgrees compact key)
    (coverage : ∀ input ∈ inputs, ∀ key ∈ definitionReads input, key ∈ keys) :
    ∃ final payloads, definitionPayloads? compact inputs = some (final, payloads) ∧
      (∀ key ∈ keys, after.symbols.lookupAgrees final key) ∧
      after.received.registered.cache.toList =
        before.received.registered.cache.toList ++ payloads.map (·.2.definitionTheorem) := by
  induction inputs generalizing before compact with
  | nil =>
      cases Option.some.inj accepted
      exact ⟨compact, [], rfl, agree, by simp⟩
  | cons record rest ih =>
      obtain ⟨tag, middle, received, tail⟩ := reference_cons_accepted accepted
      obtain ⟨name, body, result, rawName, decoded, intrinsic, constants, operators, cache⟩ :=
        received_constant_payload tag received
      have named : declarationName? record = some name := rawName
      have localBody : definitionSource? compact record = some body :=
        (definitionSource_agreement before.symbols compact record
          (fun key member => agree key (coverage record List.mem_cons_self key member))).symm.trans decoded
      have first : definitionPayload? compact record = some (name, result) := by
        simp [definitionPayload?, tag, named, localBody, intrinsic]
      obtain ⟨final, payloads, planned, agreement, laterCache⟩ := ih tail
        (payload_binding_agrees agree (name, result) operators constants)
        (fun record atTail => coverage record (List.mem_cons_of_mem _ atTail))
      refine ⟨final, (name, result) :: payloads, ?_, agreement, ?_⟩
      · simp [definitionPayloads?, first, planned]
      · rw [laterCache, cache]
        simp [List.append_assoc]

/-- Read a projected payload at the ordinal supplied by the original input. -/
def projectedDefinition? (plan : Symbols × List DefinitionPayload)
    (key : String) (ordinal : Nat) (formula : Const → HOL.ClosedFormula Symbol) : Option Theorem :=
  (plan.1.constants.lookup key).bind (fun constant =>
    ((plan.2[ordinal]?).map (·.2.definitionTheorem)).filter (matchesB · (formula constant)))

theorem matchDefinition_eq_projected {before after : ExportCodec.State}
    {plan : Symbols × List DefinitionPayload} {key : String}
    (binding : after.symbols.lookupAgrees plan.1 (.constant key))
    (cache : after.received.registered.cache.toList =
      before.received.registered.cache.toList ++ plan.2.map (·.2.definitionTheorem))
    (ordinal : Nat) (formula : Const → HOL.ClosedFormula Symbol) :
    matchDefinition? after key (before.received.registered.cache.size + ordinal) formula =
      projectedDefinition? plan key ordinal formula := by
  have boundary : before.received.registered.cache.toList.length ≤
      before.received.registered.cache.size + ordinal := by simp
  have entry : after.received.registered.cache[before.received.registered.cache.size + ordinal]? =
      (plan.2[ordinal]?).map (·.2.definitionTheorem) := by
    rw [← Array.getElem?_toList, cache, List.getElem?_append_right boundary, List.getElem?_map]
    simp
  simp only [matchDefinition?, projectedDefinition?, show after.symbols.constants.lookup key =
    plan.1.constants.lookup key from binding, read_fact_projection, entry]


#print axioms reference_payloads
#print axioms matchDefinition_eq_projected

end Mettapedia.Languages.HOLLight.DefinitionReplayExtension
