module

meta import MeTTailCore.Tools.EnumIndex
meta import MeTTailCore.Tools.ReprMatchers
public import MeTTailCore.ArtifactText

public section

namespace MeTTailCore.MeTTaIL.TransitionPlan

open MeTTailCore.ArtifactText (jsonStr jsonNat jsonOptStr)

inductive TransitionContract where
  | deterministicReduction
  | memoizationSafe
  | specializationSafe
  | coreGroundEvalSafe
  | orderSensitive
  | nondeterministic
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.TransitionPlan.TransitionContract
derive_enum_index _root_.MeTTailCore.MeTTaIL.TransitionPlan.TransitionContract
deriving instance @[expose] BEq for _root_.MeTTailCore.MeTTaIL.TransitionPlan.TransitionContract

structure TransitionSemanticKey where
  sourceInstrClass : String
  transitionKind : String
  guardFamily : String
  effectKind : String
  dialectExt : Option String := none
  contracts : List TransitionContract := []
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.TransitionPlan.TransitionSemanticKey
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.TransitionPlan.TransitionSemanticKey

structure TransitionPlanEntry where
  logicalTransitionId : String
  sourceInstr : String
  sourceLabel : String := ""
  semKey : TransitionSemanticKey
  priority : Nat
  legacyRuleId : Option String := none
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.TransitionPlan.TransitionPlanEntry
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.TransitionPlan.TransitionPlanEntry

structure TransitionPlanArtifact where
  schemaVersion : Nat := 1
  dialect : String
  transitions : List TransitionPlanEntry
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.TransitionPlan.TransitionPlanArtifact
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.TransitionPlan.TransitionPlanArtifact

@[expose] def sortListByKey {α : Type} (xs : List α) (key : α → String) : List α :=
  (xs.toArray.qsort (fun a b => key a < key b)).toList

@[expose] def renderContract : TransitionContract → String
  | .deterministicReduction => "deterministic_reduction"
  | .memoizationSafe => "memoization_safe"
  | .specializationSafe => "specialization_safe"
  | .coreGroundEvalSafe => "core_ground_eval_safe"
  | .orderSensitive => "order_sensitive"
  | .nondeterministic => "nondeterministic"

@[expose] def normalizeContracts (xs : List TransitionContract) : List TransitionContract :=
  let sorted := sortListByKey xs renderContract
  sorted.eraseDups

@[expose] def normalizeSemKey (k : TransitionSemanticKey) : TransitionSemanticKey :=
  { k with contracts := normalizeContracts k.contracts }

@[expose] def normalizeEntry (e : TransitionPlanEntry) : TransitionPlanEntry :=
  { e with
    sourceLabel := if e.sourceLabel.isEmpty then e.sourceInstr else e.sourceLabel
    semKey := normalizeSemKey e.semKey
  }

@[expose] def normalizeArtifact (a : TransitionPlanArtifact) : TransitionPlanArtifact :=
  { a with
    transitions := sortListByKey (a.transitions.map normalizeEntry)
      (fun e => s!"{e.logicalTransitionId}:{e.sourceInstr}:{e.priority}") }

@[expose] def renderSemKey (k : TransitionSemanticKey) : String :=
  "{"
    ++ "\"source_instr_class\":" ++ jsonStr k.sourceInstrClass ++ ","
    ++ "\"transition_kind\":" ++ jsonStr k.transitionKind ++ ","
    ++ "\"guard_family\":" ++ jsonStr k.guardFamily ++ ","
    ++ "\"effect_kind\":" ++ jsonStr k.effectKind ++ ","
    ++ "\"dialect_ext\":" ++ jsonOptStr k.dialectExt ++ ","
    ++ "\"contracts\":[" ++ String.intercalate "," (k.contracts.map (fun c => jsonStr (renderContract c))) ++ "]"
  ++ "}"

@[expose] def renderEntry (e : TransitionPlanEntry) : String :=
  "{"
    ++ "\"logical_transition_id\":" ++ jsonStr e.logicalTransitionId ++ ","
    ++ "\"source_instr\":" ++ jsonStr e.sourceInstr ++ ","
    ++ "\"source_label\":" ++ jsonStr e.sourceLabel ++ ","
    ++ "\"sem_key\":" ++ renderSemKey e.semKey ++ ","
    ++ "\"priority\":" ++ jsonNat e.priority ++ ","
    ++ "\"legacy_rule_id\":" ++ jsonOptStr e.legacyRuleId
  ++ "}"

@[expose] def TransitionPlanArtifact.renderJson (a : TransitionPlanArtifact) : String :=
  let norm := normalizeArtifact a
  "{"
    ++ "\"schema_version\":" ++ jsonNat norm.schemaVersion ++ ","
    ++ "\"dialect\":" ++ jsonStr norm.dialect ++ ","
    ++ "\"transitions\":[" ++ String.intercalate "," (norm.transitions.map renderEntry) ++ "]"
  ++ "}"

@[expose] def isRuleId (rule : String) : Bool :=
  if !rule.startsWith "R" then
    false
  else
    let tail := (rule.drop 1).toString
    !tail.isEmpty && tail.toList.all Char.isDigit

@[expose] def lintSemKey (tid : String) (k : TransitionSemanticKey) : List String :=
  let classErrs :=
    if k.sourceInstrClass.isEmpty then
      [s!"{tid}: sem_key.source_instr_class must be non-empty"]
    else []
  let kindErrs :=
    if k.transitionKind.isEmpty then
      [s!"{tid}: sem_key.transition_kind must be non-empty"]
    else []
  let guardErrs :=
    if k.guardFamily.isEmpty then
      [s!"{tid}: sem_key.guard_family must be non-empty"]
    else []
  let effectErrs :=
    if k.effectKind.isEmpty then
      [s!"{tid}: sem_key.effect_kind must be non-empty"]
    else []
  let contractsErrs :=
    let rendered := k.contracts.map renderContract
    if rendered.length == rendered.eraseDups.length then
      []
    else
      [s!"{tid}: sem_key.contracts contains duplicates"]
  classErrs ++ kindErrs ++ guardErrs ++ effectErrs ++ contractsErrs

@[expose] def lintEntry (e : TransitionPlanEntry) : List String :=
  let idErrs :=
    if e.logicalTransitionId.isEmpty then
      ["logical_transition_id must be non-empty"]
    else []
  let sourceErrs :=
    if e.sourceInstr.isEmpty then
      [s!"{e.logicalTransitionId}: source_instr must be non-empty"]
    else if !(e.sourceInstr.startsWith "C_") then
      [s!"{e.logicalTransitionId}: source_instr must start with C_, got: {e.sourceInstr}"]
    else []
  let legacyErrs :=
    match e.legacyRuleId with
    | some rid =>
        if isRuleId rid then [] else [s!"{e.logicalTransitionId}: invalid legacy_rule_id '{rid}'"]
    | none => []
  idErrs ++ sourceErrs ++ legacyErrs ++ lintSemKey e.logicalTransitionId e.semKey

@[expose] def TransitionPlanArtifact.lintErrors (a : TransitionPlanArtifact) : List String :=
  let norm := normalizeArtifact a
  let schemaErrs :=
    if norm.schemaVersion < 1 then
      [s!"schema_version must be >= 1, got {norm.schemaVersion}"]
    else []
  let dialectErrs :=
    if norm.dialect.isEmpty then
      ["dialect must be non-empty"]
    else []
  let transitionErrs :=
    if norm.transitions.isEmpty then
      ["transitions cannot be empty"]
    else []
  let dupIdErrs :=
    let ids := norm.transitions.map (·.logicalTransitionId)
    if ids.length == ids.eraseDups.length then
      []
    else
      ["logical_transition_id values must be unique"]
  schemaErrs ++ dialectErrs ++ transitionErrs ++ dupIdErrs
    ++ (norm.transitions.map lintEntry).foldl (· ++ ·) []

@[expose] def TransitionPlanArtifact.isLintClean (a : TransitionPlanArtifact) : Bool :=
  a.lintErrors.isEmpty

@[expose] def checksumText (text : String) : UInt64 := MeTTailCore.ArtifactText.checksumText text

@[expose] def TransitionPlanArtifact.checksum (a : TransitionPlanArtifact) : UInt64 :=
  checksumText a.renderJson

@[expose] def TransitionPlanArtifact.checksumString (a : TransitionPlanArtifact) : String :=
  toString a.checksum

@[expose] def TransitionPlanArtifact.hasContract
    (a : TransitionPlanArtifact)
    (logicalTransitionId : String)
    (contract : TransitionContract) : Bool :=
  match (normalizeArtifact a).transitions.find? (fun t => t.logicalTransitionId == logicalTransitionId) with
  | some t => t.semKey.contracts.contains contract
  | none => false

@[expose] def TransitionPlanArtifact.forSourceInstr (a : TransitionPlanArtifact) (sourceInstr : String) :
    List TransitionPlanEntry :=
  (normalizeArtifact a).transitions.filter (fun t => t.sourceInstr == sourceInstr)

@[expose] def TransitionPlanArtifact.onlyLegacyRuleIds? (a : TransitionPlanArtifact) :
    Option (List String) :=
  let rec go (xs : List TransitionPlanEntry) (acc : List String) : Option (List String) :=
    match xs with
    | [] => some (acc.reverse)
    | x :: rest => x.legacyRuleId.bind fun rid => go rest (rid :: acc)
  go (normalizeArtifact a).transitions []

/-- The scan preserves accumulated and authored order and fails on the first absent identifier. -/
theorem TransitionPlanArtifact.onlyLegacyRuleIds?.go_spec (xs : List TransitionPlanEntry) (acc : List String) :
    TransitionPlanArtifact.onlyLegacyRuleIds?.go xs acc =
      (xs.mapM TransitionPlanEntry.legacyRuleId).map (fun ids => acc.reverse ++ ids) := by
  induction xs generalizing acc with
  | nil => simp [TransitionPlanArtifact.onlyLegacyRuleIds?.go]
  | cons x xs ih =>
    cases head : x.legacyRuleId with
    | none => simp [TransitionPlanArtifact.onlyLegacyRuleIds?.go, List.mapM_cons, head]
    | some id =>
      simp only [TransitionPlanArtifact.onlyLegacyRuleIds?.go, List.mapM_cons, head]
      change TransitionPlanArtifact.onlyLegacyRuleIds?.go xs (id :: acc) = _
      rw [ih]
      cases tail : xs.mapM TransitionPlanEntry.legacyRuleId <;>
        simp [List.reverse_cons, List.append_assoc, Option.pure_def]

end MeTTailCore.MeTTaIL.TransitionPlan
