module

meta import MeTTailCore.Tools.EnumIndex
meta import MeTTailCore.Tools.ReprMatchers
public import MeTTailCore.ArtifactText

public section

namespace MeTTailCore.MeTTaIL.TransitionSpec

open MeTTailCore.ArtifactText (jsonStr jsonNat jsonOptStr)

inductive TransitionContract where
  | deterministicReduction
  | memoizationSafe
  | specializationSafe
  | coreGroundEvalSafe
  | orderSensitive
  | nondeterministic
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionContract
derive_enum_index _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionContract
deriving instance @[expose] BEq for _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionContract

@[expose] def renderContract : TransitionContract → String
  | .deterministicReduction => "deterministic_reduction"
  | .memoizationSafe => "memoization_safe"
  | .specializationSafe => "specialization_safe"
  | .coreGroundEvalSafe => "core_ground_eval_safe"
  | .orderSensitive => "order_sensitive"
  | .nondeterministic => "nondeterministic"

structure TransitionSemanticKey where
  sourceInstrClass : String
  transitionKind : String
  guardFamily : String
  effectKind : String
  dialectExt : Option String := none
  contracts : List TransitionContract := []
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionSemanticKey
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionSemanticKey

structure TransitionRule where
  logicalTransitionId : String
  sourceInstr : String
  sourceLabel : String := ""
  ruleId : String
  semKey : TransitionSemanticKey
  priority : Nat
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionRule
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionRule

structure TransitionSource where
  sourceInstr : String
  sourceLabel : String := ""
  orderedRules : List String
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionSource
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionSource

structure TransitionSpecArtifact where
  schemaVersion : Nat := 2
  dialect : String
  sources : List TransitionSource
  rules : List TransitionRule
derive_repr_matchers _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionSpecArtifact
deriving instance @[expose] DecidableEq, @[expose] BEq for _root_.MeTTailCore.MeTTaIL.TransitionSpec.TransitionSpecArtifact

@[expose] def sortListByKey {α : Type} (xs : List α) (key : α → String) : List α :=
  (xs.toArray.qsort (fun a b => key a < key b)).toList

@[expose] def normalizeSource (s : TransitionSource) : TransitionSource :=
  { s with
    sourceLabel := if s.sourceLabel.isEmpty then s.sourceInstr else s.sourceLabel }

@[expose] def normalizeContracts (xs : List TransitionContract) : List TransitionContract :=
  let sorted := sortListByKey xs renderContract
  sorted.eraseDups

@[expose] def normalizeSemKey (k : TransitionSemanticKey) : TransitionSemanticKey :=
  { k with contracts := normalizeContracts k.contracts }

@[expose] def normalizeRule (r : TransitionRule) : TransitionRule :=
  { r with
    sourceLabel := if r.sourceLabel.isEmpty then r.sourceInstr else r.sourceLabel
    semKey := normalizeSemKey r.semKey }

@[expose] def normalizeArtifact (a : TransitionSpecArtifact) : TransitionSpecArtifact :=
  { a with
    sources := sortListByKey (a.sources.map normalizeSource)
      (fun s => s.sourceInstr)
    rules := sortListByKey (a.rules.map normalizeRule)
      (fun r => s!"{r.sourceInstr}:{r.priority}:{r.ruleId}:{r.logicalTransitionId}") }

@[expose] def renderSource (s : TransitionSource) : String :=
  "{"
    ++ "\"source_instr\":" ++ jsonStr s.sourceInstr ++ ","
    ++ "\"source_label\":" ++ jsonStr s.sourceLabel ++ ","
    ++ "\"ordered_rules\":[" ++ String.intercalate "," (s.orderedRules.map jsonStr) ++ "]"
  ++ "}"

@[expose] def renderSemKey (k : TransitionSemanticKey) : String :=
  "{"
    ++ "\"source_instr_class\":" ++ jsonStr k.sourceInstrClass ++ ","
    ++ "\"transition_kind\":" ++ jsonStr k.transitionKind ++ ","
    ++ "\"guard_family\":" ++ jsonStr k.guardFamily ++ ","
    ++ "\"effect_kind\":" ++ jsonStr k.effectKind ++ ","
    ++ "\"dialect_ext\":" ++ jsonOptStr k.dialectExt ++ ","
    ++ "\"contracts\":[" ++ String.intercalate "," (k.contracts.map (fun c => jsonStr (renderContract c))) ++ "]"
  ++ "}"

@[expose] def renderRule (r : TransitionRule) : String :=
  "{"
    ++ "\"logical_transition_id\":" ++ jsonStr r.logicalTransitionId ++ ","
    ++ "\"source_instr\":" ++ jsonStr r.sourceInstr ++ ","
    ++ "\"source_label\":" ++ jsonStr r.sourceLabel ++ ","
    ++ "\"rule_id\":" ++ jsonStr r.ruleId ++ ","
    ++ "\"sem_key\":" ++ renderSemKey r.semKey ++ ","
    ++ "\"priority\":" ++ jsonNat r.priority
  ++ "}"

@[expose] def TransitionSpecArtifact.renderJson (a : TransitionSpecArtifact) : String :=
  let norm := normalizeArtifact a
  "{"
    ++ "\"schema_version\":" ++ jsonNat norm.schemaVersion ++ ","
    ++ "\"dialect\":" ++ jsonStr norm.dialect ++ ","
    ++ "\"sources\":[" ++ String.intercalate "," (norm.sources.map renderSource) ++ "],"
    ++ "\"rules\":[" ++ String.intercalate "," (norm.rules.map renderRule) ++ "]"
  ++ "}"

@[expose] def isRuleId (rule : String) : Bool :=
  if !rule.startsWith "R" then
    false
  else
    let tail := (rule.drop 1).toString
    !tail.isEmpty && tail.toList.all Char.isDigit

@[expose] def lintSource (s : TransitionSource) : List String :=
  let sourceErrs :=
    if s.sourceInstr.isEmpty then
      ["source_instr must be non-empty"]
    else if !(s.sourceInstr.startsWith "C_") then
      [s!"source_instr must start with C_, got: {s.sourceInstr}"]
    else
      []
  let orderErrs :=
    if s.orderedRules.isEmpty then
      [s!"{s.sourceInstr}: ordered_rules cannot be empty"]
    else
      []
  let badRuleErrs := s.orderedRules.filterMap fun r =>
    if isRuleId r then none else some s!"{s.sourceInstr}: invalid rule id '{r}'"
  let dupRuleErrs :=
    if s.orderedRules.length == s.orderedRules.eraseDups.length then
      []
    else
      [s!"{s.sourceInstr}: ordered_rules contains duplicates"]
  sourceErrs ++ orderErrs ++ badRuleErrs ++ dupRuleErrs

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
    if k.contracts.isEmpty then
      [s!"{tid}: sem_key.contracts cannot be empty"]
    else
      let rendered := k.contracts.map renderContract
      if rendered.length == rendered.eraseDups.length then
        []
      else
        [s!"{tid}: sem_key.contracts contains duplicates"]
  classErrs ++ kindErrs ++ guardErrs ++ effectErrs ++ contractsErrs

@[expose] def lintRule (r : TransitionRule) : List String :=
  let idErrs :=
    if r.logicalTransitionId.isEmpty then
      ["logical_transition_id must be non-empty"]
    else []
  let sourceErrs :=
    if r.sourceInstr.isEmpty then
      [s!"{r.logicalTransitionId}: source_instr must be non-empty"]
    else if !(r.sourceInstr.startsWith "C_") then
      [s!"{r.logicalTransitionId}: source_instr must start with C_, got: {r.sourceInstr}"]
    else []
  let ruleErrs :=
    if isRuleId r.ruleId then
      []
    else
      [s!"{r.logicalTransitionId}: invalid rule_id '{r.ruleId}'"]
  idErrs ++ sourceErrs ++ ruleErrs ++ lintSemKey r.logicalTransitionId r.semKey

@[expose] def TransitionSpecArtifact.lintErrors (a : TransitionSpecArtifact) : List String :=
  let norm := normalizeArtifact a
  let schemaErrs :=
    if norm.schemaVersion < 2 then
      [s!"schema_version must be >= 2, got {norm.schemaVersion}"]
    else []
  let dialectErrs :=
    if norm.dialect.isEmpty then
      ["dialect must be non-empty"]
    else []
  let dupSourceErrs :=
    let ids := norm.sources.map (·.sourceInstr)
    if ids.length == ids.eraseDups.length then
      []
    else
      ["source_instr values must be unique"]
  let dupTransitionErrs :=
    let ids := norm.rules.map (·.logicalTransitionId)
    if ids.length == ids.eraseDups.length then
      []
    else
      ["logical_transition_id values must be unique"]
  let coverageErrs :=
    let ruleIds := norm.rules.map (·.ruleId)
    norm.sources.foldl (fun acc src =>
      let miss := src.orderedRules.filter (fun rid => !ruleIds.contains rid)
      if miss.isEmpty then acc
      else acc ++ [s!"{src.sourceInstr}: ordered_rules missing semantic rule entries: {String.intercalate ", " miss}"]) []
  schemaErrs ++ dialectErrs ++ dupSourceErrs ++ dupTransitionErrs ++ coverageErrs
    ++ (norm.sources.map lintSource).foldl (· ++ ·) []
    ++ (norm.rules.map lintRule).foldl (· ++ ·) []

@[expose] def TransitionSpecArtifact.isLintClean (a : TransitionSpecArtifact) : Bool :=
  a.lintErrors.isEmpty

@[expose] def checksumText (text : String) : UInt64 := MeTTailCore.ArtifactText.checksumText text

@[expose] def TransitionSpecArtifact.checksum (a : TransitionSpecArtifact) : UInt64 :=
  checksumText a.renderJson

@[expose] def TransitionSpecArtifact.checksumString (a : TransitionSpecArtifact) : String :=
  toString a.checksum

end MeTTailCore.MeTTaIL.TransitionSpec
