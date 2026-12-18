import Mettapedia.Languages.HOLLight.RunSourceReadback
import Mettapedia.Languages.HOLLight.ExportReceiptHistory
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLRunAdmissionJoin
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLObserverAdmission
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLPreparedWordModel
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.HOLTraceModel

/-!
# Qualification of received finite-run roots

The JSON adapter uses the registered proof receiver and the fixed source
axiom policy. Exact root readback supplies the inputs to the constructed-model
correspondence. Execution qualifies this receiver and export; it is separate
from a closed kernel reduction of the complete concrete replay and from any
native implementation refinement.
-/

open Lean Mettapedia.Logic Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight
open ProofExecution TypeFamilySemantics

private def rootIndices (state : ExportCodec.State) (path : String) (preparedWords traces : Bool) :
    IO (RunSourceReadback.CacheIndices ×
      Option Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLPreparedWordReadback.CacheIndices ×
      Option Nat) := do
  let stream ← IO.FS.Handle.mk path .read
  let mut names : List (String × Nat) := []
  while true do
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.toString.isEmpty then continue
    let .ok json := Json.parse line | throw (IO.userError "invalid root JSON")
    let some name := (ExportCodec.field? json "name").bind ExportCodec.string?
      | throw (IO.userError "missing root name")
    let some id := (ExportCodec.field? json "id").bind ExportCodec.natural?
      | throw (IO.userError "missing root address")
    if (List.lookup name names).isSome then throw (IO.userError s!"duplicate root {name}")
    let some index := state.received.addresses[id]?
      | throw (IO.userError s!"root is absent: {name}")
    names := (name, index) :: names
  let address (name : String) : IO Nat := match List.lookup name names with
    | some index => pure index
    | none => throw (IO.userError s!"required root missing: {name}")
  unless names.length == (if traces then 12 else if preparedWords then 11 else 7) do
    throw (IO.userError "unexpected root inventory")
  let runs : RunSourceReadback.CacheIndices := ⟨⟨← address "TC_RUN_LIST_SEPARATION", ← address "TC_RUN_LIST_INJECTIVITY",
    ← address "TC_RUN_LIST_INDUCTION"⟩, ← address "TC_RUN_PATH_NIL", ← address "TC_RUN_PATH_CONS",
    ← address "TC_RUN_PULLBACK_NIL", ← address "TC_RUN_PULLBACK_CONS"⟩
  let traceIndex ← if traces then pure (some (← address "TC_TRACE_MEANING")) else pure none
  if preparedWords then
    return ⟨runs, some ⟨runs, ← address "TC_PREPARED_WORD_TARGET_NIL", ← address "TC_PREPARED_WORD_TARGET_CONS",
      ← address "TC_PREPARED_WORD_DOMAIN_NIL", ← address "TC_PREPARED_WORD_DOMAIN_CONS"⟩, traceIndex⟩
  else return ⟨runs, none, traceIndex⟩

private def qualify (state : ExportCodec.State) (commands : List Registered.Command)
    (checked : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some checked)
    (indices : RunSourceReadback.CacheIndices) (definitionIndices : List Nat) : IO Unit := do
  let some operations := RunSourceReadback.operations? state.symbols
    | throw (IO.userError "run operation table is incomplete")
  let views := [
    ("list separation", indices.lists.separation, operations.signature.lists.separation),
    ("list injectivity", indices.lists.injectivity, operations.signature.lists.injectivity),
    ("list induction", indices.lists.induction, operations.signature.lists.induction),
    ("path nil", indices.pathNil, operations.signature.pathNil),
    ("path cons", indices.pathCons, operations.signature.pathCons),
    ("pullback nil", indices.pullbackNil, operations.signature.pullbackNil),
    ("pullback cons", indices.pullbackCons, operations.signature.pullbackCons)]
  for (name, index, formula) in views do
    unless (ExactFormulaReadback.read? checked index formula).isSome do
      throw (IO.userError s!"exact source reading refused: {name}; cache {index}")
    IO.println s!"exact source reading: {name}; cache {index}"
  if read : (RunSourceReadback.read? operations checked indices).isSome = true then
    let _ : ∀ (other : OperatorFamilies.{0}) (assignment : Assignment.{0}),
        Nonempty (RunSourceReadback.Correspondence operations.signature
          ((SourceProfileModels.sourceReplayFrame commands checked accepted).frame.model other assignment)) :=
      fun other assignment => RunSourceReadback.checked_correspondence
        operations commands checked accepted indices read other assignment
    IO.println "model correspondence: exact received list and run equations; all parameter assignments"
  else throw (IO.userError "combined run root readback refused")
  let some nativeInput :=
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLRunModel.Input.receive?
        operations commands checked accepted indices
    | throw (IO.userError "native run interpretation input refused")
  IO.println s!"native run interpretation input: received history; {nativeInput.state.cache.size} outputs; checked S/E/V parameters"
  let some joined :=
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLRunAdmissionJoin.Input.receive?
        operations commands checked accepted indices definitionIndices
    | throw (IO.userError "shared admission/run history inclusion refused")
  IO.println s!"shared model input: {definitionIndices.length} earlier defining theorems; {joined.state.cache.size} received outputs"
  let refuse (name : String) (accepted : Bool) : IO Unit :=
    if accepted then throw (IO.userError s!"negative control accepted: {name}")
    else IO.println s!"refused: {name}"
  refuse "wrong induction root" (RunSourceReadback.read? operations checked
    {indices with lists := {indices.lists with induction := indices.pathNil}}).isSome
  refuse "missing path root" (RunSourceReadback.read? operations checked
    {indices with pathCons := checked.cache.size}).isSome
  refuse "swapped path equations" (RunSourceReadback.read? operations checked
    {indices with pathNil := indices.pathCons, pathCons := indices.pathNil}).isSome
  refuse "changed event type" (RunSourceReadback.read?
    {operations with lists := {operations.lists with element := .var (Name.global "OtherEvent")}}
    checked indices).isSome
  refuse "changed record continuation type"
    (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLRunModel.Input.receive?
      {operations with value := .var (Name.global "OtherValue")} commands checked accepted indices).isSome
  refuse "same-name unregistered NIL" (RunSourceReadback.read?
    {operations with lists := {operations.lists with nil := .mk (Name.global "NIL") .undefined}}
    checked indices).isSome
  refuse "same-name unregistered CONS" (RunSourceReadback.read?
    {operations with lists := {operations.lists with cons := .mk (Name.global "CONS") .undefined}}
    checked indices).isSome
  refuse "same-name unregistered path" (RunSourceReadback.read?
    {operations with path := .mk (Name.global "tc_path") .undefined} checked indices).isSome
  refuse "same-name unregistered pullback" (RunSourceReadback.read?
    {operations with pullback := .mk (Name.global "tc_pullback") .undefined} checked indices).isSome
  let prior := Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLAdmissionDefinitions.received.received.registered.cache
  refuse "missing earlier definition" (CachedDefinitionHistory.inclusion? prior checked.cache definitionIndices.dropLast).isSome
  refuse "reordered earlier definitions" (CachedDefinitionHistory.inclusion? prior checked.cache definitionIndices.reverse).isSome
  refuse "path fact substituted for definition" (CachedDefinitionHistory.inclusion? prior checked.cache
    (indices.pathNil :: definitionIndices.drop 1)).isSome
  IO.println "run qualification: seven exact roots; 24 joined definitions; 12 separating readback controls"

private def qualifyWords (state : ExportCodec.State) (commands : List Registered.Command)
    (checked : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some checked)
    (indices : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLPreparedWordReadback.CacheIndices)
    (definitionIndices : List Nat) :
    IO Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLPreparedWordModel.Input := do
  let some operations :=
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLPreparedWordReadback.operations? state.symbols
    | throw (IO.userError "prepared-word operation table is incomplete")
  let views := [
    ("prepared target nil", indices.targetNil, operations.signature.targetNil),
    ("prepared target cons", indices.targetCons, operations.signature.targetCons),
    ("prepared domain nil", indices.domainNil, operations.signature.domainNil),
    ("prepared domain cons", indices.domainCons, operations.signature.domainCons)]
  for (name, index, formula) in views do
    unless (ExactFormulaReadback.read? checked index formula).isSome do
      throw (IO.userError s!"exact source reading refused: {name}; cache {index}")
    IO.println s!"exact source reading: {name}; cache {index}"
  let some input :=
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLPreparedWordModel.Input.receive?
        operations commands checked accepted indices definitionIndices
    | throw (IO.userError "shared preparation/admission/word model input refused")
  IO.println s!"prepared-word model input: {input.base.state.cache.size} outputs; shared source history and list interpretation"
  let refuse (name : String) (accepted : Bool) : IO Unit :=
    if accepted then throw (IO.userError s!"negative control accepted: {name}")
    else IO.println s!"refused: {name}"
  let reads := Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLPreparedWordReadback.read?
  refuse "missing prepared target root" (reads operations checked {indices with targetCons := checked.cache.size}).isSome
  refuse "swapped prepared target equations"
    (reads operations checked {indices with targetNil := indices.targetCons, targetCons := indices.targetNil}).isSome
  refuse "target equation used as domain equation"
    (reads operations checked {indices with domainCons := indices.targetCons}).isSome
  refuse "same-name unregistered prepared target"
    (reads {operations with target := .mk (Name.global "tc_prepared_word_target") .undefined} checked indices).isSome
  refuse "same-name unregistered prepared domain"
    (reads {operations with domain := .mk (Name.global "tc_prepared_word_domain") .undefined} checked indices).isSome
  refuse "interchanged prepared operation identities"
    (reads {operations with target := operations.domain, domain := operations.target} checked indices).isSome
  IO.println "prepared-word qualification: four exact recursion roots; shared native packet model; six separating readback controls"
  return input

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface in
private def qualifyTraces (state : ExportCodec.State) (words : HOLPreparedWordModel.Input)
    (wrongRoot index : Nat) : IO Unit := do
  let some operations := HOLTraceReadback.operations? state.symbols
    | throw (IO.userError "trace operation table is incomplete")
  let some input := HOLTraceModel.Input.receive? words operations index
    | throw (IO.userError s!"exact trace meaning refused; cache {index}")
  IO.println s!"trace model input: {input.words.base.state.cache.size} outputs; shared preparation/admission/word history"
  let refuse (name : String) (accepted : Bool) : IO Unit :=
    if accepted then throw (IO.userError s!"negative control accepted: {name}")
    else IO.println s!"refused: {name}"
  refuse "missing trace meaning" (HOLTraceModel.Input.receive? words operations words.base.state.cache.size).isSome
  refuse "word equation used as trace meaning" (HOLTraceModel.Input.receive? words operations wrongRoot).isSome
  refuse "same-name unregistered trace"
    (HOLTraceModel.Input.receive? words ⟨.mk (Name.global "tc_generated_trace") .undefined⟩ index).isSome
  refuse "prepared operation used as trace"
    (HOLTraceModel.Input.receive? words ⟨words.target⟩ index).isSome
  refuse "changed trace run carrier"
    (ExactFormulaReadback.read? words.base.state index
      (operations.signatureAt (.var (Name.global "OtherRun"))).meaningFormula).isSome
  IO.println "trace qualification: one exact meaning root; native residual/transport interpretation; five separating readback controls"

def main (arguments : List String) : IO UInt32 := do
  let some (eventsPath, rootsPath, definitionsPath, preparedWords, traces) :=
      match arguments with
      | [eventsPath, rootsPath, definitionsPath] => some (eventsPath, rootsPath, definitionsPath, false, false)
      | [eventsPath, rootsPath, definitionsPath, "prepared-words"] => some (eventsPath, rootsPath, definitionsPath, true, false)
      | [eventsPath, rootsPath, definitionsPath, "traces"] => some (eventsPath, rootsPath, definitionsPath, true, true)
      | _ => none
    | IO.eprintln "usage: hol_light_run_export.lean EVENTS.jsonl ROOTS.jsonl DEFINITIONS.json [prepared-words|traces]"; return 2
  let input ← IO.FS.Handle.mk eventsPath .read
  let mut reception := ExportReceiptHistory.Checked.start SourceProfile.primitiveContext
    SourceProfileModels.policy SourceProfile.primitiveBasis rfl
  let mut count := 0
  while true do
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.toString.isEmpty then continue
    let .ok json := Json.parse line | IO.eprintln s!"invalid JSON at event {count}"; return 1
    match ExportReceiptHistory.Checked.receive? SourceProfile.primitiveContext SourceProfileModels.policy reception json with
    | none =>
        IO.eprintln s!"registered replay refused event {count}; source {(ExportCodec.field? json "id").bind ExportCodec.natural?}"
        return 1
    | some after => reception := after
    count := count + 1
    if count % 1000 == 0 then IO.println s!"accepted {count} source events"
  let state := reception.state
  let (indices, wordIndices, traceIndex) ← rootIndices state rootsPath preparedWords traces
  let .ok definitions := Json.parse (← IO.FS.readFile definitionsPath)
    | throw (IO.userError "invalid definition address JSON")
  let .ok ids := definitions.getArr?
    | throw (IO.userError "definition addresses must be an array")
  let definitionIndices ← ids.toList.mapM fun json => do
    let .ok id := json.getNat? | throw (IO.userError "invalid definition address")
    let some index := state.received.addresses[id]? | throw (IO.userError s!"definition {id} is absent")
    pure index
  let commands := state.received.receipts.toList.map ExportReplay.Event.command
  have accepted := reception.registered SourceProfile.primitiveContext SourceProfileModels.policy
  IO.println s!"accepted {count} source events; {state.received.registered.cache.size} checked theorem outputs"
  qualify state commands state.received.registered accepted indices definitionIndices
  if let some wordIndices := wordIndices then
    let words ← qualifyWords state commands state.received.registered accepted wordIndices definitionIndices
    if let some traceIndex := traceIndex then
      qualifyTraces state words wordIndices.domainCons traceIndex
  return 0
