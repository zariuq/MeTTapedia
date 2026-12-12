import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredHostReads
import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPortCoverage

set_option autoImplicit false

open TCalcSpec (Term)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep
open Mettapedia.GSLT.Compilation.Hosting.Premises
open CallReturn CallTableReplay HostCallClosure
open ScopedCalls (Request)

local instance : DecidableEq Term := fun a b =>
  if h : a.beq b = true then isTrue ((TCalcSpec.HigherOrder.termBeq_iff a b).mp h)
  else isFalse (fun e => h ((TCalcSpec.HigherOrder.termBeq_iff a b).mpr e))

private structure Forward where
  clause : Nat
  caller : Nat
  callee : Nat

private def forwardRules (paper : AuthoredPaper.Paper) : Except String (List Forward) := do
  unless paper.signature.families.isEmpty do throw "unexpected assumption family in the fixture"
  (List.range paper.written.size).mapM fun index => do
    let some rule := paper.clause index | throw "expected an inference rule"
    let [.app result [.loc key, .loc value]] := rule.concls | throw "expected a unary key and reply"
    let [.atom wanted [.loc actualKey, .loc actualValue]] := rule.prems
      | throw "expected one forwarding premise"
    unless key = actualKey ∧ value = actualValue ∧ key ≠ value do throw "changed forwarding bindings"
    let some caller := paper.signature.portIndex result | throw "missing caller"
    let some callee := paper.signature.portIndex wanted | throw "missing callee"
    for relation in [caller, callee] do
      let some port := paper.signature.ports[relation]? | throw "missing port"
      unless port.inputs = 1 ∧ port.outputs = 1 do throw "changed forwarding arity"
    return ⟨index, caller, callee⟩

private def forwardBody (q : Request) (rule : Forward) : Body Request Term Bool :=
  .invoke (q.1, rule.callee, q.2.2) .yield

private def coreProgram (clauses : List Forward) : Program Request Term Bool Nat where
  entry q index body := ∃ clause ∈ clauses,
    clause.caller = q.2.1 ∧ clause.clause = index ∧ forwardBody q clause = body
  holds := (· = true)

private def corePlan (clauses : List Forward) : SharedCalls.Effective (coreProgram clauses) where
  entries q := clauses.filterMap fun clause =>
    if clause.caller = q.2.1 then some (clause.clause, forwardBody q clause) else none
  entry_iff := by
    intro q index body
    simp only [coreProgram, List.mem_filterMap]
    constructor
    · rintro ⟨clause, present, picked⟩
      by_cases samePort : clause.caller = q.2.1
      · exact ⟨clause, present, samePort, by simpa [samePort, Prod.mk.injEq] using picked⟩
      · simp [samePort] at picked
    · rintro ⟨clause, present, samePort, rfl, rfl⟩
      exact ⟨clause, present, by simp [samePort]⟩
  test := id
  test_iff := Iff.rfl

private def natural : Term → Except String Nat
  | .code i => if i < 0 then .error "negative ordinal" else .ok i.toNat
  | _ => .error "expected an ordinal"

private def arguments (value : Term) : Except String Term := do
  let _ ← natural value
  return .app "arguments" [value]

private def request (relation key : Term) : Except String Request := do
  return ([], ← natural relation, ← arguments key)

private abbrev SourceStamp := Nat × Nat

private def readStamp : Term → Except String SourceStamp
  | .app "stamp" [source, revision] => do return (← natural source, ← natural revision)
  | _ => .error "expected a source identity and revision"

private def readOccurrence : Term → Except String (Nat × Term)
  | .app "at" [position, fact] => do return (← natural position, fact)
  | _ => .error "invalid captured occurrence"

private inductive Terminal where
  | pending | complete | stale | unavailable
  deriving DecidableEq

private def readTerminal : String → Except String Terminal
  | "pending" => .ok .pending
  | "complete" => .ok .complete
  | "stale" => .ok .stale
  | "unavailable" => .ok .unavailable
  | _ => .error "unexpected terminal observation"

private structure Trial where
  label : String
  occurrences : List (Nat × Term)
  captured : SourceStamp
  active : SourceStamp
  terminal : Terminal
  events : List Term
  journal : List (Entry Request Term)
  readings : List (Request × List Term)
  witnesses : List (Request × Nat × Term)

private def readTrial : TCalcSpec.Text.Entry → Except String Trial
  | .form (.app "trial" (.app label [] :: .app "capture" (version :: facts) :: rest)) => do
      let some (.app terminal [live]) := rest.getLast? | throw "missing terminal observation"
      let events := rest.dropLast
      let mut journal := []
      let mut readings := []
      let mut witnesses := []
      for event in events do
        match event with
        | .app "demand" [relation, key] => journal := .demand (← request relation key) :: journal
        | .app "publish" [relation, key, value] =>
            journal := .publish (← request relation key) (← arguments value) :: journal
        | .app "read" (relation :: key :: replies) =>
            let q ← request relation key
            if readings.any (fun recorded => recorded.1 = q) then throw "repeated completed host read"
            readings := (q, ← replies.mapM arguments) :: readings
        | .app "witness" [relation, key, position, reply] =>
            witnesses := (← request relation key, ← natural position, ← arguments reply) :: witnesses
        | _ => throw "unknown observation"
      return ⟨label, ← facts.mapM readOccurrence, ← readStamp version, ← readStamp live,
        ← readTerminal terminal, events, journal.reverse, readings, witnesses.reverse⟩
  | _ => .error "invalid trial"

private def readings (trial : Trial) : Readings Request Term := fun q =>
  (trial.readings.find? fun reading => reading.1 = q).map Prod.snd

private def checkWitnesses (paper : AuthoredPaper.Paper) (trial : Trial) : Except String Unit := do
  let replies := fun (q : Request) => paper.occurrenceReplies q.2.1 q.2.2 trial.occurrences
  for (q, position, value) in trial.witnesses do
    unless (position, value) ∈ replies q do throw "witness names the wrong captured occurrence"
  for (q, found) in trial.readings do
    let seen := trial.witnesses.filterMap fun (request, position, value) =>
      if request = q then some (position, value) else none
    unless seen = replies q do throw "completed projection omitted or reordered an occurrence"
    unless (seen.map Prod.snd).eraseDups = found do throw "projection and host reply differ"

private def seenFact (key value : Int) : Term := .app "seen" [.code key, .code value]

private def fixtureOccurrences (indexed : Bool) (label : String) : List (Nat × Term) :=
  if indexed then
    if ["space-empty", "space-stale-empty"].contains label then [(0, seenFact 3 28)]
    else [(0, seenFact 7 11), (1, seenFact 3 28), (2, seenFact 7 11)]
  else if label = "empty" then [] else [(0, seenFact 7 11)]

private def expectRefusal {α : Type} (outcome : Except Refusal α) (expected : Refusal)
    (label : String) : IO Unit := do
  match outcome with
  | .error reason => unless reason = expected do throw (IO.userError s!"wrong refusal for {label}")
  | .ok _ => throw (IO.userError s!"certified {label}")

def main (args : List String) : IO Unit := do
  let (source, observation, indexed) ← match args with
    | [source, observation] => pure (source, observation, false)
    | [source, observation, "space"] => pure (source, observation, true)
    | _ => throw (IO.userError "expected a paper file, a native journal, and optional space mode")
  let installed ← IO.ofExcept (AuthoredPortCoverage.install (← IO.FS.readFile source))
  let paper := installed.val
  let core := corePlan (← IO.ofExcept (forwardRules paper))
  let .ok forms := TCalcSpec.Text.readFile (← IO.FS.readFile observation)
    | throw (IO.userError "invalid native observation text")
  let trials ← IO.ofExcept (forms.mapM readTrial)
  if indexed then
    unless trials.map (·.label) = ["space-present", "space-sliced", "space-empty", "space-prefix",
          "space-stale-prefix", "space-stopped", "space-stale-delivery", "space-stale-empty"] &&
        trials.map (·.terminal) = [.complete, .complete, .complete, .pending, .stale, .unavailable, .stale, .stale] do
      throw (IO.userError "changed terminal observations on the Space reader")
  else
    let [_, _, empty, omitted, _] := trials | throw (IO.userError "expected five closure controls")
    unless trials.map (·.label) = ["present", "sliced", "empty", "omitted", "pending"] &&
        trials.map (·.terminal) = [.complete, .complete, .complete, .complete, .pending] &&
        empty.events == omitted.events do
      throw (IO.userError "changed native terminal or read observations")
  let some root := paper.signature.portIndex "answer" | throw (IO.userError "missing root mode")
  let root : Request := ([], root, .app "arguments" [.code 7])
  for trial in trials do
    unless trial.occurrences = fixtureOccurrences indexed trial.label do
      throw (IO.userError "changed authoritative fixture inputs")
    if indexed then
      IO.ofExcept (checkWitnesses paper trial)
      if trial.label = "space-present" then
        if (checkWitnesses paper {trial with witnesses := trial.witnesses.dropLast}).isOk then
          throw (IO.userError "an omitted duplicate witness passed the ordered check")
    let some capture := paper.capture (trial.occurrences.map Prod.snd)
      | throw (IO.userError "invalid authored host capture")
    let cut := capture.cut (fun _ => some trial.captured)
    let live := fun _ => if trial.terminal = .unavailable then none else some trial.active
    let certified := certify core cut live (readings trial) root trial.journal
    match trial.terminal with
    | .pending =>
        expectRefusal certified (if indexed then .unread else .openTable) "a prefix presented as complete"
        unless (replay (plan core cut.replies) trial.journal).isSome do
          throw (IO.userError "the native prefix must replay")
    | .stale => expectRefusal certified (.source .stale) trial.label
    | .unavailable => expectRefusal certified (.source .unavailable) trial.label
    | .complete =>
        if trial.label = "omitted" then expectRefusal certified .replies trial.label
        else
          let .ok table := certified | throw (IO.userError s!"refused {trial.label}")
          let empty := ["empty", "space-empty"].contains trial.label
          let expected := if empty then [] else [.app "arguments" [.code 11]]
          unless table.read root = expected do throw (IO.userError "changed source answers")
          if trial.label = "space-present" then
            let some other := trials.find? (·.label == "space-sliced")
              | throw (IO.userError "missing independent Space")
            unless other.active.2 = trial.active.2 ∧ other.active.1 ≠ trial.active.1 do
              throw (IO.userError "expected two Spaces at the same revision")
            expectRefusal (certify core cut (fun _ => some other.active) (readings trial) root trial.journal)
              (.source .stale) "another Space at the same revision"
          if empty then
            expectRefusal (certify core cut live (fun _ => none) root trial.journal) .unread "unobserved empty read"
            let revised := (trial.active.1, trial.active.2 + 1)
            expectRefusal (certify core cut (fun _ => some revised) (readings trial) root trial.journal)
              (.source .stale) "stale empty read"
            expectRefusal (certify core cut (fun _ => none) (readings trial) root trial.journal)
              (.source .unavailable) "unavailable empty read"
            let cyclic := trial.journal ++ [.publish root (.app "arguments" [.code 11])]
            expectRefusal (certify core cut live (readings trial) root cyclic) .journal "cyclic self-support"
  if indexed then
    IO.println "Checked the complete indexed Space reads and both duplicate occurrences. Refused a partial read, a stopped reader, and source changes during the read and before delivery."
  else
    IO.println "Checked recursive host closure on both schedules and the genuine empty slice. Refused an omitted reply, an interrupted prefix, cyclic self-support, and missing, stale, or unavailable read evidence."
