module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.BetaRootCalls
import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.IsolatedProbe
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.IsolatedProbe
import all Mettapedia.Tools.Formats.GSLT.GuestReplies

/-! # Guest-root calls in the evaluator's table

An evaluation body can read the replies published so far by an inline
guest request. The scanner checks each root activation against the
reply table it entered. A caller's read identifies that prefix, and a
drained outer table supports exact readback at every guest request it
contained. Isolated negative probes use the same term dictionary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.SharedTable

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Data.List (mem_option_mapM)
open Control.AuthoredEvaluation (AnswerDemand)
open Hosting.Premises CallTableReplay
open EvaluationLocalWords (Program root_occurrences)
open EvaluationLocalWords.Beta (Names contractum)
open PrivateCalls.Source.RootCalls (Answer Code RootProgram source_occurrence_iff_walk)
open PrivateCalls.Queries.Root (WireAnswer)
open PrivateCalls.Queries.Root.ActivationReadback (Model ScanState Charge)
open Mettapedia.OSLF.NativeTypes.Generation.Occurrences (subterm_self)
open PrivateCalls.Queries.Root.IsolatedProbe (Readback Probe readTerms verifyProbes)
open PrivateCalls.Schedule (Event Finished Key)
open PrivateCalls.Queries.Ordered.GuestDepth (betaNames rootReplyKey)

local instance : DecidableEq Witness := ReferenceStep.witnessEq

def betaModel (names : Names) (observe : Answer → Option WireAnswer) : Model :=
  ⟨betaProgram names,betaPlan names,observe⟩

structure Meaning (p : Program) where
  model : Model
  observes : model.observe = rootReplyKey p
  walks : ∀ subject answer,
    (∃ trace, CallReturn.Walk model.program ⟨.call subject,[]⟩ trace ⟨.returned answer,[]⟩) ↔
      answer ∈ p.interface.roots subject
  chargeWork : ∀ charge : Charge model, charge.ticks ≤ activationWorkCap p charge.input

def meaning (p : Program) : Except String (Meaning p) :=
  match admitted : betaNames p with
  | some names =>
    .ok ⟨betaModel names (rootReplyKey p),rfl,fun subject _ => by
      rw [beta_roots admitted subject]
      exact beta_walk,fun charge => by
        simpa [activationWorkCap,admitted,betaModel,beta_work] using charge.bounded⟩
  | none => do
    let source ← ClosedPremises.compile p.presentation
    return ⟨PrivateCalls.Queries.Root.ActivationReadback.ordinary p.presentation,
      (by funext reply; simp only [PrivateCalls.Queries.Root.ActivationReadback.ordinary,rootReplyKey,admitted]),
      fun subject (proof,value) =>
        (source_occurrence_iff_walk source subject value proof .empty).trans (root_occurrences p .empty ..).symm,
      fun charge => by
        simpa [activationWorkCap,admitted] using
          PrivateCalls.Queries.Root.WorkBound.charge_bounded source (asked := charge.input) charge (subterm_self _)⟩

/-- A read at one invocation of a caller, including the empty prefix
returned on a first demand. This is the menu delivered to the body. -/
structure Read (p : Program) where
  caller : Key
  activation : Nat
  eventIndex : Nat
  subject : Pattern
  replies : List WireAnswer
  sound : ∀ reply ∈ replies, ∃ step ∈ p.interface.roots subject, rootReplyKey p step = some reply

structure RootRequest (p : Program) (run : Finished) (table : PrivateCalls.Queries.Root.ActivationReadback.Table) where
  slot : Nat
  native : PrivateCalls.Schedule.Request
  fromRun : run.table.entries[slot]? = some native
  subject : Pattern
  replies : List WireAnswer
  replyCount : replies.length = native.answers.length
  demanded : subject ∈ table.requests
  observed : (table.read subject).mapM (rootReplyKey p) = some replies

structure TableCheck {p : Program} (meaning : Meaning p) where
  run : Finished
  scans : ScanState meaning.model
  reads : List (Read p)
  requests : List (RootRequest p run scans.table)
  charges : List (Charge meaning.model)
  agenda : run.table.pollCount + run.table.queue.length ≤ run.table.pollBound
  closed : run.closed = true →
    ∀ q ∈ scans.table.requests, Nonempty (LastScan meaning.model.plan scans.table q)

theorem TableCheck.root_iff {p : Program} {meaning : Meaning p} (checked : TableCheck meaning)
    (done_ : checked.run.closed = true) {subject : Pattern} (present : subject ∈ checked.scans.table.requests)
    (answer : Answer) :
    answer ∈ checked.scans.table.read subject ↔ answer ∈ p.interface.roots subject :=
  (exact_supported_at_last_scans meaning.model.plan checked.scans.supported
    (fun q found => (checked.closed done_ q found).some) present answer).trans (meaning.walks subject answer)

theorem TableCheck.reply_iff {p : Program} {meaning : Meaning p} (checked : TableCheck meaning)
    (done_ : checked.run.closed = true) (request : RootRequest p checked.run checked.scans.table) (reply : WireAnswer) :
    reply ∈ request.replies ↔
      ∃ step ∈ p.interface.roots request.subject, rootReplyKey p step = some reply := by
  rw [mem_option_mapM request.observed]
  exact exists_congr fun step => and_congr_left' (checked.root_iff done_ request.demanded step)

theorem Meaning.read_sound {p : Program} (meaning : Meaning p) (state : ScanState meaning.model)
    {subject : Pattern} {wire : List WireAnswer}
    (observed : (state.table.read subject).mapM (rootReplyKey p) = some wire) {reply : WireAnswer}
    (present : reply ∈ wire) :
    ∃ step ∈ p.interface.roots subject, rootReplyKey p step = some reply := by
  obtain ⟨step,known,key⟩ := (mem_option_mapM observed reply).mp present
  obtain ⟨trace,ran⟩ := state.supported subject step known
  exact ⟨step,(meaning.walks ..).mp ⟨trace,(CallReturn.walk_iff _).mpr ran⟩,key⟩

theorem TableCheck.reply_sound {p : Program} {meaning : Meaning p} (checked : TableCheck meaning)
    (request : RootRequest p checked.run checked.scans.table) {reply : WireAnswer}
    (present : reply ∈ request.replies) :
    ∃ step ∈ p.interface.roots request.subject, rootReplyKey p step = some reply :=
  meaning.read_sound checked.scans request.observed present

structure State {p : Program} (semantics : Meaning p) where
  scans : ScanState semantics.model
  caller : Option Key := none
  activation : Option Nat := none
  reads : List (Read p) := []

def State.listen {p : Program} {semantics : Meaning p} (state : State semantics)
    (readback : Readback) (subject : Pattern) (ids : List Nat) (index : Nat) :
    Except String (State semantics) := do
  let wire ← ids.mapM readback.reply
  if recorded : (state.scans.table.read subject).mapM (rootReplyKey p) = some wire then
    if state.scans.isActive then
      return {state with scans := ← state.scans.listen subject}
    else
      let some caller := state.caller | throw "inline guest read has no caller"
      let some activation := state.activation | throw "inline guest read preceded the caller's activation"
      let read : Read p := ⟨caller,activation,index,subject,wire,
        fun _ present => semantics.read_sound state.scans recorded present⟩
      return {state with reads := read :: state.reads}
  else throw "inline guest read disagrees with the source replies at that point"

def State.foreign {p : Program} {semantics : Meaning p} (state : State semantics) : Except String (State semantics) :=
  if state.scans.isActive then .error "guest root activation asked an evaluator premise" else .ok state

def State.step {p : Program} {semantics : Meaning p} (readback : Readback) (mode : Nat) (run : Finished)
    (state : State semantics) (index : Nat) : Event → Except String (State semantics)
  | .request _ key => do
    if key.mode != mode then state.foreign else
      let (_,subject) ← readback.subject mode key
      let introduced ← state.scans.demand subject
      ({state with scans := introduced} : State semantics).listen readback subject [] index
  | .read slot seen => do
    let some producer := run.table.entries[slot]? | throw "inline read refers to an unknown request"
    if producer.key.mode != mode then state.foreign else
      let (_,subject) ← readback.subject mode producer.key
      state.listen readback subject (producer.answers.take seen) index
  | .poll slot => do
    let some request := run.table.entries[slot]? | throw "inline poll refers to an unknown request"
    let subject ← if request.key.mode == mode then
      (some ∘ Prod.snd) <$> readback.subject mode request.key else pure none
    return {state with scans := ← state.scans.poll subject, caller := some request.key, activation := none}
  | .yield slot answer => do
    let some producer := run.table.entries[slot]? | throw "inline publication refers to an unknown request"
    if producer.key.mode != mode then pure state else
      let (_,subject) ← readback.subject mode producer.key
      return {state with scans := ← state.scans.publish subject (← readback.reply answer)}
  | .tick true =>
    pure {state with scans := state.scans.tick, activation := state.activation.orElse (fun _ => some index)}
  | .drain => return {state with scans := ← state.scans.finishScan}
  | .finish .. => return {state with scans := ← state.scans.cut}
  | .openTable | .tick false => pure state

def finalRequests (p : Program) (readback : Readback) (mode : Nat) (run : Finished)
    (table : PrivateCalls.Queries.Root.ActivationReadback.Table) : Except String (List (RootRequest p run table)) := do
  let mut requests := #[]
  for slot in [:run.table.entries.size] do
    match stored : run.table.entries[slot]? with
    | none => throw "finished table omits a request slot"
    | some native =>
      if native.key.mode == mode then
        let (_,subject) ← readback.subject mode native.key
        match decoded : native.answers.mapM readback.reply with
        | .error why => throw why
        | .ok replies =>
          if demanded : subject ∈ table.requests then
            if observed : (table.read subject).mapM (rootReplyKey p) = some replies then
              let replyCount := (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ decoded).length_eq.symm
              requests := requests.push ⟨slot,native,stored,subject,replies,replyCount,demanded,observed⟩
            else throw "final guest reply list disagrees with the source replay"
          else throw "guest request is missing from the source replay"
  return requests.toList

def verifyTable {p : Program} (semantics : Meaning p) (readback : Readback) (mode : Nat)
    (tape : Array Event) (run : Finished)
    (agenda : run.table.pollCount + run.table.queue.length ≤ run.table.pollBound) :
    Except String (TableCheck semantics) := do
  unless run.outermost && run.root.key.mode != mode do throw "inline table must belong to an evaluator"
  let mut depth := 0
  let mut state : State semantics := {scans := .empty semantics.model}
  let events := tape.extract run.table.beginEvent (run.endEvent + 1)
  for (event,offset) in events.toList.zipIdx do
    if depth == 1 then
      state ← state.step readback mode run (run.table.beginEvent + offset) event
    match event with
    | .openTable => depth := depth + 1
    | .finish .. => depth := depth - 1
    | _ => pure ()
  let closed ← state.scans.checkClosed run.closed
  let requests ← finalRequests p readback mode run state.scans.table
  let charges ← state.scans.charges
  return ⟨run,state.scans,state.reads.reverse,requests,charges,agenda,closed.down⟩

structure Checked (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) where
  evaluation : PrivateCalls.Queries.Ordered.Journal.Checked p mode start demand limit
  probes : List (Probe p)
  semantics : Meaning p
  tables : List (TableCheck semantics)

def verify (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) (wire : Json) :
    Except String (Checked p mode start demand limit) := do
  let [combined,events] := (← wire.getArr?).toList | throw "expected a schedule with inline root readback"
  let [report,rootTerms] := (← combined.getArr?).toList | throw "expected answers and root terms"
  let [modeId,rows,dag] := (← rootTerms.getArr?).toList | throw "expected the guest mode and its term dictionary"
  let guestMode ← modeId.getNat?
  let evaluation ← PrivateCalls.Queries.Ordered.Journal.verify p mode start demand limit (.arr #[report,events])
  let readback ← readTerms p (.arr #[rows,dag])
  let semantics ← meaning p
  let tape := evaluation.schedule.events.toArray
  for run in evaluation.state.finished do
    unless run.outermost || run.root.key.mode == guestMode do
      throw "isolated probe did not call the compiled guest relation"
  let tables ← (evaluation.state.finished.attach.reverse.filter (·.val.outermost)).mapM fun run =>
    verifyTable semantics readback guestMode tape run.val (evaluation.schedule.table_poll_bound run.property)
  return ⟨evaluation,← verifyProbes evaluation readback,semantics,tables⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.SharedTable
