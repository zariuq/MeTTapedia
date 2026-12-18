module

public import Mettapedia.Tools.Formats.GSLT.CallerTrace
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.GuestDepth
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.SharedTable
import all Mettapedia.Tools.Formats.GSLT.CallerTrace
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.GuestDepth

/-! # Source delivery from a compiled caller's reads

The checker follows the declared word from a native entry or suffix.
A visit must read its named operand in the proper subsidiary strategy
and scope. The returned receipt identifies the child evidence, and
the continuation receives that value at the same place. Root attempts
use a recorded guest occurrence or a closed empty probe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerDelivery

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (Witness)
open Control.AuthoredEvaluation (AnswerDemand)
open Control.LocalStrategy (Item Language Offer Offers Place Word inspect inspect_iff test)
open Control.LocalStrategy.Budget (Result)
open EvaluationLocalWords (Program)
open EvaluationLocalMeteredCalls (Delivers Outcome enumerate)
open PrivateCalls.Queries.Ordered.CallerReadback (Frame Output Reader Publication publications variableReturn)
open PrivateCalls.Schedule (Key)
open PrivateCalls.Queries.Ordered.GuestDepth (Receipt project rootReplyKey)

structure Delivery (p : Program) (frame : Frame) (word : Word) (output : Output) where
  outcome : Outcome Pattern Witness
  source : Delivers p.interface frame.fuel frame.mode frame.subject word outcome.1 outcome.2
  observed : project p frame.fuel outcome = some output.answer
  through : Nat

structure CheckedPublication (p : Program) where
  native : Publication
  frame : Frame
  output : Output
  delivery : Delivery p frame (frame.word p) output

theorem Delivery.privateWalk {p : Program} {frame : Frame} {word : Word} {output : Output}
    (checked : Delivery p frame word output) :
    ∃ trace, Hosting.Premises.CallReturn.Walk (EvaluationLocalMeteredCalls.controller p.interface)
      ⟨.call ⟨frame.fuel,frame.mode,frame.subject,word⟩,[]⟩ trace
      ⟨.returned ⟨checked.outcome.2,checked.outcome.1,frame.fuel - checked.outcome.1.length⟩,[]⟩ :=
  (EvaluationLocalMeteredCalls.walk_iff_delivers p.interface ..).mpr ⟨checked.source,rfl⟩

theorem CheckedPublication.entry_permitted {p : Program} (posted : CheckedPublication p)
    (entry : posted.frame.suffix = 0) :
    PrivateCalls.Queries.Ordered.GuestDepth.Permitted p posted.frame.fuel posted.frame.mode posted.frame.subject posted.output.answer := by
  have source : Delivers p.interface posted.frame.fuel posted.frame.mode posted.frame.subject
      (p.interface.word posted.frame.mode posted.frame.subject) posted.delivery.outcome.1 posted.delivery.outcome.2 :=
    by simpa only [Frame.word,entry,List.drop_zero] using posted.delivery.source
  exact ⟨posted.delivery.outcome,EvaluationLocalMeteredCalls.refocused source,posted.delivery.observed⟩

abbrev EarlierDeliveries (p : Program) := Std.HashMap Nat (List (CheckedPublication p))

structure ObservedReply where
  eventIndex : Nat
  key : Key
  answer : Nat
  output : Output
  rawReceipt : Pattern

def record (p : Program) (frame : Frame) (word : Word) (output : Output) (through : Nat)
    (outcome : Outcome Pattern Witness)
    (source : Delivers p.interface frame.fuel frame.mode frame.subject word outcome.1 outcome.2) :
    Except String (Delivery p frame word output) :=
  if observed : project p frame.fuel outcome = some output.answer then
    .ok ⟨outcome,source,observed,through⟩
  else .error "native reply disagrees with the source caller's delivery"

theorem delivers_of_inspect {T M F E : Type} {l : Language T M F E}
    {fuel : Nat} {mode : M} {term : T} {a b : List (Item M F)} {history : List E} {result : Result T E}
    (same : inspect l mode term a = inspect l mode term b)
    (delivery : Delivers l fuel mode term b history result) : Delivers l fuel mode term a history result := by
  cases delivery with
  | value ready => exact .value (same.trans ready)
  | cut ready chosen => exact .cut (same.trans ready) chosen
  | root ready chosen next => exact .root (same.trans ready) chosen next
  | resume ready child next => exact .resume (same.trans ready) child next
  | childCut ready child => exact .childCut (same.trans ready) child

def firstChecked {A B : Type} (why : String) (attempt : A → Except String B) :
    List A → Except String B
  | [] => .error why
  | x :: xs =>
    match attempt x with
    | .ok found => .ok found
    | .error _ => firstChecked why attempt xs

def candidates (p : Program) (reader : Reader) (publication : Publication) (frame : Frame)
    (after : Nat) : List ObservedReply :=
  publication.reads.flatMap fun access => do
    if after < access.eventIndex && (reader.frame p frame.depth access.key).toOption == some frame then
      access.replies.filterMap fun id => do
        let raw ← reader.replies[id]?
        let output ← (raw.read p frame.depth).toOption
        return ⟨access.eventIndex,access.key,id,output,raw.receipt⟩
    else []

/-- A compiled mode with no depth register can serve different lexical
depths. Check the observed reply in the consumer's frame in this case. -/
def readAtDifferentDepth (p : Program) (frame : Frame) (event : Nat) (output : Output) :
    Except String (Delivery p frame (frame.word p) output) := do
  let wave := enumerate p.interface sizeOf (EvaluationLocalWords.Readback.field_smaller p)
    frame.fuel frame.mode frame.subject (frame.word p)
  let some witnessed := wave.replies.attach.find? (fun row =>
      project p frame.fuel row.val == some output.answer)
    | throw "observed callee reply has no source derivation"
  record p frame (frame.word p) output event witnessed.val ((wave.exact _).mp witnessed.property)

def sourceReply (p : Program) (earlier : EarlierDeliveries p) (frame : Frame) (observed : ObservedReply) :
    Except String (Delivery p frame (frame.word p) observed.output) := do
  let candidates := earlier.getD observed.answer []
  let some previous := candidates.find? (fun row =>
      row.native.caller == observed.key && row.native.eventIndex < observed.eventIndex)
    | throw "callee reply has no earlier publication in its table"
  if previous.frame.depth == frame.depth then
    if sameFrame : previous.frame = frame then
      if sameOutput : previous.output = observed.output then
        let reused : Delivery p frame (frame.word p) observed.output := by
          rw [← sameFrame,← sameOutput]
          exact previous.delivery
        return {reused with through := observed.eventIndex}
      else throw "read payload disagrees with its earlier publication"
    else throw "read frame disagrees with its earlier publication"
  else readAtDifferentDepth p frame observed.eventIndex observed.output

def readReply (p : Program) (reader : Reader) (publication : Publication) (earlier : EarlierDeliveries p)
    (frame : Frame) (output : Output) (rawReceipt : Pattern) (after : Nat) :
    Except String (Delivery p frame (frame.word p) output) :=
  firstChecked "caller did not read the continuation carrying its final reply" (fun observed => do
    unless observed.rawReceipt == rawReceipt do throw "continuation supplied a different physical receipt"
    if same : observed.output = output then
      let witnessed ← sourceReply p earlier frame observed
      return same ▸ witnessed
    else throw "continuation returned a different reply") (candidates p reader publication frame after)

def ready (p : Program) (frame : Frame) (output : Output) (rawReceipt : Pattern) (after : Nat) :
    Except String (Delivery p frame [] output) := do
  unless output.receipt == .empty && rawReceipt == .apply "PcEnd" [] do
    throw "terminal instruction carries a nonterminal receipt"
  if accepts : p.interface.accepts frame.mode frame.subject = true then
    record p frame [] output after ([],.answer frame.subject)
      (.value ((inspect_iff ..).mpr (.value accepts)))
  else throw "caller published a value outside its value declaration"

def suffix (p : Program) (reader : Reader) (publication : Publication) (earlier : EarlierDeliveries p)
    (word : Word) (next : Frame) (output : Output) (rawReceipt : Pattern) (after : Nat) :
    Except String (Delivery p next word output) :=
  match word with
  | [] => ready p next output rawReceipt after
  | head :: rest => do
    if same : next.word p = head :: rest then
      let witnessed ← readReply p reader publication earlier next output rawReceipt after
      return same ▸ witnessed
    else throw "caller continuation refers to another suffix"

def port (p : Program) (subject : Pattern) (field : String) : Except String (String × Nat) := do
  let .apply head _ := subject | throw "visit subject has no constructor"
  let some (row,i) := p.presentation.terms.zipIdx.find? (fun (r,_) => r.label == head)
    | throw "visit subject has an unknown constructor"
  let some j := Control.LocalStrategy.namedSlot row.params field
    | throw "visit has no named field at this constructor"
  let binders ← match row.params.get j with
    | .simple .. => pure 0
    | .abstractionNamed .. => pure 1
    | _ => throw "visit crosses a binder outside the admitted unary scope"
  return (s!"PcPort{i}_{j.val}",binders)

def visit (p : Program) (reader : Reader) (publication : Publication) (earlier : EarlierDeliveries p)
    (frame : Frame) (word : Word) (output : Output) (rawReceipt : Pattern) (after : Nat)
    (field sub : String) (place : Place Pattern) (rest : Word)
    (selected : inspect p.interface frame.mode frame.subject word = .child sub place rest)
    (continue_ : (next : Frame) → (answer : Output) → Pattern → Nat → Except String (Delivery p next rest answer)) :
    Except String (Delivery p frame word output) := do
  let .visit tag enclosed tail := output.receipt | throw "field visit has no receipt"
  let .apply "PcVisit" [.apply portTag [],rawChild,rawTail] := rawReceipt | throw "invalid physical field receipt"
  let (expected,binders) ← port p frame.subject field
  unless tag == expected && portTag == expected do throw "visit receipt refers to a different named field"
  let childReceipt ← if binders == 0 then pure enclosed else
    match enclosed with
    | .binder body => pure body
    | _ => throw "binding visit did not reclose its child receipt"
  let child : Frame := ⟨sub,place.child,frame.fuel,0,frame.depth + binders⟩
  firstChecked "visit has no compatible child delivery and resumption in the caller's reads" (fun observed => do
    let enclosedRaw := if binders == 0 then observed.rawReceipt else
      Pattern.apply "PcBinder" [PrivateCalls.Queries.Ordered.GuestDepth.closeAt frame.depth 0 observed.rawReceipt]
    unless rawChild == enclosedRaw do throw "visit did not preserve the returned physical receipt"
    unless childReceipt == observed.output.receipt do throw "visit used a different child receipt"
    let witness ← sourceReply p earlier child observed
    match out : witness.outcome.2 with
    | .pending redex event =>
      unless tail == .empty && rawTail == .apply "PcEnd" [] do throw "interrupted visit has a continuation receipt"
      record p frame word output witness.through (witness.outcome.1,.pending redex event)
        (.childCut selected (out ▸ witness.source))
    | .answer value =>
      let next := {frame with
        subject := place.put value
        suffix := frame.suffix + 1
        fuel := frame.fuel - witness.outcome.1.length}
      let joined ← continue_ next {output with receipt := tail} rawTail witness.through
      record p frame word output joined.through (witness.outcome.1 ++ joined.outcome.1,joined.outcome.2)
        (.resume selected (out ▸ witness.source) joined.source)) (candidates p reader publication child after)

def rootCandidates (p : Program) (reader : Reader) (publication : Publication)
    (frame : Frame) (after : Nat) (occurrences : List (Witness × Pattern)) :
    List (Nat × Pattern × {occurrence : Witness × Pattern // occurrence ∈ occurrences}) :=
  publication.reads.flatMap fun access => do
    if after < access.eventIndex &&
        (reader.rootInput p frame.depth access.key).toOption == some frame.subject then
      access.replies.flatMap fun id => do
        let some (_,proof) := reader.roots[id]? | []
        let some answer := (reader.root p frame.depth id).toOption | []
        (occurrences.attach.filter (fun step => rootReplyKey p step.val == some answer)).map
          (fun step => (access.eventIndex,proof,step))
    else []

def rootHit (p : Program) (reader : Reader) (publication : Publication) (earlier : EarlierDeliveries p)
    (frame : Frame) (word : Word) (output : Output) (rawReceipt : Pattern) (after : Nat) (first : Witness × Pattern)
    (more : List (Witness × Pattern))
    (offered : inspect p.interface frame.mode frame.subject word = .root first more) :
    Except String (Delivery p frame word output) := do
  let available := rootCandidates p reader publication frame after (first :: more)
  match fuel : frame.fuel with
  | 0 =>
    let (atEvent,_,chosen) :: _ := available | throw "unpaid root attempt has no available occurrence"
    unless output.receipt == .empty && rawReceipt == .apply "PcEnd" [] do
      throw "unpaid root attempt has a paid receipt"
    record p frame word output atEvent ([],.pending frame.subject chosen.val.1)
      (by rw [fuel]; exact .cut offered chosen.property)
  | left + 1 =>
    let .root key tail := output.receipt | throw "paid root attempt has no occurrence receipt"
    let .apply "PcRoot" [rawKey,rawTail] := rawReceipt | throw "invalid physical root receipt"
    firstChecked "root attempt has no compatible occurrence and continuation in the caller's reads"
      (fun (event,proof,chosen) => do
        unless proof == rawKey && (rootReplyKey p chosen.val).any (·.2 == key) do
          throw "root attempt used a different occurrence"
        let next := {frame with subject := chosen.val.2, fuel := left, suffix := 0}
        let witnessed ← readReply p reader publication earlier next {output with receipt := tail} rawTail event
        record p frame word output witnessed.through (chosen.val.1 :: witnessed.outcome.1,witnessed.outcome.2)
          (by rw [fuel]; exact .root offered chosen.property witnessed.source)) available

def checkWord (p : Program) (reader : Reader) (publication : Publication) (earlier : EarlierDeliveries p)
    (frame : Frame) (output : Output) (rawReceipt : Pattern) (after : Nat) : (word : Word) →
    Except String (Delivery p frame word output)
  | [] => ready p frame output rawReceipt after
  | .field field sub :: rest => do
    match located : p.interface.locate frame.subject field with
    | none => throw "caller visited an absent field"
    | some place =>
      visit p reader publication earlier frame (.field field sub :: rest) output rawReceipt after
        field (sub.getD frame.mode) place rest
        ((inspect_iff ..).mpr (.child located))
        (fun next tail raw event => checkWord p reader publication earlier next tail raw event rest)
  | .guarded guard field sub :: rest => do
    match holds : test p.interface frame.subject guard with
    | some true =>
      match located : p.interface.locate frame.subject field with
      | none => throw "guard selected an absent field"
      | some place =>
        visit p reader publication earlier frame (.guarded guard field sub :: rest) output rawReceipt after
          field (sub.getD frame.mode) place rest
          ((inspect_iff ..).mpr (.guardHit holds located)) (suffix p reader publication earlier rest)
    | some false =>
      let next := {frame with suffix := frame.suffix + 1}
      let witnessed ← suffix p reader publication earlier rest next output rawReceipt after
      let proof : Delivers p.interface frame.fuel frame.mode frame.subject
          (.guarded guard field sub :: rest) witnessed.outcome.1 witnessed.outcome.2 :=
        delivers_of_inspect (by simp [inspect,holds]) witnessed.source
      return ⟨witnessed.outcome,proof,witnessed.observed,witnessed.through⟩
    | none => throw "caller guard has no observable field"
  | .root :: rest => do
    match roots : p.interface.roots frame.subject with
    | first :: more =>
      rootHit p reader publication earlier frame (.root :: rest) output rawReceipt after first more
        ((inspect_iff ..).mpr (.fire roots))
    | [] =>
      let completed := publication.completedMisses.find? (fun (event,key) =>
        after < event && (reader.rootInput p frame.depth key).toOption == some frame.subject)
      -- A neutral variable has a direct return clause in the scoped wire.
      let finished ← match completed with
        | some (event,_) => pure event
        | none =>
          if frame.suffix == 0 && rest.isEmpty && variableReturn p frame then pure after
          else throw "caller advanced past a root without its closed empty probe"
      let next := {frame with suffix := frame.suffix + 1}
      let witnessed ← suffix p reader publication earlier rest next output rawReceipt finished
      have closed : p.interface.closed frame.subject = true := rfl
      let proof : Delivers p.interface frame.fuel frame.mode frame.subject
          (.root :: rest) witnessed.outcome.1 witnessed.outcome.2 :=
        delivers_of_inspect (by simp [inspect,roots,closed]) witnessed.source
      return ⟨witnessed.outcome,proof,witnessed.observed,witnessed.through⟩
termination_by word => word.length

structure PublicReceipt (p : Program) (mode : String) (start : Pattern) where
  answer : PrivateCalls.Queries.Ordered.GuestDepth.Answer
  producer : CheckedPublication p
  complete : producer.output.pending = false
  observed : producer.output.answer.answer = answer
  source : PrivateCalls.Queries.Ordered.GuestDepth.Permitted p producer.frame.fuel mode start.eraseBinderMetadata producer.output.answer

def publicReceipts {p : Program} (mode : String) (start : Pattern)
    (last : Option PrivateCalls.Schedule.Finished) (checked : List (CheckedPublication p)) :
    (answers : List PrivateCalls.Queries.Ordered.GuestDepth.Answer) →
      Except String {receipts : List (PublicReceipt p mode start) // receipts.map (·.answer) = answers}
  | [] => pure ⟨[],rfl⟩
  | answer :: rest => do
    let some run := last | throw "published answer has no completed native table"
    unless run.closed do throw "published answer came from an interrupted native table"
    let eligible := fun (row : CheckedPublication p) =>
      row.native.caller = run.root.key ∧ run.table.beginEvent < row.native.eventIndex ∧
      row.native.eventIndex < run.endEvent ∧ row.native.answer ∈ run.root.answers ∧
      row.frame = ⟨mode,start.eraseBinderMetadata,row.frame.fuel,0,0⟩ ∧
      row.output.pending = false ∧ row.output.answer.answer = answer
    match found : checked.find? (fun row => decide (eligible row)) with
    | none => throw "published answer has no checked delivery at the completed native root"
    | some row => do
      let accepted := List.find?_some (p := fun candidate => decide (eligible candidate)) found
      let ⟨_,_,_,_,loaded,complete,observed⟩ : eligible row := of_decide_eq_true accepted
      let receipt : PublicReceipt p mode start := ⟨answer,row,complete,observed,by
        have exactMode : row.frame.mode = mode := congrArg Frame.mode loaded
        have exactInput : row.frame.subject = start.eraseBinderMetadata := congrArg Frame.subject loaded
        rw [← exactMode,← exactInput]
        exact row.entry_permitted (congrArg Frame.suffix loaded)⟩
      let tail ← publicReceipts mode start last checked rest
      return ⟨receipt :: tail.val,by simp [receipt,tail.property]⟩

structure Checked (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) where
  roots : PrivateCalls.Queries.Root.SharedTable.Checked p mode start demand limit
  publications : List (CheckedPublication p)
  delivered : List (PublicReceipt p mode start)
  answers : delivered.map (·.answer) = roots.evaluation.answer.report.answers

def verify (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) (wire : Json) :
    Except String (Checked p mode start demand limit) := do
  let [combined,events] := (← wire.getArr?).toList | throw "expected a schedule with caller evidence"
  let [report,terms] := (← combined.getArr?).toList | throw "expected answers and caller terms"
  let [guest,rootRows,_roles,_callerRows,dag] := (← terms.getArr?).toList | throw "invalid caller evidence layout"
  let inlineTerms := Json.arr #[guest,rootRows,dag]
  let roots ← PrivateCalls.Queries.Root.SharedTable.verify p mode start demand limit (.arr #[.arr #[report,inlineTerms],events])
  let reader ← PrivateCalls.Queries.Ordered.CallerReadback.read mode terms
  let tape := roots.evaluation.schedule.events.toArray
  let probes := roots.evaluation.state.finished.filter (!·.outermost)
  for (table,depth) in roots.tables.zipIdx do
    let frame ← reader.frame p 0 table.run.root.key
    unless frame.mode == mode && frame.subject == start.eraseBinderMetadata &&
        frame.suffix == 0 && frame.fuel == depth do
      throw "native evaluation loaded a different source frame"
  let mut checked : Array (CheckedPublication p) := #[]
  for table in roots.tables do
    let responses ← publications reader.guest table.run tape probes
    let mut earlier : EarlierDeliveries p := ∅
    for native in responses do
      let frame ← reader.localFrame p native.caller
      let some raw := reader.replies[native.answer]? | throw "native evaluator reply has no payload"
      let output ← raw.read p frame.depth
      let delivery ← checkWord p reader native earlier frame output raw.receipt native.activation (frame.word p)
        |>.mapError fun why =>
        s!"caller {frame.mode}, suffix {frame.suffix}, depth {frame.depth}, guest allowance {frame.fuel}, event {native.eventIndex}: {why}"
      let posted : CheckedPublication p := ⟨native,frame,output,delivery⟩
      earlier := earlier.insert native.answer (posted :: earlier.getD native.answer [])
      checked := checked.push posted
  let last := roots.evaluation.answer.checkpoint.bind (fun c => roots.tables[c.1]?.map (·.run))
  let delivered ← publicReceipts mode start last checked.toList roots.evaluation.answer.report.answers
  return ⟨roots,checked.toList,delivered.val,delivered.property⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerDelivery
