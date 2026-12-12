module

public import Mettapedia.Data.List.NatSums
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.CallerDelivery
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.CallerPlan

import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.ActivationReadback
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.CallerPlan

/-! # Exact actions and work cuts of native caller activations

Replay freezes each table's visible replies at the poll. The compiled
clause plan predicts the full caller scan from this snapshot, including
premise reads and failed candidates that produce no reply. A probe
contributes its separately replayed share of the native work. A denied
charge or an interrupted probe ends the executed prefix. Later attempts
can read the table while unwinding, with no paid work or reply delivery.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerScans

open Mettapedia.Data.List (sum_le_mul sum_map_le_of_mem)
open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationLocalWords (Program)
open Control.AuthoredEvaluation (AnswerDemand)
open PrivateCalls.Queries.Ordered.CallerReadback (Frame Output Reader)
open PrivateCalls.Queries.Ordered.CallerPlan (Action Context Snapshot WorkCertificate scan certifySourceWork
  scan_retained
  visiblePublications visibleWork visibleWeight publicationMem)
open PrivateCalls.Queries.Root.IsolatedProbe (Probe workCap)
open PrivateCalls.Schedule (Event Finished Key)
open PrivateCalls.Queries.Root.ActivationReadback (require)

inductive Observed where
  | tick
  | denied
  | read (key : Key) (replies : List Nat)
  | probe (run : Finished)
  | publish (answer : Nat)

def Observed.callerWork : Observed → Nat
  | .tick => 1
  | _ => 0

def Observed.probeWork : Observed → Nat
  | .probe run => run.work - run.table.prior
  | _ => 0

def Observed.work (event : Observed) : Nat := event.callerWork + event.probeWork

def Observed.interrupts : Observed → Bool
  | .denied => true
  | .probe run => !run.closed
  | _ => false

def Observed.unwinds : Observed → Bool
  | .denied | .read .. => true
  | .probe run => !run.closed && run.work == run.table.prior
  | .tick | .publish _ => false

structure Activation where
  poll : Nat
  slot : Nat
  before : Nat
  counts : Array Nat
  events : List Observed := []
  work : Nat := 0

def Activation.complete (activation : Activation) : Bool := !activation.events.any Observed.interrupts

def close (activation : Activation) (spent : Nat) : Activation :=
  {activation with events := activation.events.reverse, work := spent - activation.before}

def append (activation : Option Activation) (event : Observed) : Option Activation :=
  activation.map fun a => {a with events := event :: a.events}

def record (run : Finished) (tape : Array Event) (probes : Std.HashMap Nat Finished) :
    Except String (List Activation) := do
  let mut depth := 0
  let mut spent := run.table.prior
  let mut counts := Array.replicate run.table.entries.size 0
  let mut current : Option Activation := none
  let mut result := #[]
  for (event,offset) in (tape.extract run.table.beginEvent (run.endEvent + 1)).toList.zipIdx do
    let index := run.table.beginEvent + offset
    match event with
    | .openTable =>
      if depth == 1 then
        let some probe := probes[index]? | throw "caller opened a table without a checked probe"
        current := append current (.probe probe)
      depth := depth + 1
    | .finish .. =>
      if depth == 1 then
        if let some previous := current then result := result.push (close previous spent)
        current := none
      depth := depth - 1
    | .poll slot =>
      if depth == 1 then
        if let some previous := current then result := result.push (close previous spent)
        current := some {poll := index,slot,before := spent,counts}
    | .drain =>
      if depth == 1 then
        if let some previous := current then result := result.push (close previous spent)
        current := none
    | .tick true =>
      spent := spent + 1
      if depth == 1 then current := append current .tick
    | .tick false => if depth == 1 then current := append current .denied
    | .request _ key => if depth == 1 then current := append current (.read key [])
    | .read slot seen =>
      if depth == 1 then
        let some request := run.table.entries[slot]? | throw "caller read has no native slot"
        current := append current (.read request.key (request.answers.take seen))
    | .yield slot answer =>
      if depth == 1 then
        counts := counts.modify slot Nat.succ
        current := append current (.publish answer)
  return result.toList

def agrees (p : Program) (reader : Reader) (frame : Frame) : Action → Observed → Bool
  | .tick,.tick => true
  | .eval expected wanted,.read key found =>
    (reader.frame p expected.depth key).toOption == some expected && wanted == found
  | .guest depth subject wanted,.read key found =>
    (reader.rootInput p depth key).toOption == some subject && wanted == found
  | .probe depth subject empty,.probe run =>
    (reader.rootInput p depth run.root.key).toOption == some subject &&
      run.closed && run.root.answers.isEmpty == empty
  | .publish expected,.publish id =>
    (reader.output p frame.depth id).toOption == some expected
  | _,_ => false

def denies (p : Program) (reader : Reader) : Action → Observed → Bool
  | .tick,.denied => true
  | .probe depth subject _,.probe run =>
    (reader.rootInput p depth run.root.key).toOption == some subject && !run.closed
  | _,_ => false

private theorem denies_work {p : Program} {reader : Reader} {action : Action} {event : Observed}
    (cut : denies p reader action event = true) : event.work = event.probeWork := by
  cases action <;> cases event <;> simp [denies,Observed.work,Observed.callerWork] at cut ⊢

private theorem denies_publication {p : Program} {reader : Reader} {action : Action} {event : Observed}
    (cut : denies p reader action event = true) (answer : Nat) : event ≠ .publish answer := by
  intro same
  subst event
  cases action <;> cases cut

private theorem unwind_step_work {event : Observed} (quiet : event.unwinds = true) : event.work = 0 := by
  cases event <;> simp_all [Observed.unwinds,Observed.work,Observed.callerWork,Observed.probeWork]

theorem unwind_work {events : List Observed} (quiet : events.all Observed.unwinds = true) :
    (events.map Observed.work).sum = 0 := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    obtain ⟨step,later⟩ := Bool.and_eq_true_iff.mp quiet
    simp [unwind_step_work step,ih later]

private theorem agrees_work {p : Program} {reader : Reader} {frame : Frame}
    {planned : Action} {observed : Observed} (same : agrees p reader frame planned observed = true) :
    observed.work = planned.callerWork + observed.probeWork := by
  cases planned <;> cases observed <;> first | rfl | cases same

private theorem work_of_trace {p : Program} {reader : Reader} {frame : Frame}
    {planned : List Action} {observed : List Observed}
    (matched : List.Forall₂ (fun wanted found => agrees p reader frame wanted found = true) planned observed) :
    (observed.map Observed.work).sum =
      (planned.map Action.callerWork).sum + (observed.map Observed.probeWork).sum := by
  induction matched with
  | nil => rfl
  | cons head _ tail =>
    simp only [List.map_cons,List.sum_cons,agrees_work head,tail]
    omega

def Observed.describe : Observed → String
  | .tick => "work tick"
  | .denied => "denied work tick"
  | .read key replies => s!"read at mode {key.mode} with {replies.length} replies"
  | .probe run => s!"probe with {run.root.answers.length} replies"
  | .publish id => s!"publication {id}"

/-- Match the separately replayed probe by its opening event. Scoped beta
has a fixed allowance, so its rigid readback and lexical readback can use
the same bound. -/
def certifyWork (p : Program) (probes : List (Probe p)) :
    (planned : Action) → (observed : Observed) → Except String (PLift (observed.work ≤ planned.workBound p))
  | .probe _ subject _,.probe run => do
    let some probe := probes.find? (fun item => item.beginEvent == run.table.beginEvent)
      | throw "caller probe has no certified work"
    if charged : run.work - run.table.prior = probe.work then
      if scope : probe.input = subject ∨ (PrivateCalls.Queries.Ordered.GuestDepth.betaNames p).isSome = true then
        have same : workCap p probe.input = workCap p subject := by
          rcases scope with rfl | beta
          · rfl
          · simp [workCap,beta]
        return ⟨by simpa [Observed.work,Observed.callerWork,Observed.probeWork,Action.workBound,charged,same]
          using probe.workBounded⟩
      else throw "caller probe bound refers to a different source subject"
    else throw "caller probe work differs from its isolated certificate"
  | planned,observed =>
    if bounded : observed.work ≤ planned.workBound p then pure ⟨bounded⟩
    else throw "caller action exceeds its work allowance"

def compare (p : Program) (reader : Reader) (frame : Frame) (probes : List (Probe p)) :
    (index : Nat) → (planned : List Action) → (observed : List Observed) →
    Except String (PLift (List.Forall₂ (fun wanted found => agrees p reader frame wanted found = true) planned observed ∧
      (observed.map Observed.work).sum ≤ (planned.map (Action.workBound p)).sum))
  | _,[],[] => .ok ⟨.nil,Nat.le_refl _⟩
  | index,wanted :: later,found :: rest => do
    if same : agrees p reader frame wanted found = true then
      let paid ← certifyWork p probes wanted found
      let verified ← compare p reader frame probes (index+1) later rest
      return ⟨.cons same verified.down.1,Nat.add_le_add paid.down verified.down.2⟩
    else throw s!"action {index}: planned {repr wanted}, observed {found.describe}"
  | index,[],found :: _ => .error s!"action {index}: unexpected {found.describe} after the planned scan"
  | index,wanted :: _,[] => .error s!"action {index}: complete activation omits {repr wanted}"

/-- The first denied operation must match the next planned action.
A nested probe may have paid work of its own before it stops. -/
structure Interruption (p : Program) (reader : Reader) (frame : Frame)
    (planned : List Action) (observed : List Observed) where
  prefixPlan : List Action
  next : Action
  later : List Action
  prefixJournal : List Observed
  denied : Observed
  unwind : List Observed
  planSplit : planned = prefixPlan ++ next :: later
  journalSplit : observed = prefixJournal ++ denied :: unwind
  executed : List.Forall₂ (fun wanted found => agrees p reader frame wanted found = true)
    prefixPlan prefixJournal
  stopped : denies p reader next denied = true
  quiet : unwind.all Observed.unwinds = true
  workBounded : (observed.map Observed.work).sum ≤ (planned.map (Action.workBound p)).sum

theorem Interruption.work_eq {p : Program} {reader : Reader} {frame : Frame} {planned observed}
    (cut : Interruption p reader frame planned observed) :
    (observed.map Observed.work).sum = (cut.prefixPlan.map Action.callerWork).sum +
      (cut.prefixJournal.map Observed.probeWork).sum + cut.denied.probeWork := by
  calc
    _ = ((cut.prefixJournal ++ cut.denied :: cut.unwind).map Observed.work).sum :=
      congrArg (fun events : List Observed => (events.map Observed.work).sum) cut.journalSplit
    _ = _ := by
      simp [work_of_trace cut.executed,denies_work cut.stopped,unwind_work cut.quiet]

theorem Interruption.noLatePublication {p : Program} {reader : Reader} {frame : Frame} {planned observed}
    (cut : Interruption p reader frame planned observed) (answer : Nat) :
    Observed.publish answer ∉ cut.unwind := by
  intro found
  have quiet := List.all_eq_true.mp cut.quiet (Observed.publish answer) found
  cases quiet

theorem Interruption.publication_iff {p : Program} {reader : Reader} {frame : Frame} {planned observed}
    (cut : Interruption p reader frame planned observed) (answer : Nat) :
    Observed.publish answer ∈ observed ↔ Observed.publish answer ∈ cut.prefixJournal := by
  calc
    _ ↔ Observed.publish answer ∈ cut.prefixJournal ++ cut.denied :: cut.unwind :=
      Iff.of_eq (congrArg (Observed.publish answer ∈ ·) cut.journalSplit)
    _ ↔ _ := by simp [(denies_publication cut.stopped answer).symm,cut.noLatePublication answer]

def compareCut (p : Program) (reader : Reader) (frame : Frame) (probes : List (Probe p)) :
    (index : Nat) → (planned : List Action) → (observed : List Observed) →
    Except String (Interruption p reader frame planned observed)
  | index,wanted :: later,found :: rest => do
    if stopped : denies p reader wanted found = true then
      if quiet : rest.all Observed.unwinds = true then
        let paid ← certifyWork p probes wanted found
        have bounded := paid.down.trans (Nat.le_add_right (wanted.workBound p) (later.map (Action.workBound p)).sum)
        return ⟨[],wanted,later,[],found,rest,rfl,rfl,.nil,stopped,quiet,by simpa [unwind_work quiet] using bounded⟩
      else throw s!"action {index}: paid work or publication after the denial"
    else if same : agrees p reader frame wanted found = true then
      let paid ← certifyWork p probes wanted found
      let cut ← compareCut p reader frame probes (index+1) later rest
      return {cut with
        prefixPlan := wanted :: cut.prefixPlan
        prefixJournal := found :: cut.prefixJournal
        planSplit := congrArg (wanted :: ·) cut.planSplit
        journalSplit := congrArg (found :: ·) cut.journalSplit
        executed := .cons same cut.executed
        workBounded := Nat.add_le_add paid.down cut.workBounded}
    else throw s!"action {index}: planned {repr wanted}, observed {found.describe}"
  | index,[],_ => .error s!"action {index}: interrupt after the planned scan"
  | index,_,[] => .error s!"action {index}: missing denial in the caller scan"

structure PlannedActivation (p : Program) (reader : Reader) where
  run : Finished
  activation : Activation
  frame : Frame
  script : List Action
  earlier : List Output
  planned : scan ⟨p,reader,⟨run.table.entries,activation.counts⟩⟩ frame = .ok script
  clock : (activation.events.map Observed.work).sum = activation.work
  sourceWork : WorkCertificate p frame script

structure CheckedActivation (p : Program) (reader : Reader) extends PlannedActivation p reader where
  completed : activation.complete = true
  matched : List.Forall₂ (fun wanted found => agrees p reader frame wanted found = true)
    (visiblePublications earlier script) activation.events
  workBounded : activation.work ≤ (script.map (Action.workBound p)).sum

structure CheckedInterruption (p : Program) (reader : Reader) (limit : Nat)
    extends PlannedActivation p reader where
  cut : Interruption p reader frame (visiblePublications earlier script) activation.events
  exhausted : activation.before + activation.work = limit

theorem CheckedInterruption.work_eq {p : Program} {reader : Reader} {limit : Nat}
    (checked : CheckedInterruption p reader limit) :
    checked.activation.work = (checked.cut.prefixPlan.map Action.callerWork).sum +
      (checked.cut.prefixJournal.map Observed.probeWork).sum + checked.cut.denied.probeWork :=
  checked.clock.symm.trans checked.cut.work_eq

theorem CheckedInterruption.work_le_plan {p : Program} {reader : Reader} {limit : Nat}
    (checked : CheckedInterruption p reader limit) : checked.activation.work ≤ (checked.script.map (Action.workBound p)).sum := by
  rw [← visibleWeight (Action.workBound p) (fun _ => rfl) checked.earlier checked.script]
  exact checked.clock.symm.le.trans checked.cut.workBounded

theorem CheckedInterruption.work_le_source {p : Program} {reader : Reader} {limit : Nat}
    (checked : CheckedInterruption p reader limit) : checked.activation.work ≤ checked.sourceWork.bound :=
  checked.work_le_plan.trans checked.sourceWork.work_le

theorem CheckedInterruption.limit_le_source {p : Program} {reader : Reader} {limit : Nat}
    (checked : CheckedInterruption p reader limit) :
    limit ≤ checked.activation.before + checked.sourceWork.bound := calc
  limit = checked.activation.before + checked.activation.work := checked.exhausted.symm
  _ ≤ checked.activation.before + checked.sourceWork.bound := Nat.add_le_add_left checked.work_le_source _

theorem CheckedActivation.work_le_source {p : Program} {reader : Reader} (checked : CheckedActivation p reader) :
    checked.activation.work ≤ checked.sourceWork.bound :=
  checked.workBounded.trans checked.sourceWork.work_le

theorem CheckedActivation.work_eq {p : Program} {reader : Reader} (checked : CheckedActivation p reader) :
    checked.activation.work =
      (checked.script.map Action.callerWork).sum + (checked.activation.events.map Observed.probeWork).sum := by
  rw [← visibleWork checked.earlier checked.script]
  exact checked.clock.symm.trans (work_of_trace checked.matched)

private theorem findAction {p : Program} {reader : Reader} {frame : Frame} {action : Action}
    {planned : List Action} {observed : List Observed}
    (matched : List.Forall₂ (fun wanted found => agrees p reader frame wanted found = true) planned observed)
    (member : action ∈ planned) : ∃ event ∈ observed, agrees p reader frame action event = true := by
  induction matched with
  | nil => simp at member
  | cons same _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_,by simp,same⟩
    · obtain ⟨event,inTail,agrees'⟩ := ih later
      exact ⟨event,List.mem_cons_of_mem _ inTail,agrees'⟩

theorem CheckedActivation.returns {p : Program} {reader : Reader} (checked : CheckedActivation p reader)
    {out : Output} (planned : .publish out ∈ checked.script) :
    out ∈ checked.earlier ∨ ∃ id, Observed.publish id ∈ checked.activation.events ∧
      reader.output p checked.frame.depth id = .ok out := by
  rcases (publicationMem checked.earlier checked.script out).mp (.inr planned) with earlier | planned
  · exact .inl earlier
  · obtain ⟨event,member,same⟩ := findAction checked.matched planned
    cases event <;> simp [agrees] at same
    case publish id =>
      refine .inr ⟨id,member,?_⟩
      cases decoded : reader.output p checked.frame.depth id <;> simp [decoded,Except.toOption] at same
      simp [same]

/-- Full reply prefixes retained by a finished table. -/
def finalSnapshot (run : Finished) : Snapshot :=
  ⟨run.table.entries,run.table.entries.map (·.answers.length)⟩

/-- The last checked scan of a drained caller remains exact in the final
table. Every publication it calls for is among the caller's final replies. -/
structure SettledCaller (p : Program) (reader : Reader) where
  last : CheckedActivation p reader
  closed : last.run.closed = true
  entry : PrivateCalls.Schedule.Request
  stored : last.run.table.entries[last.activation.slot]? = some entry
  replies : List Output
  decoded : entry.answers.mapM (reader.output p last.frame.depth) = .ok replies
  finalScan : scan ⟨p,reader,finalSnapshot last.run⟩ last.frame = .ok last.script
  publishes : ∀ value, Action.publish value ∈ last.script → value ∈ replies

def SettledCaller.address {p : Program} {reader : Reader} (caller : SettledCaller p reader) : Nat × Nat × Key :=
  (caller.last.run.table.beginEvent,caller.last.activation.slot,caller.entry.key)

def SettledCaller.finalContext {p : Program} {reader : Reader} (caller : SettledCaller p reader) : Context :=
  ⟨p,reader,finalSnapshot caller.last.run⟩

def closedCallerSlots (guest : Nat) (tables : List Finished) : List (Nat × Nat × Key) :=
  tables.flatMap fun run =>
    if run.closed then run.table.entries.toList.zipIdx.filterMap fun (entry,slot) =>
      if entry.key.mode == guest then none else some (run.table.beginEvent,slot,entry.key)
    else []

def settleCaller {p : Program} {reader : Reader} (last : CheckedActivation p reader) :
    Except String (SettledCaller p reader) := do
  let ⟨closed⟩ ← require (last.run.closed = true) "final caller scan belongs to an interrupted table"
  let snapshot := finalSnapshot last.run
  let final : Context := ⟨p,reader,snapshot⟩
  let ⟨retained⟩ ← require (∀ action ∈ last.script, final.retainsRead action)
    "last caller scan missed a publication of one of its producers"
  let finalScan := scan_retained snapshot last.planned retained
  match stored : last.run.table.entries[last.activation.slot]? with
  | none => throw "final caller scan has no registered slot"
  | some entry =>
    match decoded : entry.answers.mapM (reader.output p last.frame.depth) with
    | .error reason => throw reason
    | .ok replies =>
      let included : Action → Bool
        | .publish value => replies.contains value
        | _ => true
      let ⟨closedReplies⟩ ← require (∀ action ∈ last.script, included action = true)
        "drained caller lost a publication of its final clause scan"
      return ⟨last,closed,entry,stored,replies,decoded,finalScan,
        fun value produced => by simpa [included] using closedReplies (.publish value) produced⟩

inductive ActivationInput where
  | caller (frame : Frame)
  | guest (subject : Pattern)
  deriving DecidableEq, Repr

def ActivationInput.workCap (p : Program) : ActivationInput → Except String Nat
  | .caller frame => PrivateCalls.Queries.Ordered.CallerPlan.sourceWorkBound p frame
  | .guest subject => .ok (PrivateCalls.Queries.Root.SharedTable.activationWorkCap p subject)

structure ActivationCost (p : Program) where
  input : ActivationInput
  paid : Nat
  cap : Nat
  fromSource : input.workCap p = .ok cap
  bounded : paid ≤ cap

structure TableWork (p : Program) where
  run : Finished
  activations : List (ActivationCost p)
  clock : (activations.map ActivationCost.paid).sum = run.work - run.table.prior
  polls : activations.length = run.table.pollCount
  agenda : run.table.pollCount + run.table.queue.length ≤ run.table.pollBound

def TableWork.activationCap {p : Program} (checked : TableWork p) : Nat :=
  ((checked.activations.map ActivationCost.cap).max?).getD 0

def TableWork.spent {p : Program} (checked : TableWork p) : Nat :=
  checked.run.work - checked.run.table.prior

def TableWork.bound {p : Program} (checked : TableWork p) : Nat :=
  checked.run.table.pollBound * checked.activationCap

/-- Every checked poll charges its own authored bound. The native agenda
    bounds how often those polls can recur, including an unpaid poll at a cut. -/
theorem TableWork.work_le {p : Program} (checked : TableWork p) :
    checked.spent ≤ checked.bound := by
  have charged := sum_le_mul ActivationCost.paid checked.activations checked.activationCap
    (fun cost present => cost.bounded.trans (List.le_max?_getD_of_mem (List.mem_map_of_mem present)))
  have polls := (Nat.le_add_right checked.run.table.pollCount _).trans checked.agenda
  rw [TableWork.spent,← checked.clock]
  exact charged.trans (Nat.mul_le_mul_right _ (checked.polls.le.trans polls))

theorem TableWork.work_le_of_caps {p : Program} (checked : TableWork p) {requests publications perPoll : Nat}
    (registered : checked.run.table.entries.size ≤ requests)
    (published : checked.run.table.publicationCount ≤ publications)
    (activation : checked.activationCap ≤ perPoll) :
    checked.spent ≤ requests * (publications + 1) * perPoll :=
  checked.work_le.trans (Nat.mul_le_mul
    (Nat.mul_le_mul registered (Nat.succ_le_succ published)) activation)

/-- To lift a bound over authored input support, each replayed activation
    supplies both its input and the equation computing its cap. -/
theorem TableWork.activationCap_le {p : Program} (checked : TableWork p) {cap : Nat}
    (covered : ∀ cost ∈ checked.activations, ∀ bound,
      cost.input.workCap p = .ok bound → bound ≤ cap) : checked.activationCap ≤ cap := by
  unfold TableWork.activationCap
  cases largest : (checked.activations.map ActivationCost.cap).max? with
  | none => exact Nat.zero_le _
  | some max =>
    obtain ⟨cost,inTable,rfl⟩ := List.mem_map.mp (List.max?_mem largest)
    exact covered cost inTable _ cost.fromSource

def prepare (p : Program) (reader : Reader) (run : Finished) (activation : Activation) (key : Key) :
    Except String (PlannedActivation p reader) := do
  let frame ← reader.localFrame p key
  let some request := run.table.entries[activation.slot]? | throw "caller activation has no key"
  let earlier ← (request.answers.take (activation.counts[activation.slot]?.getD 0)).mapM
    (reader.output p frame.depth)
  let context : Context := ⟨p,reader,⟨run.table.entries,activation.counts⟩⟩
  match planned : scan context frame with
  | .error reason => throw reason
  | .ok script =>
    if clock : (activation.events.map Observed.work).sum = activation.work then
      let sourceWork ← certifySourceWork context planned
      return ⟨run,activation,frame,script,earlier,planned,clock,sourceWork⟩
    else throw "caller work disagrees with the activation clock"

structure Checked (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) where
  deliveries : PrivateCalls.Queries.Ordered.CallerDelivery.Checked p mode start demand limit
  reader : Reader
  activations : List (CheckedActivation p reader)
  interrupted : List (CheckedInterruption p reader limit)
  settled : List (SettledCaller p reader)
  settledCoverage : settled.map SettledCaller.address =
    closedCallerSlots reader.guest (deliveries.roots.tables.map (·.run))
  work : List (TableWork p)
  countedDepths : work.length = (PrivateCalls.Schedule.State.outermostReceipts deliveries.roots.evaluation.state).length
  journalClock : (work.map TableWork.spent).sum = deliveries.roots.evaluation.answer.work

theorem Checked.journal_work_le {p mode start demand limit} (checked : Checked p mode start demand limit) :
    checked.deliveries.roots.evaluation.answer.work ≤ (checked.work.map TableWork.bound).sum := by
  rw [← checked.journalClock]
  exact sum_map_le_of_mem checked.work (fun charged _ => charged.work_le)

theorem Checked.caller_settled {p mode start demand limit} (checked : Checked p mode start demand limit)
    {opened slot : Nat} {key : Key}
    (registered : (opened,slot,key) ∈ closedCallerSlots checked.reader.guest (checked.deliveries.roots.tables.map (·.run))) :
    ∃ caller ∈ checked.settled, caller.address = (opened,slot,key) := by
  rw [← checked.settledCoverage] at registered
  exact List.mem_map.mp registered

theorem Checked.finished_with_slack {p mode start demand limit} (checked : Checked p mode start demand limit)
    (initial : checked.deliveries.roots.evaluation.schedule.inheritedCut = false)
    (slack : checked.deliveries.roots.evaluation.schedule.prior +
      (checked.work.map TableWork.bound).sum < limit)
    {run : Finished} (reported : run ∈ checked.deliveries.roots.evaluation.state.finished) :
    run.closed = true :=
  checked.deliveries.roots.evaluation.schedule.finished_with_slack initial
    ((Nat.add_le_add_left checked.journal_work_le _).trans_lt slack) reported

def verify (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) (wire : Json) :
    Except String (Checked p mode start demand limit) := do
  let [combined,_] := (← wire.getArr?).toList | throw "expected a caller scan tape"
  let [_,terms] := (← combined.getArr?).toList | throw "expected the caller dictionary"
  let deliveries ← PrivateCalls.Queries.Ordered.CallerDelivery.verify p mode start demand limit wire
  let reader ← PrivateCalls.Queries.Ordered.CallerReadback.read mode terms
  let tape := deliveries.roots.evaluation.schedule.events.toArray
  let probes := (deliveries.roots.evaluation.state.finished.filter (!·.outermost)).foldl
    (fun (map : Std.HashMap Nat Finished) run => map.insert run.table.beginEvent run) ∅
  let mut checked := #[]
  let mut interrupted := #[]
  let mut settled := #[]
  let mut work := #[]
  for table in deliveries.roots.tables do
    let mut lastScans := Array.replicate table.run.table.entries.size
      (none : Option (CheckedActivation p reader))
    let mut costs := (table.charges.map fun charge =>
      (⟨.guest charge.input,charge.ticks,PrivateCalls.Queries.Root.SharedTable.activationWorkCap p charge.input,
        rfl,deliveries.roots.semantics.chargeWork charge⟩ : ActivationCost p)).toArray
    for activation in ← record table.run tape probes do
      let some request := table.run.table.entries[activation.slot]? | throw "scheduled caller has no request"
      if request.key.mode != reader.guest then
        let explain := fun reason => s!"caller scan at poll {activation.poll}, slot {activation.slot}: {reason}"
        let plan ← (prepare p reader table.run activation request.key).mapError explain
        let visible := visiblePublications plan.earlier plan.script
        if completed : plan.activation.complete = true then
          let found ← (compare p reader plan.frame deliveries.roots.probes 0 visible plan.activation.events).mapError explain
          have bounded : plan.activation.work ≤ (plan.script.map (Action.workBound p)).sum := by
            rw [← visibleWeight (Action.workBound p) (fun _ => rfl) plan.earlier plan.script]
            exact plan.clock.symm.le.trans found.down.2
          let checkedScan : CheckedActivation p reader := ⟨plan,completed,found.down.1,bounded⟩
          checked := checked.push checkedScan
          lastScans := lastScans.set! activation.slot (some checkedScan)
          costs := costs.push ⟨.caller plan.frame,plan.activation.work,plan.sourceWork.bound,
            plan.sourceWork.source,bounded.trans plan.sourceWork.work_le⟩
        else
          let cut ← (compareCut p reader plan.frame deliveries.roots.probes 0 visible plan.activation.events).mapError explain
          if exhausted : plan.activation.before + plan.activation.work = limit then
            let cutRecord : CheckedInterruption p reader limit := ⟨plan,cut,exhausted⟩
            interrupted := interrupted.push cutRecord
            costs := costs.push ⟨.caller cutRecord.frame,cutRecord.activation.work,cutRecord.sourceWork.bound,
              cutRecord.sourceWork.source,cutRecord.work_le_source⟩
          else throw (explain "caller stopped before the work allowance was exhausted")
    if table.run.closed then
      for (entry,slot) in table.run.table.entries.toList.zipIdx do
        if entry.key.mode != reader.guest then
          let some (some last) := lastScans[slot]? | throw "drained caller has no completed scan"
          settled := settled.push (← settleCaller last)
    let activations := costs.toList
    if clock : (activations.map ActivationCost.paid).sum = table.run.work - table.run.table.prior then
      if counted : activations.length = table.run.table.pollCount then
        work := work.push ⟨table.run,activations,clock,counted,table.agenda⟩
      else throw "caller and guest charges do not cover every table poll"
    else throw "caller and guest charges do not account for the table clock"
  let charged := work.toList
  if clock : (charged.map TableWork.spent).sum = deliveries.roots.evaluation.answer.work then
    let ⟨inventory⟩ ← require (settled.toList.map SettledCaller.address =
      closedCallerSlots reader.guest (deliveries.roots.tables.map (·.run)))
      "final scans do not cover the drained caller registry"
    let ⟨depths⟩ ← require (charged.length = (PrivateCalls.Schedule.State.outermostReceipts deliveries.roots.evaluation.state).length)
      "caller work does not cover the ordered query depths"
    return ⟨deliveries,reader,checked.toList,interrupted.toList,settled.toList,inventory,charged,depths,clock⟩
  else throw "outer tables do not account for the full journal clock"

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.CallerScans
