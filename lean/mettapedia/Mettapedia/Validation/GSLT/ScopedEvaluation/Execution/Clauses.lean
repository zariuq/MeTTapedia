module

public import Mettapedia.Validation.GSLT.ScopedEvaluation.ClauseSchedule
public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.OrderedReplies
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda
public import Mettapedia.Tools.Formats.GSLT.ScopedOperands
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.CallerScans
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Clock
import all Mettapedia.Tools.Formats.GSLT.ScopedOperands

/-! # Executing a certified private clause schedule

The compiled instructions run over the native table's reply prefixes.
Head and reply patterns read the wire operands, and a nested search
walks the replies in their observed order. It charges before matching a
reply and retries with the original enclosing bindings. Deterministic
judgments use their own compiled clauses. The negative probe is supplied
by the independently qualified guest-root interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.Clauses

open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.PatternTreeSize (nodes)
open Control.AuthoredEvaluation (AnswerDemand)
open PrivateCalls.Queries.Ordered.CallerReadback (Frame RawOutput Output Reader)
open PrivateCalls.Queries.Ordered.CallerPlan (Action Context)
open PrivateCalls.Execution.ClauseSchedule (Clause Premise Verified)
open PrivateCalls.Queries.Ordered.CallerScans (PlannedActivation CheckedActivation CheckedInterruption SettledCaller
  Observed agrees Interruption)
open PrivateCalls.Execution.Operands (Environment Operand resolve matchOperands openedLevel)
open PrivateCalls.Schedule (Key Finished)
open PrivateCalls.Queries.Ordered.GuestDepth (ScopeView subjectAt)
open PrivateCalls.Schedule (Clock)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling (forEachPaid)

def arguments (premise : Premise) (env : Environment) : Except String (List Operand) :=
  premise.inputs.mapM (resolve env)

def test (premise : Premise) (values : List Operand) : Except String Bool := do
  let [a,b] := values | throw "compiled check has the wrong operand width"
  if premise.predicate == "=" then pure (a == b)
  else if premise.predicate == "/=" then pure (a != b)
  else throw "unqualified comparison in evaluator clause"

def close (values : List Operand) : Except String (List Operand) := do
  let [.term name,.term body] := values | throw "compiled close requires a name and a term"
  let some level := openedLevel name | throw "compiled close does not name an opened level"
  pure [.term (PrivateCalls.Queries.Ordered.GuestDepth.closeAt level 0 body)]

inductive Operation where
  | action (instruction : Action)
  | read (mode : Nat) (operands : List Operand) (source : Action)
  | post (answer : Nat) (source : Output)
  | denied
  | interruptedProbe (depth : Nat) (subject : Pattern) (inherited : Bool)
  deriving Repr, DecidableEq

structure Meter extends Clock where
  caller : Nat
  replies : List Nat
  visible : Nat
  probes : List Finished := []

structure ScanState where
  events : Array Operation := #[]
  meter : Option Meter := none

abbrev ScanM := StateT ScanState (Except String)

def record (event : Operation) : ScanM Unit :=
  modify fun state => {state with events := state.events.push event}

def charge : ScanM Bool := fun state =>
  match state.meter with
  | none => .ok (true,{state with events := state.events.push (.action .tick)})
  | some meter =>
    let (allowed,clock) := meter.toClock.charge
    let event := if allowed then Operation.action .tick else .denied
    .ok (allowed,{state with meter := some {meter with toClock := clock}, events := state.events.push event})

/-- The operations used by a clause body after the driver starts its
activation. A demand captures a reply list before its continuation runs. -/
structure BodyOperations (m : Type → Type) where
  charge : m Bool
  denied : m Bool
  demand : Premise → List Operand → m (Nat × List Nat)
  reply : Nat → Nat → m (List Operand)
  miss : Pattern → m Bool
  publish : List Operand → m Unit

/-- Like the emitted `break`, the first refused charge leaves the
remaining replies of this loop untouched. The encompassing body can
still attempt its own operations. -/
private theorem forEachPaid_denied (attempt : Nat → ScanM Unit) (ids : List Nat)
    {state : ScanState} {meter : Meter} (hasMeter : state.meter = some meter) (denied : meter.denied = true) :
    (forEachPaid charge attempt ids).run state = .ok ((),
      if ids.isEmpty then state else {state with events := state.events.push .denied}) := by
  cases ids with
  | nil => rfl
  | cons id later =>
    have clock := Clock.charge_denied (clock := meter.toClock) denied
    simp [forEachPaid,charge,hasMeter,clock,StateT.run,StateT.bind,StateT.pure,bind,Except.bind,pure,Except.pure]

def directPremises {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] [MonadExceptOf String m]
    (invoke : String → List Operand → m (Option (List Operand))) (mode : String) :
    List Premise → Environment → m (Option Environment)
  | [],env => pure (some env)
  | premise :: rest,env => do
    let args ← arguments premise env
    match premise.kind with
    | .check =>
      unless ← test premise args do return none
      directPremises invoke mode rest env
    | .close | .call =>
      let returned ← if premise.kind == .close then do
          pure (some (← close args))
        else invoke premise.predicate args
      let some values := returned | return none
      let some bound ← matchOperands env premise.outputs values | return none
      directPremises invoke mode rest bound
    | _ => throw s!"{mode} uses a relational or host premise inside a deterministic judgment"

def directClause {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] [MonadExceptOf String m]
    (invoke : String → List Operand → m (Option (List Operand))) (mode : String) (values : List Operand)
    (clause : Clause) : m (Option (List Operand)) := do
  if clause.mode != mode then return none
  let some env ← matchOperands [] clause.inputs values | return none
  let some bound ← directPremises invoke mode clause.scheduled env | return none
  return some (← clause.outputs.mapM (m := Except String) (resolve bound))

def single {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] [MonadExceptOf String m]
    (pay : m Bool) (clauses : List Clause) : Nat → String → List Operand → m (Option (List Operand))
  | 0,mode,_ => throw s!"deterministic judgment {mode} did not descend structurally"
  | remaining + 1,mode,values => do
    unless ← pay do return none
    clauses.findSomeM? (directClause (single pay clauses remaining) mode values)

def operandNodes : Operand → Nat
  | .term term | .abstraction term => nodes term
  | .natural _ | .level _ => 1

def modeName (predicate : String) : String := predicate.replace "-" "_"

def keyMode (context : Context) (name : String) : Except String Nat := do
  if name == "guest-step" then return context.reader.guest
  let found := context.reader.roles.toList.filter (fun (_,role) => role.name == modeName name)
  let [(mode,_)] := found | throw s!"compiled premise {name} has no unique native mode"
  return mode

def keyOperands (reader : Reader) (key : Key) : Except String (List Operand) := do
  unless key.context == 0 do throw "compiled evaluator request has a nonempty native context"
  key.arguments.mapM (Operand.fromHandle reader)

def available (context : Context) (mode : Nat) (args : List Operand) : Except String (List Nat) := do
  let mut found : Option (List Nat) := none
  for (request,slot) in context.snapshot.entries.toList.zipIdx do
    if request.key.mode != mode then continue
    if (← keyOperands context.reader request.key) == args then
      unless found.isNone do throw "more than one native key for the compiled operand tuple"
      found := some (request.answers.take (context.snapshot.counts[slot]?.getD 0))
  return found.getD []

def scopedVisit (premise : Premise) : Bool :=
  match premise.inputs.getLast? with
  | some (.list [.atom "@apply",_,.list [.atom "fv",_]]) => true
  | _ => false

def frameOf (context : Context) (caller : Frame) (premise : Premise) (args : List Operand) : Except String Frame := do
  let expected := caller.depth + if scopedVisit premise then 1 else 0
  let (depth,rest) := match args with
    | .natural depth :: a :: b :: c :: [] => (depth,[a,b,c])
    | _ => (expected,args)
  unless depth == expected do throw "compiled premise uses the wrong lexical depth"
  let [.natural fuel,.term (.apply register []),.term raw] := rest
    | throw "compiled evaluator call has the wrong operand layout"
  context.reader.frameFromOperands context.program (modeName premise.predicate) depth fuel register raw

def outputOperands (reply : RawOutput) : List Operand :=
  let status := PrivateCalls.Execution.Operands.symbol (if reply.pending then "PcPending" else "PcDone")
  [.term reply.subject,.term reply.receipt,.natural reply.remaining,status]

def unpackOutput : List Operand → Except String RawOutput
  | [.term subject,.term receipt,.natural remaining,.term (.apply status [])] => do
    unless status == "PcDone" || status == "PcPending" do throw "unknown compiled result status"
    return ⟨subject,receipt,remaining,(status == "PcPending")⟩
  | _ => throw "compiled publication has the wrong result layout"

theorem unpack_outputOperands (reply : RawOutput) : unpackOutput (outputOperands reply) = .ok reply := by
  cases reply with
  | mk subject receipt remaining pending =>
    cases pending <;> rfl

def readReply (reader : Reader) (mode id : Nat) : Except String (List Operand) := do
  if mode == reader.guest then
    let some (term,proof) := reader.roots[id]? | throw "compiled root reply missing from the wire"
    return [.term term,.term proof]
  let some reply := reader.replies[id]? | throw "compiled evaluator reply missing from the wire"
  return outputOperands reply

def callAction (context : Context) (frame : Frame) (premise : Premise)
    (mode : Nat) (args : List Operand) (ids : List Nat) : Except String Action := do
  if mode == context.reader.guest then
    let [.term raw] := args | throw "compiled guest call has the wrong operand layout"
    return .guest frame.depth (← subjectAt context.program (.indices frame.depth) false raw) ids
  return .eval (← frameOf context frame premise args) ids

def probe (context : Context) (frame : Frame) (raw : Pattern) : ScanM Bool := do
  let subject ← subjectAt context.program (.indices frame.depth) false raw
  let state ← get
  match state.meter with
  | none =>
    let empty := (context.program.interface.roots subject).isEmpty
    record (.action (.probe frame.depth subject empty))
    return empty
  | some meter =>
    let run :: later := meter.probes | throw "compiled body opened a probe absent from the journal"
    unless run.root.key.mode == context.reader.guest && (← keyOperands context.reader run.root.key) == [.term raw] do
      throw "compiled probe opened a different native operand"
    unless run.table.prior == meter.spent && run.table.inheritedCut == meter.denied do
      throw "compiled probe entered with a different work clock"
    unless meter.spent ≤ run.work && run.work ≤ meter.limit do
      throw "compiled probe exceeded the shared work clock"
    if meter.denied then
      unless !run.closed && run.table.pollCount == 0 && run.work == meter.spent && run.root.answers.isEmpty do
        throw "probe opened after denial must finish without polling"
    else if !run.closed && run.work != meter.limit then
      throw "interrupted compiled probe did not reach the shared allowance"
    set {state with meter := some {meter with spent := run.work,denied := !run.closed,probes := later}}
    if run.closed then
      let empty := run.root.answers.isEmpty
      record (.action (.probe frame.depth subject empty))
      return empty
    else
      record (.interruptedProbe frame.depth subject meter.denied)
      return false

def publish (context : Context) (frame : Frame) (operands : List Operand) : ScanM Unit := do
  let raw ← unpackOutput operands
  let state ← get
  match state.meter with
  | none => record (.action (.publish (← raw.read context.program frame.depth)))
  | some meter =>
    let candidates := meter.replies.filter fun id => context.reader.replies[id]? == some raw
    let [answer] := candidates | throw "compiled publication has no unique physical answer"
    if (meter.replies.take meter.visible).contains answer then return ()
    unless meter.replies[meter.visible]? == some answer do
      throw "compiled publication changes the native answer order"
    set {state with meter := some {meter with visible := meter.visible + 1}}
    record (.post answer (← raw.read context.program frame.depth))

def scanBody {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] [MonadExceptOf String m]
    (ops : BodyOperations m) (clauses : List Clause) (outputs : List SExpr) :
    List Premise → Environment → Bool → m Unit
  | [],env,looped => do
    unless looped && (← ops.denied) do
      ops.publish (← outputs.mapM (m := Except String) (resolve env))
  | premise :: rest,env,looped => do
    let args ← arguments premise env
    match premise.kind with
    | .check =>
      if ← test premise args then scanBody ops clauses outputs rest env looped
    | .host =>
      let [.term raw] := args | throw "compiled miss probe needs one subject"
      if ← ops.miss raw then scanBody ops clauses outputs rest env looped
    | .call | .close =>
      let returned ← if premise.kind == .close then do
          pure (some (← close args))
        else single ops.charge clauses ((args.map operandNodes).sum + 1) premise.predicate args
      let some result := returned | return ()
      if let some bound ← matchOperands env premise.outputs result then
        scanBody ops clauses outputs rest bound looped
    | .search =>
      let (mode,ids) ← ops.demand premise args
      forEachPaid ops.charge (fun id => do
        let reply ← ops.reply mode id
        if let some bound ← matchOperands env premise.outputs reply then
          scanBody ops clauses outputs rest bound true) ids

def scanClause {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] [MonadExceptOf String m]
    (ops : BodyOperations m) (clauses : List Clause) (role : String) (values : List Operand)
    (clause : Clause) : m Unit := do
  if modeName clause.mode != role then return ()
  let some env ← matchOperands [] clause.inputs values | return ()
  scanBody ops clauses clause.outputs clause.scheduled env false

/-- Execute the applicable clauses of the selected relation in emitter
order. The activation's initial charge belongs to its caller. -/
def runBodies {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] [MonadExceptOf String m]
    (ops : BodyOperations m) (clauses : List Clause) (role : String) (values : List Operand) : m Unit :=
  clauses.forM (scanClause ops clauses role values)

def recordedOperations (context : Context) (frame : Frame) : BodyOperations ScanM where
  charge := charge
  denied := return (← get).meter.any (·.denied)
  demand := fun premise args => do
    let mode ← keyMode context premise.predicate
    let state ← get
    let availableContext := match state.meter with
      | none => context
      | some meter => {context with snapshot :=
          {context.snapshot with counts := context.snapshot.counts.set! meter.caller meter.visible}}
    let ids ← available availableContext mode args
    let call ← callAction context frame premise mode args ids
    record (.read mode args call)
    return (mode,ids)
  reply := fun mode id => readReply context.reader mode id
  miss := probe context frame
  publish := publish context frame

def execute {paper schedule : String} (artifact : Verified paper schedule) (context : Context)
    (key : Key) (frame : Frame) : ScanM Unit := do
  unless ← charge do return ()
  let some role := context.reader.roles[key.mode]? | throw "unknown native evaluator role"
  let values ← keyOperands context.reader key
  runBodies (recordedOperations context frame) artifact.compiled role.name values

/-- Scan the selected emitted bodies in their recorded order. A head
mismatch leaves the snapshot and trace unchanged. -/
def scan {paper schedule : String} (artifact : Verified paper schedule) (context : Context)
    (key : Key) (frame : Frame) : Except String (List Action) := do
  let (_,done) ← (execute artifact context key frame).run {}
  done.events.toList.mapM fun
    | .action instruction | .read _ _ instruction => pure instruction
    | .post _ output => pure (.publish output)
    | .denied | .interruptedProbe .. => throw "unbounded compiled scan stopped at a work charge"

def activationContext {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    (plan : PlannedActivation p reader) : Context :=
  ⟨p,reader,⟨plan.run.table.entries,plan.activation.counts⟩⟩

structure Replay {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} (artifact : Verified paper schedule) (plan : PlannedActivation p reader) where
  request : PrivateCalls.Schedule.Request
  selected : plan.run.table.entries[plan.activation.slot]? = some request
  trace : scan artifact (activationContext plan) request.key plan.frame = .ok plan.script

def matchTrace (compiled : Except String (List Action)) (source : List Action) :
    Except String (PLift (compiled = .ok source)) := do
  match scanned : compiled with
  | .error reason => throw reason
  | .ok trace =>
    if exact : trace = source then pure ⟨scanned.trans (congrArg Except.ok exact)⟩
    else
      let first := (trace.zip source).zipIdx.find? (fun ((emitted,planned),_) => emitted != planned)
      match first with
      | some ((emitted,planned),index) =>
        throw s!"at action {index}, emitted schedule gives {repr emitted}, source scan gives {repr planned}"
      | none => throw s!"emitted schedule has {trace.length} actions, source scan has {source.length}"

def checkActivation {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} (artifact : Verified paper schedule) (plan : PlannedActivation p reader) :
    Except String (Replay artifact plan) := do
  match selected : plan.run.table.entries[plan.activation.slot]? with
  | none => throw "compiled activation has no request"
  | some request => do
    let matched ← matchTrace (scan artifact (activationContext plan) request.key plan.frame) plan.script
    pure ⟨request,selected,matched.down⟩

structure MeteredScan where
  events : List Operation
  spent : Nat
  denied : Bool

def scanMetered {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} (artifact : Verified paper schedule) (limit : Nat)
    (plan : PlannedActivation p reader) : Except String MeteredScan := do
  let slot := plan.activation.slot
  let some request := plan.run.table.entries[slot]? | throw "compiled activation has no request"
  let probes := plan.activation.events.filterMap fun
    | .probe run => some run
    | _ => none
  let starting : Meter := {limit, spent := plan.activation.before, caller := slot, replies := request.answers,
                           visible := plan.activation.counts[slot]?.getD 0, probes}
  let (_,done) ← (execute artifact (activationContext plan) request.key plan.frame).run {meter := some starting}
  let some meter := done.meter | throw "compiled scan lost its work clock"
  unless meter.probes.isEmpty do throw "compiled scan left a recorded probe unused"
  return ⟨done.events.toList,meter.spent,meter.denied⟩

def Operation.agrees (context : Context) (frame : Frame) : Operation → Observed → Bool
  | .action instruction,event => PrivateCalls.Queries.Ordered.CallerScans.agrees context.program context.reader frame instruction event
  | .read mode operands instruction,.read key replies =>
    key.mode == mode && (keyOperands context.reader key).toOption == some operands &&
      PrivateCalls.Queries.Ordered.CallerScans.agrees context.program context.reader frame instruction (.read key replies)
  | .post answer output,.publish id => answer == id &&
      PrivateCalls.Queries.Ordered.CallerScans.agrees context.program context.reader frame (.publish output) (.publish id)
  | .denied,.denied => true
  | .interruptedProbe depth subject inherited,.probe run =>
    run.table.inheritedCut == inherited && !run.closed &&
      (context.reader.rootInput context.program depth run.root.key).toOption == some subject
  | _,_ => false

def observedKind : Observed → String
  | .read key replies => s!"read {repr key} with reply IDs {replies}"
  | .probe run => s!"probe {repr run.root.key} with completion {run.closed} and inherited denial {run.table.inheritedCut}"
  | .tick => "paid attempt"
  | .denied => "denied attempt"
  | .publish answer => s!"publication {answer}"

def compareEvents (context : Context) (frame : Frame) :
    (index : Nat) → (operations : List Operation) → (observed : List Observed) →
    Except String (PLift (List.Forall₂ (fun wanted found => wanted.agrees context frame found = true)
      operations observed))
  | _,[],[] => pure ⟨.nil⟩
  | index,wanted :: later,found :: rest => do
    if same : wanted.agrees context frame found = true then
      let verified ← compareEvents context frame (index + 1) later rest
      pure ⟨.cons same verified.down⟩
    else throw s!"at compiled operation {index}, predicted {repr wanted}, observed {observedKind found}"
  | index,[],found :: _ => throw s!"after compiled operation {index}, extra {observedKind found}"
  | index,wanted :: _,[] => throw s!"at compiled operation {index}, missing {repr wanted}"

structure MeteredReplay {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} (artifact : Verified paper schedule) (limit : Nat) (plan : PlannedActivation p reader) where
  scan : MeteredScan
  executed : scanMetered artifact limit plan = .ok scan
  matched : List.Forall₂ (fun wanted found => wanted.agrees (activationContext plan) plan.frame found = true)
    scan.events plan.activation.events
  work : scan.spent = plan.activation.before + plan.activation.work
  denied : scan.denied = !plan.activation.complete

/-- Compare the whole conditional scan, including any requests and denied
attempts executed after the first cut. -/
def checkMetered {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} (artifact : Verified paper schedule) (limit : Nat)
    (plan : PlannedActivation p reader) : Except String (MeteredReplay artifact limit plan) := do
  match interpreted : scanMetered artifact limit plan with
  | .error reason => throw reason
  | .ok result =>
    if work : result.spent = plan.activation.before + plan.activation.work then
      if denied : result.denied = !plan.activation.complete then
        let matched ← compareEvents (activationContext plan) plan.frame 0 result.events plan.activation.events
        pure ⟨result,interpreted,matched.down,work,denied⟩
      else throw "compiled activation stops at a different work disposition"
    else throw s!"compiled activation ended at work {result.spent}, native clock reached {plan.activation.before + plan.activation.work}"

/-- The suffix after the first denied operation is the suffix of the
metered interpreter at the same position, including each attempted read. -/
theorem MeteredReplay.matchesUnwind {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} {artifact : Verified paper schedule} {limit : Nat}
    {activation : CheckedInterruption p reader limit} (replay : MeteredReplay artifact limit activation.toPlannedActivation) :
    List.Forall₂ (fun wanted found => wanted.agrees (activationContext activation.toPlannedActivation)
      activation.frame found = true)
      (replay.scan.events.drop (activation.cut.prefixJournal.length + 1)) activation.cut.unwind := by
  have split : activation.activation.events = (activation.cut.prefixJournal ++ [activation.cut.denied]) ++
      activation.cut.unwind := by
    rw [List.append_assoc, List.singleton_append]
    exact activation.cut.journalSplit
  have matched := replay.matched
  rw [split] at matched
  simpa only [List.length_append,List.length_singleton] using List.forall₂_drop_append _ _ _ matched

/-- Transport a completed native activation to the execution of the
certified body. Duplicate publications receive the same observation. -/
theorem Replay.complete {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} {artifact : Verified paper schedule}
    {activation : CheckedActivation p reader} (replay : Replay artifact activation.toPlannedActivation) :
    ∃ script, scan artifact (activationContext activation.toPlannedActivation) replay.request.key
        activation.frame = .ok script ∧
      List.Forall₂ (fun wanted found => agrees p reader activation.frame wanted found = true)
        (PrivateCalls.Queries.Ordered.CallerPlan.visiblePublications activation.earlier script)
        activation.activation.events :=
  ⟨_,replay.trace,activation.matched⟩

/-- The native cut is matched to the planned prefix of the same compiled
body, including the first refused charge or incomplete probe. -/
theorem Replay.interrupted {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} {artifact : Verified paper schedule} {limit : Nat}
    {activation : CheckedInterruption p reader limit} (replay : Replay artifact activation.toPlannedActivation) :
    ∃ script, scan artifact (activationContext activation.toPlannedActivation) replay.request.key
        activation.frame = .ok script ∧ Nonempty (Interruption p reader activation.frame
      (PrivateCalls.Queries.Ordered.CallerPlan.visiblePublications activation.earlier script) activation.activation.events) :=
  ⟨_,replay.trace,⟨activation.cut⟩⟩

structure SettledReplay {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} (artifact : Verified paper schedule) (caller : SettledCaller p reader) : Prop where
  trace : scan artifact caller.finalContext caller.entry.key caller.last.frame = .ok caller.last.script

def checkSettled {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} (artifact : Verified paper schedule) (caller : SettledCaller p reader) :
    Except String (PLift (SettledReplay artifact caller)) := do
  let matched ← matchTrace (scan artifact caller.finalContext caller.entry.key caller.last.frame) caller.last.script
  return ⟨⟨matched.down⟩⟩

/-- At a checked drain every publication requested by the compiled body
already occurs in the answers of the registered caller. -/
theorem SettledReplay.publishes {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} {artifact : Verified paper schedule} {caller : SettledCaller p reader}
    (replay : SettledReplay artifact caller) {actions : List Action}
    (finished : scan artifact caller.finalContext caller.entry.key caller.last.frame = .ok actions)
    {value : PrivateCalls.Queries.Ordered.CallerReadback.Output} (published : Action.publish value ∈ actions) :
    value ∈ caller.replies := by
  rw [replay.trace] at finished
  obtain rfl := Except.ok.inj finished
  exact caller.publishes value published

def checkFinalScans {p : EvaluationLocalWords.Program} {reader : PrivateCalls.Queries.Ordered.CallerReadback.Reader}
    {paper schedule : String} (artifact : Verified paper schedule) : (rows : List (SettledCaller p reader)) →
    Except String (PLift (∀ caller ∈ rows, SettledReplay artifact caller))
  | [] => pure ⟨by simp⟩
  | head :: tail => do
    let first ← (checkSettled artifact head).mapError fun why => s!"drained caller {repr head.address}: {why}"
    let later ← checkFinalScans artifact tail
    return ⟨fun caller member => (List.mem_cons.mp member).elim (fun same => same ▸ first.down) (later.down caller)⟩

def checkDrain {p : EvaluationLocalWords.Program} {mode : String} {start : Pattern} {demand : AnswerDemand}
    {limit : Nat} {paper schedule : String} (artifact : Verified paper schedule)
    (native : PrivateCalls.Queries.Ordered.CallerScans.Checked p mode start demand limit) :
    Except String (PLift (∀ caller ∈ native.settled, SettledReplay artifact caller)) :=
  checkFinalScans artifact native.settled

/-- A drained registry has an exact emitted-body scan for each caller
slot, including slots which never published a reply. -/
theorem foundAtDrain {p : EvaluationLocalWords.Program} {mode : String} {start : Pattern} {demand : AnswerDemand}
    {limit : Nat} {paper schedule : String} {artifact : Verified paper schedule}
    {native : PrivateCalls.Queries.Ordered.CallerScans.Checked p mode start demand limit}
    (checked : ∀ caller ∈ native.settled, SettledReplay artifact caller) {opened slot : Nat} {key : Key}
    (registered : (opened,slot,key) ∈ PrivateCalls.Queries.Ordered.CallerScans.closedCallerSlots native.reader.guest
      (native.deliveries.roots.tables.map (·.run))) :
    ∃ caller ∈ native.settled, caller.address = (opened,slot,key) ∧ SettledReplay artifact caller := by
  obtain ⟨caller,present,address⟩ := native.caller_settled registered
  exact ⟨caller,present,address,checked caller present⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.Clauses
