module

public import Mettapedia.Validation.GSLT.ScopedEvaluation.ClauseSchedule
public import Mettapedia.Data.List.Forall2
public import Mettapedia.Machines.Storage.Interning
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Progress
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.Clauses
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.OperandTrace
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.Clauses
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.OperandTrace

/-! # Forward execution of compiled private calls

The certified bodies run against their current call table. Constructed
operands and reply tuples get canonical local handles. Each scheduler
operation appends a justified event to the same journal. An isolated
closed-miss probe calls the guest relation on a subsidiary table and uses
the remaining allowance on the enclosing clock.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.TableRunner

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control.AuthoredEvaluation (AnswerDemand AnswerStatus AnswerResult)
open PrivateCalls.Queries.Ordered.GuestDepth (Answer Reply Packet verifyPacket)
open PrivateCalls.Queries.Ordered.CallerReadback (Reader)
open PrivateCalls.Execution.Operands (Operand)
open Mettapedia.Machines.Storage.Interning (Pool)
open PrivateCalls.Execution.ClauseSchedule (Clause TableMode Verified tableModes)
open PrivateCalls.Execution.Clauses (BodyOperations modeName runBodies outputOperands unpackOutput keyOperands)
open PrivateCalls.Schedule (Event Key Request State Table Journal replay replayFrom)

/-- Equality of evaluated terms and ordered replies, expressed over decoded
trees. Local handles are compared with machine handles by their payloads. -/
inductive Stored where
  | operand (value : Operand)
  | reply (fields : List Operand)
  deriving DecidableEq, Repr

structure Tape (limit : Nat) where
  events : Array Event
  schedule : State
  work : Nat
  replayed : replay limit events.toList = .ok schedule
  exactWork : Event.work events.toList = work

def Tape.empty (limit : Nat) : Tape limit := ⟨#[],{},0,rfl,rfl⟩

def Tape.push {limit : Nat} (tape : Tape limit) (event : Event) : Except String (Tape limit) :=
  match stepped : replayFrom limit tape.work tape.events.size tape.schedule [event] with
  | .error reason => .error reason
  | .ok after => .ok {
      events := tape.events.push event
      schedule := after
      work := tape.work + event.cost
      replayed := by
        rw [Array.toList_push]
        refine PrivateCalls.Schedule.Progress.replay_append tape.replayed ?_
        simpa [tape.exactWork] using stepped
      exactWork := by simp [tape.exactWork] }

structure Machine (limit : Nat) (initial : Pool Stored) where
  pool : Pool Stored
  retained : Mettapedia.Machines.Storage.Regions.Extends initial.lookup pool.lookup
  tape : Tape limit

abbrev LiveM (limit : Nat) (initial : Pool Stored) := StateT (Machine limit initial) (Except String)

variable {limit : Nat} {initial : Pool Stored}

def emit (event : Event) : LiveM limit initial Unit := do
  let state ← get
  let tape ← state.tape.push event
  set {state with tape}

def charge : LiveM limit initial Bool := do
  let state ← get
  let allowed := !state.tape.schedule.denied && state.tape.work < limit
  emit (.tick allowed)
  return allowed

def current : LiveM limit initial Table := do
  let some table := (← get).tape.schedule.tables.head? | throw "no live private-call table"
  return table

def intern (value : Stored) : LiveM limit initial Nat := do
  let state ← get
  let fresh := state.pool.intern value
  set {state with pool := fresh.store,retained := state.retained.trans fresh.retained}
  return fresh.handle

def operand (handle : Nat) : LiveM limit initial Operand := do
  let some (.operand value) := (← get).pool.lookup handle | throw "call argument has no live operand"
  return value

def reply (handle : Nat) : LiveM limit initial (List Operand) := do
  let some (.reply values) := (← get).pool.lookup handle | throw "caller read has no live reply"
  return values

structure Program where
  clauses : List Clause
  modes : Array TableMode
  guest : Nat
  emitted : Option PrivateCalls.Execution.OperandTrace.Program := none

def Program.fromVerified {paper schedule : String} (artifact : Verified paper schedule)
    (emitted : Option PrivateCalls.Execution.OperandTrace.Program := none) : Except String Program := do
  let modes := (← tableModes paper).toArray
  unless (modes.toList.map (modeName ·.name)).Nodup do throw "ambiguous compiled private mode names"
  let some guest := modes.findIdx? (·.name == "guest-step") | throw "missing guest relation"
  if artifact.compiled.any (fun clause => clause.mode == "guest-step" && clause.scheduled.any (·.kind == .host)) then
    throw "guest relation has a host probe of its own"
  return ⟨artifact.compiled,modes,guest,emitted⟩

def Program.mode (program : Program) (name : String) : Except String Nat := do
  let some mode := program.modes.findIdx? (fun row => modeName row.name == modeName name)
    | throw s!"unknown tabled mode {name}"
  return mode

def makeKey (mode width : Nat) (args : List Operand) : LiveM limit initial Key := do
  unless args.length == width do throw "private call has the wrong operand width"
  return ⟨mode,0,← args.mapM (fun value => intern (.operand value))⟩

/-- The demand comes from the current operands. Its continuation sees
the reply prefix taken here, including any earlier publication in the
same activation. -/
def demand (key : Key) : LiveM limit initial (List Nat) := do
  let table ← current
  let event := table.requestEvent key
  match event with
  | .request .. =>
    emit event
    return []
  | .read slot _ =>
    let some request := table.entries[slot]? | throw "demand selected an unregistered caller slot"
    emit event
    return request.answers
  | _ => throw "demand produced a different scheduler operation"

def publish (slot width : Nat) (values : List Operand) : LiveM limit initial Unit := do
  unless values.length == width do throw "private reply has the wrong operand width"
  let handle ← intern (.reply values)
  let table ← current
  if let some event := table.publicationEvent slot handle then emit event

def operations (program : Program) (slot width : Nat) (miss : Pattern → LiveM limit initial Bool) :
    BodyOperations (LiveM limit initial) where
  charge := charge
  denied := return (← get).tape.schedule.denied
  demand := fun premise args => do
    let mode ← program.mode premise.predicate
    let some spec := program.modes[mode]? | throw "private demand has no declared mode"
    let key ← makeKey mode spec.inputs args
    return (mode,← demand key)
  reply := fun _ handle => reply handle
  miss := miss
  publish := publish slot width

def activate (program : Program) (miss : Pattern → LiveM limit initial Bool) (slot : Nat) :
    LiveM limit initial Unit := do
  let table ← current
  let some request := table.entries[slot]? | throw "selected private call has no entry"
  let some spec := program.modes[request.key.mode]? | throw "selected private call has no declared mode"
  let args ← request.key.arguments.mapM operand
  let ops := operations program slot spec.outputs miss
  match program.emitted with
  | none => runBodies ops program.clauses (modeName spec.name) args
  | some bodies => PrivateCalls.Execution.OperandTrace.runBodies ops bodies (modeName spec.name) args

/-- An empty queue needs a final inspection but no further charge. Every
nonempty iteration either spends one unit or denies the selected poll. -/
def runQueue (program : Program) (miss : Pattern → LiveM limit initial Bool) : Nat → LiveM limit initial Unit
  | 0 => throw "private scheduler exceeded the number of possible charged activations"
  | fuel + 1 => do
    if (← get).tape.schedule.denied then return ()
    let table ← current
    match table.queue with
    | [] => emit .drain
    | slot :: _ =>
      emit (.poll slot)
      unless ← charge do return ()
      activate program miss slot
      runQueue program miss fuel

def query (program : Program) (miss : Pattern → LiveM limit initial Bool) (key : Key) :
    LiveM limit initial (List Nat) := do
  emit .openTable
  let _ ← demand key
  let spent := (← get).tape.work
  runQueue program miss (limit - spent + 1)
  let table ← current
  let some root := table.entries[0]? | throw "private call finished without its opening demand"
  emit (.finish 0 root.answers)
  return root.answers

def probe (program : Program) (subject : Pattern) : LiveM limit initial Bool := do
  let key ← makeKey program.guest 1 [.term subject]
  let answers ← query program (fun _ => throw "guest probe tried another host probe") key
  return !(← get).tape.schedule.denied && answers.isEmpty

structure Input where
  mode : String
  operands : List Operand
  deriving DecidableEq, Repr

structure Run (limit : Nat) (initial : Pool Stored) where
  program : Program
  machine : Machine limit initial
  complete : machine.tape.schedule.tables = []

def Run.journal {limit : Nat} {initial : Pool Stored} (run : Run limit initial) : Journal limit run.machine.tape.work :=
  ⟨run.machine.tape.events.toList,run.machine.tape.schedule,0,false,run.machine.tape.replayed,
    run.complete,run.machine.tape.exactWork⟩

theorem Run.work_within {limit : Nat} {initial : Pool Stored} (run : Run limit initial) : run.machine.tape.work ≤ limit := by
  have bounded := PrivateCalls.Schedule.replayFrom_work_le (Nat.zero_le limit) run.journal.replayed
  exact (by simpa only [Nat.zero_add,run.journal.workExact] using bounded)

def execute {A : Type} (program : Program) (drive : LiveM limit initial A) : Except String (A × Run limit initial) := do
  let (result,machine) ← drive.run ⟨initial,.refl _,Tape.empty limit⟩
  if complete : machine.tape.schedule.tables.isEmpty then
    return (result,⟨program,machine,List.isEmpty_iff.mp complete⟩)
  else throw "private driver left a suspended table"

/-- Execute the certified bodies from the ordered outer demands. The
caller supplies their inputs. Calls, answers, cut decisions and nested
probes are produced by the live interpreter. -/
def run {paper schedule : String} (artifact : Verified paper schedule) (limit : Nat) (inputs : List Input)
    (initial : Pool Stored := {}) : Except String (Run limit initial) := do
  unless inputs.isEmpty || limit > 0 do throw "zero work allowance cannot open a private table"
  let program ← Program.fromVerified artifact
  let drive : LiveM limit initial Unit := do
    for input in inputs do
      if (← get).tape.schedule.denied then break
      let mode ← program.mode input.mode
      let some spec := program.modes[mode]? | throw "outer call has no declared mode"
      let key ← makeKey mode spec.inputs input.operands
      let _ ← query program (probe program) key
  return (← execute program drive).2

structure Answered where
  report : AnswerResult Answer
  completedDepth : Option Nat := none
  interruptedDepth : Option Nat := none
  deriving DecidableEq, Repr

def observeWave (p : EvaluationLocalWords.Program) (depth : Nat) (quota : AnswerDemand) (ids : List Nat) :
    LiveM limit initial (AnswerResult Answer) := do
  let mut answers : Array Answer := #[]
  let mut pending := false
  for handle in ids do
    let raw ← unpackOutput (← reply handle)
    if raw.pending then
      unless raw.remaining == 0 do throw "pending reply has unspent guest allowance"
      pending := true
    else
      let output ← raw.read p 0
      let answer := output.answer.answer
      unless answer.1.length + raw.remaining == depth do throw "reply history disagrees with guest allowance"
      answers := answers.push answer
  let ordered ← PrivateCalls.Queries.Ordered.Publication.orderAnswers answers.toList
  return quota.observe ordered.answers (if pending then .pending else .complete)

def driveOrdered (program : Program) (p : EvaluationLocalWords.Program) (quota : AnswerDemand)
    (mode : Nat) (spec : TableMode) (sort : Nat) (subject : Pattern) : Nat → Nat → Answered → LiveM limit initial Answered
  | 0,_,_ => throw "ordered private queries exceeded the available charge count"
  | remaining+1,depth,last => do
    if depth ≥ 2^29 then return last
    let base : List Operand := [.natural depth,.term (.apply s!"PcSort{sort}" []),.term subject]
    let args := if spec.inputs == 4 then .natural 0 :: base else base
    let key ← makeKey mode spec.inputs args
    let answers ← query program (probe program) key
    if (← get).tape.schedule.denied then return {last with interruptedDepth := some depth}
    let report ← observeWave p depth quota answers
    let completed : Answered := ⟨report,some depth,none⟩
    if report.status == .pending then driveOrdered program p quota mode spec sort subject remaining (depth+1) completed
    else return completed

/-- Choose successive table roots from the typed authored question and
the answers observed so far. The public prefix changes only after a
completed depth. A cut leaves that prefix and its status intact. -/
def runAuthored {schedule : String} (p : EvaluationLocalWords.Program) (paper : PrivateCalls.Compile.Artifact)
    (artifact : Verified paper.paper schedule) (sort : String) (subject : Pattern) (quota : AnswerDemand) (limit : Nat)
    (emitted : Option PrivateCalls.Execution.OperandTrace.Program := none) :
    Except String (Answered × Run limit {}) := do
  let program ← Program.fromVerified artifact emitted
  let (ordinal,raw) ← PrivateCalls.Compile.inputWire p.presentation paper sort subject
  let last : Answered := ⟨quota.observe [] .pending,none,none⟩
  if limit == 0 || last.report.status == .satisfied then execute program (pure last)
  else
    let mode ← program.mode "evaluate"
    let some spec := program.modes[mode]? | throw "authored evaluation has no tabled entry"
    execute program (driveOrdered program p quota mode spec ordinal raw (limit+1) 0 last)

def waveReplies (p : EvaluationLocalWords.Program) (pool : Pool Stored) (ids : List Nat) : Except String (List Reply) :=
  ids.mapM fun id => do
    let some (.reply values) := pool.lookup id | throw "outer reply has no live tuple"
    let raw ← unpackOutput values
    return (← raw.read p 0).answer

structure SourceReport {limit : Nat} (p : EvaluationLocalWords.Program) (mode : String) (start : Pattern)
    (quota : AnswerDemand) (live : Run limit {}) (reported : Answered) where
  checked : PrivateCalls.Queries.Ordered.Publication.Checked p mode start quota limit
  sameReport : checked.report = reported.report
  sameWork : checked.work = live.machine.tape.work

/-- Certify the public answer from the live runner's own completed and
interrupted outer tables using the independent source-wave enumeration. -/
def certify {limit : Nat} (p : EvaluationLocalWords.Program) (mode : String) (start : Pattern) (quota : AnswerDemand)
    (live : Run limit {}) (reported : Answered) : Except String (SourceReport p mode start quota live reported) := do
  unless (p.catalogue.lookup mode).isSome do throw "source has no selected strategy"
  let tables := State.outermostReceipts live.machine.tape.schedule
  let last : Option (PrivateCalls.Queries.Ordered.Publication.Checkpoint p mode start) ← match reported.completedDepth with
    | none => pure none
    | some depth => do
      let some table := tables[depth]? | throw "completed depth has no live outer table"
      if closed : table.closed = true then
        let replies ← waveReplies p live.machine.pool table.root.answers
        let packet : Packet := ⟨replies,table.work,table.closed⟩
        let wave ← verifyPacket p depth mode start limit packet
        let certified ← PrivateCalls.Queries.Ordered.Publication.completePrefix wave.val (by rw [wave.property]; exact closed)
        pure (some ⟨depth,certified⟩)
      else throw "last completed depth has an interrupted table"
  let next := PrivateCalls.Queries.Ordered.Publication.nextDepth last
  let cut ← match reported.interruptedDepth with
    | none => pure none
    | some depth => do
      unless depth == next do throw "live cut does not follow the completed depth"
      let some table := tables[next]? | throw "interrupted depth has no live outer table"
      if stopped : table.closed = false then
        let replies ← waveReplies p live.machine.pool table.root.answers
        let packet : Packet := ⟨replies,table.work,table.closed⟩
        let wave ← verifyPacket p next mode start limit packet
        pure (some ⟨wave.val,by rw [wave.property]; exact stopped⟩)
      else throw "interrupted depth has a drained table"
  unless tables.length == next + (if cut.isSome then 1 else 0) do
    throw "live report omits an outer table"
  if exact : reported.report = PrivateCalls.Queries.Ordered.Publication.expected last quota then
    if progress : reported.report.status = .pending → 0 < limit →
        next < PrivateCalls.Queries.Ordered.Publication.guestDepthCount → cut.isSome = true then
      return ⟨⟨live.machine.tape.work,live.work_within,last,cut,reported.report,exact,progress⟩,rfl,rfl⟩
    else throw "pending live report is missing its interrupted depth"
  else throw "live answers differ from the independently checked source prefix"

/-- A certified exhaustive query observes exactly the source returns. -/
theorem SourceReport.exhausted_all {limit : Nat} {p : EvaluationLocalWords.Program} {mode : String} {start : Pattern}
    {live : Run limit {}} {reported : Answered} (result : SourceReport p mode start .all live reported)
    (exhausted : reported.report.status = .exhausted) (answer : Answer) :
    answer ∈ reported.report.answers ↔ PrivateCalls.Queries.Ordered.Publication.Returns p mode start answer := by
  rw [← result.sameReport] at exhausted ⊢
  exact result.checked.exhausted_all exhausted answer

structure CertifiedAuthored {schedule : String} (p : EvaluationLocalWords.Program) (mode sort : String)
    (paper : PrivateCalls.Compile.Artifact) (artifact : Verified paper.paper schedule) (subject : Pattern)
    (quota : AnswerDemand) (limit : Nat) (emitted : Option PrivateCalls.Execution.OperandTrace.Program := none) where
  live : Run limit {}
  answered : Answered
  executed : runAuthored p paper artifact sort subject quota limit emitted = .ok (answered,live)
  source : SourceReport p mode subject quota live answered

def certifyAuthored {schedule : String} (p : EvaluationLocalWords.Program) (mode sort : String)
    (paper : PrivateCalls.Compile.Artifact) (artifact : Verified paper.paper schedule) (subject : Pattern)
    (quota : AnswerDemand) (limit : Nat) (emitted : Option PrivateCalls.Execution.OperandTrace.Program := none) :
    Except String (CertifiedAuthored p mode sort paper artifact subject quota limit emitted) := do
  match executed : runAuthored p paper artifact sort subject quota limit emitted with
  | .error reason => throw reason
  | .ok (answered,live) =>
    return ⟨live,answered,executed,← certify p mode subject quota live answered⟩

inductive EventShape where
  | openTable
  | request (slot : Nat) (mode : String) (context : Nat)
  | read (slot count : Nat)
  | poll (slot : Nat)
  | drain
  | publish (slot : Nat)
  | finish (root : Nat)
  | tick (allowed : Bool)
  deriving DecidableEq, Repr

structure EventView where
  shape : EventShape
  handles : List (Nat × Stored) := []

def EventView.contents (view : EventView) : EventShape × List Stored := (view.shape,view.handles.map Prod.snd)

structure Readback where
  mode : Nat → Except String String
  operand : Nat → Except String Operand
  reply : Nat → Except String (List Operand)

def Readback.event (readback : Readback) : Event → Except String EventView
  | .openTable => pure ⟨.openTable,[]⟩
  | .request slot key => do
    return ⟨.request slot (← readback.mode key.mode) key.context,
      ← key.arguments.mapM fun id => do pure (id,.operand (← readback.operand id))⟩
  | .read slot seen => pure ⟨.read slot seen,[]⟩
  | .poll slot => pure ⟨.poll slot,[]⟩
  | .drain => pure ⟨.drain,[]⟩
  | .yield slot value => do return ⟨.publish slot,[(value,.reply (← readback.reply value))]⟩
  | .finish root replies => do
    return ⟨.finish root,← replies.mapM fun id => do pure (id,.reply (← readback.reply id))⟩
  | .tick allowed => pure ⟨.tick allowed,[]⟩

def nativeMode (reader : Reader) (mode : Nat) : Except String String := do
  if reader.guest == mode then return modeName "guest-step"
  let some role := reader.roles[mode]? | throw "native table has no declared evaluator mode"
  return role.name

def nativeReadback (reader : Reader) : Readback where
  mode := nativeMode reader
  operand := Operand.fromHandle reader
  reply := fun id => do
    match reader.roots[id]?,reader.replies[id]? with
    | some (value,proof),none => pure [.term value,.term proof]
    | none,some raw => pure (outputOperands raw)
    | none,none => throw "native publication has no reply tuple"
    | some _,some _ => throw "native handle represents both guest and evaluator reply tuples"

def liveReadback (program : Program) (pool : Pool Stored) : Readback where
  mode := fun id => do
    let some spec := program.modes[id]? | throw "live mode has no input declaration"
    return modeName spec.name
  operand := fun id => do
    let some (.operand value) := pool.lookup id | throw "live operand has no reading"
    return value
  reply := fun id => do
    let some (.reply values) := pool.lookup id | throw "live reply has no reading"
    return values

def pairedHandles (live native : List EventView) : List (Nat × Nat) :=
  ((live.zip native).flatMap fun (first,second) =>
    (first.handles.map Prod.fst).zip (second.handles.map Prod.fst)).eraseDups

/-- Readback preserves the complete ordered operation trace and a partial
bijection on the handles it uses. In particular a change in which
occurrences share one reply cannot disappear in readback. -/
structure Agreement (live native : List EventView) : Prop where
  operations : live.map EventView.contents = native.map EventView.contents
  liveUnique : ((pairedHandles live native).map Prod.fst).Nodup
  nativeUnique : ((pairedHandles live native).map Prod.snd).Nodup

def Agreement.renaming {live native : List EventView} (_checked : Agreement live native) : List (Nat × Nat) :=
  pairedHandles live native

/-- Every compared occurrence contributes its handle pair and keeps
its raw payload. The comparison also preserves the operation itself. -/
theorem Agreement.occurrence {live native : List EventView} (checked : Agreement live native)
    {left right : EventView} (step : (left,right) ∈ live.zip native)
    {a b : Nat × Stored} (occurrence : (a,b) ∈ left.handles.zip right.handles) :
    left.shape = right.shape ∧ a.2 = b.2 ∧ (a.1,b.1) ∈ checked.renaming := by
  have contents := List.forall₂_zip (List.forall₂_of_map_eq EventView.contents checked.operations) step
  refine ⟨congrArg Prod.fst contents,?_ ,?_⟩
  · exact List.forall₂_zip (List.forall₂_of_map_eq Prod.snd (congrArg Prod.snd contents)) occurrence
  · apply List.mem_eraseDups.mpr
    apply List.mem_flatMap.mpr
    refine ⟨(left,right),step,?_⟩
    change (a.1,b.1) ∈ (left.handles.map Prod.fst).zip (right.handles.map Prod.fst)
    rw [List.zip_map]
    exact List.mem_map_of_mem occurrence

/-- Equality of identities is preserved and reflected throughout the
compared operation traces, including repetitions of an earlier reply. -/
theorem Agreement.same_handle {live native : List EventView} (checked : Agreement live native)
    {a b x y : Nat} (first : (a,x) ∈ checked.renaming) (second : (b,y) ∈ checked.renaming) : a = b ↔ x = y := by
  exact ⟨fun same => congrArg Prod.snd (List.inj_on_of_nodup_map checked.liveUnique first second same),
    fun same => congrArg Prod.fst (List.inj_on_of_nodup_map checked.nativeUnique first second same)⟩

def compare (live native : List EventView) : Except String (PLift (Agreement live native)) := do
  if same : live.map EventView.contents = native.map EventView.contents then
    if liveUnique : ((pairedHandles live native).map Prod.fst).Nodup then
      if nativeUnique : ((pairedHandles live native).map Prod.snd).Nodup then
        return ⟨⟨same,liveUnique,nativeUnique⟩⟩
      else throw "a native handle has two live identities"
    else throw "a live handle has two native identities"
  else
    let pairs := (live.map EventView.contents).zip (native.map EventView.contents)
    match pairs.zipIdx.find? (fun ((left,right),_) => left != right) with
    | none => throw s!"live and native journals have lengths {live.length} and {native.length}"
    | some ((left,right),at_) => throw s!"at operation {at_}, live gives {repr left}, native gives {repr right}"

def nativeInputs (reader : Reader) (state : State) : Except String (List Input) :=
  (State.outermostReceipts state).mapM fun finished => do
    return ⟨← nativeMode reader finished.root.key.mode,← keyOperands reader finished.root.key⟩

structure Compared {limit work : Nat} (live : Run limit {}) (reader : Reader) (native : Journal limit work) where
  sameWork : live.machine.tape.work = work
  liveViews : List EventView
  nativeViews : List EventView
  liveRead : live.machine.tape.events.toList.mapM (liveReadback live.program live.machine.pool).event = .ok liveViews
  nativeRead : native.events.mapM (nativeReadback reader).event = .ok nativeViews
  agreement : Agreement liveViews nativeViews

def compareRun {limit work : Nat} (live : Run limit {}) (reader : Reader) (native : Journal limit work) :
    Except String (Compared live reader native) := do
  unless native.prior == 0 && !native.inheritedCut do throw "expected the full private-call journal"
  if sameWork : live.machine.tape.work = work then
    match liveRead : live.machine.tape.events.toList.mapM (liveReadback live.program live.machine.pool).event,
        nativeRead : native.events.mapM (nativeReadback reader).event with
    | .error reason,_ | _,.error reason => throw reason
    | .ok liveViews,.ok nativeViews =>
      let agreed ← compare liveViews nativeViews
      return ⟨sameWork,liveViews,nativeViews,liveRead,nativeRead,agreed.down⟩
  else throw s!"live driver charged {live.machine.tape.work}, native driver charged {work}"

/-- Use the native journal's outer inputs as the experiment. Every inner
request and publication is then computed before comparing the journals. -/
def checkNative {paper schedule : String} (artifact : Verified paper schedule) {limit work : Nat}
    (reader : Reader) (native : Journal limit work) : Except String (Σ live, Compared live reader native) := do
  let live ← run artifact limit (← nativeInputs reader native.state)
  return ⟨live,← compareRun live reader native⟩

structure AuthoredComparison {p mode start demand limit} (paper : PrivateCalls.Compile.Artifact) {schedule : String}
    (artifact : Verified paper.paper schedule) (sort : String) (reader : Reader)
    (native : PrivateCalls.Queries.Ordered.Journal.Checked p mode start demand limit)
    (emitted : Option PrivateCalls.Execution.OperandTrace.Program := none) where
  execution : CertifiedAuthored p mode sort paper artifact start demand limit emitted
  report : execution.answered.report = native.answer.report
  completedDepth : execution.answered.completedDepth = native.answer.checkpoint.map Sigma.fst
  interruptedDepth : execution.answered.interruptedDepth = if native.answer.interrupted.isSome then
    some (PrivateCalls.Queries.Ordered.Publication.nextDepth native.answer.checkpoint) else none
  trace : Compared execution.live reader native.schedule

def checkAuthored {p mode start demand limit} (paper : PrivateCalls.Compile.Artifact) {schedule : String}
    (artifact : Verified paper.paper schedule) (sort : String) (reader : Reader)
    (native : PrivateCalls.Queries.Ordered.Journal.Checked p mode start demand limit)
    (emitted : Option PrivateCalls.Execution.OperandTrace.Program := none) :
    Except String (AuthoredComparison paper artifact sort reader native emitted) := do
  let execution ← certifyAuthored p mode sort paper artifact start demand limit emitted
  let answered := execution.answered
  let cut := if native.answer.interrupted.isSome then some (PrivateCalls.Queries.Ordered.Publication.nextDepth native.answer.checkpoint) else none
  if same : answered.report = native.answer.report ∧
      answered.completedDepth = native.answer.checkpoint.map Sigma.fst ∧ answered.interruptedDepth = cut then
    return ⟨execution,same.1,same.2.1,same.2.2,← compareRun execution.live reader native.schedule⟩
  else throw s!"live authored report {repr answered} disagrees with native result {repr native.answer.report} and cut at {cut}"

namespace Controls

private def publication (handle : Nat) : EventView :=
  ⟨.publish 0,[(handle,.reply [.term (.apply "Value" []),.term (.apply "Receipt" [])])]⟩

-- A consistent rename preserves sharing. Splitting one receipt's
-- identity fails even if the operation labels and decoded payloads agree.
#guard (compare [publication 1,publication 1] [publication 11,publication 11]).isOk
#guard !(compare [publication 1,publication 1] [publication 11,publication 12]).isOk

end Controls

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.TableRunner
