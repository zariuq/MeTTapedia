module

public import Lean.Elab.Tactic.Omega

/-! # Transition semantics of a FIFO call table

The evaluation schedule polls a FIFO queue. A new demand joins its tail, and
the first publication of an answer wakes subscribed callers. The last
activation of a drained entry must have read every dependency at its final
reply count. A successful poll and its initial work tick are distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

/-- A table key combines the called relation, assumption context, and
argument identities in one execution. -/
structure Key where
  mode : Nat
  context : Nat
  arguments : List Nat
  deriving DecidableEq, Repr

inductive Event where
  | openTable
  | request (slot : Nat) (key : Key)
  | read (slot count : Nat)
  | poll (slot : Nat)
  | drain
  | yield (slot answer : Nat)
  | finish (root : Nat) (answers : List Nat)
  | tick (allowed : Bool)
  deriving DecidableEq, Repr

def Event.cost : Event → Nat
  | .tick true => 1
  | _ => 0

/-- The number of successful work charges in a trace. -/
def Event.work (events : List Event) : Nat := (events.map Event.cost).sum

@[simp] theorem Event.work_nil : Event.work [] = 0 := rfl

@[simp] theorem Event.work_cons (event : Event) (events : List Event) :
    Event.work (event :: events) = event.cost + Event.work events := rfl

@[simp] theorem Event.work_append (before after : List Event) :
    Event.work (before ++ after) = Event.work before + Event.work after := by
  simp [Event.work]

def Event.polls : Event → Nat
  | .poll _ => 1
  | _ => 0

/-- Reads and administrative cleanup can remain in the journal after
the first denied charge. The replay cannot poll or certify a drain. -/
def Event.afterDenial : Event → Bool
  | .poll _ | .drain | .tick true => false
  | _ => true

inductive Phase where
  | ready
  | selected (slot : Nat)
  | active (slot : Nat)
  | drained
  deriving DecidableEq, Repr

structure Request where
  key : Key
  answers : List Nat := []
  callers : List Nat := []
  reads : List (Nat × Nat) := []
  scans : Nat := 0
  deriving Repr

structure Table where
  entries : Array Request := #[]
  queue : List Nat := []
  phase : Phase := .ready
  beginEvent : Nat := 0
  activationEvent : Nat := 0
  prior : Nat := 0
  inheritedCut : Bool := false
  /-- The successful start tick and slot of the enclosing activation. -/
  caller : Option (Nat × Nat) := none
  deriving Repr

def appendOnce (slots : List Nat) (slot : Nat) : List Nat :=
  if slot ∈ slots then slots else slots ++ [slot]

theorem wakes (queue callers : List Nat) :
    queue <+: callers.foldl appendOnce queue ∧ ∀ caller ∈ callers, caller ∈ callers.foldl appendOnce queue := by
  induction callers generalizing queue with
  | nil => simp
  | cons caller rest ih =>
    have appended : queue <+: appendOnce queue caller ∧ caller ∈ appendOnce queue caller := by
      unfold appendOnce
      split
      · exact ⟨⟨[],by simp⟩,by assumption⟩
      · exact ⟨⟨[caller],rfl⟩,by simp⟩
    obtain ⟨later,ready⟩ := ih (appendOnce queue caller)
    refine ⟨appended.1.trans later,?_⟩
    intro slot member
    rcases List.mem_cons.mp member with rfl | inRest
    · exact later.subset appended.2
    · exact ready slot inRest

/-- A drained table has a completed activation for each demand. Every read
in its last activation saw the current count, including earlier reads of a
dependency subsequently read again in the same activation. -/
def Table.Stable (table : Table) : Prop :=
  ∀ entry ∈ table.entries.toList, entry.scans > 0 ∧
    ∀ read ∈ entry.reads, (table.entries[read.1]?.map fun callee => callee.answers.length) = some read.2

instance (table : Table) : Decidable table.Stable := by
  unfold Table.Stable
  infer_instance

def Table.read (table : Table) (slot seen : Nat) : Except String Table := do
  let some producer := table.entries[slot]? | throw "read of an unknown call slot"
  unless producer.answers.length == seen do throw "read count disagrees with the producer table"
  match table.phase with
  | .active caller =>
    let entries := table.entries.modify slot fun entry => {entry with callers := appendOnce entry.callers caller}
    return {table with entries := entries.modify caller fun entry => {entry with reads := (slot,seen) :: entry.reads}}
  | .ready =>
    unless slot == 0 && table.entries.size == 1 do throw "only the first demand can precede activation"
    pure table
  | _ => throw "demand outside a running activation"

def Table.poll (table : Table) (slot : Nat) : Except String Table := do
  match table.phase with
  | .selected _ | .drained => throw "poll before finishing the previous transition"
  | .ready | .active _ =>
    let first :: rest := table.queue | throw "poll of an empty private queue"
    unless first == slot do throw "poll skipped an older private request"
    return {table with queue := rest, phase := .selected slot}

def Table.start (table : Table) (slot index : Nat) : Except String Table := do
  unless (table.entries[slot]?).isSome do throw "activation of an unknown call slot"
  return { table with
    phase := .active slot
    activationEvent := index
    entries := table.entries.modify slot fun entry => {entry with reads := [], scans := entry.scans + 1} }

def Table.drain (table : Table) : Except String Table := do
  if let .selected _ := table.phase then throw "drain before charging the selected request"
  unless table.queue.isEmpty && table.phase != .drained do throw "private queue drained with outstanding work"
  return {table with phase := .drained}

def Table.yield (table : Table) (slot answer : Nat) : Except String Table := do
  unless table.phase == .active slot do throw "publication outside its owning activation"
  let some entry := table.entries[slot]? | throw "publication at an unknown call slot"
  if answer = 0 ∨ answer ∈ entry.answers then throw "private call repeated or omitted a publication value"
  else
    return { table with
      queue := entry.callers.foldl appendOnce table.queue
      entries := table.entries.modify slot fun current => {current with answers := current.answers ++ [answer]} }

theorem Table.yield_state {before after : Table} {slot answer : Nat}
    (accepted : before.yield slot answer = .ok after) :
    ∃ publisher, before.entries[slot]? = some publisher ∧ after = {before with
      queue := publisher.callers.foldl appendOnce before.queue
      entries := before.entries.modify slot fun current => {current with answers := current.answers ++ [answer]} } := by
  by_cases owns : before.phase = .active slot
  · cases stored : before.entries[slot]? with
    | none => simp [Table.yield,owns,stored] at accepted
    | some publisher =>
      by_cases refused : answer = 0 ∨ answer ∈ publisher.answers
      · simp [Table.yield,owns,stored,refused] at accepted
      · have state : { before with
            queue := publisher.callers.foldl appendOnce before.queue
            entries := before.entries.modify slot fun entry => {entry with answers := entry.answers ++ [answer]} } = after := by
          simpa [Table.yield,owns,stored,refused,bind,Except.bind,pure,Except.pure] using accepted
        exact ⟨publisher,rfl,state.symm⟩
  · simp [Table.yield,owns,bind,Except.bind] at accepted

/-- Committing a new answer preserves the order of earlier replies and
the age of queued work. Every subscribed caller is then queued. -/
theorem Table.yield_spec {before after : Table} {slot answer : Nat}
    (accepted : before.yield slot answer = .ok after) :
    ∃ publisher, before.entries[slot]? = some publisher ∧
      after.entries[slot]? = some {publisher with answers := publisher.answers ++ [answer]} ∧
      (∀ other, other ≠ slot → after.entries[other]? = before.entries[other]?) ∧
      before.queue <+: after.queue ∧ ∀ caller ∈ publisher.callers, caller ∈ after.queue := by
  obtain ⟨publisher,stored,rfl⟩ := Table.yield_state accepted
  refine ⟨publisher,stored,by simp [Array.getElem?_modify,stored],?_,wakes ..⟩
  intro other different
  simp [Array.getElem?_modify,different.symm]

structure Finished where
  table : Table
  root : Request
  work : Nat
  endEvent : Nat
  outermost : Bool
  closed : Bool
  idle : closed = true → table.queue = [] ∧ table.Stable

structure State where
  tables : List Table := []
  finished : List Finished := []
  denied : Bool := false

/-- Root receipts in the order they were completed. Probes inside a
running caller remain in the full receipt log. -/
def State.outermostReceipts (state : State) : List Finished :=
  state.finished.reverse.filter (·.outermost)

def State.inside (state : State) (act : Table → Except String Table) : Except String State := do
  let table :: parents := state.tables | throw "scheduler action outside a private table"
  return {state with tables := (← act table) :: parents}

def State.seal (state : State) (work event slot : Nat) (answers : List Nat) : Except String State := do
  let table :: parents := state.tables | throw "finish without a private table"
  unless slot == 0 do throw "result belongs to a different root slot"
  let some root := table.entries[slot]? | throw "private table finished without a root"
  unless root.answers == answers do throw "root results disagree with the publication sequence"
  if table.phase = .drained then
    if idle : table.queue = [] ∧ table.Stable then
      return { state with
        tables := parents
        finished := ⟨table,root,work,event,parents.isEmpty,true,fun _ => idle⟩ :: state.finished }
    else throw "drained table contains an unserved request or a stale read"
  else
    unless state.denied do throw "private table finished before its queue drained"
    return { state with
      tables := parents
      finished := ⟨table,root,work,event,parents.isEmpty,false,fun h => by cases h⟩ :: state.finished }

def advance (limit spent index : Nat) (state : State) : Event → Except String State
  | .openTable => do
    let caller ← match state.tables with
      | [] => pure none
      | parent :: _ =>
        match parent.phase with
        | .active slot => pure (some (parent.activationEvent,slot))
        | _ => throw "nested table outside a running activation"
    let table : Table := {beginEvent := index, prior := spent, inheritedCut := state.denied, caller}
    return {state with tables := table :: state.tables}
  | .request slot key => state.inside fun table => do
    unless slot == table.entries.size && !table.entries.any (·.key == key) do
      throw "new call slot duplicates a private request"
    ({table with entries := table.entries.push {key}, queue := table.queue ++ [slot]} : Table).read slot 0
  | .read slot seen => state.inside (·.read slot seen)
  | .poll slot => do
    if state.denied then throw "poll after the native work cut"
    else state.inside (·.poll slot)
  | .drain => do
    if state.denied then throw "drain after the native work cut"
    state.inside Table.drain
  | .yield slot answer => state.inside (·.yield slot answer)
  | .finish root answers => state.seal spent index root answers
  | .tick allowed => do
    unless limit > 0 && allowed == decide (spent < limit) do throw "native tick disagrees with its remaining work"
    let table :: _ := state.tables | throw "native work tick without a private table"
    match table.phase with
    | .selected slot =>
      if allowed then state.inside (·.start slot index) else pure {state with denied := true}
    | .active _ => pure {state with denied := state.denied || !allowed}
    | _ => throw "native work tick outside a selected activation"

def replayFrom (limit : Nat) : Nat → Nat → State → List Event → Except String State
  | _, _, state, [] => pure state
  | spent, index, state, event :: rest => do
    let next ← advance limit spent index state event
    replayFrom limit (spent + event.cost) (index + 1) next rest

def replay (limit : Nat) (events : List Event) : Except String State := replayFrom limit 0 0 {} events

theorem replayFrom_append (limit spent index : Nat) (state : State) (before after : List Event) :
    replayFrom limit spent index state (before ++ after) =
      (replayFrom limit spent index state before).bind (fun middle =>
        replayFrom limit (spent + Event.work before) (index + before.length) middle after) := by
  induction before generalizing spent index state with
  | nil => simp [replayFrom,Except.bind,pure,Except.pure]
  | cons event rest ih =>
    cases stepped : advance limit spent index state event with
    | error reason => simp [replayFrom,stepped,bind,Except.bind]
    | ok middle =>
      have indexSplit : index + 1 + rest.length = index + (rest.length + 1) := by omega
      simp [replayFrom,stepped,bind,Except.bind,ih,
        Nat.add_assoc spent event.cost (Event.work rest),indexSplit]

private theorem advance_tick {limit spent index : Nat} {state next : State} {allowed : Bool}
    (stepped : advance limit spent index state (.tick allowed) = .ok next) : allowed = decide (spent < limit) := by
  by_cases correct : allowed = decide (spent < limit)
  · exact correct
  · simp [advance,correct,bind,Except.bind,throw] at stepped

theorem State.inside_state {s next : State} {act : Table → Except String Table}
    (stepped : s.inside act = .ok next) :
    ∃ head parents changed, s.tables = head :: parents ∧ act head = .ok changed ∧
      next = {s with tables := changed :: parents} := by
  cases stack : s.tables with
  | nil => simp [State.inside,stack,throw] at stepped
  | cons table parents =>
    cases changed : act table <;> simp [State.inside,stack,changed,bind,Except.bind,pure,Except.pure] at stepped
    case ok result => exact ⟨table,parents,result,rfl,changed,stepped.symm⟩

theorem State.inside_denied {s next : State} {act : Table → Except String Table}
    (stepped : s.inside act = .ok next) : next.denied = s.denied := by
  obtain ⟨_,_,_,_,_,rfl⟩ := State.inside_state stepped
  rfl

theorem State.seal_state {s next : State} {work event slot : Nat} {answers : List Nat}
    (stepped : s.seal work event slot answers = .ok next) :
    ∃ head parents receipt, s.tables = head :: parents ∧ (receipt : Finished).table = head ∧
      next = {s with tables := parents, finished := receipt :: s.finished} ∧
      (s.denied = false → receipt.closed = true) := by
  by_cases rootSlot : slot = 0
  · subst slot
    cases stack : s.tables with
    | nil => simp [State.seal,stack,throw] at stepped
    | cons table parents =>
      cases stored : table.entries[0]? with
      | none => simp [State.seal,stack,stored,throw] at stepped
      | some root =>
        by_cases same : root.answers = answers
        · by_cases drained : table.phase = .drained
          · by_cases stable : table.queue = [] ∧ table.Stable
            · simp [State.seal,stack,stored,same,drained,stable,pure,Except.pure] at stepped
              exact ⟨table,parents,_,rfl,rfl,stepped.symm,fun _ => rfl⟩
            · simp [State.seal,stack,stored,same,drained,stable,throw] at stepped
          · cases denied : s.denied <;>
              simp [State.seal,stack,stored,same,drained,denied,bind,Except.bind,pure,Except.pure,throw] at stepped
            case true => exact ⟨table,parents,_,rfl,rfl,stepped.symm,fun clear => by cases clear⟩
        · simp [State.seal,stack,stored,same,bind,Except.bind,throw] at stepped
  · cases stack : s.tables <;> simp [State.seal,stack,rootSlot,bind,Except.bind,throw] at stepped

private theorem State.seal_denied {s next : State} {work event slot : Nat} {answers : List Nat}
    (stepped : s.seal work event slot answers = .ok next) : next.denied = s.denied := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := State.seal_state stepped
  rfl

private theorem State.inside_keeps_finished {s next : State} {act : Table → Except String Table}
    (stepped : s.inside act = .ok next) : s.finished <:+ next.finished := by
  obtain ⟨_,_,_,_,_,rfl⟩ := State.inside_state stepped
  exact List.suffix_refl _

private theorem advance_keeps_finished {limit spent index : Nat} {s next : State} {event : Event}
    (stepped : advance limit spent index s event = .ok next) : s.finished <:+ next.finished := by
  cases event with
  | request _ _ | read _ _ | yield _ _ => exact State.inside_keeps_finished stepped
  | poll _ | drain =>
    cases cut : s.denied
    · exact State.inside_keeps_finished (by simpa [advance,cut] using stepped)
    · simp [advance,cut,bind,Except.bind,throw] at stepped
  | openTable =>
    cases stack : s.tables with
    | nil =>
      simp [advance,stack,bind,Except.bind,pure,Except.pure] at stepped
      subst next
      exact List.suffix_refl _
    | cons table parents =>
      cases phase : table.phase <;>
        simp [advance,stack,phase,bind,Except.bind,pure,Except.pure,throw] at stepped
      subst next
      exact List.suffix_refl _
  | finish _ _ =>
    obtain ⟨_,_,result,_,_,rfl,_⟩ := State.seal_state stepped
    exact List.suffix_cons result _
  | tick allowed =>
    by_cases valid : (limit > 0 && allowed == decide (spent < limit)) = true
    · cases stack : s.tables with
      | nil => simp [advance,valid,stack,throw] at stepped
      | cons table parents =>
        cases phase : table.phase with
        | ready | drained => simp [advance,valid,stack,phase,throw] at stepped
        | active slot =>
          simp [advance,valid,stack,phase,pure,Except.pure] at stepped
          subst next
          exact List.suffix_refl _
        | selected slot =>
          cases allowed with
          | false =>
            have allowed : 0 < limit ∧ limit ≤ spent := by simpa using valid
            simp [advance,allowed.1,Nat.not_lt.mpr allowed.2,stack,phase,pure,Except.pure] at stepped
            subst next
            exact List.suffix_refl _
          | true =>
            have allowed : 0 < limit ∧ spent < limit := by simpa using valid
            exact State.inside_keeps_finished (by simpa [advance,allowed.1,allowed.2,stack,phase] using stepped)
    · simp [advance,valid,bind,Except.bind,throw] at stepped

/-- Later scheduling steps leave earlier completed receipts in order. -/
theorem replayFrom_keeps_finished {limit spent index : Nat} {s next : State} {events : List Event}
    (ran : replayFrom limit spent index s events = .ok next) : s.finished <:+ next.finished := by
  induction events generalizing spent index s with
  | nil =>
    simp [replayFrom,pure,Except.pure] at ran
    subst next
    exact List.suffix_refl _
  | cons event rest ih =>
    cases stepped : advance limit spent index s event with
    | error err => simp [replayFrom,stepped,bind,Except.bind] at ran
    | ok middle =>
      have tail : replayFrom limit (spent + event.cost) (index + 1) middle rest = .ok next := by
        simpa [replayFrom,stepped,bind,Except.bind] using ran
      exact (advance_keeps_finished stepped).trans (ih tail)

def State.Uncut (s : State) : Prop :=
  s.denied = false ∧ ∀ run ∈ s.finished, run.closed = true

private theorem State.inside_uncut {s next : State} {act : Table → Except String Table}
    (before : s.Uncut) (stepped : s.inside act = .ok next) : next.Uncut := by
  obtain ⟨_,_,_,_,_,rfl⟩ := State.inside_state stepped
  exact before

theorem advance_uncut {limit spent index : Nat} {s next : State} {event : Event}
    (before : s.Uncut) (paid : event ≠ .tick false) (stepped : advance limit spent index s event = .ok next) :
    next.Uncut := by
  cases event with
  | request _ _ | read _ _ | yield _ _ => exact State.inside_uncut before stepped
  | poll _ | drain =>
    apply State.inside_uncut before
    simpa [advance,before.1,bind,Except.bind] using stepped
  | openTable =>
    cases stack : s.tables with
    | nil =>
      simp [advance,stack,bind,Except.bind,pure,Except.pure] at stepped
      subst next
      exact before
    | cons table parents =>
      cases phase : table.phase <;>
        simp [advance,stack,phase,bind,Except.bind,pure,Except.pure,throw] at stepped
      subst next
      exact before
  | finish _ _ =>
    obtain ⟨_,_,receipt,_,_,rfl,closed⟩ := State.seal_state stepped
    refine ⟨before.1,?_⟩
    intro run recorded
    rcases List.mem_cons.mp recorded with rfl | earlier
    · exact closed before.1
    · exact before.2 run earlier
  | tick allowed =>
    cases allowed with
    | false => exact (paid rfl).elim
    | true =>
      have enough : spent < limit := of_decide_eq_true (advance_tick stepped).symm
      have positive : 0 < limit := by omega
      cases stack : s.tables with
      | nil => simp [advance,positive,enough,stack,throw] at stepped
      | cons table parents =>
        cases phase : table.phase with
        | selected slot =>
          exact State.inside_uncut before (by simpa [advance,positive,enough,stack,phase] using stepped)
        | active slot =>
          simp [advance,positive,enough,stack,phase,pure,Except.pure] at stepped
          subst next
          exact before
        | ready | drained => simp [advance,positive,enough,stack,phase,throw] at stepped

theorem replayFrom_uncut {limit spent index : Nat} {s next : State} {events : List Event}
    (before : s.Uncut) (paid : .tick false ∉ events)
    (replayed : replayFrom limit spent index s events = .ok next) : next.Uncut := by
  induction events generalizing spent index s with
  | nil =>
    simp [replayFrom,pure,Except.pure] at replayed
    subst next
    exact before
  | cons event rest ih =>
    cases stepped : advance limit spent index s event with
    | error err => simp [replayFrom,stepped,bind,Except.bind] at replayed
    | ok middle =>
      have tail : replayFrom limit (spent + event.cost) (index + 1) middle rest = .ok next := by
        simpa [replayFrom,stepped,bind,Except.bind] using replayed
      have first : event ≠ .tick false := fun eq => paid (List.mem_cons.mpr (.inl eq.symm))
      exact ih (advance_uncut before first stepped) (fun later => paid (List.mem_cons_of_mem _ later)) tail

private theorem advance_marks_denial {limit spent index : Nat} {state next : State}
    (stepped : advance limit spent index state (.tick false) = .ok next) : next.denied = true := by
  have spentAll := of_decide_eq_false (advance_tick stepped).symm
  by_cases positive : limit > 0
  · cases stack : state.tables with
    | nil => simp [advance,positive,spentAll,stack,throw] at stepped
    | cons table parents =>
      cases phase : table.phase <;>
        simp [advance,positive,spentAll,stack,phase,pure,Except.pure,throw] at stepped
      all_goals rw [← stepped]
  · simp [advance,positive,bind,Except.bind,throw] at stepped

private theorem advance_after_denial {limit index : Nat} {state next : State} {event : Event}
    (denied : state.denied = true) (stepped : advance limit limit index state event = .ok next) :
    next.denied = true ∧ event.afterDenial = true := by
  cases event with
  | request _ _ | read _ _ | yield _ _ =>
    simp only [advance] at stepped
    exact ⟨(State.inside_denied stepped).trans denied,rfl⟩
  | finish _ _ => exact ⟨(State.seal_denied stepped).trans denied,rfl⟩
  | tick allowed =>
    cases allowed
    · exact ⟨advance_marks_denial stepped,rfl⟩
    · simpa using advance_tick stepped
  | poll _ | drain => simp [advance,denied,bind,Except.bind,throw] at stepped
  | openTable =>
    cases stack : state.tables with
    | nil =>
      simp [advance,stack,bind,Except.bind,pure,Except.pure] at stepped
      exact ⟨by rw [← stepped]; exact denied,rfl⟩
    | cons table parents =>
      cases phase : table.phase <;>
        simp [advance,stack,phase,bind,Except.bind,pure,Except.pure,throw] at stepped
      exact ⟨by rw [← stepped]; exact denied,rfl⟩

private theorem noWorkAfterDenial {event : Event} (safe : event.afterDenial = true) : event.cost = 0 := by
  cases event with
  | tick allowed => cases allowed <;> first | rfl | cases safe
  | _ => rfl

theorem replayFrom_after_denial {limit index : Nat} {state last : State} {events : List Event}
    (denied : state.denied = true) (replayed : replayFrom limit limit index state events = .ok last) :
    last.denied = true ∧ events.all Event.afterDenial = true := by
  induction events generalizing index state with
  | nil =>
    simp [replayFrom,pure,Except.pure] at replayed
    subst last
    exact ⟨denied,rfl⟩
  | cons event rest ih =>
    cases step : advance limit limit index state event with
    | error reason => simp [replayFrom,step,bind,Except.bind] at replayed
    | ok next =>
      obtain ⟨kept,safe⟩ := advance_after_denial denied step
      have tail : replayFrom limit limit (index + 1) next rest = .ok last := by
        simpa [replayFrom,step,bind,Except.bind,noWorkAfterDenial safe] using replayed
      obtain ⟨lastDenied,restSafe⟩ := ih kept tail
      exact ⟨lastDenied,by simp [safe,restSafe]⟩

private theorem advance_work_le {limit spent index : Nat} {state next : State} {event : Event}
    (bounded : spent ≤ limit) (stepped : advance limit spent index state event = .ok next) :
    spent + event.cost ≤ limit := by
  cases event with
  | tick allowed =>
    cases allowed
    · simpa [Event.cost] using bounded
    · have enough := of_decide_eq_true (advance_tick stepped).symm
      simp only [Event.cost]
      omega
  | _ => simpa [Event.cost] using bounded

theorem replayFrom_work_le {limit spent index : Nat} {state last : State} {events : List Event}
    (bounded : spent ≤ limit) (replayed : replayFrom limit spent index state events = .ok last) :
    spent + Event.work events ≤ limit := by
  induction events generalizing spent index state with
  | nil => simpa using bounded
  | cons event rest ih =>
    cases stepped : advance limit spent index state event with
    | error reason => simp [replayFrom,stepped,bind,Except.bind] at replayed
    | ok next =>
      have tail : replayFrom limit (spent + event.cost) (index + 1) next rest = .ok last := by
        simpa [replayFrom,stepped,bind,Except.bind] using replayed
      simpa [Nat.add_assoc] using ih (advance_work_le bounded stepped) tail

theorem replayFrom_at_denial {limit spent index : Nat} {state last : State} {before after : List Event}
    (bounded : spent ≤ limit)
    (replayed : replayFrom limit spent index state (before ++ .tick false :: after) = .ok last) :
    spent + Event.work before = limit ∧ Event.work after = 0 ∧
      after.all Event.afterDenial = true := by
  rw [replayFrom_append] at replayed
  cases entered : replayFrom limit spent index state before with
  | error reason => simp [entered,Except.bind] at replayed
  | ok middle =>
    let work := spent + Event.work before
    let ix := index + before.length
    have tail : replayFrom limit work ix middle (.tick false :: after) = .ok last := by
      simpa [entered,Except.bind,work,ix] using replayed
    cases denied : advance limit work ix middle (.tick false) with
    | error reason => simp [replayFrom,denied,bind,Except.bind] at tail
    | ok stopped =>
      have cap : work = limit :=
        Nat.le_antisymm (replayFrom_work_le bounded entered)
          (Nat.le_of_not_gt (of_decide_eq_false (advance_tick denied).symm))
      have remaining : replayFrom limit work (ix + 1) stopped after = .ok last := by
        simpa [replayFrom,denied,Event.cost,bind,Except.bind] using tail
      have within := replayFrom_work_le (Nat.le_of_eq cap) remaining
      have safe := replayFrom_after_denial (advance_marks_denial denied) (cap ▸ remaining)
      exact ⟨cap,by omega,safe.2⟩

/-- A replay with a clear clock has no denied tick in its prefix. -/
theorem replayFrom_no_denied_tick {limit spent index : Nat} {state last : State} {events : List Event}
    (bounded : spent ≤ limit) (replayed : replayFrom limit spent index state events = .ok last)
    (clear : last.denied = false) : .tick false ∉ events := by
  intro cut
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp cut
  have cap := (replayFrom_at_denial bounded replayed).1
  rw [replayFrom_append] at replayed
  cases entered : replayFrom limit spent index state before with
  | error reason => simp [entered,Except.bind] at replayed
  | ok middle =>
    have tail : replayFrom limit limit (index + before.length) middle (.tick false :: after) = .ok last := by
      simpa [entered,Except.bind,cap] using replayed
    cases stopped : advance limit limit (index + before.length) middle (.tick false) with
    | error reason => simp [replayFrom,stopped,bind,Except.bind] at tail
    | ok next =>
      have afterCut : replayFrom limit limit (index + before.length + 1) next after = .ok last := by
        simpa [replayFrom,stopped,Event.cost,bind,Except.bind] using tail
      have denied := (replayFrom_after_denial (advance_marks_denial stopped) afterCut).1
      rw [clear] at denied
      contradiction

theorem replay_closed_tables {limit : Nat} {events : List Event} {state : State}
    (replayed : replay limit events = .ok state) (clear : state.denied = false) :
    ∀ result ∈ state.finished, result.closed = true :=
  (replayFrom_uncut ⟨rfl,by simp⟩ (replayFrom_no_denied_tick (Nat.zero_le limit) replayed clear) replayed).2

private theorem advance_with_work {old limit spent index : Nat} {state next : State} {event : Event}
    (paid : event ≠ .tick false) (enough : spent + event.cost ≤ limit)
    (stepped : advance old spent index state event = .ok next) : advance limit spent index state event = .ok next := by
  cases event with
  | tick allowed =>
    cases allowed with
    | false => exact (paid rfl).elim
    | true =>
      have oldRoom := of_decide_eq_true (advance_tick stepped).symm
      have oldPositive : 0 < old := by omega
      have room : spent < limit := by simp only [Event.cost] at enough; omega
      have positive : 0 < limit := by omega
      simpa [advance,oldRoom,oldPositive,room,positive] using stepped
  | _ => exact stepped

/-- A transcript of paid ticks and administrative events replays at any
allowance that covers their total work, including exact exhaustion at
the final charged operation. -/
theorem replayFrom_with_work {old limit spent index : Nat} {state last : State} {events : List Event}
    (paid : .tick false ∉ events) (enough : spent + Event.work events ≤ limit)
    (replayed : replayFrom old spent index state events = .ok last) :
    replayFrom limit spent index state events = .ok last := by
  induction events generalizing spent index state with
  | nil => exact replayed
  | cons event rest ih =>
    have each : event ≠ .tick false := fun eq => paid (List.mem_cons.mpr (.inl eq.symm))
    have below : spent + event.cost ≤ limit := by simp only [Event.work_cons] at enough; omega
    have remaining : spent + event.cost + Event.work rest ≤ limit := by
      simpa only [Event.work_cons,Nat.add_assoc] using enough
    cases stepped : advance old spent index state event with
    | error reason => simp [replayFrom,stepped,bind,Except.bind] at replayed
    | ok next =>
      have first := advance_with_work each below stepped
      rw [replayFrom,first]
      apply ih (fun h => paid (List.mem_cons_of_mem _ h)) remaining
      simpa [replayFrom,stepped,bind,Except.bind] using replayed

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
