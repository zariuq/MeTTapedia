module

import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Invariants
import all Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda
meta import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda
meta import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Invariants
meta import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Replay

/-! # Progress of bounded private-call tables

A provider completes one selected activation, including any subsidiary
tables. If the enclosing registry and its publications are bounded, the
FIFO schedule consumes only finitely many activations. Each activation
is charged on the same clock, including its subsidiary work.
-/

public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

open private Table.poll_bounded Table.start_bounded replayFrom_empty_agenda tally_same
  from Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Agenda

namespace Progress

structure Bounds where
  requests : Nat
  publications : Nat
  activationWork : Nat
  deriving DecidableEq, Repr

@[expose] def Bounds.polls (bounds : Bounds) : Nat := bounds.requests * (bounds.publications + 1)

@[expose] def Bounds.work (bounds : Bounds) : Nat := bounds.polls * bounds.activationWork

theorem replay_append {limit : Nat} {events suffix : List Event} {state after : State}
    (before : replay limit events = .ok state)
    (tail : replayFrom limit (Event.work events) events.length state suffix = .ok after) :
    replay limit (events ++ suffix) = .ok after := by
  simpa [replay,replayFrom_append,Event.work,show replayFrom limit 0 0 {} events = .ok state from before,Except.bind]
    using tail

theorem replay_keeps_finished {limit : Nat} {events extended : List Event} {state after : State}
    (before : replay limit events = .ok state) (later : replay limit extended = .ok after)
    (extendsEvents : events <+: extended) : state.finished <:+ after.finished := by
  obtain ⟨suffix,rfl⟩ := extendsEvents
  change replayFrom limit 0 0 {} events = .ok state at before
  rw [replay,replayFrom_append,before] at later
  exact replayFrom_keeps_finished (by simpa [Except.bind] using later)

/-- A replay prefix paused between activations of an outer table. The
allowance `prior` accounts for work before the counted activations. -/
structure Cursor (bounds : Bounds) (limit prior : Nat) where
  events : List Event
  state : State
  table : Table
  top : state.tables = [table]
  between : table.phase = .ready ∨ ∃ slot, table.phase = .active slot
  uncut : state.denied = false
  replayed : replay limit events = .ok state
  root : ∃ request : Request, table.entries[0]? = some request
  requests : table.entries.size ≤ bounds.requests
  publications : table.publicationCount ≤ bounds.publications
  work : Event.work events ≤ prior + table.pollCount * bounds.activationWork

variable {bounds : Bounds} {limit prior : Nat}

/-- Open the next outer table on the same work clock. Root registration
does not spend an activation tick. -/
@[expose] def openAfter (bounds : Bounds) (key : Key) (room : 0 < bounds.requests)
    {events : List Event} {state : State} (before : replay limit events = .ok state)
    (empty : state.tables = []) (uncut : state.denied = false) : Cursor bounds limit (Event.work events) := by
  let table : Table := {entries := #[{key}],queue := [0],beginEvent := events.length,prior := Event.work events}
  exact {
    events := events ++ [.openTable,.request 0 key]
    state := {state with tables := [table]}
    table
    top := rfl
    between := .inl rfl
    uncut
    replayed := replay_append before (by
      simp [replayFrom,advance,State.inside,Table.read,empty,uncut,table,bind,Except.bind,pure,Except.pure])
    root := ⟨{key},rfl⟩
    requests := room
    publications := by simp [Table.publicationCount,table,tally]
    work := by simp [Event.work,Event.cost,Table.pollCount,Phase.selectedCount,tally,table] }

def openRoot (bounds : Bounds) (limit : Nat) (key : Key) (room : 0 < bounds.requests) : Cursor bounds limit 0 :=
  openAfter bounds key room (events := []) (state := {}) rfl rfl rfl

theorem Cursor.polls_le (cursor : Cursor bounds limit prior) :
    cursor.table.pollCount + cursor.table.queue.length ≤ bounds.polls :=
  Nat.le_trans (replay_live_poll_bound cursor.replayed (table := cursor.table) (by simp [cursor.top]))
    (Nat.mul_le_mul cursor.requests (Nat.succ_le_succ cursor.publications))

private theorem Cursor.pending_lt (cursor : Cursor bounds limit prior) {slot : Nat} {tail : List Nat}
    (queued : cursor.table.queue = slot :: tail) : cursor.table.pollCount < bounds.polls := by
  have remaining := cursor.polls_le
  rw [queued,List.length_cons] at remaining
  omega

theorem Cursor.next_work (cursor : Cursor bounds limit prior) {slot : Nat} {tail : List Nat}
    (queued : cursor.table.queue = slot :: tail) (enough : prior + bounds.work ≤ limit) :
    Event.work cursor.events + bounds.activationWork ≤ limit := by
  calc
    _ ≤ prior + cursor.table.pollCount * bounds.activationWork + bounds.activationWork :=
      Nat.add_le_add_right cursor.work _
    _ = prior + (cursor.table.pollCount + 1) * bounds.activationWork := by
      simp [Nat.add_mul,Nat.add_assoc]
    _ ≤ prior + bounds.work := Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (cursor.pending_lt queued)) _
    _ ≤ limit := enough

/-- Polling and paying for the oldest request starts a single activation. -/
structure Started (cursor : Cursor bounds limit prior) (slot : Nat) where
  state : State
  table : Table
  top : state.tables = [table]
  active : table.phase = .active slot
  uncut : state.denied = false
  performed : replayFrom limit (Event.work cursor.events) cursor.events.length cursor.state
    [.poll slot,.tick true] = .ok state
  polls : table.pollCount = cursor.table.pollCount + 1
  retained : cursor.table.Extends table
  requests : table.entries.size = cursor.table.entries.size
  publications : table.publicationCount = cursor.table.publicationCount
  consumed : cursor.table.queue = slot :: table.queue

def Cursor.start (cursor : Cursor bounds limit prior) {slot : Nat} {tail : List Nat}
    (queued : cursor.table.queue = slot :: tail) (paid : Event.work cursor.events < limit) :
    Started cursor slot := by
  let selected := {cursor.table with queue := tail,phase := .selected slot}
  let middle := {cursor.state with tables := [selected]}
  let update := fun entry : Request => {entry with reads := [],scans := entry.scans + 1}
  let started := {selected with
    phase := .active slot, activationEvent := cursor.events.length + 1
    entries := selected.entries.modify slot update}
  have known := replay_live_queued cursor.replayed (table := cursor.table) (by simp [cursor.top])
    (show slot ∈ cursor.table.queue by simp [queued])
  have poll : Table.poll cursor.table slot = .ok selected := by
    rcases cursor.between with phase | ⟨_,phase⟩ <;>
      simp [Table.poll,phase,queued,selected,pure,Except.pure]
  have charge : Table.start selected slot (cursor.events.length + 1) = .ok started := by
    have present : (selected.entries[slot]?).isSome = true := by
      simp [selected,Array.getElem?_eq_getElem known]
    simp [Table.start,present,started,update,pure,Except.pure]
  have first : advance limit (Event.work cursor.events) cursor.events.length cursor.state (.poll slot) =
      .ok middle := by
    simp [advance,cursor.uncut,State.inside,cursor.top,poll,middle,bind,Except.bind,pure,Except.pure]
  have second : advance limit (Event.work cursor.events) (cursor.events.length + 1) middle (.tick true) =
      .ok {cursor.state with tables := [started]} := by
    have positive : 0 < limit := by omega
    simp [advance,middle,selected,positive,paid,State.inside,
      show Table.start {cursor.table with queue := tail,phase := .selected slot} slot
        (cursor.events.length + 1) = .ok started from charge,bind,Except.bind,pure,Except.pure]
  have agenda := (replayFrom_empty_agenda cursor.replayed).1.1 cursor.table (by simp [cursor.top])
  have count := Table.poll_bounded agenda poll
  refine ⟨{cursor.state with tables := [started]},started,rfl,rfl,cursor.uncut,?_,
    (Table.start_bounded count.1 rfl charge).2.trans count.2,?_,by simp [started,selected],?_,queued⟩
  · simp [replayFrom,first,second,Event.cost,bind,Except.bind,pure,Except.pure]
  · refine ⟨rfl,?_⟩
    intro index entry saved
    by_cases same : index = slot
    · subst index
      exact ⟨update entry,by simp [started,selected,Array.getElem?_modify,saved],rfl,
        List.prefix_refl _,List.prefix_refl _⟩
    · have reverse : slot ≠ index := fun equal => same equal.symm
      exact ⟨entry,by simp [started,selected,Array.getElem?_modify,saved,reverse],rfl,
        List.prefix_refl _,List.prefix_refl _⟩
  · exact tally_same cursor.table.entries (·.answers.length) update slot (fun _ => rfl)

/-- One activation returns to its own table. It may read or publish there
and may open and finish subsidiary tables. Its charge includes the start
tick and all subsidiary work. -/
structure Activation {cursor : Cursor bounds limit prior} {slot : Nat}
    (started : Started cursor slot) where
  events : List Event
  state : State
  table : Table
  top : state.tables = [table]
  active : table.phase = .active slot
  uncut : state.denied = false
  performed : replayFrom limit (Event.work cursor.events + 1) (cursor.events.length + 2)
    started.state events = .ok state
  retained : started.table.Extends table
  sameActivation : table.activationEvent = started.table.activationEvent
  polls : table.pollCount = started.table.pollCount
  pending : started.table.queue <+: table.queue
  requests : table.entries.size ≤ bounds.requests
  publications : table.publicationCount ≤ bounds.publications
  work : 1 + Event.work events ≤ bounds.activationWork

private def Request.retainedIn (before : Request) : Option Request → Bool
  | none => false
  | some after => before.key == after.key && before.answers.isPrefixOf after.answers &&
      before.callers.isPrefixOf after.callers

private theorem Request.retainedIn_iff {before : Request} {current : Option Request} :
    Request.retainedIn before current = true ↔ ∃ after, current = some after ∧ before.key = after.key ∧
      before.answers <+: after.answers ∧ before.callers <+: after.callers := by
  cases current <;> simp [Request.retainedIn,Bool.and_eq_true,and_assoc]

private def Table.checkExtends (before after : Table) : Bool :=
  before.beginEvent == after.beginEvent &&
    before.entries.toList.zipIdx.all (fun (entry,slot) => Request.retainedIn entry after.entries[slot]?)

private theorem Table.checkExtends_sound {before after : Table} (accepted : Table.checkExtends before after = true) :
    before.Extends after := by
  simp only [Table.checkExtends,Bool.and_eq_true] at accepted
  refine ⟨beq_iff_eq.mp accepted.1,?_⟩
  intro slot entry known
  have member : (entry,slot) ∈ before.entries.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using known)
  exact Request.retainedIn_iff.mp (List.all_eq_true.mp accepted.2 _ member)

/-- Qualify a single completed activation against the shared clock, its
own priority in the queue, and the admitted registry and reply bounds. -/
def Activation.check {cursor : Cursor bounds limit prior} {slot : Nat}
    (started : Started cursor slot) (events : List Event) : Option (Activation started) := do
  match performed : replayFrom limit (Event.work cursor.events + 1) (cursor.events.length + 2)
      started.state events with
  | .error _ => none
  | .ok state =>
    match top : state.tables with
    | [table] =>
      if accepted : table.phase = .active slot ∧ state.denied = false ∧ Table.checkExtends started.table table = true ∧
          table.activationEvent = started.table.activationEvent ∧ table.pollCount = started.table.pollCount ∧
          started.table.queue.isPrefixOf table.queue = true ∧ table.entries.size ≤ bounds.requests ∧
          table.publicationCount ≤ bounds.publications ∧ 1 + Event.work events ≤ bounds.activationWork then
        let ⟨active,uncut,retained,owner,polls,pending,requests,publications,work⟩ := accepted
        some ⟨events,state,table,top,active,uncut,performed,Table.checkExtends_sound retained,owner,polls,
          List.isPrefixOf_iff_prefix.mp pending,requests,publications,work⟩
      else none
    | _ => none

def Cursor.resume {cursor : Cursor bounds limit prior} {slot : Nat}
    {started : Started cursor slot} (body : Activation started) : Cursor bounds limit prior where
  events := cursor.events ++ ([.poll slot,.tick true] ++ body.events)
  state := body.state
  table := body.table
  top := body.top
  between := .inr ⟨slot,body.active⟩
  uncut := body.uncut
  replayed := replay_append cursor.replayed (by
    rw [replayFrom_append,started.performed]
    simpa [Event.work,Event.cost,Except.bind] using body.performed)
  root := by
    obtain ⟨_,present⟩ := cursor.root
    obtain ⟨root,read,_,_,_⟩ := (started.retained.trans body.retained).entries 0 _ present
    exact ⟨root,read⟩
  requests := body.requests
  publications := body.publications
  work := by
    rw [Event.work_append,Event.work_append,show Event.work [.poll slot,.tick true] = 1 from rfl,body.polls,started.polls]
    simpa [Nat.add_mul,Nat.add_assoc] using Nat.add_le_add cursor.work body.work

theorem Cursor.resume_polls {cursor : Cursor bounds limit prior} {slot : Nat}
    {started : Started cursor slot} (body : Activation started) :
    (Cursor.resume body).table.pollCount = cursor.table.pollCount + 1 :=
  body.polls.trans started.polls

/-- A language supplies one total activation under its admitted-state
invariant. Its work includes all subsidiary calls, and its result restores
the invariant for the next poll. -/
abbrev Provider (admitted : Cursor bounds limit prior → Prop) :=
  ∀ (cursor : Cursor bounds limit prior) (slot : Nat) (started : Started cursor slot),
    admitted cursor → Event.work cursor.events + bounds.activationWork ≤ limit →
    {body : Activation started // admitted (Cursor.resume body)}

/-- A certified extension that closes the outer table with a fresh root
receipt. Its work bound includes the starting prefix. -/
structure Completion (admitted : Cursor bounds limit prior → Prop) (cursor : Cursor bounds limit prior) where
  suffix : List Event
  state : State
  result : Finished
  replayed : replay limit (cursor.events ++ suffix) = .ok state
  closedStack : state.tables = []
  uncut : state.denied = false
  last : state.finished.head? = some result
  closed : result.closed = true
  outermost : result.outermost = true
  root : result.table.entries[0]? = some result.root
  retained : cursor.table.Extends result.table
  served : ∀ slot ∈ cursor.table.queue, .poll slot ∈ suffix
  polls : result.table.pollCount ≤ bounds.polls
  completedAt : result.endEvent + 1 = (cursor.events ++ suffix).length
  clock : result.work = Event.work (cursor.events ++ suffix)
  work : Event.work (cursor.events ++ suffix) ≤ prior + bounds.work
  beforeDrain : ∃ idle, admitted idle ∧ {idle.table with phase := .drained} = result.table ∧
    idle.events ++ [.drain,.finish 0 result.root.answers] = cursor.events ++ suffix

variable {admitted : Cursor bounds limit prior → Prop}

@[expose] def Completion.events {cursor : Cursor bounds limit prior} (done : Completion admitted cursor) : List Event :=
  cursor.events ++ done.suffix

private def Cursor.close (cursor : Cursor bounds limit prior) (lawful : admitted cursor)
    (empty : cursor.table.queue = []) : Completion admitted cursor :=
  match present : cursor.table.entries[0]? with
  | none => False.elim (by obtain ⟨_,read⟩ := cursor.root; simp [present] at read)
  | some root => by
    let table := {cursor.table with phase := .drained}
    let drained := {cursor.state with tables := [table]}
    have step : advance limit (Event.work cursor.events) cursor.events.length cursor.state .drain = .ok drained := by
      rcases cursor.between with phase | ⟨_,phase⟩ <;>
        simp [advance,cursor.uncut,State.inside,cursor.top,Table.drain,empty,phase,
          table,drained,bind,Except.bind,pure,Except.pure]
    have drainedRun : replay limit (cursor.events ++ [.drain]) = .ok drained :=
      replay_append cursor.replayed (by simp [replayFrom,step,bind,Except.bind,pure,Except.pure])
    have live := (replayFrom_live (State.empty_live false) drainedRun).1 table (by simp [State.retainedTables,drained])
    have idle := live.drained_stable (show table.phase = .drained from rfl)
    let result : Finished := ⟨table,root,Event.work cursor.events,cursor.events.length + 1,true,true,fun _ => idle⟩
    let after := {cursor.state with tables := [],finished := result :: cursor.state.finished}
    have finish : advance limit (Event.work cursor.events) (cursor.events.length + 1) drained
        (.finish 0 root.answers) = .ok after := by
      have known : table.entries[0]? = some root := present
      simp [advance,State.seal,drained,known,show table.phase = .drained from rfl,idle,result,after,pure,Except.pure]
    have visits : table.pollCount = cursor.table.pollCount := by
      rcases cursor.between with phase | ⟨_,phase⟩ <;> simp [table,Table.pollCount,Phase.selectedCount,phase]
    have count : cursor.table.pollCount ≤ bounds.polls := by simpa [empty] using cursor.polls_le
    refine {
      suffix := [.drain,.finish 0 root.answers]
      state := after
      result := result
      replayed := ?_
      closedStack := rfl
      uncut := cursor.uncut
      last := rfl
      closed := rfl
      outermost := rfl
      root := present
      retained := ?_
      served := by simp [empty]
      polls := visits ▸ count
      completedAt := by simp [result,Nat.add_assoc]
      clock := by simp [result,Event.work,Event.cost]
      beforeDrain := ⟨cursor,lawful,rfl,rfl⟩
      work := ?_ }
    · apply replay_append cursor.replayed
      simp [replayFrom,step,finish,Event.cost,bind,Except.bind,pure,Except.pure]
    · exact ⟨rfl,fun _ entry found => ⟨entry,found,rfl,List.prefix_refl _,List.prefix_refl _⟩⟩
    · have bounded := Nat.le_trans cursor.work (Nat.add_le_add_left (Nat.mul_le_mul_right bounds.activationWork count) prior)
      simpa [Event.work_append,Event.work,Event.cost,Bounds.work] using bounded

private def Completion.prependActivation {cursor : Cursor bounds limit prior} {slot : Nat}
    {started : Started cursor slot} (body : Activation started) (done : Completion admitted (Cursor.resume body)) :
    Completion admitted cursor where
  suffix := [.poll slot,.tick true] ++ body.events ++ done.suffix
  state := done.state
  result := done.result
  replayed := by simpa [Cursor.resume,List.append_assoc] using done.replayed
  closedStack := done.closedStack
  uncut := done.uncut
  last := done.last
  closed := done.closed
  outermost := done.outermost
  root := done.root
  retained := (started.retained.trans body.retained).trans done.retained
  served := by
    intro waiting queued
    rw [started.consumed] at queued
    rcases List.mem_cons.mp queued with rfl | later
    · simp
    · exact List.mem_append_right _ (done.served waiting (body.pending.subset later))
  polls := done.polls
  completedAt := by simpa [Cursor.resume,List.append_assoc] using done.completedAt
  clock := by simpa [Cursor.resume,List.append_assoc] using done.clock
  work := by simpa [Cursor.resume,List.append_assoc] using done.work
  beforeDrain := by simpa [Cursor.resume,List.append_assoc] using done.beforeDrain

/-- Repeated native polls close the outer table. No unfinished activation
is bypassed, and draining at exactly the allowance needs no further tick. -/
def complete (positive : 0 < bounds.activationWork) (enough : prior + bounds.work ≤ limit)
    (provide : Provider admitted) (cursor : Cursor bounds limit prior) (lawful : admitted cursor) :
    Completion admitted cursor :=
  match queued : cursor.table.queue with
  | [] => cursor.close lawful queued
  | slot :: _ => by
    have available := cursor.next_work queued enough
    let started := cursor.start queued (by omega)
    let activation := provide cursor slot started lawful available
    exact Completion.prependActivation activation.val
      (complete positive enough provide (Cursor.resume activation.val) activation.property)
termination_by bounds.polls - cursor.table.pollCount
decreasing_by
  have more := cursor.pending_lt queued
  have nextPoll := Cursor.resume_polls activation.val
  change bounds.polls - (Cursor.resume activation.val).table.pollCount < bounds.polls - cursor.table.pollCount
  omega

def Completion.journal {cursor : Cursor bounds limit prior} (done : Completion admitted cursor) :
    Journal limit (Event.work done.events) where
  events := done.events
  state := done.state
  prior := 0
  inheritedCut := false
  replayed := done.replayed
  complete := done.closedStack
  workExact := rfl

/-- An allowance for two successive tables pays for the second using
the first table's actual charge. -/
theorem Completion.next_work {cursor : Cursor bounds limit prior} (done : Completion admitted cursor)
    (next : Nat) (enough : prior + bounds.work + next ≤ limit) :
    Event.work done.events + next ≤ limit :=
  Nat.le_trans (Nat.add_le_add_right done.work _) enough

structure TablePlan where
  key : Key
  bounds : Bounds

/-- Separate seed, menu and evaluation tables can spend one shared
allowance. Each table needs a bounded activation provider. The next table
starts after the previous table's actual charge and keeps its receipt. -/
theorem closeTables {Q : Type} (questions : List Q) (planAt : Q → TablePlan) (limit : Nat)
    (registered : ∀ q ∈ questions, 0 < (planAt q).bounds.requests)
    (positive : ∀ q ∈ questions, 0 < (planAt q).bounds.activationWork)
    (admitted : ∀ q prior, Cursor (planAt q).bounds limit prior → Prop)
    (entry : ∀ (q : Q) (listed : q ∈ questions) {events : List Event} {state : State}
      (replayed : replay limit events = .ok state) (empty : state.tables = []) (clear : state.denied = false),
      admitted q (Event.work events) (openAfter _ (planAt q).key (registered q listed) replayed empty clear))
    (provide : ∀ q ∈ questions, ∀ prior, Provider (admitted q prior))
    {events : List Event} {state : State} (replayed : replay limit events = .ok state)
    (empty : state.tables = []) (clear : state.denied = false)
    (enough : Event.work events + (questions.map fun q => (planAt q).bounds.work).sum ≤ limit) :
    ∃ (later : List Event) (after : State) (roots : List Finished),
      events <+: later ∧ replay limit later = .ok after ∧ after.tables = [] ∧ after.denied = false ∧
      Event.work later ≤ Event.work events + (questions.map fun q => (planAt q).bounds.work).sum ∧
      roots.map (·.root.key) = questions.map (fun q => (planAt q).key) ∧
      roots.Pairwise (fun left right => left.endEvent < right.endEvent) ∧
      (∀ root ∈ roots, root ∈ after.finished ∧ root.closed = true ∧ root.outermost = true ∧
        events.length ≤ root.endEvent) := by
  induction questions generalizing events state with
  | nil => exact ⟨events,state,[],List.prefix_refl _,replayed,empty,clear,by simp,rfl,.nil,by simp⟩
  | cons q rest ih =>
    let plan := planAt q
    let here := openAfter plan.bounds plan.key (registered q List.mem_cons_self) replayed empty clear
    have allowance : Event.work events + plan.bounds.work + (rest.map fun r => (planAt r).bounds.work).sum ≤ limit := by
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using enough
    let done := complete (positive q List.mem_cons_self) (Nat.le_trans (Nat.le_add_right _ _) allowance)
      (provide q List.mem_cons_self _) here (entry q List.mem_cons_self replayed empty clear)
    obtain ⟨later,after,roots,extended,ran,closedStack,clean,paid,keys,chronology,present⟩ :=
      ih (fun q known => registered q (List.mem_cons_of_mem _ known))
        (fun q known => positive q (List.mem_cons_of_mem _ known))
        (fun q known {trail} {current} hStack hEmpty hClear =>
          entry q (List.mem_cons_of_mem _ known) (events := trail) (state := current) hStack hEmpty hClear)
        (fun q known => provide q (List.mem_cons_of_mem _ known))
        done.replayed done.closedStack done.uncut (done.next_work _ allowance)
    have prefixHere : events <+: done.events := ⟨[.openTable,.request 0 plan.key] ++ done.suffix,
      by simp [Completion.events,here,openAfter,List.append_assoc]⟩
    have known : here.table.entries[0]? = some {key := plan.key} := rfl
    obtain ⟨retained,stored,key,_,_⟩ := done.retained.entries 0 _ known
    have actual := Option.some.inj (stored.symm.trans done.root)
    have same : done.result.root.key = plan.key := by simpa only [actual] using key.symm
    have kept := replay_keeps_finished done.replayed ran extended
    have atEnd : done.result.endEvent + 1 = done.events.length := done.completedAt
    have grew : events.length + 2 ≤ done.events.length := by simp [Completion.events,here,openAfter]
    have timing : events.length ≤ done.result.endEvent ∧ done.result.endEvent < done.events.length := by omega
    refine ⟨later,after,done.result :: roots,prefixHere.trans extended,ran,closedStack,clean,?_,?_,?_,?_⟩
    · exact Nat.le_trans paid (by
        simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using Nat.add_le_add_right done.work _)
    · simp [plan,same,keys]
    · exact .cons (fun root listed => Nat.lt_of_lt_of_le timing.2 (present root listed).2.2.2) chronology
    · intro root listed
      rcases List.mem_cons.mp listed with rfl | inRest
      · exact ⟨kept.subset (List.mem_of_head? done.last),done.closed,done.outermost,timing.1⟩
      · obtain ⟨found,closed,outer,afterHere⟩ := present root inRest
        exact ⟨found,closed,outer,Nat.le_trans (List.IsPrefix.length_le prefixHere) afterHere⟩

namespace Controls

private def rootKey : Key := ⟨0,0,[1]⟩
private def childKey : Key := ⟨0,0,[2]⟩
private def probeKey : Key := ⟨1,0,[3]⟩
private def exampleBounds : Bounds := ⟨2,2,2⟩

private def isolatedProbe : List Event :=
  [.openTable,.request 0 probeKey,.poll 0,.tick true,.yield 0 5,.drain,.finish 0 [5]]

/-- The first call subscribes to its child. The child checks a subsidiary
table and publishes a reply that wakes the first call. -/
private def bodyEvents (table : Table) (slot : Nat) : List Event :=
  if slot = 0 then
    table.requestEvent childKey ::
      (if table.replyCountAt 1 = some 1 then (table.publicationEvent 0 8).toList else [])
  else
    match table.publicationEvent slot 7 with
    | none => []
    | some publish => isolatedProbe ++ [publish]

private def exampleScope (cursor : Cursor exampleBounds exampleBounds.work 0) : Prop := cursor.table.beginEvent = 0

private def provider : Provider exampleScope := fun cursor slot started opened _ =>
  let body : Activation started :=
    match Activation.check started (bodyEvents started.table slot) with
    | some body => body
    | none =>
      { events := []
        state := started.state
        table := started.table
        top := started.top
        active := started.active
        uncut := started.uncut
        performed := rfl
        retained := Table.Extends.refl _
        sameActivation := rfl
        polls := rfl
        pending := List.prefix_refl _
        requests := started.requests.symm ▸ cursor.requests
        publications := started.publications.symm ▸ cursor.publications
        work := by decide }
  ⟨body,(started.retained.trans body.retained).opened.symm.trans opened⟩

private def initial := openRoot exampleBounds exampleBounds.work rootKey (by decide)
private def drained := complete (bounds := exampleBounds) (prior := 0) (by decide) (by decide) provider initial rfl

private def closedObservations : List Nat × List Nat × Nat × Nat × List Bool :=
  (drained.result.root.answers,drained.result.table.entries.toList.map Request.scans,
    drained.result.work,drained.result.table.pollCount,drained.state.finished.map Finished.closed)

-- The subsidiary tick uses the common clock. The wake creates a second
-- activation of the root. Both receipts are closed.
#guard closedObservations = ([8],[2,1],4,3,[true,true])

private def servicedChild : List Event :=
  [.openTable,.request 0 rootKey,.poll 0,.tick true,.request 1 childKey,.poll 1,.tick true] ++
    isolatedProbe ++ [.yield 1 7]

private def cutObservations : Option (List Bool) := do
  let journal ← (checkJournal 3 3 (servicedChild ++ [.poll 0,.tick false,.finish 0 []])).toOption
  pure (journal.state.finished.map Finished.closed)

-- A drain cannot hide the queued wake. With exactly three units the probe
-- and the child return finish, but the outer table must report its cut.
#guard !(replay exampleBounds.work (servicedChild ++ [.drain])).isOk
#guard cutObservations = some [false,true]

end Controls

end Progress

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
