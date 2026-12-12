module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Journal

/-! # Agenda bounds from finite request and reply support

An initial request accounts for one queue entry. Each publication
can make at most one new queue entry per subscribed caller. The
invariant charges a selected poll when it leaves the queue, then
transfers that charge to the activation count when it starts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

def tally (entries : Array Request) (count : Request → Nat) : Nat :=
  (entries.toList.map count).sum

def Phase.selectedCount : Phase → Nat
  | .selected _ => 1
  | _ => 0

/-- Successful activation starts and the one possible selected poll whose
initial charge has yet to succeed. -/
def Table.pollCount (table : Table) : Nat :=
  tally table.entries Request.scans + table.phase.selectedCount

def Table.publicationCount (table : Table) : Nat :=
  tally table.entries (·.answers.length)

/-- A request enters the queue once, and each publication can wake at most
one entry per request in the same table. -/
def Table.pollBound (table : Table) : Nat :=
  table.entries.size * (table.publicationCount + 1)

private def subscribers (bound : Nat) (request : Request) : Prop :=
  request.callers.Nodup ∧ ∀ caller ∈ request.callers, caller < bound

private def Subscriptions (entries : Array Request) : Prop :=
  ∀ (slot : Nat) (request : Request), entries[slot]? = some request → subscribers entries.size request

private structure Table.AgendaBounded (table : Table) : Prop where
  subscriptions : Subscriptions table.entries
  active : ∀ slot, table.phase = .active slot → slot < table.entries.size
  queued : ∀ slot ∈ table.queue, slot < table.entries.size
  visits : table.pollCount + table.queue.length ≤ table.pollBound

private theorem wakes_registered (queue callers : List Nat) (width : Nat)
    (queued : ∀ slot ∈ queue, slot < width) (watched : ∀ slot ∈ callers, slot < width) :
    ∀ slot ∈ callers.foldl appendOnce queue, slot < width := by
  induction callers generalizing queue with
  | nil => exact queued
  | cons caller rest ih =>
    change ∀ slot ∈ rest.foldl appendOnce (appendOnce queue caller), slot < width
    refine ih (appendOnce queue caller) ?_ (fun slot seen => watched slot (List.mem_cons_of_mem _ seen))
    intro slot seen
    by_cases already : caller ∈ queue
    · exact queued slot (by simpa [appendOnce,already] using seen)
    · have member : slot ∈ queue ++ [caller] := by simpa [appendOnce,already] using seen
      rcases List.mem_append.mp member with earlier | fresh
      · exact queued slot earlier
      · exact watched slot (List.mem_cons.mpr (.inl (List.mem_singleton.mp fresh)))

private theorem subscribe {request : Request} {caller bound : Nat}
    (before : subscribers bound request) (valid : caller < bound) :
    subscribers bound {request with callers := appendOnce request.callers caller} := by
  by_cases found : caller ∈ request.callers
  · simpa [appendOnce,found] using before
  · simp only [subscribers,appendOnce,found,↓reduceIte]
    refine ⟨List.nodup_append.mpr ⟨before.1,by simp,?_⟩,?_⟩
    · intro old known next new same
      have eq : next = caller := by simpa using new
      exact found (same.trans eq ▸ known)
    · intro n known
      simp only [List.mem_append,List.mem_singleton] at known
      exact known.elim (before.2 n) (fun same => same ▸ valid)

private theorem subscriber_count {request : Request} {bound : Nat} (valid : subscribers bound request) :
    request.callers.length ≤ bound := by
  simpa using valid.1.length_le_of_subset (l₂ := List.range bound)
    (fun caller present => List.mem_range.mpr (valid.2 caller present))

private theorem wake_length_le (queue callers : List Nat) :
    (callers.foldl appendOnce queue).length ≤ queue.length + callers.length := by
  induction callers generalizing queue with
  | nil => simp
  | cons caller rest ih =>
    have added : (appendOnce queue caller).length ≤ queue.length + 1 := by
      unfold appendOnce
      split <;> simp
    have later := ih (appendOnce queue caller)
    simp only [List.foldl_cons,List.length_cons]
    omega

private theorem list_tally_modify (entries : List Request) (count : Request → Nat)
    (modify : Request → Request) (slot : Nat) :
    (((entries.modify slot modify).map count).sum + (entries[slot]?.map count).getD 0) =
      ((entries.map count).sum + (entries[slot]?.map (count ∘ modify)).getD 0) := by
  induction entries generalizing slot with
  | nil => cases slot <;> simp
  | cons e rest ih =>
    cases slot with
    | zero => simp [Function.comp_def]; omega
    | succ slot => simpa [Nat.add_assoc] using congrArg (count e + ·) (ih slot)

private theorem tally_same (entries : Array Request) (count : Request → Nat)
    (modify : Request → Request) (slot : Nat) (same : ∀ row, count (modify row) = count row) :
    tally (entries.modify slot modify) count = tally entries count := by
  have eq := list_tally_modify entries.toList count modify slot
  cases stored : entries.toList[slot]? <;> simpa [tally,stored,Function.comp_def,same] using eq

private theorem tally_add {entries : Array Request} {count : Request → Nat}
    {modify : Request → Request} {slot n : Nat} {row : Request} (stored : entries[slot]? = some row)
    (added : count (modify row) = count row + n) :
    tally (entries.modify slot modify) count = tally entries count + n := by
  have inList : entries.toList[slot]? = some row := by simpa using stored
  have eq := list_tally_modify entries.toList count modify slot
  simp [inList,Function.comp_def,added] at eq
  simp only [tally,Array.toList_modify]
  omega

private theorem subscriptions_modify {entries : Array Request} {modify : Request → Request} {slot : Nat}
    (before : Subscriptions entries)
    (kept : ∀ row, subscribers entries.size row → subscribers entries.size (modify row)) :
    Subscriptions (entries.modify slot modify) := by
  intro i row stored
  rw [Array.getElem?_modify] at stored
  rw [Array.size_modify]
  by_cases equal : slot = i
  · subst i
    cases old : entries[slot]? with
    | none => simp [old] at stored
    | some oldRow =>
      simp [old] at stored
      rw [← stored]
      exact kept oldRow (before slot oldRow old)
  · exact before i row (by simpa [equal] using stored)

private theorem Table.empty_bounded (beginEvent prior : Nat) (cut : Bool) (caller : Option (Nat × Nat)) :
    AgendaBounded {beginEvent,prior,inheritedCut := cut,caller} := by
  refine ⟨?_,?_,by simp,Nat.le_refl 0⟩
  · intro _ _ present
    simp at present
  · intro _ present
    cases present

private theorem Table.append_bounded {table : Table} (before : table.AgendaBounded) (slot : Nat) (key : Key)
    (nextSlot : slot = table.entries.size) :
    let updated := {table with entries := table.entries.push {key}, queue := table.queue ++ [slot]}
    updated.AgendaBounded ∧ updated.pollCount = table.pollCount := by
  refine ⟨?_,by simp [Table.pollCount,tally]⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j row stored
    by_cases same : j = table.entries.size
    · simp [same] at stored
      subst row
      simp [subscribers]
    · have old := before.subscriptions j row (by simpa [Array.getElem?_push,same] using stored)
      refine ⟨old.1,fun i member => ?_⟩
      simpa using Nat.lt_succ_of_lt (old.2 i member)
  · intro j phase
    simpa using Nat.lt_succ_of_lt (before.active j phase)
  · intro j member
    rcases List.mem_append.mp member with earlier | fresh
    · simpa using Nat.lt_succ_of_lt (before.queued j earlier)
    · obtain rfl := List.mem_singleton.mp fresh
      simp [nextSlot]
  · have visits := before.visits
    simp only [Table.pollCount,Table.pollBound,Table.publicationCount,tally] at visits ⊢
    simp only [Array.toList_push,Array.size_push,List.length_append,List.length_singleton,List.length_nil,List.map_append,
      List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.succ_mul]
    omega

private theorem Table.read_bounded {table next : Table} {slot seen : Nat} (before : table.AgendaBounded)
    (stepped : table.read slot seen = .ok next) : next.AgendaBounded ∧ next.pollCount = table.pollCount := by
  cases stored : table.entries[slot]? with
  | none => simp [Table.read,stored,throw] at stepped
  | some producer =>
    by_cases same : producer.answers.length = seen
    · cases phase : table.phase with
      | ready =>
        cases initial : (slot == 0 && table.entries.size == 1) <;>
          simp only [Table.read,stored,same,beq_self_eq_true,↓reduceIte,phase,initial,
            bind,Except.bind,pure,Except.pure] at stepped <;> simp [throw] at stepped
        subst next
        exact ⟨before,rfl⟩
      | active caller =>
        simp [Table.read,stored,same,phase,pure,Except.pure] at stepped
        subst next
        rw [← phase]
        let listen := fun row : Request => {row with callers := appendOnce row.callers caller}
        let noteRead := fun row : Request => {row with reads := (slot,seen) :: row.reads}
        let kept := table.entries.modify slot listen
        let rows := kept.modify caller noteRead
        change let next := {table with entries := rows}; next.AgendaBounded ∧ next.pollCount = table.pollCount
        have valid := before.active caller phase
        have listed : Subscriptions kept := subscriptions_modify before.subscriptions (fun _ sub => subscribe sub valid)
        have polls : tally rows Request.scans = tally table.entries Request.scans :=
          (tally_same kept Request.scans noteRead caller (fun _ => rfl)).trans
            (tally_same table.entries Request.scans listen slot (fun _ => rfl))
        refine ⟨⟨subscriptions_modify listed (fun _ sub => sub),?_,?_,?_⟩,by simp [Table.pollCount,polls]⟩
        · intro j active
          simpa [rows,kept] using before.active j active
        · intro j member
          simpa [rows,kept] using before.queued j member
        · have visits := before.visits
          have replies : tally rows (·.answers.length) = tally table.entries (·.answers.length) :=
            (tally_same kept (·.answers.length) noteRead caller (fun _ => rfl)).trans
              (tally_same table.entries (·.answers.length) listen slot (fun _ => rfl))
          simpa only [Table.pollCount,Table.pollBound,Table.publicationCount,polls,replies,
            show rows.size = table.entries.size by simp [rows,kept]] using visits
      | selected _ | drained => simp [Table.read,stored,same,phase,throw] at stepped
    · simp [Table.read,stored,same,bind,Except.bind,throw] at stepped

private theorem Table.poll_bounded {table next : Table} {slot : Nat} (before : table.AgendaBounded)
    (stepped : table.poll slot = .ok next) : next.AgendaBounded ∧ next.pollCount = table.pollCount + 1 := by
  cases queued : table.queue with
  | nil => cases phase : table.phase <;> simp [Table.poll,phase,queued,throw] at stepped
  | cons head tail =>
    by_cases oldest : head = slot
    · cases phase : table.phase <;>
        simp [Table.poll,phase,queued,oldest,pure,Except.pure,throw] at stepped
      all_goals
        subst next
        refine ⟨⟨before.subscriptions,(fun _ impossible => by cases impossible),?_,?_⟩,
          by simp [Table.pollCount,Phase.selectedCount,phase]⟩
        · intro j member
          exact before.queued j (by rw [queued]; exact List.mem_cons_of_mem head member)
        · have visits := before.visits
          simp only [Table.pollCount,Table.pollBound,Table.publicationCount,Phase.selectedCount,phase,queued,
            List.length_cons,Nat.add_zero] at visits ⊢
          omega
    · cases phase : table.phase <;> simp [Table.poll,phase,queued,oldest,bind,Except.bind,throw] at stepped

private theorem Table.start_bounded {table next : Table} {slot index : Nat} (before : table.AgendaBounded)
    (selected : table.phase = .selected slot) (stepped : table.start slot index = .ok next) :
    next.AgendaBounded ∧ next.pollCount = table.pollCount := by
  cases stored : table.entries[slot]? with
  | none => simp [Table.start,stored,bind,Except.bind,throw] at stepped
  | some request =>
    simp [Table.start,stored,pure,Except.pure] at stepped
    subst next
    let update := fun row : Request => {row with reads := [], scans := row.scans + 1}
    change let next := {table with
      entries := table.entries.modify slot update
      phase := .active slot
      activationEvent := index}; next.AgendaBounded ∧ next.pollCount = table.pollCount
    have scanned : tally (table.entries.modify slot update) Request.scans = tally table.entries Request.scans + 1 :=
      tally_add stored rfl
    have replies : tally (table.entries.modify slot update) (·.answers.length) =
        tally table.entries (·.answers.length) := tally_same _ _ _ _ (fun _ => rfl)
    refine ⟨⟨subscriptions_modify before.subscriptions (fun _ sub => sub),?_,?_,?_⟩,
      by simp [Table.pollCount,Phase.selectedCount,scanned,selected]⟩
    · intro active identity
      have same : slot = active := Phase.active.inj identity
      subst active
      simpa using (Array.getElem?_eq_some_iff.mp stored).1
    · intro j member
      simpa using before.queued j member
    · simpa only [Table.pollCount,Table.pollBound,Table.publicationCount,Array.size_modify,
        scanned,replies,selected,Phase.selectedCount,Nat.add_zero] using before.visits

private theorem Table.yield_bounded {table next : Table} {slot answer : Nat} (before : table.AgendaBounded)
    (stepped : table.yield slot answer = .ok next) : next.AgendaBounded ∧ next.pollCount = table.pollCount := by
  obtain ⟨publisher,stored,rfl⟩ := Table.yield_state stepped
  let update := fun row : Request => {row with answers := row.answers ++ [answer]}
  change let next := {table with
    entries := table.entries.modify slot update
    queue := publisher.callers.foldl appendOnce table.queue}; next.AgendaBounded ∧ next.pollCount = table.pollCount
  have wake := wake_length_le table.queue publisher.callers
  have count := subscriber_count (before.subscriptions slot publisher stored)
  have polls : tally (table.entries.modify slot update) Request.scans = tally table.entries Request.scans :=
    tally_same _ _ _ _ (fun _ => rfl)
  have replies : tally (table.entries.modify slot update) (·.answers.length) =
      tally table.entries (·.answers.length) + 1 := tally_add stored (by simp [update])
  refine ⟨⟨subscriptions_modify before.subscriptions (fun _ sub => sub),?_,?_,?_⟩,by simp [Table.pollCount,polls]⟩
  · intro j active
    simpa using before.active j active
  · intro j member
    simpa using wakes_registered table.queue publisher.callers table.entries.size before.queued
      (before.subscriptions slot publisher stored).2 j member
  · have visits := before.visits
    simp only [Table.pollCount,Table.pollBound,Table.publicationCount,Array.size_modify,polls,replies,Nat.mul_succ]
      at visits ⊢
    omega

private theorem Table.drain_bounded {table next : Table} (before : table.AgendaBounded)
    (stepped : table.drain = .ok next) : next.AgendaBounded ∧ next.pollCount = table.pollCount := by
  cases queue : table.queue <;> cases phase : table.phase <;>
    simp [Table.drain,queue,phase,bind,Except.bind,pure,Except.pure,throw] at stepped
  all_goals
    subst next
    refine ⟨⟨before.subscriptions,(fun _ impossible => by cases impossible),by simp,?_⟩,
      by simp [Table.pollCount,phase,Phase.selectedCount]⟩
    simpa [Table.pollCount,Table.pollBound,Table.publicationCount,queue,phase,Phase.selectedCount] using before.visits

private def State.AgendaBounded (state : State) : Prop :=
  (∀ table ∈ state.tables, table.AgendaBounded) ∧
    (∀ run ∈ state.finished, run.table.AgendaBounded)

private def State.pollCount (state : State) : Nat :=
  (state.tables.map Table.pollCount).sum + (state.finished.map (·.table.pollCount)).sum

private theorem State.inside_bounded {s next : State} {act : Table → Except String Table} {polls : Nat}
    (before : s.AgendaBounded) (stepped : s.inside act = .ok next)
    (localBound : ∀ head parents after, s.tables = head :: parents → head.AgendaBounded →
      act head = .ok after → after.AgendaBounded ∧ after.pollCount = head.pollCount + polls) :
    next.AgendaBounded ∧ next.pollCount = s.pollCount + polls := by
  obtain ⟨head,parents,changed,stack,actHead,rfl⟩ := State.inside_state stepped
  have earlier : ∀ table ∈ head :: parents, table.AgendaBounded := by
    simpa [stack] using before.1
  obtain ⟨qualified,added⟩ := localBound head parents changed stack (earlier _ (by simp)) actHead
  refine ⟨⟨?_,before.2⟩,?_⟩
  · intro table present
    rcases List.mem_cons.mp present with rfl | parent
    · exact qualified
    · exact earlier table (List.mem_cons_of_mem _ parent)
  · simp [State.pollCount,stack,added,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem State.open_bounded {s : State} (before : s.AgendaBounded)
    (index spent : Nat) (caller : Option (Nat × Nat)) :
    let updated := {s with tables := {beginEvent := index, prior := spent, inheritedCut := s.denied, caller} :: s.tables}
    updated.AgendaBounded ∧ updated.pollCount = s.pollCount := by
  refine ⟨⟨?_,before.2⟩,by simp [State.pollCount,Table.pollCount,tally,Phase.selectedCount]⟩
  intro table present
  rcases List.mem_cons.mp present with rfl | parent
  · exact Table.empty_bounded ..
  · exact before.1 table parent

private theorem State.seal_bounded {s next : State} {work event slot : Nat} {answers : List Nat}
    (before : s.AgendaBounded) (stepped : s.seal work event slot answers = .ok next) :
    next.AgendaBounded ∧ next.pollCount = s.pollCount := by
  obtain ⟨head,parents,receipt,stack,recorded,rfl,_⟩ := State.seal_state stepped
  have earlier : ∀ table ∈ head :: parents, table.AgendaBounded := by
    simpa [stack] using before.1
  refine ⟨⟨(fun table parent => earlier table (List.mem_cons_of_mem _ parent)),?_⟩,?_⟩
  · intro run present
    rcases List.mem_cons.mp present with rfl | closed
    · rw [recorded]
      exact earlier head (by simp)
    · exact before.2 run closed
  · simp [State.pollCount,stack,recorded,Nat.add_assoc,Nat.add_comm]

private theorem advance_agenda_bounded {limit spent index : Nat} {s next : State} {event : Event}
    (before : s.AgendaBounded) (stepped : advance limit spent index s event = .ok next) :
    next.AgendaBounded ∧ next.pollCount = s.pollCount + event.polls := by
  cases event with
  | openTable =>
    cases stack : s.tables with
    | nil =>
      simp [advance,stack,bind,Except.bind,pure,Except.pure] at stepped
      subst next
      simpa [stack,Event.polls] using State.open_bounded before index spent none
    | cons table parents =>
      cases phase : table.phase <;>
        simp [advance,stack,phase,bind,Except.bind,pure,Except.pure,throw] at stepped
      case active slot =>
        subst next
        simpa [stack,Event.polls] using State.open_bounded before index spent (some (table.activationEvent,slot))
  | request slot key =>
    apply State.inside_bounded (polls := 0) before stepped
    intro table _ out _ bounded didAsk
    cases fresh : (slot == table.entries.size && !table.entries.any (·.key == key)) <;>
      simp [fresh,bind,Except.bind,throw] at didAsk
    have index : slot = table.entries.size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp fresh).1
    obtain ⟨grew,count⟩ := Table.append_bounded bounded slot key index
    obtain ⟨subscribed,kept⟩ := Table.read_bounded grew didAsk
    exact ⟨subscribed,kept.trans count⟩
  | read _ _ => exact State.inside_bounded before stepped (fun _ _ _ _ h ran => Table.read_bounded h ran)
  | yield _ _ => exact State.inside_bounded before stepped (fun _ _ _ _ h ran => Table.yield_bounded h ran)
  | poll _ =>
    cases denied : s.denied <;> simp [advance,denied,throw] at stepped
    exact State.inside_bounded before stepped (fun _ _ _ _ h ran => Table.poll_bounded h ran)
  | drain =>
    cases denied : s.denied <;> simp [advance,denied,bind,Except.bind,throw] at stepped
    exact State.inside_bounded before stepped (fun _ _ _ _ h ran => Table.drain_bounded h ran)
  | finish _ _ => exact State.seal_bounded before stepped
  | tick allowed =>
    cases correct : (decide (limit > 0) && allowed == decide (spent < limit)) with
    | false => simp [advance,correct,bind,Except.bind,throw] at stepped
    | true =>
      cases stack : s.tables with
      | nil => simp [advance,correct,stack,throw] at stepped
      | cons table parents =>
        cases phase : table.phase with
        | ready | drained => simp [advance,correct,stack,phase,throw] at stepped
        | active _ =>
          simp [advance,correct,stack,phase,pure,Except.pure] at stepped
          subst next
          refine ⟨?_,by simp [State.pollCount,stack,Event.polls]⟩
          simpa [State.AgendaBounded,stack] using before
        | selected slot =>
          cases allowed with
          | false =>
            have valid : 0 < limit ∧ ¬ spent < limit := by simpa using correct
            simp [advance,valid.1,valid.2,stack,phase,pure,Except.pure] at stepped
            subst next
            refine ⟨?_,by simp [State.pollCount,stack,Event.polls]⟩
            simpa [State.AgendaBounded,stack] using before
          | true =>
            have valid : 0 < limit ∧ spent < limit := by simpa using correct
            have performed : s.inside (·.start slot index) = .ok next := by
              simpa [advance,valid.1,valid.2,stack,phase] using stepped
            apply State.inside_bounded before performed
            intro head tail out active bounded started
            have same : head = table := (List.cons.inj (active.symm.trans stack)).1
            subst head
            exact Table.start_bounded bounded phase started

private theorem replayFrom_agenda_bounded {limit spent index : Nat} {s next : State} {events : List Event}
    (before : s.AgendaBounded) (replayed : replayFrom limit spent index s events = .ok next) :
    next.AgendaBounded ∧ next.pollCount = s.pollCount + (events.map Event.polls).sum := by
  induction events generalizing spent index s with
  | nil =>
    simp [replayFrom,pure,Except.pure] at replayed
    subst next
    exact ⟨before,rfl⟩
  | cons event rest ih =>
    cases stepped : advance limit spent index s event with
    | error err => simp [replayFrom,stepped,bind,Except.bind] at replayed
    | ok middle =>
      have tail : replayFrom limit (spent + event.cost) (index + 1) middle rest = .ok next := by
        simpa [replayFrom,stepped,bind,Except.bind] using replayed
      obtain ⟨ok,visits⟩ := advance_agenda_bounded before stepped
      obtain ⟨last,count⟩ := ih ok tail
      exact ⟨last,by simp [count,visits,Nat.add_assoc]⟩

private theorem replayFrom_empty_agenda {limit spent index : Nat} {cut : Bool} {next : State} {events : List Event}
    (replayed : replayFrom limit spent index {denied := cut} events = .ok next) :
    next.AgendaBounded ∧ next.pollCount = (events.map Event.polls).sum := by
  simpa [State.pollCount] using replayFrom_agenda_bounded (by simp [State.AgendaBounded]) replayed

/-- The bound applies at every accepted prefix, including tables with
outstanding work and a selected poll that was denied its first charge. -/
theorem replay_live_poll_bound {limit : Nat} {events : List Event} {state : State}
    (replayed : replay limit events = .ok state) {table : Table} (live : table ∈ state.tables) :
    table.pollCount + table.queue.length ≤ table.pollBound :=
  ((replayFrom_empty_agenda replayed).1.1 table live).visits

/-- Every pending FIFO slot names a registered request. In particular a
successful poll can start an activation at the selected head. -/
theorem replay_live_queued {limit : Nat} {events : List Event} {state : State}
    (replayed : replay limit events = .ok state) {table : Table} (live : table ∈ state.tables)
    {slot : Nat} (waiting : slot ∈ table.queue) : slot < table.entries.size :=
  ((replayFrom_empty_agenda replayed).1.1 table live).queued slot waiting

theorem replay_poll_count {limit : Nat} {events : List Event} {state : State}
    (replayed : replay limit events = .ok state) :
    (events.map Event.polls).sum = (state.tables.map Table.pollCount).sum +
      (state.finished.map (·.table.pollCount)).sum :=
  (replayFrom_empty_agenda replayed).2.symm

theorem Journal.table_poll_bound {limit work : Nat} (journal : Journal limit work)
    {run : Finished} (recorded : run ∈ journal.state.finished) :
    run.table.pollCount + run.table.queue.length ≤ run.table.pollBound :=
  ((replayFrom_empty_agenda journal.replayed).1.2 run recorded).visits

theorem Journal.polls_eq {limit work : Nat} (journal : Journal limit work) :
    (journal.events.map Event.polls).sum = (journal.state.finished.map (·.table.pollCount)).sum := by
  simpa [State.pollCount,journal.complete] using (replayFrom_empty_agenda journal.replayed).2.symm

theorem Journal.polls_with_pending_le {limit work : Nat} (journal : Journal limit work) :
    (journal.events.map Event.polls).sum + (journal.state.finished.map (·.table.queue.length)).sum ≤
      (journal.state.finished.map (·.table.pollBound)).sum := by
  rw [journal.polls_eq]
  have total (runs : List Finished)
      (bounded : ∀ run ∈ runs, run.table.pollCount + run.table.queue.length ≤ run.table.pollBound) :
      (runs.map (·.table.pollCount)).sum + (runs.map (·.table.queue.length)).sum ≤
        (runs.map (·.table.pollBound)).sum := by
    induction runs with
    | nil => simp
    | cons run rest ih =>
      have here := bounded run (by simp)
      have others := ih (fun row found => bounded row (List.mem_cons_of_mem _ found))
      simp only [List.map_cons,List.sum_cons]
      omega
  exact total _ (fun _ found => journal.table_poll_bound found)

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
