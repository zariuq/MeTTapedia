module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Journal

/-! # Read and publication invariants of FIFO tabling

A request subscribes its caller before exposing the current replies.
A publication wakes all subscribers of its slot. Therefore draining
the FIFO suffices to make the last reads current. Slot identities and
reply prefixes persist, including through nested table activity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

def Table.replyCountAt (table : Table) (slot : Nat) : Option Nat :=
  table.entries[slot]?.map (·.answers.length)

/-- Every read in a caller's most recent activation has an installed
subscription, including a read that saw zero replies. -/
def Table.Watched (table : Table) : Prop :=
  ∀ (caller : Nat) (row : Request), table.entries[caller]? = some row →
    ∀ read ∈ row.reads, ∃ producer : Request, table.entries[read.1]? = some producer ∧ caller ∈ producer.callers

def Table.UniqueKeys (table : Table) : Prop :=
  ∀ (i j : Nat) (left right : Request), table.entries[i]? = some left →
    table.entries[j]? = some right → left.key = right.key → i = j

structure Table.Live (table : Table) : Prop where
  watched : table.Watched
  current : ∀ (slot : Nat) (row : Request), table.entries[slot]? = some row → slot ∉ table.queue →
    table.phase ≠ .selected slot →
    row.scans > 0 ∧ ∀ read ∈ row.reads, table.replyCountAt read.1 = some read.2
  drained : table.phase = .drained → table.queue = []
  unique : table.UniqueKeys

/-- The native registry allocates stable slots and appends publications.
The event recording for a request or publication uses these same slots. -/
structure Table.Extends (before after : Table) : Prop where
  opened : before.beginEvent = after.beginEvent
  entries : ∀ (slot : Nat) (entry : Request), before.entries[slot]? = some entry →
    ∃ current : Request, after.entries[slot]? = some current ∧
      entry.key = current.key ∧ entry.answers <+: current.answers ∧ entry.callers <+: current.callers

theorem Table.Extends.refl (table : Table) : table.Extends table :=
  ⟨rfl,fun _ entry saved => ⟨entry,saved,rfl,List.prefix_refl _,List.prefix_refl _⟩⟩

theorem Table.Extends.trans {a b c : Table} (one : a.Extends b) (two : b.Extends c) : a.Extends c := by
  refine ⟨one.opened.trans two.opened,?_⟩
  intro slot entry saved
  obtain ⟨middle,kept,key,replies,callers⟩ := one.entries slot entry saved
  obtain ⟨current,stored,same,added,listeners⟩ := two.entries slot middle kept
  exact ⟨current,stored,key.trans same,replies.trans added,callers.trans listeners⟩

private theorem Table.Extends.unique_keys {before after : Table} (kept : before.Extends after)
    (width : after.entries.size = before.entries.size) (unique : before.UniqueKeys) : after.UniqueKeys := by
  intro i j left right atLeft atRight same
  have recover (n : Nat) (row : Request) (found : after.entries[n]? = some row) :
      ∃ old, before.entries[n]? = some old ∧ old.key = row.key := by
    have inside : n < before.entries.size := width ▸ (Array.getElem?_eq_some_iff.mp found).1
    let old := before.entries[n]
    have saved : before.entries[n]? = some old := Array.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
    obtain ⟨now,current,key,_,_⟩ := kept.entries n old saved
    obtain rfl := Option.some.inj (current.symm.trans found)
    exact ⟨old,saved,key⟩
  obtain ⟨oldLeft,leftSaved,leftKey⟩ := recover i left atLeft
  obtain ⟨oldRight,rightSaved,rightKey⟩ := recover j right atRight
  exact unique i j oldLeft oldRight leftSaved rightSaved (leftKey.trans (same.trans rightKey.symm))

/-- When a callee still has the count seen by a read, it still has exactly
the same answer list. Equality of counts uses the append-only invariant. -/
theorem Table.Extends.answers_at_count {before after : Table} (kept : before.Extends after)
    {slot : Nat} {entry : Request} (seen : before.entries[slot]? = some entry)
    (count : after.replyCountAt slot = some entry.answers.length) :
    ∃ current, after.entries[slot]? = some current ∧ current.key = entry.key ∧ current.answers = entry.answers := by
  obtain ⟨current,found,key,replies,_⟩ := kept.entries slot entry seen
  have size : current.answers.length = entry.answers.length := by simpa [Table.replyCountAt,found] using count
  obtain ⟨extra,same⟩ := replies
  have empty : extra.length = 0 := by
    rw [← same,List.length_append] at size
    omega
  rw [List.length_eq_zero_iff.mp empty,List.append_nil] at same
  exact ⟨current,found,key.symm,same.symm⟩

private theorem appendOnce_extends (old : List Nat) (item : Nat) : old <+: appendOnce old item := by
  by_cases found : item ∈ old
  · simp [appendOnce,found]
  · exact ⟨[item],by simp [appendOnce,found]⟩

private theorem appendOnce_contains (old : List Nat) (item : Nat) : item ∈ appendOnce old item := by
  by_cases found : item ∈ old <;> simp [appendOnce,found]

private theorem Table.empty_live (beginEvent prior : Nat) (cut : Bool) (caller : Option (Nat × Nat)) :
    Live {beginEvent,prior,inheritedCut := cut,caller} := by
  constructor
  · intro _ _ present
    simp at present
  · intro _ _ present
    simp at present
  · intro impossible
    cases impossible
  · intro _ _ _ _ impossible
    simp at impossible

private theorem Table.append_live {table : Table} (before : table.Live)
    (running : table.phase ≠ .drained) (key : Key) (fresh : table.entries.any (·.key == key) = false) :
    let updated := {table with entries := table.entries.push {key}, queue := table.queue ++ [table.entries.size]}
    updated.Live ∧ table.Extends updated := by
  let updated := {table with entries := table.entries.push {key}, queue := table.queue ++ [table.entries.size]}
  change updated.Live ∧ table.Extends updated
  have old_slot (slot : Nat) (entry : Request) (found : table.entries[slot]? = some entry) :
      updated.entries[slot]? = some entry := by
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have old : slot ≠ table.entries.size := by omega
    simpa [updated,Array.getElem?_push,old] using found
  have absent (i : Nat) (row : Request) (stored : table.entries[i]? = some row) :
      row.key ≠ key := by
    intro same
    obtain ⟨inside,found⟩ := Array.getElem?_eq_some_iff.mp stored
    exact (Array.any_eq_false.mp fresh i inside) (by simp [found,same])
  refine ⟨⟨?_,?_,?_,?_⟩,⟨rfl,?_⟩⟩
  · intro slot entry present fact read
    by_cases new : slot = table.entries.size
    · subst slot
      have same : ({key} : Request) = entry := by simpa [updated] using present
      subst entry
      cases read
    · have old : table.entries[slot]? = some entry := by simpa [updated,Array.getElem?_push,new] using present
      obtain ⟨producer,found,wake⟩ := before.watched slot entry old fact read
      exact ⟨producer,old_slot _ _ found,wake⟩
  · intro slot entry present idle notSelected
    have old : slot ≠ table.entries.size := fun new => idle (by simp [updated,new])
    have saved : table.entries[slot]? = some entry := by simpa [updated,Array.getElem?_push,old] using present
    have complete := before.current slot entry saved (fun queued => idle (List.mem_append_left _ queued)) notSelected
    exact ⟨complete.1,fun fact read => by
      obtain ⟨producer,found,_⟩ := before.watched slot entry saved fact read
      simpa only [Table.replyCountAt,old_slot _ _ found,found] using complete.2 fact read⟩
  · intro drained
    exact (running drained).elim
  · intro i j left right atLeft atRight same
    by_cases newLeft : i = table.entries.size <;> by_cases newRight : j = table.entries.size
    · exact newLeft.trans newRight.symm
    · have saved : table.entries[j]? = some right := by simpa [updated,Array.getElem?_push,newRight] using atRight
      have identified : ({key} : Request) = left := by simpa [updated,newLeft] using atLeft
      subst left
      exact (absent j right saved same.symm).elim
    · have saved : table.entries[i]? = some left := by simpa [updated,Array.getElem?_push,newLeft] using atLeft
      have identified : ({key} : Request) = right := by simpa [updated,newRight] using atRight
      subst right
      exact (absent i left saved same).elim
    · exact before.unique i j left right (by simpa [updated,Array.getElem?_push,newLeft] using atLeft)
        (by simpa [updated,Array.getElem?_push,newRight] using atRight) same
  · intro slot entry found
    exact ⟨entry,old_slot slot entry found,rfl,List.prefix_refl _,List.prefix_refl _⟩

private def listenAndRead (producer caller seen slot : Nat) (entry : Request) : Request :=
  let listened := if producer = slot then {entry with callers := appendOnce entry.callers caller} else entry
  if caller = slot then {listened with reads := (producer,seen) :: listened.reads} else listened

private theorem read_edit_view (entries : Array Request) (producer caller seen slot : Nat) :
    ((entries.modify producer fun row => {row with callers := appendOnce row.callers caller}).modify
      caller fun row => {row with reads := (producer,seen) :: row.reads})[slot]? =
      entries[slot]?.map (listenAndRead producer caller seen slot) := by
  by_cases subscribes : producer = slot <;> by_cases records : caller = slot
  all_goals
    simp only [Array.getElem?_modify,subscribes,records,ite_true,ite_false]
    cases entries[slot]? <;> simp [listenAndRead,subscribes,records]

private theorem listenAndRead_key (producer caller seen slot : Nat) (entry : Request) :
    (listenAndRead producer caller seen slot entry).key = entry.key := by
  unfold listenAndRead
  split <;> split <;> rfl

private theorem listenAndRead_answers (producer caller seen slot : Nat) (entry : Request) :
    (listenAndRead producer caller seen slot entry).answers = entry.answers := by
  unfold listenAndRead
  split <;> split <;> rfl

private theorem listenAndRead_scans (producer caller seen slot : Nat) (entry : Request) :
    (listenAndRead producer caller seen slot entry).scans = entry.scans := by
  unfold listenAndRead
  split <;> split <;> rfl

private theorem listenAndRead_callers (producer caller seen slot : Nat) (entry : Request) :
    (listenAndRead producer caller seen slot entry).callers =
      if producer = slot then appendOnce entry.callers caller else entry.callers := by
  by_cases subscribed : producer = slot <;> by_cases recorded : caller = slot <;>
    simp [listenAndRead,subscribed,recorded]

private theorem listenAndRead_reads (producer caller seen slot : Nat) (entry : Request) :
    (listenAndRead producer caller seen slot entry).reads =
      if caller = slot then (producer,seen) :: entry.reads else entry.reads := by
  unfold listenAndRead
  by_cases subscribed : producer = slot <;> by_cases recorded : caller = slot <;>
    simp [subscribed,recorded]

private theorem Table.record_live {table : Table} (before : table.Live)
    {producer : Request} {slot seen caller : Nat}
    (registered : table.entries[slot]? = some producer) (count : producer.answers.length = seen) :
    let rows := (table.entries.modify slot fun row => {row with callers := appendOnce row.callers caller}).modify
      caller fun row => {row with reads := (slot,seen) :: row.reads}
    let after := {table with entries := rows}
    after.Live ∧ table.Extends after := by
  intro rows after
  change after.Live ∧ table.Extends after
  let decorate := listenAndRead slot caller seen
  have view (i : Nat) : after.entries[i]? = table.entries[i]?.map (decorate i) :=
    read_edit_view table.entries slot caller seen i
  have past (i : Nat) (old : Request) (saved : table.entries[i]? = some old) :
      after.entries[i]? = some (decorate i old) := by rw [view,saved,Option.map_some]
  have countAt (i : Nat) : after.replyCountAt i = table.replyCountAt i := by
    rw [Table.replyCountAt,Table.replyCountAt,view]
    cases table.entries[i]? <;> simp [decorate,listenAndRead_answers]
  have preserveCallers (i : Nat) (old : Request) : old.callers <+: (decorate i old).callers := by
    rw [listenAndRead_callers]
    split
    · exact appendOnce_extends ..
    · exact List.prefix_refl _
  have readCases (i : Nat) (old : Request) {fact : Nat × Nat} (logged : fact ∈ (decorate i old).reads) :
      fact ∈ old.reads ∨ (i = caller ∧ fact = (slot,seen)) := by
    rw [listenAndRead_reads] at logged
    by_cases same : caller = i
    · rw [ite_eq_left same,List.mem_cons] at logged
      exact logged.elim (fun h => .inr ⟨same.symm,h⟩) Or.inl
    · exact .inl (by simpa only [ite_eq_right same] using logged)
  have grew : table.Extends after := by
    refine ⟨rfl,?_⟩
    intro i entry saved
    exact ⟨decorate i entry,past _ _ saved,(listenAndRead_key ..).symm,
      (listenAndRead_answers ..).symm ▸ List.prefix_refl _,preserveCallers i entry⟩
  refine ⟨⟨?_,?_,before.drained,grew.unique_keys (by simp [after,rows]) before.unique⟩,grew⟩
  · intro i entry stored fact logged
    rw [view] at stored
    obtain ⟨old,saved,rfl⟩ := Option.map_eq_some_iff.mp stored
    rcases readCases i old logged with earlier | ⟨rfl,rfl⟩
    · obtain ⟨callee,found,listener⟩ := before.watched i old saved fact earlier
      exact ⟨decorate fact.1 callee,past _ _ found,(preserveCallers _ _).subset listener⟩
    · refine ⟨decorate slot producer,past _ _ registered,?_⟩
      rw [listenAndRead_callers,ite_eq_left rfl]
      exact appendOnce_contains ..
  · intro i entry stored idle notSelected
    rw [view] at stored
    obtain ⟨old,saved,rfl⟩ := Option.map_eq_some_iff.mp stored
    have completed := before.current i old saved idle notSelected
    refine ⟨by simpa only [decorate,listenAndRead_scans] using completed.1,?_⟩
    intro fact logged
    rw [countAt]
    rcases readCases i old logged with earlier | ⟨_,rfl⟩
    · exact completed.2 fact earlier
    · simp [Table.replyCountAt,registered,count]

private theorem Table.read_live {table after : Table} {slot seen : Nat} (before : table.Live)
    (ran : Table.read table slot seen = .ok after) : after.Live ∧ table.Extends after := by
  cases stored : table.entries[slot]? with
  | none => simp [Table.read,stored,throw] at ran
  | some producer =>
    by_cases count : producer.answers.length = seen
    · cases phase : table.phase with
      | ready =>
        cases initial : (slot == 0 && table.entries.size == 1) <;>
          simp only [Table.read,stored,count,beq_self_eq_true,↓reduceIte,phase,initial,
            bind,Except.bind,pure,Except.pure] at ran <;> simp [throw] at ran
        subst after
        exact ⟨before,Table.Extends.refl _⟩
      | active caller =>
        simp [Table.read,stored,count,phase,pure,Except.pure] at ran
        subst after
        rw [← phase]
        exact Table.record_live (caller := caller) before stored count
      | selected _ | drained => simp [Table.read,stored,count,phase,throw] at ran
    · simp [Table.read,stored,count,bind,Except.bind,throw] at ran

private theorem Table.poll_live {table after : Table} {slot : Nat} (before : table.Live)
    (ran : Table.poll table slot = .ok after) : after.Live ∧ table.Extends after := by
  cases queued : table.queue with
  | nil => cases phase : table.phase <;> simp [Table.poll,phase,queued,throw] at ran
  | cons head tail =>
    by_cases oldest : head = slot
    · subst head
      cases phase : table.phase <;> simp [Table.poll,phase,queued,pure,Except.pure,throw] at ran
      all_goals
        subst after
        refine ⟨⟨before.watched,?_,?_,before.unique⟩,⟨rfl,(Table.Extends.refl table).entries⟩⟩
        · intro i row stored idle notSelected
          have different : i ≠ slot := by
            intro same
            subst i
            exact notSelected rfl
          have earlier : i ∉ table.queue := by simpa [queued,different] using idle
          exact before.current i row stored earlier (by simp [phase])
        · intro impossible
          cases impossible
    · cases phase : table.phase <;> simp [Table.poll,phase,queued,oldest,bind,Except.bind,throw] at ran

private theorem Table.extends_modify {before after : Table} {slot : Nat} {update : Request → Request}
    (same : before.beginEvent = after.beginEvent)
    (entries : after.entries = before.entries.modify slot update)
    (changed : ∀ row, row.key = (update row).key ∧ row.answers <+: (update row).answers ∧
      row.callers <+: (update row).callers) : before.Extends after := by
  refine ⟨same,?_⟩
  intro i row stored
  rw [entries,Array.getElem?_modify,stored]
  by_cases edited : slot = i
  · exact ⟨update row,by simp [edited],changed row⟩
  · exact ⟨row,by simp [edited],rfl,List.prefix_refl _,List.prefix_refl _⟩

private theorem Table.start_live {table after : Table} {slot index : Nat} (before : table.Live)
    (selected : table.phase = .selected slot) (ran : Table.start table slot index = .ok after) :
    after.Live ∧ table.Extends after := by
  cases saved : table.entries[slot]? with
  | none => simp [Table.start,saved,bind,Except.bind,throw] at ran
  | some prior =>
    simp [Table.start,saved,pure,Except.pure] at ran
    subst after
    let update := fun row : Request => {row with reads := [], scans := row.scans + 1}
    let next := {table with
      entries := table.entries.modify slot update
      phase := .active slot
      activationEvent := index}
    have view (i : Nat) :
        next.entries[i]? = table.entries[i]?.map (if slot = i then update else id) := by
      by_cases changed : slot = i <;> simp [next,Array.getElem?_modify,changed]
    have keep : table.Extends next :=
      Table.extends_modify rfl rfl (fun row => ⟨rfl,List.prefix_refl _,List.prefix_refl _⟩)
    change next.Live ∧ table.Extends next
    refine ⟨⟨?_,?_,?_,keep.unique_keys (by simp [next]) before.unique⟩,keep⟩
    · intro i row stored fact watched
      by_cases changed : slot = i
      · subst i
        have same : row = update prior := by simpa [view,saved] using stored.symm
        subst row
        cases watched
      · have old : table.entries[i]? = some row := by simpa [view,changed] using stored
        obtain ⟨producer,found,caller⟩ := before.watched i row old fact watched
        obtain ⟨current,kept,_,_,listeners⟩ := keep.entries fact.1 producer found
        exact ⟨current,kept,listeners.subset caller⟩
    · intro i row stored idle _
      by_cases changed : slot = i
      · subst i
        have same : row = update prior := by simpa [view,saved] using stored.symm
        subst row
        exact ⟨Nat.zero_lt_succ _,by simp [update]⟩
      · have old : table.entries[i]? = some row := by simpa [view,changed] using stored
        have active := before.current i row old idle (by simpa only [selected,ne_eq,Phase.selected.injEq] using changed)
        refine ⟨active.1,?_⟩
        intro fact logged
        obtain ⟨producer,found,_⟩ := before.watched i row old fact logged
        by_cases edited : slot = fact.1 <;>
          simpa [Table.replyCountAt,view,found,update,edited] using active.2 fact logged
    · intro impossible
      cases impossible

private theorem Table.yield_owner {table after : Table} {slot answer : Nat}
    (ran : table.yield slot answer = .ok after) : table.phase = .active slot := by
  by_cases active : table.phase = .active slot
  · exact active
  · simp [Table.yield,active,bind,Except.bind,throw] at ran

private theorem Table.yield_live {table after : Table} {slot answer : Nat} (before : table.Live)
    (ran : table.yield slot answer = .ok after) : after.Live ∧ table.Extends after := by
  have active := Table.yield_owner ran
  obtain ⟨publisher,stored,rfl⟩ := Table.yield_state ran
  let update := fun row : Request => {row with answers := row.answers ++ [answer]}
  let next := {table with
    entries := table.entries.modify slot update
    queue := publisher.callers.foldl appendOnce table.queue}
  have view (i : Nat) :
      next.entries[i]? = table.entries[i]?.map (if slot = i then update else id) := by
    by_cases edited : slot = i <;> simp [next,Array.getElem?_modify,edited]
  have origin (i : Nat) (row : Request) (found : next.entries[i]? = some row) :
      ∃ old, table.entries[i]? = some old ∧ row.reads = old.reads ∧ row.scans = old.scans := by
    rw [view] at found
    obtain ⟨old,seen,rfl⟩ := Option.map_eq_some_iff.mp found
    refine ⟨old,seen,?_⟩
    split <;> exact ⟨rfl,rfl⟩
  have keep : table.Extends next :=
    Table.extends_modify rfl rfl (fun row => ⟨rfl,⟨[answer],rfl⟩,List.prefix_refl _⟩)
  obtain ⟨age,woken⟩ := wakes table.queue publisher.callers
  change next.Live ∧ table.Extends next
  refine ⟨⟨?_,?_,?_,keep.unique_keys (by simp [next]) before.unique⟩,keep⟩
  · intro i row found fact watched
    obtain ⟨old,was,reads,_⟩ := origin i row found
    obtain ⟨callee,exists',listener⟩ := before.watched i old was fact (reads ▸ watched)
    obtain ⟨current,kept,_,_,later⟩ := keep.entries fact.1 callee exists'
    exact ⟨current,kept,later.subset listener⟩
  · intro i row found idle notSelected
    obtain ⟨old,was,reads,scans⟩ := origin i row found
    have complete := before.current i old was (fun queued => idle (age.subset queued)) notSelected
    refine ⟨scans.symm ▸ complete.1,?_⟩
    intro fact watched
    have earlier : fact ∈ old.reads := reads ▸ watched
    obtain ⟨callee,exists',listener⟩ := before.watched i old was fact earlier
    by_cases changed : slot = fact.1
    · rw [← changed,stored] at exists'
      obtain rfl := Option.some.inj exists'
      exact (idle (woken i listener)).elim
    · simpa [Table.replyCountAt,view,exists',changed] using complete.2 fact earlier
  · intro drained
    rw [active] at drained
    cases drained

private theorem Table.drain_live {table after : Table} (before : table.Live)
    (ran : Table.drain table = .ok after) : after.Live ∧ table.Extends after := by
  cases queue : table.queue <;> cases phase : table.phase <;>
    simp [Table.drain,queue,phase,bind,Except.bind,pure,Except.pure,throw] at ran
  all_goals
    subst after
    refine ⟨⟨before.watched,?_,fun _ => rfl,before.unique⟩,⟨rfl,(Table.Extends.refl table).entries⟩⟩
    intro i row stored _ _
    exact before.current i row stored (by simp [queue]) (by simp [phase])

theorem Table.Live.stable_if_idle {table : Table} (live : table.Live) (idle : table.queue = [])
    (ready : ∀ slot, table.phase ≠ .selected slot) : table.Stable := by
  intro entry member
  obtain ⟨slot,stored⟩ := List.mem_iff_getElem?.mp member
  have saved : table.entries[slot]? = some entry := by simpa using stored
  exact live.current slot entry saved (by simp [idle]) (ready slot)

theorem Table.Live.drained_stable {table : Table} (live : table.Live)
    (drained : table.phase = .drained) : table.queue = [] ∧ table.Stable :=
  ⟨live.drained drained,live.stable_if_idle (live.drained drained) (by simp [drained])⟩

def State.retainedTables (state : State) : List Table :=
  state.tables ++ state.finished.map Finished.table

def State.Live (state : State) : Prop :=
  ∀ table ∈ state.retainedTables, table.Live

def State.Extends (before after : State) : Prop :=
  ∀ table ∈ before.retainedTables, ∃ current ∈ after.retainedTables, table.Extends current

theorem State.Extends.refl (state : State) : state.Extends state :=
  fun table present => ⟨table,present,Table.Extends.refl _⟩

theorem State.Extends.trans {a b c : State} (one : a.Extends b) (two : b.Extends c) : a.Extends c := by
  intro table present
  obtain ⟨middle,seen,first⟩ := one table present
  obtain ⟨current,kept,rest⟩ := two middle seen
  exact ⟨current,kept,first.trans rest⟩

theorem State.empty_live (denied : Bool) : Live {denied := denied} := by
  simp [Live,retainedTables]

private theorem State.replace_live {before after : State} {act : Table → Except String Table}
    (live : before.Live) (ran : State.inside before act = .ok after)
    (preserves : ∀ table parents updated, before.tables = table :: parents → table.Live →
      act table = .ok updated → updated.Live ∧ table.Extends updated) : after.Live ∧ before.Extends after := by
  obtain ⟨table,parents,updated,stack,localRun,rfl⟩ := State.inside_state ran
  have older : ∀ saved ∈ table :: (parents ++ before.finished.map Finished.table), saved.Live := by
    simpa [State.Live,State.retainedTables,stack] using live
  obtain ⟨updatedLive,grew⟩ := preserves table parents updated stack (older table (by simp)) localRun
  constructor
  · intro retained present
    change retained ∈ updated :: (parents ++ before.finished.map Finished.table) at present
    rcases List.mem_cons.mp present with rfl | earlier
    · exact updatedLive
    · exact older retained (List.mem_cons_of_mem _ earlier)
  · intro retained present
    simp only [State.retainedTables,stack,List.cons_append] at present
    rcases List.mem_cons.mp present with rfl | earlier
    · exact ⟨updated,List.mem_cons_self,grew⟩
    · exact ⟨retained,List.mem_cons_of_mem updated earlier,Table.Extends.refl _⟩

private theorem State.open_live {state : State} (before : state.Live) (event work : Nat)
    (caller : Option (Nat × Nat)) :
    let updated := {state with tables := {beginEvent := event,prior := work,inheritedCut := state.denied,caller} :: state.tables}
    updated.Live ∧ state.Extends updated := by
  constructor
  · intro table present
    rcases List.mem_cons.mp present with rfl | known
    · exact Table.empty_live ..
    · exact before table known
  · intro table present
    exact ⟨table,List.mem_cons_of_mem _ present,Table.Extends.refl _⟩

private theorem State.seal_live {before after : State} {work event root : Nat} {answers : List Nat}
    (live : before.Live) (ran : State.seal before work event root answers = .ok after) :
    after.Live ∧ before.Extends after := by
  obtain ⟨table,parents,receipt,stack,retained,rfl,_⟩ := State.seal_state ran
  have interchange (saved : Table) :
      saved ∈ ({before with tables := parents,finished := receipt :: before.finished} : State).retainedTables ↔
        saved ∈ before.retainedTables := by
    simp only [State.retainedTables,stack,List.cons_append,List.map_cons,List.mem_append,List.mem_cons,retained]
    constructor
    · rintro (inParents | head | archive)
      · exact .inr (.inl inParents)
      · exact .inl head
      · exact .inr (.inr archive)
    · rintro (head | inParents | archive)
      · exact .inr (.inl head)
      · exact .inl inParents
      · exact .inr (.inr archive)
  exact ⟨fun saved present => live saved ((interchange saved).mp present),
    fun saved earlier => ⟨saved,(interchange saved).mpr earlier,Table.Extends.refl _⟩⟩

theorem advance_live {limit spent index : Nat} {before after : State} {event : Event}
    (live : before.Live) (ran : advance limit spent index before event = .ok after) :
    after.Live ∧ before.Extends after := by
  cases event with
  | openTable =>
    cases stack : before.tables with
    | nil =>
      simp [advance,stack,bind,Except.bind,pure,Except.pure] at ran
      subst after
      simpa [stack] using State.open_live live index spent none
    | cons table parents =>
      cases phase : table.phase <;>
        simp [advance,stack,phase,bind,Except.bind,pure,Except.pure,throw] at ran
      case active slot =>
        subst after
        simpa [stack] using State.open_live live index spent (some (table.activationEvent,slot))
  | request slot key =>
    apply State.replace_live live ran
    intro table _ out _ ready requested
    cases fresh : (slot == table.entries.size && !table.entries.any (·.key == key)) <;>
      simp [fresh,bind,Except.bind,throw] at requested
    have same : slot = table.entries.size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp fresh).1
    subst slot
    have running : table.phase ≠ .drained := by
      intro ended
      simp [Table.read,ended,throw] at requested
    have absent : table.entries.any (·.key == key) = false :=
      by simpa using (Bool.and_eq_true_iff.mp fresh).2
    obtain ⟨grew,registered⟩ := Table.append_live ready running key absent
    obtain ⟨afterRead,readExtends⟩ := Table.read_live grew requested
    exact ⟨afterRead,registered.trans readExtends⟩
  | read _ _ =>
    exact State.replace_live live ran (fun _ _ _ _ ready accepted => Table.read_live ready accepted)
  | yield _ _ =>
    exact State.replace_live live ran (fun _ _ _ _ ready accepted => Table.yield_live ready accepted)
  | poll _ =>
    cases denied : before.denied <;> simp [advance,denied,throw] at ran
    exact State.replace_live live ran (fun _ _ _ _ ready accepted => Table.poll_live ready accepted)
  | drain =>
    cases denied : before.denied <;> simp [advance,denied,bind,Except.bind,throw] at ran
    exact State.replace_live live ran (fun _ _ _ _ ready accepted => Table.drain_live ready accepted)
  | finish _ _ => exact State.seal_live live ran
  | tick allowed =>
    cases correct : (decide (limit > 0) && allowed == decide (spent < limit)) with
    | false => simp [advance,correct,bind,Except.bind,throw] at ran
    | true =>
      cases stack : before.tables with
      | nil => simp [advance,correct,stack,throw] at ran
      | cons table parents =>
        cases phase : table.phase with
        | ready | drained => simp [advance,correct,stack,phase,throw] at ran
        | active _ =>
          simp [advance,correct,stack,phase,pure,Except.pure] at ran
          subst after
          rw [← stack]
          exact ⟨live,State.Extends.refl _⟩
        | selected slot =>
          cases allowed with
          | false =>
            have valid : 0 < limit ∧ ¬ spent < limit := by simpa using correct
            simp [advance,valid.1,valid.2,stack,phase,pure,Except.pure] at ran
            subst after
            rw [← stack]
            exact ⟨live,State.Extends.refl _⟩
          | true =>
            have valid : 0 < limit ∧ spent < limit := by simpa using correct
            have performed : State.inside before (fun table => Table.start table slot index) = .ok after := by
              simpa [advance,valid.1,valid.2,stack,phase] using ran
            apply State.replace_live live performed
            intro head tail out active ready started
            have same : head = table := (List.cons.inj (active.symm.trans stack)).1
            subst head
            exact Table.start_live ready phase started

theorem replayFrom_live {limit spent index : Nat} {before after : State} {events : List Event}
    (live : before.Live) (ran : replayFrom limit spent index before events = .ok after) :
    after.Live ∧ before.Extends after := by
  induction events generalizing spent index before with
  | nil =>
    simp [replayFrom,pure,Except.pure] at ran
    subst after
    exact ⟨live,State.Extends.refl _⟩
  | cons event rest ih =>
    cases stepped : advance limit spent index before event with
    | error err => simp [replayFrom,stepped,bind,Except.bind] at ran
    | ok middle =>
      have tail : replayFrom limit (spent + event.cost) (index + 1) middle rest = .ok after := by
        simpa [replayFrom,stepped,bind,Except.bind] using ran
      obtain ⟨middleLive,first⟩ := advance_live live stepped
      obtain ⟨afterLive,last⟩ := ih middleLive tail
      exact ⟨afterLive,first.trans last⟩

/-- In a replay, a drained table can finish with its root's current
answers. Its freshness follows from the schedule that reached it. -/
theorem advance_finish_of_drained {limit work index : Nat} {state : State} {table : Table} {parents : List Table}
    {root : Request} (live : state.Live) (top : state.tables = table :: parents)
    (drained : table.phase = .drained) (read : table.entries[0]? = some root) :
    ∃ after, advance limit work index state (.finish 0 root.answers) = .ok after ∧
      ∃ result ∈ after.finished, result.table = table ∧ result.closed = true ∧ result.root = root := by
  have ready := live table (by simp [State.retainedTables,top])
  have stable := ready.drained_stable drained
  let result : Finished := ⟨table,root,work,index,parents.isEmpty,true,fun _ => stable⟩
  refine ⟨{state with tables := parents,finished := result :: state.finished},?_,result,List.mem_cons_self,rfl,rfl,rfl⟩
  simp [advance,State.seal,top,read,drained,stable,result,pure,Except.pure]

theorem Journal.live {limit work : Nat} (journal : Journal limit work) : journal.state.Live :=
  (replayFrom_live (State.empty_live journal.inheritedCut) journal.replayed).1

theorem Journal.extends_prefix {limit work : Nat} (journal : Journal limit work)
    {before after : List Event} (split : journal.events = before ++ after)
    {middle : State} (leading : replayFrom limit journal.prior 0 {denied := journal.inheritedCut} before = .ok middle)
    {table : Table} (opened : table ∈ middle.tables) :
    ∃ run ∈ journal.state.finished, table.Extends run.table := by
  have ran := journal.replayed
  rw [split,replayFrom_append,leading] at ran
  have suffix : replayFrom limit (journal.prior + Event.work before) before.length middle after =
      .ok journal.state := by simpa [bind,Except.bind] using ran
  have middleLive := (replayFrom_live (State.empty_live journal.inheritedCut) leading).1
  have kept := (replayFrom_live middleLive suffix).2 table (List.mem_append_left _ opened)
  obtain ⟨current,seen,extent⟩ := kept
  have archived : current ∈ journal.state.finished.map Finished.table := by
    simpa [State.retainedTables,journal.complete] using seen
  obtain ⟨run,found,rfl⟩ := List.mem_map.mp archived
  exact ⟨run,found,extent⟩

/-- The first exact match of mode, argument identities and context is
the slot read by the native request operation. An absent key is appended. -/
def Table.requestEvent (table : Table) (key : Key) : Event :=
  match table.entries.findIdx? (fun row => row.key == key) with
  | none => .request table.entries.size key
  | some slot => .read slot ((table.replyCountAt slot).getD 0)

private theorem Table.lookup_registered {table : Table} {key : Key} {slot : Nat}
    (found : table.entries.findIdx? (fun row => row.key == key) = some slot) :
    ∃ row, table.entries[slot]? = some row ∧ row.key = key := by
  obtain ⟨inside,same,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  exact ⟨table.entries[slot],Array.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩,beq_iff_eq.mp same⟩

theorem Table.requestEvent_read {table : Table} {key : Key} {slot seen : Nat}
    (recorded : table.requestEvent key = .read slot seen) :
    ∃ row, table.entries[slot]? = some row ∧ row.key = key ∧ row.answers.length = seen := by
  cases found : table.entries.findIdx? (fun row => row.key == key) with
  | none => simp [Table.requestEvent,found] at recorded
  | some index =>
    obtain ⟨row,present,same⟩ := Table.lookup_registered found
    simp [Table.requestEvent,found,Table.replyCountAt,present] at recorded
    obtain ⟨rfl,rfl⟩ := recorded
    exact ⟨row,present,same,rfl⟩

/-- On a live registry, reading a slot is equivalent to looking up its
complete physical key. No earlier slot can have that key. -/
theorem Table.requestEvent_of_slot {table : Table} (unique : table.UniqueKeys)
    {slot : Nat} {row : Request} (stored : table.entries[slot]? = some row) :
    table.requestEvent row.key = .read slot row.answers.length := by
  obtain ⟨inside,atSlot⟩ := Array.getElem?_eq_some_iff.mp stored
  have located : table.entries.findIdx? (fun entry => entry.key == row.key) = some slot := by
    apply Array.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨inside,by simp [atSlot],?_⟩
    intro earlier beforeSlot same
    let candidate := table.entries[earlier]'(Nat.lt_trans beforeSlot inside)
    have known : table.entries[earlier]? = some candidate :=
      Array.getElem?_eq_some_iff.mpr ⟨_,rfl⟩
    have collision := unique earlier slot candidate row known stored (beq_iff_eq.mp same)
    omega
  simp [Table.requestEvent,located,Table.replyCountAt,stored]

def Table.CanRequest (table : Table) : Prop :=
  (table.phase = .ready ∧ table.entries.size = 0) ∨ ∃ caller, table.phase = .active caller

/-- The native request's lookup or append, with the current reply count
and subscription, is accepted at a seed and while a rule body runs. -/
theorem advance_requestEvent {limit work index : Nat} {state : State} {table : Table} {parents : List Table}
    (stack : state.tables = table :: parents) (legal : table.CanRequest) (key : Key) :
    ∃ after, advance limit work index state (table.requestEvent key) = .ok after := by
  cases found : table.entries.findIdx? (fun row => row.key == key) with
  | none =>
    have fresh : table.entries.any (fun row => row.key == key) = false := by
      rw [← Array.findIdx?_isSome,found]
      rfl
    let updated := {table with entries := table.entries.push {key},queue := table.queue ++ [table.entries.size]}
    have new : updated.entries[table.entries.size]? = some {key} := by simp [updated]
    rcases legal with ⟨phase,empty⟩ | ⟨caller,phase⟩
    · have read : Table.read updated table.entries.size 0 = .ok updated := by
        have root : updated.entries.size = 1 := by simp [updated,empty]
        simp only [Table.read,new,show updated.phase = table.phase from rfl,phase,bind,Except.bind,
          List.length_nil,beq_self_eq_true,ite_true]
        simp [empty,root,pure,Except.pure]
      refine ⟨{state with tables := updated :: parents},?_⟩
      simp [Table.requestEvent,found,advance,fresh,State.inside,stack,← show
        updated = {table with entries := table.entries.push {key},queue := table.queue ++ [table.entries.size]} from rfl,
        read,bind,Except.bind,pure,Except.pure]
    · let listened := updated.entries.modify table.entries.size
        (fun row => {row with callers := appendOnce row.callers caller})
      let entries := listened.modify caller (fun row => {row with reads := (table.entries.size,0) :: row.reads})
      let next := {updated with entries}
      have read : Table.read updated table.entries.size 0 = .ok next := by
        simp [Table.read,new,show updated.phase = table.phase from rfl,phase,next,entries,listened,pure,Except.pure]
      refine ⟨{state with tables := next :: parents},?_⟩
      simp [Table.requestEvent,found,advance,fresh,State.inside,stack,← show
        updated = {table with entries := table.entries.push {key},queue := table.queue ++ [table.entries.size]} from rfl,
        read,bind,Except.bind,pure,Except.pure]
  | some slot =>
    obtain ⟨row,present,_⟩ := Table.lookup_registered found
    rcases legal with ⟨_,empty⟩ | ⟨caller,phase⟩
    · have inside := (Array.getElem?_eq_some_iff.mp present).1
      omega
    · let listened := table.entries.modify slot (fun entry => {entry with callers := appendOnce entry.callers caller})
      let entries := listened.modify caller (fun entry => {entry with reads := (slot,row.answers.length) :: entry.reads})
      let next := {table with entries}
      refine ⟨{state with tables := next :: parents},?_⟩
      simp [Table.requestEvent,found,Table.replyCountAt,present,advance,State.inside,stack,Table.read,
        phase,next,entries,listened,bind,Except.bind,pure,Except.pure]

/-- Repeated native answers cost any work already spent by the rule
body, but the table emits no second publication and wakes no caller. -/
def Table.publicationEvent (table : Table) (slot answer : Nat) : Option Event :=
  match table.entries[slot]? with
  | none => none
  | some entry => if answer = 0 ∨ answer ∈ entry.answers then none else some (.yield slot answer)

theorem Table.publicationEvent_duplicate {table : Table} {slot answer : Nat} {entry : Request}
    (stored : table.entries[slot]? = some entry) (found : answer ∈ entry.answers) :
    table.publicationEvent slot answer = none := by
  simp [Table.publicationEvent,stored,found]

theorem advance_publicationEvent {limit work index : Nat} {state : State} {table : Table} {parents : List Table}
    {slot answer : Nat} {event : Event}
    (stack : state.tables = table :: parents) (active : table.phase = .active slot)
    (emitted : table.publicationEvent slot answer = some event) :
    ∃ after, advance limit work index state event = .ok after := by
  cases stored : table.entries[slot]? with
  | none => simp [Table.publicationEvent,stored] at emitted
  | some entry =>
    by_cases rejected : answer = 0 ∨ answer ∈ entry.answers
    · simp [Table.publicationEvent,stored,rejected] at emitted
    · have same : .yield slot answer = event := by simpa [Table.publicationEvent,stored,rejected] using emitted
      subst event
      let updated := {table with
        queue := entry.callers.foldl appendOnce table.queue
        entries := table.entries.modify slot fun row => {row with answers := row.answers ++ [answer]}}
      refine ⟨{state with tables := updated :: parents},?_⟩
      simp [advance,State.inside,stack,Table.yield,active,stored,rejected,updated,bind,Except.bind,pure,Except.pure]

def Table.pollEvent (table : Table) : Event :=
  match table.queue with
  | slot :: _ => .poll slot
  | [] => .drain

/-- The native poll reads the oldest queued request. Its empty case
drains, and the subscription invariant makes that drain current. -/
theorem advance_pollEvent {limit work index : Nat} {state : State} {table : Table} {parents : List Table}
    (stack : state.tables = table :: parents) (uncut : state.denied = false)
    (between : table.phase = .ready ∨ ∃ slot, table.phase = .active slot) :
    ∃ after, advance limit work index state table.pollEvent = .ok after := by
  rcases between with phase | ⟨slot,phase⟩ <;>
    cases queued : table.queue with
  | nil =>
    refine ⟨{state with tables := {table with phase := .drained} :: parents},?_⟩
    simp [Table.pollEvent,advance,queued,uncut,State.inside,stack,Table.drain,phase,bind,Except.bind,pure,Except.pure]
  | cons head rest =>
    refine ⟨{state with tables := {table with queue := rest,phase := .selected head} :: parents},?_⟩
    simp [Table.pollEvent,advance,queued,uncut,State.inside,stack,Table.poll,phase,bind,Except.bind,pure,Except.pure]

/-- The native operations choose events from the current table. Reading a
slot retains its complete key, even though the read record carries only
the slot and the reply count. -/
def Event.ChosenBy (state : State) : Event → Prop
  | .request slot key => ∃ table parents, state.tables = table :: parents ∧ table.requestEvent key = .request slot key
  | .read slot seen => ∃ table parents row, state.tables = table :: parents ∧
      table.entries[slot]? = some row ∧ table.requestEvent row.key = .read slot seen
  | .yield slot value => ∃ table parents, state.tables = table :: parents ∧
      table.publicationEvent slot value = some (.yield slot value)
  | .poll slot => ∃ table parents, state.tables = table :: parents ∧ table.pollEvent = .poll slot
  | .drain => ∃ table parents, state.tables = table :: parents ∧ table.pollEvent = .drain
  | .openTable | .finish .. | .tick _ => True

theorem advance_chosen {limit spent index : Nat} {before after : State} {event : Event}
    (live : before.Live) (ran : advance limit spent index before event = .ok after) :
    event.ChosenBy before := by
  cases event with
  | openTable | finish _ _ | tick _ => trivial
  | request slot key =>
    obtain ⟨table,parents,updated,stack,performed,_⟩ := State.inside_state ran
    cases accepted : (slot == table.entries.size && !table.entries.any (·.key == key)) <;>
      simp [accepted,bind,Except.bind,throw] at performed
    have same : slot = table.entries.size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp accepted).1
    have fresh : table.entries.any (·.key == key) = false :=
      by simpa using (Bool.and_eq_true_iff.mp accepted).2
    have absent : table.entries.findIdx? (fun row => row.key == key) = none := by
      have notFound : (table.entries.findIdx? (fun row => row.key == key)).isSome = false :=
        Array.findIdx?_isSome.trans fresh
      cases found : table.entries.findIdx? (fun row => row.key == key) <;> simp [found] at notFound ⊢
    exact ⟨table,parents,stack,by simp [Table.requestEvent,absent,same]⟩
  | read slot seen =>
    obtain ⟨table,parents,updated,stack,performed,_⟩ := State.inside_state ran
    cases stored : table.entries[slot]? with
    | none => simp [Table.read,stored,throw] at performed
    | some row =>
      by_cases count : row.answers.length = seen
      · have clean := live table (by simp [State.retainedTables,stack])
        exact ⟨table,parents,row,stack,stored,by rw [table.requestEvent_of_slot clean.unique stored,count]⟩
      · simp [Table.read,stored,count,bind,Except.bind,throw] at performed
  | yield slot value =>
    obtain ⟨table,parents,updated,stack,performed,_⟩ := State.inside_state ran
    have active := Table.yield_owner performed
    cases stored : table.entries[slot]? with
    | none => simp [Table.yield,stored,active,throw] at performed
    | some row =>
      by_cases refused : value = 0 ∨ value ∈ row.answers
      · simp [Table.yield,stored,active,refused,throw] at performed
      · exact ⟨table,parents,stack,by simp [Table.publicationEvent,stored,refused]⟩
  | poll slot =>
    cases denied : before.denied <;> simp [advance,denied,throw] at ran
    obtain ⟨table,parents,updated,stack,performed,_⟩ := State.inside_state ran
    cases queued : table.queue with
    | nil => cases phase : table.phase <;> simp [Table.poll,phase,queued,throw] at performed
    | cons head tail =>
      by_cases same : head = slot
      · exact ⟨table,parents,stack,by simp [Table.pollEvent,queued,same]⟩
      · cases phase : table.phase <;> simp [Table.poll,phase,queued,same,bind,Except.bind,throw] at performed
  | drain =>
    cases denied : before.denied <;> simp [advance,denied,bind,Except.bind,throw] at ran
    obtain ⟨table,parents,updated,stack,performed,_⟩ := State.inside_state ran
    cases queued : table.queue with
    | nil => exact ⟨table,parents,stack,by simp [Table.pollEvent,queued]⟩
    | cons head tail =>
      cases phase : table.phase <;> simp [Table.drain,phase,queued,bind,Except.bind,throw] at performed

theorem Journal.chosen_at {limit work : Nat} (journal : Journal limit work)
    {before after : List Event} {event : Event} (split : journal.events = before ++ event :: after)
    {middle : State} (leading : replayFrom limit journal.prior 0 {denied := journal.inheritedCut} before = .ok middle) :
    event.ChosenBy middle := by
  have ran := journal.replayed
  rw [split,replayFrom_append,leading] at ran
  have suffix : replayFrom limit (journal.prior + Event.work before) before.length
      middle (event :: after) = .ok journal.state := by simpa [bind,Except.bind] using ran
  unfold replayFrom at suffix
  cases stepped : advance limit (journal.prior + Event.work before) before.length middle event with
  | error why => simp [stepped,bind,Except.bind] at suffix
  | ok next =>
    exact advance_chosen (replayFrom_live (State.empty_live journal.inheritedCut) leading).1 stepped

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
