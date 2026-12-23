module

public import Mettapedia.Machines.AssignableArguments.CollectedRecords
public import Mettapedia.Machines.AssignableArguments.LastingStores

/-!
# Where reading decides

A machine that decides at the retry goes by numbers, because a later store for good may link a
variable to an alternative that did not know it. If a program stores for good only what is settled,
such as copies (`settled_by_construction`), this cannot happen. Then only that counts which each
reader reads by itself.

* `late_runs_alike`: **the machine gives the outputs of the model**, in which a retry takes back every
  change since the save. For the retry of the machine takes back every change that a reader notices
  (`Late.Bounded`).
* `Late.Bounded.renewed`: **a collector may go by reading.** It is enough to keep what some reader
  reads, with the contents that the readers find there. A record is needed only if its variable is
  read by an alternative that it belongs to or an older one, and assigned by a newer reader
  (`KeepsRecords`). That it is needed then is `collected_runs_alike_iff`. A record may also stay that
  the notes would not bring back: no reader notices.
* The bar has to be kept here as well. The number of each open alternative goes up to it, and then
  the notes can go.

Outside this region reading is not enough (`Controls.read_is_not_enough`). There the numbers decide,
together with what each reader *can get at* (`Late.Noted.exists_compact`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)
open Mettapedia.Machines.CellHeapPacking (rank)

universe u

variable {F : Type u}

/-! ## What an alternative reads after an operation -/

/-- **What an alternative reads after an operation it read before.** Only a store for good can add
something, and nothing of this has a record since the save, if what is stored is settled. -/
theorem Sound.reads_alternative {c : State F} (sound : Sound c) {op : Op F}
    (settled : StoresSettled c [op]) {e : Choice F} (live : e ∈ c.live) {v : ℕ}
    (read : Reads ((step c op).1.alternative e) (.var v)) :
    Reads (c.alternative e) (.var v) ∨
      (∃ x, op.stores = some x) ∧ ∀ record ∈ c.heap.log.drop e.mark, record.1 ≠ v := by
  -- What is read before, and what the value leads to that is stored for good.
  let there : ℕ → Prop := fun v => Reads (c.alternative e) (.var v) ∨
    ∃ x s, op.stores = some x ∧ c.value x = some s ∧ Reaches c.heap.store s (.var v)
  have old : ∀ {r : Ref F}, Reads (c.alternative e) r → r.Within there fun _ => True := fun read =>
    read.within.mono (fun _ => .inl) fun _ _ _ => trivial
  have new : ∀ {x : ℕ} {s r : Ref F}, op.stores = some x → c.value x = some s →
      Reaches c.heap.store s r → r.Within there fun _ => True := fun stores value reaches =>
    (within_of_closed (P := Reaches c.heap.store _) (fun _ _ => Reaches.trans) _ reaches).mono
      (fun _ reaches => .inr ⟨_, _, stores, value, reaches⟩) fun _ _ _ => trivial
  have unrecorded : ∀ {x v : ℕ} {s : Ref F}, op.stores = some x → c.value x = some s →
      Reaches c.heap.store s (.var v) → ∀ record ∈ c.heap.log.drop e.mark, record.1 ≠ v :=
    fun stores value reaches => settled [] op [] rfl _ stores _ value _ reaches e live
  have allocated : ∀ {v : ℕ}, there v → v < c.next := by
    rintro v (read | ⟨_, _, _, value, reaches⟩)
    · exact (sound.reads _ (alternative_mem live) v read).1
    · exact (sound.reads _ (.head _) v ((State.reads_value value).trans reaches)).1
  have back : ∀ {v : ℕ} {r : Ref F}, there v → seen c.heap e.mark v = some r →
      r.Within there fun _ => True := by
    rintro v r (read | ⟨_, _, stores, value, reaches⟩) found
    · exact old (read.trans (.bound found .here))
    · rw [seen_of_unrecorded c.heap (unrecorded stores value reaches)] at found
      exact new stores value (reaches.trans (.bound found .here))
  have effect := step_effect c op
  generalize (step c op).1 = d at effect read
  have closed : ∀ (v : ℕ) (r : Ref F), there v → seen d.heap e.mark v = some r →
      r.Within there fun _ => True := by
    intro v r at_v found
    cases effect with
    | grown _ grown =>
      exact back at_v ((seen_congr_at grown.log (grown.store v (allocated at_v))).symm.trans found)
    | write =>
      exact back at_v ((congrFun (seen_write c.heap _ (sound.mark_le live)) v).symm.trans found)
    | @overwrite w content _ value =>
      by_cases recorded : ∃ record ∈ c.heap.log.drop e.mark, record.1 = w
      · exact back at_v
          ((congrFun (seen_overwrite_of_recorded c.heap content recorded) v).symm.trans found)
      · have found := (congrFun (seen_overwrite_of_unrecorded c.heap content fun record mem eq =>
          recorded ⟨record, mem, eq⟩) v).symm.trans found
        by_cases here : v = w
        · subst here
          rw [Function.update_self] at found
          obtain ⟨x, stores, value⟩ := Option.bind_eq_some_iff.1 (value r found)
          exact new stores value .here
        · rw [Function.update_of_ne here] at found
          exact back at_v found
    | @retry newest older _ popped =>
      have marks := List.pairwise_map.1 (List.pairwise_cons.1 sound.marks).2
      have le : e.mark ≤ newest.mark := by
        rw [popped] at live marks
        rcases List.mem_cons.1 live with rfl | mem
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.1 marks).1 e mem
      exact back at_v ((congrFun (seen_rollback c.heap le) v).symm.trans found)
    | save | cut | put => exact back at_v found
  have kept : ∀ (k : ℕ) (r : Ref F), d.kept k = some r → r.Within there fun _ => True := by
    intro k r found
    have unchanged : c.kept k = some r → r.Within there fun _ => True := fun found =>
      old (.inr ⟨k, r, found, .here⟩)
    cases effect with
    | grown _ grown => exact unchanged ((congrFun grown.kept k).symm.trans found)
    | @put k' x s same value =>
      have found : Function.update c.kept k' (some s) k = some r := found
      by_cases here : k = k'
      · subst here
        rw [Function.update_self] at found
        cases found
        exact new (x := x) (by rw [same]; rfl) value .here
      · rw [Function.update_of_ne here] at found
        exact unchanged found
    | _ => exact unchanged found
  have within : (Ref.var v : Ref F).Within there fun _ => True := by
    rcases read with ⟨r, mem, reaches⟩ | ⟨k, r, found, reaches⟩
    · exact reaches.within closed (old (.inl ⟨r, mem, .here⟩))
    · exact reaches.within closed (kept k r found)
  cases within with
  | var read =>
    exact read.imp id fun ⟨x, _, stores, value, reaches⟩ =>
      ⟨⟨x, stores⟩, unrecorded stores value reaches⟩

/-! ## The machine in the region -/

/-- **The retry takes back every change that its alternative notices.** The numbers are bounds, as in
`Machine.Bounded`, and the notes bring back each record of a variable that the alternative reads. -/
structure Late.Bounded (m : Late F) : Prop extends m.Noted, m.toMachine.Bounded where
  served : ∀ p ∈ m.live.zip m.own, ∀ i record, m.heap.log[i]? = some record → p.1.mark ≤ i →
    Reads (m.alternative p.1) (.var record.1) → takenBack m.notes p.1.mark p.2 i record.1 = true

section Region

variable {m : Late F} {op : Op F}

theorem takenBack_mono {notes notes' : List (ℕ × ℕ)} (sub : ∀ n ∈ notes, n ∈ notes')
    {mark own i v : ℕ} (taken : takenBack notes mark own i v = true) :
    takenBack notes' mark own i v = true :=
  takenBack_iff.2 ((takenBack_iff.1 taken).imp_right fun ⟨n, mem, rest⟩ => ⟨n, sub n mem, rest⟩)

theorem Late.Bounded.empty {rule : Rule F} : Late.Bounded ({rule := rule} : Late F) :=
  ⟨.empty, nofun, nofun⟩

/-- Without a retry the machine makes the state of the model. -/
theorem Late.step_toState (not_retry : op ≠ .retry) :
    (m.step op).toState = (AssignableArguments.step m.toState op).1 := by
  cases op with
  | retry => exact (not_retry rfl).elim
  | _ => rfl

/-- **Each step of the machine is a step of the model and a collection**, when what it stores for
good is settled, and its retries take back all that is noticed again. -/
theorem Late.Bounded.step (bounded : m.Bounded) (sound : Sound m.toState)
    (settled : StoresSettled m.toState [op]) :
    Collected (AssignableArguments.step m.toState op).1 (m.step op).toState
        (· < (m.step op).next) id Ref.var ∧ (m.step op).Bounded := by
  have sound' : Sound (AssignableArguments.step m.toState op).1 := sound.after settled
  have noted := bounded.toNoted.step op
  by_cases retry : op = .retry
  · subst retry
    obtain ⟨⟨⟨next, ⟨store, log⟩, regs, kept, live, location⟩, own, bar, rule⟩, notes⟩ := m
    have length := bounded.length
    cases live with
    | nil => cases own with
      | nil => exact ⟨collected_self sound' _, bounded⟩
      | cons => cases length
    | cons e older => cases own with
      | nil => cases length
      | cons b owns =>
        let c₀ : State F := ⟨next, ⟨store, log⟩, regs, kept, e :: older, location⟩
        have marks := (List.pairwise_cons.1 bounded.marks).2
        have below : ∀ e' ∈ older, e'.mark ≤ e.mark := fun e' mem =>
          (List.pairwise_cons.1 marks).1 _ (List.mem_map_of_mem mem)
        have lower := (List.pairwise_cons.1 (List.pairwise_cons.1 bounded.own).2).1
        have over := (List.pairwise_cons.1 bounded.toNoted.takesOver).1
        -- What some reader reads after the retry holds what the model has there.
        have agree : ∀ p ∈ (e :: older).zip (b :: owns), ∀ v, Reads (c₀.alternative p.1) (.var v) →
            v < max b bar ∧ (selected (takenBack notes e.mark b) e.mark
              (log.drop e.mark)).foldr restore store v = (log.drop e.mark).foldr restore store v := by
          intro p mem v read
          have lt : v < max p.2 bar := (bounded.fresh p mem).read v read
          obtain ⟨le, le', taken⟩ : p.1.mark ≤ e.mark ∧ p.2 ≤ b ∧ ∀ i, e.mark ≤ i →
              takenBack notes p.1.mark p.2 i v = true → takenBack notes e.mark b i v = true := by
            rcases List.mem_cons.1 mem with rfl | mem
            · exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => id⟩
            · have ⟨live, number⟩ := List.of_mem_zip (a := p.1) (b := p.2) mem
              exact ⟨below _ live, lower _ number, fun i le => ((over p mem i v).2 le fun high =>
                Nat.not_lt.2 high.2 lt).symm.trans⟩
          refine ⟨Nat.lt_of_lt_of_le lt (max_le_max_right _ le'), ?_⟩
          rw [undone_eq, undone_eq]
          refine congrArg (Option.getD · _) (dlookup_selected_every fun n record at_n here => ?_)
          subst here
          exact taken _ (Nat.le_add_right ..) (bounded.served p mem _ record
            (by rwa [List.getElem?_drop] at at_n) (le.trans (Nat.le_add_right ..)) read)
        have older_reads : ∀ e' ∈ older, ∀ v,
            Reads ((AssignableArguments.step c₀ .retry).1.alternative e') (.var v) →
              Reads (c₀.alternative e') (.var v) := by
          intro e' mem v read
          have read : (∃ r ∈ e'.regs, Reaches (seen (c₀.heap.rollback restore e.mark) e'.mark) r
              (.var v)) ∨ ∃ k r, kept k = some r ∧
                Reaches (seen (c₀.heap.rollback restore e.mark) e'.mark) r (.var v) := read
          rwa [seen_rollback _ (below e' mem)] at read
        have reader : ∀ a ∈ readers (AssignableArguments.step c₀ .retry).1,
            ∃ p ∈ (e :: older).zip (b :: owns), ∀ v, Reads a.1 (.var v) →
              Reads (c₀.alternative p.1) (.var v) := by
          refine List.forall_mem_cons.2 ⟨⟨(e, b), .head _, fun _ => id⟩,
            List.forall_mem_map.2 fun e' (mem : e' ∈ older) => ?_⟩
          obtain ⟨p, there, rfl⟩ := bounded.numbered (e := e') (.tail _ mem)
          exact ⟨p, there, older_reads p.1 mem⟩
        have collected := collected_of_frontier (c := (AssignableArguments.step c₀ .retry).1)
          (c' := (Late.step ⟨⟨c₀, b :: owns, bar, rule⟩, notes⟩ .retry).toState) sound'
          (fun a mem v read => have ⟨p, there, same⟩ := reader a mem
            (agree p there v (same v read)).1)
          (fun e' mem => (bounded.fresh (e, b) (.head _)).logged e' (.tail _ mem))
          (fun a mem v read => have ⟨p, there, same⟩ := reader a mem
            (agree p there v (same v read)).2) rfl rfl rfl rfl Ref.var
        have back : ∀ e' ∈ older, ∀ v, Reads (State.alternative
            (Late.step ⟨⟨c₀, b :: owns, bar, rule⟩, notes⟩ .retry).toState e') (.var v) →
              Reads (c₀.alternative e') (.var v) := by
          intro e' mem v read
          obtain ⟨_, old, _, rfl⟩ := collected.toSameViews.reads_back sound'
            (a := ((AssignableArguments.step c₀ .retry).1.alternative e', e'.mark))
            (a' := (State.alternative
              (Late.step ⟨⟨c₀, b :: owns, bar, rule⟩, notes⟩ .retry).toState e', e'.mark)) (by
              show _ ∈ (_ :: older.map _).zip (_ :: older.map _)
              rw [List.zip_cons_cons, List.zip_map']
              exact .tail _ (List.mem_map.2 ⟨e', mem, rfl⟩)) read
          exact older_reads e' mem _ old
        refine ⟨collected, noted, fun p mem => ⟨fun v read => ?_, fun e' mem' record above => ?_⟩,
          fun p mem i record at_i le read => ?_⟩
        · exact (bounded.fresh p (.tail _ mem)).read v (back p.1 (List.of_mem_zip mem).1 v read)
        · have above : record ∈ ((log.take e.mark).take p.1.mark).drop e'.mark := above
          rw [List.take_take, Nat.min_eq_left (below p.1 (List.of_mem_zip mem).1)] at above
          exact (bounded.fresh p (.tail _ mem)).logged e' (.tail _ mem') record above
        · have at_i : (log.take e.mark)[i]? = some record := at_i
          rw [List.getElem?_take] at at_i
          split at at_i
          · next lt =>
            have taken := bounded.served p (.tail _ mem) i record at_i le
              (back p.1 (List.of_mem_zip mem).1 _ read)
            refine takenBack_iff.2 ((takenBack_iff.1 taken).imp_right fun ⟨n, at_n, le, under, low⟩ =>
              ⟨n, .tail _ (List.mem_filter.2 ⟨at_n, decide_eq_true ?_⟩), le, under, low⟩)
            exact Nat.le_of_lt (Nat.lt_of_le_of_lt under lt)
          · cases at_i
  · have state := Late.step_toState (m := m) retry
    have notes : ∀ n ∈ m.notes, n ∈ (m.step op).notes := by
      have eq : (m.step op).notes = if m.raises op = true then m.raisedNotes else m.notes := by
        cases op with
        | retry => exact (retry rfl).elim
        | _ => rfl
      intro n mem
      rw [eq]
      split
      · exact Late.mem_raisedNotes.2 (.inr (.inr mem))
      · exact mem
    -- An alternative that is there was there, or it was just saved.
    have there : ∀ p ∈ (m.step op).live.zip (m.step op).own, p ∈ m.live.zip m.own ∨
        op = .save ∧ p = (m.choice, m.next) := by
      intro p mem
      have mem : p ∈ (m.toMachine.step op).live.zip (m.toMachine.step op).own := mem
      rcases m.toMachine.step_own op with ⟨save, live, own⟩ | ⟨n, live, own⟩
      · rw [live, own, List.zip_cons_cons] at mem
        exact (List.mem_cons.1 mem).symm.imp id fun eq => ⟨save, eq⟩
      · rw [live, own, zip_drop] at mem
        exact .inl (List.mem_of_mem_drop mem)
    refine ⟨by rw [state]; exact collected_self sound' _, noted, fun p mem => ?_,
      fun p mem i record at_i le read => ?_⟩
    · refine UpToFixed.fresh ?_ ((bounded.toBounded.step sound settled).2.fresh p mem)
      show UpToFixed ((m.toMachine.step op).toState.retried p.1 (max p.2 (m.step op).bar))
        ((m.step op).toState.retried p.1 (max p.2 (m.step op).bar))
      rw [state]
      rcases m.toMachine.step_toState op with ⟨_, same⟩ | ⟨same, _⟩ | ⟨w, s, above, wrote, eq, same⟩
      · rw [same]
        exact ⟨rfl, fun _ _ => .inl rfl, rfl, rfl, fun _ => .inl rfl, fun _ mem => .inl mem,
          fun _ _ => rfl⟩
      · exact (retry same).elim
      · have mem : p ∈ m.live.zip m.own := (there p mem).resolve_right fun ⟨save, _⟩ => by
          subst save; cases wrote
        have bar : (m.step op).bar = m.bar := Machine.bar_stays (m := m.toMachine)
          (Bool.eq_false_iff.2 fun raises =>
            have ⟨_, stores⟩ := Rule.stores_of_raises raises
            written_of_stores stores wrote)
        rw [same, eq, bar]
        refine ⟨rfl, fun v (lt : v < max p.2 m.bar) => .inl ?_, ?_, rfl, fun _ => .inl rfl,
          fun _ mem => .inl mem, fun _ _ => rfl⟩
        · have ne : v ≠ w := fun eq => Nat.not_lt.2 ((bounded.le_newest
            (List.of_mem_zip (a := p.1) (b := p.2) mem).2 0).trans above) (eq ▸ lt)
          exact (congrFun (seen_write m.heap s (bounded.mark_le mem)) v).trans
            (seen_overwrite_of_ne m.heap s ne).symm
        · exact List.take_append_of_le_length (bounded.mark_le mem)
    · have at_i : (AssignableArguments.step m.toState op).1.heap.log[i]? = some record := state ▸ at_i
      have read : Reads ((AssignableArguments.step m.toState op).1.alternative p.1)
        (.var record.1) := state ▸ read
      rcases there p mem with mem | ⟨rfl, rfl⟩
      · refine takenBack_mono notes ?_
        have before := sound.reads_alternative settled (List.of_mem_zip mem).1 read
        rcases (step_effect m.toState op).record at_i with old | ⟨rfl, wrote⟩
        · have above : record ∈ m.heap.log.drop p.1.mark := List.mem_iff_getElem?.2
            ⟨i - p.1.mark, by rw [List.getElem?_drop, Nat.add_sub_cancel' le]; exact old⟩
          exact bounded.served p mem i record old le
            (before.resolve_right fun ⟨_, unrecorded⟩ => unrecorded record above rfl)
        · refine (bounded.toNoted.newest mem record.1).trans (decide_eq_true ?_)
          exact (bounded.fresh p mem).read record.1 (before.resolve_right fun ⟨⟨_, stores⟩, _⟩ =>
            written_of_stores stores wrote)
      · exact absurd (List.getElem?_eq_some_iff.1 at_i).1 (Nat.not_lt.2 le)

/-! ### Collections -/

/-- **A collector may go by what each reader reads.** After such a collection the machine goes on
without its notes, when the number of each alternative has gone up to the bar and is moved. -/
theorem Late.Bounded.renewed (bounded : m.Bounded) (sound : Sound m.toState) {c' : State F}
    {stays : ℕ → Prop} {place boundary : ℕ → ℕ} {term : ℕ → Ref F}
    (views : SameViews m.toState c' stays place term) (mono : Monotone boundary)
    (below : ∀ v b, stays v → v < b → place v < boundary b) (frontier : boundary m.next ≤ c'.next) :
    Late.Bounded {toMachine := m.toMachine.renewed c' boundary} := by
  have moved := bounded.toBounded.collected sound views mono below frontier
  have length : m.own.length = c'.live.length := (List.length_map _).symm.trans moved.length
  obtain ⟨lower, own⟩ := List.pairwise_cons.1 bounded.own
  have fresh : ∀ p ∈ c'.live.zip (m.own.map fun b => boundary (max b m.bar)),
      Fresh (c'.retried p.1 p.2) := by
    intro p mem
    rw [List.zip_map_right] at mem
    obtain ⟨⟨e, b⟩, at_b, rfl⟩ := List.mem_map.1 mem
    have there := moved.fresh (e, boundary b) (by
      show _ ∈ c'.live.zip (m.own.map boundary)
      rw [List.zip_map_right]
      exact List.mem_map.2 ⟨(e, b), at_b, rfl⟩)
    show Fresh (c'.retried e (boundary (max b m.bar)))
    rw [mono.map_max]
    exact there
  refine ⟨⟨⟨(List.length_map _).trans length, List.pairwise_cons.2 ⟨List.forall_mem_map.2 fun b mem =>
      (mono (bounded.bound_le mem)).trans frontier,
      List.pairwise_map.2 (own.imp fun le => mono (max_le_max_right _ le))⟩, Nat.zero_le _,
      moved.marks⟩, nofun, fun _ _ => .inl (Nat.zero_le _), nofun,
      List.pairwise_of_forall fun _ _ => .inl ((Nat.min_le_right ..).trans (Nat.zero_le _))⟩,
    fun p mem => ?_, fun p mem _ record _ _ read =>
      takenBack_iff.2 (.inl ((fresh p mem).read record.1 read))⟩
  show Fresh (c'.retried p.1 (max p.2 0))
  rw [Nat.max_zero]
  exact fresh p mem

/-- **It can be collected at any time**: only what some reader reads stays, on the first places. -/
theorem Late.Bounded.exists_compact (bounded : m.Bounded) (sound : Sound m.toState)
    (term : ℕ → Ref F) : ∃ (retained : Finset ℕ) (keeps : ℕ → Bool) (back : ℕ → ℕ),
      let c' := m.toState.compact keeps (rank retained) back retained.card
      Collected m.toState c' (· ∈ retained) (rank retained) term ∧
      (∀ v ∈ retained, ∃ a ∈ readers m.toState, Reads a.1 (.var v)) ∧
      Late.Bounded {toMachine := m.toMachine.renewed c' (rank retained)} := by
  obtain ⟨retained, keeps, back, collected, read, _, order, _⟩ :=
    AssignableArguments.exists_compact sound term
  exact ⟨retained, keeps, back, collected, read, bounded.renewed sound collected.toSameViews
    (fun _ _ => CellHeapPacking.rank_mono retained) (fun v b stay => (order v stay b).2)
    (Finset.card_filter_le ..)⟩

/-- **The machine may forget registers.** -/
theorem Late.Bounded.forgotten (bounded : m.Bounded) {gone : Gone} {c' : State F}
    (forgotten : Forgotten gone m.toState c') : Late.Bounded {m with toState := c'} := by
  refine ⟨bounded.toNoted.forgotten forgotten, (bounded.toBounded.forgotten forgotten).fresh,
    fun p mem i record at_i le read => ?_⟩
  obtain ⟨⟨c, own, bar, rule⟩, notes⟩ := m
  cases forgotten with | intro _ later =>
  obtain ⟨p, n⟩ := p
  obtain ⟨e, old, _, _, forgot, rfl⟩ := later.zip own mem
  exact bounded.served (e, n) old i record at_i le (forgot.reads (c := c.alternative e) read)

/-! ### Runs -/

/-- **A run of the machine with collections that go by reading.** With the program `ops` still to
run, `m` gives the outputs `out` and comes to `n` with `rest` still to run. Between two operations
it may forget registers that the rest of the program never mentions, it may be collected, and the
frontier may go up. -/
inductive Late.Reading : Late F → List (Op F) → List (Out F) → Late F → List (Op F) → Prop
  | done {m : Late F} {rest : List (Op F)} : Reading m rest [] m rest
  | step {m n : Late F} {op : Op F} {ops rest : List (Op F)} {out : List (Out F)} :
      Reading (m.step op) ops out n rest →
      Reading m (op :: ops) ((AssignableArguments.step m.toState op).2 :: out) n rest
  | forget {m n : Late F} {c' : State F} {gone : Gone} {ops rest : List (Op F)}
      {out : List (Out F)} : Spares gone ops → Forgotten gone m.toState c' →
      Reading {m with toState := c'} ops out n rest → Reading m ops out n rest
  | collect {m n : Late F} {c' : State F} {stays : ℕ → Prop} {place boundary : ℕ → ℕ}
      {term : ℕ → Ref F} {ops rest : List (Op F)} {out : List (Out F)} :
      Collected m.toState c' stays place term → Monotone boundary →
      (∀ v b, stays v → v < b → place v < boundary b) → boundary m.next ≤ c'.next →
      Reading {toMachine := m.toMachine.renewed c' boundary} ops out n rest →
      Reading m ops out n rest
  | higher {m n : Late F} {next : ℕ} {ops rest : List (Op F)} {out : List (Out F)} :
      m.next ≤ next → Reading {m with next := next} ops out n rest → Reading m ops out n rest

/-- **A run of the machine is a run of the model with collections**, when the program stores for good
only what is settled. -/
theorem Late.Reading.collecting {n : Late F} {ops rest : List (Op F)} {out : List (Out F)}
    (run : m.Reading ops out n rest) : m.Bounded → Sound m.toState → StoresSettled m.toState ops →
      Collecting m.toState ops out n.toState rest ∧ n.Bounded := by
  induction run with
  | done => exact fun bounded _ _ => ⟨.done, bounded⟩
  | @step m n op ops _ out _ ih =>
    intro bounded sound settled
    have settled : StoresSettled m.toState ([op] ++ ops) := settled
    have sound' : Sound (AssignableArguments.step m.toState op).1 := sound.after settled.left
    obtain ⟨collected, bounded'⟩ := bounded.step sound settled.left
    obtain ⟨rest, last⟩ := ih bounded' (collected.sound_after sound')
      (collected.settled_after sound' settled.right)
    exact ⟨.next (.collect collected rest), last⟩
  | forget spares forgotten _ ih =>
    intro bounded sound settled
    obtain ⟨rest, last⟩ := ih (bounded.forgotten forgotten) (forgotten.sound sound)
      (forgotten.storesSettled spares settled)
    exact ⟨.forget spares forgotten rest, last⟩
  | collect collected mono below frontier _ ih =>
    intro bounded sound settled
    obtain ⟨rest, last⟩ := ih (bounded.renewed sound collected.toSameViews mono below frontier)
      (collected.sound_after sound) (collected.settled_after sound settled)
    exact ⟨.collect collected rest, last⟩
  | @higher m n next ops rest out le _ ih =>
    intro bounded sound settled
    have collected := collected_of_frontier (c' := {m.toState with next := next}) sound
      (fun a mem v read => Nat.lt_of_lt_of_le (sound.reads a mem v read).1 le)
      (fun e live record above => Nat.lt_of_lt_of_le (sound.logged e live record above) le)
      (fun _ _ _ _ => rfl) rfl rfl rfl rfl Ref.var
    obtain ⟨rest, last⟩ := ih ⟨⟨bounded.toNested.higher le, bounded.low, bounded.raised, bounded.below,
      bounded.between⟩, bounded.fresh, bounded.served⟩ (collected.sound_after sound)
      (collected.settled_after sound settled)
    exact ⟨.collect collected rest, last⟩

end Region

/-- **In the region the machine gives the outputs of the model**, in which a retry takes back every
change since the save, however often it is collected on the way, and though the collector goes by
what each reader reads. -/
theorem late_runs_alike (rule : Rule F) {ops : List (Op F)} {out : List (Out F)} {n : Late F}
    (settled : StoresSettled {} ops) (run : Late.Reading {rule := rule} ops out n []) :
    out = outs {} ops := by
  have same := collections_run_alike ops [] out n.toState settled
    (run.collecting .empty .empty settled).1
  rwa [outs, List.append_nil] at same

/-- **So it does for a program that stores only copies and constants for good**, or other values that
are made for the purpose (`Storable`). -/
theorem late_runs_alike_of_copies (rule : Rule F) {ops : List (Op F)} {out : List (Out F)}
    {n : Late F} (copies : StoresByRule ops) (run : Late.Reading {rule := rule} ops out n []) :
    out = outs {} ops :=
  late_runs_alike rule (settled_by_construction copies) run

end Mettapedia.Machines.AssignableArguments
