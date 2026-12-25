module

public import Mettapedia.Machines.AssignableArguments.Compaction

/-!
# The frontier, and a machine with one number for all alternatives

A new variable gets the number at the frontier. A retry may set the frontier back as far as nothing
above it is read or recorded, and a write needs a record only when some alternative reads the
variable. Without lasting assignments the frontier at the save decides both. With them it does not:
an old alternative finds what was stored for good, and newer variables in it.

`Machine` decides both by comparing numbers. It notes the frontier at each save, and it has one more
number for all alternatives together, the *bar*. A value that is stored for good raises the bar to
the frontier. An alternative reads only variables below the higher of its own number and the bar.
Two things may be stored for good without raising the bar: a term in which no variable and no
location stands, and a free variable that becomes an argument, if the argument is no older. A rule
of the machine says when an operation makes use of this (`Rule`), and what is proved here holds for
every such rule.

* `machine_runs_alike`: the machine gives the same outputs for every program in the region, however
  often it is collected on the way.
* `Machine.Bounded.collected`, `Machine.Bounded.exists_compact`: it can be collected at any time,
  and goes on with its numbers moved.
* `machine_saved_tests`: in the region, a test that met no location at the save says the same at the
  retry.
* `Machine.next_after_branch`: a branch gives all its variables back, unless it raises the bar.
* `machine_reads_allocated`, `machine_following_ends`: what holds of the machine in every program,
  also outside the region. It reads allocated variables only. Following ends when the newer of two
  free variables refers to the older.
* `raised_keeps`, `raised_keeps_content`: what a value keeps that is stored for good. After a store
  that raises the bar an alternative finds at its retry what it finds now. So a variable without a
  record keeps its content.

Two theorems on the model say, for programs in the region, what is behind this.

* `frontier_runs_alike`: numbers above all that is read and all that is recorded may be used again.
* `undone_branch`: a branch that stores nothing for good leaves no trace.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)

universe u

variable {F : Type u}

/-! ## Numbers that may be used again -/

/-- **Numbers above all that is read and all that is recorded may be used again**, by every program
in the region. -/
theorem frontier_runs_alike (before ops : List (Op F)) (n : ℕ) : let c := after {} before
    StoresSettled {} (before ++ ops) → (∀ a ∈ readers c, ∀ v, Reads a.1 (.var v) → v < n) →
    (∀ e ∈ c.live, ∀ record ∈ c.heap.log.drop e.mark, record.1 < n) →
    outs c ops = outs {c with next := n} ops := fun settled read recorded =>
  collected_runs_alike before ops _ _ _ _ settled (collected_of_frontier
    (c' := {after {} before with next := n}) (Sound.empty.after settled.left) read recorded
    (fun _ _ _ _ => rfl) rfl rfl rfl rfl Ref.var)

/-- The operation stores something for good. -/
def Op.Lasting : Op F → Prop
  | .assign false _ _ _ | .put _ _ => True
  | _ => False

theorem lasting_of_written {c : State F} {op : Op F} {w : ℕ}
    (wrote : written c op = some (w, false)) : op.Lasting := by
  obtain ⟨⟨x, i, y, rfl⟩, _⟩ := assign_of_written wrote
  trivial

/-- An operation that stores a value for good writes nothing that a retry undoes. -/
theorem written_of_stores {c : State F} {op : Op F} {x : ℕ} (stores : op.stores = some x) {w : ℕ} :
    written c op ≠ some (w, true) := by
  intro wrote
  cases op with
  | assign undone y i z =>
    cases undone with
    | true => cases stores
    | false =>
      simp only [written] at wrote
      split at wrote
      · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 wrote
        cases eq
      · cases wrote
  | put => cases wrote
  | _ => cases stores

/-- **A branch that stores nothing for good leaves no trace.** After its retry every program in the
region goes on as it would have without it, and the frontier may be anywhere from where it was at
the save. -/
theorem undone_branch (before ops rest : List (Op F)) (n : ℕ) : let c := after {} before
    StoresSettled {} (before ++ rest) → (∀ op ∈ ops, ¬ op.Lasting) → Stays c ops → Newest c ops →
    c.next ≤ n → outs c rest = outs {after c (.save :: ops ++ [.retry]) with next := n} rest := by
  intro c settled undone stays newest le
  have sound : Sound c := Sound.empty.after settled.left
  have undone : ∀ first op last, ops = first ++ op :: last → ¬ op.Lasting :=
    fun first op last split => undone op (split ▸ List.mem_append_right _ (.head _))
  have store : ∀ v < c.next, (after c (.save :: ops ++ [.retry])).heap.store v = c.heap.store v :=
    fun v lt => undone_writes c ops v lt stays newest fun first op last split wrote =>
      undone first op last split (lasting_of_written wrote)
  have same : ∀ first op last, ops = first ++ op :: last → InBranch c (after c (.save :: first)) →
      (c.choice :: c.live) <:+ (step (after c (.save :: first)) op).1.live →
      (after c (.save :: first)).kept = c.kept →
      (step (after c (.save :: first)) op).1.kept = c.kept := by
    intro first op last split _ _ kept
    have effect := step_effect (after c (.save :: first)) op
    generalize (step (after c (.save :: first)) op).1 = d at effect ⊢
    cases effect with
    | grown _ grown => exact grown.kept.trans kept
    | overwrite wrote => exact (undone first op last split (lasting_of_written wrote)).elim
    | put same => exact (undone first op last split (by rw [same]; trivial)).elim
    | _ => exact kept
  obtain ⟨branch, kept⟩ := branch_induction (P := fun d => d.kept = c.kept) stays rfl same
  rw [after_retry c newest] at store ⊢
  exact (collected_of_frontier
    (c' := {after c (.save :: ops) with
      next := n
      heap := (after c (.save :: ops)).heap.rollback restore c.heap.log.length
      regs := c.regs
      live := c.live}) sound
    (fun a mem v read => Nat.lt_of_lt_of_le (sound.reads a mem v read).1 le)
    (fun e mem record above => Nat.lt_of_lt_of_le (sound.logged e mem record above) le)
    (fun a mem v read => store v (sound.reads a mem v read).1) branch.log rfl kept rfl
    Ref.var).runs_alike sound rest settled.right

/-! ## Leaving out a record -/

/-- **A write needs no record when no alternative reads the variable.** -/
theorem collected_of_unread {c : State F} (sound : Sound c) {w : ℕ} {s : Option (Ref F)}
    (sound' : Sound {c with heap := c.heap.write w s})
    (unread : ∀ e ∈ c.live, ¬ Reads (c.alternative e) (.var w)) (term : ℕ → Ref F) :
    Collected {c with heap := c.heap.write w s}
      {c with heap := ⟨Function.update c.heap.store w s, c.heap.log⟩} (· < c.next) id term := by
  have apart : ∀ e ∈ c.live, ∀ {v : ℕ},
      Reads (State.alternative {c with heap := c.heap.write w s} e) (.var v) → v ≠ w := by
    intro e live v read same
    have read : (∃ r ∈ e.regs, Reaches (seen (c.heap.write w s) e.mark) r (.var v)) ∨
        ∃ k r, c.kept k = some r ∧ Reaches (seen (c.heap.write w s) e.mark) r (.var v) := read
    rw [seen_write c.heap s (sound.mark_le live)] at read
    exact unread e live (same ▸ read)
  have length : (c.heap.write w s).log.length = c.heap.log.length + 1 := by
    simp only [Logged.write, List.length_append, List.length_singleton]
  constructor
  · refine sameViews_of_same (c := {c with heap := c.heap.write w s})
      (c' := {c with heap := ⟨Function.update c.heap.store w s, c.heap.log⟩})
      (fun a mem v read => (sound'.reads a mem v read).1) rfl ?_ ?_ ?_ term
    · refine .cons ⟨rfl, fun _ _ => rfl⟩ ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun e live => ⟨rfl, fun v read =>
        (seen_overwrite_of_ne c.heap s (apart e live read)).trans
          (congrFun (seen_write c.heap s (sound.mark_le live)) v).symm⟩
    · rw [readers, readers, List.zip_cons_cons, List.zip_map', List.pairwise_cons,
        List.forall_mem_map, List.pairwise_map]
      constructor
      · intro e live v found
        refine ⟨found.lt sound.logged (alternative_mem live), ?_⟩
        show Recorded (c.heap.write w s).log e.mark (c.heap.write w s).log.length v
        rw [length]
        exact (recorded_append_length (sound.mark_le live) _).2 (.inl found)
      · exact List.pairwise_of_forall_mem_list fun e live e' live' v found =>
          ⟨found.lt sound.logged (alternative_mem live'),
            (recorded_append (sound.mark_le live) _).2 found⟩
    · exact List.pairwise_cons.2 ⟨List.forall_mem_map.2 fun e live => sound.mark_le live,
        List.pairwise_map.2 (List.pairwise_map.1 (List.pairwise_cons.1 sound.marks).2)⟩
  · rw [KeepsRecords, readers, readers, List.zip_cons_cons, List.zip_map', List.pairwise_cons,
      List.forall_mem_map, List.pairwise_map]
    constructor
    · intro e live v _ read found
      have found : Recorded (c.heap.write w s).log e.mark (c.heap.write w s).log.length v := found
      rw [length] at found
      exact ((recorded_append_length (sound.mark_le live) _).1 found).resolve_right
        fun eq => apart e live read eq.symm
    · exact List.pairwise_of_forall_mem_list fun e live e' _ v _ _ found =>
        (recorded_append (sound.mark_le live) _).1 found

/-! ## What an alternative finds after an operation -/

/-- What a retry of `e` finds when it sets the frontier to `b`. -/
def State.retried (c : State F) (e : Choice F) (b : ℕ) : State F := {c.alternative e with next := b}

/-- **The frontier may be where it is**: every variable that is read lies below it, and so does
every variable with a record that a retry can still undo. -/
structure Fresh (c : State F) : Prop where
  read : ∀ v, Reads c (.var v) → v < c.next
  logged : ∀ e ∈ c.live, ∀ record ∈ c.heap.log.drop e.mark, record.1 < c.next

/-- `d` is `c`, except that some variables and some of the kept registers hold a term in which no
variable and no location stands (`Ref.fixed`) instead, or nothing. -/
structure UpToFixed (c d : State F) : Prop where
  next : d.next = c.next
  store : ∀ v < c.next, d.heap.store v = c.heap.store v ∨
    ∀ r, d.heap.store v = some r → r.fixed = true
  log : d.heap.log = c.heap.log
  regs : d.regs = c.regs
  kept : ∀ k, d.kept k = c.kept k ∨ ∀ r, d.kept k = some r → r.fixed = true
  live : ∀ e ∈ d.live, e ∈ c.live ∨ c.heap.log.length ≤ e.mark
  location : ∀ v < c.next, d.location v = c.location v

section Alternatives

variable {c d : State F} {op : Op F} {e : Choice F}

theorem Sound.fresh (sound : Sound c) : Fresh c :=
  ⟨fun v read => (sound.reads _ List.mem_cons_self v read).1, sound.logged⟩

theorem Sound.fresh_retried (sound : Sound c) (live : e ∈ c.live) : Fresh (c.retried e c.next) := by
  refine ⟨fun v read => (sound.reads _ (alternative_mem live) v read).1,
    fun e' live' record above => ?_⟩
  have above : record ∈ (c.heap.log.take e.mark).drop e'.mark := above
  rw [List.drop_take] at above
  exact sound.logged e' live' record (List.mem_of_mem_take above)

/-- Such a term leads nowhere, so nothing new is read. -/
theorem UpToFixed.fresh (same : UpToFixed c d) (fresh : Fresh c) : Fresh d := by
  have old : ∀ {r : Ref F}, Reads c r → r.Within (fun v => Reads c (.var v)) fun _ => True :=
    fun read => read.within.mono (fun _ read => read) fun _ _ _ => trivial
  have closed : ∀ v r, Reads c (.var v) → d.heap.store v = some r →
      r.Within (fun v => Reads c (.var v)) fun _ => True := fun v r read found => by
    rcases same.store v (fresh.read v read) with eq | fixed
    · exact old (read.trans (.bound (eq.symm.trans found) .here))
    · exact Ref.fixed_within _ _ r (fixed r found)
  refine ⟨fun v read => ?_, fun e live record above => ?_⟩
  · have within : (Ref.var v : Ref F).Within (fun v => Reads c (.var v)) fun _ => True := by
      rcases read with ⟨r, mem, reaches⟩ | ⟨k, r, found, reaches⟩
      · exact reaches.within closed (old (.inl ⟨r, same.regs ▸ mem, .here⟩))
      · refine reaches.within closed ?_
        rcases same.kept k with eq | fixed
        · exact old (.inr ⟨k, r, eq.symm.trans found, .here⟩)
        · exact Ref.fixed_within _ _ r (fixed r found)
    cases within with
    | var read => exact same.next ▸ fresh.read v read
  · rw [same.log] at above
    rw [same.next]
    rcases same.live e live with old | after
    · exact fresh.logged e old record above
    · rw [List.drop_eq_nil_of_le after] at above
      cases above

/-- Where an argument refers to a free variable, only this one is read in addition. -/
theorem Fresh.refer (fresh : Fresh c) {v w : ℕ} (lt : v < c.next) (free : c.heap.store v = none) :
    Fresh {c with heap := ⟨Function.update c.heap.store w (some (.var v)), c.heap.log⟩} := by
  have old : ∀ {r : Ref F}, Reads c r →
      r.Within (fun u => Reads c (.var u) ∨ u = v) fun _ => True := fun read =>
    read.within.mono (fun _ => .inl) fun _ _ _ => trivial
  have closed : ∀ u r, Reads c (.var u) ∨ u = v →
      Function.update c.heap.store w (some (.var v)) u = some r →
        r.Within (fun u => Reads c (.var u) ∨ u = v) fun _ => True := fun u r read found => by
    by_cases here : u = w
    · rw [here, Function.update_self] at found
      exact Option.some.inj found ▸ .var (.inr rfl)
    · rw [Function.update_of_ne here] at found
      rcases read with read | rfl
      · exact old (read.trans (.bound found .here))
      · rw [free] at found; cases found
  refine ⟨fun u read => ?_, fresh.logged⟩
  have within : (Ref.var u : Ref F).Within (fun u => Reads c (.var u) ∨ u = v) fun _ => True := by
    rcases read with ⟨r, mem, reaches⟩ | ⟨k, r, found, reaches⟩
    · exact reaches.within closed (old (.inl ⟨r, mem, .here⟩))
    · exact reaches.within closed (old (.inr ⟨k, r, found, .here⟩))
  cases within with
  | var read => exact read.elim (fresh.read u) fun eq => eq ▸ lt

theorem UpToFixed.located (same : UpToFixed c d) (located : Located c) : Located d := by
  have named : ∀ {r : Ref F}, c.Named r → d.Named r := fun named =>
    Ref.Within.mono named (fun _ lt => same.next ▸ lt) fun v lt eq => (same.location v lt).trans eq
  refine ⟨⟨fun _ => id, fun v r lt found => ?_, fun r mem => ?_, fun k r found => ?_⟩,
    fun record mem => ?_⟩
  · have lt : v < c.next := same.next ▸ lt
    rcases same.store v lt with eq | fixed
    · exact named (located.store v r lt (eq.symm.trans found))
    · exact Ref.fixed_within _ _ r (fixed r found)
  · exact named (located.regs r (same.regs ▸ mem))
  · rcases same.kept k with eq | fixed
    · exact named (located.kept k r (eq.symm.trans found))
    · exact Ref.fixed_within _ _ r (fixed r found)
  · obtain ⟨lt, old⟩ := located.log record (same.log ▸ mem)
    exact ⟨same.next ▸ lt, fun r eq => named (old r eq)⟩

/-- The value that the operation stores for good. An operation that fails stores none. -/
def Op.stored (c : State F) (op : Op F) : Option (Ref F) :=
  match (step c op).2 with
  | .ok => op.stores.bind c.value
  | _ => none

/-- **An operation that stores no variable and no location for good changes only this in what an
alternative finds**: some of it may be a term without them now, or nothing. -/
theorem Effect.upToFixed (effect : Effect c op d) (fixed : (op.stored c).all Ref.fixed = true)
    (marks : (c.heap.log.length :: c.live.map Choice.mark).Pairwise fun a b => b ≤ a)
    (live : e ∈ c.live) {b : ℕ} (le : b ≤ c.next) : UpToFixed (c.retried e b) (d.retried e b) := by
  obtain ⟨inside, marks⟩ := List.pairwise_cons.1 marks
  have inside : e.mark ≤ c.heap.log.length := inside _ (List.mem_map_of_mem live)
  cases effect with
  | grown _ grown =>
    have below {v : ℕ} (lt : v < b) : v < c.next := Nat.lt_of_lt_of_le lt le
    exact ⟨rfl, fun v lt => .inl (seen_congr_at grown.log (grown.store v (below lt))),
      congrArg (List.take e.mark) grown.log, rfl, fun k => .inl (congrFun grown.kept k),
      fun e' mem => .inl (grown.live ▸ mem), fun v lt => grown.location v (below lt)⟩
  | write =>
    exact ⟨rfl, fun v _ => .inl (congrFun (seen_write c.heap _ inside) v),
      List.take_append_of_le_length inside, rfl, fun _ => .inl rfl, fun _ mem => .inl mem,
      fun _ _ => rfl⟩
  | @overwrite w content wrote value =>
    simp only [Op.stored, (assign_of_written wrote).2] at fixed
    refine ⟨rfl, fun v _ => ?_, rfl, rfl, fun _ => .inl rfl, fun _ mem => .inl mem, fun _ _ => rfl⟩
    by_cases same : v = w
    · subst same
      by_cases recorded : ∃ record ∈ c.heap.log.drop e.mark, record.1 = v
      · exact .inl (congrFun (seen_overwrite_of_recorded c.heap content recorded) v)
      · refine .inr fun r found => ?_
        have found : seen ⟨Function.update c.heap.store v content, c.heap.log⟩ e.mark v = some r :=
          found
        rw [seen_overwrite_of_unrecorded c.heap content
          fun record mem eq => recorded ⟨record, mem, eq⟩, Function.update_self] at found
        rw [value r found] at fixed
        exact fixed
    · exact .inl (seen_overwrite_of_ne c.heap content same)
  | save =>
    exact ⟨rfl, fun _ _ => .inl rfl, rfl, rfl, fun _ => .inl rfl, List.forall_mem_cons.2
      ⟨.inr (List.length_take_le' _ _), fun _ mem => .inl mem⟩, fun _ _ => rfl⟩
  | @retry e₀ older _ popped =>
    have le : e.mark ≤ e₀.mark := by
      rw [popped, List.map_cons] at marks
      rcases List.mem_cons.1 (popped ▸ live) with rfl | old
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.1 marks).1 _ (List.mem_map_of_mem old)
    refine ⟨rfl, fun v _ => .inl (congrFun (seen_rollback c.heap le) v), ?_, rfl, fun _ => .inl rfl,
      fun e' mem => .inl (popped ▸ .tail _ mem), fun _ _ => rfl⟩
    show (c.heap.log.take e₀.mark).take e.mark = c.heap.log.take e.mark
    rw [List.take_take, Nat.min_eq_left le]
  | cut =>
    exact ⟨rfl, fun _ _ => .inl rfl, rfl, rfl, fun _ => .inl rfl,
      fun _ mem => .inl (List.mem_of_mem_drop mem), fun _ _ => rfl⟩
  | @put k x r same value =>
    refine ⟨rfl, fun _ _ => .inl rfl, rfl, rfl, fun k' => ?_, fun _ mem => .inl mem, fun _ _ => rfl⟩
    by_cases here : k' = k
    · subst here
      refine .inr fun r' found => ?_
      have found : Function.update c.kept k' (some r) k' = some r' := found
      rw [Function.update_self] at found
      obtain rfl := Option.some.inj found
      rw [same] at fixed
      simpa only [Op.stored, step, Op.stores, Option.bind_some, value, Option.all_some] using fixed
    · exact .inl (Function.update_of_ne here _ _)

/-- What is stored for good is the value of a register. -/
theorem stores_of_stored {r : Ref F} (stored : op.stored c = some r) :
    ∃ x, op.stores = some x ∧ c.value x = some r := by
  rw [Op.stored] at stored
  split at stored
  · exact Option.bind_eq_some_iff.1 stored
  · cases stored

/-- An operation that stores a value for good takes no new number. -/
theorem next_of_stores {x : ℕ} (stores : op.stores = some x) : (step c op).1.next = c.next := by
  cases op with
  | put k y =>
    simp only [step]
    split <;> rfl
  | assign undone y i z =>
    rcases step_assign c undone y i z with ⟨same, _⟩ | ⟨f, cells, w, _, _, _, eq⟩
    · rw [same]
    · rw [eq]; cases undone <;> rfl
  | _ => cases stores

/-- A record that is there after an operation was there before, or it is the last one, of the variable
that the operation wrote. -/
theorem Effect.record {i : ℕ} {record : (_ : ℕ) × Option (Ref F)} (effect : Effect c op d)
    (at_i : d.heap.log[i]? = some record) : c.heap.log[i]? = some record ∨
      i = c.heap.log.length ∧ written c op = some (record.1, true) := by
  cases effect with
  | grown _ grown => exact .inl (grown.log ▸ at_i)
  | write wrote =>
    simp only [Logged.write, List.getElem?_append] at at_i
    split at at_i
    · exact .inl at_i
    · next last =>
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? at_i)
      have lt : i - c.heap.log.length < 1 := (List.getElem?_eq_some_iff.1 at_i).1
      exact .inr ⟨by omega, wrote⟩
  | @retry e _ _ _ =>
    have at_i : (c.heap.log.take e.mark)[i]? = some record := at_i
    rw [List.getElem?_take] at at_i
    split at at_i
    · exact .inl at_i
    · cases at_i
  | _ => exact .inl at_i

end Alternatives

/-! ## What raises the bar -/

/-- The value is a free variable, and the operation assigns it to an argument that is no older. -/
def refersBack (c : State F) (op : Op F) : Ref F → Bool
  | .var v => (written c op).any fun p => decide (v ≤ p.1)
  | _ => false

/-- **What an operation may store for good without raising the bar.** -/
structure Rule (F : Type u) where
  /-- This term. It counts only for a term in which no variable and no location stands. -/
  exempt : Op F → Ref F → Bool := fun _ _ => true
  /-- A free variable, as an argument that is no older. -/
  older : Bool := false

/-- The operation raises the bar: it stores a value for good that the rule does not let pass. -/
def Rule.raises (rule : Rule F) (c : State F) (op : Op F) : Bool :=
  !(op.stored c).all fun r => (r.fixed && rule.exempt op r) || (rule.older && refersBack c op r)

/-- **What the rule lets pass** has no variable and no location, or it is a free variable that is no
newer than the argument it is assigned to. -/
theorem Rule.low {rule : Rule F} {c : State F} {op : Op F} {r : Ref F}
    (low : rule.raises c op = false) (stored : op.stored c = some r) :
    r.fixed = true ∨ ∃ v w, r = .var v ∧ written c op = some (w, false) ∧ v ≤ w := by
  simp only [Rule.raises, stored, Option.all_some, Bool.not_eq_false', Bool.or_eq_true,
    Bool.and_eq_true] at low
  rcases low with ⟨fixed, _⟩ | ⟨_, back⟩
  · exact .inl fixed
  · cases r with
    | shared | located => cases back
    | var v =>
      cases wrote : written c op with
      | none => rw [refersBack, wrote] at back; cases back
      | some p =>
        obtain ⟨w, undone⟩ := p
        rw [refersBack, wrote] at back
        cases undone with
        | false => exact .inr ⟨v, w, rfl, rfl, of_decide_eq_true back⟩
        | true =>
          obtain ⟨x, stores, _⟩ := stores_of_stored stored
          exact (written_of_stores stores wrote).elim

/-- A term with a variable or a location raises the bar under every rule. -/
theorem Rule.raises_of_term {rule : Rule F} {c : State F} {op : Op F} {r : Ref F}
    (stored : op.stored c = some r) (open_ : r.fixed = false) (term : ∀ v, r ≠ .var v) :
    rule.raises c op = true := by
  by_contra low
  rcases Rule.low (Bool.eq_false_iff.2 low) stored with fixed | ⟨v, _, same, _⟩
  · rw [fixed] at open_; cases open_
  · exact term v same

/-- What raises the bar stores a value for good. -/
theorem Rule.stores_of_raises {rule : Rule F} {c : State F} {op : Op F}
    (raises : rule.raises c op = true) : ∃ x, op.stores = some x := by
  cases stored : op.stored c with
  | none => rw [Rule.raises, stored] at raises; cases raises
  | some r => exact (stores_of_stored stored).imp fun _ => And.left

/-! ## The machine -/

/-- **A machine with one number for all alternatives.** -/
structure Machine (F : Type u) extends State F where
  /-- The frontier at the save of each alternative, newest first. -/
  own : List ℕ := []
  /-- The frontier when the bar was last raised. -/
  bar : ℕ := 0
  /-- What may be stored for good without raising the bar. -/
  rule : Rule F := {}

/-- The bound of the newest alternative: it reads only variables below the higher of its own number
and the bar. Without an alternative it is `none`. -/
def Machine.newest (m : Machine F) (none : ℕ) : ℕ :=
  match m.own with
  | [] => none
  | own :: _ => max own m.bar

/-- The operation raises the bar. -/
def Machine.raises (m : Machine F) (op : Op F) : Bool := m.rule.raises m.toState op

/-- **One operation of the machine.** A save notes the frontier, and a retry sets it back to the
bound of its alternative. A write that a retry undoes gets a record only when its variable lies
below the bound of the newest alternative. And a value that is stored for good may raise the bar to
the frontier (`Rule.raises`). -/
def Machine.step (m : Machine F) (op : Op F) : Machine F :=
  let d := (AssignableArguments.step m.toState op).1
  { d with
    next := match op with
      | .retry => m.newest m.next
      | _ => d.next
    heap := ⟨d.heap.store, match written m.toState op with
      | some (w, true) => if m.newest 0 ≤ w then m.heap.log else d.heap.log
      | _ => d.heap.log⟩
    own := match op with
      | .save => m.next :: m.own
      | .retry => m.own.tail
      | .cut n => m.own.drop n
      | _ => m.own
    bar := if m.raises op then m.next else m.bar
    rule := m.rule }

/-- The machine that a run comes to. -/
def Machine.after (m : Machine F) (ops : List (Op F)) : Machine F := ops.foldl Machine.step m

/-- The outputs of a run. -/
def Machine.outs (m : Machine F) : List (Op F) → List (Out F)
  | [] => []
  | op :: rest => (AssignableArguments.step m.toState op).2 :: (m.step op).outs rest

/-- The numbers are in order, and there is one for each alternative. This holds of every program. -/
structure Machine.Nested (m : Machine F) : Prop where
  length : m.own.length = m.live.length
  own : (m.next :: m.own).Pairwise fun a b => b ≤ a
  bar : m.bar ≤ m.next
  marks : (m.heap.log.length :: m.live.map Choice.mark).Pairwise fun a b => b ≤ a

section Machine

variable {m : Machine F} {op : Op F}

theorem Machine.bar_raised (raises : m.raises op = true) : (m.step op).bar = m.next := by
  show (if m.raises op = true then _ else _) = _
  rw [raises]; rfl

theorem Machine.bar_stays (low : m.raises op = false) : (m.step op).bar = m.bar := by
  show (if m.raises op = true then _ else _) = _
  rw [low]; rfl

/-- The machine makes the state of the model, but for the frontier after a retry and for a record
that it leaves out. -/
theorem Machine.step_toState (m : Machine F) (op : Op F) :
    op ≠ .retry ∧ (m.step op).toState = (AssignableArguments.step m.toState op).1 ∨
    op = .retry ∧ (m.step op).toState =
      {(AssignableArguments.step m.toState op).1 with next := m.newest m.next} ∨
    ∃ w s, m.newest 0 ≤ w ∧ written m.toState op = some (w, true) ∧
      (AssignableArguments.step m.toState op).1 = {m.toState with heap := m.heap.write w s} ∧
      (m.step op).toState =
        {m.toState with heap := ⟨Function.update m.heap.store w s, m.heap.log⟩} := by
  by_cases retry : op = .retry
  · subst retry
    exact .inr (.inl ⟨rfl, rfl⟩)
  · have next : (m.step op).next = (AssignableArguments.step m.toState op).1.next := by
      cases op with
      | retry => exact (retry rfl).elim
      | _ => rfl
    have state : (m.step op).toState = {(AssignableArguments.step m.toState op).1 with
        heap := ⟨(AssignableArguments.step m.toState op).1.heap.store, (m.step op).heap.log⟩} :=
      congrArg (fun next => ({(m.step op).toState with next := next} : State F)) next
    have log : (m.step op).heap.log = match written m.toState op with
      | some (w, true) =>
        if m.newest 0 ≤ w then m.heap.log else (AssignableArguments.step m.toState op).1.heap.log
      | _ => (AssignableArguments.step m.toState op).1.heap.log := rfl
    by_cases left : ∃ w, written m.toState op = some (w, true) ∧ m.newest 0 ≤ w
    · obtain ⟨w, wrote, above⟩ := left
      obtain ⟨s, eq⟩ := (step_effect m.toState op).of_written wrote
      refine .inr (.inr ⟨w, s, above, wrote, eq, ?_⟩)
      simp only [wrote, above, ite_true] at log
      rw [state, log, eq]
      rfl
    · refine .inl ⟨retry, ?_⟩
      have log : (m.step op).heap.log = (AssignableArguments.step m.toState op).1.heap.log := by
        rw [log]
        split
        · next w wrote =>
          exact ite_eq_right fun above => left ⟨w, wrote, above⟩
        · rfl
      rw [state, log]

/-- An alternative that is there after a step was there before, with the same number, or was just
saved. -/
theorem Machine.step_own (m : Machine F) (op : Op F) :
    op = .save ∧ (m.step op).live = m.choice :: m.live ∧ (m.step op).own = m.next :: m.own ∨
    ∃ n, (m.step op).live = m.live.drop n ∧ (m.step op).own = m.own.drop n := by
  have live := (step_effect m.toState op).same_live
  cases op with
  | save => exact .inl ⟨rfl, rfl, rfl⟩
  | retry =>
    refine .inr ⟨1, ?_, List.drop_one.symm⟩
    show (AssignableArguments.step m.toState .retry).1.live = _
    simp only [AssignableArguments.step]
    split
    · next none => rw [none]; rfl
    · next some => rw [some]; rfl
  | cut n => exact .inr ⟨n, rfl, rfl⟩
  | _ => exact .inr ⟨0, live nofun nofun nofun, rfl⟩

/-- The machine stores for good as the model does. -/
theorem Machine.step_of_stores (m : Machine F) {x : ℕ} (stores : op.stores = some x) :
    (m.step op).toState = (AssignableArguments.step m.toState op).1 ∧
      (m.step op).next = m.next := by
  have same : (m.step op).toState = (AssignableArguments.step m.toState op).1 := by
    rcases m.step_toState op with ⟨_, same⟩ | ⟨rfl, _⟩ | ⟨w, s, _, wrote, _⟩
    · exact same
    · cases stores
    · exact (written_of_stores stores wrote).elim
  exact ⟨same, (congrArg State.next same).trans (next_of_stores stores)⟩

namespace Machine.Nested

/-- Each alternative has a number. -/
theorem numbered (nested : m.Nested) {e : Choice F} (live : e ∈ m.live) :
    ∃ p ∈ m.live.zip m.own, p.1 = e :=
  List.mem_map.1 (by rwa [List.map_fst_zip (Nat.le_of_eq nested.length.symm)])

theorem own_le (nested : m.Nested) {n : ℕ} (mem : n ∈ m.own) : n ≤ m.next :=
  (List.pairwise_cons.1 nested.own).1 n mem

theorem bound_le (nested : m.Nested) {n : ℕ} (mem : n ∈ m.own) : max n m.bar ≤ m.next :=
  Nat.max_le.2 ⟨nested.own_le mem, nested.bar⟩

/-- The newest alternative has the highest bound. -/
theorem le_newest (nested : m.Nested) {n : ℕ} (mem : n ∈ m.own) (none : ℕ) :
    max n m.bar ≤ m.newest none := by
  have own := (List.pairwise_cons.1 nested.own).2
  unfold Machine.newest
  split
  · next eq => rw [eq] at mem; cases mem
  · next first rest eq =>
    rw [eq] at mem own
    refine Nat.max_le.2 ⟨Nat.le_trans ?_ (Nat.le_max_left ..), Nat.le_max_right ..⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.1 own).1 n mem

/-- A retry takes the newest alternative, with the frontier at its bound. -/
theorem step_retry (nested : m.Nested) :
    m.step .retry = m ∨ ∃ p ∈ m.live.zip m.own, (m.step .retry).toState =
      {m.retried p.1 (max p.2 m.bar) with live := m.live.tail} := by
  obtain ⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩ := m
  have length := nested.length
  cases live with
  | nil =>
    cases own with
    | nil => exact .inl rfl
    | cons => cases length
  | cons e older =>
    cases own with
    | nil => cases length
    | cons n rest => exact .inr ⟨(e, n), .head _, rfl⟩

theorem step (nested : m.Nested) (op : Op F) : (m.step op).Nested := by
  have ⟨lower, own⟩ := List.pairwise_cons.1 nested.own
  have ⟨inside, marks⟩ := List.pairwise_cons.1 nested.marks
  by_cases retry : op = .retry
  · subst retry
    obtain ⟨⟨next, heap, regs, kept, live, location⟩, numbers, bar, rule⟩ := m
    have length := nested.length
    cases live with
    | nil =>
      cases numbers with
      | nil => exact nested
      | cons => cases length
    | cons e older =>
      cases numbers with
      | nil => cases length
      | cons n rest =>
        have ⟨lower, own⟩ := List.pairwise_cons.1 own
        have ⟨below, marks⟩ := List.pairwise_cons.1 marks
        refine ⟨Nat.succ.inj length, List.pairwise_cons.2 ⟨fun n' mem =>
          Nat.le_trans (lower n' mem) (Nat.le_max_left ..), own⟩, Nat.le_max_right ..,
          List.pairwise_cons.2 ⟨fun k mem => ?_, marks⟩⟩
        show k ≤ (heap.log.take e.mark).length
        rw [List.length_take, Nat.min_eq_left (inside _ (.head _))]
        exact below k mem
  · have next : m.next ≤ (m.step op).next := by
      rcases m.step_toState op with ⟨_, same⟩ | ⟨same, _⟩ | ⟨w, s, _, _, _, same⟩
      · rw [same]; exact (step_effect _ op).next_le
      · exact (retry same).elim
      · rw [same]
    have length : m.heap.log.length ≤ (m.step op).heap.log.length := by
      rcases m.step_toState op with ⟨_, same⟩ | ⟨same, _⟩ | ⟨w, s, _, _, _, same⟩
      · rw [same]; exact (step_effect _ op).length_le retry
      · exact (retry same).elim
      · rw [same]
    have bar : (m.step op).bar ≤ m.next := by
      show (if _ then _ else _) ≤ _
      split
      · exact Nat.le_refl _
      · exact nested.bar
    have bar := Nat.le_trans bar next
    rcases m.step_own op with ⟨_, live', own'⟩ | ⟨n, live', own'⟩
    · refine ⟨?_, ?_, bar, ?_⟩
      · rw [live', own', List.length_cons, List.length_cons, nested.length]
      · rw [own']
        exact List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨next, fun n mem =>
          Nat.le_trans (lower n mem) next⟩, nested.own⟩
      · rw [live', List.map_cons]
        exact List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨length, fun k mem =>
          Nat.le_trans (inside k mem) length⟩, nested.marks⟩
    · refine ⟨?_, ?_, bar, ?_⟩
      · rw [live', own', List.length_drop, List.length_drop, nested.length]
      · rw [own']
        exact List.pairwise_cons.2 ⟨fun k mem =>
          Nat.le_trans (lower k (List.mem_of_mem_drop mem)) next, own.drop⟩
      · rw [live', List.map_drop]
        exact List.pairwise_cons.2 ⟨fun k mem =>
          Nat.le_trans (inside k (List.mem_of_mem_drop mem)) length, marks.drop⟩

/-- **While the bar stays, an alternative finds below its bound what it found**, but for terms in
which no variable and no location stands, or but for one variable that refers to an older one
now. -/
theorem low (nested : m.Nested) (low : m.raises op = false) {p : Choice F × ℕ}
    (mem : p ∈ m.live.zip m.own) : let c := m.retried p.1 (max p.2 m.bar)
    let d := (m.step op).retried p.1 (max p.2 m.bar)
    UpToFixed c d ∨ ∃ v w, op.stored m.toState = some (.var v) ∧ v ≤ w ∧ w < c.next ∧
      d = {c with heap := ⟨Function.update c.heap.store w (some (.var v)), c.heap.log⟩} := by
  intro c d
  obtain ⟨live, own⟩ := List.of_mem_zip (a := p.1) (b := p.2) mem
  have effect := step_effect m.toState op
  by_cases fixed : (op.stored m.toState).all Ref.fixed = true
  · have model := effect.upToFixed fixed nested.marks live (nested.bound_le own)
    refine .inl ?_
    show UpToFixed _ ((m.step op).toState.retried p.1 _)
    rcases m.step_toState op with ⟨_, same⟩ | ⟨_, same⟩ | ⟨w, s, above, _, _, same⟩
    · rw [same]; exact model
    · rw [same]; exact model
    · rw [same]
      refine ⟨rfl, fun v lt => .inl (seen_overwrite_of_ne m.heap s fun eq => ?_), rfl, rfl,
        fun _ => .inl rfl, fun _ mem => .inl mem, fun _ _ => rfl⟩
      exact Nat.not_lt.2 (Nat.le_trans (nested.le_newest own 0) above) (eq ▸ lt)
  obtain ⟨v, w, stored, wrote, le⟩ : ∃ v w, op.stored m.toState = some (.var v) ∧
      written m.toState op = some (w, false) ∧ v ≤ w := by
    cases stored : op.stored m.toState with
    | none => rw [stored] at fixed; exact (fixed rfl).elim
    | some r =>
      rcases Rule.low low stored with is_fixed | ⟨v, w, rfl, wrote, le⟩
      · rw [stored] at fixed; exact (fixed is_fixed).elim
      · exact ⟨v, w, rfl, wrote, le⟩
  obtain ⟨x, stores, value⟩ := stores_of_stored stored
  have state := (m.step_of_stores stores).1
  generalize (AssignableArguments.step m.toState op).1 = d' at effect state
  cases effect with
  | grown unwritten => rw [unwritten] at wrote; cases wrote
  | write wrote' => rw [wrote'] at wrote; cases wrote
  | save same | retry same | cut same | put same => rw [same] at wrote; cases wrote
  | @overwrite w' content wrote' found =>
    obtain rfl : w' = w := congrArg Prod.fst (Option.some.inj (wrote'.symm.trans wrote))
    show UpToFixed c ((m.step op).toState.retried p.1 _) ∨
      ∃ v w, _ ∧ _ ∧ _ ∧ (m.step op).toState.retried p.1 _ = _
    rw [state]
    by_cases recorded : ∃ record ∈ m.heap.log.drop p.1.mark, record.1 = w'
    · exact .inl ⟨rfl,
        fun u _ => .inl (congrFun (seen_overwrite_of_recorded m.heap content recorded) u), rfl, rfl,
        fun _ => .inl rfl, fun _ mem => .inl mem, fun _ _ => rfl⟩
    have update := seen_overwrite_of_unrecorded m.heap content fun record mem eq =>
      recorded ⟨record, mem, eq⟩
    by_cases shows : w' < max p.2 m.bar ∧ content = some (.var v)
    · obtain ⟨lt, rfl⟩ := shows
      exact .inr ⟨v, w', stored, le, lt, congrArg (fun store =>
        ({c with heap := ⟨store, m.heap.log.take p.1.mark⟩} : State F)) update⟩
    · refine .inl ⟨rfl, fun u lt => ?_, rfl, rfl, fun _ => .inl rfl, fun _ mem => .inl mem,
        fun _ _ => rfl⟩
      by_cases here : u = w'
      · subst here
        refine .inr fun r at_u => (shows ⟨lt, ?_⟩).elim
        have at_u := (congrFun update u).symm.trans at_u
        rw [Function.update_self] at at_u
        have same := found r at_u
        rw [stores, Option.bind_some, value] at same
        exact at_u.trans same.symm
      · exact .inl (seen_overwrite_of_ne m.heap content here)

/-- **What holds of each alternative with the frontier at its bound is kept by a step**, if such a
change keeps it, if it holds of the computation, which may be saved, and if it holds with the
frontier where it is, to which the bar may be raised. -/
theorem later (nested : m.Nested) {P : State F → Prop}
    (change : ∀ {c d : State F}, UpToFixed c d → P c → P d)
    (refer : ∀ p ∈ m.live.zip m.own, ∀ v w, op.stored m.toState = some (.var v) → v ≤ w →
      w < max p.2 m.bar → let c := m.retried p.1 (max p.2 m.bar)
      P c → P {c with heap := ⟨Function.update c.heap.store w (some (.var v)), c.heap.log⟩})
    (now : P m.toState) (later : ∀ p ∈ m.live.zip m.own, P (m.retried p.1 (max p.2 m.bar)))
    (raised : ∀ x, op.stores = some x → ∀ p ∈ m.live.zip m.own, p.1 ∈ (m.step op).live →
      P ((m.step op).retried p.1 m.next)) :
    ∀ p ∈ (m.step op).live.zip (m.step op).own,
      P ((m.step op).retried p.1 (max p.2 (m.step op).bar)) := by
  have low : m.raises op = false → ∀ p ∈ m.live.zip m.own,
      P ((m.step op).retried p.1 (max p.2 m.bar)) := fun low p mem => by
    rcases nested.low low mem with same | ⟨v, w, stored, le, lt, eq⟩
    · exact change same (later p mem)
    · rw [eq]
      exact refer p mem v w stored le lt (later p mem)
  intro p mem
  rcases m.step_own op with ⟨rfl, live, own⟩ | ⟨n, live, own⟩
  · rw [live, own, List.zip_cons_cons] at mem
    rcases List.mem_cons.1 mem with rfl | mem
    · show P ((m.step .save).retried m.choice (max m.next m.bar))
      rw [Nat.max_eq_left nested.bar]
      refine change ?_ now
      exact ⟨rfl, fun v _ => .inl (congrFun (seen_length m.heap) v), List.take_length, rfl,
        fun _ => .inl rfl, List.forall_mem_cons.2 ⟨.inr (Nat.le_refl _), fun _ mem => .inl mem⟩,
        fun _ _ => rfl⟩
    · exact low rfl p mem
  · have there : p.1 ∈ (m.step op).live := (List.of_mem_zip (a := p.1) (b := p.2) mem).1
    have mem : p ∈ m.live.zip m.own := by
      rw [live, own, List.zip, ← List.drop_zipWith] at mem
      exact List.mem_of_mem_drop mem
    cases raises : m.raises op with
    | false =>
      rw [Machine.bar_stays raises]
      exact low raises p mem
    | true =>
      rw [Machine.bar_raised raises, Nat.max_eq_right (nested.own_le (List.of_mem_zip mem).2)]
      obtain ⟨x, stores⟩ := Rule.stores_of_raises raises
      exact raised x stores p mem there

theorem after (nested : m.Nested) (ops : List (Op F)) : (m.after ops).Nested := by
  induction ops generalizing m with
  | nil => exact nested
  | cons op ops ih => exact ih (nested.step op)

end Machine.Nested

/-! ### What a failed branch costs -/

theorem Machine.after_append (m : Machine F) (first last : List (Op F)) :
    m.after (first ++ last) = (m.after first).after last := List.foldl_append

/-- **A branch gives all its variables back, unless it raises the bar.** The alternative that is
saved before `ops` stays there and is the newest at the end; then the retry sets the frontier back
to where it was at the save. -/
theorem Machine.next_after_branch (nested : m.Nested) (ops : List (Op F))
    (stays : ∀ first last, ops = first ++ last →
      m.live.length < (m.after (.save :: first)).live.length)
    (newest : (m.after (.save :: ops)).live.length = m.live.length + 1)
    (low : ∀ first op rest, ops = first ++ op :: rest →
      (m.after (.save :: first)).raises op = false) :
    (m.after (.save :: ops ++ [.retry])).next = m.next := by
  have branch : ∀ first last, ops = first ++ last → ∃ newer,
      (m.after (.save :: first)).own = newer ++ m.next :: m.own ∧
        (m.after (.save :: first)).bar = m.bar := by
    intro first
    induction first using List.reverseRecOn with
    | nil => exact fun _ _ => ⟨[], rfl, rfl⟩
    | append_singleton first op ih =>
      intro last split
      have split' : ops = first ++ op :: last := by rw [split, List.append_assoc]; rfl
      obtain ⟨newer, own, bar⟩ := ih (op :: last) split'
      have more := stays (first ++ [op]) last split
      have low := low first op last split'
      have length := (nested.after (.save :: first)).length
      rw [← List.cons_append, Machine.after_append] at more ⊢
      generalize m.after (.save :: first) = d at own bar more low length ⊢
      have more : m.live.length < (d.step op).live.length := more
      have same : (d.step op).bar = m.bar := (Machine.bar_stays low).trans bar
      rcases d.step_own op with ⟨_, _, own'⟩ | ⟨n, live', own'⟩
      · exact ⟨d.next :: newer, own'.trans (congrArg (d.next :: ·) own), same⟩
      · refine ⟨newer.drop n, own'.trans ?_, same⟩
        rw [live', List.length_drop, ← length, own, List.length_append, List.length_cons,
          nested.length] at more
        rw [own, List.drop_append_of_le_length (by omega)]
  obtain ⟨newer, own, bar⟩ := branch ops [] (List.append_nil ops).symm
  have length := (nested.after (.save :: ops)).length
  rw [newest, own, List.length_append, List.length_cons, nested.length] at length
  obtain rfl : newer = [] := List.length_eq_zero_iff.1 (by omega)
  rw [Machine.after_append]
  show (m.after (.save :: ops)).newest _ = _
  simp only [Machine.newest, own, bar, List.nil_append]
  exact Nat.max_eq_left nested.bar

/-! ## In the region -/

/-- **The numbers are bounds**: each alternative can be retried with the frontier at the higher of
its own number and the bar. -/
structure Machine.Bounded (m : Machine F) : Prop extends m.Nested where
  fresh : ∀ p ∈ m.live.zip m.own, Fresh (m.retried p.1 (max p.2 m.bar))

theorem Machine.Bounded.empty {rule : Rule F} :
    Machine.Bounded ({rule := rule} : Machine F) :=
  ⟨⟨rfl, List.pairwise_singleton .., Nat.le_refl _, List.pairwise_singleton ..⟩, nofun⟩

/-- **Each step of the machine is a step of the model and a collection**, when what it stores for
good is settled, and its numbers are bounds again. -/
theorem Machine.Bounded.step (bounded : m.Bounded) (sound : Sound m.toState)
    (settled : StoresSettled m.toState [op]) :
    Collected (AssignableArguments.step m.toState op).1 (m.step op).toState
        (· < (m.step op).next) id Ref.var ∧ (m.step op).Bounded := by
  have sound' : Sound (AssignableArguments.step m.toState op).1 := sound.after settled
  have nested := bounded.toNested.step op
  have later := bounded.later (op := op) UpToFixed.fresh
    (fun p mem v w stored le lt fresh => by
      -- What is settled is free for every alternative if it is free now.
      obtain ⟨x, stores, value⟩ := stores_of_stored stored
      obtain ⟨r, at_x, same⟩ := Option.map_eq_some_iff.1 value
      obtain ⟨⟨l, path⟩, _⟩ := sound.deref (.inl ⟨r, List.mem_of_getElem? at_x, .here⟩)
      rw [show m.toState.deref r = .var v from same] at path
      exact fresh.refer (Nat.lt_of_le_of_lt le lt) ((seen_of_unrecorded m.heap
        (settled [] op [] rfl x stores _ value v .here p.1 (List.of_mem_zip mem).1)).trans
          path.free_end))
    sound.fresh bounded.fresh fun x stores p _ live => by
      obtain ⟨same, next⟩ := m.step_of_stores stores
      rw [← same] at sound'
      exact next ▸ sound'.fresh_retried live
  refine ⟨?_, nested, later⟩
  rcases m.step_toState op with ⟨_, same⟩ | ⟨rfl, _⟩ | ⟨w, s, above, _, step, same⟩
  · rw [same]
    exact collected_self sound' _
  · have now : Fresh (m.step .retry).toState := by
      rcases bounded.step_retry with same | ⟨p, mem, same⟩
      · rw [same]; exact sound.fresh
      · have fresh := bounded.fresh p mem
        rw [same]
        exact ⟨fresh.read, fun e live => fresh.logged e (List.mem_of_mem_tail live)⟩
    refine collected_of_frontier (c' := (m.step .retry).toState) sound' ?_ now.logged
      (fun _ _ _ _ => rfl) rfl rfl rfl rfl _
    refine List.forall_mem_cons.2 ⟨now.read, List.forall_mem_map.2 fun e live v read => ?_⟩
    obtain ⟨p, mem, rfl⟩ := nested.numbered live
    exact Nat.lt_of_lt_of_le ((later p mem).read v read) (nested.bound_le (List.of_mem_zip mem).2)
  · rw [same, step]
    refine collected_of_unread sound (step ▸ sound') (fun e live read => ?_) _
    obtain ⟨p, mem, rfl⟩ := bounded.numbered live
    exact Nat.not_lt.2 (Nat.le_trans (bounded.le_newest (List.of_mem_zip mem).2 0) above)
      ((bounded.fresh p mem).read w read)

/-! ### Collections -/

/-- The machine with the state `c'` instead, and its numbers moved. -/
def Machine.moved (m : Machine F) (c' : State F) (boundary : ℕ → ℕ) : Machine F :=
  {c' with own := m.own.map boundary, bar := boundary m.bar, rule := m.rule}

section Collected

variable {c c' : State F} {stays : ℕ → Prop} {place boundary : ℕ → ℕ} {term : ℕ → Ref F}

/-- After a collection a reader reads only the places of what it read. -/
theorem SameViews.reads_back (views : SameViews c c' stays place term) (sound : Sound c)
    {a a' : State F × ℕ} (mem : (a, a') ∈ (readers c).zip (readers c')) {p : ℕ}
    (read : Reads a'.1 (.var p)) : ∃ v, Reads a.1 (.var v) ∧ stays v ∧ place v = p := by
  have sim := views.sim sound (follow := .none) nofun nofun
  have agrees := views.agrees sound (follow := .none) nofun mem
  have region := agrees.image nofun sim.fits sim.kept
  rw [← readers_kept (List.of_mem_zip mem).2] at region
  cases region.within_of_reads read with
  | var image =>
    obtain ⟨_, no⟩ | ⟨v, read, _, stay, eq⟩ := agrees.of_image image
    · exact no.elim
    · exact ⟨v, read, stay, eq⟩

/-- **After a collection the machine goes on with moved numbers.** Each number moves to one above
the places of all variables below it. The number of the retained variables below it will do
(`CellHeapPacking.rank`). -/
theorem Machine.Bounded.collected (bounded : m.Bounded) (sound : Sound m.toState)
    (views : SameViews m.toState c' stays place term) (mono : Monotone boundary)
    (below : ∀ v b, stays v → v < b → place v < boundary b) (frontier : boundary m.next ≤ c'.next) :
    (m.moved c' boundary).Bounded := by
  have len : m.live.length = c'.live.length := by
    simpa [readers] using views.registers.length_eq
  have marks : (c'.heap.log.length :: c'.live.map Choice.mark).Pairwise fun a b => b ≤ a := by
    simpa only [readers, List.map_cons, List.map_map, Function.comp_def] using
      (List.pairwise_map (f := Prod.snd) (R := fun a b => b ≤ a)).2 views.marks
  obtain ⟨lower, own⟩ := List.pairwise_cons.1 bounded.own
  refine ⟨⟨(List.length_map _).trans (bounded.length.trans len), List.pairwise_cons.2
    ⟨List.forall_mem_map.2 fun n mem => Nat.le_trans (mono (lower n mem)) frontier,
      List.pairwise_map.2 (own.imp fun le => mono le)⟩,
    Nat.le_trans (mono bounded.bar) frontier, marks⟩, fun p mem => ?_⟩
  have mem : p ∈ c'.live.zip (m.own.map boundary) := mem
  obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.1 mem
  have in_live' : i < c'.live.length :=
    Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_of_eq List.length_zip) (Nat.min_le_left _ _))
  have in_live : i < m.live.length := len ▸ in_live'
  have in_own : i < m.own.length := bounded.length ▸ in_live
  have fresh := bounded.fresh (m.live[i], m.own[i]) (List.mem_iff_getElem.2
    ⟨i, by rw [List.length_zip, bounded.length, Nat.min_self]; exact in_live, List.getElem_zip⟩)
  have pairs := zip_readers m.toState c'
  rw [List.getElem_zip, List.getElem_map]
  show Fresh (c'.retried c'.live[i] (max (boundary m.own[i]) (boundary m.bar)))
  rw [← mono.map_max]
  refine ⟨fun p read => ?_, fun e live record above => ?_⟩
  · have reader : ((m.alternative m.live[i], m.live[i].mark), c'.alternative c'.live[i],
        c'.live[i].mark) ∈ (readers m.toState).zip (readers c') := by
      rw [pairs]
      exact .tail _ (List.mem_map.2 ⟨(m.live[i], c'.live[i]), List.mem_iff_getElem.2
        ⟨i, by rw [List.length_zip, len, Nat.min_self]; exact in_live', List.getElem_zip⟩, rfl⟩)
    obtain ⟨v, old, stay, rfl⟩ := views.reads_back sound reader read
    exact below v _ stay (fresh.read v old)
  · obtain ⟨j, in_live₂, rfl⟩ := List.mem_iff_getElem.1 live
    have above : record ∈ (c'.heap.log.take c'.live[i].mark).drop c'.live[j].mark := above
    by_cases order : i < j
    · have no_new := views.no_new_record
      rw [pairs, List.pairwise_cons, List.pairwise_map] at no_new
      have no_new := List.pairwise_iff_getElem.1 no_new.2 i j
        (by rw [List.length_zip, len, Nat.min_self]; exact in_live')
        (by rw [List.length_zip, len, Nat.min_self]; exact in_live₂) order record.1
      simp only [List.getElem_zip] at no_new
      obtain ⟨w, stay, eq, old, above, same⟩ := no_new ⟨record, above, rfl⟩
      rw [← eq]
      exact below w _ stay (same ▸ fresh.logged _ (List.getElem_mem (len ▸ in_live₂)) old above)
    · have le : c'.live[i].mark ≤ c'.live[j].mark := by
        rcases Nat.eq_or_lt_of_le (Nat.not_lt.1 order) with same | lt
        · subst same; exact Nat.le_refl _
        · exact List.pairwise_iff_getElem.1
            (List.pairwise_map.1 (List.pairwise_cons.1 marks).2) j i in_live₂ in_live' lt
      rw [List.drop_eq_nil_of_le (Nat.le_trans (List.length_take_le ..) le)] at above
      cases above

open CellHeapPacking in
/-- **The machine can be collected at any time**: there is a collection (`State.compact`) in which
only those variables stay that some reader reads, on the first places, and the machine goes on with
the number of the retained variables below each of its numbers. -/
theorem Machine.Bounded.exists_compact (bounded : m.Bounded) (sound : Sound m.toState)
    (term : ℕ → Ref F) : ∃ (retained : Finset ℕ) (keeps : ℕ → Bool) (back : ℕ → ℕ),
      let c' := m.compact keeps (rank retained) back retained.card
      Collected m.toState c' (· ∈ retained) (rank retained) term ∧
      (∀ v ∈ retained, ∃ a ∈ readers m.toState, Reads a.1 (.var v)) ∧
      (∀ p < retained.card, ∃ v ∈ retained, rank retained v = p) ∧
      (m.moved c' (rank retained)).Bounded := by
  obtain ⟨retained, keeps, back, collected, read, all, order, _⟩ :=
    AssignableArguments.exists_compact sound term
  exact ⟨retained, keeps, back, collected, read, all, bounded.collected sound collected.toSameViews
    (fun _ _ => rank_mono retained) (fun v b stay => (order v stay b).2) (Finset.card_filter_le ..)⟩

end Collected

theorem Machine.Nested.forgotten (nested : m.Nested) {gone : Gone} {c' : State F}
    (forgotten : Forgotten gone m.toState c') :
    Machine.Nested {c' with own := m.own, bar := m.bar, rule := m.rule} := by
  obtain ⟨c, own, bar, rule⟩ := m
  cases forgotten with | @intro _ live' _ later =>
  have length : live'.length = c.live.length := by simpa using congrArg List.length later.marks
  refine ⟨nested.length.trans length.symm, nested.own, nested.bar, ?_⟩
  show (c.heap.log.length :: live'.map Choice.mark).Pairwise fun a b => b ≤ a
  rw [later.marks]
  exact nested.marks

/-- **A machine may forget registers**: its numbers stay. -/
theorem Machine.Bounded.forgotten (bounded : m.Bounded) {gone : Gone} {c' : State F}
    (forgotten : Forgotten gone m.toState c') :
    Machine.Bounded {c' with own := m.own, bar := m.bar, rule := m.rule} := by
  refine ⟨bounded.toNested.forgotten forgotten, fun p mem => ?_⟩
  obtain ⟨c, own, bar, rule⟩ := m
  cases forgotten with | intro _ later =>
  obtain ⟨p, n⟩ := p
  obtain ⟨e, old, _, _, forgot, rfl⟩ := later.zip own mem
  have fresh := bounded.fresh (e, n) old
  refine ⟨fun v read => fresh.read v (forgot.reads (c := c.retried e _) read), fun e' live => ?_⟩
  obtain ⟨e₀, old, _, _, _, rfl⟩ := later.mem live
  exact fresh.logged e₀ old

/-- **A run of the machine with collections**: with the program `ops` still to run, `m` gives the
outputs `out` and comes to `n` with `rest` still to run. Between two operations the state may forget
registers that the rest of the program never mentions, and it may be collected. -/
inductive Machine.Run : Machine F → List (Op F) → List (Out F) → Machine F → List (Op F) → Prop
  | done {m : Machine F} {rest : List (Op F)} : Run m rest [] m rest
  | next {m n : Machine F} {op : Op F} {ops rest : List (Op F)} {out : List (Out F)} :
      Run (m.step op) ops out n rest →
        Run m (op :: ops) ((AssignableArguments.step m.toState op).2 :: out) n rest
  | forget {m n : Machine F} {c' : State F} {gone : Gone} {ops rest : List (Op F)}
      {out : List (Out F)} : Spares gone ops → Forgotten gone m.toState c' →
      Run {c' with own := m.own, bar := m.bar, rule := m.rule} ops out n rest →
        Run m ops out n rest
  | collect {m n : Machine F} {c' : State F} {stays : ℕ → Prop} {place boundary : ℕ → ℕ}
      {term : ℕ → Ref F} {ops rest : List (Op F)} {out : List (Out F)} :
      Collected m.toState c' stays place term → Monotone boundary →
      (∀ v b, stays v → v < b → place v < boundary b) → boundary m.next ≤ c'.next →
      Run (m.moved c' boundary) ops out n rest → Run m ops out n rest

/-- A run without collections. -/
theorem Machine.Run.of_run (m : Machine F) (ops rest : List (Op F)) :
    Machine.Run m (ops ++ rest) (m.outs ops) (m.after ops) rest := by
  induction ops generalizing m with
  | nil => exact .done
  | cons op ops ih => exact .next (ih _)

theorem Machine.Run.trans {n k : Machine F} {ops rest last : List (Op F)} {out out' : List (Out F)}
    (first : Machine.Run m ops out n rest) (second : Machine.Run n rest out' k last) :
    Machine.Run m ops (out ++ out') k last := by
  induction first with
  | done => exact second
  | next _ ih => exact .next (ih second)
  | forget spares forgotten _ ih => exact .forget spares forgotten (ih second)
  | collect collected mono below frontier _ ih =>
    exact .collect collected mono below frontier (ih second)

/-- **A run of the machine is a run of the model with collections**, when the program stores for
good only what is settled, and its numbers are bounds at the end. -/
theorem Machine.Run.collecting {n : Machine F} {ops rest : List (Op F)} {out : List (Out F)}
    (run : Machine.Run m ops out n rest) :
    m.Bounded → Sound m.toState → StoresSettled m.toState ops →
      Collecting m.toState ops out n.toState rest ∧ n.Bounded := by
  induction run with
  | done => exact fun bounded _ _ => ⟨.done, bounded⟩
  | @next m n op ops _ out _ ih =>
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
    obtain ⟨rest, last⟩ := ih (bounded.collected sound collected.toSameViews mono below frontier)
      (collected.sound_after sound) (collected.settled_after sound settled)
    exact ⟨.collect collected rest, last⟩

/-! ## In every program -/

/-- **What holds of the machine in every program**, whatever it stores for good: the computation,
and each alternative with the frontier at its bound, finds allocated variables only, and locations
as the arguments of located terms. -/
structure Machine.Allocated (m : Machine F) : Prop extends m.Nested where
  now : Located m.toState
  later : ∀ p ∈ m.live.zip m.own, Located (m.retried p.1 (max p.2 m.bar))

theorem Machine.Allocated.step (all : m.Allocated) (op : Op F) : (m.step op).Allocated := by
  have now : Located (m.step op).toState := by
    rcases m.step_toState op with ⟨not_retry, same⟩ | ⟨rfl, _⟩ | ⟨w, s, _, wrote, step, same⟩
    · rw [same]; exact all.now.of_step not_retry
    · rcases all.step_retry with same | ⟨p, mem, same⟩
      · rw [same]; exact all.now
      · rw [same]; exact { all.later p mem with }
    · have located := all.now.of_step (op := op) (by rintro rfl; cases wrote)
      rw [step] at located
      rw [same]
      exact { located with log := all.now.log }
  refine ⟨all.toNested.step op, now, all.toNested.later UpToFixed.located
    (fun p _ v w _ le lt located => located.overwrite w fun r eq =>
      Option.some.inj eq ▸ .var (Nat.lt_of_le_of_lt le lt)) all.now all.later
    fun x stores p mem _ => ?_⟩
  have next := (m.step_of_stores stores).2
  have within := all.bound_le (List.of_mem_zip (a := p.1) (b := p.2) mem).2
  have located : Located ((m.step op).alternative p.1) := now.alternative fun r at_r =>
    Ref.Within.mono ((all.later p mem).regs r at_r)
      (fun v lt => next ▸ Nat.lt_of_lt_of_le lt within) fun v lt location =>
        ((after_location m.toState [op]).2 v (Nat.lt_of_lt_of_le lt within)).trans location
  exact next ▸ located

theorem Machine.Allocated.after (all : m.Allocated) (ops : List (Op F)) :
    (m.after ops).Allocated := by
  induction ops generalizing m with
  | nil => exact all
  | cons op ops ih => exact ih (all.step op)

theorem Machine.Allocated.empty {rule : Rule F} :
    Machine.Allocated ({rule := rule} : Machine F) :=
  ⟨Machine.Bounded.empty.toNested, AllLocated.empty.toLocated, nofun⟩

/-- A record that is left out makes nothing refer to a newer variable. -/
theorem Machine.ordered_step (located : Located m.toState) (ordered : Ordered m.heap)
    (down : NewerToOlder m.toState op) : Ordered (m.step op).heap := by
  have next := ordered.of_step located down
  rcases m.step_toState op with ⟨_, same⟩ | ⟨_, same⟩ | ⟨w, s, _, _, step, same⟩
  · rw [same]; exact next
  · rw [same]; exact next
  · rw [step] at next
    rw [same]
    exact ⟨next.store, ordered.log⟩

theorem Machine.ordered_after (all : m.Allocated) (ordered : Ordered m.heap) (ops : List (Op F))
    (down : ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (m.after first).toState op) : Ordered (m.after ops).heap := by
  induction ops generalizing m with
  | nil => exact ordered
  | cons op ops ih =>
    exact ih (all.step op) (Machine.ordered_step all.now ordered (down [] op ops rfl))
      fun first op' rest split => down (op :: first) op' rest (congrArg (op :: ·) split)

/-! ### What a linked value keeps -/

/-- The bar never falls. -/
theorem Machine.Nested.bar_le (nested : m.Nested) (op : Op F) : m.bar ≤ (m.step op).bar := by
  show m.bar ≤ if _ then _ else _
  split
  · exact nested.bar
  · exact Nat.le_refl _

/-- **What an alternative finds in an allocated variable changes only by a write without a record**:
by one that lasts, or by one to a variable that no alternative reads. -/
theorem Machine.Nested.seen_step (nested : m.Nested) {e : Choice F} (live : e ∈ m.live) {v : ℕ}
    (allocated : v < m.next)
    (recorded : ∀ undone, written m.toState op = some (v, undone) →
      undone = true ∧ v < m.newest 0) :
    seen (m.step op).heap e.mark v = seen m.heap e.mark v := by
  have ⟨inside, marks⟩ := List.pairwise_cons.1 nested.marks
  have model := (step_effect m.toState op).seen_eq allocated
    (inside _ (List.mem_map_of_mem live)) (fun e' older popped => by
      rw [popped] at live marks
      rcases List.mem_cons.1 live with rfl | old
      · exact Nat.le_refl _
      · exact (List.pairwise_cons.1 marks).1 _ (List.mem_map_of_mem old))
    fun wrote => absurd (recorded _ wrote).1 nofun
  rcases m.step_toState op with ⟨_, same⟩ | ⟨_, same⟩ | ⟨w, s, above, wrote, _, same⟩
  · rw [same]; exact model
  · rw [same]; exact model
  · rw [same]
    refine seen_overwrite_of_ne m.heap s fun eq => ?_
    subst eq
    exact Nat.not_lt.2 above (recorded _ wrote).2

/-- **Below the bar every write that does not last has a record.** So an alternative that stays
until its retry finds then what it finds now, unless something was assigned for good. -/
theorem Machine.Nested.store_retried (nested : m.Nested) {e : Choice F} {older : List (Choice F)}
    {v : ℕ} (below : v < m.bar) (ops : List (Op F))
    (stays : ∀ first last, ops = first ++ last → e ∈ (m.after first).live)
    (newest : (m.after ops).live = e :: older)
    (unassigned : ∀ first op last, ops = first ++ op :: last →
      written (m.after first).toState op ≠ some (v, false)) :
    (m.after (ops ++ [.retry])).heap.store v = seen m.heap e.mark v := by
  induction ops generalizing m with
  | nil =>
    show (AssignableArguments.step m.toState .retry).1.heap.store v = _
    simp only [AssignableArguments.step, show m.live = e :: older from newest]
    rfl
  | cons op ops ih =>
    have live : e ∈ m.live := stays [] _ rfl
    refine (ih (nested.step op) (Nat.lt_of_lt_of_le below (nested.bar_le op))
      (fun first last split => stays (op :: first) last (congrArg (op :: ·) split)) newest
      fun first op' last split => unassigned (op :: first) op' last
        (congrArg (op :: ·) split)).trans
      (nested.seen_step live (Nat.lt_of_lt_of_le below nested.bar) fun undone wrote => ?_)
    cases undone with
    | false => exact (unassigned [] op ops rfl wrote).elim
    | true =>
      obtain ⟨p, mem, rfl⟩ := nested.numbered live
      exact ⟨rfl, Nat.lt_of_lt_of_le below
        (Nat.le_trans (Nat.le_max_right ..) (nested.le_newest (List.of_mem_zip mem).2 0))⟩

/-- **After a store that raises the bar, an alternative that stays until its retry finds then what
it finds now**, in every variable that is allocated now, unless something is assigned to it for good
meanwhile. This holds in every program. The machine need not come from the empty state, and its log
may have been collected. -/
theorem raised_keeps (nested : m.Nested) (raises : m.raises op = true) {e : Choice F}
    {older : List (Choice F)} {v : ℕ} (allocated : v < m.next) (ops : List (Op F))
    (stays : ∀ first last, op :: ops = first ++ last → e ∈ (m.after first).live)
    (newest : (m.after (op :: ops)).live = e :: older)
    (unassigned : ∀ first op' last, op :: ops = first ++ op' :: last →
      written (m.after first).toState op' ≠ some (v, false)) :
    (m.after (op :: ops ++ [.retry])).heap.store v = seen m.heap e.mark v := by
  obtain ⟨x, stores⟩ := Rule.stores_of_raises raises
  refine ((nested.step op).store_retried (Machine.bar_raised raises ▸ allocated) ops
    (fun first last split => stays (op :: first) last (congrArg (op :: ·) split)) newest
    fun first op' last split => unassigned (op :: first) op' last
      (congrArg (op :: ·) split)).trans ?_
  refine nested.seen_step (stays [] _ rfl) allocated fun undone wrote => ?_
  cases undone with
  | true => exact (written_of_stores stores wrote).elim
  | false => exact (unassigned [] op ops rfl wrote).elim

/-- **So a variable without a record above the mark keeps its content.** What is bound later has a
record, because the store has raised the bar.

Where nothing was cut, a variable has no record if it lies at or above the bound of the newest
alternative (`machine_unrecorded`): it was made after that alternative, and after the bar was last
raised. After a cut it can have one. It has none if it lay there at each binding
(`Machine.unrecorded_of_newer`). -/
theorem raised_keeps_content (nested : m.Nested) (raises : m.raises op = true) {e : Choice F}
    {older : List (Choice F)} {v : ℕ} (allocated : v < m.next) (ops : List (Op F))
    (stays : ∀ first last, op :: ops = first ++ last → e ∈ (m.after first).live)
    (newest : (m.after (op :: ops)).live = e :: older)
    (unrecorded : ∀ record ∈ m.heap.log.drop e.mark, record.1 ≠ v)
    (unassigned : ∀ first op' last, op :: ops = first ++ op' :: last →
      written (m.after first).toState op' ≠ some (v, false)) :
    (m.after (op :: ops ++ [.retry])).heap.store v = m.heap.store v :=
  (raised_keeps nested raises allocated ops stays newest unassigned).trans
    (seen_of_unrecorded m.heap unrecorded)

/-- A record that is there after a step was there before, or it is the last one, of the variable
that the step wrote, and this variable lies below the bound of the newest alternative. -/
theorem Machine.record_of_step {i : ℕ} {record : (_ : ℕ) × Option (Ref F)}
    (at_i : (m.step op).heap.log[i]? = some record) : m.heap.log[i]? = some record ∨
      m.heap.log.length ≤ i ∧ written m.toState op = some (record.1, true) ∧
        record.1 < m.newest 0 := by
  have at_i : (match written m.toState op with
      | some (w, true) =>
        if m.newest 0 ≤ w then m.heap.log else (AssignableArguments.step m.toState op).1.heap.log
      | _ => (AssignableArguments.step m.toState op).1.heap.log)[i]? = some record := at_i
  have model := (step_effect m.toState op).record (i := i) (record := record)
  split at at_i
  · next w wrote =>
    split at at_i
    · exact .inl at_i
    · next below =>
      refine (model at_i).imp_right fun ⟨last, wrote'⟩ => ⟨Nat.le_of_eq last.symm, wrote', ?_⟩
      obtain rfl : w = record.1 := congrArg Prod.fst (Option.some.inj (wrote.symm.trans wrote'))
      exact Nat.lt_of_not_le below
  · next other =>
    exact (model at_i).imp_right fun ⟨_, wrote⟩ => (other _ wrote).elim

/-- **A variable gets no record if it lies at or above the bound of the newest alternative whenever
the program writes to it.** -/
theorem Machine.unrecorded_of_newer (m : Machine F) {v : ℕ} (ops : List (Op F))
    (newer : ∀ first op last, ops = first ++ op :: last →
      written (m.after first).toState op = some (v, true) → (m.after first).newest 0 ≤ v) :
    ∀ record ∈ (m.after ops).heap.log.drop m.heap.log.length, record.1 ≠ v := by
  induction ops using List.reverseRecOn with
  | nil => simp [Machine.after]
  | append_singleton ops op ih =>
    intro record mem eq
    subst eq
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
    rw [List.getElem?_drop, Machine.after_append] at at_i
    rcases Machine.record_of_step at_i with old | ⟨_, wrote, below⟩
    · refine ih (fun first op' last split => newer first op' (last ++ [op]) ?_) record
        (List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_drop]; exact old⟩) rfl
      rw [split, List.append_assoc]; rfl
    · exact Nat.not_lt.2 (newer ops op [] rfl wrote) below

/-- Each record is there for an alternative that undoes it and has the variable below its bound. -/
def Machine.RecordsServe (m : Machine F) : Prop :=
  ∀ i record, m.heap.log[i]? = some record →
    ∃ p ∈ m.live.zip m.own, p.1.mark ≤ i ∧ record.1 < max p.2 m.bar

/-- This is so where nothing is cut. -/
theorem Machine.Nested.records_serve (nested : m.Nested) (serve : m.RecordsServe)
    (uncut : ∀ n, op ≠ .cut n) : (m.step op).RecordsServe := by
  intro i record at_i
  by_cases retry : op = .retry
  · subst retry
    obtain ⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩ := m
    have length := nested.length
    cases live with
    | nil =>
      cases own with
      | nil => exact serve i record at_i
      | cons => cases length
    | cons e older =>
      cases own with
      | nil => cases length
      | cons n rest =>
        have at_i : (heap.log.take e.mark)[i]? = some record := at_i
        rw [List.getElem?_take] at at_i
        split at at_i
        · next below =>
          obtain ⟨p, mem, le, lt⟩ := serve i record at_i
          rcases List.mem_cons.1 mem with rfl | mem
          · exact (Nat.not_lt.2 le below).elim
          · exact ⟨p, mem, le, lt⟩
        · cases at_i
  · have there : ∀ p ∈ m.live.zip m.own, p ∈ (m.step op).live.zip (m.step op).own := by
      have live := (step_effect m.toState op).same_live
      cases op with
      | save => exact fun p mem => .tail _ mem
      | retry => exact (retry rfl).elim
      | cut n => exact (uncut n rfl).elim
      | _ =>
        exact fun p mem => (congrArg (p ∈ List.zip · m.own) (live nofun nofun nofun)).mpr mem
    have raise (p : Choice F × ℕ) : max p.2 m.bar ≤ max p.2 (m.step op).bar :=
      max_le_max_left _ (nested.bar_le op)
    rcases Machine.record_of_step at_i with old | ⟨last, _, below⟩
    · obtain ⟨p, mem, le, lt⟩ := serve i record old
      exact ⟨p, there p mem, le, Nat.lt_of_lt_of_le lt (raise p)⟩
    · have inside := (List.pairwise_cons.1 nested.marks).1
      have length := nested.length
      cases own : m.own with
      | nil => rw [Machine.newest, own] at below; exact absurd below (Nat.not_lt_zero _)
      | cons n rest =>
        cases live : m.live with
        | nil => rw [own, live] at length; cases length
        | cons e older =>
          rw [Machine.newest, own] at below
          exact ⟨(e, n), there _ (by rw [own, live]; exact .head _),
            Nat.le_trans (inside _ (by rw [live]; exact .head _)) last,
            Nat.lt_of_lt_of_le below (raise (e, n))⟩

end Machine

/-! ## Runs from the empty state

The machine starts with any rule for the bar. -/

section Start

variable {rule : Rule F}

/-- **The machine gives the same outputs for every program in the region**, however often it is
collected on the way, and what the rest of the program never mentions may be garbage then. -/
theorem machine_runs_alike (ops : List (Op F)) (out : List (Out F)) (n : Machine F)
    (settled : StoresSettled {} ops) (run : Machine.Run {rule := rule} ops out n []) :
    out = outs {} ops := by
  have same := collections_run_alike ops [] out n.toState settled
    (run.collecting .empty .empty settled).1
  rwa [outs, List.append_nil] at same

/-- The same for a machine that is never collected. -/
theorem machine_outs (ops : List (Op F)) (settled : StoresSettled {} ops) :
    Machine.outs {rule := rule} ops = outs {} ops := by
  have run := Machine.Run.of_run {rule := rule} ops []
  rw [List.append_nil] at run
  exact machine_runs_alike ops _ _ settled run

theorem Machine.outs_append (m : Machine F) (first last : List (Op F)) :
    m.outs (first ++ last) = m.outs first ++ (m.after first).outs last := by
  induction first generalizing m with
  | nil => rfl
  | cons op rest ih => exact congrArg (_ :: ·) (ih _)

/-- **What a test outside locations said at the save, the machine says again at the retry**, in the
region. -/
theorem machine_saved_tests (before ops tests : List (Op F)) : let c := after {} before
    StoresSettled {} (before ++ (.save :: ops ++ [.retry]) ++ tests) → Stays c ops → Newest c ops →
    AllOutside c tests →
    (Machine.after {rule := rule} (before ++ (.save :: ops ++ [.retry]))).outs tests =
      outs c tests := by
  intro c settled stays newest outside
  have both := machine_outs (rule := rule) _ settled
  rw [Machine.outs_append, outs_append, machine_outs _ settled.left, after_append] at both
  exact (List.append_cancel_left both).trans (saved_tests (AllLocated.empty.after before)
    (Sound.empty.after settled.left.left).leads ops tests stays newest outside)

/-- **In every program the machine reads allocated variables only**, and an alternative reads only
such as are allocated when a retry has set the frontier back to its bound. The arguments that they
can assign are locations. -/
theorem machine_reads_allocated (ops : List (Op F)) :
    let m := Machine.after {rule := rule} ops
    (∀ r, Reads m.toState r → m.Named r) ∧
      ∀ p ∈ m.live.zip m.own, max p.2 m.bar ≤ m.next ∧
        ∀ r, Reads (m.alternative p.1) r → (m.retried p.1 (max p.2 m.bar)).Named r := by
  have all := (Machine.Allocated.empty (rule := rule)).after ops
  exact ⟨fun _ => all.now.of_reads, fun p mem =>
    ⟨all.bound_le (List.of_mem_zip (a := p.1) (b := p.2) mem).2, fun _ => (all.later p mem).of_reads⟩⟩

/-- **Where nothing was cut, no variable at or above the bound of the newest alternative has a
record.** -/
theorem machine_unrecorded (ops : List (Op F)) (uncut : ∀ n, .cut n ∉ ops) {v : ℕ} :
    let m := Machine.after {rule := rule} ops
    m.newest 0 ≤ v → ∀ record ∈ m.heap.log, record.1 ≠ v := by
  intro m newer record mem eq
  have run : ∀ (m : Machine F) (ops : List (Op F)), m.Nested → m.RecordsServe →
      (∀ n, .cut n ∉ ops) → (m.after ops).RecordsServe := by
    intro m ops
    induction ops generalizing m with
    | nil => exact fun _ serve _ => serve
    | cons op ops ih =>
      exact fun nested serve uncut => ih _ (nested.step op)
        (nested.records_serve serve fun n eq => uncut n (eq ▸ .head _))
        fun n mem => uncut n (.tail _ mem)
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
  have nested : m.Nested := Machine.Bounded.empty.toNested.after ops
  obtain ⟨p, mem, _, lt⟩ :=
    run {rule := rule} ops Machine.Bounded.empty.toNested nofun uncut i record at_i
  subst eq
  exact Nat.not_lt.2 (Nat.le_trans (nested.le_newest (List.of_mem_zip mem).2 0) newer) lt

/-- **Following variables ends in the machine**, for the computation and for every alternative, in
every program that binds the newer of two free variables to the older. -/
theorem machine_following_ends (ops : List (Op F))
    (down : ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (Machine.after {rule := rule} first).toState op)
    (a : State F × ℕ) (mem : a ∈ readers (Machine.after {rule := rule} ops).toState)
    (r : Ref F) : ∃ l t, Leads a.1.heap.store r l t :=
  (Machine.ordered_after .empty ⟨nofun, nofun⟩ ops down).reader_leads mem r

end Start

end Mettapedia.Machines.AssignableArguments
