module

public import Mettapedia.Machines.AssignableArguments.ForgottenRegisters

/-!
# The records that a collection must keep, exactly

Take a sound state, and a second one in which every reader finds the same and no record is new
(`SameViews`). No program that stores only settled values for good tells them apart if and only if
the second keeps the records of `KeepsRecords` (`runs_alike_iff`, `collected_runs_alike_iff`).

One direction is `Collected.runs_alike`. For the other one take a record that is lost: the newer of
two readers can assign its variable, and the older one reads it. A program goes back to the newer
reader, gets at the term, assigns the variable for good, goes back to the older reader and looks
(`told_apart`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)

universe u

variable {F : Type u} {c c' d : State F} {r t : Ref F} {x y w : ℕ}

theorem length_outs (c : State F) (ops : List (Op F)) : (outs c ops).length = ops.length := by
  induction ops generalizing c with
  | nil => rfl
  | cons op rest ih => exact congrArg (· + 1) (ih _)

/-! ## Operations that only add registers -/

/-- The operation reads, or builds a constant. -/
def Looks : Op F → Prop
  | .arg _ _ | .get _ | .look _ | .build true _ [] => True
  | _ => False

theorem Looks.stores {op : Op F} (looks : Looks op) : op.stores = none := by
  cases op <;> first | rfl | cases looks

theorem Looks.not_assign {op : Op F} (looks : Looks op) (x i : ℕ) (y : Option ℕ) :
    op ≠ .assign false x i y := by
  rintro rfl
  exact looks

theorem Looks.settled {ops : List (Op F)} (looks : ∀ op ∈ ops, Looks op) (c : State F) :
    StoresSettled c ops := storesSettled_of_none (fun op mem => (looks op mem).stores) c

theorem retry_stores {n : ℕ} {op : Op F} (mem : op ∈ List.replicate n .retry) :
    op.stores = none := by
  rw [List.eq_of_mem_replicate mem]; rfl

theorem Looks.after {ops : List (Op F)} (looks : ∀ op ∈ ops, Looks op) (c : State F) :
    ∃ l, after c ops = {c with regs := c.regs ++ l} := by
  have same : ∀ c : State F, c = {c with regs := c.regs ++ []} := fun c => by
    rw [List.append_nil]
  induction ops generalizing c with
  | nil => exact ⟨[], same c⟩
  | cons op rest ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 looks
    obtain ⟨l, one⟩ : ∃ l, (step c op).1 = {c with regs := c.regs ++ l} := by
      cases op with
      | arg x i =>
        simp only [step]
        repeat' split
        all_goals first | exact ⟨[_], rfl⟩ | exact ⟨[], same c⟩
      | get k =>
        simp only [step]
        split
        · exact ⟨[_], rfl⟩
        · exact ⟨[], same c⟩
      | look x => exact ⟨[], same c⟩
      | build named f args =>
        cases named with
        | true => cases args with
          | nil => exact ⟨[_], rfl⟩
          | cons => exact now.elim
        | false => exact now.elim
      | _ => exact now.elim
    obtain ⟨l', two⟩ := ih later (step c op).1
    refine ⟨l ++ l', ?_⟩
    rw [after_cons, two, one, List.append_assoc]

/-- What `look` answers. -/
def shown : Ref F → Out F
  | .var _ => .free
  | .located f cells => .term f cells.length
  | .shared f args => .term f args.length

theorem look_eq (value : c.value x = some r) : outs c [.look x] = [shown r] := by
  simp only [outs, step, value]
  cases r <;> rfl

/-- A constant is settled. -/
theorem settled_of_constant {f : F} (value : c.value x = some (.located f [])) : Settled c x := by
  intro r value' v reaches
  obtain rfl := Option.some.inj (value.symm.trans value')
  cases reaches with
  | cell mem => cases mem

/-! ## Following a path by looking -/

theorem deref_eq (sound : Sound c) {l : List ℕ} (read : Reads c r)
    (path : Leads c.heap.store r l t) : c.deref r = t :=
  let ⟨⟨_, path'⟩, _⟩ := sound.deref read
  (path'.unique path).2

theorem deref_bound (sound : Sound c) {v : ℕ} (read : Reads c (.var v))
    (found : c.heap.store v = some r) : c.deref (.var v) = c.deref r :=
  let ⟨⟨_, path⟩, _⟩ := sound.deref (read.trans (.bound found .here))
  deref_eq sound read (.bound found path)

theorem deref_deref (sound : Sound c) (read : Reads c r) : c.deref (c.deref r) = c.deref r :=
  let ⟨⟨_, path⟩, last⟩ := sound.deref read
  deref_eq sound last path.ends

/-- One more register that holds what is read already: nothing else is read. -/
theorem sound_push (sound : Sound c) {s : Ref F} (read : Reads c s) : Sound (c.push s) where
  reads a mem v found := by
    rcases List.mem_cons.1 mem with rfl | mem
    · exact sound.reads (c, c.heap.log.length) List.mem_cons_self v ((reads_push read).1 found)
    · exact sound.reads a (List.mem_cons_of_mem _ mem) v found
  logged := sound.logged
  marks :=
    let ⟨newest, older⟩ := List.pairwise_cons.1 sound.marks
    List.pairwise_cons.2 ⟨newest, older⟩

theorem deref_shared (c : State F) (f : F) (args : List (Ref F)) :
    c.deref (.shared f args) = .shared f args := by
  simp only [State.deref]; cases c.next <;> rfl

theorem deref_located (c : State F) (f : F) (cells : List ℕ) :
    c.deref (.located f cells) = .located f cells := by
  simp only [State.deref]; cases c.next <;> rfl

theorem value_push (sound : Sound c) (read : Reads c r) :
    (c.push (c.deref r)).value c.regs.length = some (c.deref r) := by
  have at_end : (c.regs ++ [c.deref r])[c.regs.length]? = some (c.deref r) := by simp
  show ((c.regs ++ [c.deref r])[c.regs.length]?).map c.deref = _
  rw [at_end, Option.map_some, deref_deref sound read]

theorem step_arg_shared {f : F} {args : List (Ref F)} (mem : r ∈ args) :
    ∃ i, ∀ (c : State F) (x : ℕ), c.value x = some (c.deref (.shared f args)) →
      step c (.arg x i) = (c.push (c.deref r), .ok) := by
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
  refine ⟨i, fun c x value => ?_⟩
  rw [deref_shared] at value
  simp only [step, value, at_i]

theorem step_arg_located {f : F} {cells : List ℕ} (mem : w ∈ cells) :
    ∃ i, ∀ (c : State F) (x : ℕ), c.value x = some (c.deref (.located f cells)) →
      step c (.arg x i) = (c.push (c.deref (.var w)), .ok) := by
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
  refine ⟨i, fun c x value => ?_⟩
  rw [deref_located] at value
  simp only [step, value, at_i]

theorem length_push_le (c : State F) (s : Ref F) : c.regs.length ≤ (c.push s).regs.length :=
  Nat.le.intro List.length_append.symm

/-- From a register, a program gets at everything that the register leads to. Besides this register it
mentions only new ones. -/
theorem get_from {σ : ℕ → Option (Ref F)} (reaches : Reaches σ r t) :
    ∀ {c : State F} {x : ℕ}, Sound c → c.heap.store = σ → Reads c r →
      c.value x = some (c.deref r) →
      ∃ ops y, (∀ op ∈ ops, Looks op) ∧ (after c ops).value y = some (c.deref t) ∧
        ∀ z ∈ y :: ops.flatMap Op.mentions, z = x ∨ c.regs.length ≤ z := by
  -- One more argument is read, into the next register.
  have more {c : State F} {x i y : ℕ} {s : Ref F} {ops : List (Op F)}
      (only : ∀ z ∈ y :: ops.flatMap Op.mentions, z = c.regs.length ∨ (c.push s).regs.length ≤ z) :
      ∀ z ∈ y :: (.arg x i :: ops).flatMap Op.mentions, z = x ∨ c.regs.length ≤ z := by
    have new : ∀ z ∈ y :: ops.flatMap Op.mentions, c.regs.length ≤ z := fun z mem =>
      (only z mem).elim (fun eq => Nat.le_of_eq eq.symm) (Nat.le_trans (length_push_le c s))
    refine List.forall_mem_cons.2 ⟨.inr (new y (.head _)), fun z mem => ?_⟩
    rw [List.flatMap_cons] at mem
    exact (List.mem_append.1 mem).imp List.mem_singleton.1 fun mem => new z (.tail _ mem)
  induction reaches with
  | here => exact fun _ _ _ value => ⟨[], _, nofun, value, List.forall_mem_singleton.2 (.inl rfl)⟩
  | @bound v r t found _ ih =>
    intro c x sound store read value
    subst store
    rw [deref_bound sound read found] at value
    exact ih sound rfl (read.trans (.bound found .here)) value
  | @part f args r t mem _ ih =>
    intro c x sound store read value
    have read := read.trans (.part mem .here)
    have last := (sound.deref read).2
    obtain ⟨i, arg⟩ := step_arg_shared (f := f) mem
    obtain ⟨ops, y, looks, found, only⟩ := ih (sound_push sound last) store
      ((reads_push last).2 read) (value_push sound read)
    refine ⟨.arg x i :: ops, y, List.forall_mem_cons.2 ⟨trivial, looks⟩, ?_, more only⟩
    rw [after_cons, arg c x value]
    exact found
  | @cell f cells v t mem _ ih =>
    intro c x sound store read value
    have read := read.trans (.cell mem .here)
    have last := (sound.deref read).2
    obtain ⟨i, arg⟩ := step_arg_located (f := f) mem
    obtain ⟨ops, y, looks, found, only⟩ := ih (sound_push sound last) store
      ((reads_push last).2 read) (value_push sound read)
    refine ⟨.arg x i :: ops, y, List.forall_mem_cons.2 ⟨trivial, looks⟩, ?_, more only⟩
    rw [after_cons, arg c x value]
    exact found

/-- **A program can get at everything that is read.** Of the registers that were there it mentions only
one that leads to it. -/
theorem get_read (sound : Sound c) (read : Reads c r) :
    ∃ ops y, (∀ op ∈ ops, Looks op) ∧ (after c ops).value y = some (c.deref r) ∧
      ∀ z ∈ y :: ops.flatMap Op.mentions, c.regs.length ≤ z ∨
        ∃ s, c.regs[z]? = some s ∧ Reaches c.heap.store s r := by
  rcases read with ⟨s, mem, reaches⟩ | ⟨k, s, found, reaches⟩
  · obtain ⟨x, at_x⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨ops, y, looks, value, only⟩ := get_from reaches sound rfl (.inl ⟨s, mem, .here⟩) (x := x)
      (by rw [State.value, at_x]; rfl)
    exact ⟨ops, y, looks, value, fun z mem =>
      (only z mem).elim (fun eq => .inr ⟨s, eq ▸ at_x, reaches⟩) .inl⟩
  · have read : Reads c s := .inr ⟨k, s, found, .here⟩
    have last := (sound.deref read).2
    obtain ⟨ops, y, looks, value, only⟩ := get_from reaches (sound_push sound last) rfl
      ((reads_push last).2 read) (value_push sound read)
    refine ⟨.get k :: ops, y, List.forall_mem_cons.2 ⟨trivial, looks⟩, ?_, fun z mem => .inl
      ((only z mem).elim (fun eq => Nat.le_of_eq eq.symm) (Nat.le_trans (length_push_le c _)))⟩
    rw [after_cons, show step c (.get k) = (c.push (c.deref s), .ok) by simp only [step, found]]
    exact value

/-- Two states that differ in one variable, to which a register leads. When the contents look
different, a program that only looks tells the states apart. -/
theorem apart_from {σ : ℕ → Option (Ref F)} {content : Option (Ref F)} (reaches : Reaches σ r t)
    (at_w : t = .var w) :
    ∀ {c d : State F} {x : ℕ}, Sound c → Sound d → c.heap.store = σ →
      d.heap.store = Function.update σ w content → c.regs.length = d.regs.length →
      Reads c r → Reads d r → c.value x = some (c.deref r) → d.value x = some (d.deref r) →
      shown (c.deref (.var w)) ≠ shown (d.deref (.var w)) →
      ∃ ops, (∀ op ∈ ops, Looks op) ∧ outs c ops ≠ outs d ops := by
  have look : ∀ {c d : State F} {x : ℕ}, c.value x = some (c.deref (.var w)) →
      d.value x = some (d.deref (.var w)) →
      shown (c.deref (.var w)) ≠ shown (d.deref (.var w)) →
      ∃ ops, (∀ op ∈ ops, Looks op) ∧ outs c ops ≠ outs d ops := by
    intro c d x value value' differ
    refine ⟨[.look x], List.forall_mem_singleton.2 trivial, ?_⟩
    rw [look_eq value, look_eq value']
    exact fun eq => differ (List.cons.inj eq).1
  induction reaches with
  | here =>
    subst at_w
    intro c d x _ _ _ _ _ _ _ value value' differ
    exact look value value' differ
  | @bound v s t found _ ih =>
    intro c d x sound sound' store store' length read read' value value' differ
    by_cases same : v = w
    · subst same
      exact look value value' differ
    · have found : c.heap.store v = some s := by rw [store]; exact found
      have found' : d.heap.store v = some s := by
        rw [store', Function.update_of_ne same, ← store, found]
      rw [deref_bound sound read found] at value
      rw [deref_bound sound' read' found'] at value'
      exact ih at_w sound sound' store store' length (read.trans (.bound found .here))
        (read'.trans (.bound found' .here)) value value' differ
  | @part f args s t mem _ ih =>
    intro c d x sound sound' store store' length read read' value value' differ
    have read := read.trans (.part mem .here)
    have read' := read'.trans (.part mem .here)
    have last := (sound.deref read).2
    have last' := (sound'.deref read').2
    obtain ⟨i, arg⟩ := step_arg_shared (f := f) mem
    obtain ⟨ops, looks, apart⟩ := ih at_w (sound_push sound last) (sound_push sound' last')
      store store' (by simp only [State.push, List.length_append, length]; rfl)
      ((reads_push last).2 read) ((reads_push last').2 read') (value_push sound read)
      (by rw [length]; exact value_push sound' read') differ
    refine ⟨.arg x i :: ops, List.forall_mem_cons.2 ⟨trivial, looks⟩, fun eq => apart ?_⟩
    simp only [outs, arg c x value, arg d x value'] at eq
    exact (List.cons.inj eq).2
  | @cell f cells v t mem _ ih =>
    intro c d x sound sound' store store' length read read' value value' differ
    have read := read.trans (.cell mem .here)
    have read' := read'.trans (.cell mem .here)
    have last := (sound.deref read).2
    have last' := (sound'.deref read').2
    obtain ⟨i, arg⟩ := step_arg_located (f := f) mem
    obtain ⟨ops, looks, apart⟩ := ih at_w (sound_push sound last) (sound_push sound' last')
      store store' (by simp only [State.push, List.length_append, length]; rfl)
      ((reads_push last).2 read) ((reads_push last').2 read') (value_push sound read)
      (by rw [length]; exact value_push sound' read') differ
    refine ⟨.arg x i :: ops, List.forall_mem_cons.2 ⟨trivial, looks⟩, fun eq => apart ?_⟩
    simp only [outs, arg c x value, arg d x value'] at eq
    exact (List.cons.inj eq).2

/-- `c` with another content in one variable. -/
def State.with (c : State F) (w : ℕ) (content : Option (Ref F)) : State F :=
  {c with heap := ⟨Function.update c.heap.store w content, c.heap.log⟩}

theorem apart_read {content : Option (Ref F)} (sound : Sound c)
    (sound' : Sound (State.with c w content)) (read : Reads c (.var w))
    (differ : shown (c.deref (.var w)) ≠ shown ((State.with c w content).deref (.var w))) :
    ∃ ops, (∀ op ∈ ops, Looks op) ∧ outs c ops ≠ outs (State.with c w content) ops := by
  rcases read with ⟨s, mem, reaches⟩ | ⟨k, s, found, reaches⟩
  · obtain ⟨x, at_x⟩ := List.mem_iff_getElem?.1 mem
    refine apart_from reaches rfl sound sound' rfl rfl rfl (.inl ⟨s, mem, .here⟩)
      (.inl ⟨s, mem, .here⟩) (x := x) ?_ ?_ differ
    · rw [State.value, at_x]; rfl
    · rw [State.value, show (State.with c w content).regs[x]? = some s from at_x]; rfl
  · have read : Reads c s := .inr ⟨k, s, found, .here⟩
    have read' : Reads (State.with c w content) s := .inr ⟨k, s, found, .here⟩
    have last := (sound.deref read).2
    have last' := (sound'.deref read').2
    obtain ⟨ops, looks, apart⟩ := apart_from reaches rfl (sound_push sound last)
      (sound_push sound' last') rfl rfl (by simp only [State.push, List.length_append]; rfl)
      ((reads_push last).2 read) ((reads_push last').2 read') (value_push sound read)
      (value_push sound' read') differ
    refine ⟨.get k :: ops, List.forall_mem_cons.2 ⟨trivial, looks⟩, fun eq => apart ?_⟩
    rw [outs, outs, show step c (.get k) = (c.push (c.deref s), .ok) by simp only [step, found],
      show step (State.with c w content) (.get k) = ((State.with c w content).push
        ((State.with c w content).deref s), .ok) by
          simp only [step, show (State.with c w content).kept k = some s from found]] at eq
    exact (List.cons.inj eq).2

/-! ## Going back to a reader -/

/-- `i + 1` retries lead to the `i`-th alternative. -/
theorem after_retries (marks : c.live.Pairwise fun a b => b.mark ≤ a.mark) :
    ∀ {i : ℕ} {e : Choice F}, c.live[i]? = some e →
      after c (List.replicate (i + 1) .retry) =
        {c.alternative e with live := c.live.drop (i + 1)} := by
  intro i
  induction i with
  | zero =>
    intro e at_i
    obtain ⟨_, live⟩ := List.getElem?_eq_some_iff.1 at_i
    refine after_retry (ops := []) c (older := c.live.drop 1) ?_
    show c.live = _
    rw [← live]
    exact List.drop_eq_getElem_cons (i := 0) _
  | succ i ih =>
    intro e at_i
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 at_i
    have lt' : i < c.live.length := Nat.lt_of_succ_lt lt
    have before := ih (List.getElem?_eq_getElem lt')
    have live : (after c (List.replicate (i + 1) .retry)).live =
        c.live[i + 1] :: c.live.drop (i + 1 + 1) := by
      rw [before]
      exact List.drop_eq_getElem_cons lt
    rw [List.replicate_succ', after_retry c live, before]
    show ({c with heap := (c.heap.rollback restore c.live[i].mark).rollback restore
                    c.live[i + 1].mark
                  regs := c.live[i + 1].regs
                  live := c.live.drop (i + 1 + 1)} : State F) = _
    rw [Logged.rollback_rollback _ _
      (List.pairwise_iff_getElem.1 marks i (i + 1) lt' lt (Nat.lt_succ_self i))]
    rfl

/-- So `i` retries lead to the `i`-th reader. -/
theorem after_back (marks : c.live.Pairwise fun a b => b.mark ≤ a.mark) {i : ℕ} {a : State F × ℕ}
    (at_i : (readers c)[i]? = some a) :
    after c (List.replicate i .retry) = {a.1 with live := c.live.drop i} ∧
      a.1 = {c with heap := c.heap.rollback restore a.2, regs := a.1.regs} := by
  cases i with
  | zero =>
    obtain rfl := Option.some.inj at_i
    refine ⟨rfl, ?_⟩
    show c = {c with heap := c.heap.rollback restore c.heap.log.length}
    rw [Logged.rollback_length]
  | succ i =>
    simp only [readers, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at at_i
    obtain ⟨e, at_i, rfl⟩ := at_i
    exact ⟨after_retries marks at_i, rfl⟩

/-- The alternative `e` of `c`, retried when all others are discarded. -/
def alone (c : State F) (e : Choice F) : State F := {c.alternative e with live := []}

/-- Assign the variable `w` for good, go back to an alternative and discard the others. -/
theorem after_overwrite {f : F} {cells : List ℕ} {i k n : ℕ} {e : Choice F}
    (marks : c.live.Pairwise fun a b => b.mark ≤ a.mark)
    (value : c.value x = some (.located f cells)) (at_i : cells[i]? = some w)
    (at_k : c.live[k]? = some e) (enough : c.live.length ≤ n) (z : Option ℕ) :
    after c (.assign false x i z :: (List.replicate (k + 1) .retry ++ [.cut n])) =
      alone (State.with c w (content c w z)) e := by
  have write : (step c (.assign false x i z)).1 = State.with c w (content c w z) := by
    simp only [step, value, at_i]; rfl
  rw [after_cons, write, after_append,
    after_retries (c := State.with c w (content c w z)) marks at_k]
  show ({(State.with c w (content c w z)).alternative e with
    live := (c.live.drop (k + 1)).drop n} : State F) = _
  rw [List.drop_eq_nil_of_le (by rw [List.length_drop]; omega)]
  rfl

theorem alone_of_recorded {e : Choice F} {s : Option (Ref F)}
    (recorded : ∃ record ∈ c.heap.log.drop e.mark, record.1 = w) :
    alone (State.with c w s) e = alone c e := by
  show ({c with heap := ⟨seen ⟨Function.update c.heap.store w s, c.heap.log⟩ e.mark,
    c.heap.log.take e.mark⟩, regs := e.regs, live := []} : State F) = _
  rw [seen_overwrite_of_recorded _ _ recorded]
  rfl

theorem alone_of_unrecorded {e : Choice F} {s : Option (Ref F)}
    (unrecorded : ∀ record ∈ c.heap.log.drop e.mark, record.1 ≠ w) :
    alone (State.with c w s) e = State.with (alone c e) w s := by
  show ({c with heap := ⟨seen ⟨Function.update c.heap.store w s, c.heap.log⟩ e.mark,
    c.heap.log.take e.mark⟩, regs := e.regs, live := []} : State F) = _
  rw [seen_overwrite_of_unrecorded _ _ unrecorded]
  rfl

theorem sound_alone (sound : Sound c) {e : Choice F} (live : e ∈ c.live) : Sound (alone c e) where
  reads a mem v read := by
    cases List.mem_singleton.1 mem
    exact sound.reads _ (alternative_mem live) v read
  logged := nofun
  marks := List.pairwise_singleton ..

theorem live_marks (marks : (readers c).Pairwise fun a b => b.2 ≤ a.2) :
    c.live.Pairwise fun a b => b.mark ≤ a.mark :=
  List.pairwise_map.1 (List.pairwise_cons.1 marks).2

theorem value_push_of_some {s : Ref F} (value : c.value x = some r) :
    (c.push s).value x = some r := by
  obtain ⟨t, at_x, rfl⟩ := Option.map_eq_some_iff.1 value
  show ((c.regs ++ [s])[x]?).map c.deref = _
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 at_x).1, at_x]
  rfl

theorem value_push_constant (c : State F) (f : F) :
    (c.push (.located f [])).value c.regs.length = some (.located f []) := by
  have at_end : (c.regs ++ [Ref.located f []])[c.regs.length]? = some (.located f []) := by simp
  show ((c.regs ++ [Ref.located f []])[c.regs.length]?).map c.deref = _
  rw [at_end, Option.map_some, deref_located]

/-- Go back to the `i`-th reader, get at a term that it reads, and build a constant. -/
theorem get_back (sound : Sound c) {i : ℕ} {a : State F × ℕ} (at_i : (readers c)[i]? = some a)
    {f : F} {cells : List ℕ} (read : Reads a.1 (.located f cells)) :
    ∃ looks x y, (∀ op ∈ looks, Looks op) ∧
      (after c (List.replicate i .retry ++ looks)).value x = some (.located f cells) ∧
      (after c (List.replicate i .retry ++ looks)).value y = some (.located f []) := by
  obtain ⟨ops, x, looks, value, _⟩ := get_read
    (sound.after (storesSettled_of_none (fun _ => retry_stores (n := i)) c))
    (r := .located f cells) (by rw [(after_back (live_marks sound.marks) at_i).1]; exact read)
  refine ⟨ops ++ [.build true f []], x,
    (after (after c (List.replicate i .retry)) ops).regs.length, fun op mem => ?_, ?_⟩
  · rcases List.mem_append.1 mem with mem | mem
    · exact looks op mem
    · rw [List.mem_singleton.1 mem]; exact trivial
  · rw [deref_located] at value
    rw [after_append, after_append]
    exact ⟨value_push_of_some value, value_push_constant _ f⟩

/-! ## A lost record shows -/

/-- **Every record of `KeepsRecords` is needed.** Where the newer of two readers can assign a
variable that the older one reads, and the second state lacks the record between them, a program
tells the two states apart; and all that it stores for good is settled. -/
theorem told_apart {stays : ℕ → Prop} {place : ℕ → ℕ} {term : ℕ → Ref F}
    (views : SameViews c c' stays place term) (sound : Sound c) {i j : ℕ} (lt : i < j)
    {a a' b b' : State F × ℕ} (at_i : ((readers c).zip (readers c'))[i]? = some (a, a'))
    (at_j : ((readers c).zip (readers c'))[j]? = some (b, b'))
    (assigns : Assigns a.1 w) (read : Reads b.1 (.var w)) (recorded : Recorded c.heap.log b.2 a.2 w)
    (lost : ¬ Recorded c'.heap.log b'.2 a'.2 (place w)) :
    ∃ ops, StoresSettled c ops ∧ outs c ops ≠ outs c' ops := by
  have marks := live_marks sound.marks
  have marks' := live_marks views.marks
  have pair := List.mem_of_getElem? at_i
  have moved : (collectedMoves c stays place term).moved w (place w) :=
    ⟨(sound.reads a (List.of_mem_zip pair).1 w assigns.reads).1,
      views.stays_of_assigns sound pair assigns, rfl⟩
  obtain ⟨at_i, at_i'⟩ := List.getElem?_zip_eq_some.1 at_i
  obtain ⟨at_j, at_j'⟩ := List.getElem?_zip_eq_some.1 at_j
  obtain ⟨f, cells, mem, read_term⟩ := assigns
  obtain ⟨n, at_n⟩ := List.mem_iff_getElem?.1 mem
  have le_b : b.2 ≤ a.2 := by
    obtain ⟨lt_i, rfl⟩ := List.getElem?_eq_some_iff.1 at_i
    obtain ⟨lt_j, rfl⟩ := List.getElem?_eq_some_iff.1 at_j
    exact List.pairwise_iff_getElem.1 sound.marks _ _ lt_i lt_j lt
  -- The older reader is a saved alternative.
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  simp only [readers, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff]
    at at_j at_j'
  obtain ⟨e, at_e, rfl⟩ := at_j
  obtain ⟨e', at_e', rfl⟩ := at_j'
  -- Go back to the newer reader and get at the term. Both states still run alike.
  obtain ⟨looks, x, y, all, at_x, at_y⟩ := get_back sound at_i read_term
  have back : ∀ {c : State F} {a : State F × ℕ}, (c.live.Pairwise fun a b => b.mark ≤ a.mark) →
      (readers c)[i]? = some a → ∃ regs, after c (List.replicate i .retry ++ looks) =
        {c with heap := c.heap.rollback restore a.2, regs := regs, live := c.live.drop i} := by
    intro c a marks at_i
    obtain ⟨l, eq⟩ := Looks.after all (after c (List.replicate i .retry))
    obtain ⟨there, same⟩ := after_back marks at_i
    refine ⟨a.1.regs ++ l, ?_⟩
    rw [after_append, eq, there, same]
  obtain ⟨regs₁, eq₁⟩ := back marks at_i
  obtain ⟨regs₁', eq₁'⟩ := back marks' at_i'
  have quiet : ∀ op ∈ List.replicate i .retry ++ looks,
      op.stores = none ∧ ∀ x i y, op ≠ .assign false x i y := by
    intro op mem
    rcases List.mem_append.1 mem with mem | mem
    · rw [List.eq_of_mem_replicate mem]; exact ⟨rfl, nofun⟩
    · exact ⟨(all op mem).stores, (all op mem).not_assign⟩
  have settled₁ : StoresSettled c (List.replicate i .retry ++ looks) :=
    storesSettled_of_none (fun op mem => (quiet op mem).1) c
  obtain ⟨_, m, reads, assigns, saved, grows, sim⟩ :=
    (views.sim sound (follow := .none) nofun nofun).run_same nofun settled₁
      fun _ op mem => (quiet op mem).2
  have sound₁ := sound.after settled₁
  have moved := grows.sub.1 _ _ moved
  obtain ⟨c₁, run₁⟩ : ∃ d, after c (List.replicate i .retry ++ looks) = d := ⟨_, rfl⟩
  obtain ⟨c₁', run₁'⟩ : ∃ d, after c' (List.replicate i .retry ++ looks) = d := ⟨_, rfl⟩
  rw [run₁] at sim sound₁ at_x at_y eq₁
  rw [run₁'] at sim eq₁'
  have heap₁ : c₁.heap = c.heap.rollback restore a.2 := by rw [eq₁]
  have live₁ : c₁.live = c.live.drop i := by rw [eq₁]
  have kept₁ : c₁.kept = c.kept := by rw [eq₁]
  have heap₁' : c₁'.heap = c'.heap.rollback restore a'.2 := by rw [eq₁']
  have live₁' : c₁'.live = c'.live.drop i := by rw [eq₁']
  -- The second state has the term and the constant in the same registers.
  have found_x := sim.value sound₁.leads.registers x
  have found_y := sim.value sound₁.leads.registers y
  rw [at_x] at found_x
  rw [at_y] at found_y
  generalize at_x' : c₁'.value x = s at found_x
  generalize at_y' : c₁'.value y = s at found_y
  cases found_x with
  | plain bare => exact bare.elim
  | @located _ _ places len_x moved_x _ =>
  cases found_y with
  | plain bare => exact bare.elim
  | @located _ _ no_places len_y _ _ =>
  obtain rfl : no_places = [] := List.eq_nil_of_length_eq_zero len_y.symm
  have at_n' : places[n]? = some (place w) := by
    have there := List.getElem?_eq_getElem (l := places)
      (len_x ▸ (List.getElem?_eq_some_iff.1 at_n).1)
    rw [there, sim.fits.one_place moved (moved_x n w _ at_n there)]
  -- The alternative in both, with the record in the first only.
  have at_k : c₁.live[k]? = some e := by rw [live₁, List.getElem?_drop]; exact at_e
  have at_k' : c₁'.live[k]? = some e' := by rw [live₁', List.getElem?_drop]; exact at_e'
  obtain ⟨b, mem_b, rfl, rfl⟩ : ∃ b ∈ saved, b.old = e ∧ b.new = e' := by
    have one := at_k
    have two := at_k'
    rw [sim.live, List.getElem?_map] at one
    rw [sim.live', List.getElem?_map] at two
    obtain ⟨b, at_b, old⟩ := Option.map_eq_some_iff.1 one
    rw [at_b] at two
    exact ⟨b, List.mem_of_getElem? at_b, old, Option.some.inj two⟩
  have recorded₁ : ∃ record ∈ c₁.heap.log.drop b.old.mark, record.1 = w := by
    rw [heap₁]; exact recorded
  have lost₁ : ∀ record ∈ c₁'.heap.log.drop b.new.mark, record.1 ≠ place w := by
    rw [heap₁']; exact fun record mem eq => lost ⟨record, mem, eq⟩
  have sound₂ := sound_alone sound₁ (List.mem_of_getElem? at_k)
  have read₂ : Reads (alone c₁ b.old) (.var w) := by
    have store : (alone c₁ b.old).heap.store = (c.heap.rollback restore b.old.mark).store := by
      show (c₁.heap.rollback restore b.old.mark).store = _
      rw [heap₁, Logged.rollback_rollback _ _ le_b]
    rcases read with ⟨r, mem, reaches⟩ | ⟨k, r, found, reaches⟩
    · exact .inl ⟨r, mem, by rw [store]; exact reaches⟩
    · exact .inr ⟨k, r, by show c₁.kept k = some r; rw [kept₁]; exact found,
        by rw [store]; exact reaches⟩
  -- A content that looks different from what the older reader finds.
  obtain ⟨z, s, stored, stored', from_y, simple, differ⟩ : ∃ z s, content c₁ w z = s ∧
      content c₁' (place w) z = s ∧ (∀ x', z = some x' → x' = y) ∧
      (s = none ∨ s = some (.located f [])) ∧
      shown ((alone c₁ b.old).deref (.var w)) ≠ (s.map shown).getD .free := by
    cases (alone c₁ b.old).deref (.var w) with
    | var u =>
      exact ⟨some y, some (.located f []), by simp [content, at_y], by simp [content, at_y'],
        fun _ eq => (Option.some.inj eq).symm, .inr rfl, nofun⟩
    | shared g args => exact ⟨none, none, rfl, rfl, nofun, .inl rfl, nofun⟩
    | located g cells => exact ⟨none, none, rfl, rfl, nofun, .inl rfl, nofun⟩
  -- The second state runs like the first with that content, for the older reader.
  have sim' : Sim m (fun _ _ => False) .none (State.with (alone c₁ b.old) w s)
      (State.with (alone c₁' b.new) (place w) s) b.reads b.assigns [] :=
    { live := rfl
      live' := rfl
      fits := sim.fits
      kept := sim.kept
      now := by
        refine (sim.later b mem_b).update sim.fits moved (fun t eq => ?_) (fun _ t eq => ?_) ?_
        · rcases simple with rfl | rfl
          · cases eq
          · cases eq; exact .located nofun
        · rcases simple with rfl | rfl
          · cases eq
          · cases eq; exact ⟨.located, nofun⟩
        · rcases simple with rfl | rfl
          · exact .none
          · exact .some (.located rfl nofun)
      later := nofun
      newest := nofun
      older := .nil
      logged := nofun }
  have differ : shown ((alone c₁ b.old).deref (.var w)) ≠
      shown ((State.with (alone c₁ b.old) w s).deref (.var w)) := by
    have here : (State.with (alone c₁ b.old) w s).heap.store w = s := Function.update_self ..
    have some_step : 1 ≤ (State.with (alone c₁ b.old) w s).next :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le w) (sim.fits.moved_lt moved))
    rcases simple with rfl | rfl
    · have ends := (Leads.free here).chase_eq
        (Nat.zero_le (State.with (alone c₁ b.old) w none).next)
      exact fun eq => differ (eq.trans (congrArg shown ends))
    · have ends := (Leads.bound here .located).chase_eq some_step
      exact fun eq => differ (eq.trans (congrArg shown ends))
  obtain ⟨last, looks_last, apart⟩ := apart_read sound₂ (sim'.sound nofun) read₂ differ
  have alike : outs (State.with (alone c₁ b.old) w s) last =
      outs (State.with (alone c₁' b.new) (place w) s) last :=
    (sim'.run_same nofun (Looks.settled looks_last _)
      fun _ op mem => (looks_last op mem).not_assign).1
  -- The program: assign it, go back to the older reader, and look.
  have run₂ : after c₁ (.assign false x n z ::
      (List.replicate (k + 1) .retry ++ [.cut (c.live.length + c'.live.length)])) =
      alone c₁ b.old := by
    rw [after_overwrite (live_marks sound₁.marks) at_x at_n at_k
      (by rw [live₁, List.length_drop]; omega) z, stored, alone_of_recorded recorded₁]
  have run₂' : after c₁' (.assign false x n z ::
      (List.replicate (k + 1) .retry ++ [.cut (c.live.length + c'.live.length)])) =
      State.with (alone c₁' b.new) (place w) s := by
    rw [after_overwrite (by rw [live₁']; exact marks'.drop) at_x' at_n' at_k'
      (by rw [live₁', List.length_drop]; omega) z, stored', alone_of_unrecorded lost₁]
  refine ⟨(List.replicate i .retry ++ looks) ++ (.assign false x n z ::
    (List.replicate (k + 1) .retry ++ [.cut (c.live.length + c'.live.length)])) ++ last,
    (settled₁.append ?_).append (Looks.settled looks_last _), fun eq => apart ?_⟩
  · rw [run₁]
    refine StoresSettled.append (first := [_])
      (last := List.replicate (k + 1) .retry ++ [.cut (c.live.length + c'.live.length)])
      (fun first op rest split x' stores => ?_) (storesSettled_of_none (fun op mem => ?_) _)
    · cases first with
      | cons => simp at split
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj split
        obtain rfl := from_y x' stores
        exact settled_of_constant at_y
    · rcases List.mem_append.1 mem with mem | mem
      · exact retry_stores mem
      · rw [List.mem_singleton.1 mem]; rfl
  · rw [outs_append c (_ ++ _) last, outs_append c' (_ ++ _) last] at eq
    have eq := List.append_inj_right' eq (by rw [length_outs, length_outs])
    rw [after_append, run₁, run₂, after_append, run₁', run₂'] at eq
    exact eq.trans alike.symm

/-- **The records that a collection must keep, exactly.** Take a sound state, and a second one in
which each reader finds the same and no record is new. No program that stores for good only what is
settled sees a difference if and only if the second state keeps the records of `KeepsRecords`. -/
theorem runs_alike_iff {stays : ℕ → Prop} {place : ℕ → ℕ} {term : ℕ → Ref F}
    (views : SameViews c c' stays place term) (sound : Sound c) :
    (∀ ops, StoresSettled c ops → outs c ops = outs c' ops) ↔ KeepsRecords c c' place := by
  refine ⟨fun alike => List.pairwise_iff_getElem.2 fun i j lt_i lt_j lt w assigns read recorded =>
    ?_, fun records => Collected.runs_alike ⟨views, records⟩ sound⟩
  refine Classical.byContradiction fun lost => ?_
  obtain ⟨ops, settled, apart⟩ := told_apart views sound lt (List.getElem?_eq_getElem lt_i)
    (List.getElem?_eq_getElem lt_j) assigns read recorded lost
  exact apart (alike ops settled)

/-- The same for the states that programs make. -/
theorem collected_runs_alike_iff (before : List (Op F)) (c' : State F) (stays : ℕ → Prop)
    (place : ℕ → ℕ) (term : ℕ → Ref F) (settled : StoresSettled {} before)
    (views : SameViews (after {} before) c' stays place term) :
    (∀ ops, StoresSettled {} (before ++ ops) → outs (after {} before) ops = outs c' ops) ↔
      KeepsRecords (after {} before) c' place := by
  rw [← runs_alike_iff views (Sound.empty.after settled)]
  exact ⟨fun alike ops later => alike ops (settled.append later),
    fun alike ops all => alike ops all.right⟩

end Mettapedia.Machines.AssignableArguments
