module

public import Mettapedia.Machines.AssignableArguments.LostRecords

/-!
# When a waiting goal may go

A goal can wait for variables. It runs when one of them gets a content, and until then nothing leads
to its terms but the wait. Here they stand in registers of their own, and a program comes back to
such a register only after it has written into a variable for which the goal waits
(`Layered.Awaits`). Each reader has its goals: a retry sets variables free, and then those goals wait
again that waited when the alternative was made. A collector that starts from all registers keeps
every goal for as long as its reader is there.

* `Late.Run.forget_goals`: **a goal may go when its reader can get at no variable for which it
  waits**, for then nobody ever wakes it. This is asked for all goals that go at once, and in the
  machine without them. So their own terms do not count, and two goals that wait for each other's
  variables go together. A goal that stays counts as any register does: its terms may lead to a
  variable for which another one waits.
* `Late.Noted.goal_wakes`: **a goal has to stay when a program can have such a variable**
  (`Layered.Has`). Some program leaves all waiting goals alone, binds the variable, and looks at the
  goal then.
* `Late.Noted.goals_may_go_iff`: **the two are one where the readers find values**
  (`Layered.Values`), so that no register and no content is a variable that is bound.

If the computation has bound a variable and a retry will set it free, then its own goal is awake, but
the goal of the alternative still waits. So the same is asked for the alternative, and what counts is
the content that it will find.

In general the two do not quite meet. The first keeps a goal when a register of the computation holds
its variable, and this is bound now and will be free for the alternative. `Layered.InReach` says that
the alternative can get at it. But a program that stores such a register stores the value, and not
the variable. That the goal may go then is not proved here. The second can miss a goal when a program
cuts an alternative before it links a term. Then an older one finds a variable of this term still
bound, which it would have found free after the retries. It gets at more than `Layered.Has` says, and
may wake the goal (`Controls.cut_wakes`).

A program that asks for the goals that are left, without waking them, reads their registers. It does
not leave them alone, and for it they are registers like any others.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F : Type u}

/-! ## Goals that wait -/

/-- **Which register belongs to a goal that waits for which variable**: for the computation, and for
each alternative, newest first. A goal may have many registers, and wait for many variables. -/
abbrev Waiting : Type := (ℕ → ℕ → Prop) × List (ℕ → ℕ → Prop)

/-- The registers of the goals. -/
def Waiting.gone (waiting : Waiting) : Gone :=
  waiting.map (fun waits x => ∃ v, waits x v) (List.map fun waits x => ∃ v, waits x v)

/-- The register `x` belongs to a goal of the reader number `j` that waits for `v`. -/
def Waiting.Waits (waiting : Waiting) (j x v : ℕ) : Prop :=
  ∃ waits, ofReader waiting j = some waits ∧ waits x v

/-- **What is written wakes the goals that wait for it.** Those of the alternatives wait on. -/
def Waiting.woken (waiting : Waiting) : Option (ℕ × Bool) → Waiting
  | some (w, _) => (fun x v => waiting.1 x v ∧ ¬ waiting.1 x w, waiting.2)
  | none => waiting

/-- **The program comes back to a goal only when it has been woken.** Until then it mentions none of
its registers. -/
def Layered.Awaits (l : Layered F) (waiting : Waiting) : List (Op F) → Prop
  | [] => True
  | op :: rest => (∀ x ∈ op.mentions, ¬ waiting.gone.1 x) ∧
      (l.step op).Awaits (op.along (waiting.woken (written l.state op))) rest

section Goals

variable {waiting : Waiting} {l l' : Layered F} {m : Late F} {ops first rest : List (Op F)}
  {i j k u v x : ℕ} {s t : Ref F}

theorem Op.along_gone (op : Op F) (waiting : Waiting) :
    op.along waiting.gone = Waiting.gone (op.along waiting) := by
  obtain ⟨now, later⟩ := waiting
  cases op with
  | retry => cases later <;> rfl
  | cut n => exact congrArg (Prod.mk _) List.map_drop.symm
  | _ => rfl

theorem ofReader_gone {waits : ℕ → ℕ → Prop} (at_j : ofReader waiting j = some waits) :
    ofReader waiting.gone j = some fun x => ∃ v, waits x v :=
  (List.getElem?_map (f := fun (waits : ℕ → ℕ → Prop) x => ∃ v, waits x v)
    (l := waiting.1 :: waiting.2)).trans (congrArg _ at_j)

/-! ## When nobody can wake it -/

/-- **No goal is ever woken**, if no reader can get at a variable for which one of its goals waits.
The machine `l` has the goals, and `m` is the same machine without them. -/
theorem Late.Noted.spares_goals (noted : m.Noted) (allocated : m.layered.Allocated)
    (without : l.Forgotten waiting.gone m.layered)
    (apart : ∀ j x v, waiting.Waits j x v →
      v < (m.layered.reader j).next ∧ ¬ m.layered.InReach j v)
    (awaits : l.Awaits waiting ops) : Spares waiting.gone ops := by
  induction ops generalizing l m waiting with
  | nil => trivial
  | cons op rest ih =>
    obtain ⟨used, awaits⟩ := awaits
    have asleep : waiting.woken (written l.state op) = waiting := by
      cases wrote : written l.state op with
      | none => rfl
      | some write =>
        have got := (allocated.speaks.of_written ((without.written_eq used).trans wrote)).1
        exact Prod.ext (funext₂ fun x v => propext (and_iff_left fun waits =>
          (apart 0 x write.1 ⟨_, rfl, waits⟩).2 got)) rfl
    rw [asleep] at awaits
    have step := (Late.layered_step noted op).2
    have next := (without.of_step op used).2
    rw [op.along_gone] at next
    refine ⟨used, (op.along_gone waiting).symm ▸ ih (noted.step op)
      (noted.allocated_step allocated op) (step ▸ next) ?_ awaits⟩
    rintro j x v ⟨waits, at_j, waited⟩
    have inside' := next.inside (ofReader_gone at_j)
    rw [← step]
    by_cases controls : op.Controls
    · obtain ⟨was, same, _, table, _⟩ := noted.inOrder.control controls
      have length := (List.length_map _).symm.trans without.length
      obtain ⟨lt, out⟩ :=
        apart (was j) x v ⟨waits, (table _ waiting length j).symm.trans at_j, waited⟩
      exact ⟨lt.trans_le (same.next j inside'),
        fun got => out (same.reach noted.inOrder allocated got)⟩
    · rw [op.along_free controls] at at_j
      obtain ⟨lt, out⟩ := apart j x v ⟨waits, at_j, waited⟩
      have inside := inside'.trans_eq (m.layered.length_free controls)
      refine ⟨?_, fun got => ?_⟩
      · cases j with
        | zero =>
          rw [Layered.reader, View.reader_zero] at lt ⊢
          rw [(m.layered.step_of_free controls).2]
          exact lt.trans_le (step_effect m.layered.state op).next_le
        | succ j =>
          obtain ⟨_, _, next, next', _⟩ := m.layered.reader_free controls inside
          rw [next] at lt
          rw [next']
          refine lt.trans_le (max_le_max_left _ ?_)
          split
          · exact noted.inOrder.bar
          · exact Nat.le_refl _
      · obtain ⟨_, ⟨i, le, got⟩ | le⟩ := allocated.reach_free noted.inOrder controls got
        · exact out (noted.inOrder.older got le inside lt)
        · exact Nat.not_lt.2 le (lt.trans_le ((noted.inOrder.next_le (Nat.zero_le j) inside).trans_eq
            (congrArg View.next (View.reader_zero ..))))

/-- **A goal may go when its reader can get at no variable for which it waits.** Put terms in which no
variable stands into the registers of some goals, for the computation and for each alternative. If
in the machine that is left no reader can get at a variable for which one of its goals waited, then
the machine goes on with this. It gives the outputs that it would have given, to each program that
comes back to a goal only when it has been woken. -/
theorem Late.Run.forget_goals {n : Late F} {c' : State F} {out : List (Out F)} (noted : m.Noted)
    (without : AssignableArguments.Forgotten waiting.gone m.toState c')
    (allocated : (Late.layered {m with toState := c'}).Allocated)
    (apart : ∀ j x v, waiting.Waits j x v →
      v < ((Late.layered {m with toState := c'}).reader j).next ∧
        ¬ (Late.layered {m with toState := c'}).InReach j v)
    (awaits : m.layered.Awaits waiting ops)
    (run : Late.Run {m with toState := c'} ops out n rest) : m.Run ops out n rest :=
  .forget (Late.Noted.spares_goals (noted.forgotten without) allocated
    (noted.layered_forgotten without) apart awaits) without run

/-! ## When a program can wake it -/

/-- A program that writes into no variable wakes nobody. -/
theorem Layered.awaits_append (quiet : ∀ op ∈ first, ∀ c, written c op = none) :
    l.Awaits waiting (first ++ rest) ↔
      Spares waiting.gone first ∧ (l.after first).Awaits (along first waiting) rest := by
  induction first generalizing l waiting with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | cons op first ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 quiet
    have next := ih (l := l.step op) (waiting := op.along waiting) later
    rw [← op.along_gone] at next
    show _ ∧ (l.step op).Awaits (op.along (waiting.woken (written l.state op))) _ ↔ _
    rw [now]
    exact (and_congr_right fun _ => next).trans and_assoc.symm

/-- Each machine finds the same as itself. -/
theorem Late.Noted.sameFound_self (noted : m.Noted) (ends : m.layered.ReadersEnd j) :
    m.SameFound m j id := by
  have move_id : (Ref.move id : Ref F → Ref F) = id := funext Ref.move_id
  refine ⟨noted, rfl, fun _ _ _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ => ?_, fun _ _ => ?_,
    fun _ => ?_, ends⟩
  · rw [move_id, Option.map_id]; rfl
  · rw [move_id, List.map_id]
  · rw [move_id, Option.map_id]; rfl

/-- **A goal has to stay when a program can have a variable for which it waits.** The machine `m` is
`l` without some goals, and in it a program can have a free variable at the reader number `j`. If a
goal of this reader waits for the variable, then some program leaves all waiting goals alone, wakes
the goal, and looks at one of its registers. -/
theorem Late.Noted.goal_wakes [Nonempty F] (noted : m.Noted) (allocated : m.layered.Allocated)
    (without : l.Forgotten waiting.gone m.layered) (cleared : m.layered.Cleared waiting.gone)
    (ends : m.layered.ReadersEnd j) (has : m.layered.Has i j (.var v))
    (waited : waiting.Waits j x v) :
    ∃ ops, l.Awaits waiting (ops ++ [.look x]) ∧ ¬ Spares waiting.gone (ops ++ [.look x]) := by
  obtain ⟨f⟩ := ‹Nonempty F›
  obtain ⟨waits, at_j, waited⟩ := waited
  have at_gone := ofReader_gone at_j
  have inside := without.inside at_gone
  have live : j ≤ m.live.length := inside.trans_eq (length_layersOf noted.length)
  -- The program goes back to the reader, and gets at the variable there.
  obtain ⟨p, both, read⟩ :=
    (noted.sameFound_self ends).brings noted allocated live has (Nat.le_refl j) rfl
  obtain ⟨sound, _⟩ := noted.went_back allocated live ends both.first both.known
  obtain ⟨looks, y, all, value, only⟩ := get_read sound read
  have whole : Leads (m.layered.after p).store (.var v) [] (.var v) :=
    both.first.store ▸ has.whole.2
  rw [show (m.layered.after p).state.deref (.var v) = .var v from
    whole.chase_eq (Nat.zero_le _)] at value
  have open_ : ∀ z ∈ y :: looks.flatMap Op.mentions, (m.layered.reader j).regs.length ≤ z ∨
      ∃ r, (m.layered.reader j).regs[z]? = some r ∧ r.fixed = false := fun z mem =>
    (only z mem).imp (congrArg List.length both.first.regs).ge.trans fun ⟨r, at_z, reaches⟩ =>
      ⟨r, both.first.regs ▸ at_z, Bool.eq_false_iff.2 reaches.not_fixed⟩
  -- Then it builds a constant.
  have all' : ∀ op ∈ looks ++ [.build true f []], Looks op :=
    List.forall_mem_append.2 ⟨all, List.forall_mem_singleton.2 trivial⟩
  have goes := both.goes.append inside (fun op mem => (all' op mem).free)
    (fun op mem => .look (all' op mem)) fun z mem => by
      rw [List.flatMap_append] at mem
      exact open_ z ((List.mem_append.1 mem).elim (.tail _) nofun)
  let c := AssignableArguments.after (m.layered.after p).state looks
  have wrote : written (m.layered.after (p ++ (looks ++ [.build true f []]))).state
      (.bind y c.regs.length) = some (v, true) := by
    have same : (m.layered.after (p ++ (looks ++ [.build true f []]))).toView =
        (c.push (.located f [])).view := by
      rw [Layered.after_append, Layered.after_looks all', AssignableArguments.after_append]
      rfl
    have value' : ∀ r z, (c.push (.located f [])).value z = some r →
        (m.layered.after (p ++ (looks ++ [.build true f []]))).state.value z = some r :=
      fun r z value => (congrArg (fun d : View F => d.state.value z) same).trans value
    simp only [written, value' _ _ (value_push_of_some value), value' _ _ (value_push_constant c f)]
  -- It binds the variable to the constant, and so the goal is awake.
  have same := (without.after (goes.spares _ cleared)).2
  rw [goes.along at_gone] at same
  have used : ∀ z ∈ [y, c.regs.length], ¬ ∃ v, waits z v := by
    refine List.forall_mem_cons.2 ⟨cleared.spared at_gone (open_ y (.head _)),
      List.forall_mem_singleton.2 (cleared.spared at_gone (.inl ?_))⟩
    obtain ⟨regs, looked⟩ := Looks.after all (m.layered.after p).state
    show _ ≤ (AssignableArguments.after (m.layered.after p).state looks).regs.length
    rw [looked, ← both.first.regs]
    exact Nat.le.intro List.length_append.symm
  have woken := (same.written_eq (op := .bind y c.regs.length) used).symm.trans wrote
  refine ⟨(p ++ (looks ++ [.build true f []])) ++ [.bind y c.regs.length], ?_, fun spares => ?_⟩
  · rw [List.append_assoc]
    refine (l.awaits_append fun op mem => (goes.quiet op mem).unwritten).2
      ⟨goes.spares _ cleared, ?_⟩
    rw [goes.along at_j]
    refine ⟨used, ?_⟩
    rw [woken]
    exact ⟨List.forall_mem_singleton.2 fun ⟨_, _, asleep⟩ => asleep waited, trivial⟩
  · rw [List.append_assoc, spares_append, goes.along at_gone] at spares
    exact spares.2.2.1 x (.head _) ⟨v, waited⟩

/-! ## Where the readers find values -/

/-- **No register and no content is a variable that is bound**, for any reader and as far as it can
get at them. A global variable may hold one, for each reader finds it there by itself. -/
structure Layered.Values (l : Layered F) : Prop where
  regs : ∀ j ≤ l.layers.length, ∀ r ∈ (l.reader j).regs, Leads (l.reader j).store r [] r
  store : ∀ j v r, l.InReach j v → (l.reader j).store v = some r → Leads (l.reader j).store r [] r

/-- What stands in a term is found in it with all contents. -/
theorem Reaches.of_none {σ : ℕ → Option (Ref F)} (stands : Reaches (fun _ => none) s t) :
    Reaches σ s t := by
  induction stands with
  | here => exact .here
  | bound no => cases no
  | part mem _ ih => exact .part mem ih
  | cell mem _ ih => exact .cell mem ih

/-- On the way from something that a program can have, each variable stands in something that it can
have. -/
theorem Layered.Values.walk (values : l.Values) (inside : j ≤ l.layers.length)
    (path : Reaches (l.reader j).store t (.var u)) (within : t.Within (l.InReach j) (l.InReach j))
    (has : l.Has i k s) (le : k ≤ j) (stands : Reaches (fun _ => none) s t) :
    ∃ i k s, k ≤ j ∧ l.Has i k s ∧ Reaches (fun _ => none) s (.var u) := by
  generalize target : (.var u : Ref F) = r at path
  induction path generalizing i k s with
  | here => exact ⟨i, k, s, le, has, target ▸ stands⟩
  | bound found _ ih =>
    cases within with | var got =>
    exact ih (got.within found) (has.leads le inside (stands.of_none.trans (.bound found .here))
      (values.store j _ _ got found)) (Nat.le_refl j) .here target
  | part mem _ ih =>
    cases within with | shared parts =>
    exact ih (parts _ mem) has le (stands.trans (.part mem .here)) target
  | cell mem _ ih =>
    cases within with | located cells =>
    exact ih (.var (cells _ mem).1) has le (stands.trans (.cell mem .here)) target

/-- **What a reader can get at stands in something that a program can have**, or a global variable
holds it. -/
theorem Layered.Values.passed (values : l.Values) (got : l.InReach j u) :
    (∃ i k s, k ≤ j ∧ l.Has i k s ∧ Reaches (fun _ => none) s (.var u)) ∨
      ∃ q, l.kept q = some (.var u) := by
  have covers := Gets.covers l.bar l.toView l.layers
  have kept {j q u : ℕ} {r : Ref F} (inside : j ≤ l.layers.length) (found : l.kept q = some r)
      (path : Reaches (l.reader j).store r (.var u)) :
      (∃ i k s, k ≤ j ∧ l.Has i k s ∧ Reaches (fun _ => none) s (.var u)) ∨
        ∃ q, l.kept q = some (.var u) := by
    have found' : (l.reader j).kept q = some r := (congrFun (View.reader_kept ..) q).trans found
    have read {t : Ref F} (reaches : Reaches (l.reader j).store r t) : Reads (l.reader j).state t :=
      .inr ⟨q, r, found', reaches⟩
    have within := (covers.closed j inside).kept q r found'
    cases r with
    | var w =>
      cases path with
      | here => exact .inr ⟨q, found⟩
      | bound at_w path =>
        cases within with | var got =>
        exact .inl (values.walk inside path (got.within at_w) (.reads inside
          (read (.bound at_w .here)) (values.store j w _ got at_w)) (Nat.le_refl j) .here)
    | shared =>
      exact .inl (values.walk inside path within (.reads inside (read .here) .shared)
        (Nat.le_refl j) .here)
    | located =>
      exact .inl (values.walk inside path within (.reads inside (read .here) .located)
        (Nat.le_refl j) .here)
  induction got with
  | @reads j v inside read =>
    rcases read with ⟨r, mem, path⟩ | ⟨q, r, found, path⟩
    · exact .inl (values.walk inside path ((covers.closed j inside).regs r mem) (.reads inside
        (.inl ⟨r, mem, .here⟩) (values.regs j inside r mem)) (Nat.le_refl j) .here)
    · exact kept inside ((congrFun (View.reader_kept ..) q).symm.trans found) path
  | linked got at_j lt path ih =>
    have inside := (List.getElem?_eq_some_iff.1 at_j).1
    rcases ih with ⟨i, k, s, le, has, stands⟩ | ⟨q, found⟩
    · exact .inl (values.walk inside path (.var (.linked got at_j lt .here)) has
        (Nat.le_succ_of_le le) stands)
    · exact kept inside found path

/-- **So a program can have each free variable that a reader can get at.** -/
theorem Layered.Values.has (values : l.Values) (got : l.InReach j v)
    (free : (l.reader j).store v = none) : ∃ i, l.Has i j (.var v) := by
  rcases values.passed got with ⟨i, k, s, le, has, stands⟩ | ⟨q, found⟩
  · exact ⟨i, has.leads le got.inside stands.of_none (.free free)⟩
  · exact ⟨j, .reads got.inside (.inr ⟨q, _, (congrFun (View.reader_kept ..) q).trans found, .here⟩)
      (.free free)⟩

/-- And following variables ends. -/
theorem Layered.Values.ends (values : l.Values) : l.ReadersEnd j := fun j _ v got => by
  cases found : (l.reader j).store v with
  | none => exact ⟨_, _, .free found⟩
  | some r => exact ⟨_, _, .bound found (values.store j v r got found)⟩

/-- **A goal may go exactly when its reader can get at no variable for which it waits**, where the
readers find values. The machine `m` is `l` without some goals, and the variables for which they
wait are free, each for its reader. No program that leaves waiting goals alone ever comes back to one
of these goals, if and only if no reader can get at a variable for which one of its goals waits. -/
theorem Late.Noted.goals_may_go_iff [Nonempty F] (noted : m.Noted) (allocated : m.layered.Allocated)
    (values : m.layered.Values) (without : l.Forgotten waiting.gone m.layered)
    (cleared : m.layered.Cleared waiting.gone)
    (free : ∀ j x v, waiting.Waits j x v →
      v < (m.layered.reader j).next ∧ (m.layered.reader j).store v = none) :
    (∀ ops, l.Awaits waiting ops → Spares waiting.gone ops) ↔
      ∀ j x v, waiting.Waits j x v → ¬ m.layered.InReach j v := by
  refine ⟨fun asleep j x v waited got => ?_, fun apart ops => noted.spares_goals allocated without
    fun j x v waited => ⟨(free j x v waited).1, apart j x v waited⟩⟩
  obtain ⟨i, has⟩ := values.has got (free j x v waited).2
  obtain ⟨ops, awaits, woken⟩ :=
    noted.goal_wakes allocated without cleared values.ends has waited
  exact woken (asleep _ awaits)

end Goals

end Mettapedia.Machines.AssignableArguments
