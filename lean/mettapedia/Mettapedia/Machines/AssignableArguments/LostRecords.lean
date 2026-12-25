module

public import Mettapedia.Machines.AssignableArguments.ReadersAfter
public import Mettapedia.Machines.AssignableArguments.Indistinguishable

/-!
# A lost record shows

`Machine.Suffices` says what is enough to keep of a log. This is the other direction: a program
notices when a record is lost that has to stay, or when one is left that has to go. The program may
store for good what it likes, and this makes the difference to `NeededRecords`. There a record is
needed only if its alternative reads the variable by itself. Here a newer reader has the variable.
The program links it for good and goes back to the alternative, which finds it in a global variable.

A program counts only as long as following variables ends (`Late.Unnoticed`). One that goes round a
circle of variables can show how many variables there are, and so every collection that frees one
(`Controls.circle_shows_frontier`). What is asked here of a collection, and that no program notices
it, holds of every collection of a run, if following ends for each reader (`Late.Noted.findsSame`).

* `Layered.Has`: **what a program can have in this way.** It links a term that some reader reads, goes
  back to an older reader, links something that this one finds in the term, and so on. So an
  alternative can have a term that it does not read by itself, and pass it on to an older one.
* `Late.Noted.finds_again`: **what a newer reader can have, an older alternative has to find again.**
  No test tells what it finds there after a collection from what it would have found. So the variables
  that count match (`untold_iff`).
* `Late.Noted.record_stays`: hence a record of a variable has to stay for an alternative, when the
  contents that it finds without one do not match.
* `Late.Noted.location_record_iff`: **and of a location a record stays exactly when the notes would
  bring one back**, if a newer reader can have a term with this location. The contents may be the same
  now, because the program can assign the location for good before the retry. If the notes would bring
  none back, then one is left only if the location lies neither below the bar nor below the number of
  the alternative, for then the retry does not bring it back either.

If several records of one variable would be brought back, then the content of the oldest counts. If a
test tells the contents apart, a later one does not do in its place, and an older one that the notes
would not bring back may not be left beside it (`Late.Noted.finds_again`).

The two directions do not quite meet. What is enough also keeps the record of a bound variable to
which nothing leads but a register. No program can store such a variable, so only an alternative that
reads it by itself needs the record. It keeps all contents as they are, and not only up to a
matching. And it always keeps the oldest record, and none that the notes would not bring back.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F : Type u}

/-! ## Runs of the machine with layers -/

section Runs

variable {l l' d : Layered F} {t r s : Ref F} {bar i j k n x : ℕ} {op : Op F}
  {looks ops : List (Op F)}

theorem Layered.length_outs (l : Layered F) (ops : List (Op F)) :
    (l.outs ops).length = ops.length := by
  induction ops generalizing l with
  | nil => rfl
  | cons op rest ih => exact congrArg (· + 1) (ih _)

/-- If two machines give the same outputs to a program, they give the same to its last part. -/
theorem Layered.outs_last {first last : List (Op F)}
    (same : l.outs (first ++ last) = l'.outs (first ++ last)) :
    (l.after first).outs last = (l'.after first).outs last := by
  rw [l.outs_append, l'.outs_append] at same
  exact List.append_inj_right same (by rw [l.length_outs, l'.length_outs])

theorem Looks.free (looks : Looks op) : ¬ op.Controls := by
  cases op <;> first | exact id | exact False.elim looks

theorem Looks.unwritten (looks : Looks op) (c : State F) : written c op = none := by
  cases op <;> first | rfl | exact False.elim looks

/-- Operations that only look change nothing but the registers. -/
theorem Layered.after_looks (looks : ∀ op ∈ ops, Looks op) (l : Layered F) :
    l.after ops = {l with toView := (AssignableArguments.after l.state ops).view} := by
  induction ops generalizing l with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 looks
    obtain ⟨regs, one⟩ := Looks.after (List.forall_mem_singleton.2 now) l.state
    have one : (AssignableArguments.step l.state op).1 = {l.state with regs := l.regs ++ regs} := one
    have quiet : l.rule.raises l.state op = false := Bool.eq_false_iff.2 fun raises => by
      obtain ⟨x, stores⟩ := Rule.stores_of_raises raises
      rw [now.stores] at stores
      cases stores
    have eq : l.step op = {l with regs := l.regs ++ regs} := by
      rw [(l.step_of_free now.free).2, now.unwritten, quiet, one]
      rfl
    have state : (l.step op).state = (AssignableArguments.step l.state op).1 := by
      rw [eq, one]
      rfl
    show (l.step op).after rest = _
    rw [ih later, state, eq]
    rfl

/-! ### Going back to a reader -/

/-- **`k` retries lead to the reader number `k`.** -/
theorem Layered.after_retries (l : Layered F) {k : ℕ} (le : k ≤ l.layers.length) :
    l.after (List.replicate k .retry) =
      {l with toView := l.reader k, layers := l.layers.drop k} := by
  induction k generalizing l with
  | zero => rw [Layered.reader, View.reader_zero]; rfl
  | succ k ih =>
    obtain ⟨c, ls, bar, rule, tidy⟩ := l
    match ls, le with
    | e :: older, le =>
      exact ih ⟨c.returned e (max e.own bar), older, bar, rule, tidy⟩ (Nat.le_of_succ_le_succ le)

/-- What a reader finds in the variables does not depend on the bar. -/
theorem View.reader_store (bar bar' : ℕ) {c c' : View F} (same : c'.store = c.store)
    (ls : List (Layer F)) (j : ℕ) : (c'.reader bar' ls j).store = (c.reader bar ls j).store :=
  funext fun v => by rw [View.reader_found, View.reader_found, same]

theorem View.length_reader_regs {bar bar' : ℕ} {ls ls' : List (Layer F)}
    (same : List.Forall₂ (fun e e' : Layer F => e.regs.length = e'.regs.length) ls ls') :
    ∀ {c c' : View F}, c.regs.length = c'.regs.length → ∀ j,
      (c.reader bar ls j).regs.length = (c'.reader bar' ls' j).regs.length := by
  induction same with
  | nil => exact fun first _ => first
  | cons head _ ih => exact fun first j => match j with
    | 0 => first
    | j + 1 => ih head j

/-! ### Linking a term for the older readers -/

/-- The program gets at something by `looks`, which it has in register `x` then, makes it the value
of the global variable 0, and goes back `k` times. -/
def linking (x k : ℕ) (looks : List (Op F)) : List (Op F) :=
  looks ++ .put 0 x :: List.replicate k .retry

/-- **A term or a free variable is linked for good.** The bar goes up to the frontier. -/
theorem Layered.after_linking (le : k ≤ l.layers.length) (all : ∀ op ∈ looks, Looks op)
    (value : (AssignableArguments.after l.state looks).value x = some t) (open_ : t.fixed = false) :
    let c : View F := {l.toView with
      regs := (AssignableArguments.after l.state looks).regs
      kept := Function.update l.kept 0 (some t)}
    l.after (linking x k looks) =
      {l with toView := c.reader l.next l.layers k, layers := l.layers.drop k, bar := l.next} := by
  intro c
  obtain ⟨regs, looked⟩ := Looks.after all l.state
  let d : Layered F := {l with regs := l.regs ++ regs}
  have there : l.after looks = d := by
    rw [Layered.after_looks all, looked]
    rfl
  have shows : c = {d.toView with kept := Function.update l.kept 0 (some t)} := by
    show (⟨l.next, l.store, (AssignableArguments.after l.state looks).regs, _⟩ : View F) = _
    rw [looked]
    rfl
  have value : d.state.value x = some t := by
    rw [looked] at value
    exact value
  have put : AssignableArguments.step d.state (.put 0 x) =
      ({d.state with kept := Function.update d.kept 0 (some t)}, .ok) := by
    simp only [AssignableArguments.step, value]
    rfl
  have raises : d.rule.raises d.state (.put 0 x) = true := by
    have stored : (Op.put 0 x).stored d.state = some t := by
      simp only [Op.stored, put]
      exact value
    by_contra low
    rcases Rule.low (Bool.eq_false_iff.2 low) stored with fixed | ⟨_, _, _, wrote, _⟩
    · exact Bool.false_ne_true (open_.symm.trans fixed)
    · cases wrote
  have linked : d.step (.put 0 x) = ⟨c, l.layers, l.next, l.rule, l.tidy⟩ := by
    rw [(d.step_of_free (op := .put 0 x) id).2, raises, put, shows]
    rfl
  rw [linking, Layered.after_append, there]
  show (d.step (.put 0 x)).after _ = _
  rw [linked, Layered.after_retries ⟨c, l.layers, l.next, l.rule, l.tidy⟩ le]

/-- The frontier stays where it is. -/
theorem Layered.next_linking (ordered : l.InOrder) (le : k ≤ l.layers.length)
    (all : ∀ op ∈ looks, Looks op)
    (value : (AssignableArguments.after l.state looks).value x = some t) (open_ : t.fixed = false) :
    (l.after (linking x k looks)).next = l.next := by
  rw [l.after_linking le all value open_]
  cases k with
  | zero => exact (congrArg View.next (View.reader_zero ..)).trans rfl
  | succ k =>
    refine (congrArg View.next (View.reader_succ (List.getElem?_eq_getElem le))).trans ?_
    exact Nat.max_eq_right ((List.pairwise_cons.1 ordered.own).1 _
      (List.mem_map_of_mem (List.getElem_mem le)))

/-- The global variable holds it then, and the next alternative is the one number `k + 1`. -/
theorem Layered.linked {e : Layer F} (all : ∀ op ∈ looks, Looks op)
    (value : (AssignableArguments.after l.state looks).value x = some t) (open_ : t.fixed = false)
    (at_k : l.layers[k]? = some e) : (l.after (linking x k looks)).kept 0 = some t ∧
      ∃ older, (l.after (linking x k looks)).layers = e :: older := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 at_k
  rw [l.after_linking (Nat.le_of_lt lt) all value open_]
  exact ⟨(congrFun (View.reader_kept ..) 0).trans
    (show Function.update l.kept 0 (some t) 0 = _ from Function.update_self ..),
    _, List.drop_eq_getElem_cons lt⟩

/-! ### What a program can have -/

/-- All that the reader number `j` can get at, or a newer one. -/
def Layered.Known (l : Layered F) (j v : ℕ) : Prop := ∃ k ≤ j, l.InReach k v

/-- **What a program can have when it has gone back to the reader number `j`**: a free variable or a
term `t`. It begins with something that the reader number `i` reads by itself. It links this for good,
goes back to an older reader, goes on to something that this one finds there, and so on. -/
inductive Layered.Has (l : Layered F) (i : ℕ) : ℕ → Ref F → Prop
  | reads {t : Ref F} : i ≤ l.layers.length → Reads (l.reader i).state t →
      Leads (l.reader i).store t [] t → l.Has i i t
  | linked {j k : ℕ} {s t : Ref F} : l.Has i j s → j < k → k ≤ l.layers.length →
      Reaches (l.reader k).store s t → Leads (l.reader k).store t [] t → l.Has i k t

theorem Layered.Has.whole (has : l.Has i j t) : i ≤ j ∧ Leads (l.reader j).store t [] t := by
  induction has with
  | reads _ _ whole => exact ⟨Nat.le_refl _, whole⟩
  | linked _ lt _ _ whole ih => exact ⟨ih.1.trans (Nat.le_of_lt lt), whole⟩

/-- A reader goes on from what it can have, or from what a newer one can. -/
theorem Layered.Has.leads (has : l.Has i j s) (le : j ≤ k) (inside : k ≤ l.layers.length)
    (reaches : Reaches (l.reader k).store s t) (whole : Leads (l.reader k).store t [] t) :
    l.Has i k t := by
  rcases le.lt_or_eq with lt | rfl
  · exact .linked has lt inside reaches whole
  · cases has with
    | reads _ read _ => exact .reads inside (read.trans reaches) whole
    | linked has lt _ first _ => exact .linked has lt inside (first.trans reaches) whole

/-- What a reader finds in what it or a newer one can get at leads to nothing else. -/
theorem Layered.InOrder.known {v : ℕ} (ordered : l.InOrder) (known : l.Known j v)
    (inside : j ≤ l.layers.length) (found : (l.reader j).store v = some r) :
    r.Within (l.Known j) (l.Known j) := by
  obtain ⟨_, le, got⟩ := known
  obtain ⟨k, le, got, same⟩ :=
    got.found (List.pairwise_cons.1 ordered.bounds).2 ordered.low le inside
  exact (got.within (same.symm.trans found)).mono (fun _ got => ⟨k, le, got⟩)
    fun _ got _ => ⟨k, le, got⟩

/-- Above its bound an older reader finds what the next newer one finds. -/
theorem Layered.InOrder.store_above {v : ℕ} (ordered : l.InOrder) (lt : j < l.layers.length)
    (above : (l.reader (j + 1)).next ≤ v) : (l.reader (j + 1)).store v = (l.reader j).store v := by
  have at_j := List.getElem?_eq_getElem lt
  rw [Layered.reader, View.reader_succ at_j] at above ⊢
  have lost : l.layers[j].back v = none :=
    by_contra fun some => Nat.not_lt.2 above (ordered.low _ (List.getElem_mem _) v some)
  show (l.layers[j].back v).getD _ = _
  rw [lost]
  rfl

/-! ### Where following ends for the readers -/

/-- **Following variables ends for the readers up to the number `n`**, in all that they can get at. -/
def Layered.ReadersEnd (l : Layered F) (n : ℕ) : Prop :=
  ∀ j ≤ n, ∀ v, l.InReach j v → ∃ c t, Leads (l.reader j).store (.var v) c t

/-- Then it ends for what the computation reads. -/
theorem Layered.ReadersEnd.now (ends : l.ReadersEnd n) : Ends l.state := by
  intro r read
  cases r with
  | var v =>
    have := ends 0 (Nat.zero_le n) v (.reads (Nat.zero_le _) (by rw [View.reader_zero]; exact read))
    rwa [Layered.reader, View.reader_zero] at this
  | shared => exact ⟨_, _, .shared⟩
  | located => exact ⟨_, _, .located⟩

/-- And for each reader it ends in what a newer one can get at. -/
theorem Layered.ReadersEnd.known {v : ℕ} (ends : l.ReadersEnd j) (ordered : l.InOrder)
    (inside : j ≤ l.layers.length) (known : l.Known j v) :
    ∃ c t, Leads (l.reader j).store (.var v) c t := by
  induction j generalizing v with
  | zero =>
    obtain ⟨k, le, got⟩ := known
    exact Nat.le_zero.1 le ▸ ends k le v got
  | succ j ih =>
    have ih {v : ℕ} := ih (v := v) (fun k le => ends k (Nat.le_succ_of_le le))
      (Nat.le_of_succ_le inside)
    -- What lies below its bound the older reader can get at. Above it, it finds what the newer finds.
    have low {v : ℕ} (known : l.Known j v) (lt : v < (l.reader (j + 1)).next) :
        ∃ c t, Leads (l.reader (j + 1)).store (.var v) c t :=
      have ⟨_, le, got⟩ := known
      ends _ (Nat.le_refl _) v (ordered.older got (Nat.le_succ_of_le le) inside lt)
    have high {v : ℕ} (le : ¬ v < (l.reader (j + 1)).next) :=
      ordered.store_above inside (Nat.not_lt.1 le)
    obtain ⟨k, le, got⟩ := known
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · have known : l.Known j v := ⟨k, Nat.le_of_lt_succ lt, got⟩
      obtain ⟨_, _, path⟩ := ih known
      suffices ∀ r c t, Leads (l.reader j).store r c t → r.Within (l.Known j) (l.Known j) →
          ∃ c t, Leads (l.reader (j + 1)).store r c t from this _ _ _ path (.var known)
      intro r c t path within
      induction path with
      | @free v found =>
        cases within with | var known =>
        by_cases lt : v < (l.reader (j + 1)).next
        · exact low known lt
        · exact ⟨_, _, .free ((high lt).trans found)⟩
      | @bound v _ _ _ found _ ih =>
        cases within with | var known =>
        by_cases lt : v < (l.reader (j + 1)).next
        · exact low known lt
        · obtain ⟨_, _, path⟩ := ih (ordered.known known (Nat.le_of_succ_le inside) found)
          exact ⟨_, _, .bound ((high lt).trans found) path⟩
      | shared => exact ⟨_, _, .shared⟩
      | located => exact ⟨_, _, .located⟩
    · exact ends _ (Nat.le_refl _) v got

/-- The operation makes no new variable, neither saves nor cuts, and puts no variable into a
variable. -/
def Op.NoChain (c : State F) : Op F → Prop
  | .fresh | .bind _ _ | .save | .cut _ => False
  | .build _ _ args => args = []
  | .assign _ _ _ y => ∀ v, y.bind c.value ≠ some (.var v)
  | _ => True

/-- So it writes nothing, or it puts a term into a variable or makes it free. -/
theorem Op.NoChain.writes {c : State F} (plain : op.NoChain c) (free : ¬ op.Controls) :
    (step c op).1.next = c.next ∧
      ((written c op = none ∧ (step c op).1.heap.store = c.heap.store) ∨ ∃ w undone content,
        written c op = some (w, undone) ∧ (∀ v, content ≠ some (.var v)) ∧
          (step c op).1.heap.store = Function.update c.heap.store w content) := by
  cases op with
  | fresh | bind | save | cut => exact plain.elim
  | retry => exact (free trivial).elim
  | build named f args =>
    obtain rfl : args = [] := plain
    cases named <;> exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | assign undone x i y =>
    rcases step_assign c undone x i y with ⟨same, unwritten⟩ | ⟨f, cells, w, _, _, wrote, eq⟩
    · rw [same]
      exact ⟨rfl, .inl ⟨unwritten, rfl⟩⟩
    · have plain : ∀ v, y.bind c.value ≠ some (.var v) := plain
      have term : ∀ v, content c w y ≠ some (.var v) := by
        intro v
        unfold content
        split
        · next u eq => exact absurd eq (plain u)
        · exact plain v
      rw [eq]
      refine ⟨by split <;> rfl, .inr ⟨w, undone, _, wrote, term, ?_⟩⟩
      split <;> rfl
  | look | same | older => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | arg x i | put k x | get k =>
    simp only [step]
    repeat' split
    all_goals exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩

/-- **Following still ends for each reader after such an operation.** -/
theorem Layered.ReadersEnd.step (ends : l.ReadersEnd l.layers.length) (ordered : l.InOrder)
    (allocated : l.Allocated) (plain : op.NoChain l.state) :
    (l.step op).ReadersEnd (l.step op).layers.length := by
  by_cases retry : op = .retry
  · subst retry
    obtain ⟨c, ls, bar, rule, tidy⟩ := l
    cases ls with
    | nil => exact ends
    | cons e older =>
      exact fun j le v got => ends (j + 1) (Nat.succ_le_succ le) v
        ((Gets.covers bar c (e :: older)).tail.gets (fun j v => allocated (j + 1) v) got)
  have free : ¬ op.Controls := by
    cases op <;> first | exact id | exact plain.elim | exact (retry rfl).elim
  intro j le v got
  have inside : j ≤ l.layers.length := le.trans_eq (l.length_free free)
  obtain ⟨next, writes⟩ := plain.writes free
  obtain ⟨lt, known⟩ := allocated.reach_free ordered free got
  have known : l.Known j v := known.resolve_right (Nat.not_le.2 (lt.trans_le (by
    cases j with
    | zero =>
      rw [Layered.reader, View.reader_zero, (l.step_of_free free).2]
      exact next.le
    | succ j => exact ordered.next_free free inside)))
  obtain ⟨p, t, path⟩ := Layered.ReadersEnd.known (fun k le => ends k (le.trans inside)) ordered
    inside known
  -- Each reader finds what it found, or what is written.
  have found (u : ℕ) := ordered.fits.finds_free (v := u) ordered free inside
    (after := (AssignableArguments.step l.state op).1.heap.store) fun unwritten => by
      rcases writes with ⟨_, same⟩ | ⟨w, undone, content, wrote, _, eq⟩
      · exact congrFun same u
      · rw [eq]
        exact Function.update_of_ne (fun same : u = w => unwritten undone (same ▸ wrote)) ..
  simp only [← l.contents_step, Layered.finds_eq] at found
  by_cases same : ((l.step op).reader j).store = (l.reader j).store
  · exact ⟨p, t, same ▸ path⟩
  obtain ⟨w, other⟩ := Function.ne_iff.1 same
  obtain ⟨_, wrote, now, _⟩ := (found w).resolve_left other
  rcases writes with ⟨unwritten, _⟩ | ⟨w', undone, content, wrote', term, eq⟩
  · cases unwritten.symm.trans wrote
  cases wrote'.symm.trans wrote
  rw [show ((l.step op).reader j).store = Function.update (l.reader j).store w content from
    funext fun u => by
      by_cases here : u = w
      · subst here
        rw [now, eq, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne here]
        exact (found u).resolve_right fun ⟨_, wrote', _⟩ =>
          here (by cases wrote.symm.trans wrote'; rfl)]
  refine path.update fun s is => ?_
  cases s with
  | var u => exact absurd is (term u)
  | shared => exact ⟨.shared, nofun⟩
  | located => exact ⟨.located, nofun⟩

/-- Each operation of the program is of this kind when it runs. -/
def Layered.NoChain (l : Layered F) : List (Op F) → Prop
  | [] => True
  | op :: rest => op.NoChain l.state ∧ (l.step op).NoChain rest

theorem Layered.noChain_append {first last : List (Op F)} :
    l.NoChain (first ++ last) ↔ l.NoChain first ∧ (l.after first).NoChain last := by
  induction first generalizing l with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | cons op rest ih => exact (and_congr_right fun _ => ih).trans and_assoc.symm

theorem Layered.noChain_of_forall (l : Layered F) (plain : ∀ op ∈ ops, ∀ c : State F, op.NoChain c) :
    l.NoChain ops := by
  induction ops generalizing l with
  | nil => trivial
  | cons op rest ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 plain
    exact ⟨now _, ih _ later⟩

/-- **So following ends all through a program of such operations.** -/
theorem Late.Noted.follows_of_noChain {m : Late F} (noted : m.Noted) (allocated : m.layered.Allocated)
    (ends : m.layered.ReadersEnd m.layered.layers.length) (plain : m.layered.NoChain ops) :
    m.layered.Follows ops := by
  induction ops generalizing m with
  | nil => trivial
  | cons op rest ih =>
    have step := (Late.layered_step noted op).2
    have later := ends.step noted.inOrder allocated plain.1
    refine ⟨ends.now, ?_⟩
    rw [step] at later ⊢
    exact ih (noted.step op) (noted.allocated_step allocated op) later (step ▸ plain.2)

/-- The operation looks, gives a global variable a value, or goes back. -/
inductive Op.Quiet : Op F → Prop
  | look {op : Op F} : Looks op → op.Quiet
  | put (k x : ℕ) : Op.Quiet (.put k x)
  | retry : Op.Quiet .retry

theorem Op.Quiet.unwritten (quiet : op.Quiet) (c : State F) : written c op = none := by
  cases quiet with
  | look looks => exact looks.unwritten c
  | put | retry => rfl

theorem Op.Quiet.noChain (quiet : op.Quiet) (c : State F) : op.NoChain c := by
  cases quiet with
  | put | retry => trivial
  | look looks =>
    cases op with
    | arg | get | look => trivial
    | build named f args => match named, args, looks with
      | true, [], _ => exact rfl
    | _ => exact looks.elim

theorem quiet_linking (all : ∀ op ∈ looks, Looks op) : ∀ op ∈ linking x k looks, op.Quiet :=
  List.forall_mem_append.2 ⟨fun op mem => .look (all op mem), List.forall_mem_cons.2
    ⟨.put 0 x, fun _ mem => List.eq_of_mem_replicate mem ▸ .retry⟩⟩

/-! ### Going back with what is linked -/

/-- **The program has gone back to the reader number `j`**, and it has linked on the way what it can
have, from the reader number `i` on. It uses the global variable 0 for this. The machine was `l`, and
it is `d` now. -/
structure Layered.WentBack (l d : Layered F) (i j : ℕ) : Prop where
  next : d.next = (l.reader i).next
  layers : d.layers = l.layers.drop j
  store : d.store = (l.reader j).store
  regs : d.regs = (l.reader j).regs
  kept : ∀ k ≠ 0, d.kept k = l.kept k

theorem Layered.WentBack.start (l : Layered F) (le : i ≤ l.layers.length) :
    l.WentBack (l.after (List.replicate i .retry)) i i := by
  rw [l.after_retries le]
  exact ⟨rfl, rfl, rfl, rfl, fun k _ => congrFun (View.reader_kept ..) k⟩

/-- The older readers still find the same. -/
theorem Layered.WentBack.reader (back : l.WentBack d i j) (inside : j + k ≤ l.layers.length) :
    (d.reader k).store = (l.reader (j + k)).store := by
  rw [Layered.reader, back.layers, Layered.reader,
    View.reader_add _ _ _ j k (Nat.le_of_add_right_le inside)]
  exact View.reader_store _ _ back.store _ _

/-- It links one thing more, and goes back further. -/
theorem Layered.WentBack.link (back : l.WentBack d i j) (ordered : d.InOrder) (lt : j < k)
    (inside : k ≤ l.layers.length) (all : ∀ op ∈ looks, Looks op)
    (value : (AssignableArguments.after d.state looks).value x = some s) (open_ : s.fixed = false) :
    l.WentBack (d.after (linking x (k - j) looks)) i k ∧
      (d.after (linking x (k - j) looks)).kept 0 = some s := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have at_q : l.layers[j + q]? = some l.layers[j + q] := List.getElem?_eq_getElem inside
  have at_q' : d.layers[q]? = some l.layers[j + q] := by
    rw [back.layers, List.getElem?_drop]
    exact at_q
  have le : q + 1 ≤ d.layers.length := (List.getElem?_eq_some_iff.1 at_q').1
  have next := Layered.next_linking ordered le all value open_
  have after := Layered.after_linking le all value open_
  rw [show j + q + 1 - j = q + 1 by omega]
  generalize d.after (linking x (q + 1) looks) = d₁ at next after ⊢
  subst after
  refine ⟨⟨next.trans back.next, ?_, ?_, ?_, fun k ne => ?_⟩, ?_⟩
  · show d.layers.drop (q + 1) = _
    rw [back.layers, List.drop_drop]
    rfl
  · exact (View.reader_store (c := d.toView) d.bar d.next (by rfl) d.layers (q + 1)).trans
      (back.reader (k := q + 1) inside)
  · refine (congrArg View.regs (View.reader_succ at_q')).trans ?_
    exact (congrArg View.regs (View.reader_succ (bar := l.bar) (c := l.toView) at_q)).symm
  · exact (congrFun (View.reader_kept ..) k).trans
      ((Function.update_of_ne ne ..).trans (back.kept k ne))
  · exact (congrFun (View.reader_kept ..) 0).trans
      (show Function.update d.kept 0 (some s) 0 = _ from Function.update_self ..)

/-! ### What such a program leaves alone -/

/-- Nothing but parts of a term can be found in it, if no variable stands in it. -/
theorem Reaches.fixed {σ : ℕ → Option (Ref F)} {s t : Ref F} (reaches : Reaches σ s t)
    (fixed : s.fixed = true) : t.fixed = true := by
  induction reaches with
  | here => exact fixed
  | bound => cases fixed
  | part mem _ ih => exact ih (Ref.fixed_of_mem fixed mem)
  | cell mem => exact absurd mem (List.isEmpty_iff.1 fixed ▸ List.not_mem_nil)

/-- **The registers that are gone have been cleared**: a term in which no variable stands is left in
each of them. -/
structure Layered.Cleared (l : Layered F) (gone : Gone) : Prop where
  length : gone.2.length = l.layers.length
  fixed : ∀ j now, ofReader gone j = some now → ∀ x, now x →
    ∃ r, (l.reader j).regs[x]? = some r ∧ r.fixed = true

/-- A new register is none of them, and no register is that holds something else. -/
theorem Layered.Cleared.spared {gone : Gone} {now : ℕ → Prop} (cleared : l.Cleared gone)
    (at_j : ofReader gone j = some now) (only : (l.reader j).regs.length ≤ x ∨
      ∃ r, (l.reader j).regs[x]? = some r ∧ r.fixed = false) : ¬ now x := fun dead => by
  obtain ⟨r, at_x, fixed⟩ := cleared.fixed j now at_j x dead
  rcases only with le | ⟨s, at_x', open_⟩
  · exact nomatch at_x.symm.trans (List.getElem?_eq_none le)
  · cases at_x.symm.trans at_x'
    exact Bool.false_ne_true (open_.symm.trans fixed)

/-- **A program that does nothing but go back to the reader number `j`.** It writes into no variable.
And it never mentions a register that has been cleared. -/
structure Layered.GoesBack (l : Layered F) (p : List (Op F)) (j : ℕ) : Prop where
  quiet : ∀ op ∈ p, op.Quiet
  along : ∀ {α : Type} {table : α × List α} {a : α}, ofReader table j = some a →
    along p table = (a, table.2.drop j)
  spares : ∀ gone, l.Cleared gone → Spares gone p

theorem spares_retries : ∀ (gone : Gone) (k : ℕ), Spares gone (List.replicate k (.retry : Op F))
  | _, 0 => trivial
  | _, k + 1 => ⟨nofun, spares_retries _ k⟩

theorem Layered.GoesBack.start (l : Layered F) (j : ℕ) :
    l.GoesBack (List.replicate j .retry) j where
  quiet _ mem := List.eq_of_mem_replicate mem ▸ .retry
  along := along_retries
  spares gone _ := spares_retries gone j

/-- So it is when it does more there, with registers that have not been cleared. -/
theorem Layered.GoesBack.append {p : List (Op F)} (goes : l.GoesBack p j)
    (inside : j ≤ l.layers.length) (free : ∀ op ∈ ops, ¬ op.Controls)
    (quiet : ∀ op ∈ ops, op.Quiet)
    (only : ∀ z ∈ ops.flatMap Op.mentions, (l.reader j).regs.length ≤ z ∨
      ∃ r, (l.reader j).regs[z]? = some r ∧ r.fixed = false) : l.GoesBack (p ++ ops) j where
  quiet op mem := (List.mem_append.1 mem).elim (goes.quiet op) (quiet op)
  along at_j := by rw [along_append, goes.along at_j, along_free free]
  spares gone cleared := by
    have at_j : ofReader gone j = some ((gone.1 :: gone.2)[j]'(by
        rw [List.length_cons, cleared.length]
        omega)) := List.getElem?_eq_getElem _
    rw [spares_append, goes.along at_j, spares_free free]
    exact ⟨goes.spares gone cleared, fun z mem => cleared.spared at_j (only z mem)⟩

/-- And when it goes back further. -/
theorem Layered.GoesBack.back {p : List (Op F)} (goes : l.GoesBack p j) (lt : j < k) :
    l.GoesBack (p ++ List.replicate (k - j) .retry) k where
  quiet op mem := (List.mem_append.1 mem).elim (goes.quiet op)
    fun mem => List.eq_of_mem_replicate mem ▸ .retry
  along {α table a} at_k := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt lt
    have at_k : table.2[j + q]? = some a := at_k
    have at_j : ofReader table j = some ((table.1 :: table.2)[j]'(by
        have := (List.getElem?_eq_some_iff.1 at_k).1
        rw [List.length_cons]
        omega)) := List.getElem?_eq_getElem _
    rw [show j + q + 1 - j = q + 1 by omega, along_append, goes.along at_j,
      along_retries (k := q + 1) (table := (_, table.2.drop j)) (List.getElem?_drop.trans at_k),
      List.drop_drop]
    rfl
  spares gone cleared := spares_append.2 ⟨goes.spares gone cleared, spares_retries ..⟩

/-- So it is when it links one thing more and goes back. -/
theorem Layered.GoesBack.link {p : List (Op F)} (goes : l.GoesBack p j) (lt : j < k)
    (inside : k ≤ l.layers.length) (all : ∀ op ∈ looks, Looks op)
    (only : ∀ z ∈ x :: looks.flatMap Op.mentions, (l.reader j).regs.length ≤ z ∨
      ∃ r, (l.reader j).regs[z]? = some r ∧ r.fixed = false) :
    l.GoesBack (p ++ linking x (k - j) looks) k := by
  have each {P : Op F → Prop} (put : P (.put 0 x)) (look : ∀ op, Looks op → P op) :
      ∀ op ∈ looks ++ [.put 0 x], P op := fun op mem => (List.mem_append.1 mem).elim
    (fun mem => look op (all op mem)) fun mem => List.mem_singleton.1 mem ▸ put
  have goes := (goes.append (ops := looks ++ [.put 0 x]) ((Nat.le_of_lt lt).trans inside)
    (each id fun _ => Looks.free) (each (.put 0 x) fun _ => .look) fun z mem => by
      rw [List.flatMap_append] at mem
      exact only z ((List.mem_append.1 mem).elim (.tail _) fun mem =>
        List.mem_singleton.1 mem ▸ .head _)).back lt
  rwa [List.append_assoc, List.append_assoc] at goes

/-! ### Tests of what is linked -/

/-- The same test of registers that stand `q` places higher. -/
def Op.higher (q : ℕ) : Op F → Op F
  | .arg x i => .arg (q + x) i
  | .look x => .look (q + x)
  | .same x y => .same (q + x) (q + y)
  | .older x y => .older (q + x) (q + y)
  | .assign undone x i y => .assign undone (q + x) i (y.map (q + ·))
  | op => op

theorem Op.Tests.noChain_higher (test : op.Tests) (q : ℕ) (c : State F) : (op.higher q).NoChain c := by
  cases test with
  | free => exact nofun
  | _ => trivial

theorem step_higher (test : op.Tests) (c : State F) (front : List (Ref F)) :
    step {c with regs := front ++ c.regs} (op.higher front.length) =
      ({(step c op).1 with regs := front ++ (step c op).1.regs}, (step c op).2) := by
  have value (x : ℕ) :
      State.value {c with regs := front ++ c.regs} (front.length + x) = c.value x := by
    show ((front ++ c.regs)[front.length + x]?).map _ = _
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    rfl
  have push (r : Ref F) : State.push {c with regs := front ++ c.regs} r =
      {c.push r with regs := front ++ (c.push r).regs} := by
    simp only [State.push, List.append_assoc]
  cases test with
  | get k =>
    simp only [Op.higher, step]
    cases c.kept k with
    | none => rfl
    | some r => exact congrArg (·, Out.ok) (push _)
  | arg x n =>
    simp only [Op.higher, step, value]
    rcases c.value x with _ | (_ | ⟨f, args⟩ | ⟨f, cells⟩)
    · rfl
    · rfl
    · cases at_n : args[n]? with
      | none => simp only [at_n]
      | some r =>
        simp only [at_n]
        exact congrArg (·, Out.ok) (push _)
    · cases at_n : cells[n]? with
      | none => simp only [at_n]
      | some w =>
        simp only [at_n]
        exact congrArg (·, Out.ok) (push _)
  | free x n =>
    simp only [Op.higher, step, Option.map_none, value]
    rcases c.value x with _ | (_ | ⟨f, args⟩ | ⟨f, cells⟩)
    · rfl
    · rfl
    · rfl
    · cases at_n : cells[n]? with
      | none => simp only [at_n]
      | some w =>
        simp only [at_n]
        rfl
  | look | same | older => simp only [Op.higher, step, value]

theorem outs_higher (tests : ∀ op ∈ ops, op.Tests) (c : State F) (front : List (Ref F)) :
    outs {c with regs := front ++ c.regs} (ops.map (.higher front.length)) = outs c ops := by
  induction ops generalizing c with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨test, tests⟩ := List.forall_mem_cons.1 tests
    show (step _ (op.higher _)).2 :: outs (step _ (op.higher _)).1 _ = _
    rw [step_higher test]
    exact congrArg (_ :: ·) (ih tests _)

/-- **What the reader number `j` finds when `t` is linked for it**, by a program that began to link at
the reader number `i`. The global variable 0 holds `t`. No register is in use here, and no alternative
is left. -/
def Layered.finds (l : Layered F) (i j : ℕ) (t : Ref F) : State F where
  next := (l.reader i).next
  heap := ⟨(l.reader j).store, []⟩
  kept := Function.update l.kept 0 (some t)

theorem Layered.WentBack.finds (back : l.WentBack d i j) (inside : j + k ≤ l.layers.length)
    (t : Ref F) : d.finds 0 k t = l.finds i (j + k) t := by
  have next : (d.reader 0).next = (l.reader i).next :=
    (congrArg View.next (View.reader_zero ..)).trans back.next
  have kept : Function.update d.kept 0 (some t) = Function.update l.kept 0 (some t) :=
    funext fun k => by
      by_cases here : k = 0
      · subst here
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne here, Function.update_of_ne here, back.kept k here]
  rw [Layered.finds, Layered.finds, next, back.reader inside, kept]

/-- **The tests say what it finds.** -/
theorem Layered.outs_linking (ordered : l.InOrder) (le : k ≤ l.layers.length)
    (all : ∀ op ∈ looks, Looks op)
    (value : (AssignableArguments.after l.state looks).value x = some t) (open_ : t.fixed = false)
    (tests : ∀ op ∈ ops, op.Tests) :
    (l.after (linking x k looks)).outs
      (ops.map (.higher (l.after (linking x k looks)).regs.length)) =
        AssignableArguments.outs (l.finds 0 k t) ops := by
  have next := Layered.next_linking ordered le all value open_
  have eq := l.after_linking le all value open_
  generalize l.after (linking x k looks) = d at next eq
  have free : ∀ op ∈ ops.map (Op.higher d.regs.length), ¬ op.Controls := by
    intro op mem
    obtain ⟨test, among, rfl⟩ := List.mem_map.1 mem
    cases tests test among <;> exact id
  have view : d.toView = ⟨(l.reader 0).next, (l.reader k).store, d.regs ++ [],
      Function.update l.kept 0 (some t)⟩ := by
    rw [List.append_nil]
    refine congr (congr (congrArg₂ View.mk ?_ ?_) rfl) ?_
    · exact next.trans (congrArg View.next (View.reader_zero ..)).symm
    · rw [eq]
      exact View.reader_store (c := l.toView) l.bar l.next (by rfl) l.layers k
    · rw [eq]
      exact View.reader_kept ..
  rw [(Layered.run_of_free (c := {l.finds 0 k t with regs := d.regs ++ []}) view free).1]
  exact outs_higher tests (l.finds 0 k t) d.regs

/-- What an argument of a kept term shows. -/
theorem outs_argument {c : State F} (kept : c.kept 0 = some t) (at_n : t.argument n = some r) :
    outs c [.get 0, .arg c.regs.length n, .look (c.regs.length + 1)] =
      [.ok, .ok, shown (c.deref (c.deref r))] := by
  have get : step c (.get 0) = (c.push t, .ok) := by
    have ended : c.deref t = t :=
      (Ref.ended_of_argument at_n c.heap.store).chase_eq (Nat.zero_le c.next)
    simp only [step, kept, ended]
  have arg : step (c.push t) (.arg c.regs.length n) = ((c.push t).push (c.deref r), .ok) :=
    step_arg_of_argument (by simp [State.push]) at_n
  have look := look_eq (c := (c.push t).push (c.deref r)) (x := c.regs.length + 1)
    (r := c.deref (c.deref r)) (by
      have at_r : ((c.push t).push (c.deref r)).regs[c.regs.length + 1]? = some (c.deref r) := by
        simp [State.push]
      rw [State.value, at_r]
      rfl)
  show (step c (.get 0)).2 :: outs (step c (.get 0)).1 _ = _
  rw [get]
  show Out.ok :: (step (c.push t) (.arg c.regs.length n)).2 ::
    outs (step (c.push t) (.arg c.regs.length n)).1 _ = _
  rw [arg]
  exact congrArg (fun rest => Out.ok :: Out.ok :: rest) look

end Runs

/-! ## Two machines whose computation finds the same -/

section Linked

variable {l l' : Layered F} {m : Moves F} {c c' : View F} {t : Ref F} {k x : ℕ}

/-- Where all that is read is allocated and following ends, a state without alternatives is sound. -/
theorem Sound.of_view (allocated : ∀ v, Reads c.state (.var v) → v < c.next)
    (ends : Ends c.state) : Sound c.state where
  reads a mem v read := by
    cases List.mem_singleton.1 mem
    exact ⟨allocated v read, ends _ read⟩
  logged := nofun
  marks := List.pairwise_singleton ..

/-- **Two readers that find the same get at the same by looking.** -/
theorem Alike.look (alike : Alike m (fun _ _ => False) c c') (plain : m.Plain fun _ _ => False)
    (sound : Sound c.state) {looks : List (Op F)} (all : ∀ op ∈ looks, Looks op)
    (value : (after c.state looks).value x = some t) :
    (after c.state looks).regs.length = (after c'.state looks).regs.length ∧
      ∃ t', (after c'.state looks).value x = some t' ∧ m.Sends (fun _ _ => False) t t' := by
  have later := sound.after (Looks.settled all c.state)
  have ends : FollowingEnds c.state looks := fun first start =>
    (sound.after (Looks.settled (fun op mem => all op (start.subset mem)) _)).leads
  have sim : Sim m (fun _ _ => False) .all c.state c'.state (fun _ => True) (fun _ => True) [] :=
    alike.sim (c := c.state) (c' := c'.state)
  obtain ⟨_, m₂, _, _, _, grows, sim₂⟩ := sim.run (List.forall₂_same.2 fun op _ => .same op)
    (fun no => (no rfl).elim) (fun _ => .inl ends) (fun _ _ _ _ _ _ _ no => no.elim) nofun
  have found := (sim₂.value later.leads.registers x).rel
  refine ⟨sim₂.now.registers.length_eq, ?_⟩
  rw [value] at found
  generalize (after c'.state looks).value x = s at found
  cases found with
  | some both =>
    -- What stands in the term is allocated, so it has not come by looking.
    refine ⟨_, rfl, both.1.sends.restrict (plain.grows grows)
      (reached := fun v => Reads (after c.state looks) (.var v))
      ((State.reads_value value).within.mono (fun _ h => h) fun _ h _ => h)
      fun v p read moved => (grows.new v p moved).resolve_right fun ⟨above, _⟩ => ?_⟩
    have lt := (later.reads _ (.head _) v read).1
    obtain ⟨_, looked⟩ := Looks.after all c.state
    rw [looked] at lt
    exact absurd lt (Nat.not_lt.2 above)

/-- **The computation finds the same in the two machines, and no program that makes no chains tells
them apart** (`Layered.NoChain`). The variables correspond by `m`. The alternatives have as many
registers in both. -/
structure Layered.Untold (m : Moves F) (l l' : Layered F) : Prop where
  ordered : l.InOrder
  ordered' : l'.InOrder
  sound : Sound l.state
  alike : Alike m (fun _ _ => False) l.toView l'.toView
  plain : m.Plain fun _ _ => False
  regs : List.Forall₂ (fun e e' : Layer F => e.regs.length = e'.regs.length) l.layers l'.layers
  outs : ∀ ops, l.NoChain ops → l.outs ops = l'.outs ops

/-- **One program links the same in both machines**, and leaves them with as many registers. -/
theorem Layered.Untold.linked (same : Layered.Untold m l l') (read : Reads l.state t)
    (whole : Leads l.store t [] t) (open_ : t.fixed = false) (le : k ≤ l.layers.length) :
    ∃ looks x t', (∀ op ∈ looks, Looks op) ∧
      (AssignableArguments.after l.state looks).value x = some t ∧
      (AssignableArguments.after l'.state looks).value x = some t' ∧
      t'.fixed = false ∧ m.Sends (fun _ _ => False) t t' ∧
      (l.after (linking x k looks)).regs.length = (l'.after (linking x k looks)).regs.length := by
  obtain ⟨looks, x, all, value, _⟩ := get_read same.sound read
  rw [show l.state.deref t = t from whole.chase_eq (Nat.zero_le _)] at value
  obtain ⟨len, t', value', sends⟩ := same.alike.look same.plain same.sound all value
  have open_' : t'.fixed = false := (same.plain.fixed_eq t sends).1.symm.trans open_
  refine ⟨looks, x, t', all, value, value', open_', sends, ?_⟩
  rw [l.after_linking le all value open_,
    l'.after_linking (same.regs.length_eq ▸ le) all value' open_']
  exact View.length_reader_regs same.regs len k

/-- **What the computation has, each alternative finds again**, once it is linked for it: no test
tells apart what stands there in the two machines. -/
theorem Layered.Untold.finds_again (same : Layered.Untold m l l') (read : Reads l.state t)
    (whole : Leads l.store t [] t) (open_ : t.fixed = false) (inside : k ≤ l.layers.length) :
    ∃ t', m.Sends (fun _ _ => False) t t' ∧
      AssignableArguments.Untold (l.finds 0 k t) (l'.finds 0 k t') := by
  obtain ⟨looks, x, t', all, value, value', open_', sends, len⟩ :=
    same.linked read whole open_ inside
  refine ⟨t', sends, fun ops tests => ?_⟩
  rw [← Layered.outs_linking same.ordered inside all value open_ tests, ← Layered.outs_linking
    same.ordered' (same.regs.length_eq ▸ inside) all value' open_' tests, ← len]
  exact Layered.outs_last (same.outs _ (l.noChain_of_forall (List.forall_mem_append.2
    ⟨fun op mem => (quiet_linking all op mem).noChain,
      List.forall_mem_map.2 fun op mem => (tests op mem).noChain_higher _⟩)))

end Linked

/-! ## The changes of a location that come back -/

section Lost

variable {l l' d d' : Layered F} {m : Moves F} {e e' : Layer F} {older older' : List (Layer F)}
  {t r : Ref F} {f : F} {cells places : List ℕ} {k n v p : ℕ}

theorem Ref.located_open (mem : v ∈ cells) : (Ref.located f cells).fixed = false := by
  cases cells with
  | nil => cases mem
  | cons => rfl

/-- Assign the argument number `n` of the term in the global variable for good: to a constant, or it
is free then. `r` is the next new register. -/
def assignKept (f : F) (r n : ℕ) (bound : Bool) : List (Op F) :=
  [.get 0, .put 0 r, .build true f [], .assign false r n (if bound then some (r + 1) else none)]

/-- What the argument holds then. -/
def assigned (f : F) (bound : Bool) : Option (Ref F) := if bound then some (.located f []) else none

/-- Go back once more, and look at the argument. `q` is the next new register after the retry. -/
def lookBack (n q : ℕ) : List (Op F) := [.retry, .get 0, .arg q n, .look (q + 1)]

theorem Layered.outs_lookBack (layers : d.layers = e :: older) (kept : d.kept 0 = some t)
    (at_n : t.argument n = some r) :
    let c := (d.toView.returned e (max e.own d.bar)).state
    d.outs (lookBack n e.regs.length) = [.ok, .ok, .ok, shown (c.deref (c.deref r))] := by
  intro c
  obtain ⟨view, ls, bar, rule, tidy⟩ := d
  cases layers
  have free : ∀ op ∈ ([.get 0, .arg e.regs.length n, .look (e.regs.length + 1)] : List (Op F)),
      ¬ op.Controls := by
    simp [Op.Controls]
  exact congrArg (Out.ok :: ·) ((Layered.run_of_free (c := c)
    (l := ⟨view.returned e (max e.own bar), older, bar, rule, tidy⟩) rfl free).1.trans
      (outs_argument (c := c) kept at_n))

theorem Layered.after_assignKept (kept : d.kept 0 = some (.located f cells))
    (at_n : cells[n]? = some v) (bound : Bool) :
    d.NoChain (assignKept f d.regs.length n bound) ∧
    ∃ regs, d.after (assignKept f d.regs.length n bound) =
      ⟨⟨d.next, Function.update d.store v (assigned f bound), regs,
        Function.update d.kept 0 (some (.located f cells))⟩, d.layers, d.next, d.rule, d.tidy⟩ := by
  obtain ⟨⟨next, store, regs, keeps⟩, ls, bar, rule, tidy⟩ := d
  let t : Ref F := .located f cells
  let k : Ref F := .located f []
  let d₁ : Layered F := ⟨⟨next, store, regs ++ [t], keeps⟩, ls, bar, rule, tidy⟩
  let d₂ : Layered F :=
    ⟨⟨next, store, regs ++ [t], Function.update keeps 0 (some t)⟩, ls, next, rule, tidy⟩
  let d₃ : Layered F :=
    ⟨⟨next, store, regs ++ [t] ++ [k], Function.update keeps 0 (some t)⟩, ls, next, rule, tidy⟩
  have at_t : ∀ c : State F, c.regs[regs.length]? = some t → c.value regs.length = some t :=
    fun c at_t => value_of_ended at_t .located
  have get : Layered.step ⟨⟨next, store, regs, keeps⟩, ls, bar, rule, tidy⟩ (.get 0) = d₁ := by
    have looks : ∀ op ∈ [Op.get (F := F) 0], Looks op := List.forall_mem_singleton.2 trivial
    refine (Layered.after_looks looks _).trans ?_
    show (⟨(AssignableArguments.step _ (.get 0)).1.view, ls, bar, rule, tidy⟩ : Layered F) = _
    have here : (View.state ⟨next, store, regs, keeps⟩).kept 0 = some t := kept
    simp only [AssignableArguments.step, here, t, deref_located]
    rfl
  have put : d₁.step (.put 0 regs.length) = d₂ := by
    have value := at_t d₁.state (by simp [d₁, View.state])
    have there : AssignableArguments.step d₁.state (.put 0 regs.length) =
        ({d₁.state with kept := Function.update keeps 0 (some t)}, .ok) := by
      simp only [AssignableArguments.step, value]
      rfl
    have raises : d₁.rule.raises d₁.state (.put 0 regs.length) = true := by
      refine Rule.raises_of_term (r := t) ?_ ?_ nofun
      · simp only [Op.stored, there]
        exact value
      · cases cells with
        | nil => cases at_n
        | cons => rfl
    rw [(d₁.step_of_free (op := .put 0 regs.length) id).2, raises, there]
    rfl
  have build : d₂.step (.build true f []) = d₃ := by
    rw [(d₂.step_of_free (op := .build true f []) id).2]
    show (⟨_, _, if _ then next else next, _, _⟩ : Layered F) = _
    rw [ite_self]
    rfl
  have constant : d₃.state.value (regs.length + 1) = some k :=
    value_of_ended (by simp [d₃, View.state]) .located
  have assign : d₃.step (.assign false regs.length n
      (if bound then some (regs.length + 1) else none)) =
      ⟨⟨next, Function.update store v (assigned f bound), regs ++ [t] ++ [k],
        Function.update keeps 0 (some t)⟩, ls, next, rule, tidy⟩ := by
    have value := at_t d₃.state (by simp [d₃, View.state])
    have stored : content d₃.state v (if bound then some (regs.length + 1) else none) =
        assigned f bound := by
      cases bound with
      | false => rfl
      | true =>
        show content d₃.state v (some (regs.length + 1)) = some k
        simp only [content, Option.bind_some, constant]
        rfl
    have wrote : written d₃.state (.assign false regs.length n
        (if bound then some (regs.length + 1) else none)) = some (v, false) := by
      simp only [written, value, t, at_n]
      rfl
    have there : AssignableArguments.step d₃.state (.assign false regs.length n
        (if bound then some (regs.length + 1) else none)) =
        ({d₃.state with heap := ⟨Function.update store v (assigned f bound), []⟩}, .ok) := by
      simp only [AssignableArguments.step, value, t, at_n, stored]
      rfl
    rw [(d₃.step_of_free (op := .assign false regs.length n _) id).2, wrote, there]
    show (⟨_, _, if _ then next else next, _, _⟩ : Layered F) = _
    rw [ite_self]
    rfl
  have steps : ∀ d : Layered F, d.after (assignKept f regs.length n bound) =
      (((d.step (.get 0)).step (.put 0 regs.length)).step (.build true f [])).step
        (.assign false regs.length n (if bound then some (regs.length + 1) else none)) := fun _ => rfl
  have term : (Op.assign false regs.length n (if bound then some (regs.length + 1) else none)).NoChain
      d₃.state := fun v => by
    cases bound with
    | false => nofun
    | true =>
      exact fun same =>
        nomatch (show some (Ref.located f []) = some (Ref.var v) from constant.symm.trans same)
  exact ⟨⟨trivial, trivial, rfl, by rw [get, put, build]; exact term, trivial⟩,
    regs ++ [t] ++ [k], (steps _).trans (by rw [get, put, build, assign])⟩

/-- What the argument shows, when the program has assigned it and has gone back. -/
theorem Layered.outs_assigned (layers : d.layers = e :: older)
    (kept : d.kept 0 = some (.located f cells)) (at_n : cells[n]? = some v) (bound : Bool) :
    let σ : ℕ → Option (Ref F) := fun w =>
      (e.back w).getD (Function.update d.store v (assigned f bound) w)
    (d.after (assignKept f d.regs.length n bound)).outs (lookBack n e.regs.length) =
      [.ok, .ok, .ok,
        shown (chase σ (max e.own d.next) (chase σ (max e.own d.next) (.var v)))] := by
  intro σ
  obtain ⟨_, regs, eq⟩ := Layered.after_assignKept kept at_n bound
  rw [eq]
  exact Layered.outs_lookBack (d := ⟨⟨d.next, Function.update d.store v (assigned f bound), regs,
      Function.update d.kept 0 (some (.located f cells))⟩, d.layers, d.next, d.rule, d.tidy⟩)
    (t := .located f cells) (r := .var v) layers
    (show Function.update d.kept 0 (some (.located f cells)) 0 = _ from Function.update_self ..)
    (congrArg (Option.map Ref.var) at_n)

/-- The program assigns the argument for good before the last retry. The one machine takes back the
change, and the other one keeps it. -/
theorem Layered.apart_of_lost (layers : d.layers = e :: older) (layers' : d'.layers = e' :: older')
    (kept : d.kept 0 = some (.located f cells)) (kept' : d'.kept 0 = some (.located f places))
    (some' : 0 < d'.next) (len : d.regs.length = d'.regs.length)
    (regs : e.regs.length = e'.regs.length) (at_n : cells[n]? = some v) (at_n' : places[n]? = some p)
    (back : e.back v ≠ none) (lost : e'.back p = none) :
    ∃ ops, d.NoChain ops ∧ d'.NoChain ops ∧ d.outs ops ≠ d'.outs ops := by
  obtain ⟨old, back⟩ := Option.ne_none_iff_exists'.1 back
  -- What the first machine finds is the old content, whatever was assigned.
  let σ : ℕ → Option (Ref F) := fun w => (e.back w).getD (d.store w)
  have one : ∀ bound, (d.after (assignKept f d.regs.length n bound)).outs
      (lookBack n e.regs.length) = [.ok, .ok, .ok,
        shown (chase σ (max e.own d.next) (chase σ (max e.own d.next) (.var v)))] := by
    intro bound
    have same : (fun w => (e.back w).getD (Function.update d.store v (assigned f bound) w)) = σ := by
      funext w
      by_cases here : w = v
      · subst here
        show (e.back w).getD _ = (e.back w).getD _
        rw [back]
        rfl
      · show (e.back w).getD _ = (e.back w).getD _
        rw [Function.update_of_ne here]
    exact same ▸ Layered.outs_assigned layers kept at_n bound
  -- What the second machine finds is what was assigned.
  have two : ∀ bound, (d'.after (assignKept f d.regs.length n bound)).outs
      (lookBack n e.regs.length) = [.ok, .ok, .ok, if bound then .term f 0 else .free] := by
    intro bound
    let σ' : ℕ → Option (Ref F) := fun w =>
      (e'.back w).getD (Function.update d'.store p (assigned f bound) w)
    have here : σ' p = assigned f bound := by
      show (e'.back p).getD _ = _
      rw [lost, Function.update_self]
      rfl
    rw [len, regs, Layered.outs_assigned layers' kept' at_n' bound]
    show [Out.ok, .ok, .ok,
      shown (chase σ' (max e'.own d'.next) (chase σ' (max e'.own d'.next) (.var p)))] = _
    cases bound with
    | false =>
      rw [(Leads.free here).chase_eq (Nat.zero_le _), (Leads.free here).chase_eq (Nat.zero_le _)]
      rfl
    | true =>
      rw [(Leads.bound here .located).chase_eq (Nat.succ_le_of_lt (some'.trans_le
        (Nat.le_max_right ..))), Leads.located.chase_eq (Nat.zero_le _)]
      rfl
  have plain (d : Layered F) (q : ℕ) : d.NoChain (lookBack n q) := d.noChain_of_forall
    (List.forall_mem_cons.2 ⟨fun _ => trivial, List.forall_mem_cons.2 ⟨fun _ => trivial,
      List.forall_mem_cons.2 ⟨fun _ => trivial, List.forall_mem_singleton.2 fun _ => trivial⟩⟩⟩)
  have differ {bound : Bool} {a b : Out F} (ne : a ≠ b)
      (one : (d.after (assignKept f d.regs.length n bound)).outs (lookBack n e.regs.length) =
        [.ok, .ok, .ok, a])
      (two : (d'.after (assignKept f d.regs.length n bound)).outs (lookBack n e.regs.length) =
        [.ok, .ok, .ok, b]) : ∃ ops, d.NoChain ops ∧ d'.NoChain ops ∧ d.outs ops ≠ d'.outs ops :=
    ⟨_, Layered.noChain_append.2 ⟨(Layered.after_assignKept kept at_n bound).1, plain _ _⟩,
      Layered.noChain_append.2 ⟨len ▸ (Layered.after_assignKept kept' at_n' bound).1, plain _ _⟩,
      fun same => ne (by simpa using one.symm.trans ((Layered.outs_last same).trans two))⟩
  by_cases free : shown (chase σ (max e.own d.next) (chase σ (max e.own d.next) (.var v))) = .free
  · exact differ (a := .free) (by nofun) ((one true).trans (by rw [free])) (two true)
  · exact differ free (one false) (two false)

/-- **An alternative takes back the changes of a location in both machines or in neither.** The
computation reads a term with the location `v`, which is `p` in the second machine. What the two hold
does not matter. -/
theorem Layered.Untold.back_iff (same : Layered.Untold m l l') (moved : m.moved v p)
    (read : Reads l.state (.located f cells)) (mem : v ∈ cells) (at_k : l.layers[k]? = some e)
    (at_k' : l'.layers[k]? = some e') : e.back v ≠ none ↔ e'.back p ≠ none := by
  obtain ⟨n, at_n⟩ := List.mem_iff_getElem?.1 mem
  have le := Nat.le_of_lt (List.getElem?_eq_some_iff.1 at_k).1
  have le' := Nat.le_of_lt (List.getElem?_eq_some_iff.1 at_k').1
  obtain ⟨looks, x, t', all, value, value', open_', sends, len⟩ :=
    same.linked read .located (Ref.located_open mem) le
  cases same.plain.heads sends with
  | plain ok => exact False.elim ok
  | located sizes there =>
    obtain ⟨q, at_n'⟩ := getElem?_partner sizes at_n
    obtain rfl := same.alike.fits.one_place (there n v q at_n at_n') moved
    obtain ⟨kept, _, layers⟩ := Layered.linked all value (Ref.located_open mem) at_k
    obtain ⟨kept', _, layers'⟩ := Layered.linked all value' open_' at_k'
    have some := (Nat.zero_lt_of_lt (same.sound.reads _ (.head _) v
      (read.trans (.cell mem .here))).1).trans_eq
        (Layered.next_linking same.ordered le all value (Ref.located_open mem)).symm
    have some' := (Nat.zero_lt_of_lt (same.alike.fits.place_lt moved)).trans_eq
      (Layered.next_linking same.ordered' le' all value' open_').symm
    have regs := (forall₂_iff_getElem?.1 same.regs).2 _ e e' at_k at_k'
    have outs (ops : List (Op F)) (plain : (l.after (linking x k looks)).NoChain ops) :=
      Layered.outs_last (same.outs _ (Layered.noChain_append.2
        ⟨l.noChain_of_forall fun op mem => (quiet_linking all op mem).noChain, plain⟩))
    refine ⟨fun back lost => ?_, fun back lost => ?_⟩
    · obtain ⟨ops, plain, _, apart⟩ := Layered.apart_of_lost layers layers' kept kept' some' len regs
        at_n at_n' back lost
      exact apart (outs ops plain)
    · obtain ⟨ops, _, plain, apart⟩ := Layered.apart_of_lost layers' layers kept' kept some len.symm
        regs.symm at_n' at_n back lost
      exact apart (outs ops plain).symm

end Lost

/-! ## Which records have to stay -/

section Log

variable {m m' : Late F} {stays : ℕ → Prop} {now : ℕ → Option (Ref F)} {keeps : ℕ → Bool}
  {place back boundary : ℕ → ℕ} {next i j n v : ℕ} {e : Choice F} {own : ℕ} {t : Ref F} {f : F}
  {cells : List ℕ} {p : List (Op F)}

/-- The layer of an alternative. -/
theorem layersOf_at {takes : ℕ → ℕ → ℕ → ℕ → Bool} {log : Log F} :
    ∀ {top : ℕ} {live : List (Choice F)} {owns : List ℕ} {j : ℕ}, live[j]? = some e →
      owns[j]? = some own → ∃ t, (top :: live.map Choice.mark)[j]? = some t ∧
        (layersOf takes log top live owns)[j]? = some (layerOf takes log t e own)
  | _, [], _, _, which, _ => nomatch which
  | _, _ :: _, [], _, _, number => nomatch number
  | top, _ :: _, _ :: _, 0, which, number => by
    cases which
    cases number
    exact ⟨top, rfl, rfl⟩
  | _, q :: live, _ :: owns, j + 1, which, number =>
    layersOf_at (top := q.mark) (live := live) (owns := owns) (j := j) which number

/-- An alternative gives something back to a variable when the retry takes a record of it back. -/
theorem layerOf_back {takes : ℕ → ℕ → ℕ → ℕ → Bool} {log : Log F} {top : ℕ} :
    (layerOf takes log top e own).back v ≠ none ↔
      ∃ k record, ((log.take top).drop e.mark)[k]? = some record ∧ record.1 = v ∧
        takes e.mark own (e.mark + k) v = true := by
  refine Option.isSome_iff_ne_none.symm.trans (List.dlookup_isSome.trans ⟨fun mem => ?_, ?_⟩)
  · obtain ⟨record, chosen, rfl⟩ := List.mem_map.1 mem
    obtain ⟨k, at_k, taken⟩ := mem_selected.1 chosen
    exact ⟨k, record, at_k, rfl, taken⟩
  · rintro ⟨k, record, at_k, rfl, taken⟩
    exact List.mem_map_of_mem (mem_selected.2 ⟨k, at_k, taken⟩)

/-- The records of an alternative end where those of the next newer one begin. -/
theorem Machine.Nested.belonging {m : Machine F} (nested : m.Nested) (which : m.live[j]? = some e)
    (number : m.own[j]? = some own) {top : ℕ}
    (at_top : (m.heap.log.length :: m.live.map Choice.mark)[j]? = some top)
    (good : ℕ → (_ : ℕ) × Option (Ref F) → Prop) :
    (∃ k record, ((m.heap.log.take top).drop e.mark)[k]? = some record ∧ good (e.mark + k) record) ↔
      ∃ k record, Belongs m.live m.own k j e own ∧ m.heap.log[k]? = some record ∧ good k record := by
  constructor
  · rintro ⟨k, record, at_k, rest⟩
    obtain ⟨at_k, lt⟩ := getElem?_between.1 at_k
    exact ⟨_, record, ⟨which, number, Nat.le_add_right .., fun i lt' q at_q => lt.trans_le
      (le_of_descending nested.marks (Nat.succ_le_of_lt lt')
        (List.getElem?_map.trans (congrArg (Option.map Choice.mark) at_q)) at_top)⟩, at_k, rest⟩
  · rintro ⟨k, record, belongs, at_k, rest⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le belongs.above
    refine ⟨k, record, getElem?_between.2 ⟨at_k, ?_⟩, rest⟩
    cases j with
    | zero =>
      cases at_top
      exact (List.getElem?_eq_some_iff.1 at_k).1
    | succ j =>
      obtain ⟨q, at_j, rfl⟩ := List.getElem?_map.symm.trans at_top |> Option.map_eq_some_iff.1
      exact belongs.below j (Nat.lt_succ_self j) q at_j

/-- **What an alternative gives back**: to each variable that has a record which the notes would bring
back. -/
theorem Machine.Nested.back_layer (nested : m.toMachine.Nested) (which : m.live[j]? = some e)
    (number : m.own[j]? = some own) (v : ℕ) :
    ∃ l, m.layered.layers[j]? = some l ∧ (l.back v ≠ none ↔ ∃ k record,
      Belongs m.live m.own k j e own ∧ m.heap.log[k]? = some record ∧ record.1 = v ∧
        takenBack m.notes e.mark own k v = true) := by
  obtain ⟨top, at_top, at_j⟩ := layersOf_at (takes := takenBack m.notes) (log := m.heap.log)
    (top := m.heap.log.length) which number
  exact ⟨_, at_j, layerOf_back.trans (nested.belonging which number at_top
    fun k record => record.1 = v ∧ takenBack m.notes e.mark own k v = true)⟩

/-- **And after a collection**: to each variable that has a record left, if it lies below the bar or
below the number of the alternative. -/
theorem Machine.Nested.back_compact (nested : m.toMachine.Nested)
    (places : Places stays place back boundary m.next next)
    (left : ∀ (k : ℕ) record, m.heap.log[k]? = some record → keeps k = true → stays record.1)
    (which : m.live[j]? = some e) (number : m.own[j]? = some own) (stay : stays v) :
    ∃ l, (m.compact now keeps place back boundary next).layered.layers[j]? = some l ∧
      (l.back (place v) ≠ none ↔ v < max own m.bar ∧ ∃ k record, Belongs m.live m.own k j e own ∧
        m.heap.log[k]? = some record ∧ record.1 = v ∧ keeps k = true) := by
  let log' := compactLog (Ref.move place) keeps place 0 m.heap.log
  obtain ⟨top, at_top, _⟩ := layersOf_at (takes := takenBack m.notes) (log := m.heap.log)
    (top := m.heap.log.length) which number
  obtain ⟨top', at_top', at_j⟩ := layersOf_at (takes := takenBack []) (log := log')
    (top := log'.length)
    (List.getElem?_map.trans (congrArg (Option.map (Choice.compact m.heap.log keeps place)) which))
    (List.getElem?_map.trans (congrArg (Option.map fun b => boundary (max b m.bar)) number))
  have same : (compactLog (Ref.move place) keeps place 0 (m.heap.log.take top)).length = top' := by
    refine Option.some.inj (Eq.trans ?_ at_top')
    rw [marks_compact _ keeps place rfl, List.getElem?_map, at_top]
    rfl
  subst same
  have mark : (m.heap.log.length :: m.live.map Choice.mark)[j + 1]? = some e.mark :=
    List.getElem?_map.trans (congrArg (Option.map Choice.mark) which)
  have le : e.mark ≤ top := le_of_descending nested.marks (Nat.le_succ j) at_top mark
  have inside : top ≤ m.heap.log.length := le_of_descending nested.marks (Nat.zero_le j) rfl at_top
  refine ⟨_, at_j, layerOf_back.trans ?_⟩
  rw [show (Choice.compact m.heap.log keeps place e).mark =
    (compactLog (Ref.move place) keeps place 0 (m.heap.log.take e.mark)).length from rfl,
    compactLog_between _ le inside,
    ← nested.belonging which number at_top fun k record => record.1 = v ∧ keeps k = true]
  constructor
  · rintro ⟨_, moved, at_k, eq, taken⟩
    obtain ⟨k, record, at_k, keep, moves⟩ := mem_compactLog (List.mem_of_getElem? at_k)
    have eq := congrArg back (moves.trans eq)
    rw [places.inverse _ (left _ record (getElem?_between.1 at_k).1 keep),
      places.inverse v stay] at eq
    refine ⟨(places.level v stay _).2 ?_, k, record, at_k, eq, keep⟩
    exact (takenBack_iff.1 taken).resolve_right nofun
  · rintro ⟨lt, k, record, at_k, rfl, keep⟩
    have chosen : record ∈ selected (fun n _ => keeps n) e.mark
      ((m.heap.log.take top).drop e.mark) := mem_selected.2 ⟨k, at_k, keep⟩
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 (List.mem_map_of_mem chosen)
    exact ⟨i, _, at_i, rfl, takenBack_iff.2 (.inl ((places.level _ stay _).1 lt))⟩

/-- An alternative has as many registers after a collection as before. -/
theorem Machine.Nested.length_regs (nested : m.toMachine.Nested) :
    List.Forall₂ (fun e e' : Layer F => e.regs.length = e'.regs.length) m.layered.layers
      (m.compact now keeps place back boundary next).layered.layers := by
  refine forall₂_iff_getElem?.2 ⟨?_, fun j l l' at_j at_j' => ?_⟩
  · refine (length_layersOf nested.length).trans
      ((List.length_map _).symm.trans (length_layersOf ?_).symm)
    show (m.own.map _).length = (m.live.map _).length
    rw [List.length_map, List.length_map, nested.length]
  · obtain ⟨_, e, _, _, at_e, _, rfl⟩ := layersOf_getElem? at_j
    obtain ⟨_, e', _, _, at_e', _, rfl⟩ := layersOf_getElem? at_j'
    have at_e' : (m.live.map (Choice.compact m.heap.log keeps place))[j]? = some e' := at_e'
    rw [List.getElem?_map, at_e] at at_e'
    cases at_e'
    exact (List.length_map _).symm

/-- The registers of each reader are moved, and what lies below its frontier lies below it
afterwards. -/
theorem Machine.Nested.reader_compact (nested : m.toMachine.Nested)
    (places : Places stays place back boundary m.next next) (inside : j ≤ m.live.length) :
    ((m.compact now keeps place back boundary next).layered.reader j).regs =
        (m.layered.reader j).regs.map (Ref.move place) ∧
      ∀ v, stays v → v < (m.layered.reader j).next →
        place v < ((m.compact now keeps place back boundary next).layered.reader j).next := by
  cases j with
  | zero =>
    rw [Layered.reader, Layered.reader, View.reader_zero, View.reader_zero]
    exact ⟨rfl, fun v stay lt => ((places.level v stay m.next).1 lt).trans_le places.room⟩
  | succ j =>
    obtain ⟨e, at_e⟩ : ∃ e, m.live[j]? = some e := ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨own, at_own⟩ : ∃ own, m.own[j]? = some own :=
      ⟨_, List.getElem?_eq_getElem (nested.length ▸ inside)⟩
    obtain ⟨_, _, at_j⟩ := layersOf_at (takes := takenBack m.notes) (log := m.heap.log)
      (top := m.heap.log.length) at_e at_own
    obtain ⟨_, _, at_j'⟩ := layersOf_at (takes := takenBack [])
      (log := compactLog (Ref.move place) keeps place 0 m.heap.log)
      (top := (compactLog (Ref.move place) keeps place 0 m.heap.log).length)
      (List.getElem?_map.trans (congrArg (Option.map (Choice.compact m.heap.log keeps place)) at_e))
      (List.getElem?_map.trans (congrArg (Option.map fun b => boundary (max b m.bar)) at_own))
    have eq := View.reader_succ (bar := m.bar) (c := m.toState.view) at_j
    have eq' := View.reader_succ (bar := 0)
      (c := (m.compact now keeps place back boundary next).toState.view) at_j'
    refine ⟨(congrArg View.regs eq').trans
      (congrArg (fun c : View F => c.regs.map (Ref.move place)) eq).symm, fun v stay lt => ?_⟩
    exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le ((places.level v stay _).1
      (Nat.lt_of_lt_of_eq lt (congrArg View.next eq))) (Nat.le_max_left ..))
        (congrArg View.next eq').symm

/-- **A program that has gone back to a reader reads only what this reader or a newer one could get
at**, if this is so of what it has linked last. Then following variables ends in all that it reads, if
it ends for these readers. -/
theorem Late.Noted.went_back (noted : m.Noted) (allocated : m.layered.Allocated)
    (inside : j ≤ m.live.length) (ends : m.layered.ReadersEnd j)
    (back : m.layered.WentBack (m.layered.after p) i j)
    (known : ∀ r, (m.layered.after p).kept 0 = some r →
      r.Within (m.layered.Known j) (m.layered.Known j)) :
    Sound (m.layered.after p).state ∧ ∀ r, Reads (m.layered.after p).state r →
      r.Within (m.layered.Known j) (m.layered.Known j) := by
  have ready : (m.layered.after p).Allocated :=
    Late.layered_after noted p ▸ (Late.Run.of_run m p []).allocated noted allocated
  generalize m.layered.after p = d at back known ready ⊢
  have inside := inside.trans_eq (length_layersOf (takes := takenBack m.notes) (log := m.heap.log)
    (top := m.heap.log.length) noted.length).symm
  have gets := (Gets.covers m.bar m.toState.view m.layered.layers).closed j inside
  have wide {r : Ref F} (within : r.Within (m.layered.InReach j) (m.layered.InReach j)) :
      r.Within (m.layered.Known j) (m.layered.Known j) :=
    within.mono (fun _ got => ⟨j, Nat.le_refl j, got⟩) fun _ got _ => ⟨j, Nat.le_refl j, got⟩
  have closed : d.toView.Closed fun v => m.layered.Known j v ∧ Reads d.state (.var v) := by
    have reads := d.state.closed
    refine ⟨fun r mem => (wide (gets.regs r (back.regs ▸ mem))).and (reads.regs r mem),
      fun k r found => .and ?_ (reads.kept k r found), fun v r h lt found =>
        (noted.inOrder.known h.1 inside (back.store ▸ found)).and (reads.store v r h.2 lt found)⟩
    by_cases here : k = 0
    · exact known r (here ▸ found)
    · exact wide (gets.kept k r
        ((congrFun (View.reader_kept ..) k).trans ((back.kept k here).symm.trans found)))
  have within (r : Ref F) (read : Reads d.state r) :
      r.Within (m.layered.Known j) (m.layered.Known j) :=
    (closed.within (c := d.state) (fun v h => ready.reads h.2) read).mono (fun _ => And.left)
      fun _ _ => And.left
  refine ⟨.of_view (fun _ => ready.reads) fun r read => ?_, within⟩
  cases r with
  | var v =>
    cases within _ read with | var known =>
    show ∃ c t, Leads d.store (.var v) c t
    rw [back.store]
    exact ends.known noted.inOrder inside known
  | shared => exact ⟨_, _, .shared⟩
  | located => exact ⟨_, _, .located⟩

/-- **A collection after which the readers up to the number `n` find the same.** What they can get at
stays, and each of them finds it again, moved. No record is left of a variable that does not stay. And
following variables ends for every reader. -/
structure Late.FindsSame (m : Late F) (n : ℕ) (stays : ℕ → Prop) (now : ℕ → Option (Ref F))
    (keeps : ℕ → Bool) (place back boundary : ℕ → ℕ) (next : ℕ) : Prop where
  places : Places stays place back boundary m.next next
  left : ∀ (k : ℕ) record, m.heap.log[k]? = some record → keeps k = true → stays record.1
  stay : ∀ v, m.layered.Known n v → stays v
  found : ∀ j ≤ n, ∀ v, m.layered.Known j v →
    ((m.compact now keeps place back boundary next).layered.reader j).store (place v) =
      ((m.layered.reader j).store v).map (Ref.move place)
  ends : m.layered.ReadersEnd m.layered.layers.length

/-- **No program notices that the second machine has taken the place of the first**, unless it follows
variables without end. Then a test can show how many variables there are, and a collection changes
this (`Controls.circle_shows_frontier`). -/
def Late.Unnoticed (m m' : Late F) : Prop := ∀ ops, m.layered.Follows ops → m.outs ops = m'.outs ops

/-- **A collection that changes nothing for the readers is of this kind**, for all of them, and no
program notices it. So what is asked below is so for each collection of a run. -/
theorem Late.Noted.findsSame {reached : ℕ → Prop} (noted : m.Noted) (allocated : m.layered.Allocated)
    (places : Places stays place back boundary m.next next)
    (left : ∀ (k : ℕ) record, m.heap.log[k]? = some record → keeps k = true → stays record.1)
    (collected : m.layered.Collected (m.compact now keeps place back boundary next).layered stays
      reached place)
    (ends : m.layered.ReadersEnd m.layered.layers.length) (inside : n ≤ m.layered.layers.length) :
    m.FindsSame n stays now keeps place back boundary next ∧
      m.Unnoticed (m.compact now keeps place back boundary next) := by
  obtain ⟨length, kept, _⟩ := collected.reach allocated
  obtain ⟨_, _, _, _, _, level⟩ := collected.readers.readers
  have noted' := noted.compacted (now := now) (keeps := keeps) places
  refine ⟨⟨places, left, fun v ⟨k, _, got⟩ => (kept k v got).1, fun j le v known => ?_, ends⟩,
    fun ops follows => ?_⟩
  · have inside := le.trans inside
    clear le
    induction j with
    | zero =>
      obtain ⟨k, le, got⟩ := known
      obtain rfl := Nat.le_zero.1 le
      exact (kept 0 v got).2.2
    | succ j ih =>
      obtain ⟨k, le, got⟩ := known
      by_cases below : v < (m.layered.reader (j + 1)).next
      · exact (kept _ v (noted.inOrder.older got le inside below)).2.2
      · have newer : k ≤ j := by
          rcases Nat.lt_or_eq_of_le le with lt | rfl
          · exact Nat.le_of_lt_succ lt
          · exact (below (allocated _ v got)).elim
        rw [noted.inOrder.store_above inside (Nat.not_lt.1 below), noted'.inOrder.store_above
          (length ▸ inside) (Nat.not_lt.1 (mt (level j inside v (kept k v got).1).2 below))]
        exact ih ⟨k, newer, got⟩ (Nat.le_of_succ_le inside)
  · exact (Late.Run.outs_eq (.collect collected noted' .done) noted allocated follows).1.symm

/-- **Two machines in which the readers up to the number `n` find the same, moved.** What they can get
at keeps its order, and following variables ends there. -/
structure Late.SameFound (m m' : Late F) (n : ℕ) (place : ℕ → ℕ) : Prop where
  noted : m'.Noted
  length : m.layered.layers.length = m'.layered.layers.length
  order : ∀ v w, m.layered.Known n v → m.layered.Known n w → v < w → place v < place w
  next : ∀ j ≤ n, ∀ v, m.layered.Known n v → v < (m.layered.reader j).next →
    place v < (m'.layered.reader j).next
  store : ∀ j ≤ n, ∀ v, m.layered.Known j v →
    (m'.layered.reader j).store (place v) = ((m.layered.reader j).store v).map (Ref.move place)
  regs : ∀ j ≤ n, (m'.layered.reader j).regs = (m.layered.reader j).regs.map (Ref.move place)
  kept : ∀ k, m'.kept k = (m.kept k).map (Ref.move place)
  ends : m.layered.ReadersEnd n

theorem Late.FindsSame.sameFound (same : m.FindsSame n stays now keeps place back boundary next)
    (noted : m.Noted) (inside : n ≤ m.live.length) :
    m.SameFound (m.compact now keeps place back boundary next) n place where
  noted := noted.compacted same.places
  length := noted.toNested.length_regs.length_eq
  order v w known known' := same.places.order (same.stay v known) (same.stay w known')
  next _ le v known :=
    (noted.toNested.reader_compact same.places (le.trans inside)).2 v (same.stay v known)
  store := same.found
  regs _ le := (noted.toNested.reader_compact same.places (le.trans inside)).1
  kept _ := rfl
  ends j le := same.ends j ((le.trans inside).trans_eq (length_layersOf noted.length).symm)

/-- **The program `p` has gone back to the reader number `j` in both machines**, and what it has
linked last is the same in both, moved. -/
structure Late.BothBack (m m' : Late F) (place : ℕ → ℕ) (p : List (Op F)) (i j : ℕ) : Prop where
  goes : m.layered.GoesBack p j
  first : m.layered.WentBack (m.layered.after p) i j
  second : m'.layered.WentBack (m'.layered.after p) i j
  known : ∀ r, (m.layered.after p).kept 0 = some r →
    r.Within (m.layered.Known j) (m.layered.Known j)
  moved : (m'.layered.after p).kept 0 = ((m.layered.after p).kept 0).map (Ref.move place)

/-- **Then it finds the same in both.** -/
theorem Late.SameFound.both (same : m.SameFound m' n place) (noted : m.Noted)
    (allocated : m.layered.Allocated) (inside : n ≤ m.live.length) (le : i ≤ j) (le' : j ≤ n)
    (both : m.BothBack m' place p i j) :
    Sound (m.layered.after p).state ∧
      Alike {moved := fun v q => Reads (m.layered.after p).state (.var v) ∧ place v = q}
        (fun _ _ => False) (m.layered.after p).toView (m'.layered.after p).toView ∧
      ∀ r, Reads (m.layered.after p).state r →
        r.Within (m.layered.Known j) (m.layered.Known j) := by
  obtain ⟨_, at_j, at_j', known, moved⟩ := both
  obtain ⟨sound, within⟩ :=
    noted.went_back allocated (le'.trans inside) (fun k le => same.ends k (le.trans le')) at_j known
  generalize m.layered.after p = d at at_j moved sound within ⊢
  generalize m'.layered.after p = d' at at_j' moved ⊢
  have lt (v : ℕ) (read : Reads d.state (.var v)) : v < d.next :=
    (sound.reads _ (.head _) v read).1
  have got (v : ℕ) (read : Reads d.state (.var v)) : m.layered.Known j v := by
    cases within _ read with | var h => exact h
  have known (v : ℕ) (read : Reads d.state (.var v)) : m.layered.Known n v :=
    have ⟨k, le, got⟩ := got v read
    ⟨k, le.trans le', got⟩
  refine ⟨sound, View.Moved.alike ⟨fun v read _ => ?_, ?_, fun k => ?_⟩ d.state.closed lt
    (fun v read => ?_) fun v w read read' => same.order v w (known v read) (known w read'), within⟩
  · rw [at_j'.store, at_j.store]
    exact same.store j le' v (got v read)
  · rw [at_j'.regs, at_j.regs]
    exact same.regs j le'
  · by_cases here : k = 0
    · exact here ▸ moved
    · rw [at_j'.kept k here, at_j.kept k here]
      exact same.kept k
  · rw [at_j'.next]
    exact same.next i (le.trans le') v (known v read) ((lt v read).trans_eq at_j.next)

/-- **There is a program that brings to a reader what it can have**, in both machines. -/
theorem Late.SameFound.brings (same : m.SameFound m' n place) (noted : m.Noted)
    (allocated : m.layered.Allocated) (inside : n ≤ m.live.length) (has : m.layered.Has i j t)
    (le : j ≤ n) (open_ : t.fixed = false) :
    ∃ p, m.BothBack m' place p i j ∧ Reads (m.layered.after p).state t := by
  have length := same.length
  induction has with
  | @reads t at_i read whole =>
    have first := Layered.WentBack.start m.layered at_i
    have kept (m : Late F) (le : i ≤ m.layered.layers.length) :
        (m.layered.after (List.replicate i .retry)).kept = m.kept := by
      rw [m.layered.after_retries le]
      exact View.reader_kept ..
    refine ⟨_, ⟨.start m.layered i, first, .start _ (at_i.trans_eq length), fun r found => ?_, ?_⟩, ?_⟩
    · rw [kept m at_i] at found
      have within := ((Gets.covers m.bar m.toState.view m.layered.layers).closed i at_i).kept 0 r
        ((congrFun (View.reader_kept ..) 0).trans found)
      exact within.mono (fun _ got => ⟨i, Nat.le_refl i, got⟩) fun _ got _ => ⟨i, Nat.le_refl i, got⟩
    · rw [kept m at_i, kept _ (at_i.trans_eq length)]
      exact same.kept 0
    · rw [m.layered.after_retries at_i]
      exact read
  | @linked j k s t has lt at_k reaches whole ih =>
    have open_s : s.fixed = false := Bool.eq_false_iff.2 fun fixed =>
      Bool.false_ne_true (open_.symm.trans (reaches.fixed fixed))
    have le_j := (Nat.le_of_lt lt).trans le
    obtain ⟨p, both, read⟩ := ih le_j open_s
    obtain ⟨sound, alike, within⟩ := same.both noted allocated inside has.whole.1 le_j both
    have plain := plain_moved (F := F) fun v q => Reads (m.layered.after p).state (.var v) ∧
      place v = q
    obtain ⟨looks, x, all, value, only⟩ := get_read sound read
    have whole_s : Leads (m.layered.after p).store s [] s := both.first.store ▸ has.whole.2
    rw [show (m.layered.after p).state.deref s = s from whole_s.chase_eq (Nat.zero_le _)] at value
    obtain ⟨_, s', value', sends⟩ := alike.look plain sound all value
    obtain rfl := plain.eq_move (fun _ _ h => h.2.symm) s sends
    have ordered (m : Late F) (noted : m.Noted) : (m.layered.after p).InOrder :=
      Late.layered_after noted p ▸ (noted.after p).inOrder
    have first := both.first.link (ordered m noted) lt at_k all value open_s
    have second := both.second.link (ordered _ same.noted) lt (at_k.trans_eq length) all value'
      ((plain.fixed_eq s sends).1.symm.trans open_s)
    rw [← Layered.after_append] at first second
    have goes := both.goes.link lt at_k all fun z mem => (only z mem).imp
      (congrArg List.length both.first.regs).ge.trans fun ⟨r, at_z, reaches⟩ =>
        ⟨r, both.first.regs ▸ at_z, Bool.eq_false_iff.2 fun fixed =>
          Bool.false_ne_true (open_s.symm.trans (reaches.fixed fixed))⟩
    refine ⟨p ++ linking x (k - j) looks, ⟨goes, first.1, second.1, fun r found => ?_, ?_⟩, .inr
      ⟨0, s, first.2, (congrArg (Reaches · s t) first.1.store).mpr reaches⟩⟩
    · obtain rfl := Option.some.inj (first.2.symm.trans found)
      exact (within s read).mono (fun _ ⟨q, le, got⟩ => ⟨q, le.trans (Nat.le_of_lt lt), got⟩)
        fun _ ⟨q, le, got⟩ _ => ⟨q, le.trans (Nat.le_of_lt lt), got⟩
    · rw [first.2, second.2]
      rfl

/-- **And no program tells the machines apart from there on**, if none notices the collection. -/
theorem Late.FindsSame.arrives (same : m.FindsSame n stays now keeps place back boundary next)
    (noted : m.Noted) (allocated : m.layered.Allocated) (inside : n ≤ m.live.length)
    (has : m.layered.Has i n t) (open_ : t.fixed = false)
    (unnoticed : m.Unnoticed (m.compact now keeps place back boundary next)) :
    ∃ p, m.BothBack (m.compact now keeps place back boundary next) place p i n ∧
      Reads (m.layered.after p).state t ∧ t.Within (m.layered.Known n) (m.layered.Known n) ∧
      Layered.Untold {moved := fun v q => Reads (m.layered.after p).state (.var v) ∧ place v = q}
        (m.layered.after p)
        ((m.compact now keeps place back boundary next).layered.after p) := by
  have found := same.sameFound noted inside
  have noted' := found.noted
  obtain ⟨p, both, read⟩ := found.brings noted allocated inside has (Nat.le_refl n) open_
  obtain ⟨sound, alike, within⟩ :=
    found.both noted allocated inside has.whole.1 (Nat.le_refl n) both
  have ordered (m : Late F) (noted : m.Noted) : (m.layered.after p).InOrder :=
    Late.layered_after noted p ▸ (noted.after p).inOrder
  have regs := List.forall₂_drop n (noted.toNested.length_regs (now := now) (keeps := keeps)
    (place := place) (back := back) (boundary := boundary) (next := next))
  rw [← both.first.layers, ← both.second.layers] at regs
  refine ⟨p, both, read, within t read, ordered m noted, ordered _ noted', sound, alike,
    plain_moved _, regs, fun ops plain => Layered.outs_last ?_⟩
  rw [Late.layered_outs noted, Late.layered_outs noted']
  exact unnoticed _ (noted.follows_of_noChain allocated same.ends (Layered.noChain_append.2
    ⟨m.layered.noChain_of_forall fun op mem => (both.goes.quiet op mem).noChain, plain⟩))

/-- **What a newer reader can have, an older alternative has to find again.** A program can have the
free variable or the term `t` at the reader number `n`, and the reader number `j` is no newer. Take a
collection after which the readers up to the number `n` find the same. If no program notices the
collection, then no test tells apart what the reader number `j` finds before and after it, once `t` is
linked for it. Where following ends, this says that the variables that count match (`untold_iff`). -/
theorem Late.Noted.finds_again (noted : m.Noted) (allocated : m.layered.Allocated)
    (same : m.FindsSame n stays now keeps place back boundary next) (has : m.layered.Has i n t)
    (open_ : t.fixed = false) (le : n ≤ j) (inside : j ≤ m.live.length)
    (unnoticed : m.Unnoticed (m.compact now keeps place back boundary next)) :
    Untold (m.layered.finds i j t)
      ((m.compact now keeps place back boundary next).layered.finds i j (t.move place)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨p, both, read, _, alike⟩ :=
    same.arrives noted allocated (le.trans inside) has open_ unnoticed
  have inside := inside.trans_eq (length_layersOf (takes := takenBack m.notes) (log := m.heap.log)
    (top := m.heap.log.length) noted.length).symm
  obtain ⟨t', sends, untold⟩ := alike.finds_again (k := k) read (both.first.store ▸ has.whole.2)
    open_ (by
      rw [both.first.layers, List.length_drop]
      exact Nat.le_sub_of_add_le' inside)
  rw [both.first.finds inside,
    both.second.finds (inside.trans_eq noted.toNested.length_regs.length_eq)] at untold
  rwa [← alike.plain.eq_move (fun _ _ moved => moved.2.symm) t sends]

/-- **A record has to stay when the contents would not match without it.** A program can have the free
variable or the term `t` at the reader number `n`, and an alternative is older. Suppose that the
alternative gets no old content of the variable `v` back, and so finds in it what the next newer
reader finds. If a test tells this from what the alternative has to find in `t`, and no program
notices the collection, then the alternative still has a record of `v`. -/
theorem Late.Noted.record_stays (noted : m.Noted) (allocated : m.layered.Allocated)
    (same : m.FindsSame n stays now keeps place back boundary next) (has : m.layered.Has i n t)
    (open_ : t.fixed = false) (le : n ≤ j) (which : m.live[j]? = some e)
    (number : m.own[j]? = some own) (stay : stays v)
    (told : let m' := m.compact now keeps place back boundary next
      ¬ Untold (m.layered.finds i (j + 1) t) (State.with
        (m'.layered.finds i (j + 1) (t.move place)) (place v)
          ((m'.layered.reader j).store (place v))))
    (unnoticed : m.Unnoticed (m.compact now keeps place back boundary next)) :
    ∃ k record, Belongs m.live m.own k j e own ∧ m.heap.log[k]? = some record ∧ record.1 = v ∧
      keeps k = true := by
  by_contra none
  obtain ⟨e', at_j', back_iff⟩ :=
    noted.toNested.back_compact (now := now) same.places same.left which number stay
  have lost := not_not.1 fun some => none (back_iff.1 some).2
  have untold := noted.finds_again allocated same has open_ (le.trans (Nat.le_succ j))
    (List.getElem?_eq_some_iff.1 which).1 unnoticed
  refine told ?_
  have there : ((m.compact now keeps place back boundary next).layered.reader (j + 1)).store
      (place v) = ((m.compact now keeps place back boundary next).layered.reader j).store
        (place v) := by
    rw [Layered.reader, View.reader_succ at_j']
    show (e'.back _).getD _ = _
    rw [lost]
    rfl
  have unchanged : State.with
      ((m.compact now keeps place back boundary next).layered.finds i (j + 1) (t.move place)) (place v)
        (((m.compact now keeps place back boundary next).layered.reader j).store (place v)) =
      (m.compact now keeps place back boundary next).layered.finds i (j + 1) (t.move place) := by
    rw [← there]
    exact congrArg (fun σ => ({(m.compact now keeps place back boundary next).layered.finds i (j + 1)
      (t.move place) with heap := ⟨σ, []⟩} : State F)) (Function.update_eq_self ..)
  rw [unchanged]
  exact untold

/-- **Of a location a record stays exactly when the notes would bring one back.** A program can have a
term with the location `v` at the reader number `n`, and an alternative is older. Take a collection
after which the readers up to the number `n` find the same, and which no program notices. If the notes
would bring back a record of `v` that belongs to the alternative, then a record of `v` is left to it.
If they would bring back none, then none is left, unless `v` lies neither below the bar nor below the
number of the alternative. What `v` holds does not matter. -/
theorem Late.Noted.location_record_iff (noted : m.Noted) (allocated : m.layered.Allocated)
    (same : m.FindsSame n stays now keeps place back boundary next)
    (has : m.layered.Has i n (.located f cells)) (mem : v ∈ cells) (le : n ≤ j)
    (which : m.live[j]? = some e) (number : m.own[j]? = some own)
    (unnoticed : m.Unnoticed (m.compact now keeps place back boundary next)) :
    (∃ k record, Belongs m.live m.own k j e own ∧ m.heap.log[k]? = some record ∧ record.1 = v ∧
        takenBack m.notes e.mark own k v = true) ↔
      v < max own m.bar ∧ ∃ k record, Belongs m.live m.own k j e own ∧
        m.heap.log[k]? = some record ∧ record.1 = v ∧ keeps k = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨p, both, read, within, alike⟩ := same.arrives noted allocated
    (le.trans (Nat.le_of_lt (List.getElem?_eq_some_iff.1 which).1)) has (Ref.located_open mem)
      unnoticed
  have stay : stays v := by
    cases within with | located h => exact same.stay v (h v mem).1
  obtain ⟨l, at_j, before⟩ := noted.toNested.back_layer which number v
  obtain ⟨l', at_j', after⟩ :=
    noted.toNested.back_compact (now := now) same.places same.left which number stay
  rw [← before, ← after]
  exact alike.back_iff (k := k) ⟨read.trans (.cell mem .here), rfl⟩ read mem
    (by rw [both.first.layers, List.getElem?_drop]; exact at_j)
    (by rw [both.second.layers, List.getElem?_drop]; exact at_j')

end Log

end Mettapedia.Machines.AssignableArguments
