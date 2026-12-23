module

public import Mettapedia.Machines.AssignableArguments.CollectedRecords
public import Mettapedia.Machines.AssignableArguments.Indistinguishable

/-!
# A lost record shows

`Machine.Suffices` says what is enough to keep of a log. This is the other direction: a program
notices when a record is lost. The program may store for good what it likes, and this makes the
difference to `NeededRecords`. There a record is needed only if its alternative reads the variable by
itself. Here a newer reader has the variable. The program links it for good and goes back to the
alternative, which finds it in a global variable.

* `Late.Noted.finds_again`: **what a newer reader has, an older alternative has to find again.** No
  test tells what it finds there after a collection from what it would have found. So the variables
  that count match (`untold_iff`).
* `Late.Noted.record_stays`: hence a record of a variable has to stay for an alternative, when the
  contents that it finds without one do not match.
* `Late.Noted.location_record_stays`: **and the record of a location has to stay in any case**, when
  the notes would bring it back and a newer reader has a term with this location. The contents may be
  the same now, because the program can assign the location for good before the retry.

A collector may leave out such a record only if it leaves another one of the same variable to the
same alternative. `Layered.finds_again` and `Layered.lost_shows` say this of any two machines with
layers. Taken after a program, they speak of what a reader gets at only with the help of newer ones.

The two directions do not quite meet. What is enough also keeps the record of a bound variable to
which nothing leads but a register. No program can store such a variable, so only an alternative that
reads it by itself needs the record. It keeps all contents as they are, and not only up to a
matching. And of several records of one variable it keeps the oldest, also where a later one has the
same content.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F : Type u}

/-! ## Runs of the machine with layers -/

section Runs

variable {l l' : Layered F} {t r : Ref F} {bar i k n x : ℕ} {op : Op F} {looks ops : List (Op F)}

theorem Layered.after_append (l : Layered F) (first last : List (Op F)) :
    l.after (first ++ last) = (l.after first).after last := List.foldl_append

theorem Layered.outs_append (l : Layered F) (first last : List (Op F)) :
    l.outs (first ++ last) = l.outs first ++ (l.after first).outs last := by
  induction first generalizing l with
  | nil => rfl
  | cons op rest ih => exact congrArg (_ :: ·) (ih _)

theorem Layered.length_outs (l : Layered F) (ops : List (Op F)) :
    (l.outs ops).length = ops.length := by
  induction ops generalizing l with
  | nil => rfl
  | cons op rest ih => exact congrArg (· + 1) (ih _)

/-- A program that ends differently tells two machines apart. -/
theorem Layered.apart_of_last {first last : List (Op F)}
    (apart : (l.after first).outs last ≠ (l'.after first).outs last) :
    l.outs (first ++ last) ≠ l'.outs (first ++ last) := fun eq => by
  rw [l.outs_append, l'.outs_append] at eq
  exact apart (List.append_inj_right eq (by rw [l.length_outs, l'.length_outs]))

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

theorem View.le_reader_next (bar : ℕ) : ∀ (c : View F) (ls : List (Layer F)) (j : ℕ),
    bar ≤ c.next → bar ≤ (c.reader bar ls j).next
  | _, [], _, le | _, _ :: _, 0, le => le
  | c, e :: older, j + 1, _ =>
    View.le_reader_next bar (c.returned e (max e.own bar)) older j (Nat.le_max_right ..)

/-- When the bar goes up to the frontier of the reader number `i`, an older reader has the frontier
that it had, or this one. -/
theorem View.reader_next_raised {c c₁ : View F} {ls : List (Layer F)} (low : bar ≤ c.next)
    (le : i + k ≤ ls.length) (same : c₁.next = (c.reader bar ls i).next) :
    (c₁.reader (c.reader bar ls i).next (ls.drop i) k).next =
      max (c.reader bar ls i).next (c.reader bar ls (i + k)).next := by
  cases k with
  | zero =>
    rw [View.reader_zero, Nat.add_zero, Nat.max_self]
    exact same
  | succ k =>
    have at_k := List.getElem?_eq_getElem (l := ls) (show i + k < ls.length from le)
    have here := congrArg View.next (View.reader_succ (c := c₁) (bar := (c.reader bar ls i).next)
      (List.getElem?_drop.trans at_k))
    have there := congrArg View.next (View.reader_succ (c := c) (bar := bar) at_k)
    have bound := View.le_reader_next bar c ls i low
    refine here.trans (Eq.trans ?_ (congrArg (max _) there).symm)
    show max _ _ = max _ (max _ _)
    omega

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

/-- The program goes back to the reader number `i`, gets at something by `looks`, which it has in
register `x` then, makes it the value of the global variable 0, and goes back `k` times more. -/
def linking (i x k : ℕ) (looks : List (Op F)) : List (Op F) :=
  List.replicate i .retry ++ looks ++ [.put 0 x] ++ List.replicate k .retry

/-- **A reader links a term or a free variable for good.** The bar goes up to its frontier. -/
theorem Layered.after_linking (le : i + k ≤ l.layers.length) (all : ∀ op ∈ looks, Looks op)
    (value : (AssignableArguments.after (l.reader i).state looks).value x = some t)
    (open_ : t.fixed = false) :
    let c := l.reader i
    let c₁ : View F := {c with
      regs := (AssignableArguments.after c.state looks).regs
      kept := Function.update l.kept 0 (some t)}
    l.after (linking i x k looks) =
      {l with
        toView := c₁.reader c.next (l.layers.drop i) k
        layers := l.layers.drop (i + k)
        bar := c.next} := by
  intro c c₁
  obtain ⟨regs, looked⟩ := Looks.after all c.state
  have shows : c₁ = {c with
      regs := c.regs ++ regs, kept := Function.update c.kept 0 (some t)} := by
    show (⟨c.next, c.store, (AssignableArguments.after c.state looks).regs,
      Function.update l.kept 0 (some t)⟩ : View F) = _
    rw [looked, show c.kept = l.kept from View.reader_kept ..]
    rfl
  let d : Layered F :=
    ⟨{c with regs := c.regs ++ regs}, l.layers.drop i, l.bar, l.rule, l.tidy⟩
  have there : l.after (List.replicate i .retry ++ looks) = d := by
    rw [l.after_append, l.after_retries (Nat.le_of_add_right_le le), Layered.after_looks all]
    show (⟨(AssignableArguments.after c.state looks).view, _, _, _, _⟩ : Layered F) = _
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
  have linked : d.step (.put 0 x) = ⟨c₁, l.layers.drop i, c.next, l.rule, l.tidy⟩ := by
    rw [(d.step_of_free (op := .put 0 x) id).2, raises, put, shows]
    rfl
  rw [linking, Layered.after_append, Layered.after_append, there]
  show (d.step (.put 0 x)).after _ = _
  rw [linked, Layered.after_retries _ (by rw [List.length_drop]; omega), List.drop_drop]

/-- The global variable holds it then, and the next alternative is the one number `i + k`. -/
theorem Layered.linked {e : Layer F} (all : ∀ op ∈ looks, Looks op)
    (value : (AssignableArguments.after (l.reader i).state looks).value x = some t)
    (open_ : t.fixed = false) (at_j : l.layers[i + k]? = some e) :
    (l.after (linking i x k looks)).kept 0 = some t ∧
      (∃ older, (l.after (linking i x k looks)).layers = e :: older) ∧
      (l.reader i).next ≤ (l.after (linking i x k looks)).next := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 at_j
  rw [l.after_linking (Nat.le_of_lt lt) all value open_]
  exact ⟨(congrFun (View.reader_kept ..) 0).trans
    (show Function.update l.kept 0 (some t) 0 = _ from Function.update_self ..),
    ⟨_, List.drop_eq_getElem_cons lt⟩, View.le_reader_next _ _ _ _ (Nat.le_refl _)⟩

/-! ### Tests of what is linked -/

/-- The same test of registers that stand `q` places higher. -/
def Op.higher (q : ℕ) : Op F → Op F
  | .arg x i => .arg (q + x) i
  | .look x => .look (q + x)
  | .same x y => .same (q + x) (q + y)
  | .older x y => .older (q + x) (q + y)
  | .assign undone x i y => .assign undone (q + x) i (y.map (q + ·))
  | op => op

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

/-- **What the reader number `j` finds when the reader number `i` has linked `t` for it.** The global
variable 0 holds `t`. No register is in use here, and no alternative is left. -/
def Layered.finds (l : Layered F) (i j : ℕ) (t : Ref F) : State F where
  next := max (l.reader i).next (l.reader j).next
  heap := ⟨(l.reader j).store, []⟩
  kept := Function.update l.kept 0 (some t)

/-- **The tests say what it finds.** -/
theorem Layered.outs_linking (low : l.bar ≤ l.next) (le : i + k ≤ l.layers.length)
    (all : ∀ op ∈ looks, Looks op)
    (value : (AssignableArguments.after (l.reader i).state looks).value x = some t)
    (open_ : t.fixed = false) (tests : ∀ op ∈ ops, op.Tests) :
    (l.after (linking i x k looks)).outs
      (ops.map (.higher (l.after (linking i x k looks)).regs.length)) =
        AssignableArguments.outs (l.finds i (i + k) t) ops := by
  let c₁ : View F := {l.reader i with
    regs := (AssignableArguments.after (l.reader i).state looks).regs
    kept := Function.update l.kept 0 (some t)}
  have eq := l.after_linking le all value open_
  generalize l.after (linking i x k looks) = d at eq
  have free : ∀ op ∈ ops.map (Op.higher d.regs.length), ¬ op.Controls := by
    intro op mem
    obtain ⟨test, among, rfl⟩ := List.mem_map.1 mem
    cases tests test among <;> exact id
  have view : d.toView = ⟨max (l.reader i).next (l.reader (i + k)).next, (l.reader (i + k)).store,
      d.regs ++ [], Function.update l.kept 0 (some t)⟩ := by
    rw [List.append_nil]
    refine congr (congr (congrArg₂ View.mk ?_ ?_) rfl) ?_
    · rw [eq]
      exact View.reader_next_raised (c₁ := c₁) low le rfl
    · rw [eq]
      exact (View.reader_store _ _ (c := l.reader i) (c' := c₁) rfl _ _).trans
        (congrArg View.store (View.reader_add _ _ _ i k (Nat.le_of_add_right_le le)).symm)
    · rw [eq]
      exact View.reader_kept _ c₁ _ _
  rw [(Layered.run_of_free (c := {l.finds i (i + k) t with regs := d.regs ++ []}) view free).1]
  exact outs_higher tests (l.finds i (i + k) t) d.regs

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

/-! ## Two machines with a reader that finds the same -/

section Linked

variable {l l' : Layered F} {m : Moves F} {c c' : View F} {t : Ref F} {i j k x : ℕ}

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

/-- **One program links the same in both machines**, and leaves them with as many registers. -/
theorem Layered.both_linked
    (allocated : ∀ v, Reads (l.reader i).state (.var v) → v < (l.reader i).next)
    (ends : Ends (l.reader i).state) (alike : Alike m (fun _ _ => False) (l.reader i) (l'.reader i))
    (plain : m.Plain fun _ _ => False)
    (regs : List.Forall₂ (fun e e' : Layer F => e.regs.length = e'.regs.length) l.layers l'.layers)
    (read : Reads (l.reader i).state t) (whole : Leads (l.reader i).store t [] t)
    (open_ : t.fixed = false) (le : i + k ≤ l.layers.length) :
    ∃ looks x t', (∀ op ∈ looks, Looks op) ∧
      (AssignableArguments.after (l.reader i).state looks).value x = some t ∧
      (AssignableArguments.after (l'.reader i).state looks).value x = some t' ∧
      t'.fixed = false ∧ m.Sends (fun _ _ => False) t t' ∧
      (l.after (linking i x k looks)).regs.length =
        (l'.after (linking i x k looks)).regs.length := by
  have sound := Sound.of_view allocated ends
  obtain ⟨looks, x, all, value⟩ := get_read sound read
  rw [show (l.reader i).state.deref t = t from whole.chase_eq (Nat.zero_le _)] at value
  obtain ⟨len, t', value', sends⟩ := alike.look plain sound all value
  have open_' : t'.fixed = false := (plain.fixed_eq t sends).1.symm.trans open_
  refine ⟨looks, x, t', all, value, value', open_', sends, ?_⟩
  rw [l.after_linking le all value open_, l'.after_linking (regs.length_eq ▸ le) all value' open_']
  exact View.length_reader_regs (List.forall₂_drop i regs) len k

/-- **What a newer reader has, each older one has to find again.** The reader number `i` finds the
same in both machines, and it has the free variable or the term `t`. If no program tells the machines
apart, then no test tells apart what an older reader finds, once `t` is linked for it. -/
theorem Layered.finds_again (low : l.bar ≤ l.next) (low' : l'.bar ≤ l'.next)
    (allocated : ∀ v, Reads (l.reader i).state (.var v) → v < (l.reader i).next)
    (ends : Ends (l.reader i).state) (alike : Alike m (fun _ _ => False) (l.reader i) (l'.reader i))
    (plain : m.Plain fun _ _ => False)
    (regs : List.Forall₂ (fun e e' : Layer F => e.regs.length = e'.regs.length) l.layers l'.layers)
    (read : Reads (l.reader i).state t) (whole : Leads (l.reader i).store t [] t)
    (open_ : t.fixed = false) (le : i ≤ j) (inside : j ≤ l.layers.length)
    (unnoticed : ∀ ops, l.outs ops = l'.outs ops) :
    ∃ t', m.Sends (fun _ _ => False) t t' ∧ Untold (l.finds i j t) (l'.finds i j t') := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨looks, x, t', all, value, value', open_', sends, len⟩ :=
    Layered.both_linked allocated ends alike plain regs read whole open_ inside
  refine ⟨t', sends, fun ops tests => ?_⟩
  rw [← Layered.outs_linking low inside all value open_ tests,
    ← Layered.outs_linking low' (regs.length_eq ▸ inside) all value' open_' tests, ← len]
  have eq := unnoticed (linking i x k looks ++
    ops.map (.higher (l.after (linking i x k looks)).regs.length))
  rw [l.outs_append, l'.outs_append] at eq
  exact List.append_inj_right eq (by rw [l.length_outs, l'.length_outs])

end Linked

/-! ## A change of a location that no longer comes back -/

section Lost

variable {l l' d d' : Layered F} {m : Moves F} {e e' : Layer F} {older older' : List (Layer F)}
  {t r : Ref F} {f : F} {cells places : List ℕ} {i j n v p : ℕ}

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
  have assign : d₃.step (.assign false regs.length n
      (if bound then some (regs.length + 1) else none)) =
      ⟨⟨next, Function.update store v (assigned f bound), regs ++ [t] ++ [k],
        Function.update keeps 0 (some t)⟩, ls, next, rule, tidy⟩ := by
    have value := at_t d₃.state (by simp [d₃, View.state])
    have constant : d₃.state.value (regs.length + 1) = some k :=
      value_of_ended (by simp [d₃, View.state]) .located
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
  exact ⟨regs ++ [t] ++ [k], (steps _).trans (by rw [get, put, build, assign])⟩

/-- What the argument shows, when the program has assigned it and has gone back. -/
theorem Layered.outs_assigned (layers : d.layers = e :: older)
    (kept : d.kept 0 = some (.located f cells)) (at_n : cells[n]? = some v) (bound : Bool) :
    let σ : ℕ → Option (Ref F) := fun w =>
      (e.back w).getD (Function.update d.store v (assigned f bound) w)
    (d.after (assignKept f d.regs.length n bound)).outs (lookBack n e.regs.length) =
      [.ok, .ok, .ok,
        shown (chase σ (max e.own d.next) (chase σ (max e.own d.next) (.var v)))] := by
  intro σ
  obtain ⟨regs, eq⟩ := Layered.after_assignKept kept at_n bound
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
    (back : e.back v ≠ none) (lost : e'.back p = none) : ∃ ops, d.outs ops ≠ d'.outs ops := by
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
  have differ : ∀ {a b : Out F}, a ≠ b → [Out.ok, .ok, .ok, a] ≠ [.ok, .ok, .ok, b] :=
    fun ne eq => ne (by simpa using eq)
  by_cases free : shown (chase σ (max e.own d.next) (chase σ (max e.own d.next) (.var v))) = .free
  · refine ⟨_, Layered.apart_of_last (first := assignKept f d.regs.length n true)
      (last := lookBack n e.regs.length) ?_⟩
    rw [one, two, free]
    exact differ nofun
  · refine ⟨_, Layered.apart_of_last (first := assignKept f d.regs.length n false)
      (last := lookBack n e.regs.length) ?_⟩
    rw [one, two]
    exact differ free

/-- **A change of a location that a retry no longer takes back shows.** A reader, the one with the
number `i`, reads a term with the location `v`. The retry of an alternative that is older than this
reader takes back the change of `v`. Now take a machine in which the reader finds the same, and `v` is
`p` there. If the retry does not take back a change of `p`, some program tells the two machines apart.
The contents of `v` and `p` do not matter. -/
theorem Layered.lost_shows
    (allocated : ∀ v, Reads (l.reader i).state (.var v) → v < (l.reader i).next)
    (ends : Ends (l.reader i).state) (alike : Alike m (fun _ _ => False) (l.reader i) (l'.reader i))
    (plain : m.Plain fun _ _ => False) (moved : m.moved v p)
    (regs : List.Forall₂ (fun e e' : Layer F => e.regs.length = e'.regs.length) l.layers l'.layers)
    (read : Reads (l.reader i).state (.located f cells)) (mem : v ∈ cells)
    (le : i ≤ j) (at_j : l.layers[j]? = some e) (back : e.back v ≠ none)
    (at_j' : l'.layers[j]? = some e') (lost : e'.back p = none) :
    ∃ ops, l.outs ops ≠ l'.outs ops := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨n, at_n⟩ := List.mem_iff_getElem?.1 mem
  have open_ : (Ref.located f cells).fixed = false := by
    cases cells with
    | nil => cases mem
    | cons => rfl
  obtain ⟨looks, x, t', all, value, value', open_', sends, len⟩ :=
    Layered.both_linked allocated ends alike plain regs read .located open_
      (Nat.le_of_lt (List.getElem?_eq_some_iff.1 at_j).1)
  cases plain.heads sends with
  | plain ok => exact False.elim ok
  | located same there =>
    obtain ⟨q, at_n'⟩ := getElem?_partner same at_n
    obtain rfl := alike.fits.one_place (there n v q at_n at_n') moved
    obtain ⟨kept, ⟨_, layers⟩, _⟩ := Layered.linked all value open_ at_j
    obtain ⟨kept', ⟨_, layers'⟩, le'⟩ := Layered.linked all value' open_' at_j'
    obtain ⟨ops, apart⟩ := Layered.apart_of_lost layers layers' kept kept'
      ((Nat.zero_lt_of_lt (alike.fits.place_lt moved)).trans_le le') len
      ((forall₂_iff_getElem?.1 regs).2 _ e e' at_j at_j') at_n at_n' back lost
    exact ⟨_, Layered.apart_of_last apart⟩

end Lost

/-! ## Which records have to stay -/

section Log

variable {m : Late F} {stays : ℕ → Prop} {now : ℕ → Option (Ref F)} {keeps : ℕ → Bool}
  {place back boundary : ℕ → ℕ} {next i j v : ℕ} {e : Choice F} {own : ℕ} {t : Ref F} {f : F}
  {cells : List ℕ}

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

/-- A record lies below the end of the records of its alternative. -/
theorem Belongs.lt_top {live : List (Choice F)} {owns : List ℕ} {log : Log F} {k top : ℕ}
    {record : (_ : ℕ) × Option (Ref F)} (belongs : Belongs live owns k j e own)
    (at_k : log[k]? = some record) (at_top : (log.length :: live.map Choice.mark)[j]? = some top) :
    k < top := by
  cases j with
  | zero =>
    cases at_top
    exact (List.getElem?_eq_some_iff.1 at_k).1
  | succ j =>
    obtain ⟨q, at_j, rfl⟩ := List.getElem?_map.symm.trans at_top |> Option.map_eq_some_iff.1
    exact belongs.below j (Nat.lt_succ_self j) q at_j

/-- An alternative gives something back to a variable that has a record which the retry takes back. -/
theorem layerOf_back {takes : ℕ → ℕ → ℕ → ℕ → Bool} {live : List (Choice F)} {owns : List ℕ}
    {log : Log F} {top : ℕ} (at_top : (log.length :: live.map Choice.mark)[j]? = some top)
    (taken : ∃ k record, Belongs live owns k j e own ∧ log[k]? = some record ∧ record.1 = v ∧
      takes e.mark own k v = true) : (layerOf takes log top e own).back v ≠ none := by
  obtain ⟨k, record, belongs, at_k, rfl, taken⟩ := taken
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le belongs.above
  exact Option.isSome_iff_ne_none.1 (List.dlookup_isSome.2 (List.mem_map_of_mem
    (mem_selected.2 ⟨n, getElem?_between.2 ⟨at_k, belongs.lt_top at_k at_top⟩, taken⟩)))

/-- After a collection an alternative gives nothing back to the place of `v`, if none of its records
is left that goes there. -/
theorem Machine.Nested.lost_layer (nested : m.toMachine.Nested) (which : m.live[j]? = some e)
    (number : m.own[j]? = some own)
    (lost : ∀ k record, Belongs m.live m.own k j e own → m.heap.log[k]? = some record →
      keeps k = true → place record.1 ≠ place v) :
    ∃ e', (m.compact now keeps place back boundary next).layered.layers[j]? = some e' ∧
      e'.back (place v) = none := by
  let log' := compactLog keeps place 0 m.heap.log
  obtain ⟨top, at_top, _⟩ := layersOf_at (takes := takenBack m.notes) (log := m.heap.log)
    (top := m.heap.log.length) which number
  obtain ⟨top', at_top', at_j⟩ := layersOf_at (takes := takenBack []) (log := log')
    (top := log'.length)
    (List.getElem?_map.trans (congrArg (Option.map (Choice.compact m.heap.log keeps place)) which))
    (List.getElem?_map.trans (congrArg (Option.map fun b => boundary (max b m.bar)) number))
  refine ⟨_, at_j, not_not.1 fun some => ?_⟩
  have same : (compactLog keeps place 0 (m.heap.log.take top)).length = top' := by
    refine Option.some.inj (Eq.trans ?_ at_top')
    rw [marks_compact, List.getElem?_map, at_top]
    rfl
  subst same
  have mark : (m.heap.log.length :: m.live.map Choice.mark)[j + 1]? = Option.some e.mark :=
    List.getElem?_map.trans (congrArg (Option.map Choice.mark) which)
  have le : e.mark ≤ top := le_of_descending nested.marks (Nat.le_succ j) at_top mark
  have inside : top ≤ m.heap.log.length := le_of_descending nested.marks (Nat.zero_le j) rfl at_top
  obtain ⟨old, found⟩ := Option.ne_none_iff_exists'.1 some
  obtain ⟨n, at_n, _⟩ := mem_selected.1 (List.of_mem_dlookup found)
  have mem := List.mem_of_getElem? at_n
  rw [show (Choice.compact m.heap.log keeps place e).mark =
    (compactLog keeps place 0 (m.heap.log.take e.mark)).length from rfl,
    compactLog_between _ le inside] at mem
  obtain ⟨k, record, at_k, keep, eq⟩ := mem_compactLog mem
  obtain ⟨at_k, lt⟩ := getElem?_between.1 at_k
  exact lost _ record ⟨which, number, Nat.le_add_right .., fun k' lt' q at_q => Nat.lt_of_lt_of_le lt
    (le_of_descending nested.marks (Nat.succ_le_of_lt lt')
      (List.getElem?_map.trans (congrArg (Option.map Choice.mark) at_q)) at_top)⟩ at_k keep eq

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

/-- **A collection after which the reader number `i` finds the same.** What it reads stays, moved.
And no record is left of a variable that does not stay. -/
structure Late.FindsSame (m : Late F) (i : ℕ) (stays : ℕ → Prop) (now : ℕ → Option (Ref F))
    (keeps : ℕ → Bool) (place back boundary : ℕ → ℕ) (next : ℕ) : Prop where
  places : Places stays place back boundary m.next next
  left : ∀ (k : ℕ) record, m.heap.log[k]? = some record → keeps k = true → stays record.1
  allocated : ∀ w, Reads (m.layered.reader i).state (.var w) → w < (m.layered.reader i).next
  ends : Ends (m.layered.reader i).state
  stay : ∀ w, Reads (m.layered.reader i).state (.var w) → stays w
  moved : View.Moved (fun w => Reads (m.layered.reader i).state (.var w)) place
    (m.layered.reader i) ((m.compact now keeps place back boundary next).layered.reader i)

theorem Late.FindsSame.alike (same : m.FindsSame i stays now keeps place back boundary next)
    (nested : m.toMachine.Nested) (inside : i ≤ m.live.length) :
    Alike {moved := fun w p => Reads (m.layered.reader i).state (.var w) ∧ place w = p}
      (fun _ _ => False) (m.layered.reader i)
      ((m.compact now keeps place back boundary next).layered.reader i) := by
  refine same.moved.alike (m.layered.reader i).state.closed same.allocated (fun w read => ?_)
    fun w w' read read' => same.places.order (same.stay w read) (same.stay w' read')
  have lt := same.allocated w read
  have level := same.places.level w (same.stay w read)
  have room := same.places.room
  clear same read
  cases i with
  | zero =>
    rw [Layered.reader, View.reader_zero] at lt ⊢
    exact Nat.lt_of_lt_of_le ((level m.next).1 lt) room
  | succ i =>
    obtain ⟨e, at_e⟩ : ∃ e, m.live[i]? = some e := ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨own, at_own⟩ : ∃ own, m.own[i]? = some own :=
      ⟨_, List.getElem?_eq_getElem (nested.length ▸ inside)⟩
    obtain ⟨_, _, at_i⟩ := layersOf_at (takes := takenBack m.notes) (log := m.heap.log)
      (top := m.heap.log.length) at_e at_own
    obtain ⟨_, _, at_i'⟩ := layersOf_at (takes := takenBack [])
      (log := compactLog keeps place 0 m.heap.log)
      (top := (compactLog keeps place 0 m.heap.log).length)
      (List.getElem?_map.trans (congrArg (Option.map (Choice.compact m.heap.log keeps place)) at_e))
      (List.getElem?_map.trans (congrArg (Option.map fun b => boundary (max b m.bar)) at_own))
    have front := congrArg View.next (View.reader_succ (bar := m.bar) (c := m.toState.view) at_i)
    have front' := congrArg View.next (View.reader_succ (bar := 0)
      (c := (m.compact now keeps place back boundary next).toState.view) at_i')
    exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le
      ((level _).1 (Nat.lt_of_lt_of_eq lt front)) (Nat.le_max_left ..)) front'.symm

/-- **What a newer reader has, an older alternative has to find again.** The reader number `i` has the
free variable or the term `t`, and the reader number `j` is older. Take a collection after which the
reader number `i` finds the same. If no program notices the collection, then no test tells apart what
the reader number `j` finds before and after it, once `t` is linked for it. Where following ends, this
says that the variables that count match (`untold_iff`). -/
theorem Late.Noted.finds_again (noted : m.Noted)
    (same : m.FindsSame i stays now keeps place back boundary next)
    (read : Reads (m.layered.reader i).state t) (whole : Leads (m.layered.reader i).store t [] t)
    (open_ : t.fixed = false) (le : i ≤ j) (inside : j ≤ m.live.length)
    (unnoticed : ∀ ops, m.outs ops = (m.compact now keeps place back boundary next).outs ops) :
    Untold (m.layered.finds i j t)
      ((m.compact now keeps place back boundary next).layered.finds i j (t.move place)) := by
  have nested := noted.toNested
  have noted' := noted.compacted (now := now) (keeps := keeps) same.places
  obtain ⟨t', sends, untold⟩ := Layered.finds_again noted.bar noted'.bar same.allocated same.ends
    (same.alike nested (le.trans inside)) (plain_moved _) nested.length_regs read whole open_ le
    (inside.trans_eq (length_layersOf nested.length).symm) fun ops => by
      rw [Late.layered_outs noted, Late.layered_outs noted']
      exact unnoticed ops
  rwa [← (plain_moved _).eq_move (fun _ _ moved => moved.2.symm) t sends]

/-- **A record has to stay when the contents would not match without it.** The reader number `i` has
the free variable or the term `t`, and an alternative is older. Suppose that the alternative gets no
old content of the variable `v` back, and so finds in it what the next newer reader finds. If a test
tells this from what the alternative has to find in `t`, and no program notices the collection, then
the alternative still has a record of `v`. -/
theorem Late.Noted.record_stays (noted : m.Noted)
    (same : m.FindsSame i stays now keeps place back boundary next)
    (read : Reads (m.layered.reader i).state t) (whole : Leads (m.layered.reader i).store t [] t)
    (open_ : t.fixed = false) (le : i ≤ j) (which : m.live[j]? = some e)
    (number : m.own[j]? = some own) (stay : stays v)
    (told : let m' := m.compact now keeps place back boundary next
      ¬ Untold (m.layered.finds i (j + 1) t) (State.with
        (m'.layered.finds i (j + 1) (t.move place)) (place v)
          ((m'.layered.reader j).store (place v))))
    (unnoticed : ∀ ops, m.outs ops = (m.compact now keeps place back boundary next).outs ops) :
    ∃ k record, Belongs m.live m.own k j e own ∧ m.heap.log[k]? = some record ∧ record.1 = v ∧
      keeps k = true := by
  by_contra none
  obtain ⟨e', at_j', lost⟩ := noted.toNested.lost_layer (now := now) (back := back)
    (boundary := boundary) (next := next) which number fun k record belongs at_k keep eq => by
      have eq := congrArg back eq
      rw [same.places.inverse _ (same.left k record at_k keep), same.places.inverse v stay] at eq
      exact none ⟨k, record, belongs, at_k, eq, keep⟩
  have untold := noted.finds_again same read whole open_ (le.trans (Nat.le_succ j))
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

/-- **The record of a location has to stay in any case.** The reader number `i` has a term with the
location `v`. An older alternative would take back a change of `v`, by the notes. Take a collection
after which this reader finds the same. If no program notices the collection, then the alternative
still has a record of `v`. What `v` holds does not matter. -/
theorem Late.Noted.location_record_stays (noted : m.Noted)
    (same : m.FindsSame i stays now keeps place back boundary next)
    (read : Reads (m.layered.reader i).state (.located f cells)) (mem : v ∈ cells) (le : i ≤ j)
    (taken : ∃ k record, Belongs m.live m.own k j e own ∧ m.heap.log[k]? = some record ∧
      record.1 = v ∧ takenBack m.notes e.mark own k v = true)
    (unnoticed : ∀ ops, m.outs ops = (m.compact now keeps place back boundary next).outs ops) :
    ∃ k record, Belongs m.live m.own k j e own ∧ m.heap.log[k]? = some record ∧ record.1 = v ∧
      keeps k = true := by
  by_contra none
  have ⟨_, _, belongs, _⟩ := taken
  have nested := noted.toNested
  have read_v := read.trans (.cell mem .here)
  obtain ⟨top, at_top, at_j⟩ := layersOf_at (takes := takenBack m.notes) (log := m.heap.log)
    (top := m.heap.log.length) belongs.which belongs.number
  obtain ⟨e', at_j', lost⟩ := nested.lost_layer (now := now) (back := back) (boundary := boundary)
    (next := next) belongs.which belongs.number fun k record belongs at_k keep eq => by
      have eq := congrArg back eq
      rw [same.places.inverse _ (same.left k record at_k keep),
        same.places.inverse v (same.stay v read_v)] at eq
      exact none ⟨k, record, belongs, at_k, eq, keep⟩
  have inside := (List.getElem?_eq_some_iff.1 belongs.which).1
  obtain ⟨ops, apart⟩ := Layered.lost_shows same.allocated same.ends
    (same.alike nested (le.trans (Nat.le_of_lt inside))) (plain_moved _) ⟨read_v, rfl⟩
    nested.length_regs read mem le at_j (layerOf_back at_top taken) at_j' lost
  rw [Late.layered_outs noted, Late.layered_outs (noted.compacted same.places)] at apart
  exact apart (unnoticed ops)

/-- What the computation reads is found again when it keeps its contents. -/
theorem Late.moved_reads (inverse : ∀ v, Reads m.toState (.var v) → back (place v) = v)
    (same : ∀ v, Reads m.toState (.var v) → now v = m.heap.store v) :
    View.Moved (fun v => Reads (m.layered.reader 0).state (.var v)) place (m.layered.reader 0)
      ((m.compact now keeps place back boundary next).layered.reader 0) := by
  rw [Layered.reader, Layered.reader, View.reader_zero, View.reader_zero]
  refine ⟨fun v read _ => ?_, rfl, fun _ => rfl⟩
  show (now (back (place v))).map _ = _
  rw [inverse v read, same v read]
  rfl

end Log

end Mettapedia.Machines.AssignableArguments
