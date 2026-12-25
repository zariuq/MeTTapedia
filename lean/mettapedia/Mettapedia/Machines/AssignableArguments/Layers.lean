module

public import Mettapedia.Machines.AssignableArguments.Frontier

/-!
# What each open alternative gives back

A retry restores the registers of its alternative and takes back changes that were made since the
save. `Layered` is a machine without a log. In its place each open alternative has a `Layer`, which
says for each variable whether the retry takes back its change, and what it held before.

`Carried` relates two such machines whose readers find the same: the computation now, and each
alternative after its retry. It is one relation for all in which two machines may differ without a
program noticing.

* The variables have other numbers, in the same order, or a bound one has given way to its value.
* One machine has dropped records that the other still has, or it decides at the retry.
* The frontier of one is higher, or its bar stands elsewhere.
* The terms of some functors have locations in one and none in the other, as long as no operation
  asks for them.

Each operation keeps the relation (`Carried.step`). So two such machines give the same outputs in
every program, whatever it stores for good, if following variables ends and their bars go up at the
same operations (`Carried.outs_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F C : Type u}

/-! ## The machine with layers -/

/-- What the computation reads: the frontier, the contents of the variables, the registers and the
kept values. -/
structure View (F : Type u) where
  next : ℕ := 0
  store : ℕ → Option (Ref F) := fun _ => none
  regs : List (Ref F) := []
  kept : ℕ → Option (Ref F) := fun _ => none

/-- What a state shows, but for its log, its alternatives and its locations. -/
def State.view (c : State F) : View F := ⟨c.next, c.heap.store, c.regs, c.kept⟩

/-- A state that shows this, without records and alternatives. -/
def View.state (c : View F) : State F :=
  {next := c.next, heap := ⟨c.store, []⟩, regs := c.regs, kept := c.kept}

/-- **What an open alternative gives back**: its registers, and the old content of each variable
whose change since the save it takes back. A content is what a variable refers to, or this with
something more, as a mark. -/
structure Layer (F : Type u) (C : Type u := Ref F) where
  regs : List (Ref F)
  /-- The frontier at the save. -/
  own : ℕ
  /-- The old content of a variable, if the retry takes back its change. -/
  back : ℕ → Option (Option C)

/-- What the retry of `e` finds, with the frontier at `b`. -/
def View.returned (c : View F) (e : Layer F) (b : ℕ) : View F where
  next := b
  store v := (e.back v).getD (c.store v)
  regs := e.regs
  kept := c.kept

/-- An undoable write to `w`. The newest alternative takes it back, if `w` lies below its bound. The
content before counts only if it has none of `w` yet. -/
def record (bar w : ℕ) (content : Option C) : List (Layer F C) → List (Layer F C)
  | [] => []
  | e :: older =>
    { e with
      back := fun v =>
        (e.back v).or (if v = w ∧ w < max e.own bar then some content else none) } :: older

/-- The newest alternative is cut, and the next one takes over what it gives back. When the cut is
`tidy`, this is only what lies below the bound of the next one. -/
def cutNewest (tidy : Bool) (bar : ℕ) : List (Layer F C) → List (Layer F C)
  | newer :: older :: rest =>
    { older with
      back := fun v =>
        if tidy ∧ max older.own bar ≤ v then none else (older.back v).or (newer.back v) } :: rest
  | _ => []

/-- **A machine that has layers in place of a log**, newest first. -/
structure Layered (F : Type u) extends View F where
  layers : List (Layer F) := []
  /-- The frontier when the bar was last raised. -/
  bar : ℕ := 0
  /-- What may be stored for good without raising the bar. -/
  rule : Rule F := {}
  /-- Whether its cuts are. -/
  tidy : Bool := true

/-- The layers after a write, which a retry undoes or not. -/
def Layered.recorded (l : Layered F) : Option (ℕ × Bool) → List (Layer F)
  | some (w, true) => record l.bar w (l.store w) l.layers
  | _ => l.layers

/-- One operation of the machine. -/
def Layered.step (l : Layered F) : Op F → Layered F
  | .save => {l with layers := ⟨l.regs, l.next, fun _ => none⟩ :: l.layers}
  | .retry => match l.layers with
    | [] => l
    | e :: older => {l with toView := l.returned e (max e.own l.bar), layers := older}
  | .cut n => {l with layers := (cutNewest l.tidy l.bar)^[n] l.layers}
  | op => {l with
      toView := (AssignableArguments.step l.state op).1.view
      layers := l.recorded (written l.state op)
      bar := if l.rule.raises l.state op then l.next else l.bar}

/-- **Contents of any kind for a machine with layers**: what the variables have now, and what the
alternatives give back. The machine itself has references. With something more beside each of them, as
a mark, this goes along with it. -/
structure Contents (F C : Type u) where
  store : ℕ → Option C
  layers : List (Layer F C)

/-- The contents of the machine itself. -/
def Layered.contents (l : Layered F) : Contents F (Ref F) := ⟨l.store, l.layers⟩

/-- **What an operation of the machine does to them.** `after` is what the variables have afterwards,
if the operation does not save, retry or cut. -/
def Contents.step (K : Contents F C) (l : Layered F) (op : Op F) (after : ℕ → Option C) :
    Contents F C := match op with
  | .save => ⟨K.store, ⟨l.regs, l.next, fun _ => none⟩ :: K.layers⟩
  | .retry => match K.layers with
    | [] => K
    | e :: older => ⟨fun v => (e.back v).getD (K.store v), older⟩
  | .cut n => ⟨K.store, (cutNewest l.tidy l.bar)^[n] K.layers⟩
  | op => ⟨after, match written l.state op with
    | some (w, true) => record l.bar w (K.store w) K.layers
    | _ => K.layers⟩

/-- What the operation tells the program. -/
def Layered.out (l : Layered F) (op : Op F) : Out F := match op, l.layers with
  | .retry, _ :: _ => .ok
  | _, _ => (AssignableArguments.step l.state op).2

/-- The machine after a program. -/
def Layered.after (l : Layered F) (ops : List (Op F)) : Layered F := ops.foldl Layered.step l

/-- The outputs of a program. -/
def Layered.outs (l : Layered F) : List (Op F) → List (Out F)
  | [] => []
  | op :: rest => l.out op :: (l.step op).outs rest

/-- At which operations of a program the bar goes up. -/
def Layered.raised (l : Layered F) : List (Op F) → List Bool
  | [] => []
  | op :: rest => l.rule.raises l.state op :: (l.step op).raised rest

/-- Following ends in each state in which an operation of the program runs. -/
def Layered.Follows (l : Layered F) : List (Op F) → Prop
  | [] => True
  | op :: rest => Ends l.state ∧ (l.step op).Follows rest

/-- The operation saves, retries or cuts. -/
def Op.Controls : Op F → Prop
  | .save | .retry | .cut _ => True
  | _ => False

section Layered

variable (l : Layered F) {op : Op F}

/-- The other operations change what the model changes. -/
theorem Layered.step_of_free (free : ¬ op.Controls) :
    l.out op = (AssignableArguments.step l.state op).2 ∧ l.step op = {l with
      toView := (AssignableArguments.step l.state op).1.view
      layers := l.recorded (written l.state op)
      bar := if l.rule.raises l.state op then l.next else l.bar} := by
  cases op with
  | save | retry | cut => exact (free trivial).elim
  | _ => exact ⟨rfl, rfl⟩

theorem Contents.step_of_free {C : Type u} (K : Contents F C) (free : ¬ op.Controls)
    (after : ℕ → Option C) : K.step l op after = ⟨after, match written l.state op with
      | some (w, true) => record l.bar w (K.store w) K.layers
      | _ => K.layers⟩ := by
  cases op with
  | save | retry | cut => exact (free trivial).elim
  | _ => rfl

/-- The machine does this to its own contents. -/
theorem Layered.contents_step (op : Op F) : (l.step op).contents =
    l.contents.step l op (AssignableArguments.step l.state op).1.heap.store := by
  cases op with
  | retry =>
    obtain ⟨c, layers, bar, rule, tidy⟩ := l
    cases layers <;> rfl
  | _ => rfl

theorem Layered.step_same (op : Op F) : (l.step op).rule = l.rule ∧ (l.step op).tidy = l.tidy := by
  cases op with
  | retry => simp only [Layered.step]; split <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem Layered.after_append (first last : List (Op F)) :
    l.after (first ++ last) = (l.after first).after last := List.foldl_append

theorem Layered.outs_append (first last : List (Op F)) :
    l.outs (first ++ last) = l.outs first ++ (l.after first).outs last := by
  induction first generalizing l with
  | nil => rfl
  | cons op rest ih => exact congrArg (_ :: ·) (ih _)

theorem Layered.follows_append {l : Layered F} {first last : List (Op F)} :
    l.Follows (first ++ last) ↔ l.Follows first ∧ (l.after first).Follows last := by
  induction first generalizing l with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | cons op rest ih => exact (and_congr_right fun _ => ih).trans and_assoc.symm

theorem Layered.recorded_of_stores {x : ℕ} (stores : op.stores = some x) :
    l.recorded (written l.state op) = l.layers := by
  unfold Layered.recorded
  split
  · next wrote => exact (written_of_stores stores wrote).elim
  · rfl

/-- An operation that writes nothing and stores nothing for good only adds to the state. -/
theorem grown_of_unwritten {c : State F} (unwritten : written c op = none) (free : ¬ op.Controls)
    (put : ∀ k x, op ≠ .put k x) : Grown c (step c op).1 := by
  have effect := step_effect c op
  generalize (step c op).1 = d at effect
  cases effect with
  | grown _ grown => exact grown
  | write wrote | overwrite wrote => rw [unwritten] at wrote; cases wrote
  | save same | retry same | cut same => subst same; exact (free trivial).elim
  | put same => exact (put _ _ same).elim

/-- A variable that an operation does not write keeps its content, unless it is a retry. -/
theorem store_of_unwritten {c : State F} {v : ℕ} (free : ¬ op.Controls) (lt : v < c.next)
    (unwritten : ∀ undone, written c op ≠ some (v, undone)) :
    (step c op).1.heap.store v = c.heap.store v := by
  have effect := step_effect c op
  generalize (step c op).1 = d at effect
  cases effect with
  | grown _ grown => exact grown.store v lt
  | write wrote | overwrite wrote =>
    exact Function.update_of_ne (fun same => unwritten _ (same ▸ wrote)) _ _
  | retry same => subst same; exact (free trivial).elim
  | save | cut | put => rfl

theorem free_of_written {c : State F} {w : ℕ} {undone : Bool}
    (wrote : written c op = some (w, undone)) : ¬ op.Controls := fun controls => by
  cases op with
  | save | retry | cut => cases wrote
  | _ => exact controls

end Layered

/-! ## Two views -/

/-- The moves of variables below `b` to places below `b'`. -/
def Moves.below (m : Moves F) (b b' : ℕ) : Moves F where
  moved v p := m.moved v p ∧ v < b ∧ p < b'
  replaced v t := m.replaced v t ∧ v < b
  inserted p t := m.inserted p t ∧ p < b'

/-- The moves of the variables of `reached` alone. -/
def Moves.on (m : Moves F) (reached : ℕ → Prop) : Moves F :=
  {m with moved := fun v p => m.moved v p ∧ reached v}

/-- The same variables lie below the two numbers, `b` in one state and `b'` in the other. -/
def Moves.Level (m : Moves F) (b b' : ℕ) : Prop := ∀ v p, m.moved v p → (v < b ↔ p < b')

/-- **What one view shows, the other shows as well**, after the moves. -/
structure Alike (m : Moves F) (bare : F → ℕ → Prop) (c c' : View F) : Prop where
  fits : m.Fits c.next c'.next
  store : ∀ v p, m.moved v p → Option.Rel (m.Sends bare) (c.store v) (c'.store p)
  replaced : ∀ v t, m.replaced v t → c.store v = some t
  inserted : ∀ p t, m.inserted p t → c'.store p = some t
  regs : List.Forall₂ (m.Sends bare) c.regs c'.regs
  kept : ∀ k, Option.Rel (m.Sends bare) (c.kept k) (c'.kept k)

section Alike

variable {m m' : Moves F} {bare : F → ℕ → Prop} {next next' b b' : ℕ} {r r' : Ref F}

theorem Moves.Fits.below (fits : m.Fits next next') (b b' : ℕ) : (m.below b b').Fits b b' where
  moved_lt h := h.2.1
  place_lt h := h.2.2
  replaced_lt h := h.2
  inserted_lt h := h.2
  one_place h h' := fits.one_place h.1 h'.1
  order h h' := fits.order h.1 h'.1
  exclusive h h' := fits.exclusive h.1 h'.1
  exclusive' h h' := fits.exclusive' h.1 h'.1

theorem Moves.Sub.below (sub : m.Sub m') {n n' : ℕ} (le : b ≤ n) (le' : b' ≤ n') :
    (m.below b b').Sub (m'.below n n') :=
  ⟨fun v p h => ⟨sub.1 v p h.1, Nat.lt_of_lt_of_le h.2.1 le, Nat.lt_of_lt_of_le h.2.2 le'⟩,
    fun v t h => ⟨sub.2 v t h.1, Nat.lt_of_lt_of_le h.2 le⟩,
    fun p t h => ⟨sub.3 p t h.1, Nat.lt_of_lt_of_le h.2 le'⟩⟩

theorem Moves.Fits.sub_below (fits : m.Fits next next') (le : next ≤ b) (le' : next' ≤ b') :
    m.Sub (m.below b b') :=
  ⟨fun _ _ h => ⟨h, Nat.lt_of_lt_of_le (fits.moved_lt h) le,
    Nat.lt_of_lt_of_le (fits.place_lt h) le'⟩,
    fun _ _ h => ⟨h, Nat.lt_of_lt_of_le (fits.replaced_lt h) le⟩,
    fun _ _ h => ⟨h, Nat.lt_of_lt_of_le (fits.inserted_lt h) le'⟩⟩

theorem Moves.below_below (m : Moves F) (b b' n n' : ℕ) :
    (m.below b b').below n n' = m.below (min b n) (min b' n') := by
  unfold Moves.below
  congr 1 <;> funext v p <;> simp only [Nat.lt_min, and_assoc, and_left_comm, and_comm]

theorem Moves.Fits.below_self (fits : m.Fits next next') : m.below next next' = m := by
  obtain ⟨moved, replaced, inserted⟩ := m
  simp only [Moves.below, Moves.mk.injEq]
  exact ⟨funext₂ fun v p => propext ⟨And.left, fun h => ⟨h, fits.moved_lt h, fits.place_lt h⟩⟩,
    funext₂ fun v t => propext ⟨And.left, fun h => ⟨h, fits.replaced_lt h⟩⟩,
    funext₂ fun p t => propext ⟨And.left, fun h => ⟨h, fits.inserted_lt h⟩⟩⟩

theorem Moves.Fits.of_sub (fits : m'.Fits next next') (sub : m.Sub m') : m.Fits next next' where
  moved_lt h := fits.moved_lt (sub.1 _ _ h)
  place_lt h := fits.place_lt (sub.1 _ _ h)
  replaced_lt h := fits.replaced_lt (sub.2 _ _ h)
  inserted_lt h := fits.inserted_lt (sub.3 _ _ h)
  one_place h h' := fits.one_place (sub.1 _ _ h) (sub.1 _ _ h')
  order h h' := fits.order (sub.1 _ _ h) (sub.1 _ _ h')
  exclusive h h' := fits.exclusive (sub.1 _ _ h) (sub.2 _ _ h')
  exclusive' h h' := fits.exclusive' (sub.1 _ _ h) (sub.3 _ _ h')

theorem Moves.below_sub (m : Moves F) (b b' : ℕ) : (m.below b b').Sub m :=
  ⟨fun _ _ => And.left, fun _ _ => And.left, fun _ _ => And.left⟩

theorem Moves.on_sub (m : Moves F) (reached : ℕ → Prop) : (m.on reached).Sub m :=
  ⟨fun _ _ => And.left, fun _ _ h => h, fun _ _ h => h⟩

theorem Moves.Sub.on (sub : m.Sub m') {reached reached' : ℕ → Prop}
    (wider : ∀ v p, m.moved v p → reached v → reached' v) : (m.on reached).Sub (m'.on reached') :=
  ⟨fun v p h => ⟨sub.1 v p h.1, wider v p h.1 h.2⟩, sub.2, sub.3⟩

theorem Moves.on_all (m : Moves F) : (m.on fun _ => True) = m := by
  simp only [Moves.on, and_true]

/-- When variables come to those of `reached`, they come to all. -/
theorem Moves.Fits.extend (fits : m.Fits next next') {reached : ℕ → Prop}
    (grows : (m.on reached).Grows bare next next' m') {n n' : ℕ} (fits' : m'.Fits n n')
    (le : next ≤ n) (le' : next' ≤ n') : ∃ all : Moves F, all.Fits n n' ∧
      m.Grows bare next next' all ∧ (all.on fun v => reached v ∨ next ≤ v) = m' := by
  -- A variable that both have is an old one, or it has come.
  have old {v p : ℕ} (h : m'.moved v p) (lt : v < next) : m.moved v p :=
    (grows.new v p h).elim And.left fun ⟨above, _⟩ => absurd lt (Nat.not_lt.2 above)
  refine ⟨⟨fun v p => m.moved v p ∨ m'.moved v p, m'.replaced, m'.inserted⟩,
    ⟨fun h => h.elim (fun h => Nat.lt_of_lt_of_le (fits.moved_lt h) le) fits'.moved_lt,
      fun h => h.elim (fun h => Nat.lt_of_lt_of_le (fits.place_lt h) le') fits'.place_lt,
      fits'.replaced_lt, fits'.inserted_lt, ?_, ?_, ?_, ?_⟩,
    ⟨⟨fun _ _ => .inl, grows.sub.2, grows.sub.3⟩, fun v p h => h.elim .inl fun h =>
      (grows.new v p h).imp_left And.left, grows.replaced, grows.inserted⟩, ?_⟩
  · rintro v p p' (h | h) (h' | h')
    · exact fits.one_place h h'
    · exact fits.one_place h (old h' (fits.moved_lt h))
    · exact fits.one_place (old h (fits.moved_lt h')) h'
    · exact fits'.one_place h h'
  · rintro v w p q (h | h) (h' | h') lt
    · exact fits.order h h' lt
    · rcases grows.new w q h' with h' | ⟨_, above⟩
      · exact fits.order h h'.1 lt
      · exact Nat.lt_of_lt_of_le (fits.place_lt h) above
    · exact fits.order (old h (Nat.lt_trans lt (fits.moved_lt h'))) h' lt
    · exact fits'.order h h' lt
  · rintro v p t (h | h) is
    · exact (grows.replaced v t is).elim (fits.exclusive h) fun ⟨above, _⟩ =>
        absurd (fits.moved_lt h) (Nat.not_lt.2 above)
    · exact fits'.exclusive h is
  · rintro v p t (h | h) is
    · exact fits.exclusive' h (grows.inserted p t is)
    · exact fits'.exclusive' h is
  · obtain ⟨moved, replaced, inserted⟩ := m'
    simp only [Moves.on, Moves.mk.injEq, and_self, and_true]
    refine funext₂ fun v p => propext ⟨?_, fun h => ⟨.inr h, ?_⟩⟩
    · rintro ⟨h | h, reach | above⟩
      · exact grows.sub.1 v p ⟨h, reach⟩
      · exact absurd (fits.moved_lt h) (Nat.not_lt.2 above)
      · exact h
      · exact h
    · exact (grows.new v p h).imp And.right And.left

/-- Two terms in which no variable and no location stands correspond after all moves, or after
none. -/
theorem Moves.Sends.of_fixed (m' : Moves F) : ∀ (r : Ref F) {r' : Ref F}, m.Sends bare r r' →
    r.fixed = true → r'.fixed = true → m'.Sends bare r r'
  | .var _, _, _, fixed, _ => nomatch fixed
  | .located f cells, r', sends, fixed, fixed' => by
    cases sends.meets with
    | inserted => cases fixed'
    | heads heads => cases heads with
      | located len => cases cells with
        | nil => exact .located len nofun
        | cons => cases fixed
      | plain ok len => cases cells with
        | nil => exact .plain ok len nofun
        | cons => cases fixed
  | .shared f args, r', sends, fixed, fixed' => by
    cases sends.meets with
    | inserted => cases fixed'
    | heads heads => cases heads with
      | constant ok => exact (Moves.Heads.constant ok).sends
      | shared len parts =>
        exact .shared len fun i s s' at_i at_i' =>
          of_fixed m' s (parts i s s' at_i at_i')
            (Ref.fixed_of_mem fixed (List.mem_of_getElem? at_i))
            (Ref.fixed_of_mem fixed' (List.mem_of_getElem? at_i'))
termination_by r => sizeOf r
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? at_i)
  simp only [Ref.shared.sizeOf_spec]
  omega

variable {c c' : State F} {reads assigns : ℕ → Prop} {saved : List (Reader F)}

/-- Two states without alternatives run alike when they show the same. -/
theorem Alike.sim (alike : Alike m bare c.view c'.view) :
    Sim m bare .all {c with live := []} {c' with live := []} (fun _ => True) (fun _ => True) [] :=
  have within (r : Ref F) : r.Within (fun _ => True) (fun _ => True) :=
    r.within_of_every fun _ => ⟨trivial, trivial⟩
  { live := rfl
    live' := rfl
    fits := alike.fits
    kept := alike.kept
    now :=
      { closed := fun _ r _ _ => within r
        within := fun r _ => within r
        kept_within := fun _ r _ => within r
        every := fun _ _ => ⟨trivial, trivial⟩
        ends := fun no => (no rfl).elim
        moved := fun v p _ => alike.store v p
        replaced := fun v t _ => alike.replaced v t
        inserted := alike.inserted
        registers := alike.regs }
    later := nofun
    newest := nofun
    older := .nil
    logged := nofun }

theorem Sim.alike (sim : Sim m bare .all c c' reads assigns saved) :
    Alike m bare c.view c'.view where
  fits := sim.fits
  store v p := sim.now.moved v p (sim.now.every rfl v).1
  replaced v t := sim.now.replaced v t (sim.now.every rfl v).1
  inserted := sim.now.inserted
  regs := sim.now.registers
  kept := sim.kept

end Alike

/-! ## Two machines whose alternatives find the same -/

/-- The newest alternatives of two machines give back the same, after the moves. Their bounds are
`b` and `b'`, and the frontiers `next` and `next'`. Of the variables that the computation can get
at, `reached`, both retries take back the change, or neither does. What a variable gets back may
speak of more: of what the alternative can get at, `reached'`. -/
structure Returns (m : Moves F) (reached reached' : ℕ → Prop) (bare : F → ℕ → Prop)
    (b b' next next' : ℕ) (e e' : Layer F) : Prop where
  bound : b ≤ next
  bound' : b' ≤ next'
  level : m.Level b b'
  undo : ∀ v p, m.moved v p → reached v → Option.Rel
    (Option.Rel ((m.on fun u => reached u ∨ reached' u ∧ u < b).Sends bare)) (e.back v) (e'.back p)
  known : ∀ v, e.back v ≠ none → v < next
  known' : ∀ p, e'.back p ≠ none → p < next'
  replaced : ∀ v t, m.replaced v t → e.back v = none
  inserted : ∀ p t, m.inserted p t → e'.back p = none

/-- **Two machines whose readers find the same.** Each reader has a set of variables that it can get
at, `reached`, and in these it finds the same in both, after the moves. The computation does. An
alternative can get at all that the newer readers can get at, as far as it lies below its bound: they
may show it such a variable at any time, by a store that no retry takes back. The newest
alternatives give back the same; and after their retry the machines are again such, with the moves of
what lies below the two bounds. -/
inductive Carried (bare : F → ℕ → Prop) (bar bar' : ℕ) :
    Moves F → (ℕ → Prop) → View F → View F → List (Layer F) → List (Layer F) → Prop
  | last {m : Moves F} {reached : ℕ → Prop} {c c' : View F} : m.Fits c.next c'.next →
      Alike (m.on reached) bare c c' → bar ≤ c.next → bar' ≤ c'.next →
      Carried bare bar bar' m reached c c' [] []
  | more {m : Moves F} {reached reached' : ℕ → Prop} {c c' : View F} {e e' : Layer F}
      {older older' : List (Layer F)} : m.Fits c.next c'.next →
      Alike (m.on reached) bare c c' → (∀ v, reached v → reached' v) →
      Returns m reached reached' bare (max e.own bar) (max e'.own bar') c.next c'.next e e' →
      Carried bare bar bar' (m.below (max e.own bar) (max e'.own bar')) reached'
        (c.returned e (max e.own bar)) (c'.returned e' (max e'.own bar')) older older' →
      Carried bare bar bar' m reached c c' (e :: older) (e' :: older')

section Carried

variable {m m' : Moves F} {reached reached' : ℕ → Prop} {bare : F → ℕ → Prop}
  {c c' d d' : View F} {e e' : Layer F} {ls ls' older older' : List (Layer F)}
  {bar bar' n n' w q : ℕ}

theorem undo_mono {a a' : Option (Option (Ref F))}
    (rel : Option.Rel (Option.Rel (m.Sends bare)) a a') (sub : m.Sub m') :
    Option.Rel (Option.Rel (m'.Sends bare)) a a' := by
  cases rel with
  | none => exact .none
  | some rel => exact .some (sends_mono rel sub)

/-- Without open alternatives it is enough that the two computations find the same. -/
theorem Alike.carried (alike : Alike m bare c c') (le : bar ≤ c.next) (le' : bar' ≤ c'.next) :
    Carried bare bar bar' m (fun _ => True) c c' [] [] :=
  .last alike.fits (m.on_all.symm ▸ alike) le le'

theorem Carried.fits (carried : Carried bare bar bar' m reached c c' ls ls') :
    m.Fits c.next c'.next := by
  cases carried with
  | last fits => exact fits
  | more fits => exact fits

theorem Carried.alike (carried : Carried bare bar bar' m reached c c' ls ls') :
    Alike (m.on reached) bare c c' := by
  cases carried with
  | last _ now => exact now
  | more _ now => exact now

theorem Carried.bars (carried : Carried bare bar bar' m reached c c' ls ls') :
    bar ≤ c.next ∧ bar' ≤ c'.next := by
  cases carried with
  | last _ _ le le' => exact ⟨le, le'⟩
  | more _ _ _ returns => exact ⟨Nat.le_trans (Nat.le_max_right ..) returns.bound,
      Nat.le_trans (Nat.le_max_right ..) returns.bound'⟩

/-- **What may change without a word about the alternatives.** New variables and registers come, and
what is new is moved and reached as well. The bars stay, or both go up to the frontier. A variable
that was there keeps its content, or it is a reached one and gets a content in which only such
variables occur as lie below each bound that it lies below itself; and a kept value stays, or it gets
one whose variables lie below all bounds. -/
theorem Carried.change (carried : Carried bare bar bar' m reached c c' ls ls')
    (fits : m'.Fits d.next d'.next) (alike : Alike (m'.on reached') bare d d')
    (sub : m.Sub m') (new : ∀ v p, m'.moved v p → m.moved v p ∨ c.next ≤ v ∧ c'.next ≤ p)
    (new' : (∀ v t, m'.replaced v t → m.replaced v t ∨ c.next ≤ v) ∧
      ∀ p t, m'.inserted p t → m.inserted p t ∨ c'.next ≤ p)
    (wider : ∀ v < c.next, reached v → reached' v)
    (same : ∀ v, reached' v → reached v ∨ c.next ≤ v)
    (le : c.next ≤ d.next) (le' : c'.next ≤ d'.next)
    (bars : n = bar ∧ n' = bar' ∨ n = d.next ∧ n' = d'.next)
    (store : ∀ v p, m'.moved v p →
      (v < c.next → d.store v = c.store v) ∧ (p < c'.next → d'.store p = c'.store p) ∨
      reached' v ∧ ∀ b b', n ≤ b → n' ≤ b' → v < b → p < b' →
        Option.Rel (((m'.below b b').on reached').Sends bare) (d.store v) (d'.store p))
    (kept : ∀ k, d.kept k = c.kept k ∧ d'.kept k = c'.kept k ∨
      ∀ b b', n ≤ b → n' ≤ b' →
        Option.Rel (((m'.below b b').on reached').Sends bare) (d.kept k) (d'.kept k)) :
    Carried bare n n' m' reached' d d' ls ls' := by
  induction carried generalizing m' reached' d d' with
  | last _ _ low low' =>
    rcases bars with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .last fits alike (Nat.le_trans low le) (Nat.le_trans low' le')
    · exact .last fits alike (Nat.le_refl _) (Nat.le_refl _)
  | @more m reached older_reached c c' e e' older older' old_fits _ up returns rest ih =>
    obtain ⟨bound, bound', level, undo, known, known', replaced, inserted⟩ := returns
    -- The bounds go up with the bars.
    have higher : bar ≤ n ∧ bar' ≤ n' := by
      rcases bars with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans bound le),
          Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans bound' le')⟩
    have inner : max e.own bar ≤ max e.own n := max_le_max_left _ higher.1
    have inner' : max e'.own bar' ≤ max e'.own n' := max_le_max_left _ higher.2
    have top (raised : n = d.next) : max e.own n = d.next := raised ▸ Nat.max_eq_right
      (Nat.le_trans (Nat.le_max_left ..) (raised ▸ Nat.le_trans bound le))
    have top' (raised : n' = d'.next) : max e'.own n' = d'.next := raised ▸ Nat.max_eq_right
      (Nat.le_trans (Nat.le_max_left ..) (raised ▸ Nat.le_trans bound' le'))
    have old {v p : ℕ} (moved : m'.moved v p) (lt : v < max e.own bar) :
        (m.below (max e.own bar) (max e'.own bar')).moved v p := by
      rcases new v p moved with moved | ⟨above, _⟩
      · exact ⟨moved, lt, (level v p moved).1 lt⟩
      · exact absurd (Nat.lt_of_lt_of_le lt bound) (Nat.not_lt.2 above)
    -- The alternative can get at what it could get at before, and at what the computation can.
    have before {v p : ℕ} (moved : m.moved v p) (reach : reached' v) : reached v :=
      (same v reach).resolve_right (Nat.not_le.2 (old_fits.moved_lt moved))
    have wide : (m.on fun v => reached v ∨ older_reached v ∧ v < max e.own bar).Sub
        (m'.on fun v => reached' v ∨ older_reached v ∧ v < max e.own bar) :=
      sub.on fun v p moved reach => reach.imp_left (wider v (old_fits.moved_lt moved))
    have wide_below : ((m.below (max e.own bar) (max e'.own bar')).on older_reached).Sub
        ((m'.below (max e.own n) (max e'.own n')).on
          fun v => reached' v ∨ older_reached v ∧ v < max e.own bar) :=
      (sub.below inner inner').on fun v p moved reach => .inr ⟨reach, moved.2.1⟩
    have level' : m'.Level (max e.own n) (max e'.own n') := by
      intro v p moved
      rcases bars with ⟨rfl, rfl⟩ | ⟨raised, raised'⟩
      · rcases new v p moved with moved | ⟨above, above'⟩
        · exact level v p moved
        · exact iff_of_false (Nat.not_lt.2 (Nat.le_trans bound above))
            (Nat.not_lt.2 (Nat.le_trans bound' above'))
      · rw [top raised, top' raised']
        exact iff_of_true (fits.moved_lt moved) (fits.place_lt moved)
    have undo' : ∀ v p, m'.moved v p → reached' v → Option.Rel (Option.Rel ((m'.on fun v =>
        reached' v ∨ older_reached v ∧ v < max e.own bar).Sends bare)) (e.back v) (e'.back p) := by
      intro v p moved reach
      rcases new v p moved with moved | ⟨above, above'⟩
      · exact undo_mono (undo v p moved (before moved reach)) wide
      · rw [not_not.1 fun some => Nat.not_lt.2 above (known v some),
          not_not.1 fun some => Nat.not_lt.2 above' (known' p some)]
        exact .none
    have replaced' : ∀ v t, m'.replaced v t → e.back v = none := fun v t is =>
      (new'.1 v t is).elim (replaced v t) fun above =>
        not_not.1 fun some => Nat.not_lt.2 above (known v some)
    have inserted' : ∀ p t, m'.inserted p t → e'.back p = none := fun p t is =>
      (new'.2 p t is).elim (inserted p t) fun above =>
        not_not.1 fun some => Nat.not_lt.2 above (known' p some)
    have bounds : max e.own n ≤ d.next ∧ max e'.own n' ≤ d'.next := by
      rcases bars with ⟨rfl, rfl⟩ | ⟨raised, raised'⟩
      · exact ⟨Nat.le_trans bound le, Nat.le_trans bound' le'⟩
      · exact ⟨Nat.le_of_eq (top raised), Nat.le_of_eq (top' raised')⟩
    refine .more (reached' := fun v => reached' v ∨ older_reached v ∧ v < max e.own bar) fits alike
      (fun _ => .inl) ⟨bounds.1, bounds.2, level', fun v p moved reach =>
          undo_mono (undo' v p moved reach) ((Moves.Sub.refl _).on fun _ _ _ reach =>
            reach.imp_right fun reach => ⟨.inr reach, Nat.lt_of_lt_of_le reach.2 inner⟩),
        fun v some => Nat.lt_of_lt_of_le (known v some) le,
        fun p some => Nat.lt_of_lt_of_le (known' p some) le', replaced', inserted'⟩
      (ih (fits.below _ _) ?_ (sub.below inner inner') ?_ ⟨?_, ?_⟩ (fun _ lt reach => .inr ⟨reach, lt⟩)
        (fun v reach => reach.elim (fun reach => (same v reach).imp (up v) (Nat.le_trans bound))
          fun reach => .inl reach.1) inner inner' ?_ ?_ ?_)
    · -- What the retry finds corresponds.
      refine ⟨(fits.below _ _).of_sub (Moves.on_sub _ _), fun v p ⟨⟨moved, lt, lt'⟩, reach⟩ => ?_,
        fun v t ⟨is, _⟩ => ?_, fun p t ⟨is, _⟩ => ?_,
        rest.alike.regs.imp fun _ _ sends => sends.mono wide_below, fun k => ?_⟩
      · by_cases low : v < max e.own bar
        · have there := rest.alike.store v p ⟨old moved low,
            reach.elim (fun reach => up v (before (old moved low).1 reach)) And.left⟩
          simp only [View.returned] at there ⊢
          rcases store v p moved with ⟨eq, eq'⟩ | ⟨reach, inside⟩
          · rw [eq (Nat.lt_of_lt_of_le low bound),
              eq' (Nat.lt_of_lt_of_le (old moved low).2.2 bound')]
            exact sends_mono there wide_below
          · have undone := undo' v p moved reach
            generalize e.back v = a, e'.back p = a' at undone there
            cases undone with
            | some => exact sends_mono there wide_below
            | none =>
              show Option.Rel _ (d.store v) (d'.store p)
              exact sends_mono (inside _ _ (Nat.le_max_right ..) (Nat.le_max_right ..) lt lt')
                ((Moves.Sub.refl _).on fun _ _ _ => .inl)
        · rcases bars with ⟨rfl, _⟩ | ⟨raised, raised'⟩
          · exact absurd lt low
          · have all := fits.sub_below (Nat.le_of_eq (top raised).symm)
              (Nat.le_of_eq (top' raised').symm)
            have reach := reach.resolve_right fun reach => low reach.2
            have undone := undo' v p moved reach
            have here := alike.store v p ⟨moved, reach⟩
            simp only [View.returned]
            generalize e.back v = a, e'.back p = a' at undone
            cases undone with
            | some rel => exact sends_mono rel (all.on fun _ _ _ reach => reach)
            | none => exact sends_mono here (all.on fun _ _ _ => .inl)
      · show (e.back v).getD (d.store v) = _
        rw [replaced' v t is]
        exact alike.replaced v t is
      · show (e'.back p).getD (d'.store p) = _
        rw [inserted' p t is]
        exact alike.inserted p t is
      · rcases kept k with ⟨eq, eq'⟩ | inside
        · show Option.Rel _ (d.kept k) (d'.kept k)
          rw [eq, eq']
          exact sends_mono (rest.alike.kept k) wide_below
        · exact sends_mono (inside _ _ (Nat.le_max_right ..) (Nat.le_max_right ..))
            ((Moves.Sub.refl _).on fun _ _ _ => .inl)
    · intro v p ⟨moved, _⟩
      by_cases low : v < max e.own bar
      · exact .inl (old moved low)
      · refine .inr ⟨Nat.le_of_not_lt low, Nat.le_of_not_lt fun low' => ?_⟩
        rcases new v p moved with moved | ⟨_, above'⟩
        · exact low ((level v p moved).2 low')
        · exact Nat.not_lt.2 above' (Nat.lt_of_lt_of_le low' bound')
    · intro v t ⟨is, _⟩
      by_cases low : v < max e.own bar
      · exact (new'.1 v t is).elim (fun is => .inl ⟨is, low⟩) fun above =>
          absurd (Nat.lt_of_lt_of_le low bound) (Nat.not_lt.2 above)
      · exact .inr (Nat.le_of_not_lt low)
    · intro p t ⟨is, _⟩
      by_cases low : p < max e'.own bar'
      · exact (new'.2 p t is).elim (fun is => .inl ⟨is, low⟩) fun above =>
          absurd (Nat.lt_of_lt_of_le low bound') (Nat.not_lt.2 above)
      · exact .inr (Nat.le_of_not_lt low)
    · exact bars.imp id fun ⟨raised, raised'⟩ =>
        ⟨raised.trans (top raised).symm, raised'.trans (top' raised').symm⟩
    · intro v p ⟨moved, lt, lt'⟩
      simp only [View.returned]
      rcases store v p moved with ⟨eq, eq'⟩ | ⟨reach, inside⟩
      · exact .inl ⟨fun low => by rw [eq (Nat.lt_of_lt_of_le low bound)],
          fun low => by rw [eq' (Nat.lt_of_lt_of_le low bound')]⟩
      · have undone := undo' v p moved reach
        generalize e.back v = a, e'.back p = a' at undone
        cases undone with
        | some => exact .inl ⟨fun _ => rfl, fun _ => rfl⟩
        | none =>
          refine .inr ⟨.inl reach, fun b b' le le' low low' => ?_⟩
          rw [Moves.below_below]
          exact sends_mono (inside _ _ (Nat.le_min.2 ⟨Nat.le_max_right .., le⟩)
            (Nat.le_min.2 ⟨Nat.le_max_right .., le'⟩) (Nat.lt_min.2 ⟨lt, low⟩)
            (Nat.lt_min.2 ⟨lt', low'⟩)) ((Moves.Sub.refl _).on fun _ _ _ => .inl)
    · refine fun k => (kept k).imp id fun inside b b' le le' => ?_
      rw [Moves.below_below]
      exact sends_mono (inside _ _ (Nat.le_min.2 ⟨Nat.le_max_right .., le⟩)
        (Nat.le_min.2 ⟨Nat.le_max_right .., le'⟩)) ((Moves.Sub.refl _).on fun _ _ _ => .inl)

/-- Only the contents below the frontiers matter. -/
theorem Carried.congr (carried : Carried bare bar bar' m reached c c' ls ls')
    (store : ∀ v < c.next, d.store v = c.store v) (store' : ∀ p < c'.next, d'.store p = c'.store p)
    (same : d = {c with store := d.store}) (same' : d' = {c' with store := d'.store}) :
    Carried bare bar bar' m reached d d' ls ls' := by
  obtain ⟨next, σ, regs, kept⟩ := d
  obtain ⟨next', σ', regs', kept'⟩ := d'
  cases same
  cases same'
  have now := carried.alike
  refine carried.change carried.fits ⟨now.fits, fun v p moved => ?_, fun v t is => ?_,
    fun p t is => ?_, now.regs, now.kept⟩ (.refl m) (fun _ _ => .inl)
    ⟨fun _ _ => .inl, fun _ _ => .inl⟩ (fun _ _ => id) (fun _ => .inl) (Nat.le_refl _)
    (Nat.le_refl _) (.inl ⟨rfl, rfl⟩) (fun v p _ => .inl ⟨store v, store' p⟩)
    fun _ => .inl ⟨rfl, rfl⟩
  · rw [store v (now.fits.moved_lt moved), store' p (now.fits.place_lt moved)]
    exact now.store v p moved
  · exact (store v (now.fits.replaced_lt is)).trans (now.replaced v t is)
  · exact (store' p (now.fits.inserted_lt is)).trans (now.inserted p t is)

/-- Both save. -/
theorem Carried.save (carried : Carried bare bar bar' m reached c c' ls ls') :
    Carried bare bar bar' m reached c c' (⟨c.regs, c.next, fun _ => none⟩ :: ls)
      (⟨c'.regs, c'.next, fun _ => none⟩ :: ls') := by
  have fits := carried.fits
  have top : max c.next bar = c.next := Nat.max_eq_left carried.bars.1
  have top' : max c'.next bar' = c'.next := Nat.max_eq_left carried.bars.2
  refine .more fits carried.alike (fun _ => id) ⟨Nat.le_of_eq top, Nat.le_of_eq top',
    fun v p moved => ?_, fun _ _ _ _ => .none, fun _ no => (no rfl).elim,
    fun _ no => (no rfl).elim, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ ?_
  · rw [top, top']
    exact iff_of_true (fits.moved_lt moved) (fits.place_lt moved)
  · show Carried bare bar bar' (m.below (max c.next bar) (max c'.next bar')) reached
      (c.returned _ (max c.next bar)) (c'.returned _ (max c'.next bar')) ls ls'
    rw [top, top', fits.below_self]
    exact carried

/-- Both cut the newest alternative. If the cut is not tidy, all variables have to be reached. -/
theorem Carried.cut {tidy : Bool} (whole : tidy = true ∨ ∀ v, reached v)
    (carried : Carried bare bar bar' m reached c c' ls ls') :
    Carried bare bar bar' m reached c c' (cutNewest tidy bar ls) (cutNewest tidy bar' ls') := by
  have ⟨le, le'⟩ := carried.bars
  cases carried with
  | last fits now => exact .last fits now le le'
  | @more _ _ _ _ _ newer newer' _ _ fits now up returns rest =>
    cases rest with
    | last => exact .last fits now le le'
    | @more _ _ far _ _ older older' _ _ _ _ up' returns' rest =>
      have low : max older.own bar ≤ max newer.own bar := returns'.bound
      have low' : max older'.own bar' ≤ max newer'.own bar' := returns'.bound'
      rw [Moves.below_below, Nat.min_eq_right low, Nat.min_eq_right low'] at rest
      -- Below its bound the older one gives back the same as before.
      have level : m.Level (max older.own bar) (max older'.own bar') := by
        intro v p moved
        by_cases lt : v < max newer.own bar
        · exact returns'.level v p ⟨moved, lt, (returns.level v p moved).1 lt⟩
        · exact iff_of_false (fun h => lt (Nat.lt_of_lt_of_le h low))
            fun h => lt ((returns.level v p moved).2 (Nat.lt_of_lt_of_le h low'))
      have undo : ∀ v p, m.moved v p → reached v →
          (v < max older.own bar ∨ ∀ u, reached u) → Option.Rel (Option.Rel
            ((m.on fun u => reached u ∨ far u ∧ u < max older.own bar).Sends bare))
          ((older.back v).or (newer.back v)) ((older'.back p).or (newer'.back p)) := by
        intro v p moved reach which
        have first := returns.undo v p moved reach
        rcases which with below | all
        · -- What the older one finds in `v` corresponds.
          have lt := Nat.lt_of_lt_of_le below low
          have there := rest.alike.store v p
            ⟨⟨moved, below, (level v p moved).1 below⟩, up' v (up v reach)⟩
          have second := returns'.undo v p ⟨moved, lt, (returns.level v p moved).1 lt⟩ (up v reach)
          have sub : ((m.below (max older.own bar) (max older'.own bar')).on far).Sub
              (m.on fun u => reached u ∨ far u ∧ u < max older.own bar) :=
            (Moves.below_sub ..).on fun _ _ moved reach => .inr ⟨reach, moved.2.1⟩
          simp only [View.returned] at there
          generalize older.back v = a, older'.back p = a' at second there
          cases second with
          | some => exact .some (sends_mono there sub)
          | none =>
            generalize newer.back v = a, newer'.back p = a' at first there
            cases first with
            | none => exact .none
            | some => exact .some (sends_mono there sub)
        · have first := undo_mono first ((Moves.Sub.refl m).on (reached' := fun u =>
            reached u ∨ far u ∧ u < max older.own bar) fun u _ _ _ => .inl (all u))
          by_cases lt : v < max newer.own bar
          · have second := returns'.undo v p ⟨moved, lt, (returns.level v p moved).1 lt⟩ (up v reach)
            generalize older.back v = a, older'.back p = a' at second
            cases second with
            | none => exact first
            | some rel =>
              exact .some (sends_mono rel ((Moves.below_sub ..).on fun u _ _ _ => .inl (all u)))
          · rw [not_not.1 fun some => lt (returns'.known v some), not_not.1 fun some =>
              lt ((returns.level v p moved).2 (returns'.known' p some))]
            exact first
      refine .more fits now (fun v reach => up' v (up v reach)) ⟨Nat.le_trans low returns.bound,
        Nat.le_trans low' returns.bound', level, fun v p moved reach => ?_, fun v some => ?_,
        fun p some => ?_, fun v t is => ?_, fun p t is => ?_⟩
        (rest.congr (fun v lt => ?_) (fun p lt => ?_) rfl rfl)
      · have iff := level v p moved
        by_cases cut : tidy = true ∧ max older.own bar ≤ v
        · have cut' : tidy = true ∧ max older'.own bar' ≤ p :=
            ⟨cut.1, Nat.le_of_not_lt fun h => Nat.not_lt.2 cut.2 (iff.2 h)⟩
          simp only [cut, cut', and_self, ite_true]
          exact .none
        · have cut' : ¬ (tidy = true ∧ max older'.own bar' ≤ p) := fun h =>
            cut ⟨h.1, Nat.le_of_not_lt fun h' => Nat.not_lt.2 h.2 (iff.1 h')⟩
          simp only [cut, cut', ite_false]
          exact undo v p moved reach
            (whole.imp_left fun tidy => Nat.lt_of_not_le fun above => cut ⟨tidy, above⟩)
      · by_contra above
        have old : older.back v = none := not_not.1 fun some =>
          above (Nat.lt_of_lt_of_le (returns'.known v some) returns.bound)
        have new : newer.back v = none := not_not.1 fun some => above (returns.known v some)
        simp only [old, new, Option.or_none, ite_self, ne_eq, not_true_eq_false] at some
      · by_contra above
        have old : older'.back p = none := not_not.1 fun some =>
          above (Nat.lt_of_lt_of_le (returns'.known' p some) returns.bound')
        have new : newer'.back p = none := not_not.1 fun some => above (returns.known' p some)
        simp only [old, new, Option.or_none, ite_self, ne_eq, not_true_eq_false] at some
      · have new := returns.replaced v t is
        by_cases lt : v < max newer.own bar
        · simp only [new, returns'.replaced v t ⟨is, lt⟩, Option.or_none, ite_self]
        · have old : older.back v = none := not_not.1 fun some => lt (returns'.known v some)
          simp only [new, old, Option.or_none, ite_self]
      · have new := returns.inserted p t is
        by_cases lt : p < max newer'.own bar'
        · simp only [new, returns'.inserted p t ⟨is, lt⟩, Option.or_none, ite_self]
        · have old : older'.back p = none := not_not.1 fun some => lt (returns'.known' p some)
          simp only [new, old, Option.or_none, ite_self]
      · have here : ¬ (tidy = true ∧ max older.own bar ≤ v) := fun h => Nat.not_lt.2 h.2 lt
        simp only [View.returned, here, ite_false]
        cases older.back v <;> rfl
      · have here : ¬ (tidy = true ∧ max older'.own bar' ≤ p) := fun h => Nat.not_lt.2 h.2 lt
        simp only [View.returned, here, ite_false]
        cases older'.back p <;> rfl

theorem Carried.cuts {tidy : Bool} (whole : tidy = true ∨ ∀ v, reached v)
    (carried : Carried bare bar bar' m reached c c' ls ls') (k : ℕ) :
    Carried bare bar bar' m reached c c' ((cutNewest tidy bar)^[k] ls)
      ((cutNewest tidy bar')^[k] ls') := by
  induction k generalizing ls ls' with
  | zero => exact carried
  | succ k ih => exact ih (carried.cut whole)

theorem Alike.update (alike : Alike m bare c c') (moved : m.moved w q)
    {content content' : Option (Ref F)} (sends : Option.Rel (m.Sends bare) content content') :
    Alike m bare {c with store := Function.update c.store w content}
      {c' with store := Function.update c'.store q content'} where
  fits := alike.fits
  store v p moved' := by
    show Option.Rel _ (Function.update c.store w content v) (Function.update c'.store q content' p)
    by_cases same : v = w
    · subst same
      obtain rfl := alike.fits.one_place moved moved'
      rwa [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne same, Function.update_of_ne]
      · exact alike.store v p moved'
      · rintro rfl
        exact same (alike.fits.apart moved' moved)
  replaced v t is := by
    show Function.update c.store w content v = _
    rw [Function.update_of_ne]
    · exact alike.replaced v t is
    · rintro rfl
      exact alike.fits.exclusive moved is
  inserted p t is := by
    show Function.update c'.store q content' p = _
    rw [Function.update_of_ne]
    · exact alike.inserted p t is
    · rintro rfl
      exact alike.fits.exclusive' moved is
  regs := alike.regs
  kept := alike.kept

/-- Both write in a way that a retry undoes. -/
theorem Carried.write (carried : Carried bare bar bar' m reached c c' ls ls')
    (moved : m.moved w q) (reach : reached w) {content content' : Option (Ref F)}
    (sends : Option.Rel ((m.on reached).Sends bare) content content') :
    Carried bare bar bar' m reached {c with store := Function.update c.store w content}
      {c' with store := Function.update c'.store q content'}
      (record bar w (c.store w) ls) (record bar' q (c'.store q) ls') := by
  have now := carried.alike.update ⟨moved, reach⟩ sends
  cases carried with
  | last fits _ le le' => exact .last fits now le le'
  | @more _ _ _ _ _ e e' _ _ fits before up returns rest =>
    obtain ⟨bound, bound', level, undo, known, known', replaced, inserted⟩ := returns
    have iff := level w q moved
    refine .more fits now up ⟨bound, bound', level, fun v p moved' reach' => ?_, fun v some => ?_,
      fun p some => ?_, fun v t is => ?_, fun p t is => ?_⟩
      (rest.congr (fun v lt => ?_) (fun p lt => ?_) rfl rfl)
    · have undone := undo v p moved' reach'
      have same := fits.eq_iff moved' moved
      show Option.Rel _ ((e.back v).or _) ((e'.back p).or _)
      generalize e.back v = a, e'.back p = a' at undone
      cases undone with
      | some rel => exact .some rel
      | none =>
        by_cases here : v = w ∧ w < max e.own bar
        · rw [ite_eq_left here, ite_eq_left ⟨same.1 here.1, iff.1 here.2⟩]
          exact .some (sends_mono (before.store w q ⟨moved, reach⟩)
            ((Moves.Sub.refl m).on fun _ _ _ => .inl))
        · rw [ite_eq_right here, ite_eq_right fun h => here ⟨same.2 h.1, iff.2 h.2⟩]
          exact .none
    · by_contra above
      have old : e.back v = none := not_not.1 fun some => above (known v some)
      refine some ?_
      show (e.back v).or _ = none
      rw [old, ite_eq_right fun h => above (h.1.trans_lt (Nat.lt_of_lt_of_le h.2 bound))]
      rfl
    · by_contra above
      have old : e'.back p = none := not_not.1 fun some => above (known' p some)
      refine some ?_
      show (e'.back p).or _ = none
      rw [old, ite_eq_right fun h => above (h.1.trans_lt (Nat.lt_of_lt_of_le h.2 bound'))]
      rfl
    · show (e.back v).or _ = none
      rw [replaced v t is, ite_eq_right fun h => fits.exclusive (h.1 ▸ moved) is]
      rfl
    · show (e'.back p).or _ = none
      rw [inserted p t is, ite_eq_right fun h => fits.exclusive' (h.1 ▸ moved) is]
      rfl
    · show ((e.back v).or _).getD (Function.update c.store w content v) = (e.back v).getD _
      have lt : v < max e.own bar := lt
      cases e.back v with
      | some => rfl
      | none =>
        by_cases same : v = w
        · subst same
          rw [ite_eq_left ⟨rfl, lt⟩]
          rfl
        · rw [ite_eq_right fun h => same h.1]
          exact Function.update_of_ne same _ _
    · show ((e'.back p).or _).getD (Function.update c'.store q content' p) = (e'.back p).getD _
      have lt : p < max e'.own bar' := lt
      cases e'.back p with
      | some => rfl
      | none =>
        by_cases same : p = q
        · subst same
          rw [ite_eq_left ⟨rfl, lt⟩]
          rfl
        · rw [ite_eq_right fun h => same h.1]
          exact Function.update_of_ne same _ _

/-- The bars of both go up to the frontier, whatever changed in what the computation can get at. -/
theorem Carried.raise (carried : Carried bare bar bar' m reached c c' ls ls')
    (fits : m'.Fits d.next d'.next) (now : Alike (m'.on reached') bare d d') (sub : m.Sub m')
    (new : ∀ v p, m'.moved v p → m.moved v p ∨ c.next ≤ v ∧ c'.next ≤ p)
    (new' : (∀ v t, m'.replaced v t → m.replaced v t ∨ c.next ≤ v) ∧
      ∀ p t, m'.inserted p t → m.inserted p t ∨ c'.next ≤ p)
    (wider : ∀ v < c.next, reached v → reached' v)
    (same : ∀ v, reached' v → reached v ∨ c.next ≤ v) (le : c.next ≤ d.next)
    (le' : c'.next ≤ d'.next)
    (store : ∀ v p, m'.moved v p → ¬ reached' v →
      (v < c.next → d.store v = c.store v) ∧ (p < c'.next → d'.store p = c'.store p)) :
    Carried bare d.next d'.next m' reached' d d' ls ls' :=
  carried.change fits now sub new new' wider same le le' (.inr ⟨rfl, rfl⟩)
    (fun v p moved => (em (reached' v)).symm.imp (store v p moved) fun reach =>
      ⟨reach, fun _ _ low low' _ _ => sends_mono (now.store v p ⟨moved, reach⟩)
        ((fits.sub_below low low').on fun _ _ _ => id)⟩)
    fun k => .inr fun _ _ low low' => sends_mono (now.kept k)
      ((fits.sub_below low low').on fun _ _ _ => id)

end Carried

/-! ### Rules that decide alike -/

/-- Each variable has a place, and each term keeps its locations. -/
structure Moves.Plain (m : Moves F) (bare : F → ℕ → Prop) : Prop where
  bare : ∀ f n, ¬ bare f n
  replaced : ∀ v t, ¬ m.replaced v t
  inserted : ∀ p t, ¬ m.inserted p t

theorem Moves.Plain.on {m : Moves F} {bare : F → ℕ → Prop} (plain : m.Plain bare)
    (reached : ℕ → Prop) : (m.on reached).Plain bare :=
  ⟨plain.1, plain.2, plain.3⟩

theorem Moves.Plain.grows {m m' : Moves F} {bare : F → ℕ → Prop} {next next' : ℕ}
    (plain : m.Plain bare) (grows : m.Grows bare next next' m') : m'.Plain bare :=
  ⟨plain.1, fun v t is => (grows.replaced v t is).elim (plain.2 v t) fun ⟨_, f, n, ok⟩ =>
    plain.1 f n ok, fun p t is => plain.3 p t (grows.inserted p t is)⟩

theorem Moves.Plain.heads {m : Moves F} {bare : F → ℕ → Prop} (plain : m.Plain bare)
    {r r' : Ref F} (sends : m.Sends bare r r') : m.Heads bare (m.Sends bare) r r' := by
  cases sends.meets with
  | heads heads => exact heads
  | replaced is => exact (plain.replaced _ _ is).elim
  | inserted is => exact (plain.inserted _ _ is).elim

/-- After such moves a term in which no variable and no location stands is the same, and there are
no others of these. -/
theorem Moves.Plain.fixed_eq {m : Moves F} {bare : F → ℕ → Prop} (plain : m.Plain bare) :
    ∀ (r : Ref F) {r' : Ref F}, m.Sends bare r r' →
      r.fixed = r'.fixed ∧ (r.fixed = true → r = r') := by
  intro r
  induction size : sizeOf r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro r' sends
    cases plain.heads sends with
    | moved => exact ⟨rfl, nofun⟩
    | plain ok => exact (plain.bare _ _ ok).elim
    | constant ok => exact (plain.bare _ _ ok).elim
    | @located f cells places len =>
      cases cells with
      | nil => exact ⟨by rw [List.eq_nil_of_length_eq_zero len.symm], fun _ => by
          rw [List.eq_nil_of_length_eq_zero len.symm]⟩
      | cons => cases places with
        | nil => cases len
        | cons => exact ⟨rfl, nofun⟩
    | @shared f args args' len parts =>
      have all : List.Forall₂ (fun r r' => r.fixed = r'.fixed ∧ (r.fixed = true → r = r'))
          args args' := forall₂_iff_getElem?.2 ⟨len, fun i s s' at_i at_i' => by
        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? at_i)
        exact ih _ (by rw [← size, Ref.shared.sizeOf_spec]; omega) s rfl (parts i s s' at_i at_i')⟩
      clear len parts ih size sends
      suffices Ref.allFixed args = Ref.allFixed args' ∧
          (Ref.allFixed args = true → args = args') from
        ⟨this.1, fun fixed => congrArg _ (this.2 fixed)⟩
      induction all with
      | nil => exact ⟨rfl, fun _ => rfl⟩
      | cons first _ ih =>
        refine ⟨by rw [Ref.allFixed, Ref.allFixed, first.1, ih.1], fun fixed => ?_⟩
        rw [Ref.allFixed, Bool.and_eq_true] at fixed
        rw [first.2 fixed.1, ih.2 fixed.2]

/-- The term is a constant, one of those that `small` allows. -/
def Ref.constantIn (small : F → Bool) : Ref F → Bool
  | .var _ => false
  | .shared f args => args.isEmpty && small f
  | .located f cells => cells.isEmpty && small f

theorem Ref.fixed_and_constantIn (small : F → Bool) (r : Ref F) :
    (r.fixed && r.constantIn small) = r.constantIn small := by
  cases r with
  | var => rfl
  | shared f args => cases args with
    | nil => rfl
    | cons => exact Bool.and_false _
  | located f cells => cases cells <;> rfl

/-- **A rule that goes by the functor.** Of the terms it lets constants pass only, for each operation
those that `small` allows; and it lets a free variable pass as an argument that is no older, or it
does not. -/
def Rule.byFunctor (small : Op F → F → Bool) (older : Bool) : Rule F where
  exempt op := Ref.constantIn (small op)
  older := older

/-- **The rule cannot tell two states apart.** It goes by the functor, or the states differ only in
the numbers of their variables. -/
def Rule.Blind (rule : Rule F) (m : Moves F) (bare : F → ℕ → Prop) : Prop :=
  (∃ small older, rule = .byFunctor small older) ∨ m.Plain bare

theorem isEmpty_congr {α : Type*} {β : Type*} {l : List α} {l' : List β}
    (len : l.length = l'.length) : l.isEmpty = l'.isEmpty :=
  Bool.eq_iff_iff.2 (by rw [List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, len])

section Step

variable {m m' : Moves F} {reached : ℕ → Prop} {bare : F → ℕ → Prop} {op op' : Op F}
  {rule : Rule F}

/-- Such a rule raises the bar for both states or for neither. -/
theorem Sim.raises {c c' : State F} {reads assigns : ℕ → Prop} {saved : List (Reader F)}
    (sim : Sim m bare .all c c' reads assigns saved) (ends : RegistersEnd c)
    (same : SameOp bare op op') (out : (step c op).2 = (step c' op').2) (blind : rule.Blind m bare) :
    rule.raises c op = rule.raises c' op' := by
  cases same with
  | plain => rfl
  | same =>
    unfold Rule.raises Op.stored
    rw [← out]
    split
    · next ok =>
      cases op.stores with
      | none => rfl
      | some x =>
        have found := sim.value ends x
        have rel := found.rel
        simp only [Option.bind_some]
        generalize c.value x = a, c'.value x = a' at found rel
        cases found with
        | nothing => rfl
        | @free v p moved =>
          -- Two variables are in the same order in both states.
          have back : refersBack c op (.var v) = refersBack c' op (.var p) := by
            simp only [refersBack]
            rcases sim.writes ends (.same op)
                (fun f n _ _ eq => by rw [← out, ok] at eq; cases eq)
              with ⟨none, none', _⟩ | ⟨w, q, _, _, _, write⟩
            · rw [none, none']; rfl
            · rw [write.wrote, write.wrote']
              exact decide_eq_decide.2 (Nat.not_lt.symm.trans
                ((not_congr (sim.fits.lt_iff write.moved moved)).trans Nat.not_lt))
          exact congrArg (fun b => !(false || (rule.older && b))) back
        | shared len | located len | plain _ len =>
          cases rel with | some h =>
          rcases blind with ⟨small, older, rfl⟩ | plain
          · simp only [Rule.byFunctor, Option.all_some, Ref.fixed_and_constantIn]
            simp only [Ref.constantIn, refersBack, isEmpty_congr len]
          · obtain ⟨fixed, eq⟩ := plain.fixed_eq _ h.1.sends
            simp only [Option.all_some, refersBack, ← fixed]
            cases here : Ref.fixed _ with
            | false => rfl
            | true => rw [eq here]
        | constant ok =>
          rcases blind with ⟨small, older, rfl⟩ | plain
          · rfl
          · exact (plain.bare _ _ ok).elim
    · rfl

/-- **Every operation keeps the readers alike and tells both programs the same**, where following
ends, if the bar goes up in both or in neither, and if no operation needs a location that is not
there. -/
theorem Carried.step {l l' : Layered F}
    (carried : Carried bare l.bar l'.bar m reached l.toView l'.toView l.layers l'.layers)
    (tidy : l.tidy = l'.tidy) (whole : l.tidy = true ∨ ∀ v, reached v) (ends : Ends l.state)
    (same : SameOp bare op op') (named : ∀ f n, op.Needs l.state f n → bare f n →
      (AssignableArguments.step l'.state op').2 ≠ .unnamed)
    (raises : l.rule.raises l.state op = l'.rule.raises l'.state op') :
    l.out op = l'.out op' ∧ ∃ (m' : Moves F) (reached' : ℕ → Prop),
      (m.Plain bare → m'.Plain bare) ∧ ((∀ v, reached v) → ∀ v, reached' v) ∧
      Carried bare (l.step op).bar (l'.step op').bar m' reached' (l.step op).toView
        (l'.step op').toView (l.step op).layers (l'.step op').layers := by
  by_cases controls : op.Controls
  · cases same with
    | plain => exact controls.elim
    | same =>
      clear ends named raises
      obtain ⟨c, ls, bar, rule, tidy'⟩ := l
      obtain ⟨c', ls', bar', rule', _⟩ := l'
      cases tidy
      cases op with
      | save => exact ⟨rfl, m, reached, id, id, carried.save⟩
      | retry =>
        cases carried with
        | last fits now le le' => exact ⟨rfl, m, reached, id, id, .last fits now le le'⟩
        | more _ _ up _ rest =>
          exact ⟨rfl, m.below _ _, _, fun plain => ⟨plain.1, fun v t is => plain.2 v t is.1,
            fun p t is => plain.3 p t is.1⟩, fun all v => up v (all v), rest⟩
      | cut n => exact ⟨rfl, m, reached, id, id, carried.cuts whole n⟩
      | _ => exact controls.elim
  · have free : ¬ op'.Controls := by
      cases same with
      | same => exact controls
      | plain => exact id
    obtain ⟨out, eq⟩ := l.step_of_free controls
    obtain ⟨out', eq'⟩ := l'.step_of_free free
    rw [eq, eq', out, out']
    have sim : Sim (m.on reached) bare .all l.state l'.state (fun _ => True) (fun _ => True) [] :=
      carried.alike.sim (c := l.state) (c' := l'.state)
    obtain ⟨outs, m₁, _, _, _, grows, sim'⟩ :=
      sim.of_step ends same (fun no => (no rfl).elim) named nofun
    refine ⟨outs, ?_⟩
    have le := (step_effect l.state op).next_le
    have le' := (step_effect l'.state op').next_le
    -- What is new is reached.
    obtain ⟨m', fits, more, rfl⟩ := carried.fits.extend grows sim'.fits le le'
    have new' : (∀ v t, m'.replaced v t → m.replaced v t ∨ l.next ≤ v) ∧
        ∀ p t, m'.inserted p t → m.inserted p t ∨ l'.next ≤ p :=
      ⟨fun v t is => (more.replaced v t is).imp_right And.left,
        fun p t is => .inl (more.inserted p t is)⟩
    have plain : m.Plain bare → m'.Plain bare := (·.grows more)
    have all : (∀ v, reached v) → ∀ v, reached v ∨ l.next ≤ v := fun all v => .inl (all v)
    cases raised : l.rule.raises l.state op with
    | true =>
      obtain ⟨x, stores⟩ := Rule.stores_of_raises raised
      obtain ⟨x', stores'⟩ := Rule.stores_of_raises (raises.symm.trans raised)
      rw [← raises, raised, l.recorded_of_stores stores, l'.recorded_of_stores stores']
      have up : Carried bare (AssignableArguments.step l.state op).1.next
          (AssignableArguments.step l'.state op').1.next m' (fun v => reached v ∨ l.next ≤ v)
          _ _ _ _ :=
        carried.raise fits sim'.alike more.sub more.new new' (fun _ _ => .inl) (fun _ => id) le le'
          fun v p moved outside => by
            rcases sim.writes ends.registers same named with
              ⟨unwritten, unwritten', _⟩ | ⟨w, q, undone, s, s', write⟩
            · exact ⟨fun lt => store_of_unwritten controls lt fun _ => by rw [unwritten]; nofun,
                fun lt => store_of_unwritten free lt fun _ => by rw [unwritten']; nofun⟩
            · have apart : v ≠ w := fun eq => outside (.inl (eq ▸ write.moved.2))
              have apart' : p ≠ q := fun eq =>
                apart (fits.apart (eq ▸ moved) (more.sub.1 _ _ write.moved.1))
              rw [write.step, write.step']
              cases undone <;>
                exact ⟨fun _ => Function.update_of_ne apart _ _,
                  fun _ => Function.update_of_ne apart' _ _⟩
      rw [next_of_stores stores, next_of_stores stores'] at up
      exact ⟨m', _, plain, all, up⟩
    | false =>
      have raised' := raises.symm.trans raised
      rw [raised']
      rcases sim.writes ends.registers same named with
        ⟨unwritten, unwritten', _⟩ | ⟨w, p, undone, s, s', write⟩
      · rw [unwritten, unwritten']
        by_cases put : ∃ k x, op = .put k x
        · obtain ⟨k, x, rfl⟩ := put
          cases same
          have puts : ∀ c : State F,
              (AssignableArguments.step c (.put k x)).1.heap.store = c.heap.store ∧
              (AssignableArguments.step c (.put k x)).1.kept = match c.value x with
                | some r => Function.update c.kept k (some r)
                | none => c.kept := by
            intro c
            simp only [AssignableArguments.step]
            cases c.value x <;> exact ⟨rfl, rfl⟩
          have found := (sim.value ends.registers x).rel
          refine ⟨m', _, plain, all, carried.change fits sim'.alike more.sub more.new new'
            (fun _ _ => .inl) (fun _ => id) le le' (.inl ⟨rfl, rfl⟩)
            (fun v p _ => .inl ⟨fun _ => congrFun (puts l.state).1 v,
              fun _ => congrFun (puts l'.state).1 p⟩) fun k' => ?_⟩
          show (AssignableArguments.step l.state (.put k x)).1.kept k' = l.kept k' ∧
              (AssignableArguments.step l'.state (.put k x)).1.kept k' = l'.kept k' ∨
            ∀ b b', _ → _ → Option.Rel _ ((AssignableArguments.step l.state (.put k x)).1.kept k')
              ((AssignableArguments.step l'.state (.put k x)).1.kept k')
          rw [(puts l.state).2, (puts l'.state).2]
          cases at_x : l.state.value x with
          | none =>
            rw [at_x] at found
            generalize l'.state.value x = a' at found
            cases found
            exact .inl ⟨rfl, rfl⟩
          | some r =>
            rw [at_x] at found
            cases at_x' : l'.state.value x with
            | none => rw [at_x'] at found; cases found
            | some r' =>
            rw [at_x'] at found
            cases found with | some found =>
            by_cases here : k' = k
            · subst here
              have stored : ∀ {c : State F} {r : Ref F}, c.value x = some r →
                  Op.stored c (.put k' x) = some r := fun at_x => by
                simp only [Op.stored, AssignableArguments.step, at_x, Op.stores, Option.bind_some]
              rcases Rule.low raised (stored at_x) with fixed | ⟨_, _, _, wrote, _⟩
              · rcases Rule.low raised' (stored at_x') with fixed' | ⟨_, _, _, wrote, _⟩
                · refine .inr fun b b' _ _ => ?_
                  simp only [Function.update_self]
                  exact .some (.of_fixed _ r found.1.sends fixed fixed')
                · cases wrote
              · cases wrote
            · exact .inl ⟨Function.update_of_ne here _ _, Function.update_of_ne here _ _⟩
        · have grown := grown_of_unwritten unwritten controls fun k x eq => put ⟨k, x, eq⟩
          have grown' : Grown l'.state (AssignableArguments.step l'.state op').1 := by
            cases same with
            | same => exact grown_of_unwritten unwritten' free fun k x eq => put ⟨k, x, eq⟩
            | plain => exact grown_of_unwritten unwritten' free nofun
          exact ⟨m', _, plain, all, carried.change fits sim'.alike more.sub more.new new'
            (fun _ _ => .inl) (fun _ => id) le le' (.inl ⟨rfl, rfl⟩)
            (fun v p _ => .inl ⟨grown.store v, grown'.store p⟩)
            fun k => .inl ⟨congrFun grown.kept k, congrFun grown'.kept k⟩⟩
      · refine ⟨m, reached, id, id, ?_⟩
        rw [write.wrote, write.wrote', write.step, write.step']
        have sends := heads_sends write.heads
        cases undone with
        | true => exact carried.write write.moved.1 write.moved.2 sends
        | false =>
          refine carried.change carried.fits (carried.alike.update write.moved sends) (.refl m)
            (fun _ _ => .inl) ⟨fun _ _ => .inl, fun _ _ => .inl⟩ (fun _ _ => id) (fun _ => .inl)
            (Nat.le_refl _) (Nat.le_refl _) (.inl ⟨rfl, rfl⟩) (fun v q moved => ?_)
            fun _ => .inl ⟨rfl, rfl⟩
          by_cases here : v = w
          · subst here
            obtain rfl := carried.fits.one_place moved write.moved.1
            refine .inr ⟨write.moved.2, fun b b' _ _ lt lt' => ?_⟩
            show Option.Rel _ (Function.update l.store v s v) (Function.update l'.store q s' q)
            rw [Function.update_self, Function.update_self]
            have content := write.content
            have content' := write.content' rfl
            have heads := write.heads
            cases heads with
            | none => exact .none
            | @some r r' heads =>
              obtain ⟨_, _, stored⟩ := content r rfl
              obtain ⟨x, stores, value⟩ := stored rfl
              obtain ⟨x', stores', value'⟩ := content' r' rfl
              have stored : op.stored l.state = some r := by
                rw [Op.stored, write.step, stores]
                exact value
              have stored' : op'.stored l'.state = some r' := by
                rw [Op.stored, write.step', stores']
                exact value'
              rcases Rule.low raised stored with fixed | ⟨u, w, rfl, wrote, le⟩
              · rcases Rule.low raised' stored' with fixed' | ⟨u, w, rfl, _, _⟩
                · exact .some (.of_fixed _ r heads.sends fixed fixed')
                · cases heads; cases fixed
              · obtain rfl : w = v :=
                  congrArg Prod.fst (Option.some.inj (wrote.symm.trans write.wrote))
                cases heads with
                | moved at_u =>
                  have le' := Nat.not_lt.1
                    (mt (carried.fits.lt_iff moved at_u.1).2 (Nat.not_lt.2 le))
                  exact .some (.moved ⟨⟨at_u.1, Nat.lt_of_le_of_lt le lt,
                    Nat.lt_of_le_of_lt le' lt'⟩, at_u.2⟩)
          · exact .inl ⟨fun _ => Function.update_of_ne here _ _, fun _ => Function.update_of_ne
              (fun eq => here (carried.fits.apart (eq ▸ moved) write.moved.1)) _ _⟩

/-- **Two such machines give the same outputs**, and their readers still find the same afterwards,
if following ends in one of them, and no operation of the second needs a location that is missing.
Only a constant has none that could be missing. Either their bars go up at the same operations, or
they have the same rule, and it cannot tell them apart. -/
theorem Carried.outs_eq {l l' : Layered F} {ops ops' : List (Op F)}
    (carried : Carried bare l.bar l'.bar m reached l.toView l'.toView l.layers l'.layers)
    (tidy : l.tidy = l'.tidy) (whole : l.tidy = true ∨ ∀ v, reached v)
    (same : List.Forall₂ (SameOp bare) ops ops') (ends : l.Follows ops ∨ l'.Follows ops')
    (named : (∀ f n, bare f n → n = 0) ∨ Out.unnamed ∉ l'.outs ops')
    (raised : l.raised ops = l'.raised ops' ∨ l.rule = l'.rule ∧ l.rule.Blind m bare) :
    l.outs ops = l'.outs ops' ∧ (l.Follows ops ∧ l'.Follows ops') ∧
      ∃ (m' : Moves F) (reached' : ℕ → Prop), (m.Plain bare → m'.Plain bare) ∧
        ((∀ v, reached v) → ∀ v, reached' v) ∧
        Carried bare (l.after ops).bar (l'.after ops').bar m' reached' (l.after ops).toView
          (l'.after ops').toView (l.after ops).layers (l'.after ops').layers := by
  induction same generalizing l l' m reached with
  | nil => exact ⟨rfl, ⟨trivial, trivial⟩, m, reached, id, id, carried⟩
  | @cons op op' ops ops' here _ ih =>
    have sim : Sim (m.on reached) bare .all l.state l'.state (fun _ => True) (fun _ => True) [] :=
      carried.alike.sim (c := l.state) (c' := l'.state)
    have now : Ends l.state := ends.elim (·.1) fun ends => sim.ends_iff.2 ends.1
    have there : ∀ f n, op.Needs l.state f n → bare f n →
        (AssignableArguments.step l'.state op').2 ≠ .unnamed := by
      intro f n needs ok eq
      refine named.elim (fun constants => needs.pos (constants f n ok)) fun no =>
        no (List.mem_cons.2 (.inl ?_))
      cases here with
      | plain => exact needs.elim
      | same => cases op with
        | assign | same => exact eq.symm
        | _ => exact needs.elim
    have raises : l.rule.raises l.state op = l'.rule.raises l'.state op' :=
      raised.elim (fun eq => (List.cons.inj eq).1) fun ⟨rule, blind⟩ => rule ▸
        sim.raises now.registers here (sim.of_step now here (fun no => (no rfl).elim) there nofun).1
          (blind.imp_right (·.on reached))
    obtain ⟨out, m', reached', plain, all, next⟩ := carried.step tidy whole now here there raises
    obtain ⟨rule, tidy₁⟩ := l.step_same op
    obtain ⟨rule', tidy₁'⟩ := l'.step_same op'
    obtain ⟨outs, follows, m'', reached'', plain', all', last⟩ := ih next
      (tidy₁.trans (tidy.trans tidy₁'.symm)) (whole.imp tidy₁.trans all) (ends.imp (·.2) (·.2))
      (named.imp_right fun no mem => no (.tail _ mem))
      (raised.imp (fun eq => (List.cons.inj eq).2) fun ⟨eq, blind⟩ =>
        ⟨rule.trans (eq.trans rule'.symm), rule ▸ blind.imp_right plain⟩)
    exact ⟨congrArg₂ List.cons out outs, ⟨⟨now, follows.1⟩, sim.ends_iff.1 now, follows.2⟩, m'',
      reached'', fun is => plain' (plain is), fun is => all' (all is), last⟩

end Step

end Mettapedia.Machines.AssignableArguments
