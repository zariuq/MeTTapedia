module

public import Mettapedia.Machines.AssignableArguments.CollectedRecords
public import Mettapedia.Machines.AssignableArguments.NeededRecords

/-!
# Values that move together

Between two queries no alternative is open. No retry can still take anything back, and what a later
query reads starts from the kept values. In a *joint move* (`JointMove`) every variable that they
reach gets one new number, in the old order, and all values and all contents are rewritten with this
one renaming.

* **No later program notices a joint move**, whatever it stores for good, in the model
  (`JointMove.outs_eq`) and in the machine with its bar (`JointMove.machine_outs_eq`). Nothing has to
  be settled for this. It is enough that following variables ends. The bar may start anywhere up to
  the new frontier.
* `joint_moves_unnoticed`, `machine_joint_moves_unnoticed`: so programs may run one after the other,
  and all values may move before any of them.
* `late_queries_unnoticed`: on the machine that decides at the retry they may also be collected in
  the middle. When no alternative is open, a joint move is all that is asked of a collection
  (`JointMove.collected`). Following variables ends in all these programs if the newer of two free
  variables refers to the older (`late_follows_in_turn`).
* `Late.Run.moved`: **so it is in the middle of a run.** All that the computation can read after
  collections is a joint move of what it would read without them.
* `State.dense`: the new numbers may be the first ones, the rank of each variable among those that
  are reached. This is a joint move (`State.dense_jointMove`), and it may come before every program
  (`dense_between`, `machine_dense_between`, `late_dense_between`).
* `late_undone_unnoticed`: **after a query that is undone the machine may start from the beginning
  again**, with the bar at 0 and without a record or a note. All that is left can be read from the
  registers of the save and from the kept values.
* **The identity of a location.** Someone who comes through another path sees what is assigned to a
  location exactly when the way from the location at the end of his path goes through it
  (`deref_assigned`; as a test that a program can make, `change_seen_iff`). This need not be the same
  location: an argument may refer to a free argument of another term. Where the second location is
  free or holds a term it is the same one (`change_seen_iff_eq`), and in general two locations are
  one exactly when each shows what is assigned to the other (`one_location_iff`). A joint move keeps
  both relations through every later program, in the model (`JointMove.sameLocations`) and in the
  machine (`JointMove.machine_sameLocations`). On the machine that decides at the retry every
  collection does, at any time (`Late.Run.sameLocations`).

A copying collector moves values in this way: it leaves the new address where a value was, and whoever
comes there later takes it (C. J. Cheney, *A nonrecursive list compacting algorithm*, Communications
of the ACM 13 (11), 677–678, 1970). That is one renaming for all. But such a collector gives out the
addresses in the order in which it comes to the values, and here they have to be in the old order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u v

variable {F : Type u}

/-! ## States without alternatives -/

section Alike

variable {m : Moves F} {bare : F → ℕ → Prop} {ops : List (Op F)}

theorem Moves.on_of_all {reached : ℕ → Prop} (all : ∀ v, reached v) : m.on reached = m := by
  obtain rfl : reached = fun _ => True := funext fun v => propext ⟨fun _ => trivial, fun _ => all v⟩
  exact m.on_all

theorem State.of_no_live {c : State F} (live : c.live = []) : {c with live := []} = c := by
  rw [← live]

/-- **Two states without alternatives run alike when the computation finds the same in both**,
whatever a program stores for good, if following variables ends in one of them. A constant may have
locations in one of them and none in the other. -/
theorem Alike.outs_eq {c c' : State F} (alike : Alike m bare c.view c'.view) (live : c.live = [])
    (live' : c'.live = []) (constants : ∀ f n, bare f n → n = 0)
    (ends : FollowingEnds c ops ∨ FollowingEnds c' ops) :
    outs c ops = outs c' ops ∧ ∃ m', m.Grows bare c.next c'.next m' ∧
      Alike m' bare (after c ops).view (after c' ops).view := by
  have sim := alike.sim
  rw [State.of_no_live live, State.of_no_live live'] at sim
  obtain ⟨outs, m', _, _, _, grows, sim'⟩ := sim.run (List.forall₂_same.2 fun op _ => .same op)
    (fun no => (no rfl).elim) (fun _ => ends)
    (fun _ _ _ f n _ needs ok => (needs.pos (constants f n ok)).elim) nofun
  exact ⟨outs, m', grows, sim'.alike⟩

theorem Machine.layered_layers {k : Machine F} (live : k.live = []) : k.layered.layers = [] := by
  show layersOf _ _ _ k.live k.own = []
  rw [live]
  rfl

theorem Machine.after_rule (k : Machine F) (ops : List (Op F)) : (k.after ops).rule = k.rule := by
  induction ops generalizing k with
  | nil => rfl
  | cons op rest ih => exact ih (k.step op)

theorem Late.layered_layers {m : Late F} (live : m.live = []) : m.layered.layers = [] := by
  show layersOf _ _ _ m.live m.own = []
  rw [live]
  rfl

/-- Without alternatives any bar up to the frontier will do. -/
theorem Machine.Nested.of_idle {k : Machine F} (live : k.live = []) (own : k.own = [])
    (bar : k.bar ≤ k.next) : k.Nested where
  length := by rw [live, own]; rfl
  own := own ▸ List.pairwise_singleton _ _
  bar := bar
  marks := live ▸ List.pairwise_singleton _ _

/-- **And so do two machines with layers**, if their rule cannot tell the two states apart. Their bars
may lie anywhere up to the frontier. -/
theorem Alike.layered_outs_eq {l l' : Layered F} (alike : Alike m bare l.toView l'.toView)
    (layers : l.layers = []) (layers' : l'.layers = []) (bar : l.bar ≤ l.next)
    (bar' : l'.bar ≤ l'.next) (constants : ∀ f n, bare f n → n = 0) (tidy : l.tidy = l'.tidy)
    (rule : l.rule = l'.rule) (blind : l.rule.Blind m bare) (ends : l.Follows ops ∨ l'.Follows ops) :
    l.outs ops = l'.outs ops ∧ ∃ m' : Moves F, (m.Plain bare → m'.Plain bare) ∧
      Alike m' bare (l.after ops).toView (l'.after ops).toView := by
  have carried : Carried bare l.bar l'.bar m (fun _ => True) l.toView l'.toView l.layers
      l'.layers := by
    rw [layers, layers']
    exact alike.carried bar bar'
  obtain ⟨outs, _, m', _, plain, all, last⟩ := carried.outs_eq tidy (.inr fun _ => trivial)
    (List.forall₂_same.2 fun op _ => .same op) ends (.inl constants) (.inr ⟨rule, blind⟩)
  have last := last.alike
  rw [Moves.on_of_all (all fun _ => trivial)] at last
  exact ⟨outs, m', plain, last⟩

/-- And two machines with a log. -/
theorem Alike.machine_outs_eq {k k' : Machine F}
    (alike : Alike m bare k.toState.view k'.toState.view) (nested : k.Nested) (nested' : k'.Nested)
    (live : k.live = []) (live' : k'.live = []) (constants : ∀ f n, bare f n → n = 0)
    (rule : k.rule = k'.rule) (blind : k.rule.Blind m bare)
    (ends : k.FollowingEnds ops ∨ k'.FollowingEnds ops) :
    k.outs ops = k'.outs ops ∧ ∃ m' : Moves F, (m.Plain bare → m'.Plain bare) ∧
      Alike m' bare (k.after ops).toState.view (k'.after ops).toState.view := by
  have run := Alike.layered_outs_eq (l := k.layered) (l' := k'.layered) alike
    (Machine.layered_layers live) (Machine.layered_layers live') nested.bar nested'.bar constants rfl
    rule blind (ends.imp (Machine.layered_follows nested) (Machine.layered_follows nested'))
  rwa [Machine.layered_outs nested, Machine.layered_outs nested', Machine.layered_after nested,
    Machine.layered_after nested'] at run

end Alike

/-! ### Variables that correspond -/

section Back

variable {m : Moves F} {bare : F → ℕ → Prop} {v w p q : ℕ} {c c' : View F}

/-- After plain moves the computation reads only variables that are moved, and these are
allocated. -/
theorem Alike.reads_allocated {c : State F} (alike : Alike m bare c.view c') (plain : m.Plain bare)
    (read : Reads c (.var v)) : v < c.next := by
  cases ((alike.back plain.bare).closed plain.back).within
    (fun _ ⟨_, moved⟩ => alike.fits.moved_lt moved) read with
  | var moved => exact moved.elim fun _ => alike.fits.moved_lt

/-- Corresponding ways lead to corresponding variables. -/
theorem Alike.passes (alike : Alike m bare c c') (plain : m.Plain bare) {l : List ℕ}
    {r r' : Ref F} (path : Passes c.store r l (.var v)) (sends : m.Sends bare r r')
    (moved : m.moved v p) : ∃ l', Passes c'.store r' l' (.var p) := by
  generalize eq : (Ref.var v : Ref F) = s at path
  induction path generalizing r' with
  | here =>
    subst eq
    cases plain.heads sends with
    | moved moved' => exact alike.fits.one_place moved' moved ▸ ⟨[], .here⟩
  | @bound u r s l found _ ih =>
    cases plain.heads sends with
    | @moved _ q moved' =>
      have rel := alike.store u q moved'
      rw [found] at rel
      generalize there : c'.store q = a at rel
      cases rel with
      | some sends =>
        obtain ⟨l', path⟩ := ih sends eq
        exact ⟨q :: l', .bound there path⟩

/-- **One variable is on the way from another one exactly when its place is on the way from the place
of the other.** -/
theorem Alike.passes_iff (alike : Alike m bare c c') (plain : m.Plain bare) (moved : m.moved v p)
    (moved' : m.moved w q) : (∃ l, Passes c.store (.var w) l (.var v)) ↔
      ∃ l, Passes c'.store (.var q) l (.var p) :=
  ⟨fun ⟨_, path⟩ => alike.passes plain path (.moved moved') moved,
    fun ⟨_, path⟩ => (alike.back plain.bare).passes plain.back path
      (.moved (m := m.back) moved') moved⟩

end Back

/-! ## A joint move -/

/-- **A joint move.** No alternative is open, before or afterwards. Every variable that the registers
and the kept values reach has a place, in the old order, and all that they reach is rewritten with
these places. Of the other variables nothing is asked. -/
structure JointMove (c c' : State F) (place : ℕ → ℕ) : Prop where
  live : c.live = []
  live' : c'.live = []
  order : ∀ v w, Reads c (.var v) → Reads c (.var w) → v < w → place v < place w
  room : ∀ v, Reads c (.var v) → place v < c'.next
  moved : View.Moved (fun v => Reads c (.var v)) place c.view c'.view

section Move

variable {m : Moves F} {place : ℕ → ℕ} {c c' : State F} {ops : List (Op F)}

/-- **After a joint move the computation finds the same.** -/
theorem JointMove.alike (move : JointMove c c' place)
    (allocated : ∀ v, Reads c (.var v) → v < c.next) :
    Alike {moved := fun v p => Reads c (.var v) ∧ place v = p} (fun _ _ => False) c.view c'.view :=
  move.moved.alike c.closed allocated move.room move.order

/-- What it reads has moved with the rest. -/
theorem JointMove.reads (move : JointMove c c' place)
    (allocated : ∀ v, Reads c (.var v) → v < c.next) {r : Ref F} (read : Reads c r) :
    Reads c' (r.move place) := by
  have moved {s t : Ref F} (path : Reaches c.heap.store s t) (at_s : Reads c s) :
      Reaches c'.heap.store (s.move place) (t.move place) := by
    induction path with
    | here => exact .here
    | @bound v _ _ found _ ih =>
      exact .bound ((move.moved.store v at_s (allocated v at_s)).trans (congrArg _ found))
        (ih (at_s.trans (.bound found .here)))
    | part mem _ ih =>
      rw [Ref.move, moveAll_eq_map]
      exact .part (List.mem_map_of_mem mem) (ih (at_s.trans (.part mem .here)))
    | cell mem _ ih => exact .cell (List.mem_map_of_mem mem) (ih (at_s.trans (.cell mem .here)))
  rcases read with ⟨s, mem, path⟩ | ⟨k, s, found, path⟩
  · exact .inl ⟨_, (move.moved.regs ▸ List.mem_map_of_mem mem : _ ∈ c'.view.regs),
      moved path (.inl ⟨s, mem, .here⟩)⟩
  · exact .inr ⟨k, _, (move.moved.kept k).trans (congrArg _ found),
      moved path (.inr ⟨k, s, found, .here⟩)⟩

/-- **No later program notices a joint move**, whatever it stores for good later and however it
saves and retries, if following variables ends (as in `followingEnds_of_newerToOlder`). -/
theorem JointMove.outs_eq (move : JointMove c c' place)
    (allocated : ∀ v, Reads c (.var v) → v < c.next) (ends : FollowingEnds c ops) :
    outs c ops = outs c' ops :=
  ((move.alike allocated).outs_eq move.live move.live' (fun _ _ => False.elim) (.inl ends)).1

/-- **In the machine no later program notices it either**, whatever the rule is for its bar. The bar
may start anywhere up to the new frontier (`Machine.Nested.of_idle`). -/
theorem JointMove.machine_outs_eq {k k' : Machine F} (move : JointMove k.toState k'.toState place)
    (allocated : ∀ v, Reads k.toState (.var v) → v < k.next) (nested : k.Nested)
    (nested' : k'.Nested) (rule : k.rule = k'.rule) (ends : k.FollowingEnds ops) :
    k.outs ops = k'.outs ops :=
  ((move.alike allocated).machine_outs_eq nested nested' move.live move.live'
    (fun _ _ => False.elim) rule (.inr (plain_moved _)) (.inl ends)).1

open Classical in
/-- **When the computation finds the same in two states, and each variable has a place, then all that
it reads has moved jointly.** The logs and the alternatives are left out here. -/
theorem Alike.jointMove {bare : F → ℕ → Prop} {c c' : View F} (alike : Alike m bare c c')
    (plain : m.Plain bare) : ∃ place, JointMove c.state c'.state place := by
  let place (v : ℕ) : ℕ := if h : ∃ p, m.moved v p then h.choose else 0
  have at_place (v p : ℕ) (moved : m.moved v p) : p = place v := by
    have some : ∃ p, m.moved v p := ⟨p, moved⟩
    exact (alike.fits.one_place moved some.choose_spec).trans (dite_eq_left some).symm
  have reads {v : ℕ} (read : Reads c.state (.var v)) : m.moved v (place v) := by
    cases View.Closed.within (c := c.state) ((alike.back plain.bare).closed plain.back)
      (fun _ ⟨_, moved⟩ => alike.fits.moved_lt moved) read with
    | var moved => exact moved.elim fun p moved => at_place v p moved ▸ moved
  have content {a a' : Option (Ref F)} (rel : Option.Rel (m.Sends bare) a a') :
      a' = a.map (Ref.move place) := by
    cases rel with
    | none => rfl
    | some sends => exact congrArg some (plain.eq_move at_place _ sends)
  have regs {l l' : List (Ref F)} (rel : List.Forall₂ (m.Sends bare) l l') :
      l' = l.map (Ref.move place) := by
    induction rel with
    | nil => rfl
    | cons sends _ ih => exact congrArg₂ List.cons (plain.eq_move at_place _ sends) ih
  exact ⟨place, rfl, rfl, fun v w read read' => alike.fits.order (reads read) (reads read'),
    fun v read => alike.fits.place_lt (reads read),
    fun v read _ => content (alike.store v _ (reads read)), regs alike.regs,
    fun k => content (alike.kept k)⟩

/-- **Whatever was collected on the way, all that the computation can still read has moved jointly.**
The machine that is never collected has the kept values, the contents and the registers that the rest
of the program mentions. What the run comes to is their image under one renaming in the old order. -/
theorem Late.Run.moved {m n : Late F} {ops rest : List (Op F)} {out : List (Out F)}
    (run : m.Run ops out n rest) (noted : m.Noted) (allocated : m.layered.Allocated)
    (ends : m.layered.Follows ops) : ∃ first gone regs place, ops = first ++ rest ∧
      Spares gone rest ∧ Forgot gone.1 (m.after first).regs regs ∧
        JointMove (View.state {(m.after first).toState.view with regs := regs}) n.toState.view.state
          place := by
  obtain ⟨first, split, _, gone, l₁, spares, forgotten, like, _⟩ := run.renumbered noted allocated ends
  obtain ⟨⟨moves, found, plain, carried⟩, _, _⟩ := like
  cases forgotten with | @intro regs _ forgot _ =>
  obtain ⟨place, move⟩ := carried.alike.jointMove (plain.on found)
  exact ⟨first, gone, regs, place, split, spares, forgot, move⟩

end Move

/-! ### The first numbers -/

section Dense

open CellHeapPacking

variable {c : State F}

open Classical in
/-- The variables that the computation reads. -/
noncomputable def State.reached (c : State F) : Finset ℕ :=
  (Finset.range c.next).filter fun v => Reads c (.var v)

open Classical in
theorem State.mem_reached (allocated : ∀ v, Reads c (.var v) → v < c.next) {v : ℕ} :
    v ∈ c.reached ↔ Reads c (.var v) :=
  Finset.mem_filter.trans
    ⟨And.right, fun read => ⟨Finset.mem_range.2 (allocated v read), read⟩⟩

/-- **All that the computation reads, moved to the first numbers**: each variable to its rank among
those that are read. Nothing else is left, and no record. -/
noncomputable def State.dense (c : State F) : State F :=
  c.compact (fun _ => false) (rank c.reached) (unrank c.reached) c.reached.card

/-- **This is a joint move.** -/
theorem State.dense_jointMove (live : c.live = [])
    (allocated : ∀ v, Reads c (.var v) → v < c.next) : JointMove c c.dense (rank c.reached) where
  live := live
  live' := by
    show c.live.map _ = []
    rw [live]
    rfl
  order _ _ read _ := (below_mark_iff ((State.mem_reached allocated).2 read)).2
  room _ read := (unrank_rank ((State.mem_reached allocated).2 read)).2
  moved :=
    { store := fun v read _ => by
        show (c.heap.store (unrank c.reached (rank c.reached v))).map _ = _
        rw [(unrank_rank ((State.mem_reached allocated).2 read)).1]
        rfl
      regs := rfl
      kept := fun _ => rfl }

/-- Every variable below the new frontier is read. -/
theorem State.dense_full (live : c.live = []) (allocated : ∀ v, Reads c (.var v) → v < c.next)
    {p : ℕ} (lt : p < c.dense.next) : Reads c.dense (.var p) := by
  have read := (State.mem_reached allocated).1 (original_kept c.reached ⟨p, lt⟩)
  have moved := (State.dense_jointMove live allocated).reads allocated read
  rwa [Ref.move, rank_original_address c.reached ⟨p, lt⟩] at moved

/-- So no later program notices that the values get the first numbers. -/
theorem dense_unnoticed (live : c.live = []) (allocated : ∀ v, Reads c (.var v) → v < c.next)
    {ops : List (Op F)} (ends : FollowingEnds c ops) : outs c ops = outs c.dense ops :=
  (State.dense_jointMove live allocated).outs_eq allocated ends

/-- The machine after such a move, with its bar at the start again. -/
noncomputable def Machine.dense (k : Machine F) : Machine F :=
  {toState := k.toState.dense, rule := k.rule}

end Dense

/-! ## One program after the other -/

section InTurn

variable {S : Type v}

/-- **Programs one after the other.** `run` gives the outputs of a program and the state that it
leaves for the next one. Between two programs the state may change as `moves` allows. -/
inductive InTurn (run : S → List (Op F) → List (Out F) × S) (moves : S → S → Prop) :
    S → List (List (Op F)) → List (List (Out F)) → Prop
  | done {s : S} : InTurn run moves s [] []
  | next {s : S} {ops : List (Op F)} {rest : List (List (Op F))} {out : List (List (Out F))} :
      InTurn run moves (run s ops).2 rest out →
      InTurn run moves s (ops :: rest) ((run s ops).1 :: out)
  | move {s s' : S} {programs : List (List (Op F))} {out : List (List (Out F))} :
      moves s s' → InTurn run moves s' programs out → InTurn run moves s programs out

/-- Their outputs when nothing changes in between. -/
def inTurn (run : S → List (Op F) → List (Out F) × S) : S → List (List (Op F)) → List (List (Out F))
  | _, [] => []
  | s, ops :: rest => (run s ops).1 :: inTurn run (run s ops).2 rest

/-- `fine` holds of each program and the state in which it begins. -/
def Throughout (run : S → List (Op F) → List (Out F) × S) (fine : S → List (Op F) → Prop) :
    S → List (List (Op F)) → Prop
  | _, [] => True
  | s, ops :: rest => fine s ops ∧ Throughout run fine (run s ops).2 rest

variable {run run' : S → List (Op F) → List (Out F) × S} {moves rel : S → S → Prop}
  {fine : S → List (Op F) → Prop} {s₀ s : S} {programs : List (List (Op F))}

/-- When related states give the same outputs and leave related states, and a change keeps them
related, the changes cannot be noticed. -/
theorem InTurn.outs_eq {out : List (List (Out F))} (turn : InTurn run moves s programs out)
    (same : ∀ s₀ s ops, rel s₀ s → fine s₀ ops →
      (run s₀ ops).1 = (run s ops).1 ∧ rel (run s₀ ops).2 (run s ops).2)
    (moved : ∀ s₀ s s', rel s₀ s → moves s s' → rel s₀ s') (here : rel s₀ s)
    (all : Throughout run fine s₀ programs) : out = inTurn run s₀ programs := by
  induction turn generalizing s₀ with
  | done => rfl
  | next _ ih =>
    obtain ⟨outs, rest⟩ := same _ _ _ here all.1
    exact congrArg₂ List.cons outs.symm (ih rest all.2)
  | move moves _ ih => exact ih (moved _ _ _ here moves) all

theorem inTurn_eq (same : ∀ s₀ s ops, rel s₀ s → fine s₀ ops →
      (run s₀ ops).1 = (run' s ops).1 ∧ rel (run s₀ ops).2 (run' s ops).2) (here : rel s₀ s)
    (all : Throughout run fine s₀ programs) : inTurn run' s programs = inTurn run s₀ programs := by
  induction programs generalizing s₀ s with
  | nil => rfl
  | cons ops rest ih =>
    obtain ⟨outs, next⟩ := same _ _ _ here all.1
    exact congrArg₂ List.cons outs.symm (ih next all.2)

/-- To show something of all programs, find what holds at the start and is left by each of them. -/
theorem Throughout.imp {down : S → List (Op F) → Prop} {P : S → Prop}
    (step : ∀ s ops, P s → down s ops → fine s ops ∧ P (run s ops).2) (start : P s)
    (all : Throughout run down s programs) : Throughout run fine s programs := by
  induction programs generalizing s with
  | nil => trivial
  | cons ops rest ih => exact (step s ops start all.1).imp_right (ih · all.2)

/-- What a program leaves for the next one: the kept values and the store, and no registers, no
alternatives and no records. The kept values are those that the program has left, and so are the
contents. A program that is to leave no trace but its lasting stores has to run between a save and
a retry (`late_undone_unnoticed`). -/
def State.ended (c : State F) : State F :=
  {c with heap := ⟨c.heap.store, []⟩, regs := [], live := []}

/-- A program of the model, and what it leaves. -/
def State.query (c : State F) (ops : List (Op F)) : List (Out F) × State F :=
  (outs c ops, (after c ops).ended)

/-- The machine keeps its bar as well. -/
def Machine.ended (k : Machine F) : Machine F := {k with toState := k.toState.ended, own := []}

/-- A program of the machine, and what it leaves. -/
def Machine.query (k : Machine F) (ops : List (Op F)) : List (Out F) × Machine F :=
  (k.outs ops, (k.after ops).ended)

/-- Then the computations still find the same: they read less. -/
theorem Alike.ended {m : Moves F} {bare : F → ℕ → Prop} {c c' : State F}
    (alike : Alike m bare c.view c'.view) : Alike m bare c.ended.view c'.ended.view :=
  ⟨alike.fits, alike.store, alike.replaced, alike.inserted, .nil, alike.kept⟩

/-- No alternative is open in the two states, and they differ in the numbers of variables alone. -/
def State.Renumbered (c c' : State F) : Prop :=
  c.live = [] ∧ c'.live = [] ∧ ∃ m : Moves F, m.Plain (fun _ _ => False) ∧
    Alike m (fun _ _ => False) c.view c'.view

section Renumbered

variable {c c' c'' : State F} {k k' k'' : Machine F}

theorem State.Renumbered.empty : ({} : State F).Renumbered {} :=
  ⟨rfl, rfl, {}, plain_moved _, (Sim.empty _ .all).alike⟩

theorem State.Renumbered.query (like : c.Renumbered c') {ops : List (Op F)}
    (ends : FollowingEnds c ops) :
    (c.query ops).1 = (c'.query ops).1 ∧ (c.query ops).2.Renumbered (c'.query ops).2 :=
  let ⟨live, live', _, plain, alike⟩ := like
  let ⟨outs, m, grows, last⟩ := alike.outs_eq live live' (fun _ _ => False.elim) (.inl ends)
  ⟨outs, rfl, rfl, m, plain.grows grows, last.ended⟩

/-- One more joint move. -/
theorem State.Renumbered.move (like : c.Renumbered c') {place : ℕ → ℕ}
    (move : JointMove c' c'' place) : c.Renumbered c'' :=
  let ⟨live, _, m, plain, alike⟩ := like
  ⟨live, move.live', _, (plain.andThen (fun v => Reads c' (.var v)) place).on _,
    Alike.moved (found := fun _ => True) (m.on_all.symm ▸ alike) alike.fits plain move.order
      (fun v read _ => move.room v read) (fun _ => id) c'.closed move.moved⟩

theorem State.Renumbered.dense (like : c.Renumbered c') : c.Renumbered c'.dense :=
  let ⟨_, live', _, plain, alike⟩ := like
  like.move (State.dense_jointMove live' fun _ read =>
    (alike.back plain.bare).reads_allocated plain.back read)

/-- The same of two machines with one rule. Their bars need not be alike. -/
def Machine.Renumbered (k k' : Machine F) : Prop :=
  k.Nested ∧ k'.Nested ∧ k.rule = k'.rule ∧ k.toState.Renumbered k'.toState

theorem Machine.Renumbered.empty (rule : Rule F) :
    ({rule := rule} : Machine F).Renumbered {rule := rule} :=
  have nested : ({rule := rule} : Machine F).Nested := .of_idle rfl rfl (Nat.le_refl _)
  ⟨nested, nested, rfl, .empty⟩

theorem Machine.Nested.ended (nested : k.Nested) : k.ended.Nested := .of_idle rfl rfl nested.bar

theorem Machine.Renumbered.query (like : k.Renumbered k') {ops : List (Op F)}
    (ends : k.FollowingEnds ops) :
    (k.query ops).1 = (k'.query ops).1 ∧ (k.query ops).2.Renumbered (k'.query ops).2 :=
  let ⟨nested, nested', rule, live, live', _, plain, alike⟩ := like
  let ⟨outs, m, still, last⟩ := alike.machine_outs_eq nested nested' live live'
    (fun _ _ => False.elim) rule (.inr plain) (.inl ends)
  ⟨outs, (nested.after ops).ended, (nested'.after ops).ended,
    (k.after_rule ops).trans (rule.trans (k'.after_rule ops).symm), rfl, rfl, m, still plain,
    last.ended⟩

end Renumbered

/-- **Programs that run one after the other do not notice when all values are moved before some of
them**, in the model. -/
theorem joint_moves_unnoticed {out : List (List (Out F))}
    (turn : InTurn State.query (fun c c' => ∃ place, JointMove c c' place) {} programs out)
    (ends : Throughout State.query FollowingEnds {} programs) :
    out = inTurn State.query {} programs :=
  turn.outs_eq (rel := State.Renumbered) (fine := FollowingEnds)
    (fun _ _ _ like ends => like.query ends) (fun _ _ _ like ⟨_, move⟩ => like.move move) .empty ends

/-- **And neither in the machine**, whatever its rule. With each of these moves its bar may go to any
place up to the frontier. -/
theorem machine_joint_moves_unnoticed {rule : Rule F} {out : List (List (Out F))}
    (turn : InTurn Machine.query (fun k k' => k'.Nested ∧ k'.rule = k.rule ∧
      ∃ place, JointMove k.toState k'.toState place) {rule := rule} programs out)
    (ends : Throughout Machine.query Machine.FollowingEnds {rule := rule} programs) :
    out = inTurn Machine.query {rule := rule} programs :=
  turn.outs_eq (rel := Machine.Renumbered) (fine := Machine.FollowingEnds)
    (fun _ _ _ like ends => like.query ends)
    (fun _ _ _ ⟨nested, _, same, like⟩ ⟨nested', rule, _, move⟩ =>
      ⟨nested, nested', same.trans rule.symm, like.move move⟩) (.empty rule) ends

/-- **Following ends in all these programs when the newer of two free variables refers to the
older.** -/
theorem followingEnds_in_turn
    (down : Throughout State.query (fun c ops => ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (after c first) op) {} programs) :
    Throughout State.query FollowingEnds {} programs :=
  down.imp (P := fun c => AllLocated c ∧ Ordered c.heap) (fun _ ops ⟨all, ordered⟩ down =>
    ⟨all.followingEnds ordered ops down,
      ⟨{(all.after ops).toLocated with log := nofun, regs := nofun}, nofun⟩,
      (ordered.of_after all ops down).store, nofun⟩) ⟨.empty, nofun, nofun⟩

theorem Machine.Allocated.ended {k : Machine F} (all : k.Allocated) : k.ended.Allocated :=
  ⟨all.toNested.ended, {all.now with log := nofun, regs := nofun}, nofun⟩

theorem machine_followingEnds_in_turn {rule : Rule F}
    (down : Throughout Machine.query (fun k ops => ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (k.after first).toState op) {rule := rule} programs) :
    Throughout Machine.query Machine.FollowingEnds {rule := rule} programs :=
  down.imp (P := fun k => k.Allocated ∧ Ordered k.heap) (fun _ ops ⟨all, ordered⟩ down =>
    ⟨all.followingEnds ordered ops down, (all.after ops).ended,
      (Machine.ordered_after all ordered ops down).store, nofun⟩) ⟨.empty, nofun, nofun⟩

/-- **The values may get the first numbers before every program**, in the model. -/
theorem dense_between (ends : Throughout State.query FollowingEnds {} programs) :
    inTurn (fun (c : State F) ops => c.dense.query ops) {} programs =
      inTurn State.query {} programs :=
  inTurn_eq (rel := State.Renumbered) (fine := FollowingEnds)
    (fun _ _ _ like ends => like.dense.query ends) .empty ends

/-- **And in the machine**, whose bar may each time start from the beginning again. -/
theorem machine_dense_between {rule : Rule F}
    (ends : Throughout Machine.query Machine.FollowingEnds {rule := rule} programs) :
    inTurn (fun (k : Machine F) ops => k.dense.query ops) {rule := rule} programs =
      inTurn Machine.query {rule := rule} programs :=
  inTurn_eq (rel := Machine.Renumbered) (fine := Machine.FollowingEnds)
    (fun k₀ k _ ⟨nested, _, same, like⟩ ends =>
      have dense : k₀.Renumbered k.dense :=
        ⟨nested, .of_idle like.dense.2.1 rfl (Nat.zero_le _), same, like.dense⟩
      dense.query ends)
    (.empty rule) ends

end InTurn

/-! ### With collections in every program

The machine that decides at the retry may be collected between any two operations (`Late.Run`). When
no alternative is open, a joint move is such a collection. -/

section Collections

variable {m₀ m m' n : Late F} {ops : List (Op F)} {out : List (Out F)}
  {programs : List (List (Op F))} {rule : Rule F}

/-- **A joint move is all that is asked of a collection** when no alternative is open. -/
theorem JointMove.collected {place : ℕ → ℕ} (move : JointMove m.toState m'.toState place)
    (bar : m'.bar ≤ m'.next) (rule : m'.rule = m.rule) :
    m.layered.Collected m'.layered (fun v => Reads m.toState (.var v))
      (fun v => Reads m.toState (.var v)) place where
  order := move.order
  room := fun v read _ => move.room v read
  readers := by
    rw [Late.layered_layers move.live, Late.layered_layers move.live']
    exact .last (fun _ => id) m.toState.closed move.moved bar
  rule := rule
  tidy := rfl

/-- The machine that decides at the retry keeps its bar. Its notes go with the alternatives. -/
def Late.ended (m : Late F) : Late F := {toMachine := m.toMachine.ended}

/-- A program of this machine without a collection, and what it leaves. -/
def Late.query (m : Late F) (ops : List (Op F)) : List (Out F) × Late F :=
  (m.outs ops, (m.after ops).ended)

/-- **Programs one after the other, with collections.** Each gives its outputs in a run that may be
collected at any time, before its first operation too. So all values may move between two programs
(`JointMove.collected`). -/
inductive Late.Queries : Late F → List (List (Op F)) → List (List (Out F)) → Prop
  | done {m : Late F} : Queries m [] []
  | query {m n : Late F} {ops : List (Op F)} {rest : List (List (Op F))} {out : List (Out F)}
      {outs : List (List (Out F))} : m.Run ops out n [] → Queries n.ended rest outs →
      Queries m (ops :: rest) (out :: outs)

/-- The same with the first numbers. The bar and the notes start from the beginning again. -/
noncomputable def Late.dense (m : Late F) : Late F := {toMachine := m.toMachine.dense}

/-- No alternative is open in the second machine, and it differs from the first in the numbers of the
variables alone. -/
def Late.Renumbered (m₀ m : Late F) : Prop :=
  m₀.Noted ∧ m.Noted ∧ m.live = [] ∧ m₀.layered.Renumbered m.layered

/-- Without alternatives and notes any bar up to the frontier will do. -/
theorem Late.Noted.of_idle (live : m.live = []) (own : m.own = []) (notes : m.notes = [])
    (bar : m.bar ≤ m.next) : m.Noted := by
  have none : m.live.zip m.own = [] := by rw [live]; rfl
  refine ⟨.of_idle live own bar, ?_, ?_, ?_, ?_⟩
  · rw [notes]; exact nofun
  · rw [none]; exact nofun
  · rw [notes]; exact nofun
  · rw [none]; exact .nil

theorem Late.Renumbered.empty (rule : Rule F) :
    ({rule := rule} : Late F).Renumbered {rule := rule} :=
  ⟨.empty, .empty, rfl, Layered.Renumbered.empty rule⟩

/-- A run with collections gives the outputs of the program, and leaves the same for the next one. -/
theorem Late.Renumbered.run (like : m₀.Renumbered m) (run : m.Run ops out n [])
    (ends : m₀.layered.Follows ops) : out = m₀.outs ops ∧ (m₀.query ops).2.Renumbered n.ended := by
  obtain ⟨noted₀, noted, _, like⟩ := like
  obtain ⟨run, last⟩ := run.layered noted
  obtain ⟨first, rfl, outs, _, l, _, forgotten, same, _⟩ := run.renumbered like ends
  rw [Late.layered_outs noted₀] at outs
  rw [Late.layered_after noted₀] at forgotten
  have next : (m₀.after first).layered.ended.Renumbered n.layered.ended :=
    forgotten.ended ▸ same.ended
  rw [List.append_nil]
  exact ⟨outs, .of_idle rfl rfl rfl (noted₀.after first).bar, .of_idle rfl rfl rfl last.bar, rfl,
    next⟩

/-- Before the program all values may get the first numbers. -/
theorem Late.Renumbered.run_dense (like : m₀.Renumbered m) (ops : List (Op F)) :
    m.Run ops (m.dense.outs ops) (m.dense.after ops) [] := by
  obtain ⟨_, _, live, like⟩ := like
  have move := State.dense_jointMove live fun _ => like.allocated.reads
  have run := Late.Run.of_run m.dense ops []
  rw [List.append_nil] at run
  exact .collect (JointMove.collected (m' := m.dense) move (Nat.zero_le _) rfl)
    (.of_idle move.live' rfl rfl (Nat.zero_le _)) run

theorem Late.Queries.outs_eq {outs : List (List (Out F))} (run : m.Queries programs outs)
    (like : m₀.Renumbered m)
    (ends : Throughout Late.query (fun m ops => m.layered.Follows ops) m₀ programs) :
    outs = inTurn Late.query m₀ programs := by
  induction run generalizing m₀ with
  | done => rfl
  | query run _ ih =>
    obtain ⟨out, next⟩ := like.run run ends.1
    exact congrArg₂ List.cons out (ih next ends.2)

/-- **Programs that run one after the other do not notice any collection**, in the middle of a
program or between two of them, whatever they store for good. Their outputs are those of the machine
that is never collected and moves nothing. Following variables has to end in this one. -/
theorem late_queries_unnoticed {outs : List (List (Out F))}
    (run : Late.Queries {rule := rule} programs outs)
    (ends : Throughout Late.query (fun m ops => m.layered.Follows ops) {rule := rule} programs) :
    outs = inTurn Late.query {rule := rule} programs :=
  run.outs_eq (.empty rule) ends

/-- **Following ends in all these programs when the newer of two free variables refers to the
older.** -/
theorem late_follows_in_turn
    (down : Throughout Late.query (fun m ops => ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (m.after first).toState op) {rule := rule} programs) :
    Throughout Late.query (fun m ops => m.layered.Follows ops) {rule := rule} programs := by
  refine down.imp (P := fun m => m.Noted ∧ ∃ k : Machine F, k.Allocated ∧ Ordered k.heap ∧
    m.layered = k.layered true) ?_ ⟨.empty, {rule := rule}, .empty, ⟨nofun, nofun⟩, rfl⟩
  rintro m ops ⟨noted, k, all, ordered, same⟩ down
  obtain ⟨follows, n, all, ordered, last⟩ := Machine.tidied_follows all ordered (ops := ops)
    fun first op rest split => by
      rw [← same, Late.layered_after noted]
      exact (newerToOlder_unseen (m.after first).toState [] [] (fun _ => false) op).2
        (down first op rest split)
  have next : (m.after ops).layered = n.layered true := by
    rw [← Late.layered_after noted, same, last]
  exact ⟨same ▸ follows, .of_idle rfl rfl rfl (noted.after ops).bar, n.ended, all.ended,
    ⟨ordered.store, nofun⟩, congrArg Layered.ended next⟩

/-- **And the values may get the first numbers before every program**, in this machine too. -/
theorem late_dense_between
    (ends : Throughout Late.query (fun m ops => m.layered.Follows ops) {rule := rule} programs) :
    inTurn (fun (m : Late F) ops => m.dense.query ops) {rule := rule} programs =
      inTurn Late.query {rule := rule} programs :=
  inTurn_eq (rel := Late.Renumbered) (fine := fun m ops => m.layered.Follows ops)
    (fun _ _ ops like ends => (like.run (like.run_dense ops) ends).imp_left Eq.symm) (.empty rule)
    ends

/-! ### A query that is undone

A query that has to leave nothing but what it stored for good runs between a save and a retry. -/

/-- `( G, fail ; true )`: the program `ops` between a save and a retry. The cut takes away the `n`
alternatives that `ops` has left open. -/
def undoneQuery (ops : List (Op F)) (n : ℕ) : List (Op F) := .save :: ops ++ [.cut n, .retry]

theorem Late.after_undoneQuery (m : Late F) {n : ℕ}
    (opened : (m.after (.save :: ops)).live.drop n = m.choice :: m.live) :
    (m.after (undoneQuery ops n)).live = m.live ∧ (m.after (undoneQuery ops n)).regs = m.regs := by
  have split : m.after (undoneQuery ops n) =
      ((m.after (.save :: ops)).step (.cut n)).step .retry :=
    List.foldl_append
  have opened : ((m.after (.save :: ops)).step (.cut n)).live = m.choice :: m.live := opened
  rw [split]
  generalize (m.after (.save :: ops)).step (.cut n) = k at opened
  obtain ⟨⟨⟨_, _, _, _, _, _⟩, _, _, _⟩, _⟩ := k
  cases opened
  exact ⟨rfl, rfl⟩

/-- **After a query that is undone the machine may start from the beginning again.** Let no
alternative be open at the save, and let `n` be the number of those that the query leaves open. Then
the registers are those of the save, and there is no alternative. When the values move to the first
numbers now, the bar is 0, and there is neither a record nor a note. Every variable that is left can
be read, from the registers of the save or from a kept value. And no later program can tell that all
this was done. -/
theorem late_undone_unnoticed {n : ℕ} {rest : List (Op F)} (noted : m.Noted)
    (allocated : m.layered.Allocated) (idle : m.live = [])
    (opened : (m.after (.save :: ops)).live.drop n = [m.choice])
    (ends : m.layered.Follows (undoneQuery ops n ++ rest)) :
    let left := m.after (undoneQuery ops n)
    (left.regs = m.regs ∧ left.live = [] ∧ left.own = []) ∧
    (left.dense.live = [] ∧ left.dense.own = [] ∧ left.dense.bar = 0 ∧ left.dense.notes = [] ∧
      left.dense.heap.log = [] ∧
      ∀ p < left.dense.next, Reads left.dense.toState (.var p)) ∧
    m.Run (undoneQuery ops n ++ rest) (m.outs (undoneQuery ops n) ++ left.dense.outs rest)
      (left.dense.after rest) [] ∧
    left.dense.outs rest = left.outs rest := by
  intro left
  obtain ⟨live, regs⟩ := m.after_undoneQuery (idle.symm ▸ opened)
  have live : left.live = [] := live.trans idle
  have noted' : left.Noted := noted.after _
  obtain ⟨ends, later⟩ := Layered.follows_append.1 ends
  have like := ((noted.renumbered allocated).outs_eq ends).2
  rw [Late.layered_after noted] at like later
  have reads : ∀ v, Reads left.toState (.var v) → v < left.next := fun _ => like.allocated.reads
  have like : left.Renumbered left := ⟨noted', noted', live, like⟩
  have run := like.run_dense rest
  have log : left.dense.heap.log = [] := by
    show (((left.heap.log.zipIdx 0).filter fun _ => false).map Prod.fst).map _ = []
    rw [List.filter_false]
    rfl
  exact ⟨⟨regs, live, List.length_eq_zero_iff.1 (noted'.length.trans (congrArg _ live))⟩,
    ⟨(State.dense_jointMove live reads).live', rfl, rfl, rfl, log,
      fun p lt => State.dense_full live reads lt⟩,
    (Late.Run.of_run m _ rest).trans run, (like.run run later).1⟩

end Collections

/-! ## The identity of a location -/

section Location

variable {c c' : State F} {x y i j v w : ℕ}

/-- **What an assignment to the location `v` shows to someone who comes through `w`.** He finds what
`v` holds now, if the way from `w` goes through `v`, and otherwise what he found before. The new
content `s` is a term, or another free variable, or there is none. -/
theorem deref_assigned (ends : Ends c) (allocated : ∀ v, Reads c (.var v) → v < c.next)
    (at_v : Reads c (.var v)) (at_w : Reads c (.var w)) {s : Option (Ref F)}
    (avoids : ∀ r, s = some r → Leads c.heap.store r [] r ∧ r ≠ .var v) {d : State F}
    (store : d.heap.store = Function.update c.heap.store v s) (next : d.next = c.next) :
    ((∃ l, Passes c.heap.store (.var w) l (.var v)) → d.deref (.var w) = s.getD (.var v)) ∧
      ((¬ ∃ l, Passes c.heap.store (.var w) l (.var v)) → d.deref (.var w) = c.deref (.var w)) := by
  obtain ⟨way, t, path⟩ := ends _ at_w
  have inside : ∀ u ∈ way, u < c.next := fun u mem =>
    allocated u (at_w.trans (path.reaches_mem mem))
  have other {u : ℕ} (ne : u ≠ v) : d.heap.store u = c.heap.store u := by
    rw [store, Function.update_of_ne ne]
  constructor
  · rintro ⟨l, first⟩
    have apart := first.not_mem path
    obtain ⟨rest, rfl, _⟩ := first.split path
    -- From `v` it is at most one step.
    obtain ⟨l', short, last⟩ :
        ∃ l', (∀ u ∈ l', u = v) ∧ Leads d.heap.store (.var v) l' (s.getD (.var v)) := by
      cases s with
      | none => exact ⟨[], nofun, .free (by rw [store, Function.update_self])⟩
      | some r =>
        obtain ⟨ended, ne⟩ := avoids r rfl
        refine ⟨[v], fun u mem => List.mem_singleton.1 mem,
          .bound (by rw [store, Function.update_self]) (ended.congr nofun ?_)⟩
        rintro u rfl
        rw [other fun eq => ne (congrArg Ref.var eq)]
        exact ended.free_end
    have whole := (first.congr fun u mem => other fun eq => apart (eq ▸ mem)).leads last
    refine whole.chase_eq (whole.length_le (List.forall_mem_append.2 ⟨fun u mem => ?_, ?_⟩))
    · exact next ▸ inside u (List.mem_append_left _ mem)
    · exact fun u mem => short u mem ▸ next ▸ allocated v at_v
  · intro no
    obtain ⟨apart, ne⟩ := (path.passes_or v).resolve_left no
    have path' : Leads d.heap.store (.var w) way t := path.congr (fun u mem => other (apart u mem))
      fun u eq => (other fun same => ne (eq.trans (congrArg Ref.var same))).trans
        (Leads.free_end (eq ▸ path))
    exact (path'.chase_eq (path'.length_le fun u mem => next ▸ inside u mem)).trans
      (path.chase_eq (path.length_le inside)).symm

/-- Register `x` holds a term, and `v` is the location of its argument `i`. Such a term is what
`build`, `arg` and `get` leave in a register: it is the end of a path. -/
def State.ArgumentAt (c : State F) (x i v : ℕ) : Prop :=
  ∃ f cells, c.regs[x]? = some (.located f cells) ∧ cells[i]? = some v

theorem State.ArgumentAt.reads (at_x : c.ArgumentAt x i v) : Reads c (.var v) :=
  let ⟨_, _, held, at_i⟩ := at_x
  .inl ⟨_, List.mem_of_getElem? held, .cell (List.mem_of_getElem? at_i) .here⟩

theorem State.ArgumentAt.push (at_x : c.ArgumentAt x i v) (r : Ref F) :
    (c.push r).ArgumentAt x i v :=
  let ⟨f, cells, held, at_i⟩ := at_x
  ⟨f, cells, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 held).1).trans held, at_i⟩

theorem State.ArgumentAt.arg_eq (at_x : c.ArgumentAt x i v) :
    step c (.arg x i) = (c.push (c.deref (.var v)), .ok) := by
  obtain ⟨f, cells, held, at_i⟩ := at_x
  simp only [step, State.value, held, Option.map_some, deref_located, at_i]

theorem State.ArgumentAt.assign_eq (at_x : c.ArgumentAt x i v) (undone : Bool) (y : Option ℕ) :
    ∃ log, step c (.assign undone x i y) =
      ({c with heap := ⟨Function.update c.heap.store v (content c v y), log⟩}, .ok) := by
  obtain ⟨f, cells, held, at_i⟩ := at_x
  refine ⟨if undone then c.heap.log ++ [⟨v, c.heap.store v⟩] else c.heap.log, ?_⟩
  simp only [step, State.value, held, Option.map_some, deref_located, at_i]
  cases undone <;> rfl

/-- What `r` is when it is one free variable with `v`. -/
theorem Ref.same_var_iff {r : Ref F} : (Ref.var v).same r = .ok ↔ r = .var v := by
  cases r with
  | var u =>
    simp only [Ref.same, Ref.var.injEq]
    split
    · next eq => exact iff_of_true rfl eq.symm
    · next ne => exact iff_of_false nofun fun eq => ne eq.symm
  | shared | located => exact iff_of_false nofun nofun

/-- **A test of who sees a change.** The program makes argument `i` of the term in register `x` free,
and asks whether it then finds this same free variable as argument `j` of the term in register `y`.
The next register has the number `n`. -/
def seesChange (undone : Bool) (n x i y j : ℕ) : List (Op F) :=
  [.assign undone x i none, .arg x i, .arg y j, .same n (n + 1)]

/-- **The change is seen through the second argument exactly when the way from its location goes
through the location of the first**, whether a retry would undo it or not. -/
theorem change_seen_iff (ends : Ends c) (allocated : ∀ v, Reads c (.var v) → v < c.next)
    (at_x : c.ArgumentAt x i v) (at_y : c.ArgumentAt y j w) (undone : Bool) :
    outs c (seesChange undone c.regs.length x i y j) = [.ok, .ok, .ok, .ok] ↔
      ∃ l, Passes c.heap.store (.var w) l (.var v) := by
  obtain ⟨log, assign⟩ := at_x.assign_eq undone none
  let d : State F := {c with heap := ⟨Function.update c.heap.store v none, log⟩}
  have seen {w : ℕ} (at_w : Reads c (.var w)) := deref_assigned (d := d) (s := none) ends allocated
    at_x.reads at_w nofun rfl rfl
  have here : d.deref (.var v) = .var v := (seen at_x.reads).1 ⟨[], .here⟩
  -- What the second path finds is a free variable or a term, and it is `v` when the way goes there.
  obtain ⟨b, at_w, still, iff⟩ : ∃ b, d.deref (.var w) = b ∧ d.deref b = b ∧
      ((∃ l, Passes c.heap.store (.var w) l (.var v)) ↔ b = .var v) := by
    by_cases pass : ∃ l, Passes c.heap.store (.var w) l (.var v)
    · exact ⟨.var v, (seen at_y.reads).1 pass, here, iff_of_true pass rfl⟩
    · obtain ⟨way, t, path⟩ := ends _ at_y.reads
      have ne := ((path.passes_or v).resolve_left pass).2
      refine ⟨t, ((seen at_y.reads).2 pass).trans (path.chase_eq (path.length_le fun u mem =>
        allocated u (at_y.reads.trans (path.reaches_mem mem)))), ?_, iff_of_false pass ne⟩
      have ended : Leads d.heap.store t [] t := path.ends.congr nofun fun u eq =>
        (Function.update_of_ne (fun same => ne (eq.trans (congrArg Ref.var same))) _ _).trans
          (Leads.free_end (eq ▸ path))
      exact ended.chase_eq (Nat.zero_le _)
  have second : step d (.arg x i) = (d.push (.var v), .ok) := by
    rw [State.ArgumentAt.arg_eq (c := d) at_x, here]
  have third : step (d.push (.var v)) (.arg y j) = ((d.push (.var v)).push b, .ok) := by
    rw [(State.ArgumentAt.push (c := d) at_y (.var v)).arg_eq]
    exact congrArg (fun b => ((d.push (.var v)).push b, Out.ok)) at_w
  have fourth : (step ((d.push (.var v)).push b) (.same c.regs.length (c.regs.length + 1))).2 =
      (Ref.var v).same b := by
    have at_n : ((c.regs ++ [.var v]) ++ [b])[c.regs.length]? = some (.var v) := by simp
    have at_next : ((c.regs ++ [.var v]) ++ [b])[c.regs.length + 1]? = some b := by simp
    have value : ((d.push (.var v)).push b).value c.regs.length = some (.var v) :=
      (congrArg (Option.map _) at_n).trans (congrArg some here)
    have value' : ((d.push (.var v)).push b).value (c.regs.length + 1) = some b :=
      (congrArg (Option.map _) at_next).trans (congrArg some still)
    simp only [step, value, value']
  have out : outs c (seesChange undone c.regs.length x i y j) =
      [.ok, .ok, .ok, (Ref.var v).same b] := by
    show (step c _).2 :: outs (step c _).1 _ = _
    rw [assign]
    show _ :: (step d _).2 :: outs (step d _).1 _ = _
    rw [second]
    show _ :: _ :: (step (d.push (.var v)) _).2 :: outs (step (d.push (.var v)) _).1 _ = _
    rw [third]
    exact congrArg (fun o => [Out.ok, .ok, .ok, o]) fourth
  rw [out, iff, ← Ref.same_var_iff]
  simp only [List.cons.injEq, true_and, and_true]

/-- Where the second location is free or holds a term, the change is seen through it exactly when the
two are one location. -/
theorem change_seen_iff_eq (ends : Ends c) (allocated : ∀ v, Reads c (.var v) → v < c.next)
    (at_x : c.ArgumentAt x i v) (at_y : c.ArgumentAt y j w)
    (plain : ∀ u, c.heap.store w ≠ some (.var u)) (undone : Bool) :
    outs c (seesChange undone c.regs.length x i y j) = [.ok, .ok, .ok, .ok] ↔ v = w := by
  rw [change_seen_iff ends allocated at_x at_y undone]
  constructor
  · rintro ⟨l, path⟩
    cases path with
    | here => rfl
    | @bound _ r _ _ found path =>
      cases path with
      | here => exact (plain v found).elim
      | @bound u => exact (plain u found).elim
  · rintro rfl
    exact ⟨[], .here⟩

/-- **Two arguments have one location exactly when each of them shows what is assigned to the
other.** -/
theorem one_location_iff (ends : Ends c) (allocated : ∀ v, Reads c (.var v) → v < c.next)
    (at_x : c.ArgumentAt x i v) (at_y : c.ArgumentAt y j w) (undone : Bool) :
    v = w ↔ outs c (seesChange undone c.regs.length x i y j) = [.ok, .ok, .ok, .ok] ∧
      outs c (seesChange undone c.regs.length y j x i) = [.ok, .ok, .ok, .ok] := by
  rw [change_seen_iff ends allocated at_x at_y undone, change_seen_iff ends allocated at_y at_x]
  constructor
  · rintro rfl
    exact ⟨⟨[], .here⟩, [], .here⟩
  · rintro ⟨⟨_, first⟩, _, back⟩
    obtain ⟨_, _, path⟩ := ends _ at_y.reads
    exact first.antisymm back path

/-- Corresponding registers have corresponding locations. -/
theorem Alike.argumentAt {m : Moves F} {bare : F → ℕ → Prop} (alike : Alike m bare c.view c'.view)
    (plain : m.Plain bare) (at_x : c.ArgumentAt x i v) :
    ∃ p, c'.ArgumentAt x i p ∧ m.moved v p := by
  obtain ⟨f, cells, held, at_i⟩ := at_x
  obtain ⟨len, sends⟩ := forall₂_iff_getElem?.1 alike.regs
  obtain ⟨r', held'⟩ := getElem?_partner len held
  cases plain.heads (sends x _ r' held held') with
  | located len places =>
    obtain ⟨p, at_i'⟩ := getElem?_partner len at_i
    exact ⟨p, ⟨f, _, held', at_i'⟩, places i v p at_i at_i'⟩
  | plain ok => exact (plain.bare _ _ ok).elim

/-- A register that leads to a location is not forgotten. -/
theorem Forgot.argumentAt {gone : ℕ → Prop} (forgot : Forgot gone c.regs c'.regs)
    (at_x : c'.ArgumentAt x i v) : c.ArgumentAt x i v := by
  obtain ⟨f, _ | ⟨u, cells⟩, held, at_i⟩ := at_x
  · cases at_i
  · exact ⟨f, _, (forgot.2 x).elim (·.symm.trans held) (fun ⟨_, fixed⟩ => nomatch fixed _ held),
      at_i⟩

/-- **The arguments that the registers of `c` lead to have the same locations in `c'`.** Two of them
have one location in the one state exactly when they have one in the other. And the way from the
second goes through the first in the one exactly when it does in the other. -/
def State.SameLocations (c c' : State F) : Prop :=
  ∀ ⦃x y i j v w : ℕ⦄, c.ArgumentAt x i v → c.ArgumentAt y j w →
    ∃ p q, c'.ArgumentAt x i p ∧ c'.ArgumentAt y j q ∧ (v = w ↔ p = q) ∧
      ((∃ l, Passes c.heap.store (.var w) l (.var v)) ↔
        ∃ l, Passes c'.heap.store (.var q) l (.var p))

theorem Alike.sameLocations {m : Moves F} {bare : F → ℕ → Prop}
    (alike : Alike m bare c.view c'.view) (plain : m.Plain bare) : c.SameLocations c' :=
  fun _ _ _ _ _ _ at_x at_y =>
    let ⟨p, at_x', moved⟩ := alike.argumentAt plain at_x
    let ⟨q, at_y', moved'⟩ := alike.argumentAt plain at_y
    ⟨p, q, at_x', at_y', alike.fits.eq_iff moved moved', alike.passes_iff plain moved moved'⟩

/-- **A joint move keeps the identity of the locations**, through every later program. -/
theorem JointMove.sameLocations {place : ℕ → ℕ} (move : JointMove c c' place)
    (allocated : ∀ v, Reads c (.var v) → v < c.next) {ops : List (Op F)}
    (ends : FollowingEnds c ops) : (after c ops).SameLocations (after c' ops) :=
  let ⟨_, _, grows, alike⟩ := (move.alike allocated).outs_eq move.live move.live'
    (fun _ _ => False.elim) (.inl ends)
  alike.sameLocations ((plain_moved _).grows grows)

/-- **And so it does in the machine**, whatever its rule. -/
theorem JointMove.machine_sameLocations {k k' : Machine F} {place : ℕ → ℕ}
    (move : JointMove k.toState k'.toState place)
    (allocated : ∀ v, Reads k.toState (.var v) → v < k.next) (nested : k.Nested)
    (nested' : k'.Nested) (rule : k.rule = k'.rule) {ops : List (Op F)}
    (ends : k.FollowingEnds ops) : (k.after ops).toState.SameLocations (k'.after ops).toState :=
  let ⟨_, _, plain, alike⟩ := (move.alike allocated).machine_outs_eq nested nested' move.live
    move.live' (fun _ _ => False.elim) rule (.inr (plain_moved _)) (.inl ends)
  alike.sameLocations (plain (plain_moved _))

/-- **On the machine that decides at the retry no collection changes it**, neither a joint move nor
one in the middle of a program. Of the arguments that the registers still lead to two have one
location exactly when they have one in the machine that is never collected. -/
theorem Late.Run.sameLocations {m n : Late F} {ops rest : List (Op F)} {out : List (Out F)}
    (run : m.Run ops out n rest) (noted : m.Noted) (allocated : m.layered.Allocated)
    (ends : m.layered.Follows ops) :
    ∃ first, ops = first ++ rest ∧ n.toState.SameLocations (m.after first).toState := by
  obtain ⟨first, split, _, gone, l₁, _, forgotten, like, _⟩ := run.renumbered noted allocated ends
  obtain ⟨⟨moves, found, plain, carried⟩, _, _⟩ := like
  have same : n.toState.SameLocations l₁.state :=
    Alike.sameLocations (c' := l₁.state) (carried.alike.back plain.bare) (plain.on found).back
  have regs : Forgot gone.1 (m.after first).toState.regs l₁.state.regs := by
    cases forgotten
    assumption
  have store : l₁.state.heap.store = (m.after first).toState.heap.store := by
    cases forgotten
    rfl
  refine ⟨first, split, fun x y i j v w at_x at_y => ?_⟩
  obtain ⟨p, q, at_x, at_y, rest⟩ := same at_x at_y
  exact ⟨p, q, regs.argumentAt at_x, regs.argumentAt at_y, store ▸ rest⟩

end Location

end Mettapedia.Machines.AssignableArguments
