module

public import Mettapedia.Machines.AssignableArguments.LayersOfLog

/-!
# Deciding at the retry which changes to take back

A record serves an alternative when it lies above its mark and its variable below its bound. A
machine may drop a record as soon as it serves no alternative (`Machine.tidied`). A Prolog machine
does so at a cut, when it tidies its trail. Then a retry undoes every record that is left.

A machine can also keep every record and decide at the retry (`Late`). It cannot go by the numbers
at the retry, because the bar may have gone up in the meantime. A record that had served no
alternative for a while, and was dropped by the other machine, would then be undone. So it writes
*notes*: at each store that raises the bar the place in the log with the frontier, and the mark and
the number of each open alternative. The retry of an alternative with the mark `m` and the number
`b` takes back the record at the position `i`, of the variable `v`, if `v` lies below `b`, or below
the number of a note that stands between `m` and `i` (`takenBack`). It leaves one note, at `m`, with
the bar, and keeps those that stand no higher.

* `late_outs`: **the two machines give the same outputs**, in every program.
* `late_keeps`: what a variable holds after the retry.
* `Late.layered_step`, `Machine.layered_step`: both are the machine with layers.
* `late_follows_of_newerToOlder`: following variables ends in it if the newer of two free variables
  refers to the older.

What the rule of both machines says of the program that has run, without marks and notes, is in
`ChangesTakenBack` (`Late.retry_sets_back`).

## References

* H. Aït-Kaci, *Warren's Abstract Machine: A Tutorial Reconstruction*, MIT Press, 1991. §5.11 and
  `tidy_trail` in Appendix B: a cut drops the records that serve no alternative any more.
* R. Vandeginste and B. Demoen, *Incremental copying garbage collection for WAM-based Prolog
  systems*, Theory and Practice of Logic Programming 7 (5), 505–536, 2007. §2.2.2 to §2.2.4: which
  bindings get a record, why the newer of two variables is bound to the older, and what a cut drops.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (Keyed restore)

universe u

variable {F C : Type u}

/-! ## Dropping each record at once -/

/-- The record at the position `i`, of the variable `v`, **serves** an alternative: it lies above the
mark, and the variable below the bound. -/
def Machine.serves (m : Machine F) (i v : ℕ) : Bool :=
  (m.live.zip m.own).any fun p => decide (p.1.mark ≤ i ∧ v < max p.2 m.bar)

/-- The machine without the records that serve no alternative. -/
def Machine.tidied (m : Machine F) : Machine F :=
  { m with
    heap := ⟨m.heap.store, selected m.serves 0 m.heap.log⟩
    live := m.live.map fun e =>
      {e with mark := (selected m.serves 0 (m.heap.log.take e.mark)).length} }

/-- **The outputs of the machine that drops such records before each operation.** -/
def Machine.tidiedOuts (m : Machine F) : List (Op F) → List (Out F)
  | [] => []
  | op :: rest =>
    (AssignableArguments.step m.tidied.toState op).2 :: (m.tidied.step op).tidiedOuts rest

/-- A log can lose records that no alternative would take back: the layers stay. -/
theorem layersOf_selected {takes : ℕ → ℕ → ℕ → ℕ → Bool} {keeps : ℕ → ℕ → Bool} {log : Log F}
    (again : ℕ → ℕ → Bool) (same : ∀ mark own i v, takes mark own i v = again own v) :
    ∀ {top : ℕ} {live : List (Choice F)} {owns : List ℕ}, top ≤ log.length →
    (top :: live.map Choice.mark).Pairwise (fun a b => b ≤ a) →
    (∀ p ∈ live.zip owns, ∀ i v, p.1.mark ≤ i → again p.2 v = true → keeps i v = true) →
    layersOf takes (selected keeps 0 log) (selected keeps 0 (log.take top)).length
        (live.map fun e => {e with mark := (selected keeps 0 (log.take e.mark)).length}) owns =
      layersOf takes log top live owns
  | _, [], _, _, _, _ | _, _ :: _, [], _, _, _ => rfl
  | top, e :: live, own :: owns, inside, marks, serve => by
    obtain ⟨below, marks⟩ := List.pairwise_cons.1 marks
    have le : e.mark ≤ top := below _ (.head _)
    refine congrArg₂ List.cons (congrArg (Layer.mk e.regs own) (funext fun v => ?_))
      (layersOf_selected again same (Nat.le_trans le inside) marks
        fun p mem => serve p (.tail _ mem))
    have by_variable : ∀ mark, takes mark own = fun _ v => again own v :=
      fun mark => funext₂ fun i v => same mark own i v
    show (selected (takes (selected keeps 0 (log.take e.mark)).length own)
        (selected keeps 0 (log.take e.mark)).length (((selected keeps 0 log).take
          (selected keeps 0 (log.take top)).length).drop
            (selected keeps 0 (log.take e.mark)).length)).dlookup v =
      (selected (takes e.mark own) e.mark ((log.take top).drop e.mark)).dlookup v
    rw [selected_between keeps log le inside, by_variable, by_variable,
      selected_selected (again own)]
    refine dlookup_selected_congr fun n => ?_
    cases taken : again own v with
    | false => exact Bool.and_false _
    | true => rw [serve (e, own) (.head _) _ v (Nat.le_add_right ..) taken]; rfl

section Tidied

variable {m : Machine F} {i v : ℕ}

theorem Machine.serves_iff : m.serves i v = true ↔
    ∃ p ∈ m.live.zip m.own, p.1.mark ≤ i ∧ v < max p.2 m.bar := by
  simp only [Machine.serves, List.any_eq_true, decide_eq_true_eq]

theorem Machine.Nested.tidied (nested : m.Nested) : m.tidied.Nested := by
  have mono := fun {n k : ℕ} (le : n ≤ k) => length_selected_take_mono m.serves m.heap.log le
  obtain ⟨below, marks⟩ := List.pairwise_cons.1 nested.marks
  refine ⟨nested.length.trans (List.length_map _).symm, nested.own, nested.bar, ?_⟩
  show ((selected m.serves 0 m.heap.log).length ::
    (m.live.map _).map Choice.mark).Pairwise fun a b => b ≤ a
  rw [List.map_map]
  refine List.pairwise_cons.2 ⟨List.forall_mem_map.2 fun e live => ?_,
    List.pairwise_map.2 ((List.pairwise_map.1 marks).imp fun le => mono le)⟩
  have le := mono (below _ (List.mem_map_of_mem live))
  rwa [List.take_length] at le

/-- What is left serves an alternative. -/
theorem Machine.tidied_serve (m : Machine F) : m.tidied.RecordsServe := by
  intro n record at_n
  obtain ⟨i, at_i, serves, rfl⟩ := getElem?_selected at_n
  obtain ⟨p, mem, le, lt⟩ := Machine.serves_iff.1 serves
  refine ⟨({p.1 with mark := (selected m.serves 0 (m.heap.log.take p.1.mark)).length}, p.2), ?_,
    length_selected_take_mono _ _ le, lt⟩
  show _ ∈ (m.live.map _).zip m.own
  rw [List.zip_map_left]
  exact List.mem_map.2 ⟨p, mem, rfl⟩

/-- When only what lies below the bounds is undone, the dropped records make no difference. -/
theorem Machine.tidied_layered (nested : m.Nested) : m.tidied.layered true = m.layered true := by
  refine congrArg (fun ls => Layered.mk m.toState.view ls m.bar m.rule true) ?_
  have all := layersOf_selected (takes := takesBelow true m.bar) (keeps := m.serves)
    (log := m.heap.log) (fun own v => takesBelow true m.bar 0 own 0 v) (fun _ _ _ _ => rfl)
    (Nat.le_refl _) nested.marks fun p mem i v le taken =>
      Machine.serves_iff.2 ⟨p, mem, le, of_decide_eq_true taken⟩
  rwa [List.take_length] at all

/-- **Dropping each record at once is undoing at each retry only what lies below the bound.** -/
theorem Machine.tidiedOuts_eq (nested : m.Nested) (ops : List (Op F)) :
    m.tidiedOuts ops = (m.layered true).outs ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨out, step⟩ :=
      Machine.layered_step nested.tidied (tidy := true) (fun _ => m.tidied_serve) op
    rw [Machine.tidied_layered nested] at out step
    exact congrArg₂ List.cons out.symm
      ((ih (nested.tidied.step op)).trans (congrArg (·.outs rest) step.symm))

/-! ### Following ends -/

theorem Machine.Nested.mark_le (nested : m.Nested) {p : Choice F × ℕ}
    (mem : p ∈ m.live.zip m.own) : p.1.mark ≤ m.heap.log.length :=
  (List.pairwise_cons.1 nested.marks).1 _
    (List.mem_map_of_mem (List.of_mem_zip (a := p.1) (b := p.2) mem).1)

/-- Without such records an alternative still finds the same in all variables below its bound. -/
theorem Machine.Allocated.tidied (all : m.Allocated) : m.tidied.Allocated := by
  have part : ∀ record ∈ m.tidied.heap.log, record ∈ m.heap.log := fun record mem =>
    have ⟨_, at_n, _⟩ := mem_selected.1 mem
    List.mem_of_getElem? at_n
  have now : Located m.tidied.toState :=
    {all.now with log := fun record mem => all.now.log record (part record mem)}
  refine ⟨all.toNested.tidied, now, fun p mem => ?_⟩
  have mem : p ∈ (m.live.map fun e =>
    {e with mark := (selected m.serves 0 (m.heap.log.take e.mark)).length}).zip m.own := mem
  rw [List.zip_map_left] at mem
  obtain ⟨q, at_q, rfl⟩ := List.mem_map.1 mem
  have later := all.later q at_q
  have split := selected_append m.serves 0 (m.heap.log.take q.1.mark) (m.heap.log.drop q.1.mark)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (all.toNested.mark_le at_q),
    Nat.zero_add] at split
  refine ⟨⟨fun _ => id, fun v r lt found => later.store v r lt (Eq.trans ?_ found), later.regs,
    later.kept⟩, fun record mem => ?_⟩
  · show (m.heap.log.drop q.1.mark).foldr restore m.heap.store v =
      ((selected m.serves 0 m.heap.log).drop (selected m.serves 0
        (m.heap.log.take q.1.mark)).length).foldr restore m.heap.store v
    rw [split, List.drop_left, undone_eq, undone_eq, dlookup_selected_every fun n _ _ _ =>
      Machine.serves_iff.2 ⟨q, at_q, Nat.le_add_right .., lt⟩]
  · have mem : record ∈ (selected m.serves 0 m.heap.log).take (selected m.serves 0
      (m.heap.log.take q.1.mark)).length := mem
    rw [split, List.take_left] at mem
    obtain ⟨_, at_n, _⟩ := mem_selected.1 mem
    exact later.log record (List.mem_of_getElem? at_n)

/-- **Following variables ends all through a program that binds the newer variable to the older**,
in the machine that drops each record at once, whatever the program stores for good. The same can be
said of the next program. -/
theorem Machine.tidied_follows (all : m.Allocated) (ordered : Ordered m.heap) {ops : List (Op F)}
    (down : ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder ((m.layered true).after first).state op) :
    (m.layered true).Follows ops ∧ ∃ n : Machine F, n.Allocated ∧ Ordered n.heap ∧
      (m.layered true).after ops = n.layered true := by
  induction ops generalizing m with
  | nil => exact ⟨trivial, m, all, ordered, rfl⟩
  | cons op rest ih =>
    have step := (Machine.layered_step all.toNested.tidied (tidy := true)
      (fun _ => m.tidied_serve) op).2
    rw [Machine.tidied_layered all.toNested] at step
    have less : Ordered m.tidied.heap := ⟨ordered.store, fun record mem =>
      have ⟨_, at_n, _⟩ := mem_selected.1 mem
      ordered.log record (List.mem_of_getElem? at_n)⟩
    have here : NewerToOlder m.tidied.toState op := (newerToOlder_unseen m.toState _ _ _ op).2
      ((newerToOlder_unseen m.toState [] [] (fun _ => false) op).1 (down [] op rest rfl))
    obtain ⟨follows, n, all', ordered', last⟩ := ih (all.tidied.step op)
      (Machine.ordered_step all.tidied.now less here) fun first op' rest' split => by
        rw [← step]
        exact down (op :: first) op' rest' (congrArg (op :: ·) split)
    exact ⟨⟨fun r _ => ordered.leads r, step ▸ follows⟩, n, all', ordered',
      (congrArg (·.after rest) step).trans last⟩

/-- From the start such a program needs no other condition. -/
theorem follows_of_newerToOlder {rule : Rule F} (ops : List (Op F))
    (down : ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (Layered.after {rule := rule} first).state op) :
    Layered.Follows {rule := rule} ops :=
  (Machine.tidied_follows (m := {rule := rule}) .empty ⟨nofun, nofun⟩ down).1

end Tidied

/-! ## Deciding at the retry -/

/-- **A machine that decides at the retry** what to undo. It has the numbers of `Machine`, and it
drops no record before. -/
structure Late (F : Type u) extends Machine F where
  /-- Places in the log, with a number each. -/
  notes : List (ℕ × ℕ) := []

/-- **What the retry takes back**, of an alternative with its mark and its number: the record at the
position `i`, of the variable `v`, if `v` lies below the number, or below the number of a note that
stands between the mark and the record. -/
def takenBack (notes : List (ℕ × ℕ)) (mark own i v : ℕ) : Bool :=
  decide (v < own) || notes.any fun n => decide (mark ≤ n.1 ∧ n.1 ≤ i ∧ v < n.2)

/-- The notes after a store that raises the bar: in addition the place in the log with the frontier,
and the mark and the number of each open alternative. -/
def Late.raisedNotes (m : Late F) : List (ℕ × ℕ) :=
  (m.heap.log.length, m.next) :: ((m.live.zip m.own).map (fun p => (p.1.mark, p.2)) ++ m.notes)

/-- A heap after a retry that goes back to the place `mark` in the log. Of the records from there on
it undoes those that `takes` selects. The contents may be of any kind. -/
def undoneTo (takes : ℕ → ℕ → Bool) (mark : ℕ) (H : Keyed fun _ : ℕ => Option C) :
    Keyed fun _ : ℕ => Option C :=
  ⟨(selected takes mark (H.log.drop mark)).foldr restore H.store, H.log.take mark⟩

theorem undoneTo_store (takes : ℕ → ℕ → Bool) (mark : ℕ) (H : Keyed fun _ : ℕ => Option C) (v : ℕ) :
    (undoneTo takes mark H).store v =
      ((selected takes mark (H.log.drop mark)).dlookup v).getD (H.store v) :=
  undone_eq ..

/-- **One operation.** The numbers go as in `Machine`. Every write that a retry may undo gets a
record. The retry undoes those that it takes back, and notes the bar at the mark. -/
def Late.step (m : Late F) (op : Op F) : Late F :=
  { m.toMachine.step op with
    heap := match op, m.live, m.own with
      | .retry, e :: _, own :: _ => undoneTo (takenBack m.notes e.mark own) e.mark m.heap
      | _, _, _ => (AssignableArguments.step m.toState op).1.heap
    notes := match op, m.live with
      | .retry, e :: _ => (e.mark, m.bar) :: m.notes.filter fun n => decide (n.1 ≤ e.mark)
      | _, _ => if m.raises op then m.raisedNotes else m.notes }

/-- **The same operation on a heap with contents of any kind**, whose log has the records of the
machine. `after` is what the variables have afterwards, if the operation does not save, retry or
cut. -/
def Late.carry (m : Late F) (op : Op F) (after : ℕ → Option C)
    (H : Keyed fun _ : ℕ => Option C) : Keyed fun _ : ℕ => Option C := match op, m.live, m.own with
  | .retry, e :: _, own :: _ => undoneTo (takenBack m.notes e.mark own) e.mark H
  | .save, _, _ | .retry, _, _ | .cut _, _, _ => H
  | op, _, _ => ⟨after, match written m.toState op with
    | some (w, true) => H.log ++ [⟨w, H.store w⟩]
    | _ => H.log⟩

/-- The machine that a run comes to. -/
def Late.after (m : Late F) (ops : List (Op F)) : Late F := ops.foldl Late.step m

/-- The outputs of a run. -/
def Late.outs (m : Late F) : List (Op F) → List (Out F)
  | [] => []
  | op :: rest => (AssignableArguments.step m.toState op).2 :: (m.step op).outs rest

/-- The contents of such a heap, with what each retry takes back as layers. -/
def Late.contents (m : Late F) (H : Keyed fun _ : ℕ => Option C) : Contents F C :=
  ⟨H.store, layersOf (takenBack m.notes) H.log H.log.length m.live m.own⟩

/-- The machine, with what each retry takes back as layers. -/
def Late.layered (m : Late F) : Layered F where
  toView := m.toState.view
  layers := layersOf (takenBack m.notes) m.heap.log m.heap.log.length m.live m.own
  bar := m.bar
  rule := m.rule

/-- **The notes say enough.** -/
structure Late.Noted (m : Late F) : Prop extends m.toMachine.Nested where
  /-- A note has a place in the log, and its number is no higher than the bar. -/
  low : ∀ n ∈ m.notes, n.1 ≤ m.heap.log.length ∧ n.2 ≤ m.bar
  /-- When the bar is higher than the number of an alternative, there is a note of it. -/
  raised : ∀ p ∈ m.live.zip m.own, m.bar ≤ p.2 ∨ ∃ n ∈ m.notes, p.1.mark ≤ n.1 ∧ m.bar ≤ n.2
  /-- A note below the mark of an alternative says nothing that its number does not say. -/
  below : ∀ n ∈ m.notes, ∀ p ∈ m.live.zip m.own, n.1 < p.1.mark → n.2 ≤ p.2
  /-- What lies below the bar and below the number of a newer alternative, `q`, has a note for the
  older one, `p`, no higher in the log than the mark of `q`. -/
  between : (m.live.zip m.own).Pairwise fun q p => min q.2 m.bar ≤ p.2 ∨
    ∃ n ∈ m.notes, p.1.mark ≤ n.1 ∧ n.1 ≤ q.1.mark ∧ min q.2 m.bar ≤ n.2

section Late

variable {m : Late F} {op : Op F}

theorem takenBack_iff {notes : List (ℕ × ℕ)} {mark own i v : ℕ} :
    takenBack notes mark own i v = true ↔
      v < own ∨ ∃ n ∈ notes, mark ≤ n.1 ∧ n.1 ≤ i ∧ v < n.2 := by
  simp only [takenBack, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]

theorem Late.mem_raisedNotes {n : ℕ × ℕ} : n ∈ m.raisedNotes ↔ n = (m.heap.log.length, m.next) ∨
    (∃ p ∈ m.live.zip m.own, (p.1.mark, p.2) = n) ∨ n ∈ m.notes := by
  simp only [Late.raisedNotes, List.mem_cons, List.mem_append, List.mem_map]

/-- An alternative with a lower mark has no higher number. -/
theorem Machine.Nested.own_of_mark {m : Machine F} (nested : m.Nested) {p q : Choice F × ℕ}
    (mem : p ∈ m.live.zip m.own) (mem' : q ∈ m.live.zip m.own) (lt : q.1.mark < p.1.mark) :
    q.2 ≤ p.2 :=
  List.Pairwise.forall_of_forall_of_flip
    (R := fun q p : Choice F × ℕ => q.1.mark < p.1.mark → q.2 ≤ p.2)
    (fun _ _ lt => absurd lt (Nat.lt_irrefl _))
    (nested.zipped.imp fun h lt => absurd h.1 (Nat.not_le.2 lt)) (nested.zipped.imp fun h _ => h.2)
    mem' mem lt

/-- The newest alternative takes back what is written now, if the variable lies below its bound. -/
theorem Late.Noted.newest (noted : m.Noted) {p : Choice F × ℕ} (mem : p ∈ m.live.zip m.own)
    (w : ℕ) : takenBack m.notes p.1.mark p.2 m.heap.log.length w =
      decide (w < max p.2 m.bar) := by
  refine Bool.eq_iff_iff.2 (takenBack_iff.trans
    (Iff.trans ⟨?_, fun lt => ?_⟩ decide_eq_true_iff.symm))
  · rintro (lt | ⟨n, at_n, _, _, lt⟩)
    · exact Nat.lt_of_lt_of_le lt (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le lt (Nat.le_trans (noted.low n at_n).2 (Nat.le_max_right ..))
  · rcases lt_max_iff.1 lt with lt | lt
    · exact .inl lt
    · rcases noted.raised p mem with le | ⟨n, at_n, le, le'⟩
      · exact .inl (Nat.lt_of_lt_of_le lt le)
      · exact .inr ⟨n, at_n, le, (noted.low n at_n).1, Nat.lt_of_lt_of_le lt le'⟩

/-- After a cut the older alternative takes back, of the records of the newer one, what lies below
its bound and what the newer one would have taken back. -/
theorem Late.Noted.takesOver (noted : m.Noted) :
    (m.live.zip m.own).Pairwise (TakesOver (takenBack m.notes) true m.bar) := by
  refine (noted.zipped.and noted.between).imp_of_mem ?_
  rintro q p mem _ ⟨⟨le, lower⟩, between⟩ i v
  constructor
  · rintro ⟨_, high⟩
    refine Bool.eq_false_iff.2 fun taken => ?_
    rcases takenBack_iff.1 taken with lt | ⟨n, at_n, _, _, lt⟩
    · exact Nat.not_lt.2 (Nat.le_trans (Nat.le_max_left ..) high) lt
    · exact Nat.not_lt.2 (Nat.le_trans (Nat.le_max_right ..) high)
        (Nat.lt_of_lt_of_le lt (noted.low n at_n).2)
  · intro above low
    have lt : v < max p.2 m.bar := Nat.lt_of_not_le fun high => low ⟨rfl, high⟩
    refine Bool.eq_iff_iff.2 (takenBack_iff.trans (Iff.trans ⟨?_, ?_⟩ takenBack_iff.symm))
    · rintro (lt | ⟨n, at_n, _, under, lt⟩)
      · exact .inl (Nat.lt_of_lt_of_le lt lower)
      · by_cases newer : q.1.mark ≤ n.1
        · exact .inr ⟨n, at_n, newer, under, lt⟩
        · exact .inl (Nat.lt_of_lt_of_le lt (noted.below n at_n q mem (Nat.lt_of_not_le newer)))
    · rintro (known | ⟨n, at_n, le', under, lt⟩)
      · rcases lt_max_iff.1 lt with lt | lt
        · exact .inl lt
        · have both : v < min q.2 m.bar := Nat.lt_min.2 ⟨known, lt⟩
          rcases between with le' | ⟨n, at_n, le₁, le₂, le₃⟩
          · exact .inl (Nat.lt_of_lt_of_le both le')
          · exact .inr ⟨n, at_n, le₁, Nat.le_trans le₂ above, Nat.lt_of_lt_of_le both le₃⟩
      · exact .inr ⟨n, at_n, Nat.le_trans le le', under, lt⟩

/-- The notes of a store for good say nothing new of the records that are there. -/
theorem Late.Noted.raise (noted : m.Noted) {log : List ((_ : ℕ) × Option C)}
    (same : log.length = m.heap.log.length) :
    layersOf (takenBack m.notes) log log.length m.live m.own =
      layersOf (takenBack m.raisedNotes) log log.length m.live m.own := by
  refine layersOf_congr rfl (same ▸ noted.marks) fun newer p older split i record _ _ lt outside =>
    Bool.eq_iff_iff.2 (takenBack_iff.trans (Iff.trans ⟨?_, ?_⟩ takenBack_iff.symm))
  · exact Or.imp_right fun ⟨n, at_n, rest⟩ => ⟨n, Late.mem_raisedNotes.2 (.inr (.inr at_n)), rest⟩
  · rintro (known | ⟨n, at_n, le, under, low⟩)
    · exact .inl known
    · rcases Late.mem_raisedNotes.1 at_n with rfl | ⟨q, mem, rfl⟩ | old
      · exact absurd (same ▸ lt) (Nat.not_lt.2 under)
      · exact .inl (Nat.lt_of_lt_of_le low (noted.no_newer split outside mem under))
      · exact .inr ⟨n, old, le, under, low⟩

theorem Late.carry_of_controls (controls : op.Controls) (after after' : ℕ → Option C)
    (H : Keyed fun _ : ℕ => Option C) : m.carry op after H = m.carry op after' H := by
  cases op with
  | save | cut => rfl
  | retry =>
    obtain ⟨⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩, notes⟩ := m
    cases live <;> cases own <;> rfl
  | _ => exact controls.elim

theorem Late.carry_of_free (free : ¬ op.Controls) (after : ℕ → Option C)
    (H : Keyed fun _ : ℕ => Option C) : m.carry op after H = ⟨after, match written m.toState op with
      | some (w, true) => H.log ++ [⟨w, H.store w⟩]
      | _ => H.log⟩ := by
  cases op with
  | save | retry | cut => exact (free trivial).elim
  | _ => rfl

theorem Late.step_heap (not_retry : op ≠ .retry) :
    (m.step op).heap = (AssignableArguments.step m.toState op).1.heap := by
  cases op with
  | retry => exact (not_retry rfl).elim
  | _ => rfl

/-- The machine does this to its own heap. -/
theorem Late.carry_heap (length : m.own.length = m.live.length) (op : Op F) :
    m.carry op (AssignableArguments.step m.toState op).1.heap.store m.heap = (m.step op).heap := by
  by_cases controls : op.Controls
  · cases op with
    | save | cut => rfl
    | retry =>
      obtain ⟨⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩, notes⟩ := m
      cases live <;> cases own <;> first | rfl | cases length
    | _ => exact controls.elim
  · have not_retry : op ≠ .retry := fun same => controls (same ▸ trivial)
    rw [Late.carry_of_free controls, Late.step_heap not_retry]
    refine congrArg (Logged.mk _) ?_
    rcases step_log m.toState controls with ⟨w, wrote, longer⟩ | ⟨none, same⟩
    · rw [wrote, longer]
    · rw [same]
      split
      · next w wrote => exact (none w wrote).elim
      · rfl

/-- **What an operation does to a heap, it does to the layers of its log.** So a machine that decides
at the retry is a machine with layers, whatever stands beside the references. -/
theorem Late.contents_step (noted : m.Noted) (op : Op F) {H : Keyed fun _ : ℕ => Option C}
    (same : H.log.length = m.heap.log.length) (after : ℕ → Option C) :
    (m.step op).contents (m.carry op after H) = (m.contents H).step m.layered op after := by
  have length := noted.length
  have sorted := noted.marks
  rw [← same] at sorted
  by_cases controls : op.Controls
  · cases op with
    | save =>
      show Contents.mk H.store (layersOf (takenBack m.notes) H.log H.log.length
        (⟨m.heap.log.length, m.regs⟩ :: m.live) (m.next :: m.own)) = _
      rw [← same]
      exact congrArg (fun e => (⟨H.store, e :: _⟩ : Contents F C)) (layerOf_save ..)
    | retry =>
      obtain ⟨⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩, notes⟩ := m
      cases live with
      | nil => cases own with
        | nil => rfl
        | cons => cases length
      | cons e older => cases own with
        | nil => cases length
        | cons n owns =>
          obtain ⟨inside, marks⟩ := List.pairwise_cons.1 sorted
          have le : e.mark ≤ H.log.length := inside _ (.head _)
          have layers : layersOf (takenBack notes) H.log e.mark older owns =
              layersOf (takenBack ((e.mark, bar) :: notes.filter fun n => decide (n.1 ≤ e.mark)))
                (H.log.take e.mark) (H.log.take e.mark).length older owns := by
            rw [List.length_take, Nat.min_eq_left le]
            refine layersOf_congr (by rw [List.take_take, Nat.min_self]) marks
              fun _ p _ _ i record _ _ lt _ =>
                Bool.eq_iff_iff.2 (takenBack_iff.trans (Iff.trans ⟨?_, ?_⟩ takenBack_iff.symm))
            · exact Or.imp_right fun ⟨n, at_n, le, under, low⟩ => ⟨n, .tail _ (List.mem_filter.2
                ⟨at_n, decide_eq_true (Nat.le_of_lt (Nat.lt_of_le_of_lt under lt))⟩), le, under,
                low⟩
            · refine Or.imp_right fun ⟨n, at_n, le, under, low⟩ => ?_
              rcases List.mem_cons.1 at_n with rfl | at_n
              · exact absurd lt (Nat.not_lt.2 under)
              · exact ⟨n, (List.mem_filter.1 at_n).1, le, under, low⟩
          exact (congrArg₂ Contents.mk (layerOf_undone (takenBack notes) H.log e n H.store)
            layers).symm
    | cut n =>
      exact congrArg (Contents.mk H.store)
        (cuts_layersOf (Nat.le_refl _) n sorted noted.takesOver).symm
    | _ => exact controls.elim
  · obtain ⟨_, live, own⟩ := m.toMachine.step_of_free controls
    have wrote' : written m.layered.state op = written m.toState op :=
      written_unseen m.toState [] [] (fun _ => false) op
    obtain ⟨log, eq⟩ : ∃ log : List ((_ : ℕ) × Option C), log = match written m.toState op with
      | some (w, true) => H.log ++ [⟨w, H.store w⟩]
      | _ => H.log := ⟨_, rfl⟩
    suffices layersOf (takenBack (if m.raises op = true then m.raisedNotes else m.notes)) log
        log.length (m.toMachine.step op).live (m.toMachine.step op).own =
        match written m.layered.state op with
          | some (w, true) => record m.bar w (H.store w) (m.contents H).layers
          | _ => (m.contents H).layers by
      subst eq
      cases op with
      | save | retry | cut => exact (controls trivial).elim
      | _ => exact congrArg (Contents.mk after) this
    rw [live, own, wrote']
    have unwritten (none : ∀ w, written m.toState op ≠ some (w, true)) : layersOf
        (takenBack (if m.raises op = true then m.raisedNotes else m.notes)) H.log H.log.length m.live
          m.own = (m.contents H).layers := by
      split
      · exact (noted.raise same).symm
      · rfl
    rcases wrote : written m.toState op with _ | ⟨w, _ | _⟩ <;> rw [wrote] at eq <;> subst eq
    · exact unwritten fun w eq => nomatch wrote.symm.trans eq
    · exact unwritten fun w eq => nomatch wrote.symm.trans eq
    · have low : m.raises op = false := Bool.eq_false_iff.2 fun raises => by
        obtain ⟨x, stores⟩ := Rule.stores_of_raises raises
        exact written_of_stores stores wrote
      rw [low, ite_eq_right Bool.false_ne_true]
      have newest := fun p mem => noted.newest (p := p) mem w
      rw [← same] at newest
      clear wrote low live own unwritten wrote' noted same
      obtain ⟨⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩, notes⟩ := m
      cases live with
      | nil => rfl
      | cons e older => cases own with
        | nil => cases length
        | cons n owns => exact (record_layersOf bar w _ H.log sorted (newest (e, n) (.head _))).symm

/-- **The machine that decides at the retry is a machine with layers** and tidy cuts. -/
theorem Late.layered_step (noted : m.Noted) (op : Op F) :
    m.layered.out op = (AssignableArguments.step m.toState op).2 ∧
      m.layered.step op = (m.step op).layered := by
  have contents := Late.contents_step noted op rfl (AssignableArguments.step m.toState op).1.heap.store
  rw [Late.carry_heap noted.length] at contents
  by_cases controls : op.Controls
  · cases op with
    | save | cut =>
      exact ⟨rfl, congrArg (fun K : Contents F (Ref F) =>
        ({m.layered with layers := K.layers} : Layered F)) contents.symm⟩
    | retry =>
      have length := noted.length
      obtain ⟨⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩, notes⟩ := m
      cases live with
      | nil => cases own with
        | nil => exact ⟨rfl, rfl⟩
        | cons => cases length
      | cons e older => cases own with
        | nil => cases length
        | cons n owns =>
          exact ⟨rfl, congrArg (fun K : Contents F (Ref F) =>
            (⟨⟨max n bar, K.store, e.regs, kept⟩, K.layers, bar, rule, true⟩ : Layered F))
              contents.symm⟩
    | _ => exact controls.elim
  · obtain ⟨out, eq⟩ := Layered.step_of_view (l := m.layered) (c := m.toState) rfl controls
    have view := (m.toMachine.step_of_free controls).1
    have same : m.layered.recorded (written m.toState op) = (m.step op).layered.layers := by
      rw [← written_unseen m.toState [] [] (fun _ => false) op]
      refine Eq.trans ?_ (congrArg Contents.layers contents).symm
      cases op with
      | save | retry | cut => exact (controls trivial).elim
      | _ => rfl
    refine ⟨out, eq.trans ?_⟩
    rw [same]
    cases op with
    | save | retry | cut => exact (controls trivial).elim
    | _ => rfl

/-! ### The notes after an operation -/

/-- It has the numbers of `Machine`, and at least as many records. -/
theorem Late.nested_step (nested : m.toMachine.Nested) (op : Op F) :
    (m.step op).toMachine.Nested := by
  have after := nested.step op
  obtain ⟨below, marks⟩ := List.pairwise_cons.1 after.marks
  suffices (m.toMachine.step op).heap.log.length ≤ (m.step op).heap.log.length from
    ⟨after.length, after.own, after.bar,
      List.pairwise_cons.2 ⟨fun k mem => Nat.le_trans (below k mem) this, marks⟩⟩
  clear below marks after
  by_cases retry : op = .retry
  · subst retry
    obtain ⟨⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩, notes⟩ := m
    cases live <;> cases own <;> exact Nat.le_refl _
  · rw [Late.step_heap retry]
    rcases m.toMachine.step_toState op with ⟨_, same⟩ | ⟨same, _⟩ | ⟨w, s, _, _, _, same⟩
    · rw [same]
    · exact (retry same).elim
    · rw [same]
      exact (step_effect m.toState op).length_le retry

theorem Late.Noted.empty {rule : Rule F} : Late.Noted {rule := rule} :=
  ⟨Machine.Bounded.empty.toNested, nofun, nofun, nofun, .nil⟩

theorem Late.Noted.step (noted : m.Noted) (op : Op F) : (m.step op).Noted := by
  have nested := Late.nested_step noted.toNested op
  by_cases controls : op.Controls
  · cases op with
    | save =>
      refine ⟨nested, noted.low, List.forall_mem_cons.2 ⟨.inl noted.bar, noted.raised⟩,
        fun n mem => List.forall_mem_cons.2 ⟨fun _ => Nat.le_trans (noted.low n mem).2 noted.bar,
          noted.below n mem⟩, List.pairwise_cons.2 ⟨fun p mem => ?_, noted.between⟩⟩
      show min m.next m.bar ≤ _ ∨ ∃ n ∈ m.notes, _ ∧ _ ∧ min m.next m.bar ≤ _
      rw [Nat.min_eq_right noted.bar]
      exact (noted.raised p mem).imp_right fun ⟨n, at_n, le, le'⟩ =>
        ⟨n, at_n, le, (noted.low n at_n).1, le'⟩
    | retry =>
      obtain ⟨⟨⟨next, heap, regs, kept, live, location⟩, own, bar, rule⟩, notes⟩ := m
      have length := noted.length
      cases live with
      | nil => cases own with
        | nil => exact noted
        | cons => cases length
      | cons e older => cases own with
        | nil => cases length
        | cons b owns =>
          have ⟨inside, marks⟩ := List.pairwise_cons.1 noted.marks
          have le : e.mark ≤ heap.log.length := inside _ (.head _)
          have lower : ∀ p ∈ older.zip owns, p.1.mark ≤ e.mark := fun p mem =>
            (List.pairwise_cons.1 marks).1 _
              (List.mem_map_of_mem (List.of_mem_zip (a := p.1) (b := p.2) mem).1)
          have kept : ∀ n ∈ notes, n.1 ≤ e.mark → n ∈ (e.mark, bar) ::
              notes.filter fun n => decide (n.1 ≤ e.mark) := fun n at_n le =>
            .tail _ (List.mem_filter.2 ⟨at_n, decide_eq_true le⟩)
          refine ⟨nested, List.forall_mem_cons.2 ⟨⟨?_, Nat.le_refl _⟩, fun n mem => ?_⟩,
            fun p mem => .inr ⟨_, .head _, lower p mem, Nat.le_refl _⟩,
            List.forall_mem_cons.2 ⟨fun p mem lt => absurd (lower p mem) (Nat.not_le.2 lt),
              fun n mem p mem' => noted.below n (List.mem_filter.1 mem).1 p (.tail _ mem')⟩, ?_⟩
          · exact Nat.le_of_eq ((List.length_take).trans (Nat.min_eq_left le)).symm
          · obtain ⟨mem, le'⟩ := List.mem_filter.1 mem
            exact ⟨Nat.le_trans (of_decide_eq_true le')
              (Nat.le_of_eq ((List.length_take).trans (Nat.min_eq_left le)).symm),
              (noted.low n mem).2⟩
          · refine (List.pairwise_cons.1 noted.between).2.imp_of_mem fun {q p} mem _ between => ?_
            exact between.imp_right fun ⟨n, at_n, le₁, le₂, le₃⟩ =>
              ⟨n, kept n at_n (Nat.le_trans le₂ (lower q mem)), le₁, le₂, le₃⟩
    | cut n =>
      have drop : ∀ p ∈ (m.live.drop n).zip (m.own.drop n), p ∈ m.live.zip m.own := fun p mem =>
        List.mem_of_mem_drop (zip_drop n m.live m.own ▸ mem)
      exact ⟨nested, noted.low, fun p mem => noted.raised p (drop p mem),
        fun k mem p mem' => noted.below k mem p (drop p mem'),
        (zip_drop n m.live m.own).symm ▸ noted.between.drop⟩
    | _ => exact controls.elim
  · obtain ⟨_, live, own⟩ := m.toMachine.step_of_free controls
    have zip : (m.step op).live.zip (m.step op).own = m.live.zip m.own := congrArg₂ _ live own
    have not_retry : op ≠ .retry := fun same => controls (same ▸ trivial)
    have length : m.heap.log.length ≤ (m.step op).heap.log.length :=
      Late.step_heap not_retry ▸ (step_effect m.toState op).length_le not_retry
    have notes : (m.step op).notes = if m.raises op = true then m.raisedNotes else m.notes := by
      cases op with
      | save | retry | cut => exact (controls trivial).elim
      | _ => rfl
    cases raises : m.raises op with
    | false =>
      have bar : (m.step op).bar = m.bar := Machine.bar_stays raises
      rw [raises, ite_eq_right Bool.false_ne_true] at notes
      refine ⟨nested, ?_, ?_, ?_, ?_⟩ <;> simp only [zip, notes, bar]
      · exact fun n mem => ⟨Nat.le_trans (noted.low n mem).1 length, (noted.low n mem).2⟩
      · exact noted.raised
      · exact noted.below
      · exact noted.between
    | true =>
      have bar : (m.step op).bar = m.next := Machine.bar_raised raises
      rw [raises, ite_eq_left rfl] at notes
      refine ⟨nested, ?_, ?_, ?_, ?_⟩ <;> simp only [zip, notes, bar]
      · intro n mem
        rcases Late.mem_raisedNotes.1 mem with rfl | ⟨p, at_p, rfl⟩ | old
        · exact ⟨length, Nat.le_refl _⟩
        · exact ⟨Nat.le_trans (noted.mark_le at_p) length, noted.own_le (List.of_mem_zip at_p).2⟩
        · exact ⟨Nat.le_trans (noted.low n old).1 length,
            Nat.le_trans (noted.low n old).2 noted.bar⟩
      · exact fun p mem => .inr ⟨_, Late.mem_raisedNotes.2 (.inl rfl), noted.mark_le mem,
          Nat.le_refl _⟩
      · intro n mem p mem' lt
        rcases Late.mem_raisedNotes.1 mem with rfl | ⟨q, at_q, rfl⟩ | old
        · exact absurd (noted.mark_le mem') (Nat.not_le.2 lt)
        · exact noted.own_of_mark mem' at_q lt
        · exact noted.below n old p mem' lt
      · exact noted.zipped.imp_of_mem fun {q p} mem _ le => .inr ⟨(q.1.mark, q.2),
          Late.mem_raisedNotes.2 (.inr (.inl ⟨q, mem, rfl⟩)), le.1, Nat.le_refl _,
          Nat.min_le_left ..⟩

/-! ### Its outputs -/

theorem Late.layered_outs (noted : m.Noted) (ops : List (Op F)) :
    m.layered.outs ops = m.outs ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨out, step⟩ := Late.layered_step noted op
    exact congrArg₂ List.cons out (step ▸ ih (noted.step op))

theorem Late.layered_after (noted : m.Noted) (ops : List (Op F)) :
    m.layered.after ops = (m.after ops).layered := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    exact (congrArg (·.after rest) (Late.layered_step noted op).2).trans (ih (noted.step op))

theorem Late.Noted.after (noted : m.Noted) (ops : List (Op F)) : (m.after ops).Noted := by
  induction ops generalizing m with
  | nil => exact noted
  | cons op rest ih => exact ih (noted.step op)

/-- **What a variable holds after the retry**: what it held before the oldest change that the retry
takes back (`takenBack`). If there is none, it keeps what it holds. The contents may be of any kind.
What stands in the record comes back, with all that stands beside the reference there. -/
theorem Late.carry_keeps {e : Choice F} {older : List (Choice F)} {own : ℕ} {owns : List ℕ}
    (live : m.live = e :: older) (numbers : m.own = own :: owns) (after : ℕ → Option C)
    (H : Keyed fun _ : ℕ => Option C) (v : ℕ) :
    (m.carry .retry after H).store v = ((selected (takenBack m.notes e.mark own) e.mark
      (H.log.drop e.mark)).dlookup v).getD (H.store v) := by
  simp only [Late.carry, live, numbers, undoneTo_store]

/-- So it is for the machine itself. -/
theorem late_keeps {e : Choice F} {older : List (Choice F)} {own : ℕ} {owns : List ℕ}
    (live : m.live = e :: older) (numbers : m.own = own :: owns) (v : ℕ) :
    (m.step .retry).heap.store v = ((selected (takenBack m.notes e.mark own) e.mark
      (m.heap.log.drop e.mark)).dlookup v).getD (m.heap.store v) := by
  simp only [Late.step, live, numbers, undoneTo_store]

end Late

/-- **To decide at the retry gives the same outputs as to drop each record at once**, in every
program, whatever it stores for good, and under every rule for the bar. -/
theorem late_outs (rule : Rule F) (ops : List (Op F)) :
    Late.outs {rule := rule} ops = Machine.tidiedOuts {rule := rule} ops :=
  (Late.layered_outs .empty ops).symm.trans
    (Machine.tidiedOuts_eq Machine.Bounded.empty.toNested ops).symm

/-- **Following variables ends all through the run when the newer of two free variables refers to the
older.** -/
theorem late_follows_of_newerToOlder {rule : Rule F} (ops : List (Op F))
    (down : ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (Late.after {rule := rule} first).toState op) :
    Layered.Follows {rule := rule} ops :=
  follows_of_newerToOlder ops fun first op rest split => by
    have same : Layered.after {rule := rule} first = (Late.after {rule := rule} first).layered :=
      Late.layered_after .empty first
    rw [same]
    exact (newerToOlder_unseen (Late.after {rule := rule} first).toState [] [] (fun _ => false)
      op).2 (down first op rest split)

end Mettapedia.Machines.AssignableArguments
