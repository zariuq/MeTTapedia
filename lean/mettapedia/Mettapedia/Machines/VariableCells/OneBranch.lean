module

public import Mettapedia.Machines.VariableCells.SharedStore

/-!
# A branch that hands out nothing but copies keeps all its variables in cells

As long as nobody hands out a term itself, no variable moves and nothing is ever written into a shared
version (`stays_in_cells`). The cells alone then give the environment of the branch, and undoing the log
down to the mark of an alternative gives the environment of that alternative (`cells_give_the_environment`).

If a machine hands out a copy at every place where a term goes out, this holds for all runs: it does
without the shared store, and everybody gets the same answers (`always_copying`).

Which changes have to be in the log?
* No more than those of variables that are older than the newest alternative: only these are recorded
  (`Branch.write`), and everything is right. When an alternative is cut, more records can go
  (`tidy_log`), and this may be done at any time, since `Op.tidy` is an operation like the others.
* No fewer variables: take any log whose records are variables with an old content. If undoing it gives the
  branch and one of its alternatives what they have, then it has a record of each variable of the
  alternative whose cell has another content now (`record_needed`). This is
  `ObservedUndoLog.Varies.required` for two readers. A variable that changes several times gets several
  records here, and one would do (`Controls.one_record_would_do`).

**Older is a comparison of two numbers** (`older_iff`). The variables of a branch are in the order in which they
were made, and those of an alternative are the oldest among them. So a variable is older than the newest
alternative if and only if its age is not above the number of variables that there were, and this number is
all that has to be kept of them (`known_of_number`).

If the variables are numbered by age, such a branch is the heap of cells of `CellHeapTrail`
(`NumberedCells`), where the first part is known, also for cells that refer to each other
(`CellHeapReportedExecution.run_simulates`). Here variables are of any type, and the same machine can
hand them out.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (Keyed restore restore_keyed)

universe u v w

variable {X : Type u} {T : Type v} {S : Type w} [DecidableEq X] {store : Versions X T S}
  {vars : T → List X}

/-- Does the operation hand out a term itself? -/
def Op.escapes : Op X T → Bool
  | .escape _ => true
  | _ => false

/-- No variable of the branch has moved, now or for an alternative, and its versions are empty. -/
structure InCells (store : Versions X T S) (b : Branch X T S) : Prop where
  cells : ∀ x, b.cells.store x ≠ .moved
  log : ∀ r ∈ b.cells.log, r.2 ≠ .moved
  shared : b.shared = store.start
  left : ∀ a ∈ b.left, a.shared = store.start

namespace InCells

variable {b : Branch X T S}

private theorem undone {records : List ((_ : X) × Cell T)} (old : ∀ r ∈ records, r.2 ≠ .moved)
    {cells : X → Cell T} (now : ∀ x, cells x ≠ .moved) (x : X) :
    records.foldr restore cells x ≠ .moved := by
  induction records with
  | nil => exact now x
  | cons r rest ih =>
    have later := ih fun r' mem => old r' (List.mem_cons_of_mem _ mem)
    by_cases same : x = r.1
    · subst same
      simpa [restore] using old r List.mem_cons_self
    · simpa [restore, Function.update_of_ne same] using later

/-- For an alternative nothing has moved either. -/
theorem rollback (inCells : InCells store b) (mark : ℕ) (x : X) :
    (b.cells.rollback restore mark).store x ≠ .moved :=
  undone (fun r mem => inCells.log r (List.mem_of_mem_drop mem)) inCells.cells x

theorem write (inCells : InCells store b) (x : X) {c : Cell T} (still : c ≠ .moved) :
    InCells store (b.write x c) := by
  refine ⟨fun y => ?_, ?_, inCells.shared, inCells.left⟩
  · rw [write_store]
    by_cases same : y = x
    · subst same; simpa using still
    · simpa [same] using inCells.cells y
  · unfold Branch.write
    split
    · intro r mem
      rcases List.mem_append.1 mem with old | new
      · exact inCells.log r old
      · rw [List.mem_singleton.1 new]
        exact inCells.cells x
    · exact inCells.log

/-- **Every operation but an escape keeps all variables in cells**, those of the branch and those of the
branches that it makes. -/
theorem step (inCells : InCells store b) {op : Op X T} (stays : op.escapes = false) :
    InCells store (b.step store vars op).1 ∧ ∀ n ∈ (b.step store vars op).2, InCells store n := by
  cases op with
  | make x =>
    refine ⟨?_, nofun⟩
    simp only [Branch.step]
    split
    · exact inCells
    · refine ⟨fun y => ?_, inCells.log, inCells.shared, inCells.left⟩
      by_cases same : y = x
      · subst same; simp [ObservedUndoLog.replace]
      · simpa [ObservedUndoLog.replace, same] using inCells.cells y
  | bind x t =>
    refine ⟨?_, nofun⟩
    simp only [Branch.step]
    split
    · rw [bind_in_cell (inCells.cells x)]
      exact inCells.write x (by simp)
    · exact inCells
  | read x => exact ⟨inCells, nofun⟩
  | leave =>
    exact ⟨⟨inCells.cells, inCells.log, inCells.shared,
      List.forall_mem_cons.2 ⟨inCells.shared, inCells.left⟩⟩, nofun⟩
  | back =>
    refine ⟨?_, nofun⟩
    simp only [Branch.step, Branch.back]
    split
    · exact inCells
    · next a older left =>
      have versions := inCells.left
      rw [left] at versions
      exact ⟨inCells.rollback a.mark, fun r mem => inCells.log r (List.mem_of_mem_take mem),
        versions a List.mem_cons_self, fun a' mem => versions a' (List.mem_cons_of_mem _ mem)⟩
  | cut n =>
    exact ⟨⟨inCells.cells, inCells.log, inCells.shared,
      fun a mem => inCells.left a (List.mem_of_mem_drop mem)⟩, nofun⟩
  | escape t => simp [Op.escapes] at stays
  | copy t =>
    refine ⟨inCells, ?_⟩
    simp only [Branch.step]
    split
    · intro n mem
      rw [List.mem_singleton.1 mem]
      refine ⟨fun x => ?_, nofun, rfl, nofun⟩
      show Cell.of _ ≠ _
      cases content store b.cells.store b.shared x <;> simp [Cell.of]
    · nofun
  | detach n =>
    simp only [Branch.step]
    split
    · exact ⟨inCells, nofun⟩
    · next a here =>
      refine ⟨⟨inCells.cells, inCells.log, inCells.shared,
        fun a' mem => inCells.left a' (List.mem_of_mem_eraseIdx mem)⟩, fun m mem => ?_⟩
      rw [List.mem_singleton.1 mem]
      exact ⟨inCells.rollback a.mark, nofun, inCells.left a (List.mem_of_getElem? here), nofun⟩
  | tidy =>
    refine ⟨?_, nofun⟩
    simp only [Branch.step, Branch.tidy]
    split
    · exact ⟨inCells.cells, nofun, inCells.shared, inCells.left⟩
    · refine ⟨inCells.cells, fun r mem => ?_, inCells.shared, inCells.left⟩
      rcases List.mem_append.1 mem with old | kept
      · exact inCells.log r (List.mem_of_mem_take old)
      · exact inCells.log r (List.mem_of_mem_drop (List.mem_filter.1 kept).1)

/-- To bind a variable is one write of its cell. -/
theorem bind_eq (inCells : InCells store b) (x : X) (t : T) :
    b.bind store vars x t = b.write x (.bound t) := bind_in_cell (inCells.cells x) t

/-- Such a branch reads its cells alone. -/
theorem cell_eq (inCells : InCells store b) (v : S) (x : X) :
    b.cells.store x = .of (content store b.cells.store v x) := by
  have still := inCells.cells x
  cases cell : b.cells.store x <;> simp [content, cell, Cell.of] at still ⊢

theorem rollback_eq (inCells : InCells store b) (mark : ℕ) (v : S) (x : X) :
    (b.cells.rollback restore mark).store x =
      .of (content store (b.cells.rollback restore mark).store v x) := by
  have still := inCells.rollback mark x
  cases cell : (b.cells.rollback restore mark).store x <;> simp [content, cell, Cell.of] at still ⊢

end InCells

/-- A run in which nobody hands out a term itself keeps the variables of all branches in cells, and
never writes into a version. -/
theorem stays_in_cells {l : List (Branch X T S)} (start : ∀ b ∈ l, InCells store b)
    {ops : List (ℕ × Op X T)} (none : ∀ o ∈ ops, o.2.escapes = false) :
    ∀ b ∈ run (Branch.step store vars) l ops, InCells store b :=
  run_invariant (fun _ inCells o mem => inCells.step (none o mem)) start

theorem begin_in_cells : ∀ b ∈ begin (X := X) (T := T) store, InCells store b := by
  intro b mem
  rw [begin, List.mem_singleton] at mem
  subst mem
  exact ⟨nofun, nofun, rfl, nofun⟩

/-- **One writer, one log.** For every sequence of operations in which nobody hands out a term itself,
and for every branch: the cells are its environment, free where a variable is free and bound where it is
bound, and for every alternative on the stack the cells after undoing the log down to its mark are the
environment of that alternative. -/
theorem cells_give_the_environment (store : Versions X T S) (vars : T → List X)
    (ops : List (ℕ × Op X T)) (none : ∀ o ∈ ops, o.2.escapes = false) {i : ℕ} {b : Branch X T S}
    (here : (run (Branch.step store vars) (begin store) ops)[i]? = some b) :
    ∃ s, (run (Separate.step vars) [{}] ops)[i]? = some s ∧
      b.known = s.now.known ∧ (∀ x ∈ b.known, b.cells.store x = .of (s.now.value x)) ∧
      List.Forall₂ (fun a e => a.known = e.known ∧
        ∀ x ∈ a.known, (b.cells.rollback restore a.mark).store x = .of (e.value x)) b.left s.left := by
  obtain ⟨s, there, r⟩ := represents_of_run here
  have inCells := stays_in_cells (vars := vars) begin_in_cells none b (List.mem_of_getElem? here)
  refine ⟨s, there, r.known, fun x mem => ?_, r.left.imp fun a e ⟨known, holds⟩ => ⟨known, ?_⟩⟩
  · rw [← r.now.reads x (r.known ▸ mem)]
    exact inCells.cell_eq b.shared x
  · intro x mem
    rw [← holds.reads x (known ▸ mem)]
    exact inCells.rollback_eq a.mark a.shared x

/-- The operation that hands out a copy where this one hands out the term itself. -/
def Op.asCopy : Op X T → Op X T
  | .escape t => .copy t
  | op => op

/-- **A machine that always copies does without the shared store.** Replace every escape of a run by a copy:
then every variable of every branch stays in its cell, no version is ever written, and everybody gets
the same answers. -/
theorem always_copying (store : Versions X T S) (vars : T → List X) (ops : List (ℕ × Op X T)) :
    let copying := ops.map fun o => (o.1, o.2.asCopy)
    (∀ b ∈ run (Branch.step store vars) (begin store) copying, InCells store b) ∧
      ∀ i x, ask (Branch.look store) (run (Branch.step store vars) (begin store) copying) i x =
        ask (Branch.look store) (run (Branch.step store vars) (begin store) ops) i x := by
  refine ⟨stays_in_cells begin_in_cells fun o mem => ?_, fun i x => replace_operations store ?_ i x⟩
  · obtain ⟨o, _, rfl⟩ := List.mem_map.1 mem
    cases h : o.2 <;> simp [Op.asCopy, Op.escapes]
  · rw [List.forall₂_map_left_iff, List.forall₂_same]
    refine fun o _ => ⟨rfl, ?_⟩
    cases o.2 <;> exact fun _ => rfl

/-- **A record is needed for every older variable that has changed.** Let `K` be any cells with a log, whose
records are variables with an old content, such that undoing it to one mark gives the branch the cells that
it has now, and undoing it to another mark gives one of its alternatives those that it had. Then `K` has a
record of every variable that the alternative has and whose cell is not the same for both. A store that
does not work with such records, for instance one with versions, needs none
(`one_write_undoes_many`). -/
theorem record_needed {b : Branch X T S} {a : Alternative X S} {x : X} (has : x ∈ a.known)
    (known : x ∈ b.known)
    (changed : (b.cells.rollback restore a.mark).store x ≠ b.cells.store x)
    {K : Keyed (fun _ : X => Cell T)} {now before : ℕ}
    (rightNow : ∀ y ∈ b.known, (K.rollback restore now).store y = b.cells.store y)
    (rightBefore : ∀ y ∈ a.known,
      (K.rollback restore before).store y = (b.cells.rollback restore a.mark).store y) :
    x ∈ K.log.map Sigma.fst := by
  refine ObservedUndoLog.Varies.required (L := b.cells) (I := Bool)
    (mark := fun alternative => if alternative then a.mark else b.cells.log.length)
    (atMark := fun alternative => if alternative then before else now)
    (reads := fun alternative y => if alternative then y ∈ a.known else y ∈ b.known)
    ⟨true, false, by simpa using has, by simpa using known, ?_⟩ fun alternative y reads => ?_
  · simpa [Logged.rollback_length] using changed
  · cases alternative with
    | true => simpa using rightBefore y (by simpa using reads)
    | false => simpa [Logged.rollback_length] using rightNow y (by simpa using reads)

/-! ## Older is a comparison of two numbers -/

/-- The age of a variable among those that are `known`: its place in the order in which they were made. The
first one has age 1, and later ones have higher numbers. -/
def age (known : List X) (x : X) : ℕ := (known.dropWhile (· ≠ x)).length

/-- A new variable is above all others, and theirs stay what they are. -/
theorem age_make {known : List X} {x : X} (new : x ∉ known) :
    age (x :: known) x = known.length + 1 ∧
      ∀ y ∈ known, age (x :: known) y = age known y ∧ age known y < age (x :: known) x := by
  have top : age (x :: known) x = known.length + 1 := by simp [age]
  refine ⟨top, fun y old => ?_⟩
  have other : x ≠ y := by rintro rfl; exact new old
  have less : age known y ≤ known.length := (List.dropWhile_sublist _).length_le
  exact ⟨by simp [age, other], by omega⟩

/-- Among variables that are all different, the oldest `n` are those with an age up to `n`. -/
theorem mem_iff_age {known old : List X} (distinct : known.Nodup) (oldest : old <:+ known) {x : X}
    (mem : x ∈ known) : x ∈ old ↔ age known x ≤ old.length := by
  obtain ⟨new, rfl⟩ := oldest
  induction new with
  | nil => simpa [age] using ⟨fun _ => (List.dropWhile_sublist _).length_le, fun _ => mem⟩
  | cons y new ih =>
    rw [List.cons_append] at distinct mem ⊢
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.1 distinct
    by_cases same : x = y
    · subst same
      have top := (age_make (known := new ++ old) fresh).1
      have notOld : x ∉ old := fun inside => fresh (List.mem_append_right _ inside)
      rw [top]
      simp only [notOld, List.length_append, false_iff]
      omega
    · have mem' : x ∈ new ++ old := (List.mem_cons.1 mem).resolve_left same
      rw [((age_make fresh).2 x mem').1]
      exact ih distinct mem'

/-- The variables of a branch are all different, and those of each alternative are the oldest among those of
every newer one. -/
private def Ordered (s : Separate X T) : Prop :=
  s.now.known.Nodup ∧ (s.now :: s.left).Pairwise fun newer older => older.known <:+ newer.known

private theorem Ordered.step {s : Separate X T} (ordered : Ordered s) (op : Op X T) :
    Ordered (s.step vars op).1 ∧ ∀ n ∈ (s.step vars op).2, Ordered n := by
  obtain ⟨distinct, order⟩ := ordered
  obtain ⟨here, further⟩ := List.pairwise_cons.1 order
  have alone : ∀ {e : Env X T}, e.known.Nodup → Ordered (⟨e, []⟩ : Separate X T) :=
    fun distinct => ⟨distinct, List.pairwise_singleton ..⟩
  have part : ∀ t, Ordered (⟨s.now.part vars t, []⟩ : Separate X T) := fun _ => alone (distinct.filter _)
  cases op with
  | make x =>
    refine ⟨?_, nofun⟩
    simp only [Separate.step]
    split
    · exact ⟨distinct, order⟩
    · next new =>
      exact ⟨List.nodup_cons.2 ⟨new, distinct⟩, List.pairwise_cons.2
        ⟨fun e mem => (here e mem).trans (List.suffix_cons _ _), further⟩⟩
  | bind x t =>
    refine ⟨?_, nofun⟩
    simp only [Separate.step]
    split
    · exact ⟨distinct, List.pairwise_cons.2 ⟨here, further⟩⟩
    · exact ⟨distinct, order⟩
  | read x => exact ⟨⟨distinct, order⟩, nofun⟩
  | leave =>
    exact ⟨⟨distinct, List.pairwise_cons.2
      ⟨List.forall_mem_cons.2 ⟨List.suffix_refl _, here⟩, order⟩⟩, nofun⟩
  | back =>
    refine ⟨?_, nofun⟩
    simp only [Separate.step]
    split
    · exact ⟨distinct, order⟩
    · next e older left =>
      rw [left] at here further
      exact ⟨(here e List.mem_cons_self).sublist.nodup distinct, further⟩
  | cut n =>
    exact ⟨⟨distinct, order.sublist ((List.drop_sublist n _).cons_cons _)⟩, nofun⟩
  | escape t | copy t =>
    refine ⟨⟨distinct, order⟩, fun n mem => ?_⟩
    simp only [Separate.step] at mem
    split at mem
    · rw [List.mem_singleton.1 mem]
      exact part t
    · cases mem
  | detach n =>
    simp only [Separate.step]
    split
    · exact ⟨⟨distinct, order⟩, nofun⟩
    · next e there =>
      refine ⟨⟨distinct, order.sublist ((List.eraseIdx_sublist ..).cons_cons _)⟩, fun m mem => ?_⟩
      rw [List.mem_singleton.1 mem]
      exact alone ((here e (List.mem_of_getElem? there)).sublist.nodup distinct)
  | tidy => exact ⟨⟨distinct, order⟩, nofun⟩

section Numbers

variable {ops : List (ℕ × Op X T)} {i : ℕ} {b : Branch X T S}

/-- In every branch of every run the variables are all different, and those of an alternative are the oldest
among them. -/
theorem known_ordered (here : (run (Branch.step store vars) (begin store) ops)[i]? = some b) :
    b.known.Nodup ∧ ∀ a ∈ b.left, a.known <:+ b.known := by
  obtain ⟨s, there, r⟩ := represents_of_run here
  have ordered : Ordered s := run_invariant (P := Ordered) (step := Separate.step vars)
    (fun _ ordered o _ => ordered.step o.2) (l := [{}])
    (fun s mem => by rw [List.mem_singleton.1 mem]; exact ⟨List.nodup_nil, List.pairwise_singleton ..⟩)
    s (List.mem_of_getElem? there)
  refine ⟨r.known ▸ ordered.1, fun a mem => ?_⟩
  obtain ⟨n, lt, get⟩ := List.getElem_of_mem mem
  have pair := (List.forall₂_iff_get.1 r.left).2 n lt (r.left.length_eq ▸ lt)
  rw [List.get_eq_getElem, List.get_eq_getElem, get] at pair
  rw [pair.1, r.known]
  exact (List.pairwise_cons.1 ordered.2).1 _ (List.getElem_mem _)

/-- **Whether a variable is older than the newest alternative is a comparison of two numbers**: its age, and how
many variables there were when the alternative was left. -/
theorem older_iff (here : (run (Branch.step store vars) (begin store) ops)[i]? = some b)
    {a : Alternative X S} {rest : List (Alternative X S)} (left : b.left = a :: rest) {x : X}
    (known : x ∈ b.known) : b.older x = true ↔ age b.known x ≤ a.known.length := by
  obtain ⟨distinct, oldest⟩ := known_ordered here
  rw [← mem_iff_age distinct (oldest a (left ▸ List.mem_cons_self)) known]
  simp [Branch.older, left]

/-- **Of the variables of an alternative only their number has to be kept**: they are the oldest ones of the
branch. -/
theorem known_of_number (here : (run (Branch.step store vars) (begin store) ops)[i]? = some b)
    {a : Alternative X S} (mem : a ∈ b.left) :
    a.known = b.known.drop (b.known.length - a.known.length) :=
  List.suffix_iff_eq_drop.1 ((known_ordered here).2 a mem)

end Numbers

/-! ## Records that can go -/

/-- After tidying, the records since the newest alternative are of variables that it has, and without an
alternative there is no record. -/
theorem tidy_log (b : Branch X T S) :
    (b.left = [] → b.tidy.cells.log = []) ∧
      ∀ a older, b.left = a :: older → a.mark ≤ b.cells.log.length →
        ∀ r ∈ b.tidy.cells.log.drop a.mark, r.1 ∈ a.known := by
  refine ⟨fun none => by simp [Branch.tidy, none], fun a older left fits r mem => ?_⟩
  have short : (b.cells.log.take a.mark).length = a.mark := by simp [fits]
  simp only [Branch.tidy, left] at mem
  rw [List.drop_append, short, Nat.sub_self, List.drop_eq_nil_of_le short.le] at mem
  simpa using (List.mem_filter.1 mem).2

end Mettapedia.Machines.VariableCells
