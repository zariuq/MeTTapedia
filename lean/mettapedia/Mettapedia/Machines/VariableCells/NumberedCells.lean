module

public import Mettapedia.Machines.VariableCells.OneBranch
public import Mettapedia.Machines.CellHeapReportedExecution

/-!
# For numbered variables this is the heap of cells with a trail

`CellHeapTrail` has a machine whose cells are numbered in the order in which they were made. Each choice has
the interval of the log that belongs to it. If the variables of a branch are numbered by age, then the
branch, read as such a heap (`Branch.asHeap`), does the same, operation by operation: making a variable
is `allocate`, a binding is `write`, leaving an alternative is `push`, going back is `backtrackTo 0`, and a
cut with the log tidied afterwards is `cut` (`make_is_allocate` to `cut_is_cut`). The numbering is kept
as long as each new variable gets the next number (`Numbered.step`).

So for a branch that hands out nothing, what is proved for that machine holds here too: references
between cells with chains that are shortened, and the collection of cells that nobody reads. Its theorem
for whole runs is `CellHeapReportedExecution.run_simulates`. From the empty heap it says that every run
reports what a machine with one environment for every choice reports (`numbered_cells_report_the_same`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Machines.OrderedCellHeap (Heap)
open Mettapedia.Machines.CellHeapTrail (ChoicePoint Undo trail trail_cons)
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)

variable {T : Type*} {S : Type*}

/-- What the heap of numbered cells has for a content. -/
def Cell.inHeap : Cell T → OrderedCellHeap.Cell T
  | .free | .moved => .free
  | .bound t => .value t

/-- Records of the log, as the heap has them. -/
def inHeap (records : List ((_ : ℕ) × Cell T)) : Undo T := records.map fun r => (r.1, r.2.inHeap)

/-- The choices of the heap: how many variables there were, and the records from the mark of the
alternative to that of the next newer one. -/
def intervals : List (Alternative ℕ S) → List ((_ : ℕ) × Cell T) → List (ChoicePoint T)
  | [], _ => []
  | a :: older, log => ⟨a.known.length, inHeap (log.drop a.mark)⟩ :: intervals older (log.take a.mark)

/-- A branch whose variables are numbers, read as a heap of cells. -/
def Branch.asHeap (b : Branch ℕ T S) : CellHeapTrail.Machine T :=
  ⟨⟨b.known.length, fun n => (b.cells.store n).inHeap⟩, intervals b.left b.cells.log⟩

/-- The variables of a branch and of its alternatives are numbered in the order in which they were
made. -/
structure Numbered (b : Branch ℕ T S) : Prop where
  now : ∀ x, x ∈ b.known ↔ x < b.known.length
  left : ∀ a ∈ b.left, ∀ x, x ∈ a.known ↔ x < a.known.length
  fits : ∀ a ∈ b.left, a.mark ≤ b.cells.log.length ∧ a.known.length ≤ b.known.length
  stacked : b.left.Pairwise fun newer older =>
    older.mark ≤ newer.mark ∧ older.known.length ≤ newer.known.length

/-- The numbering starts with no variable, and every operation keeps it if a new variable gets the next
number. -/
theorem Numbered.begin (v : S) : Numbered ({shared := v} : Branch ℕ T S) :=
  ⟨by simp, nofun, nofun, .nil⟩

theorem Numbered.step {store : Versions ℕ T S} {vars : T → List ℕ} {b : Branch ℕ T S}
    (numbered : Numbered b) (cells : InCells store b) {op : Op ℕ T} (stays : op.escapes = false)
    (next : ∀ x, op = .make x → x = b.known.length) : Numbered (b.step store vars op).1 := by
  obtain ⟨now, ages, fits, stacked⟩ := numbered
  cases op with
  | make x =>
    obtain rfl := next x rfl
    have new : b.known.length ∉ b.known := fun mem => Nat.lt_irrefl _ ((now _).1 mem)
    simp only [Branch.step, new, ite_false]
    refine ⟨fun x => ?_, ages, fun a mem => ⟨(fits a mem).1, (fits a mem).2.trans (Nat.le_succ _)⟩, stacked⟩
    simp only [List.mem_cons, now, List.length_cons]
    omega
  | bind x t =>
    simp only [Branch.step]
    split
    · rw [cells.bind_eq]
      refine ⟨now, ages, fun a mem => ⟨(fits a mem).1.trans ?_, (fits a mem).2⟩, stacked⟩
      unfold Branch.write
      split <;> simp [MarkedUndoLog.Logged.write, ObservedUndoLog.replace]
    · exact ⟨now, ages, fits, stacked⟩
  | read x => exact ⟨now, ages, fits, stacked⟩
  | leave =>
    exact ⟨now, List.forall_mem_cons.2 ⟨now, ages⟩,
      List.forall_mem_cons.2 ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, fits⟩,
      List.pairwise_cons.2 ⟨fits, stacked⟩⟩
  | back =>
    simp only [Branch.step, Branch.back]
    split
    · exact ⟨now, ages, fits, stacked⟩
    · next a older left =>
      rw [left] at ages fits stacked
      obtain ⟨here, further⟩ := List.pairwise_cons.1 stacked
      have short := (fits a List.mem_cons_self).1
      exact ⟨ages a List.mem_cons_self, fun a' mem => ages a' (List.mem_cons_of_mem _ mem),
        fun a' mem => ⟨by simpa [MarkedUndoLog.Logged.rollback, short] using (here a' mem).1,
          (here a' mem).2⟩, further⟩
  | cut n =>
    exact ⟨now, fun a mem => ages a (List.mem_of_mem_drop mem), fun a mem => fits a (List.mem_of_mem_drop mem),
      stacked.drop⟩
  | escape t => simp [Op.escapes] at stays
  | copy t => exact ⟨now, ages, fits, stacked⟩
  | detach n =>
    simp only [Branch.step]
    split
    · exact ⟨now, ages, fits, stacked⟩
    · exact ⟨now, fun a mem => ages a (List.mem_of_mem_eraseIdx mem),
        fun a mem => fits a (List.mem_of_mem_eraseIdx mem), stacked.sublist (List.eraseIdx_sublist ..)⟩
  | tidy =>
    simp only [Branch.step, Branch.tidy]
    split
    · next none => exact ⟨now, by rw [none]; nofun, by rw [none]; nofun, by rw [none]; exact .nil⟩
    · next a older left =>
      refine ⟨now, ages, fun a' mem => ⟨?_, (fits a' mem).2⟩, stacked⟩
      have short := (fits a (left ▸ List.mem_cons_self)).1
      have le : a'.mark ≤ a.mark := by
        rw [left] at mem stacked
        rcases List.mem_cons.1 mem with rfl | later
        · exact Nat.le_refl _
        · exact ((List.pairwise_cons.1 stacked).1 a' later).1
      simp only [List.length_append, List.length_take, Nat.min_eq_left short]
      omega

private theorem inHeap_update (store : ℕ → Cell T) (x : ℕ) (c : Cell T) :
    (fun n => (Function.update store x c n).inHeap) =
      MarkedUndoLog.restore (x, c.inHeap) fun n => (store n).inHeap := by
  funext n
  by_cases same : n = x
  · subst same; simp [MarkedUndoLog.restore]
  · simp [MarkedUndoLog.restore, same]

/-- Making the next variable is allocating a cell. -/
theorem make_is_allocate (b : Branch ℕ T S) :
    Branch.asHeap {b with
        known := b.known.length :: b.known
        cells := ObservedUndoLog.replace b.cells b.known.length .free} = b.asHeap.allocate := by
  have cells := inHeap_update b.cells.store b.known.length .free
  simp only [Branch.asHeap, CellHeapTrail.Machine.allocate, Heap.allocate, ObservedUndoLog.replace,
    List.length_cons, cells]
  rfl

private theorem intervals_append {left : List (Alternative ℕ S)} {log : List ((_ : ℕ) × Cell T)}
    (fits : ∀ a ∈ left.head?, a.mark ≤ log.length) (r : (_ : ℕ) × Cell T) :
    intervals left (log ++ [r]) = match intervals left log with
      | [] => []
      | choice :: older => {choice with undo := choice.undo ++ inHeap [r]} :: older := by
  cases left with
  | nil => rfl
  | cons a rest =>
    have le := fits a rfl
    simp [intervals, List.drop_append_of_le_length le, List.take_append_of_le_length le, inHeap]

/-- A change of a cell is the write of the heap, with the same condition for a record. -/
theorem write_is_write {b : Branch ℕ T S} (numbered : Numbered b) {x : ℕ} (known : x ∈ b.known)
    (c : Cell T) : (b.write x c).asHeap = b.asHeap.write x c.inHeap := by
  have below := (numbered.now x).1 known
  have read : b.asHeap.heap.read x = some (b.cells.store x).inHeap := ite_eq_left below
  simp only [CellHeapTrail.Machine.write, read]
  have fits := numbered.fits
  have ages := numbered.left
  cases left : b.left with
  | nil =>
    have older : b.older x = false := by simp [Branch.older, left]
    simp [Branch.asHeap, Branch.write, older, left, ObservedUndoLog.replace, inHeap_update, Heap.write,
      intervals]
  | cons a rest =>
    rw [left] at fits ages
    have le := (fits a List.mem_cons_self).1
    have age := ages a List.mem_cons_self x
    cases older : b.older x with
    | true =>
      have mark : x < a.known.length := age.1 (by simpa [Branch.older, left] using older)
      have more := intervals_append (left := a :: rest) (log := b.cells.log)
        (by simpa using le) ⟨x, b.cells.store x⟩
      simp only [Branch.asHeap, Branch.write, older, ite_true, MarkedUndoLog.Logged.write, left, more,
        inHeap_update, Heap.write]
      simp [intervals, ChoicePoint.record, mark, inHeap]
    | false =>
      have mark : ¬ x < a.known.length := fun lt => by simp [Branch.older, left, age.2 lt] at older
      simp [Branch.asHeap, Branch.write, older, left, ObservedUndoLog.replace, inHeap_update, Heap.write,
        intervals, ChoicePoint.record, mark]

/-- Leaving an alternative is pushing a choice. -/
theorem leave_is_push (b : Branch ℕ T S) :
    Branch.asHeap {b with left := ⟨b.cells.log.length, b.known, b.shared⟩ :: b.left} = b.asHeap.push := by
  simp [Branch.asHeap, CellHeapTrail.Machine.push, intervals, inHeap]

private theorem rollback_inHeap (records : List ((_ : ℕ) × Cell T)) (store : ℕ → Cell T) :
    (fun n => (records.foldr restore store n).inHeap) =
      MarkedUndoLog.rollback (inHeap records) fun n => (store n).inHeap := by
  induction records with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.foldr_cons, restore, inHeap_update, ih]
    rfl

/-- Going back is backtracking to the newest choice. -/
theorem back_is_backtrack {b : Branch ℕ T S} (numbered : Numbered b) {a : Alternative ℕ S}
    {older : List (Alternative ℕ S)} (left : b.left = a :: older) :
    b.asHeap.backtrackTo 0 = some b.back.asHeap := by
  have fits := numbered.fits a (left ▸ List.mem_cons_self)
  simp only [CellHeapTrail.Machine.backtrackTo, Branch.asHeap, Branch.back, left, intervals,
    List.getElem?_cons_zero, Option.map_some, MarkedUndoLog.Logged.rollback, rollback_inHeap]
  simp [CellHeapTrail.restore, Heap.rewind, Nat.min_eq_left fits.2]

private theorem trail_intervals : ∀ (left : List (Alternative ℕ S)) (log : List ((_ : ℕ) × Cell T)) (n : ℕ)
    (a : Alternative ℕ S) (older : List (Alternative ℕ S)), left.drop n = a :: older →
    (∀ a ∈ left, a.mark ≤ log.length) → left.Pairwise (fun newer older =>
      older.mark ≤ newer.mark ∧ older.known.length ≤ newer.known.length) →
    ∃ rest, (intervals left log).drop n = ⟨a.known.length, rest⟩ :: intervals older (log.take a.mark) ∧
      rest ++ trail ((intervals left log).take n) = inHeap (log.drop a.mark) := by
  intro left
  induction left with
  | nil => intro log n a older dropped; simp at dropped
  | cons first tail ih =>
    intro log n a older dropped fits stacked
    cases n with
    | zero =>
      rw [List.drop_zero] at dropped
      obtain ⟨rfl, rfl⟩ := List.cons.inj dropped
      exact ⟨_, rfl, by simp [trail]⟩
    | succ n =>
      obtain ⟨here, further⟩ := List.pairwise_cons.1 stacked
      have short := fits first List.mem_cons_self
      have mem : a ∈ tail := List.mem_of_mem_drop (dropped ▸ List.mem_cons_self : a ∈ tail.drop n)
      have le := (here a mem).1
      obtain ⟨rest, found, whole⟩ := ih (log.take first.mark) n a older dropped
        (fun a' mem' => by simpa [short] using (here a' mem').1) further
      refine ⟨rest, ?_, ?_⟩
      · simp only [intervals, List.drop_succ_cons, found, List.take_take, Nat.min_eq_left le]
      · simp only [intervals, List.take_succ_cons, trail_cons, ← List.append_assoc, whole]
        have split : log.drop a.mark = (log.take first.mark).drop a.mark ++ log.drop first.mark := by
          conv_lhs => rw [← List.take_append_drop first.mark log]
          rw [List.drop_append_of_le_length (by simpa [short] using le)]
        rw [split]
        simp [inHeap]

/-- **A cut with the log tidied afterwards is the cut of the heap.** -/
theorem cut_is_cut {b : Branch ℕ T S} (numbered : Numbered b) (n : ℕ) :
    (Branch.tidy {b with left := b.left.drop n}).asHeap = b.asHeap.cut n := by
  cases dropped : b.left.drop n with
  | nil =>
    have none : (intervals b.left b.cells.log).drop n = [] := by
      have len : ∀ (left : List (Alternative ℕ S)) (log : List ((_ : ℕ) × Cell T)),
          (intervals left log).length = left.length := by
        intro left
        induction left with
        | nil => exact fun _ => rfl
        | cons a rest ih => intro log; simp [intervals, ih]
      rw [List.drop_eq_nil_iff, len]
      exact List.drop_eq_nil_iff.1 dropped
    simp [Branch.tidy, Branch.asHeap, CellHeapTrail.Machine.cut, none, intervals]
  | cons a older =>
    have mem : a ∈ b.left := List.mem_of_mem_drop (dropped ▸ List.mem_cons_self : a ∈ b.left.drop n)
    have fits := (numbered.fits a mem).1
    have age := numbered.left a mem
    obtain ⟨rest, found, whole⟩ := trail_intervals b.left b.cells.log n a older dropped
      (fun a mem => (numbered.fits a mem).1) numbered.stacked
    have short : (b.cells.log.take a.mark).length = a.mark := by simp [fits]
    simp only [Branch.tidy, Branch.asHeap, CellHeapTrail.Machine.cut, found, ChoicePoint.absorb, whole,
      intervals]
    rw [List.drop_append, List.take_append, short, Nat.sub_self, List.take_zero,
      List.drop_eq_nil_of_le short.le, List.take_of_length_le short.le, List.append_nil, List.nil_append]
    simp only [MarkedUndoLog.retainLive, inHeap, List.filter_map, List.drop_zero]
    congr 3
    refine congrArg (List.map _) (List.filter_congr fun r _ => ?_)
    simp [age r.1]

/-- **The first part for cells that can refer to each other**, from the empty heap: whatever is
allocated, bound, joined, shortened, chosen, cut and undone, every question gets the answer that it gets
from a machine that keeps one environment for every choice. -/
theorem numbered_cells_report_the_same {Term : Type}
    (commands : List (CellHeapReportedExecution.Command Term)) :
    (CellHeapReportedExecution.run CellHeapReportedExecution.heapStep ⟨Heap.empty, []⟩ commands).map
        Prod.snd =
      (CellHeapReportedExecution.run CellHeapReportedExecution.mapStep ⟨[], []⟩ commands).map Prod.snd := by
  have oriented : OrderedCellHeap.Backwards (Heap.empty (Term := Term)) := fun _ _ edge => by cases edge
  refine CellHeapReportedExecution.traces_identical (machine := ⟨Heap.empty, []⟩) (state := ⟨[], []⟩)
    ⟨⟨oriented, CellHeapEnvironment.snapshot_represents oriented⟩, rfl, ?_, ?_, ?_⟩ commands
  · exact List.Pairwise.nil
  · intro _ present
    cases present
  · intro depth
    exact .none

end Mettapedia.Machines.VariableCells
