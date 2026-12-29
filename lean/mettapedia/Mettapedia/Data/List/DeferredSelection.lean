module

public import Mettapedia.Data.List.OrderedOccurrenceCursor

/-!
# Selection by position in a queue of deferred reads

A read retains a snapshot and a pure test. A segment exposes one ready
occurrence and a bounded part of the unread suffix. A position counts
successful matches, including equal values at distinct occurrences.

The eager observation is the list of every match at capture time. The
deferred operations scan only as far as a requested cut. No result here
assumes that testing a row can perform effects or read a changing store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Data.List.DeferredSelection

open OrderedOccurrenceCursor

universe u
variable {α : Type u}

structure Window (α : Type u) where
  accept : Occurrence α → Bool
  rows : OrderedSpace α
  limit : Nat

namespace Window

def view (w : Window α) : OrderedSpace α := (w.rows.filter w.accept).take w.limit

def start (p : Occurrence α → Bool) (xs : OrderedSpace α) : Window α := ⟨p, xs, xs.length⟩

theorem start_view (p : Occurrence α → Bool) (xs : OrderedSpace α) :
    (start p xs).view = (Cursor.capture p xs).drain := by
  simp only [view, start, Cursor.drain_capture_exact]
  exact List.take_of_length_le (List.length_filter_le ..)

def count (w : Window α) := min w.limit (w.rows.countP w.accept)

theorem count_exact (w : Window α) : w.count = w.view.length := by
  simp [count, view, List.countP_eq_length_filter]

def clip (w : Window α) (n : Nat) := {w with limit := min n w.limit}

theorem clip_view (w : Window α) (n : Nat) : (w.clip n).view = w.view.take n := by
  simp [clip, view, List.take_take]

def scan (p : Occurrence α → Bool) :
    OrderedSpace α → Nat → Option (Occurrence α × Window α)
  | [], _ => none
  | _ :: _, 0 => none
  | x :: xs, n+1 => if p x then some (x, ⟨p, xs, n⟩) else scan p xs (n+1)

def pull (w : Window α) := scan w.accept w.rows w.limit

theorem pull_view (w : Window α) :
    w.view = match w.pull with
      | none => []
      | some (x, rest) => x :: rest.view := by
  rcases w with ⟨p, rows, limit⟩
  induction rows with
  | nil => simp [view, pull, scan]
  | cons x xs ih =>
    cases limit with
    | zero => simp [view, pull, scan]
    | succ n =>
      cases keep : p x with
      | true => simp [view, pull, scan, keep]
      | false => simpa [view, pull, scan, keep] using ih

def skip (w : Window α) : Nat → Window α
  | 0 => w
  | i+1 => match w.pull with
    | none => w
    | some (_, tail) => skip tail i

theorem skip_view (w : Window α) (i : Nat) : (w.skip i).view = w.view.drop i := by
  induction i generalizing w with
  | zero => simp [skip]
  | succ i ih =>
    have h := w.pull_view
    cases e : w.pull with
    | none => simp [e] at h; simp [skip, e, h]
    | some pair =>
      rcases pair with ⟨x, rest⟩
      simp [e] at h
      simp [skip, e, h, ih]

theorem cut (w : Window α) (i : Nat) (inside : i < w.view.length) :
    ∃ tail, (w.skip i).pull = some (w.view[i], tail) ∧
      (w.clip i).view ++ tail.view = w.view.eraseIdx i := by
  have split := (w.skip i).pull_view
  rw [skip_view, List.drop_eq_getElem_cons inside] at split
  cases h : (w.skip i).pull with
  | none => simp only [h, List.cons_ne_nil] at split
  | some pair =>
    rcases pair with ⟨x, tail⟩
    simp only [h, List.cons.injEq] at split
    refine ⟨tail, by rw [split.1], ?_⟩
    rw [clip_view, ← split.2, List.eraseIdx_eq_take_drop_succ]

end Window

structure Segment (α : Type u) where
  current : Occurrence α
  rest : Window α

abbrev Queue (α : Type u) := List (Segment α)

def expose (q : Queue α) : OrderedSpace α := q.flatMap fun b => b.current :: b.rest.view

def refill (w : Window α) : Queue α :=
  match w.pull with
  | none => []
  | some (x, rest) => [⟨x, rest⟩]

theorem expose_refill (w : Window α) : expose (refill w) = w.view := by
  conv => rhs; rw [w.pull_view]
  unfold refill
  split <;> simp [expose]

theorem refill_length (w : Window α) : (refill w).length ≤ 1 := by
  unfold refill
  split <;> simp

@[simp] theorem expose_cons (b : Segment α) (q : Queue α) :
    expose (b :: q) = b.current :: (b.rest.view ++ expose q) := by
  simp [expose]

@[simp] theorem expose_append (q r : Queue α) : expose (q ++ r) = expose q ++ expose r := by
  simp [expose]

/-- A position in the eager queue names one occurrence. In particular
a second occurrence with the same value still has its own position. -/
def remove (i : Nat) (xs : OrderedSpace α) : Option (Occurrence α × OrderedSpace α) :=
  xs[i]?.map fun x => (x, xs.eraseIdx i)

/-- To find a position in the tail of a segment, clip the prefix and
start a second cursor after the chosen match. Rejected rows between
two matches never occupy a position. -/
def select : Nat → Queue α → Option (Occurrence α × Queue α)
  | _, [] => none
  | 0, b :: q => some (b.current, refill b.rest ++ q)
  | i + 1, b :: q =>
    if i < b.rest.count then do
      let (x, after) ← (b.rest.skip i).pull
      return (x, ⟨b.current, b.rest.clip i⟩ :: (refill after ++ q))
    else
      (select (i - b.rest.count) q).map fun (x, tail) => (x, b :: tail)

def observe (result : Occurrence α × Queue α) := (result.1, expose result.2)

/-- A selection can inspect positions without running the bodies of skipped
matches. The complete residual has the original order with just that
occurrence removed. An out-of-range request fails on both sides. -/
theorem select_exact (i : Nat) (q : Queue α) :
    (select i q).map observe = remove i (expose q) := by
  induction q generalizing i with
  | nil => simp [select, remove, expose]
  | cons b q ih =>
    cases i with
    | zero => simp [select, observe, remove, expose_refill]
    | succ i =>
      rw [select, Window.count_exact, expose_cons]
      split
      · next h =>
        obtain ⟨tail, picked, rest⟩ := b.rest.cut i h
        rw [picked]
        change some (b.rest.view[i], expose (⟨b.current, b.rest.clip i⟩ :: (refill tail ++ q))) = _
        simp [remove, List.getElem?_append_left h, List.getElem?_eq_getElem h,
          List.eraseIdx_append_of_lt_length h, expose_refill, ← List.append_assoc, rest]
      · next outside =>
        have le := Nat.le_of_not_gt outside
        specialize ih (i - b.rest.view.length)
        rw [remove, List.getElem?_cons_succ, List.getElem?_append_right le,
          List.eraseIdx_cons_succ, List.eraseIdx_append_of_length_le le]
        have tail := congrArg (Option.map fun r => (r.1, b.current :: (b.rest.view ++ r.2))) ih
        simpa [remove, observe, Function.comp_def] using tail

/-- At most one extra segment is left after removing an arbitrary
occurrence. The bound is independent of the number of skipped rows. -/
theorem select_size (i : Nat) (q : Queue α) {x rest}
    (picked : select i q = some (x, rest)) : rest.length ≤ q.length + 1 := by
  induction q generalizing i rest with
  | nil => simp [select] at picked
  | cons b q ih =>
    cases i with
    | zero =>
      simp only [select, Option.some.injEq, Prod.mk.injEq] at picked
      rw [← picked.2, List.length_append, List.length_cons]
      have := refill_length b.rest
      omega
    | succ i =>
      rw [select] at picked
      split at picked
      · cases h : (b.rest.skip i).pull with
        | none => simp [h] at picked
        | some pair =>
          rcases pair with ⟨y, tail⟩
          simp [h] at picked
          rw [← picked.2, List.length_cons, List.length_append, List.length_cons]
          have := refill_length tail
          omega
      · cases h : select (i - b.rest.count) q with
        | none => simp [h] at picked
        | some pair =>
          rcases pair with ⟨y, tail⟩
          simp [h] at picked
          obtain ⟨rfl, rfl⟩ := picked
          specialize ih _ h
          rw [List.length_cons, List.length_cons]
          omega

/-- A captured read contributes at most one ready segment, however many
matches there are. The remaining occurrences stay in the window. -/
theorem capture_exact (p : Occurrence α → Bool) (xs : OrderedSpace α) :
    expose (refill (Window.start p xs)) = (Cursor.capture p xs).drain ∧
    (refill (Window.start p xs)).length ≤ 1 :=
  ⟨(expose_refill _).trans (Window.start_view p xs), refill_length _⟩

def single (x : Occurrence α) : Segment α := ⟨x, ⟨fun _ => false, [], 0⟩⟩

def promote (i : Nat) (q : Queue α) : Queue α :=
  match select i q with
  | none => q
  | some (x, rest) => single x :: rest

def move (i : Nat) (xs : OrderedSpace α) : OrderedSpace α :=
  match remove i xs with
  | none => xs
  | some (x, rest) => x :: rest

theorem promote_exact (i : Nat) (q : Queue α) :
    expose (promote i q) = move i (expose q) := by
  unfold promote move
  rw [← select_exact]
  cases select i q <;> simp [single, Window.view, observe]

/-- Focusing an interior occurrence creates at most the focus and one
following segment. This bound concerns resident segments, not scan time. -/
theorem promote_size (i : Nat) (q : Queue α) :
    (promote i q).length ≤ q.length + 2 := by
  unfold promote
  cases h : select i q with
  | none => simp
  | some result =>
    obtain ⟨x, rest⟩ := result
    exact Nat.succ_le_succ (select_size i q h)

inductive Command where
  | focus (index : Nat)
  | dispatch (fifo : Bool)

variable {World : Type*} (execute : World → Occurrence α → World × Window α)

/-- The body may change the world and generate a new read. No pending
read consults that changed world. Only a dispatch invokes the body. -/
def visit (state : World × Queue α) : Command → World × Queue α
  | .focus i => (state.1, promote i state.2)
  | .dispatch fifo =>
    match select 0 state.2 with
    | none => state
    | some (x, rest) =>
      let (updated, children) := execute state.1 x
      (updated, if fifo then rest ++ refill children else refill children ++ rest)

def eager (state : World × OrderedSpace α) : Command → World × OrderedSpace α
  | .focus i => (state.1, move i state.2)
  | .dispatch fifo =>
    match state.2 with
    | [] => state
    | x :: rest =>
      let (updated, children) := execute state.1 x
      (updated, if fifo then rest ++ children.view else children.view ++ rest)

def inspect (state : World × Queue α) := (state.1, expose state.2)

theorem visit_exact (state : World × Queue α) (cmd : Command) :
    inspect (visit execute state cmd) = eager execute (inspect state) cmd := by
  obtain ⟨world, q⟩ := state
  cases cmd with
  | focus i => simp [inspect, visit, eager, promote_exact]
  | dispatch fifo =>
    cases q with
    | nil => rfl
    | cons b q =>
      cases fifo <;> simp [inspect, visit, select, eager, expose_refill]

/-- One command tape can alternate arbitrary selections, FIFO visits and
depth-first visits. At any cut, both the world and the complete ordered
queue agree with the eager execution. The next tape can therefore depend
on everything the client just inspected. -/
theorem run_exact (cmds : List Command) (state : World × Queue α) :
    inspect (cmds.foldl (visit execute) state) =
      cmds.foldl (eager execute) (inspect state) := by
  induction cmds generalizing state with
  | nil => rfl
  | cons cmd rest ih => rw [List.foldl_cons, List.foldl_cons, ih, visit_exact]

namespace Controls

open Canaries

def isSeven (row : Occurrence Nat) := row.value == 7

def input := Window.start isSeven [firstSeven, nine, secondSeven]

/-- Physical index 1 is rejected. Logical index 1 selects the other
seven and must not drop its equal-valued sibling. -/
theorem second_match :
    expose (promote 1 (refill input)) = [secondSeven, firstSeven] ∧
    expose (promote 2 (refill input)) = [firstSeven, secondSeven] ∧
    firstSeven.value = secondSeven.value ∧ firstSeven.identity ≠ secondSeven.identity := by
  decide

def runBody (history : List Nat) (x : Occurrence Nat) :=
  (x.identity :: history, Window.start acceptAll [nine])

/-- Moving a ticket has no effect on the history. The same dispatch
in the two disciplines agrees on the body but differs on the next visit. -/
theorem lanes :
    let q := refill input
    inspect (visit runBody ([], q) (.focus 1)) = ([], [secondSeven, firstSeven]) ∧
    inspect (visit runBody ([], q) (.dispatch true)) =
      ([firstSeven.identity], [secondSeven, nine]) ∧
    inspect (visit runBody ([], q) (.dispatch false)) =
      ([firstSeven.identity], [nine, secondSeven]) := by
  decide

end Controls

#print axioms Window.cut
#print axioms capture_exact
#print axioms select_exact
#print axioms promote_size
#print axioms visit_exact
#print axioms run_exact
#print axioms Controls.second_match
#print axioms Controls.lanes

end Mettapedia.Data.List.DeferredSelection
