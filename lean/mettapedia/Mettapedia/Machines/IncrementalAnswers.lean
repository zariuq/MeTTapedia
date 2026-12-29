module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mathlib.Data.List.Perm.Basic

/-!
# Reusing a completed read and resuming a positive subscription

A parent reads a child's observed result. A child in turn reads a
source. Changing the source can change which questions the child asks
without changing the answer observed by the parent.

An append-only read also admits a different operation. A continuation
captured with its environment runs on only the new occurrences. The
one-read law preserves the entire ordered trace, even for an effectful
consumer. Two growing inputs need a partition of their product. The
partition preserves multiplicity, but moving a new row past an old one
needs a commutation law if order is observable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IncrementalAnswers

open ReadOnlyQuery

section Revalidate

variable {Source Key Data Row Out : Type*}

/-- Every key names its own adaptive producer. A row can itself be
an ordered sequence of substitutions with their remaining conditions. -/
def observed (child : Key → Program Source Data Row) (world : Source → Data)
    (key : Key) : Row :=
  (run world (child key)).answer

/-- A reader can combine untouched children and recomputed children.
Only the latter need a comparison of the complete observed value.
The parent retains even the order of its adaptive dependencies. -/
theorem revalidate (child : Key → Program Source Data Row)
    (parent : Program Key Row Out) (before after : Source → Data)
    (checked : ∀ r ∈ (run (observed child before) parent).reads,
      Agrees after (run before (child r.1)).reads ∨
      (run after (child r.1)).answer = r.2) :
    run (observed child after) parent = run (observed child before) parent := by
  apply run_eq_of_agrees
  intro r hr
  rcases checked r hr with old | fresh
  · have known := run_agrees (observed child before) parent r hr
    unfold observed at known ⊢
    rw [run_eq_of_agrees before after (child r.1) old]
    exact known
  · exact fresh

end Revalidate

section Delivery

variable {Fact Event State Key Data : Type*}

/-- The effect of entering a branch and its residual operation share
the same captured environment. A rejected input can emit no events. -/
structure Subscription (Fact Event : Type*) where
  initial : List Event
  resume : Fact → List Event

def stream (s : Subscription Fact Event) (facts : List Fact) : List Event :=
  s.initial ++ facts.flatMap s.resume

/-- A consumer can keep every event, select a minimum, publish a set
or perform a state transition in which operand order matters. -/
def deliver (op : State → Event → State) (s : Subscription Fact Event)
    (state : State) : List Fact → State
  | [] => state
  | x :: xs => deliver op s ((s.resume x).foldl op state) xs

theorem deliver_fold (op : State → Event → State) (s : Subscription Fact Event)
    (state : State) (facts : List Fact) :
    deliver op s state facts = (facts.flatMap s.resume).foldl op state := by
  induction facts generalizing state with
  | nil => rfl
  | cons x xs ih => rw [deliver, ih, List.flatMap_cons, List.foldl_append]

theorem extend (op : State → Event → State) (s : Subscription Fact Event)
    (state : State) (old more : List Fact) :
    deliver op s ((stream s old).foldl op state) more =
      (stream s (old ++ more)).foldl op state := by
  rw [deliver_fold]
  simp only [stream, List.flatMap_append, List.foldl_append]

/-- Append at the fact source does not certify reuse of a guard read
earlier in the branch. Validate the guard before reusing its closure. -/
theorem extend_adaptive (op : State → Event → State)
    (program : Program Key Data (Subscription Fact Event)) (before after : Key → Data)
    (valid : Agrees after (run before program).reads) (initial : State) (old more : List Fact) :
    deliver op (run before program).answer
        ((stream (run before program).answer old).foldl op initial) more =
      (stream (run after program).answer (old ++ more)).foldl op initial := by
  rw [run_eq_of_agrees before after program valid, extend]

theorem deliver_batches (op : State → Event → State) (s : Subscription Fact Event)
    (initial : State) (batches : List (List Fact)) :
    batches.foldl (deliver op s) initial = deliver op s initial batches.flatten := by
  induction batches generalizing initial with
  | nil => rfl
  | cons batch rest ih =>
    rw [List.foldl_cons, ih, List.flatten_cons, deliver_fold, deliver_fold, deliver_fold,
      List.flatMap_append, List.foldl_append]

end Delivery

section Join

variable {A B Event State : Type*}

/-- Each proof can emit zero, one or several events. -/
def combine (k : A → B → List Event) (left : List A) (right : List B) : List Event :=
  left.flatMap fun a => right.flatMap (k a)

/-- Old left-hand subscriptions receive the new right-hand inputs.
New left-hand inputs see the complete right-hand side. -/
def additions (k : A → B → List Event) (left dl : List A) (right dr : List B) :
    List Event :=
  combine k left dr ++ combine k dl (right ++ dr)

theorem group_rows (k : A → B → List Event) (left : List A) (right dr : List B) :
    (combine k left right ++ combine k left dr).Perm (combine k left (right ++ dr)) := by
  induction left with
  | nil => simp [combine]
  | cons a rest ih =>
    change ((right.flatMap (k a) ++ combine k rest right) ++
      (dr.flatMap (k a) ++ combine k rest dr)).Perm
        ((right ++ dr).flatMap (k a) ++ combine k rest (right ++ dr))
    rw [List.flatMap_append, List.append_assoc, List.append_assoc (right.flatMap (k a))]
    apply List.Perm.append_left
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans (by
      rw [List.append_assoc]
      exact List.Perm.append_left _ ih)

theorem partition (k : A → B → List Event) (left dl : List A) (right dr : List B) :
    (combine k left right ++ additions k left dl right dr).Perm
      (combine k (left ++ dl) (right ++ dr)) := by
  unfold additions
  rw [← List.append_assoc]
  unfold combine
  rw [List.flatMap_append]
  exact (group_rows k left right dr).append_right _

theorem join_fold (k : A → B → List Event) (left dl : List A) (right dr : List B)
    (op : State → Event → State) (state : State)
    (commute : ∀ a b s, op (op s a) b = op (op s b) a) :
    (additions k left dl right dr).foldl op ((combine k left right).foldl op state) =
      (combine k (left ++ dl) (right ++ dr)).foldl op state := by
  rw [← List.foldl_append]
  exact (partition k left dl right dr).foldl_eq' (fun a _ b _ => commute a b) state

end Join

namespace Controls

def select : Unit → Program Bool Bool Nat :=
  fun _ => .read false fun branch => if branch then .read true (fun b => .pure b.toNat) else .pure 0

def parent : Program Unit Nat Nat := .read () fun value => .pure (value + 1)

theorem changed_dependencies_same_observation :
    (run (fun b => !b) (select ())).reads ≠ (run (fun _ => false) (select ())).reads ∧
    run (observed select fun b => !b) parent = run (observed select fun _ => false) parent := by
  constructor
  · simp [select, run]
  · apply revalidate
    simp [parent, observed, select, run]

def record : Subscription Nat Nat := ⟨[0], fun x => [x]⟩

theorem empty_subscription_keeps_occurrences :
    deliver (fun a x => a ++ [x]) record (stream record []) [7,7] = [0,7,7] := by
  decide

theorem restarting_repeats_entry :
    stream record [] ++ stream record [7] ≠ stream record [7] := by decide

theorem deleting_a_row_needs_more_than_delivery :
    deliver (fun a x => a ++ [x]) record (stream record [1,2]) [] ≠ stream record [2] := by
  decide

def pairs (a b : Nat) := [(a,b)]

theorem join_order_can_change :
    combine pairs [1,2] [3] ++ additions pairs [1,2] [] [3] [4] ≠
      combine pairs [1,2] [3,4] := by decide

theorem applying_both_full_sides_counts_the_corner_twice :
    (combine pairs [1,2] [4] ++ combine pairs [2] [3,4]).length ≠
      (additions pairs [1] [2] [3] [4]).length := by decide

end Controls

end Mettapedia.Machines.IncrementalAnswers
