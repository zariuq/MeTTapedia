module

public import Mettapedia.Machines.ConstraintPropagation.OrderedAnswers

/-!
# Reading a selected value back into its own table

An input either supplies a value at a key or reads the value currently
selected at that key and supplies it again. A read before the first
contribution has no result. Each input has its own guard and its own
position. Positions survive even when a read is removed.

Exact feedback can be erased for all resolutions precisely for idempotent
operations. This concerns pure transitions. A callback that records its
arguments makes even an unchanged result observable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.IdempotentFeedback

open Classical Mettapedia.Machines.ConstraintPropagation.OrderedAnswers

noncomputable section

variable {W K P A : Type*}

abbrev Table (K P A : Type*) := K → Option (P × A)

inductive Input (K P A : Type*) where
  | offer (key : K) (position : P) (value : A)
  | read (key : K) (position : P)

def accept (join : A → A → A) (s : Table K P A) : Input K P A → Table K P A
  | .offer k p a => update (change join) s (k, p, a)
  | .read k p =>
    match s k with
    | none => s
    | some (_, a) => update (change join) s (k, p, a)

/-- Forget the reads without renumbering contributions or coalescing
any of the ordinary occurrences. -/
def sources : Rows W (Input K P A) → Rows W (K × P × A)
  | [] => []
  | (.offer k p a, g) :: xs => ((k, p, a), g) :: sources xs
  | (.read _ _, _) :: xs => sources xs

theorem read_unchanged {join : A → A → A} (idem : ∀ a, join a a = a)
    (s : Table K P A) (k : K) (p : P) :
    accept join s (.read k p) = s := by
  cases h : s k with
  | none => simp [accept, h]
  | some pair =>
    obtain ⟨q,a⟩ := pair
    funext j
    by_cases same : k = j
    · subst j
      simp [accept, h, update, change, idem]
    · simp [accept, h, update, same]

theorem read_iff (join : A → A → A) :
    (∀ s : Table Unit Nat A, accept join s (.read () 1) = s) ↔
    ∀ a, join a a = a := by
  constructor
  · intro unchanged
    apply (skip_equal_iff join 0 1).mp
    intro a
    have same := congrFun (unchanged (fun _ => some (0,a))) ()
    simpa [accept, update] using same
  · intro idem s
    exact read_unchanged idem s () 1

/-- All interleavings of ordinary contributions and direct feedback give
the same entire keyed state, starting from any already populated table. -/
theorem remove_reads {join : A → A → A} (idem : ∀ a, join a a = a)
    (w : W) (xs : Rows W (Input K P A)) (s : Table K P A) :
    (resolve w xs).foldl (accept join) s =
    (resolve w (sources xs)).foldl (update (change join)) s := by
  induction xs generalizing s with
  | nil => simp [sources]
  | cons x xs ih =>
    obtain ⟨action, guard⟩ := x
    cases action with
    | offer k p a =>
      simp only [sources, resolve_cons]
      by_cases live : w ∈ guard
      · simp only [ite_eq_left live, List.foldl_cons, accept, ih]
      · simp [live, ih]
    | read k p =>
      rw [resolve_cons]
      by_cases live : w ∈ guard
      · rw [ite_eq_left live, List.foldl_cons, read_unchanged idem, ih, sources]
      · simp [live, sources, ih]

/-- Selection on the guarded source rows alone gives the same answer
in the same traversal order as resolving first and keeping every read. -/
theorem publish_without_reads {join : A → A → A} (idem : ∀ a, join a a = a)
    (w : W) (xs : Rows W (Input K P A)) (positions : List (K × P)) :
    resolve w (publish (change join) (sources xs) positions) =
      positions.flatMap fun i => atPosition i.1 i.2
        ((resolve w xs).foldl (accept join) (fun _ => none) i.1) := by
  rw [ordered_table, remove_reads idem]

theorem minimum (w : W) (xs : Rows W (Input K P Int)) (s : Table K P Int) :
    (resolve w xs).foldl (accept min) s =
    (resolve w (sources xs)).foldl (update (change min)) s :=
  remove_reads (fun a => min_self a) w xs s

theorem maximum (w : W) (xs : Rows W (Input K P Int)) (s : Table K P Int) :
    (resolve w xs).foldl (accept max) s =
    (resolve w (sources xs)).foldl (update (change max)) s :=
  remove_reads (fun a => max_self a) w xs s

theorem first (w : W) (xs : Rows W (Input K P A)) (s : Table K P A) :
    (resolve w xs).foldl (accept (fun a _ => a)) s =
    (resolve w (sources xs)).foldl (update (change (fun a _ => a))) s :=
  remove_reads (fun _ => rfl) w xs s

theorem lastValue (w : W) (xs : Rows W (Input K P A)) (s : Table K P A) :
    (resolve w xs).foldl (accept (fun _ b => b)) s =
    (resolve w (sources xs)).foldl (update (change (fun _ b => b))) s :=
  remove_reads (fun _ => rfl) w xs s

theorem addition_counts_again :
    accept Nat.add (fun _ : Unit => some (0,4)) (.read () 1) () = some (1,8) := by
  simp [accept, update, change]

theorem changed_key_matters :
    let s : Table Bool Nat Nat := fun k => if k then some (0,4) else none
    accept min s (.offer false 1 4) false ≠ s false := by
  simp [accept, update, change]

def recorded (op : A → A → A) (s : A × List (A × A)) (b : A) :=
  (op s.1 b, s.2 ++ [(s.1,b)])

theorem effects_remain (a : Nat) :
    (recorded min (a,[]) a).1 = a ∧ recorded min (a,[]) a ≠ (a,[]) := by
  simp [recorded]

end

end Mettapedia.Machines.ConstraintPropagation.IdempotentFeedback
