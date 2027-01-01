module

public import Mettapedia.Languages.MeTTa.Bridges.SplitMeasure

/-!
# Certifying an observation of recursive producers

The producer may skip a position, repeat it or change the contents
of its pieces. Its clauses build actual lists. A separate calculation
on the clauses checks that every output conserves the total length.
A receiving algebra then computes a measurement on each pair.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Bridges.MeasuredRows

open Mettapedia.Algebra.NaturalPolynomialLinearity
open Mettapedia.Machines.Cursor
open LetMemoization LetRowInvariant SplitMeasure

variable {α β V : Type}

abbrev Row (α : Type) := List α × List α

def add (a b : Line) : Line :=
  ⟨a.bias + b.bias, a.first + b.first, a.second + b.second⟩

private theorem eval_add (a b : Line) (l r : Nat) :
    (add a b).eval l r = a.eval l r + b.eval l r := by
  simp only [add, Line.eval, Nat.add_mul]
  omega

/-- A clause may refer to either piece, to the actual tail of the input,
or to the element removed in this step. -/
inductive Piece where
  | nil | left | right | tail
  | cons (t : Piece)
  | join (a b : Piece)

def Piece.read (x : α) (xs : List α) (p : Row α) : Piece → List α
  | .nil => []
  | .left => p.1
  | .right => p.2
  | .tail => xs
  | .cons t => x :: t.read x xs p
  | .join a b => a.read x xs p ++ b.read x xs p

def Piece.line : Piece → Line
  | .nil => ⟨0, 0, 0⟩
  | .left => ⟨0, 1, 0⟩
  | .right => ⟨0, 0, 1⟩
  | .tail => ⟨0, 1, 1⟩
  | .cons t => add t.line ⟨1, 0, 0⟩
  | .join a b => add a.line b.line

theorem Piece.length_read (t : Piece) (x : α) (xs : List α) (p : Row α)
    (h : p.1.length + p.2.length = xs.length) :
    (t.read x xs p).length = t.line.eval p.1.length p.2.length := by
  induction t with
  | nil | left | right | tail => simp [read, line, Line.eval, h]
  | cons t ih => rw [read, line, eval_add, List.length_cons, ih]; simp [Line.eval]
  | join a b ia ib => rw [read, line, eval_add, List.length_append, ia, ib]

structure Clause where
  recurse : Bool
  left : Piece
  right : Piece

def Clause.run (x : α) (xs : List α) (children : List (Row α)) (c : Clause) :
    List (Row α) :=
  let inputs := if c.recurse then children else [(xs, [])]
  inputs.map fun p => (c.left.read x xs p, c.right.read x xs p)

/-- A direct clause has an empty second input. A recursive clause has
to allow both lengths to vary. -/
def Clause.check (c : Clause) : Bool :=
  let f := add c.left.line c.right.line
  decide (f.bias = 1 ∧ f.first = 1 ∧ (c.recurse = true → f.second = 1))

structure Producer where
  bases : Nat
  clauses : List Clause

def Producer.rows (q : Producer) : List α → List (Row α)
  | [] => List.replicate q.bases ([], [])
  | x :: xs => q.clauses.flatMap (Clause.run x xs (q.rows xs))

def Producer.check (q : Producer) := q.clauses.all Clause.check

theorem Producer.conserves {q : Producer} (ok : q.check = true)
    (xs : List α) (p : Row α) (seen : p ∈ q.rows xs) :
    p.1.length + p.2.length = xs.length := by
  induction xs generalizing p with
  | nil =>
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp seen
    simp
  | cons x xs ih =>
    obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp seen
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    have checks := List.all_eq_true.mp ok c hc
    simp only [Clause.check, decide_eq_true_eq] at checks
    have smaller : b.1.length + b.2.length = xs.length := by
      split at hb
      · exact ih b hb
      · simp only [List.mem_singleton] at hb
        simp [hb]
    change (c.left.read x xs b).length + (c.right.read x xs b).length = _
    rw [Piece.length_read _ _ _ _ smaller, Piece.length_read _ _ _ _ smaller,
      ← eval_add, List.length_cons, Line.eval, checks.1, checks.2.1, Nat.one_mul]
    split at hb
    · next h => rw [checks.2.2 h, Nat.one_mul]; omega
    · simp only [List.mem_singleton] at hb
      simp [hb, Nat.add_comm]

/-- Words retain which piece is used at each occurrence. Only a
measurement may forget their order. -/
inductive Measure where
  | constant (n : Nat)
  | width (word : List Bool)
  | sum (a b : Measure)

def Measure.line : Measure → Line
  | .constant n => ⟨n, 0, 0⟩
  | .width w => ⟨0, w.count false, w.count true⟩
  | .sum a b => add a.line b.line

def Measure.read (R : Reading α β) (p : Row α) : Measure → Nat
  | .constant n => n
  | .width w => R.size (R.read (fun b => R.send (if b then p.2 else p.1)) w)
  | .sum a b => a.read R p + b.read R p

theorem Measure.exact (m : Measure) (R : Reading α β) (p : Row α) :
    m.read R p = m.line.eval p.1.length p.2.length := by
  induction m with
  | constant => simp [read, line, Line.eval]
  | sum a b ha hb => rw [read, line, eval_add, ha, hb]
  | width w =>
    let env : Bool → List α := fun b => if b then p.2 else p.1
    change R.size (R.read (R.send ∘ env) w) = _
    rw [R.read_sent, R.size_send, line]
    simp only [Line.eval, Nat.zero_add]
    induction w with
    | nil => simp
    | cons b w ih =>
      cases b <;> simp [env, List.flatMap_cons, Nat.add_mul] at ih ⊢ <;> omega

/-- On a nonempty alphabet the two placements of a single element
separate unequal slopes. This concerns all pairs with the same total.
A particular producer may reach only some of them. -/
theorem Measure.balanced_iff (m : Measure) (R : Reading α β) (x : α) :
    m.line.first = m.line.second ↔ ∀ p q : Row α,
      p.1.length + p.2.length = q.1.length + q.2.length → m.read R p = m.read R q := by
  constructor
  · intro balanced p q h
    have total := (slide_iff _).mp ((affine_iff_slide _).mp balanced)
    rw [m.exact R p, m.exact R q, total p.1.length, total q.1.length, h]
  · intro all
    have e := all ([x], []) ([], [x]) (by simp)
    rw [m.exact, m.exact] at e
    simpa [Line.eval] using e

/-- The order and multiplicity of the rows are left to the client.
Only the pure function of the measurement is shared. -/
def refinement {q : Producer} (ok : q.check = true) (m : Measure)
    (balanced : m.line.first = m.line.second)
    (R : Reading α β) (xs : List α) (compute : Nat → V) :
    Hom (memoized (Row := {p // p ∈ q.rows xs}) (fun _ => compute (m.line.eval 0 xs.length)))
        (perRow (fun p => compute (m.read R p.val))) :=
  share (Row := {p // p ∈ q.rows xs}) (fun p => p.val.1.length) (fun p => p.val.2.length)
    xs.length (fun p => Producer.conserves ok xs p.val p.property)
    m.line.eval ((affine_iff_slide m.line).mp balanced)
    (fun p => m.read R p.val) (fun p => m.exact R p.val) compute

def splitRows : Producer := ⟨1, [⟨false, .nil, .cons .tail⟩, ⟨true, .cons .left, .right⟩]⟩

theorem split_preserves (xs : List α) (p : Row α) (h : p ∈ splitRows.rows xs) :
    p.1.length + p.2.length = xs.length :=
  Producer.conserves (q := splitRows) (by decide) xs p h

theorem dropping_head_fails :
    let q : Producer := ⟨1, [⟨true, .left, .right⟩]⟩
    q.check = false ∧ ([], []) ∈ q.rows [1] := by decide

/-- The two cuts of a one-element input give genuinely different
measurements when a helper repeats the left piece. -/
theorem repeated_left (R : Reading α β) (x : α) :
    ([], [x]) ∈ splitRows.rows [x] ∧ ([x], []) ∈ splitRows.rows [x] ∧
      (Measure.width [false, false]).read R ([], [x]) ≠
        (Measure.width [false, false]).read R ([x], []) := by
  simp [splitRows, Producer.rows, Clause.run, Piece.read, Measure.exact, Measure.line, Line.eval]

end Mettapedia.Languages.MeTTa.Bridges.MeasuredRows
