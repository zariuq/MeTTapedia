module

public import Mettapedia.GSLT.Parsing.ParserAttemptReduction

/-!
# Resolving a longest-match choice

There are two distinct reductions on a winning class. Successful
alternatives keep every tree and use the minimum left precedence.
Failed alternatives keep the first partial tree, merge diagnostics
from left to right and use the last left precedence. A diagnostic
identical to the current one is retained without merging it twice.

The endpoint and success flag of the selected class are determined
before either reduction. This is a law about observable parser state,
independent of how trees and diagnostics are represented.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.Pratt

open ParserAttemptSelection

variable {N D : Type}

/-- The top syntax tree, current byte position and left precedence. -/
structure Cursor (N : Type) where
  tree : N
  pos : Nat
  prec : Nat
  deriving DecidableEq, Repr

structure Reply (N D : Type) where
  left : Cursor N
  error : Option D
  deriving DecidableEq, Repr

def Reply.enter (x : Reply N D) (priority : Nat) : Attempt (Reply N D) :=
  ⟨x.left.pos, x.error.isNone, priority, x⟩

/-- While alternatives are being considered, a success has a nonempty
choice list with the later alternatives stored in reverse. -/
inductive Winners (N D : Type) where
  | success (first : Cursor N) (later : List N)
  | failure (first : Cursor N) (diagnostic : D)
  deriving DecidableEq, Repr

def start (x : Reply N D) : Winners N D :=
  match x.error with
  | none => .success x.left []
  | some d => .failure x.left d

variable [DecidableEq D]

def combine (merge : D → D → D) (old next : D) : D :=
  if old = next then next else merge old next

/-- A success and an error cannot be tied. The two reductions below
are used only on the common-success and common-error cases. -/
def tie (merge : D → D → D) (old : Winners N D) (next : Reply N D) : Winners N D :=
  match old, next.error with
  | .success first rev, none =>
    .success { first with prec := min first.prec next.left.prec } (next.left.tree :: rev)
  | .failure first d, some e =>
    .failure { first with prec := next.left.prec } (combine merge d e)
  | _, _ => start next

def reduction (merge : D → D → D) : Reduction (Reply N D) (Winners N D) where
  start x := start x.payload
  tie previous x := tie merge previous x.payload

def finish (choice : N → N → List N → N) : Winners N D → Reply N D
  | .success first rev =>
    match rev.reverse with
    | [] => ⟨first, none⟩
    | y :: ys => ⟨{ first with tree := choice first.tree y ys }, none⟩
  | .failure first d => ⟨first, some d⟩

omit [DecidableEq D] in
theorem same_class {x y : Reply N D} {p q : Nat}
    (eq : score (x.enter p) = score (y.enter q)) :
    x.left.pos = y.left.pos ∧ x.error.isNone = y.error.isNone ∧ p = q := by
  cases h : x.error <;> cases k : y.error <;> simp [score, Reply.enter, h, k] at eq ⊢ <;> exact eq

omit [DecidableEq D] in
theorem winners_agree {xs : List (Attempt (Reply N D))} {x y : Reply N D} {p q : Nat}
    (a : x.enter p ∈ select xs) (b : y.enter q ∈ select xs) :
    x.left.pos = y.left.pos ∧ x.error.isNone = y.error.isNone ∧ p = q :=
  same_class (same_score a b)

/-- A list of successes can be kept as a stack. Reversing once at
the end preserves every occurrence, even when two trees coincide. -/
theorem success_stack (merge : D → D → D) (xs : List (Cursor N))
    (first : Cursor N) (rev : List N) :
    xs.foldl (fun w x => tie merge w ⟨x, none⟩) (.success first rev) =
      .success {first with prec := xs.foldl (fun p x => min p x.prec) first.prec}
        ((xs.map Cursor.tree).reverse ++ rev) := by
  induction xs generalizing first rev with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    exact ih {first with prec := min first.prec x.prec} (x.tree :: rev)

theorem failure_stack (merge : D → D → D) (xs : List (Cursor N × D))
    (first : Cursor N) (d : D) :
    xs.foldl (fun w x => tie merge w ⟨x.1, some x.2⟩) (.failure first d) =
      .failure {first with prec := xs.foldl (fun _ x => x.1.prec) first.prec}
        (xs.foldl (fun previous x => combine merge previous x.2) d) := by
  induction xs generalizing first d with
  | nil => rfl
  | cons x xs ih =>
    exact ih {first with prec := x.1.prec} (combine merge d x.2)

theorem equal_error (merge : D → D → D) (first next : Cursor N) (d : D) :
    tie merge (.failure first d) ⟨next, some d⟩ =
      .failure {first with prec := next.prec} d := by
  simp [tie, combine]

theorem success_order (merge : D → D → D) (choice : N → N → List N → N)
    (first second : Cursor N) (xs : List (Cursor N)) :
    finish choice ((second :: xs).foldl
      (fun w x => tie merge w ⟨x, none⟩) (.success first [])) =
      ⟨⟨choice first.tree second.tree (xs.map Cursor.tree), first.pos,
        xs.foldl (fun p x => min p x.prec) (min first.prec second.prec)⟩, none⟩ := by
  rw [success_stack]
  simp [finish]

end Mettapedia.GSLT.Parsing.Pratt
