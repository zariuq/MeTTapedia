module

public import Mettapedia.GSLT.Parsing.PrattChoice

/-!
# Leading and trailing decisions in precedence parsing

A failed lookahead and an unavailable parser have different meanings.
A trailing parser may fail without consuming a token. In that case the
old syntax and position are restored, but the left precedence comes
from the failing attempt. A consuming failure remains an error.

A successful trailing step must advance within the input. Failure of
this contract is a separate outcome. The finite driver below needs at
most one probe per remaining byte and one final probe. Its budget is
independent of how much work a single probe performs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.Pratt

open Mettapedia.Machines.ReadOnlyQuery

variable {N D E K V : Type}

/-- A completed lookup can yield no parsers, a lexical error, or
a competition. A missing operation settles none of these. -/
inductive Round (N D E : Type) where
  | lexical (whereAt : Cursor N) (message : D)
  | empty
  | tried (reply : Reply N D)
  | unavailable (reason : E)
  deriving DecidableEq, Repr

inductive Verdict (N D E : Type) where
  | parsed (left : Cursor N)
  | refused (whereAt : Cursor N) (message : D)
  | unavailable (reason : E)
  | noProgress (pos : Nat)
  | outOfRange (start limit stop : Nat)
  deriving DecidableEq, Repr

inductive Step (N D E : Type) where
  | done (result : Verdict N D E)
  | next (left : Cursor N)
  deriving DecidableEq, Repr

/-- An empty leading bucket needs a new token observation. A failed
lookup already supplied its own diagnostic. -/
def leading (unexpected : Program K V (Cursor N × D)) :
    Round N D E → Program K V (Step N D E)
  | .lexical pos e => .pure (.done (.refused pos e))
  | .empty => map (fun p => .done (.refused p.1 p.2)) unexpected
  | .unavailable e => .pure (.done (.unavailable e))
  | .tried ⟨left, none⟩ => .pure (.next left)
  | .tried ⟨left, some e⟩ => .pure (.done (.refused left e))

/-- The caller supplies the input limit and the saved left syntax. -/
def trailing (limit : Nat) (left : Cursor N) : Round N D E → Step N D E
  | .lexical pos _ => .done (.parsed {left with prec := pos.prec})
  | .empty => .done (.parsed left)
  | .unavailable reason => .done (.unavailable reason)
  | .tried ⟨next, err⟩ =>
    if next.pos < left.pos ∨ limit < next.pos then
      .done (.outOfRange left.pos limit next.pos)
    else
      match err with
      | none =>
        if left.pos < next.pos then .next next else .done (.noProgress left.pos)
      | some e =>
        if next.pos = left.pos then .done (.parsed {left with prec := next.prec})
        else .done (.refused next e)

theorem advances_iff (limit : Nat) (left next : Cursor N) (answer : Round N D E) :
    trailing limit left answer = .next next ↔
      answer = .tried ⟨next, none⟩ ∧ left.pos < next.pos ∧ next.pos ≤ limit := by
  cases answer with
  | tried r =>
    obtain ⟨p, _ | e⟩ := r
    · simp only [trailing, Round.tried.injEq, Reply.mk.injEq, and_true]
      split
      · simp only [reduceCtorEq, false_iff]
        rintro ⟨rfl, _, _⟩
        omega
      · split
        · simp only [Step.next.injEq]
          exact ⟨fun h => by subst next; exact ⟨rfl, by omega, by omega⟩, And.left⟩
        · simp only [reduceCtorEq, false_iff]
          rintro ⟨rfl, _, _⟩
          omega
    · by_cases before : p.pos < left.pos ∨ limit < p.pos
      · simp [trailing, before]
      · simp only [trailing, ite_eq_right before]
        split <;> simp
  | _ => simp [trailing]

theorem nonconsuming (limit : Nat) (left tried : Cursor N) (e : D)
    (position : tried.pos = left.pos) (within : left.pos ≤ limit) :
    trailing (E := E) limit left (.tried ⟨tried, some e⟩) =
      .done (.parsed {left with prec := tried.prec}) := by
  simp [trailing, position, not_lt.mpr within]

theorem consuming (limit : Nat) (left tried : Cursor N) (e : D)
    (after : left.pos < tried.pos) (within : tried.pos ≤ limit) :
    trailing (E := E) limit left (.tried ⟨tried, some e⟩) =
      .done (.refused tried e) := by
  simp [trailing, not_lt.mpr after.le, not_lt.mpr within, ne_of_gt after]

theorem stalled (limit : Nat) (left tried : Cursor N)
    (position : tried.pos = left.pos) (within : left.pos ≤ limit) :
    trailing (D := D) (E := E) limit left (.tried ⟨tried, none⟩) =
      .done (.noProgress left.pos) := by
  simp [trailing, position, not_lt.mpr within]

abbrev Lookup (K V N D E : Type) := Cursor N → Program K V (Round N D E)

/-- The only meaning of a missing answer is exhaustion of the outer fuel. -/
def loop (read : Lookup K V N D E) (limit : Nat) :
    Nat → Cursor N → Program K V (Option (Verdict N D E))
  | 0, _ => .pure none
  | fuel + 1, left =>
    bind (read left) fun answer =>
      match trailing limit left answer with
      | .done result => .pure (some result)
      | .next next => loop read limit fuel next

/-- Bounded completion and equality of the whole read sequence for
every larger allowance. There is no assumption of progress on user
parsers. A stalled success is detected explicitly. -/
theorem sufficient (store : K → V) (read : Lookup K V N D E)
    (limit fuel : Nat) (left : Cursor N) (enough : limit - left.pos < fuel) :
    (run store (loop read limit fuel left)).answer ≠ none ∧
    ∀ more, run store (loop read limit (fuel + more) left) =
      run store (loop read limit fuel left) := by
  induction fuel generalizing left with
  | zero => omega
  | succ fuel ih =>
    cases step : trailing limit left (run store (read left)).answer with
    | done result => simp [Nat.succ_add, loop, run_bind, step, run]
    | next next =>
      have advance := (advances_iff _ _ _ _).mp step
      have tail := ih next (by omega)
      constructor
      · simpa only [loop, run_bind, step] using tail.1
      · intro more
        simp only [Nat.succ_add, loop, run_bind, step, tail.2]

theorem loop_congr (store : K → V) (first second : Lookup K V N D E)
    (same : ∀ left, run store (first left) = run store (second left))
    (limit fuel : Nat) (left : Cursor N) :
    run store (loop first limit fuel left) = run store (loop second limit fuel left) := by
  induction fuel generalizing left with
  | zero => rfl
  | succ fuel ih =>
    simp only [loop, run_bind, same]
    cases trailing limit left (run store (second left)).answer <;> simp [ih]

end Mettapedia.GSLT.Parsing.Pratt
