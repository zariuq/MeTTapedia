module

public import Mettapedia.Languages.MeTTa.PeTTa.CompletedCalls

/-!
# Specializing an ordinary PeTTa call at supplied operands

The known prefix may bind variables used by later argument patterns.
A surviving row therefore retains its environment and its remaining
patterns. Specialization removes impossible rows and preserves every
occurrence of every possible row, in order. When there is one, its
matched body replaces the call. Neither purity nor single-valuedness
of that body is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Specialization

open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open CompletedEquations
open Eval (Control clauses)
open SpaceSemantics (Program Equation matchValue)
open SpaceSemantics.matchValue (matchValues)

def consume (env : Subst) (patterns : List Atom) : List Atom → Option (Subst × List Atom)
  | [] => some (env,patterns)
  | x :: xs =>
    match patterns with
    | [] => none
    | pat :: ps => (matchValue env pat x).bind fun more => consume more ps xs

/-- Composition of matching, with the original nonlinear tests on
all repeated variables, including repetitions across the split. -/
theorem consume_append (env : Subst) (ps known rest : List Atom) :
    matchValues env ps (known ++ rest) =
      (consume env ps known).bind (fun r => matchValues r.1 r.2 rest) := by
  induction known generalizing env ps with
  | nil => simp [consume]
  | cons x xs ih =>
    cases ps with
    | nil => simp [matchValues,consume]
    | cons p ps =>
      simp only [List.cons_append,matchValues,consume]
      cases m : matchValue env p x with
      | none => rfl
      | some more => exact ih more ps

structure Row where
  env : Subst
  patterns : List Atom
  body : Atom

def prepare (f : String) (known : List Atom) (eq : Equation) : Option Row :=
  if eq.head = f then
    (consume [] eq.arguments known).map fun r => ⟨r.1,r.2,eq.body⟩
  else none

def applyRow (rest : List Atom) (row : Row) : Option Control :=
  (matchValues row.env row.patterns rest).map fun bound => .evaluate bound row.body

def candidates (p : Program) (f : String) (known : List Atom) : List Row :=
  p.equations.filterMap (prepare f known)

theorem one_row (f : String) (known rest : List Atom) (eq : Equation) :
    selected f (known ++ rest) eq = (prepare f known eq).bind (applyRow rest) := by
  unfold selected prepare
  split
  · rw [consume_append]
    cases consume [] eq.arguments known <;> rfl
  · rfl

theorem clauses_eq (p : Program) (f : String) (known rest : List Atom) :
    clauses p f (known ++ rest) = (candidates p f known).filterMap (applyRow rest) := by
  change p.equations.filterMap (selected f (known ++ rest)) = _
  rw [candidates,List.filterMap_filterMap]
  exact congrArg (fun fn => p.equations.filterMap fn) (funext (one_row f known rest))

variable {p : Program} {f : String} {known rest : List Atom} {w z : World} {out : Answers}

/-- Full completion on the actual evaluator, preserving result order,
multiplicity, final store and I/O. The arguments here have already
been supplied according to their demand mode. -/
theorem specialize (ordinary : OrdinaryCall p f (known ++ rest)) :
    Completes p (call p f (known ++ rest)) w out z ↔
      Batch p ((candidates p f known).filterMap (applyRow rest)) w out z := by
  rw [supplied_call_iff ordinary,clauses_eq]

/-- When just one candidate survives, its remaining input pattern
gives the environment for the unfolded body. -/
theorem single (ordinary : OrdinaryCall p f (known ++ rest))
    {row : Row} (only : candidates p f known = [row]) {bound : Subst}
    (hit : matchValues row.env row.patterns rest = some bound) :
    Completes p (call p f (known ++ rest)) w out z ↔
      Completes p (.evaluate bound row.body) w out z := by
  rw [specialize ordinary,only]
  simpa [applyRow,hit] using
    (batch_singleton_iff (p := p) (c := .evaluate bound row.body) (w := w) (xs := out) (z := z))

theorem none_left (ordinary : OrdinaryCall p f (known ++ rest))
    (none : candidates p f known = []) :
    Completes p (call p f (known ++ rest)) w out z ↔ out = [] ∧ w = z := by
  rw [specialize ordinary,none]
  constructor
  · intro h
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .nil _

/-- An arbitrary additional index may discard even non-prefix
candidates using facts about the domain of the remaining inputs.
The test for each discarded row is local to its pattern, with no
premise about the eventual result of the call. -/
theorem filtered (ordinary : OrdinaryCall p f (known ++ rest)) (keep : Row → Bool)
    (miss : ∀ row ∈ candidates p f known, keep row = false →
      matchValues row.env row.patterns rest = none) :
    Completes p (call p f (known ++ rest)) w out z ↔
      Batch p (((candidates p f known).filter keep).filterMap (applyRow rest)) w out z := by
  rw [specialize ordinary]
  suffices eq : (candidates p f known).filterMap (applyRow rest) =
      ((candidates p f known).filter keep).filterMap (applyRow rest) by rw [eq]
  generalize candidates p f known = rows at miss ⊢
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun row mem => miss row (.tail _ mem))
    cases h : keep r with
    | false =>
      have no : applyRow rest r = none := by simp [applyRow,miss _ (.head _) h]
      simp [h,no,tail]
    | true => simp only [List.filter_cons,h,↓reduceIte,List.filterMap_cons,tail]

end Mettapedia.GSLT.Compilation.AnswerSearch.Specialization
