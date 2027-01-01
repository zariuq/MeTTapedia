module

public import Mettapedia.GSLT.Parsing.ParserAttemptFold
public import Mettapedia.Machines.MaximumComparison

/-!
# Exact comparison cost of stable parser choice

Positions, rather than distinct parser names, identify competitors.
The query returns every winning position in its original order.
Even a client asking for just one winner cannot use fewer comparisons
if independent endpoints are allowed and scores are seen only through
pairwise comparisons. This is a bound on selection after the attempts
have been made, independent of the cost of making them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ParserAttemptSelection

open Mettapedia.Machines ReadOnlyQuery MaximumComparison

variable {P I : Type}

def update (i j : I) (js : List I) : Ordering → List I
  | .lt => [i]
  | .eq => i :: j :: js
  | .gt => j :: js

/-- Only indices are stored. No payload or absolute endpoint is read. -/
def compareAll : List I → List I → Program (I × I) Ordering (List I)
  | [], best => .pure best.reverse
  | i :: is, [] => compareAll is [i]
  | i :: is, j :: js => .read (j, i) fun reply => compareAll is (update i j js reply)

private theorem compareAll_answer (input : I → Attempt P) (rest best : List I) :
    (run (table score input) (compareAll rest best)).answer.map input =
      ((rest.map input).foldl push (best.map input)).reverse := by
  induction rest generalizing best with
  | nil => simp [compareAll, run]
  | cons i is ih =>
    cases best with
    | nil =>
      simp only [compareAll, List.map_cons, List.map_nil, List.foldl_cons, ih]
      rfl
    | cons j js =>
      simp only [compareAll, run, ih, List.map_cons, List.foldl_cons]
      unfold table push
      dsimp only
      cases compareOfLessAndEq (score (input j)) (score (input i)) <;> rfl

theorem compareAll_exact (input : I → Attempt P) (order : List I) :
    (run (table score input) (compareAll order [])).answer.map input =
      select (order.map input) := by
  rw [compareAll_answer, List.map_nil, scan, List.reverse_reverse]

/-- Every further occurrence costs one comparison, irrespective of which
orderings the store reports. -/
private theorem count_rest (store : I × I → Ordering) (rest : List I) (j : I) (js : List I) :
    (run store (compareAll rest (j :: js))).reads.length = rest.length := by
  induction rest generalizing j js with
  | nil => rfl
  | cons i is ih =>
    simp only [compareAll, run, List.length_cons]
    cases store (j, i) <;> simp only [update, ih]

theorem compareAll_cost (store : I × I → Ordering) (order : List I) :
    (run store (compareAll order [])).reads.length = order.length - 1 := by
  cases order with
  | nil => rfl
  | cons i is => exact count_rest store is i []

theorem canRaise_score : CanRaise (score (Payload := P)) := by
  intro a
  refine ⟨fun x => { x with stop := a.stop + 1 + x.stop }, ?_, ?_⟩
  · intro b
    apply farther_dominates
    dsimp
    omega
  · intro x y
    simp [score, Prod.Lex.toLex_lt_toLex]

/-- Retaining the first winner is sufficient to apply the lower bound. -/
def firstWinner (order : List I) (fallback : I) : Strategy I :=
  ReadOnlyQuery.map (fun xs => xs.headD fallback) (compareAll order [])

theorem firstWinner_correct (order : List I) (fallback : I) (covers : ∀ i, i ∈ order) :
    Correct (score (Payload := P)) (firstWinner order fallback) := by
  intro input i
  rw [firstWinner, run_map]
  have present : input fallback ∈ order.map input := List.mem_map_of_mem (covers fallback)
  have nonempty : select (order.map input) ≠ [] := by
    intro h
    rw [(select_eq_nil_iff _).mp h] at present
    contradiction
  have won : input ((run (table score input) (compareAll order [])).answer.headD fallback)
      ∈ select (order.map input) := by
    rw [← List.headD_map (f := input), compareAll_exact]
    cases h : select (order.map input) with
    | nil => exact False.elim (nonempty h)
    | cons x xs => simp [List.headD]
  exact ((mem_select_iff _ _).mp won).2 _ (List.mem_map_of_mem (covers i))

/-- The scan is optimal even against adaptive decision trees that return
only a single maximal position. Every position is counted once. -/
theorem optimal [Fintype I] (order : List I) (distinct : order.Nodup)
    (input : I → Attempt P) (competitor : Strategy I)
    (correct : Correct score competitor (A := Attempt P)) :
    (run (table score input) (compareAll order [])).reads.length ≤
      (run (table score input) competitor).reads.length := by
  rw [compareAll_cost]
  have bound := lower canRaise_score competitor correct input
  have size := distinct.length_le_card
  omega

end Mettapedia.GSLT.Parsing.ParserAttemptSelection
