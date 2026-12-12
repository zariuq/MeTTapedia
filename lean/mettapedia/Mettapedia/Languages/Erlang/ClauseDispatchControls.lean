module

public import Mettapedia.Languages.Erlang.ClauseDispatch

/-!
# Controls for Erlang clause selection as dispatch

The clauses of `case X of {ok, V} when G -> 10; {ok, _} -> 11; error -> 12; _ -> 13 end`, with the verdict of `G` as a
parameter and every other guard `true`.

* `{ok, 5}` selects the first clause when `G` returns `true`, binding `V` to `5`; the second when `G` returns anything
  else or faults; and leaves the choice pending while `G` has no verdict, never reaching the second clause.
* `error` selects the third clause, and `nil` the fourth.
* A pinned variable is a question: `^X` with `X = ok` selects its clause on `ok` and passes on `error`.
* A pinned closure matches the identical closure; against another closure it needs the identity profile, as `==` does:
  the choice is pending, never passed to the next clause. A part of the same patterns that does not match decides,
  whichever side it is on.
* The lowered rules answer the decided outcomes and nothing on the pending one.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.ClauseDispatchControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open Mettapedia.Languages.Erlang.ClauseDispatch
open TermEncoding (value)

abbrev ok : Literal := .atom "ok"
abbrev error : Literal := .atom "error"

/-- The clauses. -/
def clauses : List Clause :=
  [⟨[.tuple [.literal ok, .bind]], 1, 10⟩,
   ⟨[.tuple [.literal ok, .wildcard]], 0, 11⟩,
   ⟨[.literal error], 0, 12⟩,
   ⟨[.wildcard], 0, 13⟩]

/-- The guard `G` has the given verdict; every other guard is `true`. -/
def verdict (g : Option Bool) : Code → List Pattern → Option Bool
  | 1, _ => g
  | _, _ => some true

abbrev five : Value := .literal (.integer 5)
abbrev okFive : Value := .tuple [.literal ok, five]

theorem select_ok_five :
    select (verdict (some true)) [] [okFive] 0 clauses = .dispatched 0 (10, [value five]) ∧
    select (verdict (some false)) [] [okFive] 0 clauses = .dispatched 1 (11, []) ∧
    select (verdict none) [] [okFive] 0 clauses = .pending 0 := ⟨rfl, rfl, rfl⟩

theorem select_others :
    select (verdict none) [] [.literal error] 0 clauses = .dispatched 2 (12, []) ∧
    select (verdict none) [] [.literal .nil] 0 clauses = .dispatched 3 (13, []) := ⟨rfl, rfl⟩

/-- **The dispatch group decides the same**: first match over the clauses' arms, on the encoded arguments. -/
theorem dispatch_ok_five :
    firstMatch (answer (verdict (some true))) (arms [] 0 clauses) (selectQ (TermEncoding.values [okFive])) =
      .dispatched 0 (10, [value five]) ∧
    firstMatch (answer (verdict (some false))) (arms [] 0 clauses) (selectQ (TermEncoding.values [okFive])) =
      .dispatched 1 (11, []) ∧
    firstMatch (answer (verdict none)) (arms [] 0 clauses) (selectQ (TermEncoding.values [okFive])) = .pending 0 := by
  simp only [dispatch_eq_select]
  exact select_ok_five

/-- The lowered rules answer the first clause, and nothing while `G` has no verdict. -/
theorem lowered_ok_five :
    Lowered dataValues (graph (answer (verdict (some true)))) (sig := data) (arms [] 0 clauses)
      (selectQ (TermEncoding.values [okFive]))
      (.dispatched 0 (10, [value five])) ∧
    ∀ r, ¬ Lowered dataValues (graph (answer (verdict none))) (sig := data) (arms [] 0 clauses)
      (selectQ (TermEncoding.values [okFive])) r := by
  refine ⟨(lowered_iff_select _ [] [okFive] 0 clauses _).mpr ⟨select_ok_five.1, rfl⟩, fun r lowered => ?_⟩
  obtain ⟨selected, decided⟩ := (lowered_iff_select _ [] [okFive] 0 clauses r).mp lowered
  rw [select_ok_five.2.2] at selected
  subst selected
  cases decided

/-- A pinned variable `^X`, with `X = ok`. -/
def pinnedClauses : List Clause := [⟨[.pinned 0], 0, 20⟩, ⟨[.wildcard], 0, 21⟩]

theorem pinned_question :
    firstMatch (answer (verdict none)) (arms [.literal ok] 0 pinnedClauses)
        (selectQ (TermEncoding.values [.literal ok])) =
      .dispatched 0 (20, [value (.literal ok)]) ∧
    firstMatch (answer (verdict none)) (arms [.literal ok] 0 pinnedClauses)
        (selectQ (TermEncoding.values [.literal error])) =
      .dispatched 1 (21, [value (.literal ok)]) := by
  simp only [dispatch_eq_select]
  exact ⟨rfl, rfl⟩

/-- Two closures of different functions, and clauses that pin the first beside a literal, in both orders. -/
abbrev someFun : Value := .closure 0 (.lambda 7) []
abbrev otherFun : Value := .closure 0 (.lambda 8) []

def pinnedFunClauses : List Clause := [⟨[.pinned 0, .literal ok], 0, 30⟩, ⟨[.wildcard, .wildcard], 0, 31⟩]

def pinnedFunClausesSwapped : List Clause := [⟨[.literal ok, .pinned 0], 0, 30⟩, ⟨[.wildcard, .wildcard], 0, 31⟩]

theorem pinned_closure :
    select (verdict none) [someFun] [otherFun, .literal ok] 0 pinnedFunClauses = .pending 0 ∧
    select (verdict none) [someFun] [someFun, .literal ok] 0 pinnedFunClauses = .dispatched 0 (30, [value someFun]) ∧
    select (verdict none) [someFun] [otherFun, .literal error] 0 pinnedFunClauses =
      .dispatched 1 (31, [value someFun]) ∧
    select (verdict none) [someFun] [.literal error, otherFun] 0 pinnedFunClausesSwapped =
      .dispatched 1 (31, [value someFun]) := ⟨rfl, rfl, rfl, rfl⟩

/-- The dispatch group decides the same on the pinned closures. -/
theorem dispatch_pinned_closure :
    firstMatch (answer (verdict none)) (arms [someFun] 0 pinnedFunClauses)
        (selectQ (TermEncoding.values [otherFun, .literal ok])) = .pending 0 ∧
    firstMatch (answer (verdict none)) (arms [someFun] 0 pinnedFunClauses)
        (selectQ (TermEncoding.values [otherFun, .literal error])) = .dispatched 1 (31, [value someFun]) := by
  simp only [dispatch_eq_select]
  exact ⟨pinned_closure.1, pinned_closure.2.2.1⟩

/-- A pinned closure under a guard, then a catch-all. -/
def pinnedGuardClauses : List Clause := [⟨[.pinned 0], 1, 40⟩, ⟨[.wildcard], 0, 41⟩]

/-- **A guard returning `false` decides beside a pinned closure**: whatever the identity profile says, the first clause
is passed over, so selection goes on to the next clause; a guard returning `true` or without a verdict leaves the
choice to the profile. -/
theorem pinned_guard :
    select (verdict (some false)) [someFun] [otherFun] 0 pinnedGuardClauses = .dispatched 1 (41, [value someFun]) ∧
    select (verdict (some true)) [someFun] [otherFun] 0 pinnedGuardClauses = .pending 0 ∧
    select (verdict none) [someFun] [otherFun] 0 pinnedGuardClauses = .pending 0 ∧
    firstMatch (answer (verdict (some false))) (arms [someFun] 0 pinnedGuardClauses)
      (selectQ (TermEncoding.values [otherFun])) = .dispatched 1 (41, [value someFun]) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [dispatch_eq_select]
  rfl

end Mettapedia.Languages.Erlang.ClauseDispatchControls
