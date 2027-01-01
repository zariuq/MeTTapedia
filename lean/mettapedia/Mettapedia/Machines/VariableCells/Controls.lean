module

public import Mettapedia.Machines.VariableCells.OneBranch
public import Mettapedia.Machines.VariableCells.SmallTerms

/-!
# Runs that show what is needed

Small runs, computed, each with the right machine and with one thing left out.

* Everything at once: several branches, alternatives, a term that goes out and is read after more bindings,
  an alternative that is taken up out of order (`several_branches`), a search inside a search
  (`search_inside`), and terms that contain themselves (`cyclic_term`).
* The log: a younger variable needs no record (`younger_needs_no_record`), an older one does
  (`missing_record`), and one record for each variable would do (`one_record_would_do`).
* The version: a value that is written into it may not mention a cell (`value_with_a_cell`).
* The escape: two answers that share a variable are right one after the other with cells alone
  (`one_after_the_other`), and both in hand at once with versions (`both_in_hand`), also if each has bound
  the variable before it went out (`bound_before_going_out`). If the escape is forgotten (`forget`), so that
  everybody works on the cells of one branch, somebody gets the binding of somebody else
  (`forgotten_escape`, `kept_answer`). A cell that has moved says so, and not what the variable is bound to
  (`moved_cell`). Nobody gets a term with variables that the branch does not have (`nothing_goes_out`), and
  a reader that binds has other values than the branch had (`reader_that_binds`).
* Going back past an escape: the cell of a variable that moved needs a record like any other
  (`moved_without_record`), and the alternative needs the version that it had (`newest_version`).
* A name may be used again while somebody still has a variable of that name (`name_used_again`), if the
  term with it does not come back (`Constructs`, `name_given_away`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells.Controls

/-! ## Everything at once -/

/-- `V` is variable 0 and `W` is variable 1, bound to `f(V)`. An alternative is left. `V` becomes 1, a new
variable `Z`, which is 2, is bound to `W`, and `Z` is handed out: this is branch 1. The branch goes back and
leaves the alternative again. `V` becomes 2, and `W` is handed out: this is branch 2. One more alternative is
left. Then the older of the two is taken off the stack and goes on by itself: this is branch 3. It binds `V` to
9. Branch 0 makes a variable 3 and binds it to `V`, branch 1 makes a variable 3 and binds it to `Z`, and branch
0 goes back. -/
def severalBranches : Ops :=
  [(0, .make 0), (0, .make 1), (0, .bind 1 (.pair (.num 6) (.var 0))), (0, .leave),
    (0, .bind 0 (.num 1)), (0, .make 2), (0, .bind 2 (.var 1)), (0, .escape (.var 2)), (0, .back),
    (0, .leave), (0, .bind 0 (.num 2)), (0, .escape (.var 1)), (0, .leave), (0, .detach 1),
    (3, .bind 0 (.num 9)), (0, .make 3), (0, .bind 3 (.var 0)), (1, .make 3), (1, .bind 3 (.var 2)),
    (0, .back)]

/-- What the term `t` reads for branch `i`. -/
def reading (ops : Ops) (i : ℕ) (t : Tiny) : Tiny := t.read (get ops i) 5

/-- **Each has its own values.** Worked out by hand: `W` is `f(2)` for branch 0, which has no `Z` and no variable
3 any more. For branch 1 it is `f(1)`, and its variables `Z` and 3 read the same. For branch 2 it is `f(2)`, and
for the alternative that went on by itself `f(9)`. If copies go out instead, everybody reads the same. -/
theorem several_branches :
    let f : ℕ → Tiny := fun n => .pair (.num 6) (.num n)
    (machine severalBranches).length = 4 ∧ reading severalBranches 0 (.var 1) = f 2 ∧
      get severalBranches 0 2 = none ∧ get severalBranches 0 3 = none ∧
      reading severalBranches 1 (.var 1) = f 1 ∧ reading severalBranches 1 (.var 3) = f 1 ∧
      reading severalBranches 2 (.var 1) = f 2 ∧ reading severalBranches 3 (.var 1) = f 9 ∧
      ∀ i ∈ [0, 1, 2, 3], ∀ x ∈ [0, 1, 2, 3],
        get (severalBranches.map fun o => (o.1, o.2.asCopy)) i x = get severalBranches i x := by
  decide

/-- After a variable is made and bound to 8, an alternative is left. What follows is a search of its own, with more
alternatives: the variable gets other values, is handed out, one newer alternative is taken up and one is
discarded. At the end one newer alternative is above the first. -/
def searchInside : Ops :=
  [(0, .bind 0 (.num 1)), (0, .leave), (0, .escape (.var 0)), (0, .bind 0 (.num 2)), (0, .back), (0, .leave),
    (0, .make 1), (0, .leave), (0, .bind 0 (.var 1)), (0, .cut 1), (1, .bind 0 (.num 7))]

/-- **A search inside a search.** One alternative is above the first one, so the branch goes back twice, and the
variable has its 8 again (`back_finds_what_was_left`). -/
theorem search_inside :
    let before : Ops := [(0, .make 0), (0, .bind 0 (.num 8))]
    newerAfter 0 searchInside 0 = some 1 ∧
      get (before ++ (0, .leave) :: searchInside) 0 0 = some (some (.var 1)) ∧
      get ((before ++ (0, .leave) :: searchInside) ++ List.replicate 2 (0, .back)) 0 0 =
        some (some (.num 8)) := by
  decide

/-- Variable 0 is bound to a term with itself in it, `X = f(X)`. It is handed out after an alternative was left,
the branch goes back, and gives the variable another value. -/
def cyclicTerm : Ops :=
  [(0, .make 0), (0, .bind 0 (.pair (.num 5) (.var 0))), (0, .leave), (0, .escape (.var 0)), (0, .back),
    (0, .bind 0 (.num 1))]

/-- **Terms may contain themselves**, and a bound variable may get another value. The reader still has the cyclic
term, as deep as he looks, and the branch has 1. -/
theorem cyclic_term :
    get cyclicTerm 1 0 = some (some (.pair (.num 5) (.var 0))) ∧
      Tiny.read (get cyclicTerm 1) 3 (.var 0) =
        .pair (.num 5) (.pair (.num 5) (.pair (.num 5) (.var 0))) ∧
      get cyclicTerm 0 0 = some (some (.num 1)) := by
  decide

/-! ## The log -/

/-- Variable 0 is older than the alternative, variable 1 is younger. Both are bound. -/
def oldAndYoung : Ops :=
  [(0, .make 0), (0, .leave), (0, .make 1), (0, .bind 1 (.num 4)), (0, .bind 0 (.num 7))]

/-- **Only the older variable has a record**, and going back sets it free. The younger is gone. -/
theorem younger_needs_no_record :
    (machine oldAndYoung).map (fun b => b.cells.log) = [[⟨0, .free⟩]] ∧
      get oldAndYoung 0 0 = some (some (.num 7)) ∧ get oldAndYoung 0 1 = some (some (.num 4)) ∧
      get (oldAndYoung ++ [(0, .back)]) 0 0 = some none ∧
      get (oldAndYoung ++ [(0, .back)]) 0 1 = none := by
  decide

/-- **Without the record of the older variable** the alternative finds a binding that was made after it
was left. -/
theorem missing_record :
    get (oldAndYoung ++ [(0, .back)]) 0 0 = some none ∧
      (machine oldAndYoung).map (fun b =>
          Branch.look Versions.lists (Branch.back {b with cells := ⟨b.cells.store, []⟩}) 0) =
        [some (some (.num 7))] := by
  decide

/-- A variable that is bound to 8 gets two other values after an alternative was left. -/
def changedTwice : Ops :=
  [(0, .make 0), (0, .bind 0 (.num 8)), (0, .leave), (0, .bind 0 (.num 1)), (0, .bind 0 (.num 2))]

/-- **One record for each variable would do.** The machine writes two, one for each change. A log with the first
of them alone gives the branch and the alternative the same. So it is the variables that have to be in the
log, not all their changes (`record_needed`). -/
theorem one_record_would_do :
    (machine changedTwice).map (fun b => b.cells.log) = [[⟨0, .bound (.num 8)⟩, ⟨0, .bound (.num 1)⟩]] ∧
      let short : MarkedUndoLog.Logged.Keyed (fun _ : ℕ => Cell Tiny) :=
        ⟨fun x => if x = 0 then .bound (.num 2) else .free, [⟨0, .bound (.num 8)⟩]⟩
      (machine changedTwice)[0]?.map (fun b => (b.cells.store 0,
          b.left.map fun a => (b.cells.rollback MarkedUndoLog.Logged.restore a.mark).store 0)) =
        some ((short.rollback MarkedUndoLog.Logged.restore 1).store 0,
          [(short.rollback MarkedUndoLog.Logged.restore 0).store 0]) := by
  decide

/-! ## The version -/

/-- Variable 0 has moved, and variable 1 is bound in a cell. -/
def oneMoved : Ops := [(0, .make 0), (0, .make 1), (0, .bind 1 (.num 5)), (0, .escape (.var 0))]

/-- **A value that goes into a version takes with it what it reaches.** Binding variable 0 to variable 1
moves variable 1, so whoever gets variable 0 finds both. If only the value is written, the version
mentions a variable that is not in it, and nobody finds it there. -/
theorem value_with_a_cell :
    get (oneMoved ++ [(0, .bind 0 (.var 1)), (0, .escape (.var 0))]) 2 1 = some (some (.num 5)) ∧
      ∃ v, (machine oneMoved)[0]?.map (fun b => Versions.lists.add b.shared 0 (some (.var 1))) = some v ∧
        Versions.lists.find v 0 = some (some (.var 1)) ∧ Versions.lists.find v 1 = none ∧
        ¬ Apart Versions.lists Tiny.vars v := by
  refine ⟨by decide, [(0, some (.var 1)), (0, none)], by decide, by decide, by decide, fun apart => ?_⟩
  exact absurd (apart 0 (.var 1) (by decide) 1 (by decide)) (by decide)

/-! ## The escape -/

/-- Two answers, `left v` and `right v`, that share the variable 0. -/
def left : Tiny := .pair (.num 1) (.var 0)
def right : Tiny := .pair (.num 2) (.var 0)

/-- **One answer after the other is right with cells.** The first binds the variable to 1 and the
second, after going back, to 2. Nothing moves. -/
theorem one_after_the_other :
    let first : Ops := [(0, .make 0), (0, .leave), (0, .bind 0 (.num 1))]
    let second : Ops := first ++ [(0, .back), (0, .bind 0 (.num 2))]
    get first 0 0 = some (some (.num 1)) ∧ get second 0 0 = some (some (.num 2)) ∧
      (machine second).map (fun b => (b.cells.store 0).gone) = [false] := by
  decide

/-- Both answers in hand at once: each is handed out, and each binds the variable that they share. -/
def bothInHand : Ops :=
  [(0, .make 0), (0, .escape left), (0, .escape right), (1, .bind 0 (.num 1)), (2, .bind 0 (.num 2))]

/-- **Both in hand at once are right if the answers were handed out**: each has its own binding, and the
branch that made them has none. -/
theorem both_in_hand :
    get bothInHand 1 0 = some (some (.num 1)) ∧ get bothInHand 2 0 = some (some (.num 2)) ∧
      get bothInHand 0 0 = some none := by
  decide

/-- The search binds the variable to 1, hands out the answer, goes back, binds it to 2 and hands out the next
one. -/
def boundBefore : Ops :=
  [(0, .make 0), (0, .leave), (0, .bind 0 (.num 1)), (0, .escape left), (0, .back), (0, .bind 0 (.num 2)),
    (0, .escape right)]

/-- **Each answer keeps the binding with which it went out.** -/
theorem bound_before_going_out :
    get boundBefore 1 0 = some (some (.num 1)) ∧ get boundBefore 2 0 = some (some (.num 2)) := by
  decide

/-- The run in which nothing is handed out: everybody works on the cells of branch 0. -/
def forget (ops : Ops) : Ops := (ops.filter fun o => !o.2.escapes).map fun o => (0, o.2)

/-- **If the escape is forgotten, somebody gets a wrong value.** With an environment of its own the
first answer has 1. On the cells of one branch it has the 2 of the second. -/
theorem forgotten_escape :
    ask Separate.look (separate bothInHand) 1 0 = some (some (.num 1)) ∧
      get bothInHand 1 0 = some (some (.num 1)) ∧
      get (forget bothInHand) 0 0 = some (some (.num 2)) := by
  decide

/-- An answer is kept, and the search goes back and binds the same variable again. -/
def keptAnswer : Ops :=
  [(0, .make 0), (0, .leave), (0, .bind 0 (.num 1)), (0, .escape left), (0, .back),
    (0, .bind 0 (.num 2))]

/-- **A kept answer keeps its bindings, whatever the search does**, but not if it was left in the
cells. -/
theorem kept_answer :
    get keptAnswer 1 0 = some (some (.num 1)) ∧ get keptAnswer 0 0 = some (some (.num 2)) ∧
      get (forget keptAnswer) 0 0 = some (some (.num 2)) := by
  decide

/-! ## Going back past an escape -/

/-- Variable 0 is bound to 1, an alternative is left, and then the variable is handed out. -/
def movedSince : Ops := [(0, .make 0), (0, .bind 0 (.num 1)), (0, .leave), (0, .escape (.var 0))]

/-- **After an escape the cells alone are not the environment.** The variable is bound to 1, and its cell says
that it has moved. So `cells_give_the_environment` needs that nobody hands out a term itself. -/
theorem moved_cell :
    get movedSince 0 0 = some (some (.num 1)) ∧
      (machine movedSince)[0]?.map (fun b => b.cells.store 0) = some .moved := by
  decide

/-- **A term with a variable that the branch does not have does not go out**: no branch is made. So
`reader_finds_everything` needs that the branch has the variables of the term. -/
theorem nothing_goes_out : (machine [(0, .make 0), (0, .escape (.var 5))]).length = 1 := by
  decide

/-- **A reader that binds has other values than the branch had.** So `reader_finds_everything` speaks of what the
others do. -/
theorem reader_that_binds :
    get (movedSince ++ [(1, .bind 0 (.num 3))]) 1 0 = some (some (.num 3)) ∧
      get (movedSince ++ [(1, .bind 0 (.num 3))]) 0 0 = some (some (.num 1)) := by
  decide

/-- **A variable that moves needs a record if it is older than the newest alternative.** Without it the
alternative finds a cell that says that the variable has moved, and a version that does not have
it. -/
theorem moved_without_record :
    (machine movedSince).map (fun b => b.cells.log) = [[⟨0, .bound (.num 1)⟩], []] ∧
      get (movedSince ++ [(0, .back)]) 0 0 = some (some (.num 1)) ∧
      (machine movedSince)[0]?.map (fun b =>
          Branch.look Versions.lists (Branch.back {b with cells := ⟨b.cells.store, []⟩}) 0) =
        some (some none) := by
  decide

/-- Variable 0 has moved before the alternative is left, and is bound afterwards. -/
def boundSince : Ops := [(0, .make 0), (0, .escape (.var 0)), (0, .leave), (0, .bind 0 (.num 1))]

/-- **An alternative keeps its version.** With the newest one it finds a binding that was made after it
was left. -/
theorem newest_version :
    get (boundSince ++ [(0, .back)]) 0 0 = some none ∧
      (machine boundSince)[0]?.map (fun b =>
          Branch.look Versions.lists {b.back with shared := b.shared} 0) =
        some (some (some (.num 1))) := by
  decide

/-! ## Names -/

/-- Variable 1 is handed out. The branch goes back to where there was no such variable, and makes one of
the same name. -/
def usedAgain : Ops :=
  [(0, .make 0), (0, .leave), (0, .make 1), (0, .bind 1 (.num 4)), (0, .escape (.var 1)), (0, .back),
    (0, .make 1), (0, .bind 1 (.num 5))]

/-- **The place of a cell can be given to a new variable after going back**, although somebody still has
the old one. The two never meet. If the old one comes back to this branch, they do
(`name_given_away`). -/
theorem name_used_again :
    get usedAgain 1 1 = some (some (.num 4)) ∧ get usedAgain 0 1 = some (some (.num 5)) := by
  decide

end Mettapedia.Machines.VariableCells.Controls
