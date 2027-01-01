module

public import Mettapedia.Machines.VariableCells.WrittenOutCosts
public import Mettapedia.Machines.VariableCells.WrittenOutNumbers
public import Mettapedia.Machines.VariableCells.SmallTerms

/-!
# Who has to look, and what goes wrong without a rule

**Who has to look.** Writing out is needed where two readers must see different contents of the same variable at
the same time: one set of cells has one content (`one_set_of_cells`). For each kind of construct that hands
something out there is a run that shows two such readers:

* `both_answers_in_hand`: a goal has two answers, and both are kept while the program goes on;
* `a_call_that_waits`: the rest of a call waits for further answers of another call, and the branch goes on;
* `an_alternative_that_goes_on`: an alternative goes on by itself beside the branch, as in a fair search or with a
  second worker.

It is not needed where one reader comes after the other: `one_answer_after_the_other`. In particular the end of
a run is no look. If its caller goes on alone, he goes on with the cells of the run. If he wants to keep the
answer and to have the next one, too, this is the first of the three.

What he finds who looks: `all_that_the_term_reaches`. Going back behind two looks, with everything in between:
`behind_two_looks`. A run that begins with bindings of its caller: `an_open_goal`.

**What goes wrong without a rule.** Each of these machines does one thing differently from `OnCells.step`.

* `binding_not_noted`, `undoing_not_noted`: a change is not known to the next look.
* `record_of_the_store`: a record of the log says "look in the store" and not what stood there.
* `free_not_written`: a variable that is free again is left out, and its old content stays in the version.
* `seen_not_lowered`: after going back a new variable counts as seen, and the next version does not have it. A reader
  who takes what is not there as free does not notice. But if what has gone is not taken out either, and the
  place is used again, he finds the content of the variable that has gone
  (`seen_not_lowered_and_place_used_again`).
* `taken_out_last`: a look has to take out first what has gone, and then to write. Otherwise a variable is lost that
  got the place of one that has gone.
* `gone_not_taken_out`: the version grows with every variable that was ever looked at.
* `lowering_not_noted`: a number for the check for cycles came down after a look, and nobody noted it. The next reader
  closes a cycle.

**What is right and dear.**

* `version_kept_for_each_alternative`: if a branch goes back to the version of the time when the alternative was left,
  it writes the same entries again at every look.
* `version_not_taken_over`: so it does if it does not take the version as its base with which an alternative goes on.
* `later_costs_more`: three alternatives that go on at the end of a run make the branch write everything out three
  times. If they go on as soon as they are left, once.
* `each_price_is_paid`: the prices of `writes_in_a_run` occur. `tree_bounds_are_reached`: so do the bounds on trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells.Controls

open Mettapedia.Machines.MarkedUndoLog (Logged)

/-- A branch on cells, with versions that are lists. -/
abbrev Small := OnCells ℕ Tiny (List (ℕ × Option Tiny))

abbrev smallStore : DroppingVersions ℕ Tiny (List (ℕ × Option Tiny)) := .lists

/-- One operation of the right machine. -/
abbrev rightStep (b : Small) (op : Op ℕ Tiny) : Small × List Small := b.step smallStore Tiny.vars op

/-- What branch `i` reads for `x` after a run of the machine `step`. -/
abbrev reads (step : Small → Op ℕ Tiny → Small × List Small) (ops : Ops) (i x : ℕ) : Option (Option Tiny) :=
  ask (OnCells.look smallStore) (run step (OnCells.begin smallStore) ops) i x

/-- What the version says for `x` with which branch `i` began, or which it has written out last. -/
abbrev stands (step : Small → Op ℕ Tiny → Small × List Small) (ops : Ops) (i x : ℕ) :
    Option (Option (Option Tiny)) :=
  (run step (OnCells.begin smallStore) ops)[i]?.map fun b => smallStore.find b.base x

/-- What branch `i` should read. -/
abbrev meant (ops : Ops) (i x : ℕ) : Option (Option Tiny) := ask Separate.look (separate ops) i x

/-! ## Who has to look -/

/-- **One set of cells has one content.** Two readers of the same cells, with the same version behind them, read the
same. -/
theorem one_set_of_cells {X T S : Type*} [DecidableEq X] {store : DroppingVersions X T S} {b c : OnCells X T S}
    {x : X} (cells : b.cells.store x = c.cells.store x) (base : b.base = c.base) (known : x ∈ b.known)
    (known' : x ∈ c.known) : b.look store x = c.look store x := by
  change (if x ∈ b.known then some (content store.toVersions b.cells.store b.base x) else none) =
    if x ∈ c.known then some (content store.toVersions c.cells.store c.base x) else none
  rw [ite_eq_left known, ite_eq_left known', base, content_same store cells]

/-- **Two answers of a goal, both in hand.** The first one gives the variable 0 the value 1, the second one the value
2. Both have been handed out (1 and 2), and the program goes on with both. -/
theorem both_answers_in_hand :
    let ops : Ops := [(0, .make 0), (0, .leave), (0, .bind 0 (.num 1)), (0, .escape (.var 0)), (0, .back),
      (0, .bind 0 (.num 2)), (0, .escape (.var 0))]
    meant ops 1 0 = some (some (.num 1)) ∧ meant ops 2 0 = some (some (.num 2)) ∧
      reads rightStep ops 1 0 = some (some (.num 1)) ∧ reads rightStep ops 2 0 = some (some (.num 2)) := by
  decide +kernel

/-- **The same goal, one answer after the other.** Whoever takes the first answer is finished with it before the
branch goes back. He reads 1 and then 2 in the cells, and nobody looks. -/
theorem one_answer_after_the_other :
    let ops : List (Op ℕ Tiny) := [.make 0, .leave, .bind 0 (.num 1), .read 0, .back, .bind 0 (.num 2), .read 0]
    (∀ op ∈ ops, op.looks = false) ∧
      answers rightStep (OnCells.look smallStore) (OnCells.begin smallStore) (ops.map fun op => (0, op)) =
        [some (some (.num 1)), some (some (.num 2))] := by
  decide +kernel

/-- **A call that waits.** The rest of a call waits with the variable 0 free (branch 1). The branch goes on and gives
it the value 1. -/
theorem a_call_that_waits :
    let ops : Ops := [(0, .make 0), (0, .escape (.var 0)), (0, .bind 0 (.num 1))]
    meant ops 1 0 = some none ∧ meant ops 0 0 = some (some (.num 1)) ∧
      reads rightStep ops 1 0 = some none ∧ reads rightStep ops 0 0 = some (some (.num 1)) := by
  decide +kernel

/-- **An alternative that goes on by itself** gives the variable 0 the value 2, while the branch has given it the
value 1. -/
theorem an_alternative_that_goes_on :
    let ops : Ops := [(0, .make 0), (0, .leave), (0, .bind 0 (.num 1)), (0, .detach 0), (1, .bind 0 (.num 2))]
    meant ops 0 0 = some (some (.num 1)) ∧ meant ops 1 0 = some (some (.num 2)) ∧
      reads rightStep ops 0 0 = some (some (.num 1)) ∧ reads rightStep ops 1 0 = some (some (.num 2)) := by
  decide +kernel

/-- **Whoever looks finds all that his term reaches, and need not look for it.** The variable 0 leads to 1, and 1 to 2.
The variable 3 has nothing to do with them. It stands in the version, too, but it is none of his. -/
theorem all_that_the_term_reaches :
    let ops : Ops := [(0, .make 0), (0, .make 1), (0, .make 2), (0, .make 3), (0, .bind 0 (.pair (.var 1) (.num 5))),
      (0, .bind 1 (.var 2)), (0, .bind 3 (.num 7)), (0, .escape (.var 0))]
    [0, 1, 2, 3].map (reads rightStep ops 1) =
        [some (some (.pair (.var 1) (.num 5))), some (some (.var 2)), some none, none] ∧
      stands rightStep ops 1 3 = some (some (some (.num 7))) := by
  decide +kernel

/-! ## What goes wrong without a rule -/

/-- A binding is not noted. -/
def notNoting (b : Small) (op : Op ℕ Tiny) : Small × List Small :=
  match op with
  | .bind _ _ => ({ (rightStep b op).1 with notes := b.notes }, [])
  | _ => rightStep b op

theorem binding_not_noted :
    let ops : Ops := [(0, .make 0), (0, .escape (.var 0)), (0, .bind 0 (.num 1)), (0, .escape (.var 0))]
    meant ops 2 0 = some (some (.num 1)) ∧ reads rightStep ops 2 0 = some (some (.num 1)) ∧
      reads notNoting ops 2 0 = some none := by
  decide +kernel

/-- What is undone is not noted. -/
def undoingSilently (b : Small) (op : Op ℕ Tiny) : Small × List Small :=
  match op with
  | .back => ({ (rightStep b op).1 with
      notes := (rightStep b op).1.notes.filter fun x => decide (x ∈ b.notes) }, [])
  | _ => rightStep b op

theorem undoing_not_noted :
    let ops : Ops := [(0, .make 0), (0, .leave), (0, .bind 0 (.num 1)), (0, .escape (.var 0)), (0, .back),
      (0, .escape (.var 0))]
    meant ops 2 0 = some none ∧ reads rightStep ops 2 0 = some none ∧
      reads undoingSilently ops 2 0 = some (some (.num 1)) := by
  decide +kernel

/-- A record says "look in the store" if the content stood there. -/
def pointingToTheStore (b : Small) (op : Op ℕ Tiny) : Small × List Small :=
  match op with
  | .bind x _ =>
      let b' := (rightStep b op).1
      ({ b' with cells := ⟨b'.cells.store, if b'.cells.log.length = b.cells.log.length then b.cells.log
          else b.cells.log ++ [⟨x, b.cells.store x⟩]⟩ }, [])
  | _ => rightStep b op

/-- Branch 1 begins with a version in which the variable 0 is free, as a run does that begins with a variable of its
caller. It leaves an alternative, binds the variable to 2, somebody looks, and it goes back. The record sends it
to the store, and there stands the 2. -/
theorem record_of_the_store :
    let ops : Ops := [(0, .make 0), (0, .escape (.var 0)), (1, .leave), (1, .bind 0 (.num 2)),
      (1, .escape (.var 0)), (1, .back)]
    meant ops 1 0 = some none ∧ reads rightStep ops 1 0 = some none ∧
      reads pointingToTheStore ops 1 0 = some (some (.num 2)) := by
  decide +kernel

/-- A look leaves out the variables that are free. -/
def leavingOutFree (b : Small) (op : Op ℕ Tiny) : Small × List Small :=
  match op with
  | .escape t =>
      let value := (b.now smallStore).value
      let base := writeOut smallStore value b.base b.gone (b.changed.filter fun x => (value x).isSome)
      ({ b.written smallStore with base }, [.fromVersion ((b.now smallStore).part Tiny.vars t).known base])
  | _ => rightStep b op

/-- The variable 0 was bound at the first look, and is free again at the second one. -/
theorem free_not_written :
    let ops : Ops := [(0, .make 0), (0, .leave), (0, .bind 0 (.num 1)), (0, .escape (.var 0)), (0, .back),
      (0, .escape (.var 0))]
    meant ops 2 0 = some none ∧ reads leavingOutFree ops 2 0 = some (some (.num 1)) := by
  decide +kernel

/-- After going back `seen` stays what it was. -/
def keepingSeen (b : Small) (op : Op ℕ Tiny) : Small × List Small :=
  match op with
  | .back => ({ (rightStep b op).1 with seen := b.seen }, [])
  | _ => rightStep b op

/-- **The shortest run in which `seen` is too high**: an alternative is left, the variable 0 is made, somebody looks,
the branch goes back, the variable 1 is made, somebody looks. The version of this look does not have the variable
1. (If it is bound before the look, it is noted, and nothing is wrong.) This is so because `seen` counts variables. As
a time of a clock that is never set back it may stay what it was (`seen_is_a_time`). -/
theorem seen_not_lowered :
    let ops : Ops := [(0, .leave), (0, .make 0), (0, .escape (.var 0)), (0, .back), (0, .make 1),
      (0, .escape (.var 1))]
    stands rightStep ops 2 1 = some (some none) ∧ stands keepingSeen ops 2 1 = some none := by
  decide +kernel

/-- After going back `seen` stays what it was, and what has gone is forgotten. -/
def keepingSeenAndGone (b : Small) (op : Op ℕ Tiny) : Small × List Small :=
  match op with
  | .back => ({ (rightStep b op).1 with seen := b.seen, gone := b.gone }, [])
  | _ => rightStep b op

/-- **And if the place is used again**: a goal has two answers, each with a variable of its own. The first one gives
it the value 1 and is handed out. The second one gets the same place for its variable, leaves it free, and is
handed out. Whoever gets the second answer reads the 1 of the first one. -/
theorem seen_not_lowered_and_place_used_again :
    let ops : Ops := [(0, .leave), (0, .make 0), (0, .bind 0 (.num 1)), (0, .escape (.var 0)), (0, .back),
      (0, .make 0), (0, .escape (.var 0))]
    meant ops 2 0 = some none ∧ reads rightStep ops 2 0 = some none ∧
      reads keepingSeen ops 2 0 = some none ∧
        reads keepingSeenAndGone ops 2 0 = some (some (.num 1)) := by
  decide +kernel

/-- A look writes first, and then takes out what has gone. -/
def takingOutLast (b : Small) (op : Op ℕ Tiny) : Small × List Small :=
  match op with
  | .escape t =>
      let base := b.gone.foldl smallStore.drop (writeOut smallStore (b.now smallStore).value b.base [] b.changed)
      ({ b.written smallStore with base }, [.fromVersion ((b.now smallStore).part Tiny.vars t).known base])
  | _ => rightStep b op

/-- A goal has two answers, each with a variable of its own. The second one gets the place of the first one, and its
value is lost. -/
theorem taken_out_last :
    let ops : Ops := [(0, .leave), (0, .make 0), (0, .escape (.var 0)), (0, .back), (0, .make 0),
      (0, .bind 0 (.num 2)), (0, .escape (.var 0))]
    meant ops 2 0 = some (some (.num 2)) ∧ reads rightStep ops 2 0 = some (some (.num 2)) ∧
      reads takingOutLast ops 2 0 = some none := by
  decide +kernel

/-- What has gone is not taken out of the version. -/
def leavingGone (b : Small) (op : Op ℕ Tiny) : Small × List Small :=
  match op with
  | .back => ({ (rightStep b op).1 with gone := b.gone }, [])
  | _ => rightStep b op

/-- Five times: leave an alternative, make a variable, somebody looks, go back. Then somebody looks once more. The
branch has no variable. How many stand in the version? -/
theorem gone_not_taken_out :
    let round (x : ℕ) : List (Op ℕ Tiny) := [.leave, .make x, .escape (.num 0), .back]
    let ops : List (Op ℕ Tiny) := (List.range 5).flatMap round ++ [.escape (.num 0)]
    let size (step : Small → Op ℕ Tiny → Small × List Small) : ℕ :=
      let b := ops.foldl (fun b op => (step b op).1) { base := smallStore.start }
      ((List.range 5).filter fun x => (smallStore.find b.base x).isSome).length
    size rightStep = 0 ∧ size leavingGone = 5 := by
  decide +kernel

/-- A branch with numbers for the check for cycles, and the version of them. An operation, or the number of a variable
comes down. `note` says whether this is noted. -/
def numberedStep (note : Bool) (p : Small × (ℕ → ℕ) × List (ℕ × Option ℕ)) :
    Op ℕ Tiny ⊕ ℕ × ℕ → Small × (ℕ → ℕ) × List (ℕ × Option ℕ)
  | .inl op => ((rightStep p.1 op).1, p.2.1, numbersAfter .lists Tiny.vars p.1 p.2.1 p.2.2 op)
  | .inr (x, l) => (if note then p.1.noteNumber x else p.1, Function.update p.2.1 x l, p.2.2)

/-- **A reader closes a cycle.** `V` is the variable 0 with the number 1, the term `g(V)` is built with 2, and `X` is
the variable 1 with the number 3. Somebody looks. Then the branch binds `V` to `f(X)`. The walk that this takes brings
the number of `X` down to 1. Somebody looks again and gets `g(V)` and `X`. He wants to bind `X` to `g(V)`, which
reaches `X` now. If the change of the number was noted, he finds 1. This is not above 2, so he has to walk, and finds
the cycle. If not, he finds 3, and the comparison lets the binding pass. -/
theorem lowering_not_noted :
    let ops : List (Op ℕ Tiny ⊕ ℕ × ℕ) :=
      [.inl (.make 0), .inl (.make 1), .inl (.escape (.num 0)), .inr (1, 1), .inl (.bind 0 fX)]
    let before (note : Bool) := ops.foldl (numberedStep note)
      ({ base := smallStore.start }, (fun x => if x = 0 then 1 else 3), [])
    let look : Op ℕ Tiny := .escape (.pair gV (.var 1))
    let found (note : Bool) := (DroppingVersions.lists (X := ℕ) (T := ℕ)).find
      (numberedStep note (before note) (.inl look)).2.2 1
    found true = some (some 1) ∧ ¬ 2 < 1 ∧ found false = some (some 3) ∧ 2 < 3 ∧
      ∃ c ∈ (rightStep (before false).1 look).2, Reaches Tiny.vars (bindings (c.look smallStore)) gV 1 := by
  refine ⟨by decide +kernel, by decide, by decide +kernel, by decide, _, List.mem_singleton_self _, ?_⟩
  exact (Reaches.of_mem (x := 0) (by decide)).trans (u := fX) (by decide +kernel) (.of_mem (by decide))

/-! ## What is right and dear -/

/-- The operations of the first branch. -/
abbrev alone (ops : List (Op ℕ Tiny)) : Ops := ops.map fun op => (0, op)

/-- How many entries a run of the machine `step` writes into the shared store or takes out of it. -/
abbrev written (step : Small → Op ℕ Tiny → Small × List Small) (ops : Ops) : ℕ :=
  along step (OnCells.writes Tiny.vars) (OnCells.begin smallStore) ops

/-- Four variables, all bound. -/
abbrev four : List (Op ℕ Tiny) :=
  (List.range 4).map .make ++ (List.range 4).map fun x => .bind x (.num 7)

/-- An alternative keeps the version of its time, with all that belongs to it, and going back takes it up again. The
second part of the state has what is kept. -/
def keepingVersions (p : Small × List Small) (op : Op ℕ Tiny) :
    (Small × List Small) × List (Small × List Small) :=
  let next := (rightStep p.1 op).1
  let made := (rightStep p.1 op).2.map fun c => (c, [])
  match op, p.2 with
  | .leave, kept => ((next, p.1 :: kept), made)
  | .back, a :: kept =>
      (({ next with base := a.base, seen := a.seen, notes := a.notes, gone := a.gone }, kept), made)
  | _, kept => ((next, kept), made)

/-- Three times: leave an alternative, bind a variable, somebody looks, go back. The four variables are written once,
and after that at each look only the one that has changed. With a version for each alternative all four are written at
each look. Both read the same. -/
theorem version_kept_for_each_alternative :
    let round : List (Op ℕ Tiny) := [.leave, .bind 0 (.num 1), .escape (.num 0), .back]
    let ops : Ops := alone (four ++ round ++ round ++ round)
    written rightStep ops = 6 ∧
      along keepingVersions (fun p => p.1.writes Tiny.vars) [({ base := smallStore.start }, [])] ops = 12 ∧
      ((run keepingVersions [({ base := smallStore.start }, [])] ops).map fun p =>
          (List.range 4).map (p.1.look smallStore)) =
        (run rightStep (OnCells.begin smallStore) ops).map fun b => (List.range 4).map (b.look smallStore) := by
  decide +kernel

/-- An alternative goes on with a version, and the branch keeps its own. -/
def notTakingOver (b : Small) (op : Op ℕ Tiny) : Small × List Small :=
  match op with
  | .detach i => ({ b with left := b.left.eraseIdx i }, (rightStep b op).2)
  | _ => rightStep b op

/-- Three alternatives go on as soon as they are left. The four variables are written once, and not once for each. -/
theorem version_not_taken_over :
    let ops : Ops := alone (four ++ [.leave, .detach 0, .leave, .detach 0, .leave, .detach 0])
    written rightStep ops = 4 ∧ written notTakingOver ops = 12 := by
  decide +kernel

/-- Four variables and three alternatives. If the alternatives go on by themselves when the four variables have been
bound, each of them makes the branch write out four entries. If each goes on as soon as it is left, the four
variables are written once. -/
theorem later_costs_more :
    let makes : List (Op ℕ Tiny) := (List.range 4).map .make
    let binds : List (Op ℕ Tiny) := (List.range 4).map fun x => .bind x (.num 7)
    written rightStep (alone (makes ++ [.leave, .leave, .leave] ++ binds ++ [.detach 0, .detach 0, .detach 0])) = 12 ∧
      written rightStep (alone (makes ++ [.leave, .detach 0, .leave, .detach 0, .leave, .detach 0] ++ binds)) = 4 := by
  decide +kernel

/-- **Each price is paid by some run.** Two entries for a variable: it is written, goes, and is taken out. Two for a
binding: it is written, undone, and the variable is written again. Two for a change since an alternative was left
that goes on by itself: the variable is written as the alternative has it, and then again as the branch has it. -/
theorem each_price_is_paid :
    written rightStep (alone [.leave, .make 0, .escape (.num 0), .back, .escape (.num 0)]) = 2 ∧
      written rightStep (alone [.make 0, .escape (.num 0), .leave, .bind 0 (.num 1), .escape (.num 0), .back,
        .escape (.num 0)]) = 1 + 2 ∧
      written rightStep (alone [.make 0, .escape (.num 0), .leave, .bind 0 (.num 1), .escape (.num 0),
        .escape (.num 0)]) = 1 + 1 ∧
      written rightStep (alone [.make 0, .escape (.num 0), .leave, .bind 0 (.num 1), .escape (.num 0), .detach 0,
        .escape (.num 0)]) = 1 + 1 + 2 := by
  decide +kernel

/-- **Both bounds on the tree of frames are reached.** Two lowest nodes with one frame each below one node, all frames
marked: three nodes for two frames. And two lowest nodes with two frames each, one frame marked: the two nodes on the
way down to it. -/
theorem tree_bounds_are_reached :
    let all : FrameTree := .inner (.lowest true []) (.lowest true []) .none
    let one : FrameTree := .inner (.lowest false [true]) (.lowest false [false]) .none
    all.above + 1 = 2 * all.frames ∧ all.frames = 2 ∧ one.above = one.height * one.marked ∧ one.marked = 1 := by
  simp [FrameTree.above, FrameTree.frames, FrameTree.height, FrameTree.marked, FrameTrees.above,
    FrameTrees.frames, FrameTrees.height, FrameTrees.marked]

/-! ## Going back behind looks, and a run that begins with bindings of its caller -/

/-- The variable 0 has the value 1 when an alternative is left. After that it becomes 2, somebody looks, an inner
alternative is left and goes on by itself with this 2, another one is left, the variable becomes 3 and a new variable
gets the value 4, somebody looks. Then the branch goes back twice. It finds the 1 again and not the new variable, and
so does whoever looks now. The other three keep what they have. -/
theorem behind_two_looks :
    let later : Ops := [(0, .bind 0 (.num 2)), (0, .escape (.var 0)), (0, .leave), (0, .detach 0), (0, .leave),
      (0, .bind 0 (.num 3)), (0, .make 1), (0, .bind 1 (.num 4)), (0, .escape (.pair (.var 0) (.var 1)))]
    let ops : Ops := [(0, .make 0), (0, .bind 0 (.num 1)), (0, .leave)] ++ later ++ [(0, .back), (0, .back)]
    newerAfter 0 later 0 = some 1 ∧
      reads rightStep ops 0 0 = some (some (.num 1)) ∧ reads rightStep ops 0 1 = none ∧
      reads rightStep (ops ++ [(0, .escape (.var 0))]) 4 0 = some (some (.num 1)) ∧
      [1, 2, 3].map (fun i => reads rightStep ops i 0) =
        [some (some (.num 2)), some (some (.num 2)), some (some (.num 3))] ∧
      reads rightStep ops 3 1 = some (some (.num 4)) := by
  decide +kernel

/-- The caller has the variable 0 bound to the pair of 1 and 2, and these two are free. His version has a variable 9,
too, that is none of the goal. -/
abbrev callers : List (ℕ × Option Tiny) :=
  [(0, some (.pair (.var 1) (.var 2))), (1, none), (2, none), (9, some (.num 0))]

/-- What the goal has of it. -/
abbrev openGoal : Env ℕ Tiny := ⟨[2, 1, 0], fun x => (smallStore.find callers x).join⟩

/-- The version fits. So `an_open_goal_reads_its_own` speaks of this run. -/
theorem callers_fit : Fits smallStore callers (fun _ => False) openGoal := by
  intro x known _
  have : ∀ x ∈ openGoal.known, smallStore.find callers x = some (openGoal.value x) := by decide +kernel
  exact this x known

/-- The run binds 1, leaves an alternative, binds 2, somebody looks, and it goes back. It reads as with an environment
of its own. The version of the look has the goal's variables and, as before, the 9 (`size_from_a_version`). -/
theorem an_open_goal :
    let ops : Ops := [(0, .bind 1 (.num 5)), (0, .leave), (0, .bind 2 (.num 6)), (0, .escape (.var 0)), (0, .back)]
    let after := run rightStep [.fromVersion openGoal.known callers] ops
    (List.map (ask (OnCells.look smallStore) after 0) [0, 1, 2, 9] =
        [some (some (.pair (.var 1) (.var 2))), some (some (.num 5)), some none, none]) ∧
      (List.map (ask (OnCells.look smallStore) after 1) [0, 1, 2, 9] =
        [some (some (.pair (.var 1) (.var 2))), some (some (.num 5)), some (some (.num 6)), none]) ∧
      after[1]?.map (fun b => smallStore.find b.base 9) = some (some (some (.num 0))) := by
  decide +kernel

end Mettapedia.Machines.VariableCells.Controls
