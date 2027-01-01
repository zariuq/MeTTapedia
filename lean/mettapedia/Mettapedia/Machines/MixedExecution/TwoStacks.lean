module

public import Mathlib.Data.Option.Basic
public import Mathlib.Tactic

/-!
# Two stacks that stay in step

Two machines work on one program: a fast one and a general evaluator. Each keeps the alternatives that
it has left on a stack of its own. If somebody goes back, it has to be to the newest alternative of all,
whichever stack it lies on. If somebody makes a cut, everything newer than the place of the cut has to go,
from both stacks.

`OneStack` is what is meant: all alternatives on one stack, each with the machine that goes on there.
`TwoStacks` is what is done. The stacks know of each other by **borders**. When the running machine lets
the other one go on, and has left something behind, it puts a border on its own stack, which notes *the
height of the other stack at this moment*. This is so in both directions: if the fast machine hands a goal
over, and if the general evaluator comes back with an answer.

* **Going back** (`TwoStacks.newest`): the running machine goes on with its newest place. But if its stack is
  as high as the border on top of the other stack says, then nothing is left that it has made since it
  began to run; the border goes, and the other machine goes back.
* **A cut** (`TwoStacks.dropTo`): the machine that makes the cut goes down its own stack to the place of the
  cut. If it passes borders on the way, the other stack goes down to the height that the **oldest** of them
  notes. If it passes none, the other stack stays as it is.
* **The last answer** (`TwoStacks.pass`): if a machine lets the other one go on and has left nothing behind,
  it puts no border, and takes the other one's border away.

## What is proved

`InStep t places`: the two stacks `t` hold the alternatives `places`, which are those of one stack. It holds in
the beginning, and every operation keeps it:

* **`InStep.goBack`, `InStep.nothing`**: who goes back on two stacks finds the newest alternative of all, and
  the machine to which it belongs goes on; and he finds none only if there is none.
* **`InStep.cut`**: a cut on two stacks finds the place that it finds on one, and takes away what it takes
  away on one, whichever machine makes it, and however often the machines have changed in between.
* `InStep.change`: a place may be changed where it lies.
* `InStep.pass`: the other machine goes on, with a border or, after the last answer, without.
* `InStep.holds`: each stack holds just the places of its machine, in their order.

`Controls`: a `once` across two goals that were handed over, the same the other way round, and what goes
wrong with the height of the newest border instead of the oldest.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

/-- The two machines. -/
inductive Side where
  | fast
  | general
  deriving DecidableEq, Repr

/-- The other one. -/
def Side.other : Side → Side
  | .fast => .general
  | .general => .fast

variable {W : Type*}

/-! ## One stack -/

/-- **One stack of alternatives**, the newest first. Each place says which machine goes on there. -/
structure OneStack (W : Type*) where
  running : Side
  places : List (Side × W)
  deriving DecidableEq

namespace OneStack

/-- The running machine puts something on the stack. -/
def put (x : W) (o : OneStack W) : OneStack W := ⟨o.running, (o.running, x) :: o.places⟩

/-- The other machine goes on. -/
def pass (o : OneStack W) : OneStack W := ⟨o.running.other, o.places⟩

/-- The newest place, and what is then left. The machine to which it belongs goes on. -/
def newest (o : OneStack W) : Option (W × OneStack W) :=
  match o.places with
  | [] => none
  | (s, x) :: rest => some (x, ⟨s, rest⟩)

/-- The newest place of the machine `s` that passes the test, and what lies below it. -/
def searchFor (s : Side) (test : W → Bool) : List (Side × W) → Option (W × List (Side × W))
  | [] => none
  | (s', x) :: rest => if s' = s ∧ test x then some (x, rest) else searchFor s test rest

/-- **A cut**: the running machine looks for its newest place that passes the test. This place and all that
is newer goes. -/
def dropTo (test : W → Bool) (o : OneStack W) : Option (W × OneStack W) :=
  (searchFor o.running test o.places).map fun found => (found.1, ⟨o.running, found.2⟩)

/-- Change the newest place of the machine `s` that passes the test, where it lies. -/
def changeFirst (s : Side) (test : W → Bool) (f : W → W) : List (Side × W) → List (Side × W)
  | [] => []
  | (s', x) :: rest =>
      if s' = s ∧ test x then (s', f x) :: rest else (s', x) :: changeFirst s test f rest

/-- The running machine changes something that it has put on the stack. -/
def change (test : W → Bool) (f : W → W) (o : OneStack W) : OneStack W :=
  ⟨o.running, changeFirst o.running test f o.places⟩

end OneStack

/-! ## Two stacks -/

/-- A place on the stack of one of the two machines. -/
inductive Place (W : Type*) where
  /-- Something of its own. -/
  | own (x : W)
  /-- Here the other machine went on, and its stack had this height. -/
  | border (height : ℕ)
  deriving DecidableEq, Repr

/-- **Two stacks**: that of the running machine, and that of the other one, the newest places first. -/
structure TwoStacks (W : Type*) where
  running : Side
  mine : List (Place W)
  theirs : List (Place W)
  deriving DecidableEq

/-- The lowest `h` places. -/
def lowest {Y : Type*} (h : ℕ) (places : List Y) : List Y := places.drop (places.length - h)

namespace TwoStacks

/-- The running machine puts something on its stack. -/
def put (x : W) (t : TwoStacks W) : TwoStacks W := ⟨t.running, .own x :: t.mine, t.theirs⟩

/-- The other machine goes on, and a border stays with the height of its stack. -/
def leave (t : TwoStacks W) : TwoStacks W :=
  ⟨t.running.other, t.theirs, .border t.theirs.length :: t.mine⟩

/-- Has the running machine left nothing since it began to run? Then its stack is as high as the border on
top of the other stack says, and this gives what is below that border. -/
def nothingLeft (t : TwoStacks W) : Option (List (Place W)) :=
  match t.theirs with
  | .border b :: theirs => if t.mine.length = b then some theirs else none
  | _ => none

/-- **The other machine goes on.** If the running one has left nothing, no border stays, and that of the
other machine goes. -/
def pass (t : TwoStacks W) : TwoStacks W :=
  match t.nothingLeft with
  | some theirs => ⟨t.running.other, theirs, t.mine⟩
  | none => t.leave

/-- The newest place, by at most `n` changes of the running machine. -/
def newestWithin : ℕ → TwoStacks W → Option (W × TwoStacks W)
  | 0, _ => none
  | n + 1, t =>
      match t.nothingLeft with
      | some theirs => newestWithin n ⟨t.running.other, theirs, t.mine⟩
      | none =>
          match t.mine with
          | .own x :: mine => some (x, ⟨t.running, mine, t.theirs⟩)
          | _ => none

/-- **Going back.** The running machine goes on with its newest place. If it has left nothing since it began
to run, the other machine goes back. -/
def newest (t : TwoStacks W) : Option (W × TwoStacks W) :=
  newestWithin (t.mine.length + t.theirs.length + 1) t

/-- Look down a stack for the newest place that passes the test: this place, what lies below it, and the
height noted in the oldest border above it, if there is one. -/
def searchFor (test : W → Bool) : List (Place W) → Option (W × List (Place W) × Option ℕ)
  | [] => none
  | .own x :: rest => if test x then some (x, rest, none) else searchFor test rest
  | .border h :: rest => (searchFor test rest).map fun found =>
      (found.1, found.2.1, some (found.2.2.getD h))

/-- **A cut that may go across the border.** The running machine looks down its own stack. This place and
all that is newer goes. The other stack goes down to the height noted in the oldest border that has gone;
if none has gone, it stays. -/
def dropTo (test : W → Bool) (t : TwoStacks W) : Option (W × TwoStacks W) :=
  (searchFor test t.mine).map fun found =>
    (found.1, ⟨t.running, found.2.1, found.2.2.elim t.theirs fun h => lowest h t.theirs⟩)

/-- Change the newest place that passes the test, where it lies. -/
def changeFirst (test : W → Bool) (f : W → W) : List (Place W) → List (Place W)
  | [] => []
  | .own x :: rest => if test x then .own (f x) :: rest else .own x :: changeFirst test f rest
  | .border h :: rest => .border h :: changeFirst test f rest

/-- The running machine changes something that it has put on its stack. -/
def change (test : W → Bool) (f : W → W) (t : TwoStacks W) : TwoStacks W :=
  ⟨t.running, changeFirst test f t.mine, t.theirs⟩

end TwoStacks

/-- **The two stacks are in step with the one**: both come about by the same steps, in which the running
machine puts something on its stack, or lets the other one go on. -/
inductive InStep : TwoStacks W → List (Side × W) → Prop
  | empty (s : Side) : InStep ⟨s, [], []⟩ []
  | put {s : Side} {mine theirs : List (Place W)} {places : List (Side × W)} (x : W) :
      InStep ⟨s, mine, theirs⟩ places → InStep ⟨s, .own x :: mine, theirs⟩ ((s, x) :: places)
  | leave {s : Side} {mine theirs : List (Place W)} {places : List (Side × W)} :
      InStep ⟨s, mine, theirs⟩ places →
        InStep ⟨s.other, theirs, .border theirs.length :: mine⟩ places

/-! ## Every operation keeps the two in step -/

@[simp] theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl

theorem Side.ne_other (s : Side) : s ≠ s.other := by cases s <;> decide

theorem lowest_all {Y : Type*} (places : List Y) : lowest places.length places = places := by
  simp [lowest]

theorem lowest_cons {Y : Type*} {h : ℕ} {places : List Y} (y : Y) (le : h ≤ places.length) :
    lowest h (y :: places) = lowest h places := by
  rw [lowest, List.length_cons, Nat.succ_sub le]
  rfl

theorem length_lowest {Y : Type*} {h : ℕ} {places : List Y} (le : h ≤ places.length) :
    (lowest h places).length = h := by
  rw [lowest, List.length_drop]
  omega

namespace InStep

/-- The running machine has at least what it had when the other one let it go on. -/
theorem atLeast {t : TwoStacks W} {places : List (Side × W)} (step : InStep t places) :
    ∀ b rest, t.theirs = .border b :: rest → b ≤ t.mine.length := by
  induction step with
  | empty s => exact fun _ _ none => nomatch none
  | put x _ ih => exact fun b rest top => Nat.le_succ_of_le (ih b rest top)
  | leave _ _ =>
      intro b rest top
      obtain ⟨same, -⟩ := List.cons.inj top
      cases same
      exact le_rfl

theorem nothingLeft_put {s : Side} {mine theirs : List (Place W)} {places : List (Side × W)} (x : W)
    (step : InStep ⟨s, mine, theirs⟩ places) :
    TwoStacks.nothingLeft ⟨s, .own x :: mine, theirs⟩ = none := by
  have least := step.atLeast
  rcases theirs with _ | ⟨_ | b, theirs⟩
  · rfl
  · rfl
  · have := least b theirs rfl
    simp only [TwoStacks.nothingLeft, List.length_cons]
    exact ite_eq_right (by dsimp only at this; omega)

theorem nothingLeft_leave (s : Side) (mine theirs : List (Place W)) :
    TwoStacks.nothingLeft ⟨s, theirs, .border theirs.length :: mine⟩ = some mine :=
  ite_eq_left rfl

/-- **The other machine goes on**, with a border or without. -/
theorem pass {t : TwoStacks W} {places : List (Side × W)} (step : InStep t places) :
    InStep t.pass places := by
  cases step with
  | empty s => exact .leave (.empty s)
  | put x step =>
      rw [TwoStacks.pass, nothingLeft_put x step]
      exact .leave (.put x step)
  | leave step =>
      rw [TwoStacks.pass, nothingLeft_leave]
      simpa only [Side.other_other] using step

theorem newestWithin {t : TwoStacks W} {places : List (Side × W)} (step : InStep t places) :
    ∀ n, t.mine.length + t.theirs.length < n →
      match (generalizing := false) places with
      | [] => t.newestWithin n = none
      | (s, x) :: rest => ∃ t', t.newestWithin n = some (x, t') ∧ t'.running = s ∧ InStep t' rest := by
  induction step with
  | empty s =>
      rintro (_ | n) more
      · omega
      · rfl
  | @put s mine theirs places x step _ =>
      rintro (_ | n) more
      · omega
      · refine ⟨⟨s, mine, theirs⟩, ?_, rfl, step⟩
        rw [TwoStacks.newestWithin, nothingLeft_put x step]
  | @leave s mine theirs places step ih =>
      rintro (_ | n) more
      · omega
      · simp only [List.length_cons] at more
        have before := ih n (by dsimp only; omega)
        have same : TwoStacks.newestWithin (n + 1) ⟨s.other, theirs, .border theirs.length :: mine⟩ =
            TwoStacks.newestWithin n ⟨s, mine, theirs⟩ := by
          rw [TwoStacks.newestWithin, nothingLeft_leave]
          simp only [Side.other_other]
        rw [same]
        exact before

/-- **Going back finds the newest alternative of all**, and the machine to which it belongs goes on. -/
theorem goBack {t : TwoStacks W} {s : Side} {x : W} {places : List (Side × W)}
    (step : InStep t ((s, x) :: places)) :
    ∃ t', t.newest = some (x, t') ∧ t'.running = s ∧ InStep t' places :=
  step.newestWithin _ (Nat.lt_succ_self _)

/-- Nothing is found only if nothing is there. -/
theorem nothing {t : TwoStacks W} (step : InStep t []) : t.newest = none :=
  step.newestWithin _ (Nat.lt_succ_self _)

/-- What a cut finds and leaves, if the running machine makes it, and if the other one does. -/
theorem searchFor {t : TwoStacks W} {places : List (Side × W)} (step : InStep t places)
    (test : W → Bool) :
    (match OneStack.searchFor t.running test places with
      | none => TwoStacks.searchFor test t.mine = none
      | some (x, older) => ∃ below height, TwoStacks.searchFor test t.mine = some (x, below, height) ∧
          (∀ h, height = some h → h ≤ t.theirs.length) ∧
            InStep ⟨t.running, below, height.elim t.theirs fun h => lowest h t.theirs⟩ older) ∧
    match OneStack.searchFor t.running.other test places with
      | none => TwoStacks.searchFor test t.theirs = none
      | some (x, older) => ∃ below h, TwoStacks.searchFor test t.theirs = some (x, below, some h) ∧
          h ≤ t.mine.length ∧ InStep ⟨t.running.other, below, lowest h t.mine⟩ older := by
  induction step with
  | empty s => exact ⟨rfl, rfl⟩
  | @put s mine theirs places x step ih =>
      obtain ⟨ih, ih'⟩ := ih
      dsimp only at ih ih' ⊢
      refine ⟨?_, ?_⟩
      · cases found : test x with
        | true =>
            simp only [OneStack.searchFor, TwoStacks.searchFor, found, and_self, ite_true]
            exact ⟨mine, none, rfl, (fun _ no => nomatch no), step⟩
        | false =>
            simp only [OneStack.searchFor, TwoStacks.searchFor, found, Bool.false_eq_true, and_false,
              ite_false]
            exact ih
      · simp only [OneStack.searchFor, s.ne_other, false_and, ite_false]
        cases found : OneStack.searchFor s.other test places with
        | none =>
            rw [found] at ih'
            exact ih'
        | some there =>
            rw [found] at ih'
            obtain ⟨below, h, search, le, step'⟩ := ih'
            exact ⟨below, h, search, Nat.le_succ_of_le le, by rwa [lowest_cons _ le]⟩
  | @leave s mine theirs places step ih =>
      obtain ⟨ih, ih'⟩ := ih
      dsimp only at ih ih' ⊢
      refine ⟨?_, ?_⟩
      · cases found : OneStack.searchFor s.other test places with
        | none =>
            rw [found] at ih'
            exact ih'
        | some there =>
            rw [found] at ih'
            obtain ⟨below, h, search, le, step'⟩ := ih'
            refine ⟨below, some h, search, ?_, ?_⟩
            · intro h' same
              cases same
              exact Nat.le_succ_of_le le
            · simp only [Option.elim_some]
              rwa [lowest_cons _ le]
      · rw [Side.other_other]
        cases found : OneStack.searchFor s test places with
        | none =>
            rw [found] at ih
            simp only [TwoStacks.searchFor, ih, Option.map_none]
        | some there =>
            rw [found] at ih
            obtain ⟨below, height, search, le, step'⟩ := ih
            refine ⟨below, height.getD theirs.length, ?_, ?_, ?_⟩
            · simp only [TwoStacks.searchFor, search, Option.map_some]
            · cases height with
              | none => exact le_rfl
              | some h => exact le h rfl
            · cases height with
              | none => simpa only [Option.getD_none, Option.elim_none, lowest_all] using step'
              | some h => exact step'

/-- **A cut across the border.** A machine that makes a cut on two stacks finds the place that it would
find on one, and afterwards the two stacks hold what is older than this place, and nothing else. -/
theorem cut {t : TwoStacks W} {places : List (Side × W)} (step : InStep t places) (test : W → Bool) :
    match OneStack.searchFor t.running test places with
    | none => t.dropTo test = none
    | some (x, older) =>
        ∃ t', t.dropTo test = some (x, t') ∧ t'.running = t.running ∧ InStep t' older := by
  have found := (step.searchFor test).1
  cases one : OneStack.searchFor t.running test places with
  | none =>
      rw [one] at found
      simp only [TwoStacks.dropTo, found, Option.map_none]
  | some there =>
      rw [one] at found
      obtain ⟨below, height, search, -, step'⟩ := found
      exact ⟨⟨t.running, below, height.elim t.theirs fun h => lowest h t.theirs⟩,
        by simp only [TwoStacks.dropTo, search, Option.map_some], rfl, step'⟩

theorem length_changeFirst (test : W → Bool) (f : W → W) (places : List (Place W)) :
    (TwoStacks.changeFirst test f places).length = places.length := by
  induction places with
  | nil => rfl
  | cons p rest ih =>
      cases p with
      | border h => simp only [TwoStacks.changeFirst, List.length_cons, ih]
      | own x =>
          simp only [TwoStacks.changeFirst]
          split
          · rfl
          · simp only [List.length_cons, ih]

/-- A place may be changed where it lies, by the running machine or by the other one. -/
theorem changeFirst {t : TwoStacks W} {places : List (Side × W)} (step : InStep t places)
    (test : W → Bool) (f : W → W) :
    InStep ⟨t.running, TwoStacks.changeFirst test f t.mine, t.theirs⟩
        (OneStack.changeFirst t.running test f places) ∧
      InStep ⟨t.running, t.mine, TwoStacks.changeFirst test f t.theirs⟩
        (OneStack.changeFirst t.running.other test f places) := by
  induction step with
  | empty s => exact ⟨.empty s, .empty s⟩
  | @put s mine theirs places x step ih =>
      dsimp only at ih ⊢
      refine ⟨?_, ?_⟩
      · cases found : test x with
        | true =>
            simp only [OneStack.changeFirst, TwoStacks.changeFirst, found, and_self, ite_true]
            exact .put (f x) step
        | false =>
            simp only [OneStack.changeFirst, TwoStacks.changeFirst, found, Bool.false_eq_true,
              and_false, ite_false]
            exact .put x ih.1
      · simp only [OneStack.changeFirst, s.ne_other, false_and, ite_false]
        exact .put x ih.2
  | @leave s mine theirs places step ih =>
      dsimp only at ih ⊢
      refine ⟨?_, ?_⟩
      · have changed := InStep.leave ih.2
        rwa [length_changeFirst] at changed
      · rw [Side.other_other]
        exact .leave ih.1

/-- **A place is changed where it lies**, and all that waits above it stays. -/
theorem change {t : TwoStacks W} {places : List (Side × W)} (step : InStep t places)
    (test : W → Bool) (f : W → W) :
    InStep (t.change test f) (OneStack.changeFirst t.running test f places) :=
  (step.changeFirst test f).1

/-- The places of one of the two machines, among all. -/
def ofSide (s : Side) (places : List (Side × W)) : List W :=
  places.filterMap fun p => if p.1 = s then some p.2 else none

/-- What a machine has put on its own stack. -/
def owned (places : List (Place W)) : List W :=
  places.filterMap fun
    | .own x => some x
    | .border _ => none

/-- Each stack holds the places of its machine, in their order. -/
theorem holds {t : TwoStacks W} {places : List (Side × W)} (step : InStep t places) :
    owned t.mine = ofSide t.running places ∧ owned t.theirs = ofSide t.running.other places := by
  induction step with
  | empty s => exact ⟨rfl, rfl⟩
  | @put s mine theirs places x _ ih =>
      dsimp only at ih ⊢
      refine ⟨?_, ?_⟩
      · have here : owned (.own x :: mine) = x :: owned mine := rfl
        rw [here, ih.1]
        simp [ofSide]
      · rw [ih.2]
        simp [ofSide, s.ne_other]
  | @leave s mine theirs places _ ih =>
      dsimp only at ih ⊢
      exact ⟨ih.2, by rw [Side.other_other]; exact ih.1⟩

end InStep

/-! ## Controls -/

namespace Controls

/-- The fast machine has the alternative `0`, and begins a `once` (the place `1`). It hands over a goal. The
general evaluator answers, and has left the alternative `2`. The fast machine leaves the alternative `3`, and
hands over another goal, whose evaluation has left `4` when it answers. -/
def twoGoals : TwoStacks ℕ :=
  ((((((⟨.fast, [], []⟩ : TwoStacks ℕ).put 0).put 1).pass.put 2).pass.put 3).pass.put 4).pass

/-- The same on one stack. -/
def twoGoalsOnOne : OneStack ℕ :=
  ((((((⟨.fast, []⟩ : OneStack ℕ).put 0).put 1).pass.put 2).pass.put 3).pass.put 4).pass

theorem twoGoals_inStep : InStep twoGoals twoGoalsOnOne.places :=
  (((((((InStep.empty Side.fast).put 0).put 1).pass.put 2).pass.put 3).pass.put 4)).pass

/-- **The two stacks**: the borders of the fast one note the heights 0 and 2, those of the general one 3 and
5. -/
theorem twoGoals_stacks : twoGoals =
    ⟨.fast, [.border 2, .own 3, .border 0, .own 1, .own 0], [.border 5, .own 4, .border 3, .own 2]⟩ := by
  decide

/-- **The `once` takes its answer**: on both stacks only what is older is left. That is one place, the
alternative `0`. -/
theorem once_across : twoGoals.dropTo (· == 1) = some (1, ⟨.fast, [.own 0], []⟩) ∧
    twoGoalsOnOne.dropTo (· == 1) = some (1, ⟨.fast, [(.fast, 0)]⟩) := by
  decide

/-- **With the height of the newest border**, 2, two places of the general evaluator stay, although they are
newer than the `once`. Its next alternative would be `2`, which the `once` has dropped. -/
theorem newest_border_is_wrong : lowest 2 twoGoals.theirs = [.border 3, .own 2] ∧
    (⟨.fast, [.own 0], [.border 3, .own 2]⟩ : TwoStacks ℕ).pass.newest ≠
      (⟨.fast, [.own 0], []⟩ : TwoStacks ℕ).pass.newest := by
  decide

/-- **The reverse**: the general evaluator has a `once` (the place `1`) around a goal that the fast machine
does, which has left the alternative `2` when it answers. -/
def fastInside : TwoStacks ℕ :=
  (((⟨.general, [], []⟩ : TwoStacks ℕ).put 0).put 1).pass.put 2 |>.pass

/-- When the `once` takes the answer, the alternative of the fast machine goes. -/
theorem once_drops_fast : fastInside = ⟨.general, [.border 0, .own 1, .own 0], [.border 3, .own 2]⟩ ∧
    fastInside.dropTo (· == 1) = some (1, ⟨.general, [.own 0], []⟩) := by
  decide

/-- **After the last answer nothing stays.** The fast machine hands a goal over, which answers once and leaves
nothing. Then the fast machine is as before, and its newest alternative is its own. -/
theorem last_answer : ((⟨.fast, [.own 0], []⟩ : TwoStacks ℕ).pass).pass = ⟨.fast, [.own 0], []⟩ := by
  decide

/-- If the border stays all the same, nothing goes wrong: who comes back to it finds that nothing is
left. -/
theorem border_may_stay : ((⟨.fast, [.own 0], []⟩ : TwoStacks ℕ).leave).leave.newest =
    some (0, ⟨.fast, [], []⟩) := by
  decide

end Controls

end Mettapedia.Machines.MixedExecution
