module

public import Mettapedia.Machines.VersionedValidation.WholeRuns

/-!
# Calls that remember, and what goes wrong otherwise

A small machine that runs the calls of a program with nested calls, changes of its own equations and
transactions. A call reads twice: when it is reached, whether its name is a function, and when its arguments
have run, which equations there are. `Machines.VersionedValidation.WholeRuns` applies to it
(`calls_that_share`), so every program shows the same as if each call read everything anew.

Then one condition after the other is dropped, each time with a program that shows something else:

* `read_only_when_reached`: the equations are read when the call is reached, and not again after its
  arguments;
* `changed_in_place`: a new decision is written into a record that a call is still going through;
* `lost_in_place`: the same, where the outer call loses an answer;
* `not_counted_for_new_names`: the counters tell only of changes of names that have equations;
* `counters_go_back`: the counters go back when a transaction is undone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation.WholeRunControls

open ReadOnlyQuery Deciding

/-- The two moments at which a call reads. -/
inductive Moment where
  | reached
  | entered
  deriving DecidableEq

/-- What a program does. Names are numbers. The equations of a name are the answers that they give. -/
inductive Act where
  /-- A call of `f` is reached. -/
  | reach (f : ℕ)
  /-- The arguments of the newest call have run, and it is entered. -/
  | enter (f : ℕ)
  /-- The equation `i` gives its answer, for the call that is the `use`-th from the newest. -/
  | next (use i : ℕ)
  /-- The newest call has nothing more to give. -/
  | leave
  /-- From now on `f` has these equations. -/
  | write (f : ℕ) (equations : List ℕ)
  /-- A transaction begins. -/
  | mark
  /-- It is undone. -/
  | undo

/-- What can be seen: an answer, or a call of a name that is no function, as data. -/
inductive Seen where
  | answer (n : ℕ)
  | data (f : ℕ)
  deriving DecidableEq

/-- Where the program stands. -/
structure State where
  todo : List Act
  equations : ℕ → List ℕ
  counters : ℕ → ℕ
  marked : Option ((ℕ → List ℕ) × (ℕ → ℕ))
  shown : List Seen

/-- What a machine may do wrong. -/
structure Kind where
  /-- The equations are read again when the arguments have run. -/
  twice : Bool := true
  /-- Changes of a name without equations are counted, too. -/
  newNames : Bool := true
  /-- When a transaction is undone, the counters go forward, too. -/
  forward : Bool := true

/-- A call reads the equations of its name, at both moments. -/
def reads : Deciding State ℕ (List ℕ) ℕ fun _ : ℕ × Moment => List ℕ where
  store s := s.equations
  asks p := .read p.1 .pure
  cls f := f
  counter s := s.counters

/-- One step. -/
def pace (kind : Kind) (s : State) (held : List ((_ : ℕ × Moment) × List ℕ)) :
    Option (Pace State (ℕ × Moment)) :=
  let all := List.range held.length
  match s.todo with
  | [] => none
  | .reach f :: todo => some (.decides (f, .reached) { s with todo } all)
  | .enter f :: todo =>
      match held with
      | ⟨_, []⟩ :: _ => some (.goes { s with todo, shown := s.shown ++ [.data f] } all.tail)
      | _ => some (if kind.twice then .decides (f, .entered) { s with todo } all.tail
          else .goes { s with todo } all)
  | .next use i :: todo =>
      let found := (held[use]?).bind fun d => d.2[i]?
      some (.goes { s with todo, shown := s.shown ++ found.toList.map .answer } all)
  | .leave :: todo => some (.goes { s with todo } all.tail)
  | .write f equations :: todo =>
      let counted := kind.newNames || !(s.equations f).isEmpty
      some (.goes { s with
        todo
        equations := Function.update s.equations f equations
        counters := Function.update s.counters f (s.counters f + if counted then 1 else 0) } all)
  | .mark :: todo => some (.goes { s with todo, marked := some (s.equations, s.counters) } all)
  | .undo :: todo =>
      match s.marked with
      | none => some (.goes { s with todo } all)
      | some (equations, counters) => some (.goes { s with
          todo, equations, marked := none
          counters := if kind.forward then fun f => s.counters f + 1 else counters } all)

/-- **The right machine counts every change.** -/
theorem all_told {s : State} {held : List ((_ : ℕ × Moment) × List ℕ)} {act : Pace State (ℕ × Moment)}
    (does : pace {} s held = some act) : reads.Told s act.state := by
  have same {t : State} (equations : t.equations = s.equations) (counters : t.counters = s.counters) :
      reads.Told s t :=
    ⟨fun k => (congrFun counters k).ge, fun key changed => absurd (congrFun equations key) changed⟩
  unfold pace at does
  dsimp only at does
  split at does
  · cases does
  · cases does; exact same rfl rfl
  · split at does <;> cases does <;> exact same rfl rfl
  · cases does; exact same rfl rfl
  · cases does; exact same rfl rfl
  · next f equations todo _ =>
      cases does
      refine ⟨fun k => ?_, fun key changed => ?_⟩
      · by_cases here : k = f
        · subst here; simp [reads, Pace.state]
        · simp [reads, Pace.state, Function.update_of_ne here]
      · have here : key = f := by
          by_contra other
          exact changed (by simp [reads, Pace.state, Function.update_of_ne other])
        subst here
        simp [reads, Pace.state]
  · cases does; exact same rfl rfl
  · split at does
    · cases does; exact same rfl rfl
    · cases does
      exact ⟨fun _ => Nat.le_succ _, fun _ _ => Nat.lt_succ_self _⟩

/-- The program in the beginning. -/
def begin (todo : List Act) (equations : ℕ → List ℕ) : Shelf State ℕ fun _ : ℕ × Moment => List ℕ :=
  ⟨⟨todo, equations, fun _ => 0, none, []⟩, [], fun _ _ => none, fun _ => none⟩

/-- **Every program shows the same**, whether its calls share what they remember or read everything anew. A
record is written over as soon as no call goes through it, and freed as soon as nobody needs it. -/
theorem calls_that_share (todo : List Act) (equations : ℕ → List ℕ) (n : ℕ) :
    ((reads.sharing (pace {}) State.shown Shelf.inPlaceIfUnused Shelf.sweep).run n
        (begin todo equations)).map Shelf.view =
      (reads.owning State.shown (pace {})).run n (begin todo equations).view :=
  reads.sharing_runs_like_owning (pace {}) State.shown (fun _ _ _ => all_told)
    Shelf.inPlaceIfUnused_free Shelf.sweep_tidy n
    ⟨(fun _ inside => nomatch inside), (fun _ _ _ newest => nomatch newest)⟩

/-- What a program shows, on a machine whose calls share what they remember. -/
def shows (todo : List Act) (equations : ℕ → List ℕ) (kind : Kind := {})
    (room : Shelf State ℕ (fun _ : ℕ × Moment => List ℕ) → ℕ × Moment → ℕ := Shelf.inPlaceIfUnused) :
    Option (List Seen) :=
  ((reads.sharing (pace kind) State.shown room Shelf.sweep).run todo.length (begin todo equations)).map
    fun x => x.state.shown

/-- How many decisions are made anew. -/
def decided : ℕ → Shelf State ℕ (fun _ : ℕ × Moment => List ℕ) → ℕ
  | 0, _ => 0
  | n + 1, x =>
      (match pace {} x.state x.view.2 with
        | some (.decides p _ _) => if (reads.again x p).isNone then 1 else 0
        | _ => 0) +
      match (reads.sharing (pace {}) State.shown Shelf.inPlaceIfUnused Shelf.sweep).next x with
        | none => 0
        | some y => decided n y

/-- Only the name `f` has equations. -/
def only (f : ℕ) (equations : List ℕ) : ℕ → List ℕ := fun g => if g = f then equations else []

/-- Three calls of the same name read once at each of their two moments, and not six times. If the equations
are changed before the third call, both moments read once more. -/
theorem read_once :
    let call := [Act.reach 0, .enter 0, .next 0 0, .leave]
    decided 12 (begin (call ++ call ++ call) (only 0 [5])) = 2 ∧
      decided 13 (begin (call ++ call ++ .write 0 [6] :: call) (only 0 [5])) = 4 := by
  decide +kernel

/-- `(= (f $x) old)` and `(= (t) (f (add-atom &self (= (f $x) new))))`: here `old` is 1, and `new` is 2. The
call finds both equations, since it reads them when its argument has run. If they are read only when the call
is reached, `new` is missing. -/
theorem read_only_when_reached :
    let t := [Act.reach 0, .write 0 [1, 2], .enter 0, .next 0 0, .next 0 1, .leave]
    shows t (only 0 [1]) = some [.answer 1, .answer 2] ∧
      shows t (only 0 [1]) { twice := false } = some [.answer 1] := by
  decide +kernel

/-- `(= (t) (g (add-atom &self (= (g $x) now))))`, where `g` has no equation, called twice: the first call is
data, since this is read before the argument runs, and the second one finds two equations. -/
theorem function_or_data_when_reached :
    let first := [Act.reach 0, .write 0 [7], .enter 0]
    let second := [Act.reach 0, .write 0 [7, 7], .enter 0, .next 0 0, .next 0 1, .leave]
    shows (first ++ second) (only 0 []) = some [.data 0, .answer 7, .answer 7] := by
  decide +kernel

/-- `(= (color) red)`, `(= (color) blue)`: after the first answer of `(color)` the program adds
`(= (color) green)`, collects `(color)`, and then goes back for the second answer. Red, blue and green are 1, 2
and 3. The outer call goes on with the two equations that it has found. If the inner call writes what it has
read into the record that the outer one is still going through, the outer call gives `green`, too. -/
theorem changed_in_place :
    let t := [Act.reach 0, .enter 0, .next 0 0, .write 0 [1, 2, 3],
      .reach 0, .enter 0, .next 0 0, .next 0 1, .next 0 2, .leave, .next 0 1, .next 0 2, .leave]
    let right := [Seen.answer 1, .answer 1, .answer 2, .answer 3, .answer 2]
    shows t (only 0 [1, 2]) = some right ∧
      shows t (only 0 [1, 2]) (room := fun _ _ => 0) = some (right ++ [.answer 3]) := by
  decide +kernel

/-- And if the inner call finds fewer equations, the outer one loses an answer: `(= (color) blue)` is removed
after the first answer, and the outer call has still to give it. -/
theorem lost_in_place :
    let t := [Act.reach 0, .enter 0, .next 0 0, .write 0 [1],
      .reach 0, .enter 0, .next 0 0, .leave, .next 0 1, .leave]
    shows t (only 0 [1, 2]) = some [.answer 1, .answer 1, .answer 2] ∧
      shows t (only 0 [1, 2]) (room := fun _ _ => 0) = some [.answer 1, .answer 1] := by
  decide +kernel

/-- `(g 1)`, then `(= (g $x) now)` is added, then `(g 1)` again at the same place. That `g` has no equation is
something that was read. If only changes of names that have equations are counted, the second call is still
data. -/
theorem not_counted_for_new_names :
    let t := [Act.reach 0, .enter 0, .write 0 [7], .reach 0, .enter 0, .next 0 0, .leave]
    shows t (only 0 []) = some [.data 0, .answer 7] ∧
      shows t (only 0 []) { newNames := false } = some [.data 0, .data 0] := by
  decide +kernel

/-- A transaction gives `f` another equation, calls it and is undone; after it `f` gets a third one. If the
counters go back with the transaction, they come to the same number again with other equations, and the call
gives what was right inside the transaction. -/
theorem counters_go_back :
    let call := [Act.reach 0, .enter 0, .next 0 0, .leave]
    let t := call ++ .mark :: .write 0 [2] :: call ++ .undo :: .write 0 [3] :: call
    shows t (only 0 [1]) = some [.answer 1, .answer 2, .answer 3] ∧
      shows t (only 0 [1]) { forward := false } = some [.answer 1, .answer 2, .answer 2] := by
  decide +kernel

end Mettapedia.Machines.VersionedValidation.WholeRunControls
