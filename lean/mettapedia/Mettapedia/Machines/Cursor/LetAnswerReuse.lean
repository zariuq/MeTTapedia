module

public import Mettapedia.Machines.Cursor.LetEffectProfiles
public import Mettapedia.Machines.LiveRegionAdmission
public import Mettapedia.Machines.RuntimePlumbing.DependencyStamps
public import Mettapedia.GSLT.Core.NonFactorization

/-!
# When a branch may fire with the let answers its proposal found

A branch is proposed with one answer of a `let` and fires later, perhaps in
another state.  The reference firing evaluates the code again there, tries the
proposal's answer first and then the others in order, and commits the first for
which the rest of the firing holds.  `fireKept` uses the answers found at the
proposal.

* `kept_iff`: the two agree for every rest of the firing exactly when evaluating
  again raises no error, leaves the same observable state, and gives the same
  answers up to repetition in the order they are tried.  `same_answers_iff` says
  the last part as: the proposal's answer is still an answer, and the others are
  the same in the same order.
* `selected_suffices`: while the rest holds for the proposal's answer, the other
  answers are not consulted.
* `quietPlan`: the code as a read-only program that gives up at its first
  effect (`quietPlan_some`, `quietPlan_none_iff`).  With it the evaluation of a
  `let` is an instance of the admission of a prepared result by the reads that
  produced it (`keptLet`), and `ticket_exact` is that theorem.
* `kept_of_unchanged`, `kept_of_stamps`: when no effect was performed and what
  was read is unchanged, by value or by stamp, the code is not evaluated again.
* `four_suffice`, `selected_is_needed`, `others_are_needed`,
  `reads_are_needed`, `quietness_is_needed`: which answer was selected, the
  result with its other answers, whether what was read is unchanged, and whether
  there was an effect decide the firing; without any one of them there are two
  cases that agree on the rest, the whole present state included, and whose
  firings differ.

The rest of the firing is a function of the answer and the observable state; a
rest with effects of its own also counts repeated answers
(`Controls.repetition_counts_under_effects`).  Evaluation is total here.  A
firing that does not know which answer it was proposed with is the defect of
`LetReplayControls`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.LetAnswerReuse

open Mettapedia.TypeTheory
open Mettapedia.GSLT.Core.NonFactorization (Factors NonTrivialFiber)
open Mettapedia.Machines.ReadOnlyQuery (Program run Agrees checkReads checkReads_iff)
open LetEffectProfiles (World Effect Request Result Code ambient applyEffect)

/-! ## The order in which answers are tried -/

section Order

variable {Value : Type} [DecidableEq Value]

/-- The answers equal to the one the branch was proposed with, then the others. -/
def prefer (selected : Value) (values : List Value) : List Value :=
  values.filter (fun v => decide (v = selected)) ++ values.filter (fun v => decide (v ≠ selected))

theorem findSome?_filter_ne {Commit : Type} (rest : Value → Option Commit) {v : Value}
    (fails : rest v = none) (values : List Value) :
    (values.filter fun b => !b == v).findSome? rest = values.findSome? rest := by
  induction values with
  | nil => rfl
  | cons b values ih =>
      by_cases same : b = v
      · subst same
        simpa [List.findSome?_cons, fails] using ih
      · simp [same, List.findSome?_cons, ih]

/-- Repeated answers do not change which one is the first to succeed. -/
theorem findSome?_eraseDups {Commit : Type} (rest : Value → Option Commit) :
    ∀ values : List Value, values.eraseDups.findSome? rest = values.findSome? rest
  | [] => rfl
  | v :: values => by
      rw [List.eraseDups_cons, List.findSome?_cons, List.findSome?_cons]
      cases tried : rest v with
      | some c => rfl
      | none => exact (findSome?_eraseDups rest _).trans (findSome?_filter_ne rest tried values)
termination_by values => values.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem eraseDups_eq_of_find? : ∀ first second : List Value,
    (∀ p : Value → Bool, first.find? p = second.find? p) → first.eraseDups = second.eraseDups
  | [], [], _ => rfl
  | [], b :: second, same => by simpa using same fun _ => true
  | a :: first, [], same => by simpa using same fun _ => true
  | a :: first, b :: second, same => by
      have heads : a = b := by simpa using same fun _ => true
      subst heads
      rw [List.eraseDups_cons, List.eraseDups_cons]
      congr 1
      refine eraseDups_eq_of_find? _ _ fun p => ?_
      have tails := same fun v => !decide (v = a) && p v
      simpa [List.find?_cons, List.find?_filter] using tails
termination_by first => first.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- **Two lists of answers have the same first success for every rest exactly
when they are the same up to repetition**, in order of first appearance. -/
theorem findSome?_all_iff (first second : List Value) :
    (∀ (Commit : Type) (rest : Value → Option Commit),
        first.findSome? rest = second.findSome? rest) ↔
      first.eraseDups = second.eraseDups := by
  constructor
  · intro same
    refine eraseDups_eq_of_find? first second fun p => ?_
    simpa only [List.findSome?_guard] using same Value (Option.guard p)
  · intro same Commit rest
    rw [← findSome?_eraseDups rest first, ← findSome?_eraseDups rest second, same]

theorem eraseDups_filter_eq (selected : Value) (values : List Value) :
    (values.filter fun v => decide (v = selected)).eraseDups =
      if selected ∈ values then [selected] else [] := by
  induction values with
  | nil => rfl
  | cons v values ih =>
      by_cases same : v = selected
      · subst same
        have none : (values.filter fun a => !a == v && decide (a = v)) = [] := by
          simp [List.filter_eq_nil_iff]
        simp [List.eraseDups_cons, List.filter_filter, none]
      · have other : selected ≠ v := fun h => same h.symm
        simpa [same, other] using ih

theorem eraseDups_prefer (selected : Value) (values : List Value) :
    (prefer selected values).eraseDups =
      (if selected ∈ values then [selected] else []) ++
        (values.filter fun v => decide (v ≠ selected)).eraseDups := by
  have apart : (values.filter fun v => decide (v ≠ selected)).removeAll
      (values.filter fun v => decide (v = selected)) =
        values.filter fun v => decide (v ≠ selected) := by
    rw [List.removeAll, List.filter_filter]
    refine List.filter_congr fun v _ => ?_
    by_cases same : v = selected <;> simp [same]
  rw [prefer, List.eraseDups_append, eraseDups_filter_eq, apart]

/-- The answers are tried in the same way exactly when the proposal's answer is
still one of them and the others are the same, in the same order. -/
theorem same_answers_iff {selected : Value} {now values : List Value}
    (proposed : selected ∈ values) :
    (prefer selected now).eraseDups = (prefer selected values).eraseDups ↔
      selected ∈ now ∧
        (now.filter fun v => decide (v ≠ selected)).eraseDups =
          (values.filter fun v => decide (v ≠ selected)).eraseDups := by
  rw [eraseDups_prefer, eraseDups_prefer, ite_eq_left proposed]
  by_cases still : selected ∈ now
  · simp [still]
  · rw [ite_eq_right still, List.nil_append]
    refine ⟨fun same => absurd ?_ still, fun both => absurd both.1 still⟩
    have member : selected ∈ (now.filter fun v => decide (v ≠ selected)).eraseDups := by
      rw [same]
      exact List.mem_cons_self ..
    simp at member

end Order

/-! ## Firing with the answers found, or evaluating again -/

section Firing

variable {Value Reason State Obs Commit : Type}

/-- What an observer sees of a firing: the error that stopped it, or what it
commits if anything, and the observable part of the state it is made in. -/
structure Seen (Obs Reason Commit : Type) where
  outcome : Except Reason (Option Commit)
  state : Obs

/-- The rest of the firing, tried with each answer in turn. -/
def tried (rest : Value → Obs → Option Commit) (values : List Value) (state : Obs) :
    Seen Obs Reason Commit :=
  ⟨.ok (values.findSome? fun value => rest value state), state⟩

/-- The answers of an evaluation, unless it raised an error. -/
def answersOf : Result (List Value) Reason → Option (List Value)
  | .answer values => some values
  | .refused => some []
  | .error _ => none

variable [DecidableEq Value]

/-- The firing that continues with a new evaluation: its result and the state it
left. -/
def fireAgain (view : State → Obs) (selected : Value) (rest : Value → Obs → Option Commit)
    (again : Result (List Value) Reason × State) : Seen Obs Reason Commit :=
  match again.1 with
  | .answer values => tried rest (prefer selected values) (view again.2)
  | .refused => tried rest [] (view again.2)
  | .error reason => ⟨.error reason, view again.2⟩

/-- The firing that uses the answers found when the branch was proposed. -/
def fireKept (view : State → Obs) (selected : Value) (values : List Value)
    (rest : Value → Obs → Option Commit) (state : State) : Seen Obs Reason Commit :=
  tried rest (prefer selected values) (view state)

/-- **The exact condition.**  For every rest of the firing the kept answers give
what evaluating again gives, if and only if evaluating again raises no error,
leaves the same observable state, and gives the same answers up to repetition in
the order they are tried. -/
theorem kept_iff (view : State → Obs) (selected : Value) (values : List Value)
    (again : Result (List Value) Reason × State) (state : State) :
    (∀ (Commit : Type) (rest : Value → Obs → Option Commit),
        fireAgain view selected rest again = fireKept view selected values rest state) ↔
      view again.2 = view state ∧
        ∃ now, answersOf again.1 = some now ∧
          (prefer selected now).eraseDups = (prefer selected values).eraseDups := by
  obtain ⟨result, left⟩ := again
  have compare (now : List Value) :
      (∀ (Commit : Type) (rest : Value → Obs → Option Commit),
          (tried rest now (view left) : Seen Obs Reason Commit) =
            tried rest (prefer selected values) (view state)) ↔
        view left = view state ∧ now.eraseDups = (prefer selected values).eraseDups := by
    constructor
    · intro same
      have quiet : view left = view state := congrArg Seen.state (same Value fun v _ => some v)
      refine ⟨quiet, (findSome?_all_iff _ _).mp fun Commit rest => ?_⟩
      exact Except.ok.inj (congrArg Seen.outcome (same Commit fun v _ => rest v))
    · rintro ⟨quiet, same⟩ Commit rest
      simp only [tried, quiet, (findSome?_all_iff _ _).mpr same]
  cases result with
  | answer now => simpa [fireAgain, fireKept, answersOf] using compare (prefer selected now)
  | refused => simpa [fireAgain, fireKept, answersOf, prefer] using compare []
  | error reason =>
      simp only [fireAgain, fireKept, tried, answersOf, reduceCtorEq, false_and, exists_false,
        and_false, iff_false]
      intro same
      exact nomatch congrArg Seen.outcome (same Value fun _ _ => none)

/-- While the rest holds for the proposal's answer, only that answer and the
state matter: the other answers need not be kept or found again. -/
theorem selected_suffices (view : State → Obs) {selected : Value} {now : List Value}
    {left state : State} {rest : Value → Obs → Option Commit} {commit : Commit}
    (still : selected ∈ now) (quiet : view left = view state)
    (holds : rest selected (view state) = some commit) :
    fireAgain (Reason := Reason) view selected rest (.answer now, left) =
      ⟨.ok (some commit), view state⟩ := by
  obtain ⟨before, after, split⟩ := List.append_of_mem
    (List.mem_filter.mpr ⟨still, by simp⟩ : selected ∈ now.filter fun v => decide (v = selected))
  have first : (prefer selected now).findSome? (fun v => rest v (view state)) = some commit := by
    have only : ∀ v ∈ now.filter (fun v => decide (v = selected)), v = selected := by simp
    cases equal : now.filter fun v => decide (v = selected) with
    | nil => simp [equal] at split
    | cons v later =>
        have head : v = selected := only v (by rw [equal]; exact List.mem_cons_self ..)
        simp [prefer, equal, head, holds]
  simp only [fireAgain, tried, quiet, first]

end Firing

/-! ## The evaluation of a let, admitted by what it read -/

section Evaluation

variable {Key Cell Event Answer Reason : Type}

/-- The code as a read-only program that gives up at its first effect. -/
def quietPlan : Code Key Cell Event Answer Reason →
    Program Key Cell (Option (Result Answer Reason))
  | .pure result => .pure (some result)
  | .read (.load key) next => .read key fun cell => quietPlan (next (some cell))
  | .read (.perform _) _ => .pure none

/-- The effects among the requests of an evaluation. -/
def effects {Final : Type}
    (observed : QueryState.Observation (Request Key Cell Event) (Option Cell) Answer Final) :
    List (Effect Key Cell Event) :=
  observed.reads.filterMap fun request => match request.1 with
    | .load _ => none
    | .perform effect => some effect

variable [DecidableEq Key]

/-- Where the plan has a result, it is the result of the evaluation, which
performed no effect and left the state as it was. -/
theorem quietPlan_some (code : Code Key Cell Event Answer Reason) (world : World Key Cell Event)
    {result : Result Answer Reason}
    (planned : (run world.store (quietPlan code)).answer = some result) :
    (ambient code world).answer = result ∧ (ambient code world).state = world ∧
      effects (ambient code world) = [] := by
  induction code with
  | pure answer => exact ⟨Option.some.inj planned, rfl, rfl⟩
  | read request next ih =>
      cases request with
      | load key =>
          obtain ⟨answer, state, none⟩ := ih (some (world.store key)) planned
          exact ⟨answer, state, none⟩
      | perform effect => simp [quietPlan, run] at planned

/-- The plan gives up exactly when the evaluation performs an effect. -/
theorem quietPlan_none_iff (code : Code Key Cell Event Answer Reason)
    (world : World Key Cell Event) :
    (run world.store (quietPlan code)).answer = none ↔ effects (ambient code world) ≠ [] := by
  induction code with
  | pure answer => simp [quietPlan, run, effects, ambient, QueryState.run]
  | read request next ih =>
      cases request with
      | load key => exact ih (some (world.store key))
      | perform effect =>
          simp [quietPlan, run, effects, ambient, QueryState.run]

/-- One kind of request: evaluate this code, its bindings already applied. -/
def evaluating (Key Cell Event Answer Reason : Type) : IndexedPolynomial Unit (fun _ => Unit) where
  Shape _ _ := Code Key Cell Event Answer Reason
  Position _ := Result Answer Reason
  next _ _ := ()

/-- The reference: the code is evaluated in the present state. -/
def evaluation : Provider (evaluating Key Cell Event Answer Reason) where
  State _ _ := World Key Cell Event
  step world code := ⟨(ambient code world).answer, (ambient code world).state⟩

/-- **A `let` is a prepared result with a certificate of what it read.**  The
plan refuses at the first effect, and a refusal evaluates the code. -/
def keptLet : LiveAdmission.Planner (evaluation (Key := Key) (Cell := Cell) (Event := Event)
    (Answer := Answer) (Reason := Reason)) Key Cell (Result Answer Reason) where
  view world := world.store
  query code := quietPlan code
  execute world _ result := ⟨result, world⟩
  correct world code result planned := by
    obtain ⟨answer, state, -⟩ := quietPlan_some code world planned
    exact (congrArg₂ (fun (reply : Result Answer Reason) (left : World Key Cell Event) =>
      (⟨reply, left⟩ : Σ _ : Result Answer Reason, World Key Cell Event)) answer state).symm

/-- An evaluation through the ticket made for its code in the state `entry`:
valid, the result of the ticket is used; otherwise the code is planned again,
and evaluated where the plan gives up. -/
def viaTicket [DecidableEq Cell] (entry : World Key Cell Event) :
    LiveAdmission.PartialWorker (evaluation (Key := Key) (Cell := Cell) (Event := Event)
      (Answer := Answer) (Reason := Reason)) :=
  keptLet.cachedWorker fun request => some (keptLet.prepare entry request)

/-- **The ticket gives what evaluating again gives**, in whatever state the
branch fires and for code with effects as well. -/
theorem viaTicket_exact [DecidableEq Cell] (entry world : World Key Cell Event)
    (code : Code Key Cell Event Answer Reason) :
    (viaTicket entry).execute (base := ()) (index := ()) world code =
      (⟨(ambient code world).answer, (ambient code world).state⟩ :
        Σ _ : Result Answer Reason, World Key Cell Event) :=
  (viaTicket entry).execute_exact world code

/-- What an evaluation read before its first effect. -/
def readsOf (code : Code Key Cell Event Answer Reason) (world : World Key Cell Event) :
    ReadOnlyQuery.Reads Key Cell :=
  (run world.store (quietPlan code)).reads

/-- **No effect, and what was read is unchanged: the code need not run.**  The
result, and with it every later use, is the one found at the proposal. -/
theorem unchanged_result {code : Code Key Cell Event Answer Reason}
    {entry world : World Key Cell Event} (quiet : effects (ambient code entry) = [])
    (unchanged : Agrees world.store (readsOf code entry)) :
    (ambient code world).answer = (ambient code entry).answer ∧
      (ambient code world).state = world := by
  obtain ⟨result, planned⟩ : ∃ result,
      (run entry.store (quietPlan code)).answer = some result := by
    cases found : (run entry.store (quietPlan code)).answer with
    | some result => exact ⟨result, rfl⟩
    | none => exact absurd quiet ((quietPlan_none_iff code entry).mp found)
  have again : (run world.store (quietPlan code)).answer = some result := by
    rw [ReadOnlyQuery.run_eq_of_agrees entry.store world.store (quietPlan code) unchanged, planned]
  obtain ⟨answer, state, -⟩ := quietPlan_some code world again
  exact ⟨answer.trans (quietPlan_some code entry planned).1.symm, state⟩

end Evaluation

/-! ## What a proposal has to keep -/

section Reuse

variable {Key Cell Event Value Reason Obs Commit : Type} [DecidableEq Key] [DecidableEq Value]

/-- The code evaluated in a state: its result and the state it leaves. -/
def evaluate (code : Code Key Cell Event (List Value) Reason) (world : World Key Cell Event) :
    Result (List Value) Reason × World Key Cell Event :=
  ((ambient code world).answer, (ambient code world).state)

/-- The firing with the kept answers is the firing that evaluates again, for
code that performed no effect and whose reads are unchanged. -/
theorem kept_of_unchanged {code : Code Key Cell Event (List Value) Reason}
    {entry world : World Key Cell Event} {values : List Value}
    (found : (ambient code entry).answer = .answer values)
    (quiet : effects (ambient code entry) = [])
    (unchanged : Agrees world.store (readsOf code entry))
    (view : World Key Cell Event → Obs) (selected : Value) (rest : Value → Obs → Option Commit) :
    fireAgain view selected rest (evaluate code world) =
      fireKept view selected values rest world := by
  obtain ⟨answer, state⟩ := unchanged_result quiet unchanged
  simp only [evaluate, fireAgain, fireKept, answer, found, state]

/-- The same by stamps: one comparison for each location read, where a write
always advances the stamp of its location. -/
theorem kept_of_stamps {code : Code Key Cell Event (List Value) Reason}
    {before after : RuntimePlumbing.DependencyStamps.Memory Key Cell} {earlier later : List Event}
    {values : List Value} (advances : RuntimePlumbing.DependencyStamps.Advances before after)
    (found : (ambient code ⟨before.value, earlier⟩).answer = .answer values)
    (quiet : effects (ambient code ⟨before.value, earlier⟩) = [])
    (current : RuntimePlumbing.DependencyStamps.check before after
      (readsOf code ⟨before.value, earlier⟩) = true)
    (view : World Key Cell Event → Obs) (selected : Value) (rest : Value → Obs → Option Commit) :
    fireAgain view selected rest (evaluate code ⟨after.value, later⟩) =
      fireKept view selected values rest ⟨after.value, later⟩ :=
  kept_of_unchanged found quiet
    (RuntimePlumbing.DependencyStamps.valid_agrees before after (quietPlan code) advances
      ((RuntimePlumbing.DependencyStamps.check_iff _ _ _).mp current)) view selected rest

/-- A firing to be decided: the code, the state of the proposal, its answers,
the one the branch was proposed with, and the state the branch fires in. -/
structure Case (Key Cell Event Value Reason : Type) [DecidableEq Key] where
  code : Code Key Cell Event (List Value) Reason
  entry : World Key Cell Event
  values : List Value
  found : (ambient code entry).answer = .answer values
  selected : Value
  proposed : selected ∈ values
  now : World Key Cell Event

namespace Case

/-- The evaluation at the proposal performed no effect. -/
def Quiet (case : Case Key Cell Event Value Reason) : Prop :=
  effects (ambient case.code case.entry) = []

/-- What that evaluation read is unchanged. -/
def Unchanged (case : Case Key Cell Event Value Reason) : Prop :=
  Agrees case.now.store (readsOf case.code case.entry)

/-- The firing that evaluates again, for every rest, with the whole state in view. -/
def firing (case : Case Key Cell Event Value Reason) :
    (Value → World Key Cell Event → Option Value) → Seen (World Key Cell Event) Reason Value :=
  fun rest => fireAgain id case.selected rest (evaluate case.code case.now)

end Case

/-- **Four facts suffice.**  Where there was no effect and the reads are
unchanged, the answer selected and the list of answers determine the firing. -/
theorem four_suffice :
    Factors (fun case : {case : Case Key Cell Event Value Reason // case.Quiet ∧ case.Unchanged} =>
        (case.1.selected, case.1.values, case.1.now))
      (fun case => case.1.firing) :=
  ⟨fun kept rest => fireKept id kept.1 kept.2.1 rest kept.2.2, fun case => by
    funext rest
    exact (kept_of_unchanged case.1.found case.2.1 case.2.2 id case.1.selected rest).symm⟩

end Reuse

/-! ## None of the four can be dropped -/

section Needed

/-- What was committed, if anything. -/
def committed {Obs Reason Commit : Type} (seen : Seen Obs Reason Commit) : Option Commit :=
  match seen.outcome with
  | .ok commit => commit
  | .error _ => none

abbrev Example := Code Nat Nat Nat (List Nat) Unit

def blank : World Nat Nat Nat := ⟨fun _ => 0, []⟩

/-- Code on matched values only: its answers are fixed once its bindings are. -/
def constant (values : List Nat) : Example := .pure (.answer values)

/-- Code that answers what a location holds. -/
def content (key : Nat) : Example := .read (.load key) fun cell => .pure (.answer [cell.getD 0])

/-- Code that records an event and answers `1`. -/
def announcing : Example := .read (.perform (.record 7)) fun _ => .pure (.answer [1])

/-- A state in which the location `0` holds a value. -/
def holding (value : Nat) : World Nat Nat Nat := ⟨Function.update (fun _ => 0) 0 value, []⟩

def constantCase (values : List Nat) (selected : Nat) (proposed : selected ∈ values)
    (now : World Nat Nat Nat) : Case Nat Nat Nat Nat Unit :=
  ⟨constant values, blank, values, rfl, selected, proposed, now⟩

theorem constantCase_quiet {values : List Nat} {selected : Nat} {proposed : selected ∈ values}
    {now : World Nat Nat Nat} : (constantCase values selected proposed now).Quiet := rfl

theorem constantCase_unchanged {values : List Nat} {selected : Nat} {proposed : selected ∈ values}
    {now : World Nat Nat Nat} : (constantCase values selected proposed now).Unchanged := by
  intro read member
  exact nomatch member

/-- Which answer the branch was proposed with cannot be dropped: two branches
of one proposal, with the same answers and the same state. -/
theorem selected_is_needed :
    ¬ Factors (fun case : {case : Case Nat Nat Nat Nat Unit // case.Quiet ∧ case.Unchanged} =>
        (case.1.values, case.1.now)) (fun case => case.1.firing) :=
  NonTrivialFiber.not_factors
    { left := ⟨constantCase [1, 2] 1 (by decide) blank, constantCase_quiet, constantCase_unchanged⟩
      right := ⟨constantCase [1, 2] 2 (by decide) blank, constantCase_quiet, constantCase_unchanged⟩
      sameShadow := rfl
      differentValue := fun same =>
        absurd (congrArg (fun fire => committed (fire fun value _ => some value)) same)
          (by decide) }

/-- The other answers cannot be dropped: the rest fails for the answer selected,
and the next one is tried. -/
theorem others_are_needed :
    ¬ Factors (fun case : {case : Case Nat Nat Nat Nat Unit // case.Quiet ∧ case.Unchanged} =>
        (case.1.selected, case.1.now)) (fun case => case.1.firing) :=
  NonTrivialFiber.not_factors
    { left := ⟨constantCase [1, 2] 1 (by decide) blank, constantCase_quiet, constantCase_unchanged⟩
      right := ⟨constantCase [1, 3] 1 (by decide) blank, constantCase_quiet, constantCase_unchanged⟩
      sameShadow := rfl
      differentValue := fun same =>
        absurd (congrArg (fun fire =>
          committed (fire fun value _ => if value = 1 then none else some value)) same)
          (by decide) }

/-- Whether the reads are unchanged cannot be dropped: the answer `1` was read
from a location that now holds `2`, or needed no read. -/
theorem reads_are_needed :
    ¬ Factors (fun case : {case : Case Nat Nat Nat Nat Unit // case.Quiet} =>
        (case.1.selected, case.1.values, case.1.now)) (fun case => case.1.firing) :=
  NonTrivialFiber.not_factors
    { left := ⟨⟨content 0, holding 1, [1], rfl, 1, by decide, holding 2⟩, rfl⟩
      right := ⟨constantCase [1] 1 (by decide) (holding 2), constantCase_quiet⟩
      sameShadow := rfl
      differentValue := fun same =>
        absurd (congrArg (fun fire => committed (fire fun value _ => some value)) same)
          (by decide) }

/-- Whether there was an effect cannot be dropped: the same answer, nothing
read, and evaluating again records a second event or none. -/
theorem quietness_is_needed :
    ¬ Factors (fun case : {case : Case Nat Nat Nat Nat Unit // case.Unchanged} =>
        (case.1.selected, case.1.values, case.1.now)) (fun case => case.1.firing) :=
  NonTrivialFiber.not_factors
    { left := ⟨⟨announcing, blank, [1], rfl, 1, by decide, blank⟩,
        fun read member => nomatch member⟩
      right := ⟨constantCase [1] 1 (by decide) blank, constantCase_unchanged⟩
      sameShadow := rfl
      differentValue := fun same =>
        absurd (congrArg (fun fire => (fire fun value _ => some value).state.events) same)
          (by decide) }

end Needed

/-! ## A rest with effects of its own -/

/-- The rest of the firing tried with each answer in turn, each attempt made in
the state the one before it left. -/
def triedInTurn {Value State Commit : Type} (rest : Value → State → Option Commit × State) :
    List Value → State → Option Commit × State
  | [], state => (none, state)
  | value :: later, state =>
      match rest value state with
      | (some commit, left) => (some commit, left)
      | (none, left) => triedInTurn rest later left

/-- Where the rest has effects, the two lists must be equal: how often an answer
is repeated can be observed. -/
theorem triedInTurn_all_iff {Value : Type} (first second : List Value) :
    (∀ (State Commit : Type) (rest : Value → State → Option Commit × State) (state : State),
        triedInTurn rest first state = triedInTurn rest second state) ↔ first = second := by
  refine ⟨fun same => ?_, fun same _ _ _ _ => by rw [same]⟩
  have log (values seen : List Value) :
      triedInTurn (Commit := Unit) (fun value before => (none, before ++ [value])) values seen =
        (none, seen ++ values) := by
    induction values generalizing seen with
    | nil => simp [triedInTurn]
    | cons value later ih => simp [triedInTurn, ih]
  have both := same (List Value) Unit (fun value before => (none, before ++ [value])) []
  rw [log, log] at both
  simpa using congrArg Prod.snd both

namespace Controls

/-- The rest that commits the answer it is tried with. -/
def keep (value : Nat) (_ : World Nat Nat Nat) : Option Nat := some value

/-- Matched values only: nothing is read, so nothing has to be compared. -/
theorem matched_values_read_nothing (values : List Nat) (entry : World Nat Nat Nat) :
    readsOf (constant values) entry = [] := rfl

/-- A space nobody changed: a write to another location leaves the answer
usable, by one comparison of stamps. -/
theorem unrelated_write_keeps_the_answer :
    let before : RuntimePlumbing.DependencyStamps.Memory Nat Nat := ⟨(holding 1).store, fun _ => 0⟩
    let after := RuntimePlumbing.DependencyStamps.write before 3 9
    RuntimePlumbing.DependencyStamps.check before after (readsOf (content 0) (holding 1)) = true ∧
      (readsOf (content 0) (holding 1)).length = 1 := by decide

/-- Code that answers only while the location `0` holds nothing. -/
def whileFree : Example :=
  .read (.load 0) fun cell => .pure (.answer (if cell = some 0 then [1] else []))

/-- A space an earlier firing changed: the kept answer would fire once more than
evaluating again, and the ticket is refused. -/
theorem earlier_firing_changed_what_was_read :
    committed (fireKept (Reason := Unit) id 1 [1] keep (holding 5)) = some 1 ∧
      committed (fireAgain id 1 keep (evaluate whileFree (holding 5))) = none ∧
        checkReads (holding 5).store (readsOf whileFree blank) = false := by decide

/-- An observable effect: the same answer, and one event more. -/
theorem effect_runs_again :
    (fireKept (Reason := Unit) World.events 1 [1] (fun value _ => some value) blank).state = [] ∧
      (fireAgain World.events 1 (fun value _ => some value) (evaluate announcing blank)).state =
        [7] ∧
      committed (fireAgain World.events 1 (fun value _ => some value)
        (evaluate announcing blank)) = some 1 := by decide

/-- Code that fails on an empty location. -/
def dividing : Example :=
  .read (.load 0) fun cell =>
    if cell = some 0 then .pure (.error ()) else .pure (.answer [10 / cell.getD 1])

/-- An error can only appear where something read has changed: the kept answer
would commit, evaluating again stops the call, and the ticket is refused. -/
theorem error_appears_after_a_change :
    committed (fireKept (Reason := Unit) id 2 [2] keep blank) = some 2 ∧
      (evaluate dividing (holding 5)).1 = .answer [2] ∧ (evaluate dividing blank).1 = .error () ∧
        checkReads blank.store (readsOf dividing (holding 5)) = false := by decide

/-- Code whose effect writes the value already there. -/
def rewriting : Example := .read (.perform (.put 0 0)) fun _ => .pure (.answer [1])

/-- Refusing every effect is safe and not necessary: this effect changes nothing
when performed again, so the kept answers would do. -/
theorem an_effect_that_changes_nothing (rest : Nat → World Nat Nat Nat → Option Nat) :
    effects (ambient rewriting blank) ≠ [] ∧
      fireAgain id 1 rest (evaluate rewriting blank) =
        fireKept (Reason := Unit) id 1 [1] rest blank := by
  have same : applyEffect blank (.put 0 0) = blank :=
    congrArg (fun store => (⟨store, []⟩ : World Nat Nat Nat)) (Function.update_eq_self 0 blank.store)
  refine ⟨by decide, ?_⟩
  change fireAgain id 1 rest (.answer [1], applyEffect blank (.put 0 0)) = _
  rw [same]
  rfl

/-- The first answer fails twice where it is found twice. -/
theorem repetition_counts_under_effects :
    (triedInTurn (Commit := Unit) (fun (_ : Nat) count => (none, count + 1)) [1, 1] 0).2 = 2 ∧
      (triedInTurn (Commit := Unit) (fun (_ : Nat) count => (none, count + 1)) [1] 0).2 = 1 := by
  decide

/-- A condition on a space is such code: it reads one location, the atoms of a
relation, and has at most one answer. -/
def absentFrom (relation : Nat) (matched : Nat → Bool) : Code Nat (List Nat) Nat (List Unit) Unit :=
  .read (.load relation) fun atoms =>
    .pure (.answer (if (atoms.getD []).any matched then [] else [()]))

/-- It is asked once while its relation is unchanged, whatever happens to others. -/
theorem condition_is_asked_once (relation : Nat) (matched : Nat → Bool)
    {entry world : World Nat (List Nat) Nat} (unchanged : world.store relation = entry.store relation) :
    (ambient (absentFrom relation matched) world).answer =
      (ambient (absentFrom relation matched) entry).answer :=
  have reads : readsOf (absentFrom relation matched) entry =
      [(relation, entry.store relation)] := rfl
  (unchanged_result rfl (by
    intro read member
    rw [reads, List.mem_singleton] at member
    exact member ▸ unchanged)).1

end Controls

end Mettapedia.Machines.Cursor.LetAnswerReuse
