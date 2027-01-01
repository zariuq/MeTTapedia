module

public import Mettapedia.Machines.MixedExecution.AnyChoice

/-!
# Collections

A collection is a box around the work that produces its answers. It keeps the answers, asks for the next one,
and goes on when there are no more. This module says what it gets, in terms of the producer alone:

* **`collected`**: if the producer, run as a program of its own, comes to an end, the collection has all its
  answers, in their order, and goes on. The effects of the producer have been shown, in their order, and its
  answers have not.
* **`collection_raises`**: if the producer raises an error, the box gets this error, and the answers collected
  so far are gone.
* **`collection_for_ever`**: if the producer runs for ever, so does the collection.

Who runs the producer does not matter, nor does it matter who runs the goals in it: `same_on_two_stacks`
(`Machines.MixedExecution.WorkOnStacks`) holds for programs with collections, whose answers may come from the
other machine one by one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

variable {G K B S A E X : Type*}

/-- The answers among what has been shown. -/
def answers : List (Shown A E) → List A
  | [] => []
  | .effect _ :: rest => answers rest
  | .answer a :: rest => a :: answers rest

theorem answers_append (xs ys : List (Shown A E)) : answers (xs ++ ys) = answers xs ++ answers ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | effect e => exact ih
      | answer a => exact congrArg (a :: ·) ih

/-- **A box that collects**: `keep as` is the box with the answers `as`, and `done as` is what goes on when
there are no more. -/
structure Program.Collects (P : Program G K B S A E X) (keep : List A → B)
    (done : List A → Work G K B S A E X) : Prop where
  answered : ∀ as a, P.answered (keep as) a = (.ends, some (keep (as ++ [a])))
  ended : ∀ as, P.ended (keep as) = done as

/-- What is seen of a collection while it runs: the effects, and not the answers. -/
def onlyEffects (xs : List (Shown A E)) : List (Shown A E) := (effects xs).map .effect

theorem effects_onlyEffects (xs : List (Shown A E)) : effects (onlyEffects xs) = effects xs := by
  unfold onlyEffects
  induction effects xs with
  | nil => rfl
  | cons e es ih => exact congrArg (e :: ·) ih

theorem onlyEffects_append (xs ys : List (Shown A E)) :
    onlyEffects (xs ++ ys) = onlyEffects xs ++ onlyEffects ys := by
  simp only [onlyEffects, effects_append, List.map_append]

variable {P : Program G K B S A E X} {keep : List A → B} {done : List A → Work G K B S A E X}
  {enter : List E → G → Work G K B S A E X}

/-- One step of the producer is one or two steps of the collection. -/
theorem Program.Collects.step (collects : P.Collects keep done) {shown seen : List (Shown A E)}
    (same : effects seen = effects shown) {w : Work G K B S A E X} {as : List A} {c : Stand G K B S A E X}
    (next : (P.machine enter).next ⟨shown, w, none⟩ = some c) :
    (∃ xs n, c.shown = shown ++ xs ∧ c.error = none ∧ 1 ≤ n ∧
      (P.machine enter).run n ⟨seen, .within w (keep as), none⟩ =
        some ⟨seen ++ onlyEffects xs, .within c.todo (keep (as ++ answers xs)), none⟩) ∨
    ∃ x, c = ⟨shown, .ends, some x⟩ ∧
      (P.machine enter).next ⟨seen, .within w (keep as), none⟩ = some ⟨seen, P.raised (keep as) x, none⟩ := by
  have here : Stand.after shown none (P.does enter (effects shown) w) = some c := next
  have there : (P.machine enter).next ⟨seen, .within w (keep as), none⟩ =
      Stand.after seen none (P.inBox (keep as) (P.does enter (effects shown) w)) := by
    rw [← same]
    rfl
  generalize P.does enter (effects shown) w = d at here there
  cases d with
  | works w' =>
      cases here
      exact .inl ⟨[], 1, by simp, rfl, le_rfl, by
        rw [Machine.run_one, there]; simp [Stand.after, Program.inBox, onlyEffects, effects, answers]⟩
  | shows e w' =>
      cases here
      exact .inl ⟨[.effect e], 1, rfl, rfl, le_rfl, by
        rw [Machine.run_one, there]; simp [Stand.after, Program.inBox, onlyEffects, effects, answers]⟩
  | answers a w' =>
      cases here
      refine .inl ⟨[.answer a], 2, rfl, rfl, by omega, ?_⟩
      have first : (P.machine enter).next ⟨seen, .within w (keep as), none⟩ =
          some ⟨seen, .either .ends (.within w' (keep (as ++ [a]))), none⟩ := by
        rw [there]
        simp only [Program.inBox, collects.answered, Option.elim_some, Stand.after]
      rw [Machine.run_succ, first, Option.bind_some, Machine.run_one]
      simp [Program.machine, machineOf, Program.does, orElse, Stand.after, onlyEffects, effects, answers]
  | cuts w' =>
      cases here
      exact .inl ⟨[], 1, by simp, rfl, le_rfl, by
        rw [Machine.run_one, there]; simp [Stand.after, Program.inBox, onlyEffects, effects, answers]⟩
  | raises x =>
      cases here
      exact .inr ⟨x, rfl, there⟩
  | ends => cases here

/-- **While the producer runs**, the collection runs at least as long. It shows the effects and keeps the
answers. -/
theorem Program.Collects.run (collects : P.Collects keep done) {n : ℕ} {shown seen : List (Shown A E)}
    (same : effects seen = effects shown) {w : Work G K B S A E X} {as : List A} {c : Stand G K B S A E X}
    (ran : (P.machine enter).run n ⟨shown, w, none⟩ = some c) :
    ∃ xs m, c.shown = shown ++ xs ∧
      (c.error = none ∧ n ≤ m ∧ (P.machine enter).run m ⟨seen, .within w (keep as), none⟩ =
        some ⟨seen ++ onlyEffects xs, .within c.todo (keep (as ++ answers xs)), none⟩ ∨
      ∃ x, c.error = some x ∧ c.todo = .ends ∧ n ≤ m ∧
        (P.machine enter).run m ⟨seen, .within w (keep as), none⟩ =
          some ⟨seen ++ onlyEffects xs, P.raised (keep (as ++ answers xs)) x, none⟩) := by
  induction n generalizing shown seen w as with
  | zero =>
      cases ran
      exact ⟨[], 0, by simp, .inl ⟨rfl, le_rfl, by simp [onlyEffects, effects, answers]⟩⟩
  | succ n ih =>
      rw [Machine.run_succ] at ran
      obtain ⟨c₁, next, rest⟩ := Option.bind_eq_some_iff.mp ran
      rcases collects.step (as := as) same next with ⟨xs, m, shown₁, well, one, ran₁⟩ | ⟨x, rfl, raised⟩
      · obtain ⟨shown₁', w₁, error₁⟩ := c₁
        dsimp only at shown₁ well ran₁
        subst shown₁ well
        obtain ⟨ys, m', shown₂, others⟩ := ih (seen := seen ++ onlyEffects xs) (as := as ++ answers xs)
          (by rw [effects_append, effects_append, same, effects_onlyEffects]) rest
        refine ⟨xs ++ ys, m + m', by rw [shown₂, List.append_assoc], ?_⟩
        simp only [onlyEffects_append, answers_append, ← List.append_assoc]
        rcases others with ⟨well, le, ran₂⟩ | ⟨x, error, ended, le, ran₂⟩
        · exact .inl ⟨well, by omega, Machine.run_trans ran₁ ran₂⟩
        · exact .inr ⟨x, error, ended, by omega, Machine.run_trans ran₁ ran₂⟩
      · cases n with
        | zero =>
            cases rest
            exact ⟨[], 1, by simp, .inr ⟨x, rfl, rfl, le_rfl, by
              rw [Machine.run_one, raised]; simp [onlyEffects, effects, answers]⟩⟩
        | succ n =>
            rw [Machine.run_succ] at rest
            cases rest

/-- **The collection has all answers of its producer**, in their order, if the producer comes to an end. -/
theorem collected (collects : P.Collects keep done) {shown xs : List (Shown A E)} {w : Work G K B S A E X}
    (alone : (P.machine enter).Ends ⟨shown, w, none⟩ (· = (shown ++ xs, none))) :
    ∃ n, (P.machine enter).run n ⟨shown, .within w (keep []), none⟩ =
      some ⟨shown ++ onlyEffects xs, done (answers xs), none⟩ := by
  obtain ⟨n, c, ran, stopped, seen⟩ := alone
  obtain ⟨shown', w', error⟩ := c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj seen
  obtain ⟨ys, m, shown', ⟨-, -, ran'⟩ | ⟨x, wrong, -⟩⟩ := collects.run (seen := shown) (as := []) rfl ran
  swap
  · cases wrong
  obtain rfl := List.append_cancel_left shown'
  refine ⟨m + 1, ?_⟩
  rw [Machine.run_add, ran', Option.bind_some, Machine.run_one]
  have here : Stand.after (shown ++ xs) none (P.does enter (effects (shown ++ xs)) w') = none := stopped
  have there : (P.machine enter).next ⟨shown ++ onlyEffects xs, .within w' (keep ([] ++ answers xs)), none⟩ =
      Stand.after (shown ++ onlyEffects xs) none
        (P.inBox (keep (answers xs)) (P.does enter (effects (shown ++ xs)) w')) := by
    have same : effects (shown ++ onlyEffects xs) = effects (shown ++ xs) := by
      rw [effects_append, effects_append, effects_onlyEffects]
    rw [← same]
    rfl
  rw [there]
  generalize P.does enter (effects (shown ++ xs)) w' = d at here
  cases d with
  | ends => simp only [Program.inBox, collects.ended, Stand.after]
  | _ => cases here

/-- **An error of the producer goes to the box of the collection**, after the effects that came before it. -/
theorem collection_raises (collects : P.Collects keep done) {shown xs : List (Shown A E)} {x : X}
    {w : Work G K B S A E X}
    (alone : (P.machine enter).Ends ⟨shown, w, none⟩ (· = (shown ++ xs, some x))) :
    ∃ n, (P.machine enter).run n ⟨shown, .within w (keep []), none⟩ =
      some ⟨shown ++ onlyEffects xs, P.raised (keep (answers xs)) x, none⟩ := by
  obtain ⟨n, ⟨shown', w', error⟩, ran, -, seen⟩ := alone
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj seen
  obtain ⟨ys, m, shown', ⟨wrong, -⟩ | ⟨x', error, -, -, ran'⟩⟩ :=
    collects.run (seen := shown) (as := []) rfl ran
  · cases wrong
  · obtain rfl := List.append_cancel_left shown'
    cases error
    exact ⟨m, ran'⟩

/-- **A collection of a producer that runs for ever runs for ever.** -/
theorem collection_for_ever (collects : P.Collects keep done) {shown : List (Shown A E)}
    {w : Work G K B S A E X} (alone : RunsForEver (P.machine enter) ⟨shown, w, none⟩) :
    RunsForEver (P.machine enter) ⟨shown, .within w (keep []), none⟩ := by
  intro n
  obtain ⟨c, ran⟩ := alone n
  obtain ⟨xs, m, -, others⟩ := collects.run (seen := shown) (as := []) rfl ran
  have long : ∃ m, n ≤ m ∧ ∃ z, (P.machine enter).run m ⟨shown, .within w (keep []), none⟩ = some z := by
    rcases others with ⟨-, le, ran'⟩ | ⟨x, -, -, le, ran'⟩
    · exact ⟨m, le, _, ran'⟩
    · exact ⟨m, le, _, ran'⟩
  obtain ⟨m, le, z, ran'⟩ := long
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨y, first, -⟩ := Machine.run_split ran'
  exact ⟨y, first⟩

end Mettapedia.Machines.MixedExecution
