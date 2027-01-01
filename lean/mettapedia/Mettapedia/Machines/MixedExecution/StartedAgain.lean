module

public import Mettapedia.Machines.MixedExecution.Interchangeable
public import Mettapedia.Machines.MixedExecution.Scripts

/-!
# Thrown away and started again

An evaluator has worked on a goal, finds something that it does not know, throws its work away, and the goal
is begun again, by somebody else. This module says when nobody notices.

* `started_again`: a program may be put back to where it stood, if it has shown nothing since: no effect, and
  no answer.
* `goal_started_again`: a goal inside a program may be begun again by the general evaluator, if the native way
  has only worked so far. The two are then interchangeable, whatever the program around them does. An
  **answer** that the goal has given counts as well as an effect: what comes after it has begun.
* **`started_again_only_if`**: the condition is also necessary, for programs that do not look at the effects
  that there have been, and that come to an end. If anything has been shown, it is shown twice.
* `Controls`: an effect that comes twice, an answer that comes twice, and why the restriction to programs that
  do not look back is needed: a goal that looks whether its effect has already happened may be started again.

An attempt that is thrown away also costs its steps. If a run may contain any number of attempts of any
length, it is not enough that each of them ends. `Machines.AttemptsOnCredit` says how long they may be.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

section Again

variable {G K B S A E X : Type*}

/-- **A program that has shown nothing since may be put back.** -/
theorem started_again {step : Way G K B S A E X} {c c' : Stand G K B S A E X} {n : ℕ}
    (ran : (machineOf step).run n c = some c') (nothing : c'.shown = c.shown) (well : c'.error = c.error) :
    SameToWhoeverWatches (machineOf step) ⟨c'.shown, c.todo, c'.error⟩ (machineOf step) c' := by
  have same : (⟨c'.shown, c.todo, c'.error⟩ : Stand G K B S A E X) = c := by rw [nothing, well]
  rw [same]
  exact (sameToWhoeverWatches ((GoesOnFor.refl (machineOf step) c').before ran
    (congrArg₂ Prod.mk nothing well))).symm

variable {P : Program G K B S A E X}

/-- **A goal whose native way has only worked so far may be begun again** by the general evaluator, and
nobody notices, whatever is around it (`Interchangeable.andThen`, `.within`, `.either`,
`.sameToWhoeverWatches`). `Quietly` means: no effect, no answer, no cut that goes out of the goal. -/
theorem goal_started_again (agrees : P.Agrees) {past : List E} {g : G} {w w' : Work G K B S A E X} {n : ℕ}
    (known : P.native past g = some w) (ran : Quietly (P.handingOver past) n w w') :
    Interchangeable P.handingOver past (P.general past g) w' :=
  (Interchangeable.of_standsFor (agrees known)).symm.trans (.of_quietly ran)

/-! ## The condition is necessary -/

/-- **The program does not look at the effects that there have been.** -/
structure Program.LooksAhead (P : Program G K B S A E X) (enter : List E → G → Work G K B S A E X) :
    Prop where
  ask : ∀ past past' s, P.ask past s = P.ask past' s
  enter : ∀ past past' g, enter past g = enter past' g

variable {enter : List E → G → Work G K B S A E X}

theorem Program.LooksAhead.does (ahead : P.LooksAhead enter) (past past' : List E)
    (w : Work G K B S A E X) : P.does enter past w = P.does enter past' w := by
  induction w with
  | call g => simp only [Program.does, ahead.enter past past' g]
  | asked s => simp only [Program.does, ahead.ask past past' s]
  | andThen w k ih => simp only [Program.does, ih]
  | within w b ih => simp only [Program.does, ih]
  | either w v ih _ => simp only [Program.does, ih]
  | _ => rfl

/-- Then it shows the same from here on, whatever has been shown before. -/
theorem Program.LooksAhead.run (ahead : P.LooksAhead enter) {n : ℕ} {c d : Stand G K B S A E X}
    (ran : (P.machine enter).run n c = some d) :
    ∃ xs, d.shown = c.shown ++ xs ∧ ∀ shown error, ∃ error',
      (P.machine enter).run n ⟨shown, c.todo, error⟩ = some ⟨shown ++ xs, d.todo, error'⟩ := by
  induction n generalizing c with
  | zero =>
      cases ran
      exact ⟨[], (List.append_nil _).symm, fun shown error => ⟨error, by rw [List.append_nil]; rfl⟩⟩
  | succ n ih =>
      rw [Machine.run_succ] at ran
      obtain ⟨c₁, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨xs, shown₁, others⟩ := ih rest
      have first : ∃ ys, c₁.shown = c.shown ++ ys ∧ ∀ shown error, ∃ error',
          (P.machine enter).next ⟨shown, c.todo, error⟩ = some ⟨shown ++ ys, c₁.todo, error'⟩ := by
        have here : Stand.after c.shown c.error (P.does enter (effects c.shown) c.todo) = some c₁ := one
        have there : ∀ shown error, (P.machine enter).next ⟨shown, c.todo, error⟩ =
            Stand.after shown error (P.does enter (effects c.shown) c.todo) := fun shown error =>
          congrArg (Stand.after shown error) (ahead.does (effects shown) (effects c.shown) c.todo)
        generalize P.does enter (effects c.shown) c.todo = d₁ at here there
        cases d₁ with
        | works w => cases here; exact ⟨[], by simp, fun shown error => ⟨error, by simp [there, Stand.after]⟩⟩
        | shows e w => cases here; exact ⟨[.effect e], rfl, fun shown error => ⟨error, there shown error⟩⟩
        | answers a w =>
            cases here; exact ⟨[.answer a], rfl, fun shown error => ⟨error, there shown error⟩⟩
        | cuts w => cases here; exact ⟨[], by simp, fun shown error => ⟨error, by simp [there, Stand.after]⟩⟩
        | raises x =>
            cases here; exact ⟨[], by simp, fun shown error => ⟨some x, by simp [there, Stand.after]⟩⟩
        | ends => cases here
      obtain ⟨ys, shown₂, others₂⟩ := first
      refine ⟨ys ++ xs, by rw [shown₁, shown₂, List.append_assoc], fun shown error => ?_⟩
      obtain ⟨error₁, one'⟩ := others₂ shown error
      obtain ⟨error₂, rest'⟩ := others (shown ++ ys) error₁
      exact ⟨error₂, by rw [Machine.run_succ, one', Option.bind_some, rest', List.append_assoc]⟩

/-- **If anything has been shown, somebody notices**: a program that does not look back and comes to an end
may be put back only if it has shown nothing since. -/
theorem started_again_only_if (ahead : P.LooksAhead enter) {c c' : Stand G K B S A E X} {n : ℕ}
    (ran : (P.machine enter).run n c = some c') (ends : (P.machine enter).Ends c fun _ => True)
    (same : SameToWhoeverWatches (P.machine enter) ⟨c'.shown, c.todo, c'.error⟩ (P.machine enter) c') :
    c'.shown = c.shown := by
  obtain ⟨m, d, all, stopped, -⟩ := ends
  obtain ⟨xs, shown, others⟩ := ahead.run all
  obtain ⟨error, again⟩ := others c'.shown c'.error
  have stopped' : (P.machine enter).next ⟨c'.shown ++ xs, d.todo, error⟩ = none := by
    have here : Stand.after d.shown d.error (P.does enter (effects d.shown) d.todo) = none := stopped
    have there : (P.machine enter).next ⟨c'.shown ++ xs, d.todo, error⟩ =
        Stand.after (c'.shown ++ xs) error (P.does enter (effects d.shown) d.todo) :=
      congrArg (Stand.after _ _) (ahead.does _ _ _)
    rw [there]
    revert here
    cases P.does enter (effects d.shown) d.todo <;> simp [Stand.after]
  obtain ⟨m', d', ran', stopped'', seen⟩ :=
    (same.ended (c'.shown ++ xs, error)).mp ⟨m, _, again, stopped', rfl⟩
  obtain ⟨-, rfl⟩ := Machine.stopped_unique all stopped (Machine.run_trans ran ran') stopped''
  have lists : d'.shown = c'.shown ++ xs := congrArg Prod.fst seen
  exact List.append_cancel_right (lists.symm.trans shown)

end Again

/-! ## Examples -/

namespace StartedAgain.Controls

/-- A program whose goals are scripts, and whose goals after an answer pass it on. -/
def program : Program (List (Act ℕ)) Unit Empty (List (Act ℕ)) ℕ ℕ Empty where
  ask := act
  after _ a := .answer a
  answered b := b.elim
  ended b := b.elim
  raised b := b.elim
  general _ g := .asked g
  native _ g := some (.asked g)

/-- What a program shows in the end. -/
def shows (c : Stand (List (Act ℕ)) Unit Empty (List (Act ℕ)) ℕ ℕ Empty) : List (Shown ℕ ℕ) :=
  (last (program.machine program.general) 20 c).shown

/-- Three steps have only worked: started again, the program shows the same. -/
theorem worked_only :
    let g := [Act.works, .works, .shows 1, .answers 7]
    let c := Work.start (.call g)
    let c' := last (program.machine program.general) 3 c
    c'.shown = [] ∧ shows c = [.effect 1, .answer 7] ∧
      shows ⟨c'.shown, c.todo, c'.error⟩ = [.effect 1, .answer 7] := by
  decide +kernel

/-- An effect has been shown. Started again, it comes twice. -/
theorem effect_comes_twice :
    let g := [Act.works, .shows 1, .works, .answers 7]
    let c := Work.start (.call g)
    let c' := last (program.machine program.general) 3 c
    shows c = [.effect 1, .answer 7] ∧
      shows ⟨c'.shown, c.todo, c'.error⟩ = [.effect 1, .effect 1, .answer 7] := by
  decide +kernel

/-- An answer has been given. Started again, it comes twice. -/
theorem answer_comes_twice :
    let g := [Act.works, .answers 7, .works, .answers 8]
    let c := Work.start (.call g)
    let c' := last (program.machine program.general) 3 c
    shows c = [.answer 7, .answer 8] ∧
      shows ⟨c'.shown, c.todo, c'.error⟩ = [.answer 7, .answer 7, .answer 8] := by
  decide +kernel

/-- A goal that looks whether its effect has already happened may be started again after it. So the condition
is necessary only for programs that do not look back. -/
theorem looks_back :
    let g := [Act.unless 1, .shows 1, .answers 7]
    let c := Work.start (.call g)
    let c' := last (program.machine program.general) 3 c
    c'.shown = [.effect 1] ∧ shows c = [.effect 1, .answer 7] ∧
      shows ⟨c'.shown, c.todo, c'.error⟩ = [.effect 1, .answer 7] := by
  decide +kernel

end StartedAgain.Controls

end Mettapedia.Machines.MixedExecution
