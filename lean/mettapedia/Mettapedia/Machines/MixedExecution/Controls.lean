module

public import Mettapedia.Machines.MixedExecution.AnyChoice
public import Mettapedia.Machines.MixedExecution.Scripts

/-!
# Evaluators that do not agree

`Machines.MixedExecution.AnyChoice` asks one thing of each goal that can be done natively: the native way, with
all goals inside it handed over, stands for the general way (`Program.Agrees`). Here are four ways to miss it,
each with a program in which somebody who watches sees the difference:

* `order_lost`: the same answers in another order;
* `effect_repeated`: an attempt that has already printed something hands the goal over;
* `binding_forgotten`: an answer without the value of a variable that the caller has, too;
* **`loop_check`**: a goal that is defined as itself. The general evaluator sees this and says at once that
  there is no answer. With the inner goal handed over, the native way shows the same, and so nothing is wrong
  as long as nobody counts. But natively it runs for ever, and the general evaluator does not. So the steps
  have to be counted.

A positive example, with four ways to divide the work, is `OwnData.Example.four_divisions`
(`Machines.MixedExecution.OwnData`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

/-- **If somebody sees a difference, they do not agree.** -/
theorem not_agrees {G K B S A E X : Type*} {P : Program G K B S A E X} {g : G} {w : Work G K B S A E X}
    (known : P.native [] g = some w) {one other : List (Shown A E) × Option X}
    (natively : (P.machine P.general).Ends w.start (· = one))
    (generally : (P.machine P.general).Ends (Work.call g).start (· = other)) (differ : one ≠ other) :
    ¬ P.Agrees := by
  intro agrees
  have goes := StandsFor.goesOnFor (P := P) (shown := []) (agrees known) none
  obtain ⟨n, c, ran, stopped, seen⟩ := goes.ends_iff.mp natively
  obtain ⟨m, d, ran', stopped', seen'⟩ := generally
  have begun : (P.machine P.general).run (1 + n) (Work.call g).start = some c :=
    Machine.run_trans (Machine.run_one ..) ran
  obtain ⟨-, rfl⟩ := Machine.stopped_unique begun stopped ran' stopped'
  exact differ (seen.symm.trans seen')

namespace Controls

/-- The variables of the caller, and their values, if they have one. -/
abbrev Values := List (ℕ × ℕ)

/-- What there is to do in these programs. The only goal is `()`. A goal after an answer is a number: it asks for
the value of this variable. -/
abbrev Task := Work Unit ℕ Empty (List (Act Values)) Values ℕ Empty

/-- The general evaluator follows the script `general`, and the native way is `native`. -/
def program (general : List (Act Values)) (native : Task) :
    Program Unit ℕ Empty (List (Act Values)) Values ℕ Empty where
  ask := act
  after x values := .answer (values.filter fun p => p.1 = x)
  answered b := b.elim
  ended b := b.elim
  raised b := b.elim
  general _ _ := .asked general
  native _ _ := some native

/-- What is shown in the end, if all goals inside are handed over. -/
def shows (P : Program Unit ℕ Empty (List (Act Values)) Values ℕ Empty) (w : Task) :
    List (Shown Values ℕ) := (last (P.machine P.general) 20 w.start).shown

/-- The goal has the answers 1 and 2 for the variable 1. The native way gives them in the other order. -/
theorem order_lost :
    let native : Task := .asked [.answers [(1, 2)], .answers [(1, 1)]]
    let P := program [.answers [(1, 1)], .answers [(1, 2)]] native
    shows P (.call ()) = [.answer [(1, 1)], .answer [(1, 2)]] ∧
      shows P native = [.answer [(1, 2)], .answer [(1, 1)]] := by
  decide +kernel

/-- The goal prints 5 and answers. The native way has printed 5, finds something that it does not know, and
hands the goal over: 5 is printed twice. -/
theorem effect_repeated :
    let native : Task := .shows 5 (.call ())
    let P := program [.shows 5, .answers [(1, 1)]] native
    shows P (.call ()) = [.effect 5, .answer [(1, 1)]] ∧
      shows P native = [.effect 5, .effect 5, .answer [(1, 1)]] := by
  decide +kernel

/-- The goal gives values to the variables 1 and 2, which the caller has both. The answer comes back without the
value of 2, and the next goal, which asks for it, finds none. -/
theorem binding_forgotten :
    let native : Task := .asked [.answers [(1, 7)]]
    let P := program [.answers [(1, 7), (2, 8)]] native
    shows P (.andThen (.call ()) 2) = [.answer [(2, 8)]] ∧
      shows P (.andThen native 2) = [.answer []] := by
  decide +kernel

/-- None of the three agrees. -/
theorem none_agrees :
    ¬ (program [.answers [(1, 1)], .answers [(1, 2)]] (.asked [.answers [(1, 2)], .answers [(1, 1)]])).Agrees ∧
    ¬ (program [.shows 5, .answers [(1, 1)]] (.shows 5 (.call ()))).Agrees ∧
    ¬ (program [.answers [(1, 7), (2, 8)]] (.asked [.answers [(1, 7)]])).Agrees := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact not_agrees (g := ()) rfl (last_ends _ 20 _ (by decide +kernel)) (last_ends _ 20 _ (by decide +kernel))
      (fun same => absurd (congrArg Prod.fst same) (by decide +kernel))

/-- `(= (f) (f))`, and a general evaluator that sees the loop and says that there is no answer. -/
def loops : Program Unit ℕ Empty (List (Act Values)) Values ℕ Empty := program [] (.call ())

/-- **The steps have to be counted.** If nobody counts, the native way of `f` stands for the general one: with
the inner `f` handed over, both show nothing and come to an end. But if `f` is always done natively, it runs
for ever. So the condition must not be weakened to one that does not count (`Program.Agrees` has the credit 0,
and `StandsFor` with the credit `⊤` is not enough). -/
theorem loop_check :
    (∀ past w, loops.native past () = some w →
      StandsFor loops.handingOver loops.handingOver ⊤ past w (loops.general past ())) ∧
    (loops.machine loops.general).Ends (Work.call ()).start (· = ([], none)) ∧
    RunsForEver (loops.machine loops.natively) (Work.call ()).start ∧ ¬ loops.Agrees := by
  have uncounted : ∀ past w, loops.native past () = some w →
      StandsFor loops.handingOver loops.handingOver ⊤ past w (loops.general past ()) := by
    intro past w known
    obtain rfl := Option.some.inj known
    refine .of_step (.works (k' := 0) (.stay _) ((StandsFor.refl loops.handingOver past _).mono le_rfl) ?_)
    simp
  have ends : (loops.machine loops.general).Ends (Work.call ()).start (· = ([], none)) :=
    last_ends (loops.machine loops.general) 5 (Work.call ()).start (by decide +kernel)
  have forEver : RunsForEver (loops.machine loops.natively) (Work.call ()).start := by
    intro n
    refine ⟨(Work.call ()).start, ?_⟩
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Machine.run_succ]
        exact ih
  refine ⟨uncounted, ends, forEver, fun agrees => ?_⟩
  have same := (same_as_general agrees (N := Unit) (use := fun _ _ => true) (after := fun _ _ => ())
    () (Work.call ()).start).ended ([], none)
  obtain ⟨n, z, ran, stopped, -⟩ := same.mpr ends
  have stays : ∀ n, (loops.mixedMachine (N := Unit) (fun _ _ => true) (fun _ _ => ())).run n
      ((), (Work.call ()).start) = some ((), (Work.call ()).start) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Machine.run_succ]; exact ih
  rw [stays n] at ran
  cases ran
  cases stopped

end Controls

end Mettapedia.Machines.MixedExecution
