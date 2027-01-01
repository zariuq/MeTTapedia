module

public import Mettapedia.Machines.MixedExecution.StandsFor

/-!
# Any goal may be handed over

A fast machine does some goals natively, and knows how. A general evaluator can do every goal. The fast
machine may hand any goal over: the general evaluator then gives the answers, one after the other, and
the fast machine goes on with each of them. When it comes back to the goal, the general evaluator is
asked for the next one.

**Which goals are handed over makes no difference to anybody who watches** (`any_choice`,
`same_whatever_is_handed_over`). The choice is free at each moment, for each occurrence, at any depth of
calls: it may depend on the goal, on where it stands, on everything that has happened before, on a clock.
The effects are the same and in the same order, so are the answers, the error is the same, and one program
runs for ever exactly if the other one does. Alternatives, cuts, `once`, collections and whoever catches
errors are parts of the program (`Machines.MixedExecution.Goals`), so nothing has to be said about them.

## What has to be true

One condition for each goal that can be done natively, by itself (`Program.Agrees`): the native way, *with
all goals inside it handed over*, stands for the general way (`StandsFor`). That means

* the same effects, answers and errors in the same order;
* what is left after an answer goes on in the same way whatever effects there have been in the meantime;
* the general evaluator makes at least one step for each step that is made natively, the steps in the
  goals inside counted as they are.

The last point is no matter of speed. Without it the theorem is false. Let `f` be a goal that is defined
as `f` itself, and let the general evaluator see this and say at once that there is no answer. Then `f`
with the inner `f` handed over has no answer either, and shows the same. But natively `f` never comes to
an end (`Machines.MixedExecution.Controls.loop_check`). An evaluator may be counted as slower than it is,
so the condition excludes only those that come to an end where the native way does not.

`Machines.MixedExecution.OwnData` shows that every general evaluator that runs the same definitions
satisfies it, whatever its own data look like.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

/-! ## Running for ever -/

section ForEver

variable {Y Z V : Type*}

/-- The machine never stops. -/
def RunsForEver (M : Machine Y V) (y : Y) : Prop := ∀ n, ∃ z, M.run n y = some z

theorem runsForEver_iff (M : Machine Y V) (y : Y) : RunsForEver M y ↔ ¬ M.Ends y fun _ => True := by
  constructor
  · rintro ever ⟨n, z, ran, stopped, -⟩
    obtain ⟨z', longer⟩ := ever (n + 1)
    rw [Machine.run_add, ran] at longer
    simp only [Option.bind_some, Machine.run_one, stopped, reduceCtorEq] at longer
  · intro never n
    rcases M.run_or_stops n y with ran | ⟨m, -, z, ran, stopped⟩
    · exact ran
    · exact absurd ⟨m, z, ran, stopped, trivial⟩ never

variable {A E X : Type*}

/-- **Nobody who watches can tell the two apart.** Whatever the one has shown at some moment, effects and
answers in their order, the other shows, too. The one stops exactly if the other does, having shown the
same, with the same error. And the one runs for ever exactly if the other does. -/
structure SameToWhoeverWatches (M : Machine Y (List (Shown A E) × Option X)) (y : Y)
    (N : Machine Z (List (Shown A E) × Option X)) (z : Z) : Prop where
  shown : ∀ xs, M.Sees y (fun seen => xs <+: seen.1) ↔ N.Sees z fun seen => xs <+: seen.1
  ended : ∀ seen, M.Ends y (· = seen) ↔ N.Ends z (· = seen)
  forEver : RunsForEver M y ↔ RunsForEver N z

theorem SameToWhoeverWatches.symm {M : Machine Y (List (Shown A E) × Option X)} {y : Y}
    {N : Machine Z (List (Shown A E) × Option X)} {z : Z} (same : SameToWhoeverWatches M y N z) :
    SameToWhoeverWatches N z M y :=
  ⟨fun xs => (same.shown xs).symm, fun seen => (same.ended seen).symm, same.forEver.symm⟩

theorem SameToWhoeverWatches.trans {W : Type*} {M : Machine Y (List (Shown A E) × Option X)} {y : Y}
    {N : Machine Z (List (Shown A E) × Option X)} {z : Z}
    {K : Machine W (List (Shown A E) × Option X)} {w : W} (first : SameToWhoeverWatches M y N z)
    (second : SameToWhoeverWatches N z K w) : SameToWhoeverWatches M y K w :=
  ⟨fun xs => (first.shown xs).trans (second.shown xs),
    fun seen => (first.ended seen).trans (second.ended seen), first.forEver.trans second.forEver⟩

theorem sameToWhoeverWatches {G K B S : Type*} {step : Way G K B S A E X}
    {M : Machine Y (List (Shown A E) × Option X)} {y : Y} {c : Stand G K B S A E X} {s k : ℕ}
    (goes : GoesOnFor M (machineOf step) s k y c) : SameToWhoeverWatches M y (machineOf step) c where
  shown xs := goes.sees_iff (shown_lasts step xs)
  ended _ := goes.ends_iff
  forEver := by rw [runsForEver_iff, runsForEver_iff, goes.ends_iff]

end ForEver

/-! ## Goals that are done natively -/

section Mixed

variable {G K B S A E X : Type*} (P : Program G K B S A E X)

/-- **The native way of a goal and the general one agree**, for each goal that can be done natively after
the effects `past`: the native way, with all goals inside it handed over, stands for the general way. -/
def Program.Agrees : Prop :=
  ∀ ⦃past : List E⦄ ⦃g : G⦄ ⦃w : Work G K B S A E X⦄, P.native past g = some w →
    StandsFor P.handingOver P.handingOver 0 past w (P.general past g)

variable {P} {enter : List E → G → Work G K B S A E X}

/-- If some goals are begun in another way, a step is the same as before, or what it leaves stands for
what would have been left. -/
theorem step_mixed
    (chosen : ∀ past g,
      StandsFor P.handingOver P.handingOver 0 past (enter past g) (P.general past g))
    (past : List E) (w : Work G K B S A E X) :
    P.does enter past w = P.handingOver past w ∨
      ∃ v v', P.does enter past w = .works v ∧ P.handingOver past w = .works v' ∧
        StandsFor P.handingOver P.handingOver 0 past v v' := by
  induction w with
  | call g => exact .inr ⟨enter past g, P.general past g, rfl, rfl, chosen past g⟩
  | andThen w k ih =>
      rcases ih with same | ⟨v, v', one, one', stands⟩
      · exact .inl (by simp only [Program.does, same])
      · exact .inr ⟨.andThen v k, .andThen v' k,
          by simp only [Program.does, one, Program.thenGoals],
          by simp only [Program.does, one', Program.thenGoals], stands.andThen k⟩
  | within w b ih =>
      rcases ih with same | ⟨v, v', one, one', stands⟩
      · exact .inl (by simp only [Program.does, same])
      · exact .inr ⟨.within v b, .within v' b, by simp only [Program.does, one, Program.inBox],
          by simp only [Program.does, one', Program.inBox], stands.within b⟩
  | either w u ih _ =>
      rcases ih with same | ⟨v, v', one, one', stands⟩
      · exact .inl (by simp only [Program.does, same])
      · refine .inr ⟨.either v u, .either v' u, by simp only [Program.does, one, orElse],
          by simp only [Program.does, one', orElse], ?_⟩
        have both := stands.either (v' := u) (w' := u) fun later _ => .refl _ later u
        rwa [zero_add] at both
  | _ => exact .inl rfl

/-- What stands for some work if all goals are handed over stands for it if some are begun in another
way. -/
theorem kept_mixed
    (chosen : ∀ past g,
      StandsFor P.handingOver P.handingOver 0 past (enter past g) (P.general past g)) :
    Kept (P.does enter) P.handingOver (StandsFor P.handingOver P.handingOver) := by
  intro k past v w stands
  have follows := stands.kept
  rcases step_mixed chosen past v with same | ⟨v₁, v₂, one, one', stands'⟩
  · rwa [same]
  · rw [one'] at follows
    rw [one]
    cases follows with
    | works ran related paid =>
        exact .works ran ((stands'.trans related).mono (zero_add _).le) paid

theorem Program.Agrees.natively (agrees : P.Agrees) (past : List E) (g : G) :
    StandsFor P.handingOver P.handingOver 0 past (P.natively past g) (P.general past g) := by
  unfold Program.natively
  cases known : P.native past g with
  | none => exact .refl _ past _
  | some w => exact agrees known

/-- **Some work done natively stands for the same work with all goals handed over**, wherever it occurs in
a larger program. -/
theorem Program.Agrees.stands (agrees : P.Agrees) (past : List E) (w : Work G K B S A E X) :
    StandsFor (P.does P.natively) P.handingOver 0 past w w :=
  ⟨_, kept_mixed agrees.natively, .refl _ past w⟩

/-! ## Any choice -/

variable (P) in
/-- **The machine that decides at every step.** If a goal is begun, `use` says whether it is done natively
(if it is known how) or handed over. It may look at the whole state of the program, at everything that has
been shown, and at a note of its own, which `after` changes at every step: a count of calls, a clock, a
list of decisions made elsewhere. -/
def Program.mixedMachine {N : Type*} (use : N → Stand G K B S A E X → Bool)
    (after : N → Stand G K B S A E X → N) :
    Machine (N × Stand G K B S A E X) (List (Shown A E) × Option X) :=
  (P.machine P.natively).deciding (P.machine P.general) use after

variable {N : Type*} {use : N → Stand G K B S A E X → Bool} {after : N → Stand G K B S A E X → N}

/-- **Any choice of what is handed over.** If the native way of each goal agrees with the general one, goal
by goal, the machine that hands over what it likes goes on for the machine that hands over everything,
from every state, and makes no more steps. -/
theorem any_choice (agrees : P.Agrees) (use : N → Stand G K B S A E X → Bool)
    (after : N → Stand G K B S A E X → N) (note : N) (c : Stand G K B S A E X) :
    GoesOnFor (P.mixedMachine use after) (P.machine P.general) 1 0 (note, c) c :=
  ((level_simulates (kept_mixed agrees.natively) (.refl _ · _)).deciding
    (level_simulates StandsFor.kept (.refl _ · _)) use after).goesOnFor ⟨rfl, rfl, .refl _ _ _⟩

/-- **Which goals are handed over makes no difference to anybody who watches.** -/
theorem same_as_general (agrees : P.Agrees) (note : N) (c : Stand G K B S A E X) :
    SameToWhoeverWatches (P.mixedMachine use after) (note, c) (P.machine P.general) c :=
  sameToWhoeverWatches (any_choice agrees use after note c)

/-- So any two ways to choose are the same. -/
theorem same_whatever_is_handed_over (agrees : P.Agrees) {N' : Type*}
    {use' : N' → Stand G K B S A E X → Bool} {after' : N' → Stand G K B S A E X → N'} (note : N)
    (note' : N') (c : Stand G K B S A E X) :
    SameToWhoeverWatches (P.mixedMachine use after) (note, c) (P.mixedMachine use' after')
      (note', c) :=
  (same_as_general agrees note c).trans (same_as_general agrees note' c).symm

/-- When the general evaluator, asked for everything, comes to an end after `m` steps, the mixed run comes
to the same end, and after no more steps. -/
theorem ends_no_later (agrees : P.Agrees) (note : N) {c c' : Stand G K B S A E X} {m : ℕ}
    (ran : (P.machine P.general).run m c = some c')
    (stopped : (P.machine P.general).next c' = none) :
    ∃ n ≤ m, ∃ z, (P.mixedMachine use after).run n (note, c) = some z ∧
      (P.mixedMachine use after).next z = none ∧
        (P.mixedMachine use after).seen z = (c'.shown, c'.error) := by
  obtain ⟨n, le, z, ran', stopped', seen⟩ :=
    (any_choice agrees use after note c).ends_within ran stopped
  exact ⟨n, by omega, z, ran', stopped', seen⟩

end Mixed

end Mettapedia.Machines.MixedExecution
