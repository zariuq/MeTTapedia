module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaFrontier
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Liveness.FairRuns

/-!
# Scheduling a live program

Each turn consults the world at entry. The effect of dispatch is a bag
of already opened continuations, so later lookup can change without
changing that bag. Tasks can distinguish transitions by their endpoints
and budget. The finer observation of the exact selected rule belongs to
the individual invocation semantics.

Cancellation terminates a session while retaining its public world.
The weak and strong fairness results transport assumptions on schedules.
They give no fairness guarantee for an arbitrary search order.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Execution

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Liveness
open SourceLanguage Collection Frontier

variable {D : Discipline RuntimeSig [] ()}

abbrev Library (D : Discipline RuntimeSig [] ()) := World keys [] () → Program keys [] () D.Ty → Prop

inductive Session (D : Discipline RuntimeSig [] ()) where
  | active (frontier : Frontier.State D)
  | cancelled (world : World keys [] ()) (revisions : Revisions)

inductive Action (D : Discipline RuntimeSig [] ()) where
  | advance (fuel : Nat) (fromState toState : Frontier.State D)
  | cancel

variable (library : Library D) (supply : Nat → Region)
  (permit : Nat → Frontier.State D → Frontier.State D → Prop)

def allowed (mode : Mode) : Session D → Action D → Prop
  | .active s, .advance fuel a b =>
      a = s ∧ permit fuel s b ∧ ∃ p, library s.world p ∧ Frontier.Step D mode p supply fuel s b
  | .active _, .cancel => True
  | .cancelled .., _ => False

def next : Session D → Action D → Session D
  | .active _, .advance _ _ t => .active t
  | .active s, .cancel => .cancelled s.world s.revisions
  | .cancelled w rev, _ => .cancelled w rev

def system (mode : Mode) : LTS (Session D) (Action D) :=
  ⟨allowed library supply permit mode, next⟩

theorem system_eq :
    system library supply permit .source = system library supply permit .transform := by
  unfold system
  congr 1
  funext s a
  cases s with
  | cancelled => rfl
  | active s =>
    cases a with
    | cancel => rfl
    | advance fuel u v =>
      apply propext
      exact and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun _ => and_congr_right fun _ =>
          ⟨fun step => step.transfer .transform, fun step => step.transfer .source⟩

theorem executions_iff (s t : Session D) (actions : List (Action D)) :
    (system library supply permit .source).Exec s actions t ↔
      (system library supply permit .transform).Exec s actions t := by
  rw [system_eq]

/-- No additional turn can read stale work or repeat a committed effect
after a cancellation. -/
theorem cancel_iff (mode : Mode) (s : Frontier.State D) (rest : List (Action D))
    (t : Session D) :
    (system library supply permit mode).Exec (.active s) (.cancel :: rest) t ↔
      rest = [] ∧ t = .cancelled s.world s.revisions := by
  constructor
  · intro h
    cases h with
    | cons _ tail =>
      change (system library supply permit mode).Exec (.cancelled s.world s.revisions) rest t at tail
      cases tail with
      | nil => exact ⟨rfl, rfl⟩
      | cons impossible _ => exact False.elim impossible
  · rintro ⟨rfl,rfl⟩
    exact .cons True.intro (.nil _)

/-- The same infinite sequence of visits is lawful on either side.
Tasks may discriminate the entire source and target frontiers. -/
def fair (mode : Mode) (strong : Bool) (task : Action D → Prop)
    (states : Nat → Session D) (actions : Nat → Action D) : Prop :=
  ∃ r : Run (system library supply permit mode),
    r.state = states ∧ r.label = actions ∧
    if strong then r.StronglyFair task else r.WeaklyFair task

theorem fair_iff (strong : Bool) (task : Action D → Prop)
    (states : Nat → Session D) (actions : Nat → Action D) :
    fair library supply permit .source strong task states actions ↔
      fair library supply permit .transform strong task states actions := by
  unfold fair
  rw [system_eq]

theorem eventual_service (r : Run (system library supply permit .transform))
    (task : Action D → Prop) (fairness : r.WeaklyFair task) (start : Nat)
    (enabled : ∀ n ≥ start, (∀ m, start ≤ m → m < n → ¬ task (r.label m)) →
      (system library supply permit .source).TaskEnabled task (r.state n)) :
    ∃ n ≥ start, task (r.label n) := by
  apply fairness.fires start
  rw [system_eq] at enabled
  exact enabled

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Execution
