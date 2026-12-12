module

public import Mettapedia.GSLT.Causality.HistoryPolicy
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-! # Remembering a signal and using it for an agent's purpose

A lamp marks one bed, then goes dark. Either valve remains physically
available. During irrigation the marked bed should receive the flow; during
a dry-bed test it must be protected while the other valve is exercised.
Both tasks share the same plant, logged run so far, and action consequences.
Only the criterion for a successful continuation changes.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.GreenhouseHistory
open Mettapedia.GSLT Mettapedia.GSLT.Causality
open HistoryMonad HistoryPolicy
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

inductive Bed where | west | east deriving DecidableEq, Repr
def Bed.other : Bed → Bed | .west => .east | .east => .west
inductive Panel where | start | dark | wet (bed : Bed) deriving DecidableEq, Repr
inductive Event where | flash (bed : Bed) | openValve (bed : Bed) deriving DecidableEq, Repr
inductive Fire : Panel → Panel → Event → Prop where
  | cue (b : Bed) : Fire .start .dark (.flash b)
  | flow (b : Bed) : Fire .dark (.wet b) (.openValve b)

def plant := equalityGSLT Panel (fun s t => ∃ e, Fire s t e)
def labels : EventLabels plant Event where
  labelled := Fire
  sound := fun {s t e} step => ⟨e,step⟩
  resp_left := by rintro x x' y e (rfl : x = x') h; exact ⟨y,h,rfl⟩
  resp_right := by rintro x y y' e h (rfl : y = y'); exact h

theorem labels_total : labels.Total := fun h => h

def afterCue (b : Bed) : plant.Term × FreeMonoid Event := (.dark, FreeMonoid.of (.flash b))

theorem cue_reachable (b : Bed) :
    (history labels).Step (.start,1) (afterCue b) :=
  (history_step_iff labels).mpr ⟨.flash b,.cue b,rfl⟩

theorem observable_consequence (marked opened : Bed) :
    (history labels).Step (afterCue marked)
      (.wet opened, (afterCue marked).2 * FreeMonoid.of (.openValve opened)) :=
  (history_step_iff labels).mpr ⟨.openValve opened,.flow opened,rfl⟩

theorem only_consequence (marked : Bed) (next : plant.Term × FreeMonoid Event)
    (step : (history labels).Step (afterCue marked) next) :
    ∃ b, next = (.wet b, (afterCue marked).2 * FreeMonoid.of (.openValve b)) := by
  obtain ⟨e,h,w⟩ := (history_step_iff labels).mp step
  obtain ⟨target,word⟩ := next
  change Fire .dark target e at h
  cases h with
  | flow b => exact ⟨b,Prod.ext rfl w⟩

inductive Task where | irrigate | protect deriving DecidableEq, Repr

def fulfills (task : Task) (marked : Bed) : Panel → Prop
  | .wet b => match task with
    | .irrigate => b = marked
    | .protect => b ≠ marked
  | _ => False

/-- Success is an authorized valve consequence satisfying the purpose. -/
def succeeds (task : Task) (marked opened : Bed) : Prop :=
  ∃ log, (history labels).Step (afterCue marked) (.wet opened, log) ∧
    fulfills task marked (.wet opened)

theorem succeeds_iff (task : Task) (marked opened : Bed) :
    succeeds task marked opened ↔ fulfills task marked (.wet opened) :=
  ⟨fun ⟨_,_,goal⟩ => goal, fun goal => ⟨_,observable_consequence marked opened,goal⟩⟩

def plan (task : Task) (marked : Bed) : Bed :=
  match task with | .irrigate => marked | .protect => marked.other

theorem unique_plan (task : Task) (marked opened : Bed) :
    succeeds task marked opened ↔ opened = plan task marked := by
  rw [succeeds_iff]
  cases task <;> cases marked <;> cases opened <;> simp [fulfills, plan, Bed.other]

/-- The flashing bed is recoverable from the genuine writer word. This
reader only acts at the decision point, after a single cue. -/
def act (task : Task) (word : FreeMonoid Event) : Option Bed :=
  match word.toList with
  | [.flash marked] => some (plan task marked)
  | _ => none

theorem act_exact (task : Task) (marked opened : Bed) :
    act task (afterCue marked).2 = some opened ↔ succeeds task marked opened := by
  rw [unique_plan]
  change some (plan task marked) = some opened ↔ _
  exact Option.some_inj.trans eq_comm

/-- Erasing the lamp history makes the irrigation task impossible even
though the panel still permits both valve actions. -/
theorem panel_insufficient :
    ¬ ∃ choose : Panel → Bed, ∀ b, succeeds .irrigate b (choose (afterCue b).1) := by
  rintro ⟨choose,works⟩
  have west : choose .dark = .west := (unique_plan ..).mp (works .west)
  have east : choose .dark = .east := (unique_plan ..).mp (works .east)
  cases west.symm.trans east

/-- Even complete access to the plant and its log cannot select one action
satisfying both purposes at this same decision point. -/
theorem log_does_not_determine_purpose (marked : Bed) :
    ¬ ∃ choose : plant.Term × FreeMonoid Event → Bed,
      ∀ task, succeeds task marked (choose (afterCue marked)) := by
  rintro ⟨choose,works⟩
  exact ((succeeds_iff ..).mp (works .protect)) ((succeeds_iff ..).mp (works .irrigate))

/-- To an observer of unrestricted future plant moves the two records are
bisimilar. An agent authorized to read the event word can distinguish them. -/
theorem indistinguishable_future_moves :
    (history labels).Bisimilar (afterCue .west) (afterCue .east) :=
  WriterGSLT.history_not_observational labels.grading
    (EventLabels.grading_total labels_total) .dark _ _

/-- A view of the pair (task, cue) is sufficient exactly when it never
merges situations that call for opposite interventions. -/
theorem sufficient_view_iff {K : Type*} (view : Task × Bed → K) :
    (∃ choose : Set.range view → Bed, ∀ h : Task × Bed,
      succeeds h.1 h.2 (choose ⟨view h, h, rfl⟩)) ↔
      ∀ h k : Task × Bed, view h = view k → plan h.1 h.2 = plan k.1 k.2 := by
  rw [decision_exists_iff]
  constructor
  · intro sufficient h k equal
    obtain ⟨b,works⟩ := sufficient (view k) ⟨k,rfl⟩
    exact ((unique_plan ..).mp (works h equal)).symm.trans ((unique_plan ..).mp (works k rfl))
  · rintro invariant _ ⟨k,rfl⟩
    exact ⟨plan k.1 k.2, fun h equal => (unique_plan ..).mpr (invariant h k equal).symm⟩

end Mettapedia.CognitiveArchitecture.GreenhouseHistory
