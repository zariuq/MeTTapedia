module

public import Mettapedia.GSLT.Core.ScheduledProgress
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Inevitable
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Generated

/-!
# Exact and bounded completion in generated OSLF

Use a diamond to require a move and a box to check every outcome.
At depth zero the only acceptable states are terminal states satisfying
the postcondition. The same label selects the steps at every depth.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.InevitableObservation
open Mettapedia.Logic.Relation.IndependentNormalization (Normalizes OneStepDiamond)
open _root_.Relation

variable {X Y : Type*} {n : ℕ}

def Formula.finishedWith (label : StepLabel) (goal : Formula n) : Formula n :=
  .and (.necessarily label .bot) goal

def Formula.finishesIn (label : StepLabel) (goal : Formula n) : ℕ → Formula n
  | 0 => .finishedWith label goal
  | k+1 => .and (.possibly label .top) (.necessarily label (.finishesIn label goal k))

theorem generated_finishesIn {L : LanguageDef.Source} {label : StepLabel} {goal : Formula n}
    (admitted : LabelOf L label) (post : GeneratedBy L goal) (k : ℕ) :
    GeneratedBy L (.finishesIn label goal k) := by
  induction k with
  | zero => simp [Formula.finishesIn, Formula.finishedWith, GeneratedBy, admitted, post]
  | succ k ih => simp [Formula.finishesIn, GeneratedBy, admitted, ih]

namespace NativeStructure

variable (S : NativeStructure X) (env : Env X n) (label : StepLabel) (goal : Formula n)

theorem sat_finishedWith (x : X) :
    S.sat env (.finishedWith label goal) x ↔
      finished (fun u v => S.step u label v) (S.sat env goal) x := by
  simp [Formula.finishedWith, sat, finished, Mettapedia.Logic.Relation.IsNormal]

theorem sat_finishesIn (k : ℕ) (x : X) :
    S.sat env (.finishesIn label goal k) x ↔
      FinishesIn (fun u v => S.step u label v) (S.sat env goal) k x := by
  induction k generalizing x with
  | zero =>
    rw [Formula.finishesIn, S.sat_finishedWith]
    constructor
    · exact fun h => .stop h.1 h.2
    · intro h
      cases h with
      | stop norm ok => exact ⟨norm,ok⟩
  | succ k ih =>
    simp only [Formula.finishesIn, sat, and_true, ih]
    constructor
    · exact fun h => .move h.1 h.2
    · intro h
      cases h with
      | move live next => exact ⟨live,next⟩

/-- A single normalizing path with local diamonds gives the exact
completion formula for any related one-step execution policy. -/
theorem scheduled_completion {step : Y → Y → Prop} {link : Y → X → Prop}
    (diamonds : OneStepDiamond step)
    (policy : Schedule step (fun u v => S.step u label v) link)
    {start last : Y} {k : ℕ} (path : Normalizes step start k last)
    {x : X} (linked : link start x) (read : ∀ t, link last t → S.sat env goal t) :
    S.sat env (.finishesIn label goal k) x := by
  apply (S.sat_finishesIn env label goal k x).mpr
  exact policy.exact linked (finishesIn_of_normalizes diamonds path)
    (by rintro _ t represented rfl; exact read t represented)

/-- Grouping steps can change the observed clock. The same path still
guarantees eventual completion across all scheduled choices. -/
theorem grouped_completion {step : Y → Y → Prop} {link : Y → X → Prop}
    (diamonds : OneStepDiamond step)
    (policy : Schedule (TransGen step) (fun u v => S.step u label v) link)
    {start last : Y} {k : ℕ} (path : Normalizes step start k last)
    {x : X} (linked : link start x) (read : ∀ t, link last t → S.sat env goal t) :
    S.sat env (.inevitable label (.finishedWith label goal)) x := by
  rw [S.sat_inevitable]
  have goalEq : S.sat env (.finishedWith label goal) =
      finished (fun u v => S.step u label v) (S.sat env goal) :=
    funext fun state => propext (S.sat_finishedWith env label goal state)
  rw [goalEq]
  exact (policy.bound linked (finishesIn_of_normalizes diamonds path).within
    (by rintro _ t represented rfl; exact read t represented)).inevitable

end NativeStructure

end Mettapedia.OSLF.NativeTypes.GeneratedLogic
