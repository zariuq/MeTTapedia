module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionProjection
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.QuestionCover

/-!
# One permission before learning, two identical tickets afterwards
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.TicketProjection

open QuestionTelescope Group Cover Projection
open TicketCover (ask queue issued desk)
open ReadingExample (N Z next origin advance)
open NumbersWithIdentity (Levels rules)

def disclose (c : Reading Tower.Head 1) := decide (c = ask Z)

def learned : Sub Tower.Head 1 0 := subst0 Z

theorem withheld :
    ¬ ∃ q, rows ((select disclose queue).map (move learned)) =
      rows (select q (move learned queue)) := by
  intro h
  have bad := descends_iff.mp h (ask Z) List.mem_cons_self (ask (.var 0))
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  simp [disclose,ask] at bad


theorem choices :
    rows ((select disclose queue).map (move learned)) = [ask Z] ∧
    rows (select (possible learned queue disclose) (move learned queue)) = [ask Z,ask Z] ∧
    rows (select (safe learned queue disclose) (move learned queue)) = [] := by
  simp [rows_move,selected,move_entries,disclose,possible,safe,learned,
    queue,Grouped.entries,inst,ask,next,subst,subst0,TicketCover.ticket]
  rfl

theorem before (lv : Levels) :
    let b : Grouped Tower.Head 0 := .one (ask Z)
    Observations (Typed (rules lv) .nil) (ProductAt (rules lv) .nil) (Typed (rules lv) .nil)
      b.source b.shape b.heads b.report := by
  have cut : select disclose queue = some (.one (ask Z)) := by
    simp [queue,select,disclose,ask,next,combine]
  exact transport (typed (SubstMor.single (origin lv (Γ := .nil))))
    (restrict_observation (issued lv) cut)

/-- A different substitution leaves the original zero distinguishable,
even though it merges the two *withheld* readings. -/
theorem later :
    (select disclose queue).map (move (subst0 (next Z))) =
      select (fun c => decide (c = ask Z)) (move (subst0 (next Z)) queue) := by
  apply move_select
  simp [queue,Grouped.entries,disclose,inst,ask,next,subst,subst0,TicketCover.ticket]
  rfl

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.TicketProjection
