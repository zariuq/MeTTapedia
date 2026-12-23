module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.ConsultRevision
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.ConsultTrials

/-!
# Keeping the right recommendation

The earlier best response survives a tie and a denied offer. A higher
qualified reply defeats it, with or without a change of order. Removing
the rival is enough to restore maximality. Equal edits alone say nothing
about whether the old decision itself has survived.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Markets.Examples

open Worlds.Packages (extend)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Examples (X Tm)
open Consult.Trials (first second late denied roster initial)
open Decisions
open LocalProgram (consistent)

def tie : Offer := ⟨11,true,4⟩
def now (ps : List Offer) :=
  offer X PUnit.unit roster ps first (by decide) rfl

theorem earlier : (elected X).allows initial := by
  have yes := Trials.lost_priority.2.2.1
  refine ⟨yes.1,?_⟩
  rintro f ok ⟨eq,i,h⟩
  apply yes.2 f ok
  cases i with
  | first => exact ⟨eq,Or.inl h⟩
  | second => exact ⟨eq,Or.inr h⟩

theorem table (batch : List Offer) :
    (examine first.priority batch).1 = true ↔ (elected X).allows (now batch) :=
  (review X PUnit.unit roster [] first (by decide) rfl batch batch earlier
    (List.Subset.refl _) (by simp)).1

theorem tie_survives :
    (elected X).allows (now [denied,tie,second]) ∧
    examine first.priority [denied,tie,second] = (true,3) :=
  ⟨(table _).mp rfl,rfl⟩

theorem loss :
    ¬ (elected X).allows (now [denied,tie,late,second]) ∧
    examine first.priority [denied,tie,late,second] = (false,3) ∧
    examine first.priority [late,denied,tie,second] = (false,1) :=
  ⟨fun h => Bool.false_ne_true ((table _).mpr h),rfl,rfl⟩

theorem withdrawal :
    (elected X).allows (now [second]) ∧ examine first.priority [] = (true,0) := by
  have legal := (review X PUnit.unit roster [denied,tie,second] first (by decide) rfl
    [second] [] tie_survives.1 (List.nil_subset _) (by simp)).1
  exact ⟨legal.mp rfl,rfl⟩

theorem omission :
    (examine first.priority [tie]).1 = true ∧
    ¬ (elected X).allows (now [tie,late]) :=
  ⟨rfl,fun h => Bool.false_ne_true ((table _).mpr h)⟩

theorem amended :
    let more := second :: roster
    let fresh := offer X PUnit.unit more [] first (by decide) rfl
    (A X).allows fresh ∧ fresh.change = initial.change ∧
    ¬ Preparation.validates (extend X Row) (consistent (extend X Row)) (D X) _
      (incumbent X PUnit.unit roster [] first (by decide) rfl)
      [] (WorldAt (Tm := Tm) PUnit.unit more []).present
        (WorldAt (Tm := Tm) PUnit.unit more []).label := by
  have h := renewed X PUnit.unit roster [] first (by decide) rfl []
    (second :: roster) (by decide)
  refine ⟨h.1,h.2,?_⟩
  exact fun valid => (by decide : roster ≠ second :: roster)
    ((same_record X PUnit.unit roster [] first (by decide) rfl [] (second :: roster)).mp valid)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Markets.Examples
