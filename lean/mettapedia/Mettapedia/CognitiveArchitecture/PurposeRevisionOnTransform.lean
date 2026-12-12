module

public import Mettapedia.CognitiveArchitecture.TransformActuation
public import Mettapedia.GSLT.Core.HistoryResolver

/-! # A bilateral change of purpose in the world state

In this particular constitution, changing the shared purpose spends its
current occurrence and a grant from each of two parties naming the same
revision. Ordinary action permissions are separate labels. Ground-step
admission checks this requirement for every selection of occurrences.
Issuance by the two parties is assumed to be protected by the environment.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.PurposeRevisionOnTransform
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep NamesOnTheStep.IssuingControls
open FragmentsOfTheStep.GroundFirings (ground_valid solved_of_valid)

def purpose (n : ℕ) := Expr.app (.sym 10) (.sym n)
def transitionLabel (tag old new : ℕ) := Expr.app (.app (.sym tag) (.sym old)) (.sym new)
def endorsement (party : Bool) (old new : ℕ) := transitionLabel (if party then 11 else 12) old new

def revise (old new : ℕ) : RuleInstance Expr :=
  ⟨[purpose old,endorsement false old new,endorsement true old new],[],[],[],
    [purpose new, transitionLabel 13 old new]⟩

private theorem corresponding {ts : List Expr} {ids : List Occ}
    (pairs : List.Forall₂ (fun t (o : Occ) => t = o.1) ts ids) {t : Expr} (member : t ∈ ts) :
    ∃ o ∈ ids, o.1 = t := by
  induction pairs with
  | nil => cases member
  | cons eq _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_,List.mem_cons_self,eq.symm⟩
    · obtain ⟨o,inside,same⟩ := ih later
      exact ⟨o,List.mem_cons_of_mem _ inside,same⟩

theorem requires_both {old new : ℕ} {before after : Conf}
    (step : Step ground Prod.fst (revise old new) before after) (party : Bool) :
    ∃ o ∈ before.present, o.1 = endorsement party old new := by
  obtain ⟨sel,legal,rfl⟩ := step
  have paired := (Selection.models_problem ground legal (solved_of_valid legal)).2.1
  have required : endorsement party old new ∈ (revise old new).take := by cases party <;> simp [revise]
  obtain ⟨o,member,same⟩ := corresponding paired required
  exact ⟨o,legal.occurrences.taken_subset (List.mem_toFinset.mpr member),same⟩

def p0 : Occ := (purpose 0,0)
def left : Occ := (endorsement false 0 1,0)
def right : Occ := (endorsement true 0 1,0)
def agreed : Conf := ⟨[],{p0,left,right}⟩
def mismatch : Conf := ⟨[],{p0,left,(endorsement true 0 2,0)}⟩
private def chosen : Selection Occ := ⟨[p0,left,right],[],[(purpose 1,0),(transitionLabel 13 0 1,0)]⟩

theorem revision_fires_once :
    ∃ after, Step ground Prod.fst (revise 0 1) agreed after ∧ (purpose 1,0) ∈ after.present ∧
      (transitionLabel 13 0 1,0) ∈ after.present ∧ ¬ ∃ last, Step ground Prod.fst (revise 0 1) after last := by
  have valid : chosen.Valid ground Prod.fst (revise 0 1) agreed := by
    apply ground_valid <;> first | decide | simp [agreed,revise]
  refine ⟨_,⟨chosen,valid,rfl⟩,by decide,by decide,?_⟩
  rintro ⟨last,replay⟩
  have absent : ¬ ∃ o ∈ (chosen.result Prod.fst (revise 0 1) agreed).present, o.1 = endorsement true 0 1 := by decide
  exact absent (requires_both replay true)

theorem conflicting_endorsements_block :
    ¬ ∃ after, Step ground Prod.fst (revise 0 1) mismatch after := by
  rintro ⟨after,step⟩
  have absent : ¬ ∃ o ∈ mismatch.present, o.1 = endorsement true 0 1 := by decide
  exact absent (requires_both step true)

end Mettapedia.CognitiveArchitecture.PurposeRevisionOnTransform
