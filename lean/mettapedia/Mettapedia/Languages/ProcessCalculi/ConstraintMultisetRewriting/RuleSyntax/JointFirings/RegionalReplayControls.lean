module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.RegionalReplay
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.EveryControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.AskTimingControls

/-! # A reused selection and three boundaries on reuse -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.RegionalReplay.Controls

open Examples (X E Tm c)
open _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Controls (atoms action)
open EveryControls (takeAt twoTokens tokensAt takeAt_admitted consume_ground)
open Mettapedia.Logic.LP (Subst)

def first := takeAt 0 10
def second := takeAt 1 11
def next := first.firing.result X twoTokens

theorem two_independent_tokens :
    second.firing.Admits X next ∧ (second.firing.result X next).present = {10,11} := by
  have ga := takeAt_admitted (W := {0,1}) (o := 0) (n := 10) (by decide) (by decide)
  have ra := takeAt_admitted (W := {0,1}) (o := 1) (n := 11) (by decide) (by decide)
  have disjoint : Apart action twoTokens first.firing second := by
    constructor
    · intro o sel
      change o ∈ [1] ∨ o ∈ ([] : List Nat) ∨ o ∈ [11] at sel
      change o ∉ [0] ∧ o ∉ [10]
      simp at sel ⊢
      omega
    · intro _ _ _ p hp
      cases hp
    · intro _ _ _ p hp
      cases hp
  have fresh := Examples.fresh_of_ground action next second.firing consume_ground
  have joint : X.Solvable (a := PUnit.unit) (first.firing.information X twoTokens ++ second.own X twoTokens) := by
    refine ⟨PUnit.unit,Subst.id atoms,fun eq mem => ?_⟩
    change eq ∈ [(c 1,c 1),(c 1,c 1)] at mem
    have same : eq = (c 1,c 1) := by simpa using mem
    subst eq; rfl
  exact ⟨(replay action twoTokens first.firing second ga ra disjoint fresh joint).1, by decide +kernel⟩

private theorem matching_before (n : Nat) :
    matchesAt X (a := PUnit.unit) (b := PUnit.unit) (Subst.id atoms) twoTokens.label twoTokens.present (c n) =
      (if n = 1 then {0,1} else ∅) := by
  classical
  ext o
  rw [mem_matchesAt]
  change ((o ∈ ({0,1} : Finset Nat)) ∧ c n = c 1) ↔ _
  by_cases h : n = 1 <;> simp [h,c]

private theorem matching_after (n : Nat) :
    matchesAt X (a := PUnit.unit) (b := PUnit.unit) (Subst.id atoms) next.label next.present (c n) =
      (if n = 1 then {1} else if n = 2 then {10} else ∅) := by
  classical
  ext o
  rw [mem_matchesAt]
  have present : next.present = {1,10} := by decide +kernel
  rw [present]
  have lab : next.label o = if o = 10 then c 2 else c 1 := by
    by_cases ten : o = 10
    · subst o; rfl
    · change (first.firing.result X twoTokens).label o = _
      rw [first.firing.result_label_other (s := twoTokens) (by simpa [first,takeAt] using ten)]
      simp [ten]; rfl
  rw [lab]
  by_cases a : n = 1 <;> by_cases b : n = 2 <;> by_cases ten : o = 10 <;>
    simp [a,b,ten,c,X,OneFrame.frames,action,Interface.Frames.ofSubstitution,
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FirstOrder.action]

/-- The same real commit inserts a previously absent label and consumes one
of two matching copies. Both old guard answers have become wrong. -/
theorem make_and_take_invalidate :
    (checkHolds X (a := PUnit.unit) (b := PUnit.unit) (Subst.id atoms) twoTokens.label twoTokens.present (.predicate .none (c 2)) ∧
     ¬ checkHolds X (a := PUnit.unit) (b := PUnit.unit) (Subst.id atoms) next.label next.present (.predicate .none (c 2))) ∧
    (checkHolds X (a := PUnit.unit) (b := PUnit.unit) (Subst.id atoms) twoTokens.label twoTokens.present (.count (c 1) 2) ∧
     ¬ checkHolds X (a := PUnit.unit) (b := PUnit.unit) (Subst.id atoms) next.label next.present (.count (c 1) 2)) := by
  constructor
  · rw [checkHolds_predicate_iff, checkHolds_predicate_iff]
    change (matchesAt _ _ _ _ _ = ∅ ∧ ¬ matchesAt _ _ _ _ _ = ∅)
    rw [matching_before,matching_after]
    decide
  change (matchesAt _ _ _ _ _).card = 2 ∧ ¬ (matchesAt _ _ _ _ _).card = 2
  rw [matching_before,matching_after]
  decide

#print axioms two_independent_tokens
#print axioms make_and_take_invalidate

/-- Telling an equation, without changing the rows tested by this same
guard, can turn refusal into admission. Thus a cached *negative* verdict
does not follow from unchanged row footprints. -/
theorem a_tell_changes_the_verdict :
    AskTimingControls.selfFiring.Admits AskTimingControls.X AskTimingControls.emptyState ∧
      ¬ AskTimingControls.selfFiring.AdmitsBeforeTells AskTimingControls.X AskTimingControls.emptyState :=
  ⟨AskTimingControls.self_after,AskTimingControls.self_before_refused⟩

#print axioms a_tell_changes_the_verdict

/-- A prior admitted firing leaves the *entire* row population unchanged
and binds a caller unknown. A later equality test is now entailed. -/
theorem rows_alone_miss_prior_tell :
    let s := Examples.openRequest
    let t := Examples.answerFiring.result X s
    Examples.answerFiring.Admits X s ∧ t.present = s.present ∧ t.label = s.label ∧
      (∀ σ : Subst atoms, X.Models (a := PUnit.unit) (b := PUnit.unit) σ t.knowledge → σ 0 = c 5) ∧
      ¬ (∀ σ : Subst atoms, X.Models (a := PUnit.unit) (b := PUnit.unit) σ s.knowledge → σ 0 = c 5) := by
  refine ⟨Examples.answer_admitted,by decide +kernel,rfl,Examples.answer_binds_caller,?_⟩
  intro all
  have wrong := all (Examples.everywhere 9) (by intro eq mem; cases mem)
  cases wrong

#print axioms rows_alone_miss_prior_tell
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.RegionalReplay.Controls
