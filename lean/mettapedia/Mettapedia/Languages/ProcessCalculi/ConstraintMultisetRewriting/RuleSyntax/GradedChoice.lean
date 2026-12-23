module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ScoreBounds

/-! # Additional eligibility and choice on any execution

The domain of a choice consists of concrete occurrences that already
pass admission. A policy can further restrict it. This construction
also applies to held rules and to a world with its own local step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

open RuleSyntax.GradedAdmission
universe uO uT uH uS uF uOcc uQ uE uSite

namespace Interface.Execution
variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} [DecidableEq O] {S : Type uS} {F : S → Type uF}
  (A : Execution X O S F)

/-- Restrict the choices while preserving resource identity and the
effect of each surviving firing. -/
def restrict (guard : (s : S) → F s → Prop) : Execution X O S F where
  frame := A.frame
  knowledge := A.knowledge
  present := A.present
  select := A.select
  allows {s} f := A.allows f ∧ guard s f
  enabled f h := A.enabled f h.1
  result f h := A.result f h.1
  effect f h := A.effect f h.1
  along f h := A.along f h.1

theorem restrict_refines {V : Type uQ} [Preorder V] {read : A.Reading V} (stable : A.Refines read)
    (guard : (s : S) → F s → Prop) :
    (A.restrict guard).Refines (V := V) (fun s {_} σ => read s σ) := by
  intro s f h b σ
  exact stable f h.1 σ

variable {Q : Type uQ} [CompleteLattice Q] (bid : (s : S) → F s → Q)

noncomputable def rank : Execution X O S F :=
  A.restrict fun s f => best (eligible (fun g : F s => A.allows g) (bid s)) f

theorem rank_iff {s : S} (f : F s) :
    (A.rank bid).allows f ↔ A.allows f ∧ bid s f ≠ ⊥ ∧
      ∀ g : F s, A.allows g → ¬ bid s f < bid s g := by
  change A.allows f ∧ best _ _ ↔ _
  rw [eligible_best, and_self_left]

/-- Filtering after ranking loses an otherwise valid choice precisely
when a filtered-out competitor beats it. -/
theorem late_filter_iff (guard : (s : S) → F s → Prop) {s : S} (f : F s) :
    ((A.rank bid).restrict guard).allows f ↔
      ((A.restrict guard).rank bid).allows f ∧
        ∀ g : F s, A.allows g → ¬ guard s g → ¬ bid s f < bid s g := by
  change (A.rank bid).allows f ∧ guard s f ↔ _
  rw [rank_iff, rank_iff]
  constructor
  · rintro ⟨⟨a,pos,win⟩,ok⟩
    exact ⟨⟨⟨a,ok⟩,pos, fun i h => win i h.1⟩, fun i h _ => win i h⟩
  · rintro ⟨⟨⟨a,ok⟩,pos,win⟩,missing⟩
    refine ⟨⟨a,pos,fun i h => ?_⟩,ok⟩
    by_cases valid : guard s i
    · exact win i ⟨h,valid⟩
    · exact missing i h valid

end Interface.Execution

namespace RuleSyntax.GradedAdmission

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  (X : Interface.Frames Tm Hom) {O : Type uOcc} [DecidableEq O]
  {E : Extensions.{uO, uH, uE} Hom} {P : Program.{uO,uT,uSite} Tm} {Q : Type uQ}
  [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]

theorem rank_priority_iff (proper : (1 : Q) ≠ ⊥)
    (bid : (s : State Tm O) → Firing O E P s.frame → Q) (s : State Tm O) (f : Firing O E P s.frame) :
    ((step X O E P).toStep.execution.rank bid).allows (s := s) f ↔
      (priority X bid).Admits X s f := by
  rw [Interface.Execution.rank_iff, priority_iff X proper]
  rfl

#print axioms rank_priority_iff
#print axioms Interface.Execution.late_filter_iff

end RuleSyntax.GradedAdmission

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
