module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability
public import Mettapedia.Languages.MeTTa.HE.FirstSuccessSourceApplicability
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.MatchModels

@[expose] public section

/-!
# Checked closed-type comparisons for the pull planner

Outer wildcards keep the ordinary source frame. For closed types the
ordered match family follows the independently proved closed matcher,
including compound types. Unsupported open comparisons suspend the
planner rather than invent an empty answer.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullSymbolComparison

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.MatchModels (Widens)
open FirstSuccessSourceApplicability (ClosedTypeFits closed_type_match_iff closed_matchTypes_exact)
open HEImportedPullApplicability (Comparison)

def closedFamily (before : Frame) (left right : Atom) : Option (List Frame) :=
  if Widens left right then some [before] else
    if TypeSubst.typeVars left = [] ∧ TypeSubst.typeVars right = [] then
      some (if ClosedTypeFits left right then [before] else [])
    else none

private theorem checked_wildcard (policy : Policy) (before : Frame) (left right : Atom)
    (wide : Widens left right) : TypeCheckRel policy left before right (.inr before) := by
  apply TypeCheckRel.accepted
  apply Frame.TypeRenewRel.unchanged
  apply before.preserved_type_match
  rcases wide with same | same | same | same
  · rw [same]; exact .undefinedLeft _ _
  · rw [same]; exact .atomLeft _ _
  · rw [same]; exact .undefinedRight _ _
  · rw [same]; exact .atomRight _ _

theorem checked_family (policy : Policy) (before : Frame) (left right : Atom) (frames : List Frame)
    (answered : closedFamily before left right = some frames) :
    ∃ answer, TypeCheckRel policy left before right answer ∧ frames = checkedFrames [answer] := by
  by_cases wide : Widens left right
  · simp only [closedFamily, ite_eq_left wide, Option.some.injEq] at answered
    exact ⟨.inr before, checked_wildcard policy before left right wide, answered.symm⟩
  · simp only [closedFamily, ite_eq_right wide] at answered
    split at answered
    next closed =>
      by_cases fits : ClosedTypeFits left right
      · simp only [ite_eq_left fits, Option.some.injEq] at answered
        have typed := (closed_type_match_iff left right before.bindings before.bindings closed.1 closed.2).mpr
          ⟨fits, rfl⟩
        exact ⟨.inr before, .accepted (.unchanged (before.preserved_type_match policy typed)), answered.symm⟩
      · simp only [ite_eq_right fits, Option.some.injEq] at answered
        refine ⟨.inl right, .rejected ?_, answered.symm⟩
        intro output matched
        exact fits ((closed_type_match_iff left right before.bindings output closed.1 closed.2).mp matched.source).1
    next _ => cases answered

/-- The ordered binding family, not merely its support, is unchanged by
adding the contextual frames at a closed comparison. -/
theorem closed_family_ordered (before : Frame) (left right : Atom) (fuel : Nat)
    (leftClosed : TypeSubst.typeVars left = []) (rightClosed : TypeSubst.typeVars right = [])
    (enough : sizeOf left + sizeOf right + 2 ≤ fuel) :
    (closedFamily before left right).map (List.map Frame.bindings) =
      some (matchTypes left right before.bindings fuel) := by
  rw [closed_matchTypes_exact left right before.bindings fuel leftClosed rightClosed enough]
  unfold closedFamily
  by_cases wide : Widens left right
  · have fits : ClosedTypeFits left right := by
      rcases wide with same | same | same | same <;> simp [ClosedTypeFits, same]
    simp [wide, fits]
  · simp only [wide, ↓reduceIte, leftClosed, rightClosed, true_and]
    split <;> rfl

def comparison : Comparison (List Frame) :=
  Comparison.ofFamily fun thread before left right => .pure (closedFamily before left right, thread)

#print axioms checked_family
#print axioms closed_family_ordered

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullSymbolComparison

end
