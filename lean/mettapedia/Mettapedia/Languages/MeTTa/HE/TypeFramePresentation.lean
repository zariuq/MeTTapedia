module

public import Mettapedia.Languages.MeTTa.HE.FramePresentation
public import Mettapedia.Languages.MeTTa.HE.CheckedCastChoices
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.Completeness
public import Mettapedia.Languages.MeTTa.HE.CheckedPrimitiveUnify

/-! Scope comparison depends on support; modelled comparison depends on
the constraint theory. The historical structural merger additionally has
an input shape discipline. A separate law is needed to use the same
reasoning for unfiltered raw comparisons. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.TypeFramePresentation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied)
open Spec.Match.Completeness (exists_specMerge_of_solution)
open Spec.Match.ModelTheory (specMatch_assignmentsNonVariable specMerge_assignmentsNonVariable)
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)
open Spec.Bindings.ScopeObservation (LogicalMergeRel)
open Spec.Bindings.ScopeObservation.ModelTransport
open CheckedTypeComparison (Wild)
open Spec.Eval.Steps (UnifyCandidateRel UnifyConstraintRel unifyCandidate_congr_incoming)

theorem scope_support {first second : List String} {left right : Bindings}
    (inScope : ∀ name, name ∈ first ↔ name ∈ second) (binding : BindingSourceAgreement left right)
    (live : List Atom) (subject expected : Atom) (name : String) :
    name ∈ invocationTypeScope first live subject expected left ↔
      name ∈ invocationTypeScope second live subject expected right := by
  simp only [invocationTypeScope, List.mem_append, inScope, binding.support]

/-- A complete ordered fresh family is legal unchanged after a presentation
change. The new scope may store the same names in a different order. -/
theorem scoped_lookup {first second : List String} {before after : Bindings} (space : Space)
    (sameScope : ∀ name, name ∈ first ↔ name ∈ second) (binding : BindingSourceAgreement before after)
    (subject expected : Atom) (types : List Atom) :
    scopedTypeLookup first space before subject expected types ↔ scopedTypeLookup second space after subject expected types := by
  have saved := scope_support sameScope binding [] subject expected
  constructor
  · rintro ⟨raw, read, renamed⟩
    exact ⟨raw, read, renamed.restrict (fun name => (saved name).mpr)⟩
  · rintro ⟨raw, read, renamed⟩
    exact ⟨raw, read, renamed.restrict (fun name => (saved name).mp)⟩

theorem invocation_lookup {before after : Bindings} (binding : BindingSourceAgreement before after)
    (scope : List String) (live : List Atom) (subject expected : Atom) (space : Space) (types : List Atom) :
    scopedLookup (invocationTypeScope scope live subject expected before) space before subject expected types ↔
      scopedLookup (invocationTypeScope scope live subject expected after) space after subject expected types :=
  scoped_lookup space (scope_support (fun _ => Iff.rfl) binding live subject expected) binding subject expected types

/-- A finite-modelled comparison transports to a record with no bare
variable assignments, with the same exact output theory and support. -/
theorem compare {expected actual : Atom} {before after output : Bindings}
    (related : BindingSourceAgreement before after) (wellFormed : HEAssignmentsNonVariable after)
    (source : TypeMatchingPolicy.Rel .finite expected actual before output) :
    ∃ target, TypeMatchingPolicy.Rel .finite expected actual after target ∧
      BindingSourceAgreement output target ∧ HEAssignmentsNonVariable target := by
  have preserved (h : TypeMatchRel expected actual after after) (unchanged : output = before) :
      ∃ target, TypeMatchingPolicy.Rel .finite expected actual after target ∧
        BindingSourceAgreement output target ∧ HEAssignmentsNonVariable target := by
    refine ⟨after, ⟨h, ?_⟩, unchanged.symm ▸ related, wellFormed⟩
    obtain ⟨model, holds⟩ := source.2
    exact ⟨model, (related.solutions model).mp (unchanged ▸ holds)⟩
  have sourceComparison := source.1
  cases sourceComparison with
  | undefinedLeft => exact preserved (.undefinedLeft _ _) rfl
  | atomLeft => exact preserved (.atomLeft _ _) rfl
  | undefinedRight => exact preserved (.undefinedRight _ _) rfl
  | atomRight => exact preserved (.atomRight _ _) rfl
  | structural a b c d matched merged =>
    have original := merged.logicalMerge source.2
    obtain ⟨valuation, input, matching⟩ := original.common_model
    obtain ⟨target, chosen, model, shape⟩ := exists_specMerge_of_solution
      (heBindingSatisfied_of_specTypeBindingSatisfied ((related.solutions valuation).mp input)) wellFormed
      (heBindingSatisfied_of_specTypeBindingSatisfied matching) (specMatch_assignmentsNonVariable matched)
    have finite : ∃ valuation, TypeBindingSatisfied valuation target :=
      ⟨valuation, (specTypeBindingSatisfied_iff_heBindingSatisfied_translated valuation target).mpr model⟩
    have transferred := (LogicalMergeRel.congr_inputs related (.refl _)).mp original
    exact ⟨target, ⟨.structural a b c d matched chosen, finite⟩,
      transferred.outputs_agree (chosen.logicalMerge finite), shape⟩

theorem miss {expected actual : Atom} {before after : Bindings}
    (related : BindingSourceAgreement before after) (complete : HEAssignmentsNonVariable before)
    (source : ∀ output, ¬ TypeMatchingPolicy.Rel .finite expected actual before output) :
    ∀ target, ¬ TypeMatchingPolicy.Rel .finite expected actual after target := by
  intro target matched
  obtain ⟨output, licensed, _, _⟩ := compare related.symm complete matched
  exact source output licensed

theorem outputs_agree {expected actual : Atom} {before after left right : Bindings}
    (related : BindingSourceAgreement before after)
    (old : TypeMatchingPolicy.Rel .finite expected actual before left)
    (new : TypeMatchingPolicy.Rel .finite expected actual after right) : BindingSourceAgreement left right := by
  classical
  by_cases wild : Wild expected actual
  · rw [old.1.wildcard_output wild, new.1.wildcard_output wild]
    exact related
  · have ordinary : expected ≠ Atom.undefinedType ∧ expected ≠ Atom.atomType ∧
        actual ≠ Atom.undefinedType ∧ actual ≠ Atom.atomType := by simpa only [Wild, not_or] using wild
    obtain ⟨a, b, c, d⟩ := ordinary
    obtain ⟨_, chosen, oldMerge⟩ := old.1.structural_of_nonWildcard a b c d
    obtain ⟨_, selected, newMerge⟩ := new.1.structural_of_nonWildcard a b c d
    have first : UnifyConstraintRel expected actual before left := ⟨_, chosen, (oldMerge.logicalMerge old.2).comm⟩
    have second : UnifyConstraintRel expected actual after right := ⟨_, selected, (newMerge.logicalMerge new.2).comm⟩
    constructor
    · intro valuation
      rw [first.solutions, second.solutions, related.solutions valuation]
    · intro name
      obtain ⟨_, found, merged⟩ := first
      obtain ⟨_, other, further⟩ := second
      rw [merged.support, further.support, QueryBindingProjection.SourceSupport.match_support found,
        QueryBindingProjection.SourceSupport.match_support other, related.support name]

theorem output_shape {expected actual : Atom} {before after : Bindings}
    (ordinary : HEAssignmentsNonVariable before) (matched : TypeMatchRel expected actual before after) :
    HEAssignmentsNonVariable after := by
  cases matched with
  | undefinedLeft | atomLeft | undefinedRight | atomRight => exact ordinary
  | structural _ _ _ _ matched merged =>
    exact specMerge_assignmentsNonVariable merged ordinary (specMatch_assignmentsNonVariable matched)

end Mettapedia.Languages.MeTTa.HE.TypeFramePresentation
