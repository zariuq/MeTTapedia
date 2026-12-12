module

public import Mettapedia.Languages.MeTTa.HE.Spec.Type
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.Completeness

/-!
# Models of an HE type comparison

At its root, `match_types` has two wildcards. Everywhere else the match
adds an equation between the types to the incoming binding theory.
The binding presentation can vary; its valuations and freshening support
cannot. The existence theorem below concerns finite models, not the mere
existence of a raw derivation for a constraint with no model.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Type.MatchModels

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open Presentation (TypeSubst)
open Spec.Bindings.ScopeObservation (specBindingVars)
open Spec.Bindings.ScopeObservation.ModelTransport
open Spec.Match.Merge (equalityGroundedSemantic)
open Spec.Match.SolutionTheory
open Spec.Match.ModelTheory (specMatch_assignmentsNonVariable specMerge_assignmentsNonVariable)
open QueryBindingProjection.SourceSupport (match_support merge_support)

def Widens (left right : Atom) : Prop :=
  left = Atom.undefinedType ∨ left = Atom.atomType ∨ right = Atom.undefinedType ∨ right = Atom.atomType

instance (left right : Atom) : Decidable (Widens left right) := by
  unfold Widens
  infer_instance

def Fits (valuation : String → Atom) (left right : Atom) : Prop :=
  Widens left right ∨ applyTypeValuation valuation left = applyTypeValuation valuation right

private theorem structural_witness {valuation : String → Atom} {left right : Atom} {bindings : Bindings}
    (matched : Spec.Match.Merge.MatchRel equalityGroundedSemantic left right bindings) :
    TypeBindingSatisfied valuation bindings ↔ applyTypeValuation valuation left = applyTypeValuation valuation right := by
  rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated, matchRel_solution_iff matched,
    ← encodeModelAtom_applyTypeValuation, ← encodeModelAtom_applyTypeValuation]
  exact ⟨fun equal => encodeModelAtom_injective equal, congrArg encodeModelAtom⟩

/-- Every declarative presentation denotes exactly the same solutions,
including on nested open terms and repeated variables. -/
theorem solutions {left right : Atom} {before after : Bindings}
    (matched : TypeMatchRel left right before after) (valuation : String → Atom) :
    TypeBindingSatisfied valuation after ↔ TypeBindingSatisfied valuation before ∧ Fits valuation left right := by
  cases matched with
  | undefinedLeft => simp [Fits, Widens]
  | atomLeft => simp [Fits, Widens]
  | undefinedRight => simp [Fits, Widens]
  | atomRight => simp [Fits, Widens]
  | structural leftUndefined leftAtom rightUndefined rightAtom structural merged =>
    have no : ¬ Widens left right := by simp [Widens, leftUndefined, leftAtom, rightUndefined, rightAtom]
    simp only [Fits, no, false_or]
    rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated, mergeRel_solution_iff merged]
    simp only [← specTypeBindingSatisfied_iff_heBindingSatisfied_translated]
    rw [structural_witness structural]

/-- The support used for allocating names keeps syntactic type variables,
even if a reflexive constraint leaves the set of solutions unchanged. -/
theorem support {left right : Atom} {before after : Bindings}
    (matched : TypeMatchRel left right before after) (name : String) :
    name ∈ specBindingVars after ↔ name ∈ specBindingVars before ∨
      (¬ Widens left right ∧ (name ∈ TypeSubst.typeVars left ∨ name ∈ TypeSubst.typeVars right)) := by
  cases matched with
  | undefinedLeft => simp [Widens]
  | atomLeft => simp [Widens]
  | undefinedRight => simp [Widens]
  | atomRight => simp [Widens]
  | structural leftUndefined leftAtom rightUndefined rightAtom structural merged =>
    rw [merge_support merged name, match_support structural name]
    simp [Widens, leftUndefined, leftAtom, rightUndefined, rightAtom]

theorem same_source {left right : Atom} {before one two : Bindings}
    (first : TypeMatchRel left right before one) (second : TypeMatchRel left right before two) :
    BindingSourceAgreement one two :=
  ⟨fun model => (solutions first model).trans (solutions second model).symm,
    fun name => (support first name).trans (support second name).symm⟩

theorem preserves_assignment_form {left right : Atom} {before after : Bindings}
    (matched : TypeMatchRel left right before after) (nonvariable : HEAssignmentsNonVariable before) :
    HEAssignmentsNonVariable after := by
  cases matched with
  | undefinedLeft | atomLeft | undefinedRight | atomRight => exact nonvariable
  | structural _ _ _ _ matching merging =>
    exact specMerge_assignmentsNonVariable merging nonvariable (specMatch_assignmentsNonVariable matching)

/-- A specific incoming valuation realizing the comparison earns a source
derivation that retains that valuation. This uses the recursive completeness
of the matcher and merge, not an assumption of their success. -/
theorem of_valuation {left right : Atom} {before : Bindings} {valuation : String → Atom}
    (nonvariable : HEAssignmentsNonVariable before)
    (prior : TypeBindingSatisfied valuation before) (fits : Fits valuation left right) :
    ∃ after, TypeMatchRel left right before after ∧ TypeBindingSatisfied valuation after := by
  by_cases wildcard : Widens left right
  · rcases wildcard with same | same | same | same
    · subst left; exact ⟨before, .undefinedLeft _ _, prior⟩
    · subst left; exact ⟨before, .atomLeft _ _, prior⟩
    · subst right; exact ⟨before, .undefinedRight _ _, prior⟩
    · subst right; exact ⟨before, .atomRight _ _, prior⟩
  · have agrees := fits.resolve_left wildcard
    have equation : HEAtomEquationSatisfied (fun name => encodeModelAtom (valuation name)) left right := by
      unfold HEAtomEquationSatisfied
      rw [← encodeModelAtom_applyTypeValuation, ← encodeModelAtom_applyTypeValuation, agrees]
    obtain ⟨matched, structural, holds⟩ := Spec.Match.Completeness.exists_specMatch_of_solution equation
    obtain ⟨after, merging, solved, _⟩ := Spec.Match.Completeness.exists_specMerge_of_solution
      ((specTypeBindingSatisfied_iff_heBindingSatisfied_translated _ _).mp prior)
      nonvariable holds (specMatch_assignmentsNonVariable structural)
    exact ⟨after, .structural (fun same => wildcard (Or.inl same))
      (fun same => wildcard (Or.inr (Or.inl same))) (fun same => wildcard (Or.inr (Or.inr (Or.inl same))))
      (fun same => wildcard (Or.inr (Or.inr (Or.inr same)))) structural merging,
      (specTypeBindingSatisfied_iff_heBindingSatisfied_translated _ _).mpr solved⟩

/-- Exact unbounded existence for the finite-model profile, without choosing
a preferred literal merge presentation. The hypothesis concerns the input
binding form and is preserved by matching. -/
theorem modelled_match_iff {left right : Atom} {before : Bindings}
    (nonvariable : HEAssignmentsNonVariable before) :
    (∃ after, TypeMatchRel left right before after ∧ ∃ valuation, TypeBindingSatisfied valuation after) ↔
      ∃ valuation, TypeBindingSatisfied valuation before ∧ Fits valuation left right := by
  constructor
  · rintro ⟨_, matched, valuation, model⟩
    exact ⟨valuation, (solutions matched valuation).mp model⟩
  · rintro ⟨valuation, prior, fits⟩
    obtain ⟨after, matched, model⟩ := of_valuation nonvariable prior fits
    exact ⟨after, matched, valuation, model⟩

namespace Controls

def repeatedParameter : Atom := .expression [.symbol "Pair", .var "item", .var "item"]
def pair (first second : String) : Atom := .expression [.symbol "Pair", .symbol first, .symbol second]

private theorem empty_nonvariable : HEAssignmentsNonVariable Bindings.empty := by
  intro _ _ member
  simp [Bindings.empty] at member

theorem a_nonlinear_compound_type_constrains_its_two_occurrences :
    ∃ output, TypeMatchRel repeatedParameter (pair "A" "A") Bindings.empty output ∧
      ∃ valuation, TypeBindingSatisfied valuation output := by
  apply (modelled_match_iff empty_nonvariable).mpr
  refine ⟨fun _ => .symbol "A", ?_⟩
  simp [Bindings.empty, TypeBindingSatisfied, Fits, repeatedParameter, pair, applyTypeValuation]

theorem unequal_arguments_cannot_have_the_same_parameter :
    ¬ ∃ output, TypeMatchRel repeatedParameter (pair "A" "B") Bindings.empty output ∧
      ∃ valuation, TypeBindingSatisfied valuation output := by
  intro accepted
  obtain ⟨valuation, _, fits⟩ := (modelled_match_iff empty_nonvariable).mp accepted
  simp [Fits, Widens, repeatedParameter, pair, Atom.undefinedType, Atom.atomType, applyTypeValuation] at fits
  exact (by decide : Atom.symbol "A" ≠ Atom.symbol "B") (fits.1.symm.trans fits.2)

end Controls

#print axioms solutions
#print axioms support
#print axioms same_source
#print axioms preserves_assignment_form
#print axioms modelled_match_iff
#print axioms Controls.a_nonlinear_compound_type_constrains_its_two_occurrences
#print axioms Controls.unequal_arguments_cannot_have_the_same_parameter

end Mettapedia.Languages.MeTTa.HE.Spec.Type.MatchModels
