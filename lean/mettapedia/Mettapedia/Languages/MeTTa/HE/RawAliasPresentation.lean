module

public import Mettapedia.Languages.MeTTa.HE.FramePresentation

/-! A logical unifier can present a variable equality as an assignment.
This preserves the theory and the name support, but not the behavior
of an arbitrary raw comparison. Keep the alternatives as different
binding records instead of changing their subsequent interpretation.
HE's own merge never presents an equality this way, so no alternative is a
`unify` candidate. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawAliasPresentation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Completed (Frame)
open Spec.Eval.Steps (UnifyCandidateRel)
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open Spec.Type.Presentation.TypeSubst (typeVars)
open Spec.Bindings.ScopeObservation (specBindingVars)
open FramePresentation (Agrees)

def assignEdge (before : Bindings) (edge : String × String) : Bindings :=
  ⟨(edge.1, Atom.var edge.2) :: before.assignments, before.equalities.erase edge⟩

private theorem remains {before : Bindings} {edge pair : String × String} (seen : pair ∈ before.equalities) :
    pair = edge ∨ pair ∈ before.equalities.erase edge := by
  by_cases same : pair = edge
  · exact .inl same
  · exact .inr ((List.mem_erase_of_ne same).mpr seen)

theorem agreement {before : Bindings} {edge : String × String} (present : edge ∈ before.equalities) :
    BindingSourceAgreement before (assignEdge before edge) := by
  constructor
  · intro model
    constructor
    · intro old
      constructor
      · intro name value entry
        rcases List.mem_cons.mp (show (name, value) ∈ _ :: before.assignments from entry) with same | was
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          simpa only [applyTypeValuation] using old.2 edge.1 edge.2 present
        · exact old.1 name value was
      · intro left right found
        exact old.2 left right (List.mem_of_mem_erase found)
    · intro new
      constructor
      · intro name value found
        exact new.1 name value (List.mem_cons_of_mem _ found)
      · intro left right found
        rcases remains (edge := edge) found with equal | saved
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
          simpa only [applyTypeValuation] using new.1 edge.1 (.var edge.2) List.mem_cons_self
        · exact new.2 left right saved
  · intro name
    simp only [specBindingVars, assignEdge, List.flatMap_cons, typeVars, List.mem_append]
    constructor
    · rintro (assignment | equality)
      · exact .inl (.inr assignment)
      · obtain ⟨pair, found, nameSeen⟩ := List.mem_flatMap.mp equality
        rcases remains (edge := edge) found with rfl | saved
        · exact .inl (.inl nameSeen)
        · exact .inr (List.mem_flatMap.mpr ⟨pair, saved, nameSeen⟩)
    · rintro ((moved | assignment) | equality)
      · exact .inr (List.mem_flatMap.mpr ⟨edge, present, moved⟩)
      · exact .inl assignment
      · obtain ⟨pair, found, nameSeen⟩ := List.mem_flatMap.mp equality
        exact .inr (List.mem_flatMap.mpr ⟨pair, List.mem_of_mem_erase found, nameSeen⟩)

def useAssignment (before : Frame) (edge : String × String)
    (present : edge ∈ before.bindings.equalities) : Frame :=
  before.represent (assignEdge before.bindings edge) (agreement present)

theorem presented (before : Frame) (edge : String × String) (present : edge ∈ before.bindings.equalities) :
    Agrees before (useAssignment before edge present) := ⟨rfl, agreement present⟩

/-- The annotated environment is retained exactly. Each alternate record has the theory and the
names of the unification's record (`constraint_transport`), but it is no `unify` candidate
(`alternative_not_candidate`). -/
def alternatives (before : Frame) : List {next : Frame // Agrees before next} :=
  before.bindings.equalities.attach.map fun edge =>
    ⟨useAssignment before edge.val edge.property, presented before edge.val edge.property⟩

theorem useAssignment_listed (before : Frame) (edge : String × String) (present : edge ∈ before.bindings.equalities) :
    ⟨useAssignment before edge present, presented before edge present⟩ ∈ alternatives before :=
  List.mem_map.mpr ⟨⟨edge, present⟩, List.mem_attach _ _, rfl⟩

/-- A candidate moves to an agreeing frame whose record keeps HE's form. -/
theorem candidate_transport {target pattern : Atom} {incoming : Bindings} {before after : Frame}
    (same : Agrees before after) (source : UnifyCandidateRel target pattern incoming before.bindings)
    (shape : Spec.Match.SolutionTheory.HEAssignmentsNonVariable after.bindings) :
    UnifyCandidateRel target pattern incoming after.bindings := by
  obtain ⟨matched, selected, merged⟩ := source
  exact ⟨matched, selected, ⟨same.bindings.symm.trans merged.logical.1, after.certified.satisfiable⟩,
    shape⟩

/-- The constraint form moves to every agreeing frame, the alternatives included. -/
theorem constraint_transport {target pattern : Atom} {incoming : Bindings} {before after : Frame}
    (same : Agrees before after) (source : UnifyCandidateRel target pattern incoming before.bindings) :
    Spec.Eval.Steps.UnifyConstraintRel target pattern incoming after.bindings := by
  obtain ⟨matched, selected, merged⟩ := source
  exact ⟨matched, selected, same.bindings.symm.trans merged.logical.1, after.certified.satisfiable⟩

/-- **No alternative is a `unify` candidate**: its record holds the variable value `edge.1 := $edge.2`,
which HE never stores. -/
theorem alternative_not_candidate {target pattern : Atom} {incoming : Bindings} (before : Frame)
    (edge : String × String) (present : edge ∈ before.bindings.equalities) :
    ¬ UnifyCandidateRel target pattern incoming (useAssignment before edge present).bindings := by
  rintro ⟨_, _, merged⟩
  exact merged.nonVariable edge.1 edge.2 (by simp [useAssignment, Frame.represent, assignEdge])

end Mettapedia.Languages.MeTTa.HE.RawAliasPresentation
