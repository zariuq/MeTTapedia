module

public import Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedDecision
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.Completeness

/-! Decide whether an equality-grounded equation has a viable instance in a
finite caller theory. The returned representative uses a solved presentation
and retains its entire source name support, including reflexive occurrences.
It is not a choice of the raw record that a later continuation must read. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedEquationDecision

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Frame)
open Spec.Eval.Steps (UnifyCandidateRel)
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.Presentation.TypeSubst (typeVars)
open Spec.Type.Presentation.Freshness (exists_mem_of_mem_typeVarsList)
open Spec.Type.Presentation.BindingTheory (bindingAtomEquations bindingLeftPacket bindingRightPacket bindingPacket_equation_iff)
open Spec.Type.Presentation.Theory (TypeSubstSatisfied presentedValuation normal_presentedValuation_satisfied)
open Spec.Type.Presentation.Completeness
open Spec.Bindings.ScopeObservation (LogicalMergeRel specBindingVars)
open Spec.Bindings.ScopeObservation.ModelTransport (encodeModelAtom_applyTypeValuation
  specTypeBindingSatisfied_iff_heBindingSatisfied_translated)
open Spec.Match.SolutionTheory (HEAtomEquationSatisfied encodeModelAtom)
open QueryBindingProjection.SourceSupport (match_support)

def lhs (left : Atom) (incoming : Bindings) : Value := Value.ofAtom (.expression [bindingLeftPacket incoming, left])
def rhs (right : Atom) (incoming : Bindings) : Value := Value.ofAtom (.expression [bindingRightPacket incoming, right])

private theorem equation_iff (valuation : String → Atom) (left right : Atom) (incoming : Bindings) :
    applyTypeValuation valuation (lhs left incoming).erase = applyTypeValuation valuation (rhs right incoming).erase ↔
      TypeBindingSatisfied valuation incoming ∧ applyTypeValuation valuation left = applyTypeValuation valuation right := by
  simp only [lhs, rhs, Value.erase_ofAtom, applyTypeValuation, List.map_cons, List.map_nil,
    Atom.expression.injEq, List.cons.injEq, bindingPacket_equation_iff, and_true]

private theorem empty_satisfied (valuation : String → Atom) :
    TypeSubstSatisfied valuation (Value.eraseEnvironment Frame.empty.environment) := by
  simp [Frame.empty, Value.eraseEnvironment, TypeSubstSatisfied]

private theorem any_equation_name {incoming : Bindings} {entry : Atom × Atom} {name : String}
    (present : entry ∈ bindingAtomEquations incoming) (occurs : name ∈ typeVars entry.1 ∨ name ∈ typeVars entry.2) :
    name ∈ specBindingVars incoming := by
  simp only [bindingAtomEquations, List.mem_append] at present
  rcases present with assigned | equal
  · obtain ⟨⟨key, value⟩, stored, rfl⟩ := List.mem_map.mp assigned
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨(key, value), stored, by simpa [typeVars] using occurs⟩
  · obtain ⟨⟨first, second⟩, stored, rfl⟩ := List.mem_map.mp equal
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨(first, second), stored, by simpa [typeVars] using occurs⟩

private theorem packet_names (side : Bool) (incoming : Bindings) (name : String)
    (occurs : name ∈ typeVars (if side then bindingLeftPacket incoming else bindingRightPacket incoming)) :
    name ∈ specBindingVars incoming := by
  cases side
  · simp only [Bool.false_eq_true, ite_false, bindingRightPacket, typeVars] at occurs
    obtain ⟨_, listed, within⟩ := exists_mem_of_mem_typeVarsList occurs
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp listed
    exact any_equation_name present (Or.inr within)
  · simp only [ite_true, bindingLeftPacket, typeVars] at occurs
    obtain ⟨_, listed, within⟩ := exists_mem_of_mem_typeVarsList occurs
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp listed
    exact any_equation_name present (Or.inl within)

def names (left right : Atom) (incoming : Bindings) := typeVars left ++ typeVars right ++ specBindingVars incoming

private theorem packet_avoids {left right : Atom} {incoming : Bindings} {name : String}
    (unused : name ∉ names left right incoming) :
    (∀ other ∈ typeVars (lhs left incoming).erase, other ∉ [name]) ∧
    (∀ other ∈ typeVars (rhs right incoming).erase, other ∉ [name]) := by
  have missing : (name ∉ typeVars left ∧ name ∉ typeVars right) ∧ name ∉ specBindingVars incoming := by
    simpa only [names, List.mem_append, not_or] using unused
  constructor
  · intro other inside same
    have sameName : other = name := List.mem_singleton.mp same
    subst other
    simp only [lhs, Value.erase_ofAtom, typeVars, TypeSubst.typeVarsList, List.append_nil, List.mem_append] at inside
    rcases inside with old | query
    · exact missing.2 (packet_names true incoming name old)
    · exact missing.1.1 query
  · intro other inside same
    have sameName : other = name := List.mem_singleton.mp same
    subst other
    simp only [rhs, Value.erase_ofAtom, typeVars, TypeSubst.typeVarsList, List.append_nil, List.mem_append] at inside
    rcases inside with old | query
    · exact missing.2 (packet_names false incoming name old)
    · exact missing.1.2 query

def represent (table : TypeSubst) (support : List String) : Bindings :=
  ⟨table, support.dedup.map (fun name => (name, name))⟩

private theorem represent_theory (table : TypeSubst) (support : List String) (valuation : String → Atom) :
    TypeBindingSatisfied valuation (represent table support) ↔ TypeSubstSatisfied valuation table := by
  constructor
  · exact fun model => model.1
  · intro model
    exact ⟨model, fun left right member => by
      obtain ⟨name, _, equality⟩ := List.mem_map.mp member
      cases equality
      rfl⟩

private theorem represent_support {table : TypeSubst} {support : List String}
    (avoids : ∀ name ∉ support, table.Avoids [name]) (name : String) :
    name ∈ specBindingVars (represent table support) ↔ name ∈ support := by
  constructor
  · intro observed
    by_contra absent
    have quiet := avoids name absent
    rcases List.mem_append.mp observed with assigned | equal
    · obtain ⟨⟨key, value⟩, present, member⟩ := List.mem_flatMap.mp assigned
      rcases List.mem_cons.mp member with rfl | read
      · exact quiet.keys name (List.mem_map_of_mem (f := Prod.fst) present) (by simp)
      · exact quiet.values key value present name read (by simp)
    · obtain ⟨⟨left, right⟩, edge, mentioned⟩ := List.mem_flatMap.mp equal
      obtain ⟨same, listed, equality⟩ := List.mem_map.mp edge
      obtain ⟨l, r⟩ := Prod.mk.inj equality
      rw [← l, ← r] at mentioned
      have eq : name = same := by simpa using mentioned
      exact absent (eq.symm ▸ List.mem_dedup.mp listed)
  · intro present
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨(name, name), List.mem_map_of_mem (List.mem_dedup.mpr present), by simp⟩

private theorem source_match {left right : Atom} {valuation : String → Atom}
    (agrees : applyTypeValuation valuation left = applyTypeValuation valuation right) :
    ∃ matched, Spec.Match.Merge.MatchRel Spec.Match.Merge.equalityGroundedSemantic left right matched ∧
      TypeBindingSatisfied valuation matched := by
  have holds : HEAtomEquationSatisfied (fun name => encodeModelAtom (valuation name)) left right := by
    rw [HEAtomEquationSatisfied, ← encodeModelAtom_applyTypeValuation, ← encodeModelAtom_applyTypeValuation, agrees]
  obtain ⟨matched, chosen, model⟩ := Spec.Match.Completeness.exists_specMatch_of_solution holds
  exact ⟨matched, chosen, (specTypeBindingSatisfied_iff_heBindingSatisfied_translated valuation matched).mpr model⟩

/-- The solved presentation is a logical candidate. -/
theorem representative_logical (left right : Atom) (incoming : Bindings) (output : Value.Environment)
    (derived : Value.UnifyRel .preserve Frame.empty.environment (lhs left incoming) (rhs right incoming) output) :
    ∃ matched, Spec.Match.Merge.MatchRel Spec.Match.Merge.equalityGroundedSemantic left right matched ∧
      LogicalMergeRel matched incoming (represent (Value.eraseEnvironment output) (names left right incoming)) := by
  let table := Value.eraseEnvironment output
  let record := represent table (names left right incoming)
  let model := presentedValuation table
  have normal := derived.output_normal Frame.empty.certified.normal
  have inhabited : TypeBindingSatisfied model record := (represent_theory ..).mpr (normal_presentedValuation_satisfied normal)
  have theory (valuation : String → Atom) : TypeBindingSatisfied valuation record ↔
      TypeBindingSatisfied valuation incoming ∧ applyTypeValuation valuation left = applyTypeValuation valuation right := by
    rw [show TypeBindingSatisfied valuation record ↔ TypeSubstSatisfied valuation table from represent_theory ..]
    change TypeSubstSatisfied valuation (Value.eraseEnvironment output) ↔ _
    rw [derived.solutions Frame.empty.certified.normal valuation, equation_iff, and_iff_right (empty_satisfied valuation)]
  obtain ⟨seedModel, equation⟩ := (theory model).mp inhabited
  obtain ⟨matched, matching, matchedModel⟩ := source_match equation
  have merged := LogicalMergeRel.append_of_common_model ⟨model, matchedModel, seedModel⟩
  have original : Spec.Eval.Steps.UnifyConstraintRel left right incoming
      ⟨matched.assignments ++ incoming.assignments, matched.equalities ++ incoming.equalities⟩ := ⟨matched, matching, merged⟩
  refine ⟨matched, matching, ⟨fun valuation => (theory valuation).trans (and_comm.trans (original.solutions valuation).symm), ?_⟩,
    model, inhabited⟩
  intro name
  rw [represent_support (fun other absent => by
    obtain ⟨leftAvoids, rightAvoids⟩ := packet_avoids (left := left) (right := right) (incoming := incoming) absent
    exact derived.avoids (TypeSubst.avoids_empty [other]) leftAvoids rightAvoids), merged.support, match_support matching]
  simp only [names, List.mem_append]

/-- **The solved presentation, in HE's form, is a candidate**: a variable that the table maps to a
variable becomes an equality, as in every record HE keeps. -/
theorem representative_valid (left right : Atom) (incoming : Bindings) (output : Value.Environment)
    (derived : Value.UnifyRel .preserve Frame.empty.environment (lhs left incoming) (rhs right incoming) output) :
    UnifyCandidateRel left right incoming
      (Spec.Type.Presentation.BindingTheory.aliasConstraints
        (represent (Value.eraseEnvironment output) (names left right incoming))) := by
  obtain ⟨matched, matching, logical⟩ := representative_logical left right incoming output derived
  obtain ⟨valuation, model⟩ := logical.2
  exact ⟨matched, matching, ⟨⟨(Spec.Eval.Steps.HEMergeRel.alias_agreement _).trans logical.1, valuation,
      (Spec.Type.Presentation.BindingTheory.aliasConstraints_models _ valuation).mpr model⟩,
    Spec.Eval.Steps.HEMergeRel.alias_nonVariable _⟩⟩

theorem no_candidate (left right : Atom) (incoming : Bindings)
    (impossible : ∀ output, ¬Value.UnifyRel .preserve Frame.empty.environment (lhs left incoming) (rhs right incoming) output) :
    ¬∃ output, UnifyCandidateRel left right incoming output := by
  rintro ⟨record, candidate⟩
  obtain ⟨matched, matching, merged⟩ := candidate
  obtain ⟨valuation, model⟩ := merged.model
  have premises := (UnifyCandidateRel.solutions ⟨matched, matching, merged⟩ valuation).mp model
  obtain ⟨_, projected, _, _⟩ := AppliedTypePresentationMatchRel.exists_of_satisfied
    Frame.empty.certified.normal (empty_satisfied valuation) (lhs left incoming).erase (rhs right incoming).erase
    ((equation_iff valuation left right incoming).mpr ⟨premises.2, premises.1⟩)
  obtain ⟨out, solved, _⟩ := Value.UnifyRel.lift (policy := .preserve) projected
  exact impossible out solved

inductive Verdict (left right : Atom) (incoming : Bindings) where
  | miss (reason : ¬∃ output, UnifyCandidateRel left right incoming output)
  | hit (output : Bindings) (viable : UnifyCandidateRel left right incoming output)

def check (left right : Atom) (incoming : Bindings) (fuel : Nat) : Option (Verdict left right incoming) :=
  match CheckedAnnotatedDecision.check .preserve fuel Frame.empty.environment (lhs left incoming) (rhs right incoming) with
  | .deferred => none
  | .conflict impossible => some (.miss (no_candidate left right incoming impossible))
  | .solved output derived => some (.hit _ (representative_valid left right incoming output derived))

theorem check_eventually (left right : Atom) (incoming : Bindings) :
    ∃ lower, ∀ fuel, lower ≤ fuel → ∃ verdict, check left right incoming fuel = some verdict := by
  obtain ⟨lower, ready⟩ := CheckedAnnotatedDecision.check_eventually .preserve Frame.empty.environment
    (lhs left incoming) (rhs right incoming) Frame.empty.certified.normal
  refine ⟨lower, fun fuel enough => ?_⟩
  cases checked : CheckedAnnotatedDecision.check .preserve fuel Frame.empty.environment (lhs left incoming) (rhs right incoming) with
  | deferred => exact (ready fuel enough checked).elim
  | conflict _ | solved _ _ => simp only [check, checked]; exact ⟨_, rfl⟩

theorem check_stable {left right : Atom} {incoming : Bindings} {fuel higher : Nat} (more : fuel ≤ higher)
    {verdict : Verdict left right incoming} (checked : check left right incoming fuel = some verdict) :
    check left right incoming higher = some verdict := by
  have decided : CheckedAnnotatedDecision.check .preserve fuel Frame.empty.environment (lhs left incoming) (rhs right incoming) ≠
      .deferred := by
    intro stopped
    simp [check, stopped] at checked
  simpa only [check, CheckedAnnotatedDecision.check_stable_of_le .preserve more _ _ _ decided] using checked

end Mettapedia.Languages.MeTTa.HE.CheckedEquationDecision
