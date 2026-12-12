module

public import Mettapedia.Languages.MeTTa.HE.FirstSuccessSourceApplicability
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.StructuralModel

/-!
# A schematic type compared with a closed type

A schematic variable denotes its entire equality class. When this class
already has a closed value, matching checks that value without assigning it
again. With no visible value, the match adds a constraint. Neither comparison
silently replaces a conflicting value. The wildcard cases are handled by the
outer type matcher, not by the comparison of two stored class values.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.ClassTypeComparison

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Match.Merge Spec.Type Spec.Type.Presentation
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open FirstSuccessSourceApplicability (closed_match_exact independent_closed_match_unique)

def Closed (type : Atom) : Prop := TypeSubst.typeVars type = []

def compare (before : Bindings) (name : String) (actual : Atom) : List Bindings :=
  match before.classValues name with
  | [] => [before.assign name actual]
  | prior :: _ => if prior = actual then [before] else []

private theorem merge_single_iff (before : Bindings) (name : String) (value : Atom)
    (after : Bindings) :
    MergeRel equalityGroundedSemantic before (Bindings.empty.assign name value) after ↔
      AddVarBindingRel equalityGroundedSemantic before name value after := by
  have single : constraints (Bindings.empty.assign name value) = [.value name value] := by
    simp [constraints, Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup,
      List.eraseDups_cons]
  constructor
  · rintro ⟨permutation, folded⟩
    rw [single] at permutation
    have same := permutation.eq_singleton
    subst same
    cases folded with
    | value added rest => cases rest; exact added
  · intro added
    exact .mk (by rw [single]) (.value added .nil)

private theorem uniform (before : Bindings) (name : String) (prior : Atom)
    (sameValues : ∀ value ∈ before.classValues name, value = prior)
    {first : Atom} {rest : List Atom}
    (order : (first :: rest).Perm (before.classValues name)) :
    first = prior ∧ ValuesAgree (first :: rest) := by
  have head := sameValues first (order.mem_iff.mp List.mem_cons_self)
  exact ⟨head, fun value occurs =>
    (sameValues value (order.mem_iff.mp (List.mem_cons_of_mem _ occurs))).trans head.symm⟩

private theorem add_exact (before : Bindings) (name : String) (actual : Atom)
    (closed : Closed actual)
    (coherent : ∀ prior rest, before.classValues name = prior :: rest →
      Closed prior ∧ ValuesAgree (prior :: rest)) (after : Bindings) :
    AddVarBindingRel equalityGroundedSemantic before name actual after ↔
      after ∈ compare before name actual := by
  cases values : before.classValues name with
  | nil =>
    simp only [compare, values, List.mem_singleton]
    constructor
    · intro step
      cases step with
      | fresh _ => rfl
      | same order _ _ => rw [values] at order; cases order.eq_nil
      | conflict order _ _ _ _ => rw [values] at order; cases order.eq_nil
      | reconcile order _ _ _ => rw [values] at order; cases order.eq_nil
    · rintro rfl; exact .fresh values
  | cons prior rest =>
    obtain ⟨priorClosed, agree⟩ := coherent prior rest values
    have all : ∀ value ∈ before.classValues name, value = prior := by
      intro value member
      rw [values, List.mem_cons] at member
      exact member.elim id (agree value)
    simp only [compare, values]
    by_cases same : prior = actual
    · rw [ite_eq_left same, List.mem_singleton]
      constructor
      · intro step
        cases step with
        | fresh absent => rw [values] at absent; cases absent
        | same => rfl
        | conflict order _ different _ _ =>
          exact (different (same.symm.trans (uniform before name prior all order).1.symm)).elim
        | reconcile order inconsistent _ _ => exact (inconsistent (uniform before name prior all order).2).elim
      · rintro rfl
        exact .same (by rw [values]) agree same.symm
    · simp only [ite_eq_right same, List.not_mem_nil, iff_false]
      intro step
      cases step with
      | fresh absent => rw [values] at absent; cases absent
      | same order _ equal => exact same ((uniform before name prior all order).1.symm.trans equal.symm)
      | conflict order _ _ matched _ =>
        have old := (uniform before name prior all order).1
        rw [old] at matched
        exact same (independent_closed_match_unique prior actual _ priorClosed closed matched).1
      | reconcile order inconsistent _ _ => exact inconsistent (uniform before name prior all order).2

private theorem closed_nonvariable (type : Atom) (closed : Closed type) :
    isVariableB type = false := by
  cases type <;> simp_all [Closed, TypeSubst.typeVars, isVariableB]

private theorem closed_assignment_acyclic (name : String) (type : Atom) (closed : Closed type) :
    SemanticLoopFree (Bindings.empty.assign name type) := by
  apply semanticLoopFree_single_assignment
  intro occurs
  have member := Spec.Eval.Steps.atomOccurs_mem_typeVars occurs
  change TypeSubst.typeVars type = [] at closed
  rw [closed] at member
  exact List.not_mem_nil member

/-- Exact independent source judgments in both orientations. A result in
the family is a raw constraint record; contextual use still needs a model
of that record. No property of the desired output has been assumed. -/
theorem source_iff (before : Bindings) (name : String) (actual : Atom)
    (closed : Closed actual) (notUndefined : actual ≠ Atom.undefinedType)
    (notAtom : actual ≠ Atom.atomType)
    (coherent : ∀ prior rest, before.classValues name = prior :: rest →
      Closed prior ∧ ValuesAgree (prior :: rest)) (after : Bindings) :
    (TypeMatchRel (.var name) actual before after ↔ after ∈ compare before name actual) ∧
      (TypeMatchRel actual (.var name) before after ↔ after ∈ compare before name actual) := by
  have varNotUndefined : Atom.var name ≠ Atom.undefinedType := by simp [Atom.undefinedType]
  have varNotAtom : Atom.var name ≠ Atom.atomType := by simp [Atom.atomType]
  have addition := add_exact before name actual closed coherent after
  have single := merge_single_iff before name actual after
  have acyclic := closed_assignment_acyclic name actual closed
  have nonvar := closed_nonvariable actual closed
  constructor
  · constructor
    · intro source
      obtain ⟨_, matched, merged⟩ := source.structural_of_nonWildcard
        varNotUndefined varNotAtom notUndefined notAtom
      cases matched with
      | varVar => simp [Closed, TypeSubst.typeVars] at closed
      | varNonVar => exact addition.mp (single.mp merged)
      | nonVarVar nonvariable _ => cases nonvariable
      | groundedRightCustom nonvariable _ _ _ _ => cases nonvariable
    · intro found
      exact .structural varNotUndefined varNotAtom notUndefined notAtom
        (.varNonVar nonvar acyclic) (single.mpr (addition.mpr found))
  · constructor
    · intro source
      obtain ⟨_, matched, merged⟩ := source.structural_of_nonWildcard
        notUndefined notAtom varNotUndefined varNotAtom
      cases matched with
      | varVar => simp [Closed, TypeSubst.typeVars] at closed
      | varNonVar nonvariable _ => cases nonvariable
      | nonVarVar => exact addition.mp (single.mp merged)
      | groundedLeftCustom nonvariable _ _ _ => cases nonvariable
    · intro found
      exact .structural notUndefined notAtom varNotUndefined varNotAtom
        (.nonVarVar nonvar acyclic) (single.mpr (addition.mpr found))

private theorem value_of_model {before : Bindings} {valuation : String → Atom}
    (model : TypeBindingSatisfied valuation before) {name : String} {value : Atom}
    (present : value ∈ before.classValues name) : valuation name = applyTypeValuation valuation value := by
  have pathEqual {left right : String} (path : (EqualityClosure.edgeGraph before.equalities).Walk left right) :
      valuation left = valuation right := by
    induction path with
    | nil => rfl
    | cons adjacent _ ih =>
      rcases (EqualityClosure.edgeGraph_adj_iff.mp adjacent).2 with edge | edge
      · exact (model.2 _ _ edge).trans ih
      · exact (model.2 _ _ edge).symm.trans ih
  obtain ⟨owner, assigned, related⟩ := Spec.Match.StructuralModel.exists_assignment_of_mem_classValues present
  have walk := EqualityClosure.mem_eqClass_iff_reachable.mp related
  have equal : valuation name = valuation owner := walk.elim pathEqual
  exact equal.trans (model.1 owner value assigned)

/-- Agreement of already closed class values is a consequence of the
incoming solution, even when different members carry the same value. -/
theorem coherent_of_model (before : Bindings) (name : String) {valuation : String → Atom}
    (model : TypeBindingSatisfied valuation before)
    (closedValues : ∀ value ∈ before.classValues name, Closed value)
    (prior : Atom) (rest : List Atom) (classValues : before.classValues name = prior :: rest) :
    Closed prior ∧ ValuesAgree (prior :: rest) := by
  have inClass : prior ∈ before.classValues name := by rw [classValues]; exact List.mem_cons_self
  have priorClosed := closedValues prior inClass
  refine ⟨priorClosed, ?_⟩
  intro value member
  have inClass' : value ∈ before.classValues name := by
    rw [classValues]
    exact List.mem_cons_of_mem _ member
  have valuationAt := value_of_model model inClass
  have valuationAt' := value_of_model model inClass'
  rw [applyTypeValuation_of_typeVars_eq_nil _ _ priorClosed] at valuationAt
  rw [applyTypeValuation_of_typeVars_eq_nil _ _ (closedValues value inClass')] at valuationAt'
  exact valuationAt'.symm.trans valuationAt

private theorem variable_atom_family (name : String) (actual : Atom) (closed : Closed actual)
    (depth : Nat) :
    matchAtoms (.var name) actual (depth + 1) = [Bindings.empty.assign name actual] ∧
      matchAtoms actual (.var name) (depth + 1) = [Bindings.empty.assign name actual] := by
  have noLoop := (hasLoop_eq_false_iff_semanticLoopFree _).mpr (closed_assignment_acyclic name actual closed)
  cases actual with
  | var => simp [Closed, TypeSubst.typeVars] at closed
  | symbol | grounded | expression =>
    simp [matchAtoms, getMetaType, Atom.variableType, Atom.symbolType, Atom.expressionType, Atom.groundedType, noLoop]

/-- At a bound sufficient for the inner closed comparison, the two directions
of the actual type matcher return the very same ordered list. -/
theorem ordered_family (before : Bindings) (name : String) (actual : Atom) (depth : Nat)
    (closed : Closed actual) (notUndefined : actual ≠ Atom.undefinedType) (notAtom : actual ≠ Atom.atomType)
    (coherent : ∀ prior rest, before.classValues name = prior :: rest →
      Closed prior ∧ ValuesAgree (prior :: rest))
    (enough : ∀ prior rest, before.classValues name = prior :: rest →
      sizeOf prior + sizeOf actual + 2 ≤ depth) :
    matchTypes (.var name) actual before (depth + 2) = compare before name actual ∧
      matchTypes actual (.var name) before (depth + 2) = compare before name actual := by
  have vU : Atom.var name ≠ Atom.undefinedType := by simp [Atom.undefinedType]
  have vA : Atom.var name ≠ Atom.atomType := by simp [Atom.atomType]
  have forwardNotWildcard : ((Atom.var name == Atom.undefinedType) || (Atom.var name == Atom.atomType) ||
      (actual == Atom.undefinedType) || (actual == Atom.atomType)) = false := by
    simp [vU, vA, notUndefined, notAtom]
  have reverseNotWildcard : ((actual == Atom.undefinedType) || (actual == Atom.atomType) ||
      (Atom.var name == Atom.undefinedType) || (Atom.var name == Atom.atomType)) = false := by
    simp [vU, vA, notUndefined, notAtom]
  obtain ⟨forward, reverse⟩ := variable_atom_family name actual closed (depth + 1)
  have equations : addVarBinding before name actual (depth + 1) = compare before name actual := by
    cases values : before.classValues name with
    | nil => simp [addVarBinding, compare, values]
    | cons prior rest =>
      obtain ⟨priorClosed, agree⟩ := coherent prior rest values
      have consistent : Bindings.valuesConsistent (prior :: rest) = true := by
        simp only [Bindings.valuesConsistent, List.all_eq_true, beq_iff_eq]
        exact agree
      by_cases same : prior = actual
      · subst actual
        simp [addVarBinding, compare, values, consistent]
      · have failed : matchAtoms prior actual depth = [] := by
          rw [(closed_match_exact depth).1 prior actual priorClosed closed (enough prior rest values), ite_eq_right same]
        simp [addVarBinding, compare, values, consistent, same, failed]
  constructor
  · simp only [matchTypes, forwardNotWildcard, Bool.false_eq_true, ite_false, forward,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, mergeBindings_single_assign, equations]
  · simp only [matchTypes, reverseNotWildcard, Bool.false_eq_true, ite_false, reverse,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, mergeBindings_single_assign, equations]

#print axioms coherent_of_model
#print axioms source_iff
#print axioms ordered_family

end Mettapedia.Languages.MeTTa.HE.ClassTypeComparison
