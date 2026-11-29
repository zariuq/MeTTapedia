import Mettapedia.Languages.MeTTa.HE.FirstSuccessSourceApplicability
import Mettapedia.Languages.MeTTa.HE.Spec.Eval

/-!
# Checked type comparisons for a first-success cast

The comparison returns either an exact, finite-modelled binding record or a proof of
mismatch. An unrecognized shape is declined, not rejected. Besides ground and wildcard
comparisons, the fragment can bind a fresh expected type variable to an arbitrary compound
type and preserve a fresh variable pair as an equality. An already mentioned variable can
receive a value when its class is empty and its materialized root certifies the extension.
A singleton raw self-assignment is not an empty class.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedTypeComparison

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Type.RuntimeRefinement
open Spec.Type.Presentation.TypeSubst (typeVars)
open Spec.Type.Presentation.Theory (TypeSubstSatisfied presentedValuation normal_presentedValuation_satisfied
  applyTypeValuation_var_identity applyTypeValuation_presentedValuation)
open Spec.Eval.Entry (Value)
open Spec.Bindings.ScopeObservation
open Spec.Match.Merge
open Spec.Eval.Steps (atomOccurs_iff_mem_typeVars)
open Spec.Eval.Completed (Frame Policy TypeMatchingPolicy)
open FirstSuccessSourceApplicability (ClosedTypeFits closed_type_match_iff)

inductive Decision (expected actual : Atom) (before : Bindings) where
  | mismatch (impossible : ∀ after, ¬TypeMatchRel expected actual before after)
  | success (after : Bindings) (valid : TypeMatchRel expected actual before after)
      (unique : ∀ other, TypeMatchRel expected actual before other → other = after)
      (model : ∃ value : String → Atom, TypeBindingSatisfied value after)

theorem not_policy_match {expected actual : Atom} {before : Bindings}
    (why : ∀ after, ¬TypeMatchRel expected actual before after) (p : TypeMatchingPolicy) (after : Bindings) :
    ¬p.Rel expected actual before after := fun valid => why after valid.source

theorem policy_match {expected actual : Atom} {before after : Bindings}
    (valid : TypeMatchRel expected actual before after)
    (model : ∃ value : String → Atom, TypeBindingSatisfied value after) (p : TypeMatchingPolicy) :
    p.Rel expected actual before after := by
  cases p with
  | raw => exact valid
  | finite => exact ⟨valid, model⟩

abbrev Wild (left right : Atom) := left = Atom.undefinedType ∨ left = Atom.atomType ∨
      right = Atom.undefinedType ∨ right = Atom.atomType

private theorem wildcard_match {left right : Atom} (wild : Wild left right) (b : Bindings) :
    TypeMatchRel left right b b := by
  rcases wild with rfl | rfl | rfl | rfl
  · exact .undefinedLeft _ _
  · exact .atomLeft _ _
  · exact .undefinedRight _ _
  · exact .atomRight _ _

private theorem ordinary {left right : Atom} (notWild : ¬Wild left right) :
    left ≠ Atom.undefinedType ∧ left ≠ Atom.atomType ∧ right ≠ Atom.undefinedType ∧ right ≠ Atom.atomType := by
  simpa only [Wild, not_or] using notWild

private theorem no_assignment {b : Bindings} {key : String} (fresh : key ∉ specBindingVars b) :
    b.isBound key = false := by
  unfold Bindings.isBound Bindings.lookup
  cases found : b.assignments.lookup key with
  | none => rfl
  | some value =>
    have entered : (key, value) ∈ b.assignments := by
      have knows : ∀ {entries : List (String × Atom)}, entries.lookup key = some value → (key, value) ∈ entries := by
        intro entries
        induction entries with
        | nil => simp
        | cons first rest ih =>
          obtain ⟨name, stored⟩ := first
          intro matched
          by_cases same : key = name
          · subst name
            have sameValue : stored = value := by simpa [List.lookup_cons] using matched
            simp [sameValue]
          · have unequal : (key == name) = false := by simpa using same
            exact List.mem_cons_of_mem _ (ih (by simpa only [List.lookup_cons, unequal] using matched))
      exact knows found
    have inSupport : key ∈ specBindingVars b :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨(key, value), entered, List.mem_cons_self⟩)
    exact (fresh inSupport).elim

private theorem keep_before {before : Bindings} {key : String} (fresh : key ∉ specBindingVars before)
    {valuation : String → Atom} (model : TypeBindingSatisfied valuation before) (value : Atom) :
    TypeBindingSatisfied (Function.update valuation key value) before := by
  apply (specTypeBindingSatisfied_congr_of_bindingVars (bindings := before) (left := Function.update valuation key value)
    (right := valuation) ?_).mpr model
  intro name inScope
  exact Function.update_of_ne (fun same => fresh (by rw [← same]; exact inScope)) _ _

private theorem value_model (before : Frame) (key : String) (value : Atom)
    (fresh : key ∉ specBindingVars before.bindings) (away : key ∉ typeVars value) :
    ∃ valuation : String → Atom, TypeBindingSatisfied valuation (before.bindings.assign key value) := by
  obtain ⟨model, holds⟩ := before.certified.satisfiable
  let next := Function.update model key (applyTypeValuation model value)
  have unchanged : applyTypeValuation next value = applyTypeValuation model value := by
    apply applyTypeValuation_congr_of_typeVars
    intro name seen
    exact Function.update_of_ne (fun same => away (by rw [← same]; exact seen)) _ _
  have extra : TypeBindingSatisfied next (⟨[(key, value)], []⟩ : Bindings) := by
    constructor
    · intro stored atom member
      obtain ⟨sameKey, sameAtom⟩ := Prod.mk.inj (List.mem_singleton.mp member)
      subst stored
      subst atom
      rw [unchanged]
      exact Function.update_self _ _ _
    · simp
  refine ⟨next, ?_⟩
  simpa [Bindings.assign, no_assignment fresh] using (bindingSatisfied_append_iff next before.bindings
      (⟨[(key, value)], []⟩ : Bindings)).mpr ⟨keep_before fresh holds _, extra⟩

private theorem equality_model (before : Frame) (key other : String) (fresh : key ∉ specBindingVars before.bindings) :
    ∃ valuation : String → Atom, TypeBindingSatisfied valuation (before.bindings.addEquality key other) := by
  obtain ⟨model, holds⟩ := before.certified.satisfiable
  let next := Function.update model key (model other)
  have extra : TypeBindingSatisfied next (⟨[], [(key, other)]⟩ : Bindings) := by
    constructor
    · simp
    · intro left right member
      obtain ⟨sameLeft, sameRight⟩ := Prod.mk.inj (List.mem_singleton.mp member)
      subst left
      subst right
      by_cases same : key = other
      · rw [same]
      · simp [next, Function.update_of_ne (Ne.symm same)]
  refine ⟨next, ?_⟩
  simpa [Bindings.addEquality] using (bindingSatisfied_append_iff next before.bindings
      (⟨[], [(key, other)]⟩ : Bindings)).mpr ⟨keep_before fresh holds _, extra⟩

private theorem variable_matches_value {key : String} {value : Atom} {out : Bindings}
    (nonvar : isVariableB value = false) (matched : MatchRel equalityGroundedSemantic (.var key) value out) :
    out = Bindings.empty.assign key value ∧ ¬AtomOccurs value key := by
  cases matched with
  | varVar => simp [isVariableB] at nonvar
  | varNonVar _ safe => exact ⟨rfl, semanticLoopFree_single_assignment_iff.mp safe⟩
  | nonVarVar impossible _ | groundedRightCustom impossible _ _ _ => simp [isVariableB] at impossible

private theorem variable_matches_variable {key other : String} {out : Bindings}
    (matched : MatchRel equalityGroundedSemantic (.var key) (.var other) out) :
    out = Bindings.empty.addEquality key other := by
  cases matched with
  | varVar => rfl
  | varNonVar impossible _ | nonVarVar impossible _ => simp [isVariableB] at impossible

private theorem single_value_merge {b out : Bindings} {key : String} {value : Atom}
    (empty : b.classValues key = [])
    (merged : MergeRel equalityGroundedSemantic b (Bindings.empty.assign key value) out) :
    out = b.assign key value := by
  obtain ⟨permutation, followed⟩ := merged
  have same := List.perm_singleton.mp (show List.Perm _ [Constraint.value key value] from permutation)
  rw [same] at followed
  cases followed with
  | value inserted later =>
    cases later
    cases inserted with
    | fresh => rfl
    | same defined _ _ | conflict defined _ _ _ _ | reconcile defined _ _ _ =>
      have count := defined.length_eq
      simp [empty] at count

private theorem self_value_no_merge {b out : Bindings} {key : String} {value : Atom}
    (cycle : b.classValues key = [.var key]) (nonvar : isVariableB value = false)
    (merge : MergeRel equalityGroundedSemantic b (Bindings.empty.assign key value) out) : False := by
  suffices impossible : ∀ {before desired after}, MergeRel equalityGroundedSemantic before desired after →
      before = b → desired = Bindings.empty.assign key value → False from impossible merge rfl rfl
  intro before desired after evidence
  apply MergeRel.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun seed name actual _ _ => seed = b → name = key → actual = value → False)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun seed updates _ _ => seed = b → updates = [.value key value] → False)
    (motive_6 := fun seed requested _ _ => seed = b → requested = Bindings.empty.assign key value → False)
    (t := evidence)
  case mk =>
    rintro _ _ _ order permutation _ ih rfl rfl
    exact ih rfl (List.perm_singleton.mp (show List.Perm order [.value key value] from permutation))
  all_goals first
    | intros; exact True.intro
    | rintro _ _ _ empty rfl rfl rfl
      rw [cycle] at empty
      cases empty
    | rintro _ _ _ first rest selected _ same rfl rfl rfl
      rw [cycle] at selected
      obtain ⟨rfl, rfl⟩ := List.cons.inj (List.perm_singleton.mp selected)
      have impossible := congrArg isVariableB same
      rw [nonvar] at impossible
      simp [isVariableB] at impossible
    | rintro _ _ _ first rest _ _ selected _ _ repeated _ _ ih rfl rfl rfl
      rw [cycle] at selected
      obtain ⟨rfl, rfl⟩ := List.cons.inj (List.perm_singleton.mp selected)
      exact ih rfl (variable_matches_value nonvar repeated).1
    | rintro _ _ _ first rest _ _ selected inconsistent _ _ _ _ rfl rfl rfl
      rw [cycle] at selected
      obtain ⟨rfl, rfl⟩ := List.cons.inj (List.perm_singleton.mp selected)
      exact inconsistent (by simp [ValuesAgree])
    | rintro _ rfl impossible
      cases impossible
    | rintro _ _ _ _ _ _ _ _ left _ rfl shape
      obtain ⟨sameKey, sameValue⟩ := Constraint.value.inj (List.cons.inj shape).1
      exact left rfl sameKey sameValue
    | rintro _ _ _ _ _ _ _ _ _ _ rfl shape
      cases (List.cons.inj shape).1

/-- Retrying this raw merge can only request the very same insertion.
The singleton self-assignment is not the empty assignment class. -/
theorem self_value_mismatch {b : Bindings} {key : String} {value : Atom}
    (notWild : ¬Wild (.var key) value) (nonvar : isVariableB value = false)
    (cycle : b.classValues key = [.var key]) (out : Bindings) : ¬TypeMatchRel (.var key) value b out := by
  intro checked
  obtain ⟨a, b', c, d⟩ := ordinary notWild
  obtain ⟨_, source, merged⟩ := checked.structural_of_nonWildcard a b' c d
  obtain ⟨rfl, _⟩ := variable_matches_value nonvar source
  exact self_value_no_merge cycle nonvar merged

private theorem inserted_at_root (before : Frame) (key root : String) (value : Atom)
    (empty : before.bindings.classValues key = [])
    (released : presentedValuation (Value.eraseEnvironment before.environment) key = .var root)
    (acyclic : root ∉ typeVars ((Value.eraseEnvironment before.environment).apply value)) :
    ∃ valuation, TypeBindingSatisfied valuation (before.bindings.assign key value) := by
  let table := Value.eraseEnvironment before.environment
  let encoded := presentedValuation table
  let material := table.apply value
  let instantiation := fun name => if name = root then material else Atom.var name
  let chosen := fun name => applyTypeValuation instantiation (encoded name)
  have source : TypeSubstSatisfied encoded table := normal_presentedValuation_satisfied before.certified.normal
  have old : TypeSubstSatisfied chosen table := by
    intro name atom stored
    change applyTypeValuation instantiation (encoded name) = applyTypeValuation chosen atom
    rw [← applyTypeValuation_comp, source name atom stored]
  have retained : TypeBindingSatisfied chosen before.bindings := (before.certified.theory chosen).mp old
  have chosenRoot : chosen key = material := by
    have free : encoded key = .var root := released
    simp [chosen, free, applyTypeValuation, instantiation]
  have after : applyTypeValuation chosen value = material := by
    rw [← applyTypeValuation_presentedValuation instantiation table value]
    change applyTypeValuation instantiation material = material
    calc
      _ = applyTypeValuation Atom.var material := by
        apply applyTypeValuation_congr_of_typeVars
        intro name inValue
        have other : name ≠ root := fun same => acyclic (same ▸ inValue)
        simp [instantiation, other]
      _ = _ := applyTypeValuation_var_identity material
  have extra : TypeBindingSatisfied chosen (⟨[(key, value)], []⟩ : Bindings) := by
    constructor
    · intro name atom stored
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp stored)
      exact chosenRoot.trans after.symm
    · simp
  refine ⟨chosen, ?_⟩
  simpa [Bindings.assign, EqualityClosure.isBound_eq_false_of_classValues_nil empty] using
    (bindingSatisfied_append_iff chosen before.bindings (⟨[(key, value)], []⟩ : Bindings)).mpr ⟨retained, extra⟩

private theorem single_equality_merge {b out : Bindings} {key other : String}
    (empty : (b.addEquality key other).classValues key = [])
    (merged : MergeRel equalityGroundedSemantic b (Bindings.empty.addEquality key other) out) :
    out = b.addEquality key other := by
  obtain ⟨permutation, followed⟩ := merged
  have same := List.perm_singleton.mp (show List.Perm _ [Constraint.equality key other] from permutation)
  rw [same] at followed
  cases followed with
  | equality inserted later =>
    cases later
    cases inserted with
    | consistent => rfl
    | reconcile defined _ _ _ =>
      have count := defined.length_eq
      simp [empty] at count

private def insertValue (before : Frame) (key : String) (value : Atom)
    (notWild : ¬Wild (.var key) value) (nonvar : isVariableB value = false)
    (empty : before.bindings.classValues key = []) (safe : key ∉ typeVars value)
    (model : ∃ valuation, TypeBindingSatisfied valuation (before.bindings.assign key value)) :
    Decision (.var key) value before.bindings :=
  .success (before.bindings.assign key value) (by
      obtain ⟨a,b,c,d⟩ := ordinary notWild
      apply TypeMatchRel.structural a b c d (.varNonVar nonvar
        (semanticLoopFree_single_assignment (fun seen => safe ((atomOccurs_iff_mem_typeVars ..).mp seen))))
      exact .mk (List.Perm.refl _) (.value (.fresh empty) .nil)) (by
      intro other selected
      obtain ⟨a,b,c,d⟩ := ordinary notWild
      obtain ⟨matched, related, merged⟩ := TypeMatchRel.structural_of_nonWildcard a b c d selected
      obtain ⟨rfl, _⟩ := variable_matches_value nonvar related
      exact single_value_merge empty merged) model

private def valueComparison (before : Frame) (key : String) (value : Atom)
    (notWild : ¬Wild (.var key) value) (nonvar : isVariableB value = false) :
    Option (Decision (.var key) value before.bindings) :=
  if occurs : key ∈ typeVars value then
    some (.mismatch fun _ matched =>
      let ⟨a,b,c,d⟩ := ordinary notWild
      let ⟨_, matching, _⟩ := TypeMatchRel.structural_of_nonWildcard a b c d matched
      (variable_matches_value nonvar matching).2 ((atomOccurs_iff_mem_typeVars ..).mpr occurs))
  else if empty : before.bindings.classValues key = [] then
    if free : key ∉ specBindingVars before.bindings then
      some (insertValue before key value notWild nonvar empty occurs (value_model before key value free occurs))
    else
      let table := Value.eraseEnvironment before.environment
      match released : presentedValuation table key with
      | .var root =>
        if safe : root ∉ typeVars (table.apply value) then
          some (insertValue before key value notWild nonvar empty occurs (inserted_at_root before key root value empty released safe))
        else none
      | _ => none
  else if cycle : before.bindings.classValues key = [.var key] then
    some (.mismatch (self_value_mismatch notWild nonvar cycle))
  else none

private def freshEquality (before : Frame) (key other : String) (free : key ∉ specBindingVars before.bindings)
    (empty : (before.bindings.addEquality key other).classValues key = []) :
    Decision (.var key) (.var other) before.bindings :=
  .success (before.bindings.addEquality key other) (by
    apply TypeMatchRel.structural (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) (.varVar _ _ (semanticLoopFree_of_assignments_nil rfl))
    exact .mk (List.Perm.refl _) (.equality (.consistent empty trivial) .nil)) (by
    intro out selected
    obtain ⟨_, matched, merged⟩ := TypeMatchRel.structural_of_nonWildcard
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) selected
    obtain rfl := variable_matches_variable matched
    exact single_equality_merge empty merged) (equality_model before key other free)

private def byVariable (before : Frame) (key : String) (actual : Atom) (notWild : ¬Wild (.var key) actual) :
    Option (Decision (.var key) actual before.bindings) :=
  match actual with
  | .var other =>
    if free : key ∉ specBindingVars before.bindings then
      if empty : (before.bindings.addEquality key other).classValues key = [] then
        some (freshEquality before key other free empty)
      else none
    else none
  | .symbol name => valueComparison before key (.symbol name) notWild rfl
  | .grounded value => valueComparison before key (.grounded value) notWild rfl
  | .expression atoms => valueComparison before key (.expression atoms) notWild rfl

def compare (before : Frame) (expected actual : Atom) : Option (Decision expected actual before.bindings) :=
  if wild : Wild expected actual then
    some (.success before.bindings (wildcard_match wild _)
      (fun _ seen => seen.wildcard_output wild) before.certified.satisfiable)
  else if closed : typeVars expected = [] ∧ typeVars actual = [] then
    if fits : ClosedTypeFits expected actual then
      some (.success before.bindings ((closed_type_match_iff expected actual before.bindings before.bindings
        closed.1 closed.2).mpr ⟨fits, rfl⟩)
        (fun other seen => ((closed_type_match_iff expected actual before.bindings other closed.1 closed.2).mp seen).2)
        before.certified.satisfiable)
    else some (.mismatch fun other seen => fits ((closed_type_match_iff expected actual before.bindings other closed.1 closed.2).mp seen).1)
  else match expected with
    | .var key => byVariable before key actual wild
    | _ => none

end Mettapedia.Languages.MeTTa.HE.CheckedTypeComparison
