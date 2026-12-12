module

public import Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.QueryOpBridge

/-!
# Projection of closed value bindings

The raw interpreter projection is an ordered lookup over the requested names
when the input carries closed values. The subsequent merge preserves the key
scope and closed values. The exact raw account retains repetitions in the
request, while the key-scope conclusion applies to the canonical result.
-/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.ClosedBindingProjection

open Metta Metta.Minimal
open Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.QueryOpBridge

/-- Every key in the binding set is allowed by the caller's scope. -/
structure ClosedBindingScope (scope : List VarName) (bindings : Bindings) : Prop where
  closed : ClosedValueBindings bindings
  keys : bindingValueKeys bindings ⊆ scope

private theorem resolveAtom_of_closed_value {b : Bindings} (closed : ClosedValueBindings b)
    {a : Atom} (noVars : a.vars = []) (fuel : Nat) : resolveAtom b fuel a = a := by
  have unchanged : instantiate b a = a := by
    rw [closed.instantiate_eq_subst_apply]
    exact Metta.Subst.apply_of_closed _ _ noVars
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      simp only [resolveAtom, unchanged]
      split
      · rfl
      · exact ih

theorem resolveAtom_var_eq_lookupVal {bindings : Bindings}
    (closed : ClosedValueBindings bindings) (fuel : Nat) (key : VarName) :
    resolveAtom bindings (fuel + 1) (.var key) =
      (bindings.lookupVal key).getD (.var key) := by
  have inst : instantiate bindings (.var key) =
      (bindings.lookupVal key).getD (.var key) := by
    rw [closed.instantiate_eq_subst_apply]
    simp [Metta.Subst.apply, lookup_bindingsToSubst]
  cases found : bindings.lookupVal key with
  | none =>
      have self : (Atom.var key == Atom.var key) = true := by
        change (key == key) = true
        simp
      simp [resolveAtom, inst, found, self]
  | some value =>
      have noVars := lookupVal_closed_value closed found
      have different : (value == Atom.var key) = false := by
        cases value with
        | var other => simp [Atom.vars] at noVars
        | sym _ | gnd _ | expr _ => rfl
      simp [resolveAtom, inst, found, different, resolveAtom_of_closed_value closed noVars]

/-- Projection of a closed environment emits one value per successful lookup
in the given request order. -/
theorem restrictBndRaw_eq_filterMap_lookupVal {bindings : Bindings}
    (closed : ClosedValueBindings bindings) (scope : List VarName) :
    restrictBndRaw scope bindings =
      scope.filterMap (fun key => (bindings.lookupVal key).map (BindingRel.val key)) := by
  have noEqualities : bindings.filter (fun relation => match relation with
      | BindingRel.eq left right => scope.contains left && scope.contains right
      | _ => false) = [] := by
    induction closed with
    | nil => rfl
    | val _ _ ih => simpa using ih
  have expanded : restrictBndRaw scope bindings =
      (scope.filterMap fun key =>
        let value := resolveAtom bindings (bindings.length + 1) (.var key)
        match value with
        | .var other => if other == key then none else some (.eq key other)
        | _ => some (.val key value)) ++
      bindings.filter (fun relation => match relation with
        | .eq left right => scope.contains left && scope.contains right
        | _ => false) := rfl
  rw [expanded, noEqualities, List.append_nil]
  apply congrArg (fun f => scope.filterMap f)
  funext key
  rw [resolveAtom_var_eq_lookupVal closed]
  cases found : bindings.lookupVal key with
  | none => simp
  | some value =>
      have noVars := lookupVal_closed_value closed found
      cases value with
      | var other => simp [Atom.vars] at noVars
      | sym _ | gnd _ | expr _ => rfl

theorem val_mem_restrictBndRaw_iff {bindings : Bindings}
    (closed : ClosedValueBindings bindings) {scope : List VarName} {key : VarName} {value : Atom} :
    BindingRel.val key value ∈ restrictBndRaw scope bindings ↔
      key ∈ scope ∧ bindings.lookupVal key = some value := by
  rw [restrictBndRaw_eq_filterMap_lookupVal closed, List.mem_filterMap]
  constructor
  · rintro ⟨requested, inScope, emitted⟩
    cases found : bindings.lookupVal requested with
    | none => simp [found] at emitted
    | some retained =>
        have same : BindingRel.val requested retained = BindingRel.val key value :=
          Option.some.inj (by simpa only [found, Option.map_some] using emitted)
        obtain ⟨rfl, rfl⟩ := BindingRel.val.inj same
        exact ⟨inScope, found⟩
  · rintro ⟨inScope, found⟩
    exact ⟨key, inScope, by simp [found]⟩

/-- Raw projection can retain equality payloads. Its value keys still come
from the requested scope. -/
theorem rawValueKeys_subset (scope : List VarName) (bindings : Bindings) :
    bindingValueKeys (restrictBndRaw scope bindings) ⊆ scope := by
  intro key member
  obtain ⟨value, relation⟩ := mem_bindingValueKeys_iff.mp member
  unfold restrictBndRaw at relation
  rcases List.mem_append.mp relation with solved | equalities
  · obtain ⟨requested, inScope, emitted⟩ := List.mem_filterMap.mp solved
    cases resolved : resolveAtom bindings (bindings.length + 1) (.var requested) with
    | var other =>
        by_cases same : (other == requested) = true <;> simp [resolved, same] at emitted
    | sym _ | gnd _ | expr _ =>
        simp [resolved] at emitted
        exact emitted.1 ▸ inScope
  · have admitted := (List.mem_filter.mp equalities).2
    simp at admitted

theorem rawScope {bindings : Bindings} (closed : ClosedValueBindings bindings)
    (scope : List VarName) : ClosedBindingScope scope (restrictBndRaw scope bindings) := by
  constructor
  · rw [restrictBndRaw_eq_filterMap_lookupVal closed]
    induction scope with
    | nil => exact ClosedValueBindings.nil
    | cons key scope ih =>
        simp only [List.filterMap_cons]
        cases found : bindings.lookupVal key with
        | none => exact ih
        | some value => exact ClosedValueBindings.val (lookupVal_closed_value closed found) ih
  · exact rawValueKeys_subset scope bindings

theorem ClosedBindingScope.normalize {scope : List VarName} {raw : Bindings}
    (inScope : ClosedBindingScope scope raw) :
    ClosedBindingScope scope ((Bindings.merge [] raw).head?.getD raw) := by
  cases result : Bindings.merge [] raw with
  | nil => simpa [result] using inScope
  | cons output rest =>
      have member : output ∈ Bindings.merge [] raw := by simp [result]
      simp only [List.head?_cons, Option.getD_some]
      refine ⟨merge_closed_closed_mem ClosedValueBindings.nil inScope.closed member, ?_⟩
      intro key keyMember
      have source :=
        merge_closed_closed_valueKeys_subset ClosedValueBindings.nil inScope.closed member key keyMember
      exact inScope.keys (source.resolve_left (by simp [bindingValueKeys]))

theorem restrictScope_of_closed_raw {bindings : Bindings} {scope : List VarName}
    (closed : ClosedValueBindings (restrictBndRaw scope bindings)) :
    ClosedBindingScope scope (restrictBnd scope bindings) :=
  (ClosedBindingScope.mk closed (rawValueKeys_subset scope bindings)).normalize

theorem restrictScope {bindings : Bindings} (closed : ClosedValueBindings bindings)
    (scope : List VarName) : ClosedBindingScope scope (restrictBnd scope bindings) :=
  (rawScope closed scope).normalize

theorem ClosedBindingScope.vars_subset {scope : List VarName} {bindings : Bindings}
    (inScope : ClosedBindingScope scope bindings) : bindings.vars ⊆ scope := by
  intro _ member
  exact inScope.keys (inScope.closed.key_mem_of_vars_mem member)

theorem ClosedBindingScope.instantiate_fresh_var {scope : List VarName} {bindings : Bindings}
    (inScope : ClosedBindingScope scope bindings) {key : VarName} (fresh : key ∉ scope) :
    instantiate bindings (.var key) = .var key := by
  have missing : bindings.lookupVal key = none :=
    lookupVal_none_of_not_mem_keys (fun member => fresh (inScope.keys member))
  rw [inScope.closed.instantiate_eq_subst_apply]
  simp [Metta.Subst.apply, lookup_bindingsToSubst, missing]

end Mettapedia.Languages.MeTTa.LeaTTa.EvaluatorCorrectness.ClosedBindingProjection
