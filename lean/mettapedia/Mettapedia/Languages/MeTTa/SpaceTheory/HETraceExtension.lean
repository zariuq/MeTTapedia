module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldReportRenaming
public import Mettapedia.Machines.NameSupplies.OrbitRepresentatives

/-!
# Extending a name convention after publication

Find the finite support of every published value and its full binding frame. A later lookup
can extend the correspondence on fresh names provided that it preserves these histories and
the given retained support. A private name in an already emitted answer is not fresh again.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.TraceExtension

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval
open Spec.Eval.Completed (Frame Result)
open Spec.Type.Presentation.TypeSubst (typeVars typeVarsList)
open Spec.Type.Presentation.ScopeObservation (renameTypeVars_congr_on_typeVars renameTypeVars_id)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (extend_pair Fixes)

theorem atom_fixed (names : Equiv.Perm String) (atom : Atom) (fixed : Fixes (typeVars atom) names) :
    renameTypeVars names atom = atom :=
  (renameTypeVars_congr_on_typeVars atom fixed).trans (renameTypeVars_id atom)

theorem atoms_fixed (names : Equiv.Perm String) (atoms : List Atom)
    (fixed : Fixes (typeVarsList atoms) names) : atoms.map (renameTypeVars names) = atoms := by
  induction atoms with
  | nil => rfl
  | cons atom rest ih =>
    exact congrArg₂ List.cons
      (atom_fixed names atom (fun name member => fixed name (List.mem_append_left _ member)))
      (ih (fun name member => fixed name (List.mem_append_right _ member)))

theorem space_fixed (names : Equiv.Perm String) (space : Space)
    (fixed : Fixes (typeVarsList space.atoms) names) : Renaming.space names space = space := by
  cases space with
  | mk atoms => exact congrArg Space.mk (atoms_fixed names atoms fixed)

private theorem vars_of_member {atom : Atom} {atoms : List Atom} {name : String}
    (inside : atom ∈ atoms) (occurs : name ∈ typeVars atom) : name ∈ typeVarsList atoms := by
  induction atoms with
  | nil => cases inside
  | cons head tail ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact List.mem_append_left _ occurs
    · exact List.mem_append_right _ (ih later)

mutual

theorem value_agrees (p q : Equiv.Perm String) (value : Entry.Value)
    (same : ∀ name ∈ typeVars value.erase, p name = q name) : value.rename p = value.rename q := by
  cases value with
  | symbol => simp
  | grounded => simp
  | var name =>
    simp only [Entry.Value.rename_var, Entry.Value.var.injEq]
    exact same name (by simp [Entry.Value.erase, typeVars])
  | expression readiness children =>
    simp only [Entry.Value.rename_expression, Entry.Value.expression.injEq, true_and]
    apply children_agree p q children
    intro value member name occurs
    have found : name ∈ typeVarsList (children.map Entry.Value.erase) :=
      vars_of_member (List.mem_map_of_mem member) occurs
    apply same name
    simpa only [Entry.Value.erase, typeVars] using found
termination_by 2 * sizeOf value

theorem children_agree (p q : Equiv.Perm String) : ∀ (values : List Entry.Value),
    (∀ value ∈ values, ∀ name ∈ typeVars value.erase, p name = q name) →
    values.map (Entry.Value.rename p) = values.map (Entry.Value.rename q)
  | [], _ => rfl
  | value :: tail, same =>
    congrArg₂ List.cons (value_agrees p q value (same value List.mem_cons_self))
      (children_agree p q tail (fun v held => same v (List.mem_cons_of_mem _ held)))
termination_by values => 2 * sizeOf values + 1
decreasing_by all_goals simp_wf; all_goals omega

end

def assignmentNames (assignment : String × Atom) : List String :=
  assignment.1 :: typeVars assignment.2

def bindingNames (bindings : Bindings) : List String :=
  bindings.assignments.flatMap assignmentNames ++ bindings.equalities.flatMap (fun (a, b) => [a, b])

theorem bindings_agree (p q : Equiv.Perm String) (bindings : Bindings)
    (same : ∀ name ∈ bindingNames bindings, p name = q name) : renameBindings p bindings = renameBindings q bindings := by
  simp only [renameBindings, Bindings.mk.injEq]
  constructor
  · apply List.map_congr_left
    intro entry listed
    have inside (name : String) (occurs : name ∈ assignmentNames entry) : name ∈ bindingNames bindings :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨entry, listed, occurs⟩)
    exact Prod.ext (same _ (inside _ List.mem_cons_self)) (renameTypeVars_congr_on_typeVars _
      (fun name occurs => same name (inside name (List.mem_cons_of_mem _ occurs))))
  · apply List.map_congr_left
    intro entry listed
    have inside (name : String) (occurs : name ∈ [entry.1, entry.2]) : name ∈ bindingNames bindings :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨entry, listed, occurs⟩)
    exact Prod.ext (same _ (inside _ (by simp))) (same _ (inside _ (by simp)))

def environmentNames (environment : Entry.Value.Environment) : List String :=
  environment.flatMap fun (key, value) => key :: typeVars value.erase

theorem environment_agrees (p q : Equiv.Perm String) (environment : Entry.Value.Environment)
    (same : ∀ name ∈ environmentNames environment, p name = q name) :
    Entry.Value.renameEnvironment p environment = Entry.Value.renameEnvironment q environment := by
  unfold Entry.Value.renameEnvironment
  apply List.map_congr_left
  intro assignment stored
  have included (name : String) (named : name ∈ assignment.1 :: typeVars assignment.2.erase) :
      name ∈ environmentNames environment := List.mem_flatMap.mpr ⟨assignment, stored, named⟩
  exact Prod.ext (same _ (included _ List.mem_cons_self)) (value_agrees p q _
    (fun name named => same name (included name (List.mem_cons_of_mem _ named))))

def frameNames (frame : Frame) : List String := bindingNames frame.bindings ++ environmentNames frame.environment

theorem frame_agrees (p q : Equiv.Perm String) (frame : Frame)
    (same : ∀ name ∈ frameNames frame, p name = q name) : frame.rename p = frame.rename q := by
  simp only [Frame.rename, Frame.mk.injEq]
  exact ⟨bindings_agree p q _ (fun _ named => same _ (List.mem_append_left _ named)),
    environment_agrees p q _ (fun _ named => same _ (List.mem_append_right _ named))⟩

def resultNames (result : Result) : List String := typeVars result.1.erase ++ frameNames result.2

def traceNames (trace : Trace Result) : List String := trace.flatMap (List.flatMap resultNames)

theorem trace_agrees (p q : Equiv.Perm String) (trace : Trace Result)
    (same : ∀ name ∈ traceNames trace, p name = q name) : renameTrace p trace = renameTrace q trace := by
  unfold renameTrace
  apply List.map_congr_left
  intro batch seen
  apply List.map_congr_left
  intro result emitted
  have known (name : String) (inResult : name ∈ resultNames result) : name ∈ traceNames trace :=
    List.mem_flatMap.mpr ⟨batch, seen, List.mem_flatMap.mpr ⟨result, emitted, inResult⟩⟩
  exact Prod.ext (value_agrees p q _ (fun name inside => same name (known name (List.mem_append_left _ inside))))
    (frame_agrees p q _ (fun name inside => same name (known name (List.mem_append_right _ inside))))

/-- Extend a single permutation without changing already observable HE values or binding frames. -/
theorem extends_publication (prior : Equiv.Perm String) (trace : Trace Result) (retained fresh chosen : List String)
    (freshDistinct : fresh.Nodup) (chosenDistinct : chosen.Nodup) (aligned : fresh.length = chosen.length)
    (sourceNew : ∀ name ∈ fresh, name ∉ retained ++ traceNames trace)
    (targetNew : ∀ name ∈ chosen, name ∉ (retained ++ traceNames trace).map prior) :
    ∃ next : Equiv.Perm String, (∀ name ∈ retained, next name = prior name) ∧
      renameTrace next trace = renameTrace prior trace ∧ fresh.map next = chosen := by
  obtain ⟨next, still, new⟩ := extend_pair (retained ++ traceNames trace) prior fresh chosen
    freshDistinct chosenDistinct aligned sourceNew targetNew
  exact ⟨next, fun name inScope => still name (List.mem_append_left _ inScope),
    trace_agrees next prior trace (fun name observed => still name (List.mem_append_right _ observed)), new⟩

namespace Examples

def recorded : Result := (.symbol "done", Spec.Eval.Completed.Controls.argumentAliasFrame)
def history : Trace Result := [[recorded], [], [recorded]]

private theorem history_names : traceNames history = ["x", "y", "x", "y", "x", "y", "x", "y"] := by
  simp [traceNames, resultNames, history, recorded, frameNames, bindingNames, assignmentNames,
    environmentNames, Spec.Eval.Completed.Controls.argumentAliasFrame,
    Entry.Value.Controls.aliasBindings, Entry.Value.Controls.aliasEnvironment, Entry.Value.erase, typeVars]

/-- An answer's printed value can be closed even while its constraint frame names both ends of an alias. -/
theorem closed_value_still_has_named_bindings :
    typeVars recorded.1.erase = [] ∧ "x" ∈ traceNames history ∧ "y" ∈ traceNames history := by
  simp [recorded, Entry.Value.erase, typeVars, history_names]

def prior : Equiv.Perm String := Equiv.swap "x" "previous"

theorem next_batch_keeps_old_alias :
    ∃ next : Equiv.Perm String, renameTrace next history = renameTrace prior history ∧ next "new" = "representative" := by
  have sourceNew : ∀ name ∈ (["new"] : List String), name ∉ [] ++ traceNames history := by
    intro name present
    obtain rfl := List.mem_singleton.mp present
    simp [history_names]
  have targetNew : ∀ name ∈ (["representative"] : List String), name ∉ ([] ++ traceNames history).map prior := by
    intro name present
    obtain rfl := List.mem_singleton.mp present
    simp [history_names, prior, Equiv.swap_apply_def]
  obtain ⟨next, _, same, fresh⟩ := extends_publication prior history [] ["new"] ["representative"]
    (by decide) (by decide) rfl sourceNew targetNew
  exact ⟨next, same, List.singleton_inj.mp fresh⟩

end Examples

end Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming.TraceExtension
