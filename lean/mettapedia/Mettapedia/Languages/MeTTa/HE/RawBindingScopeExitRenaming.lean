module

public import Mettapedia.Languages.MeTTa.HE.RawBindingEditRenaming

/-!
# Transporting an actual raw exit from a binding scope

The same map acts on the visibility test, the exposure order, and
every removal preference. An exit transports the surviving classes
and their refreshed payloads, not just the names in the returned term.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

open Spec.Eval.Entry (Value)
open RawBindingReadout (resolve_renames_reply materialize_renames_value renamedGraph renamedGraph_has_renamed_lookups)
open RawBindingReconciliation (classOf_renamed)

def renameVisibility (p : Equiv.Perm String) (visible : Visibility) : Visibility :=
  fun name => visible (p.symm name)

@[simp] theorem renameVisibility_at (p : Equiv.Perm String) (visible : Visibility) (name : String) :
    renameVisibility p visible (p name) = visible name := by
  simp only [renameVisibility, Equiv.symm_apply_apply]

theorem departing_renamed (p : Equiv.Perm String) (frame : Frame) (visible : Visibility) (name : String) :
    departing (renameFrame p frame) (renameVisibility p visible) (p name) = departing frame visible name := by
  simp only [departing, names_renamed, contains_renamed, renameVisibility_at]

theorem liveAlias_renamed (p : Equiv.Perm String) (frame : Frame) (visible : Visibility)
    (order : List String) (name : String) :
    liveAlias (renameFrame p frame) (renameVisibility p visible) (order.map p) (p name) =
      (liveAlias frame visible order name).rename p := by
  have found : (renameFrame p frame).find? (fun group => group.members.contains (p name)) =
      (frame.find? (fun group => group.members.contains name)).map (Class.rename p) :=
    classOf_renamed p frame name
  simp only [liveAlias, departing_renamed, found]
  split
  · cases frame.find? (fun group => group.members.contains name) with
    | none => simp only [Option.map_none, Value.rename_var]
    | some group =>
      have selected :
          (order.map p).find? (fun key => (group.rename p).members.contains key && renameVisibility p visible key) =
            (order.find? (fun key => group.members.contains key && visible key)).map p := by
        simp only [Class.rename, List.find?_map, Function.comp_def, contains_renamed, renameVisibility_at]
      simp only [Option.map_some, selected, Value.rename_var]
      cases order.find? (fun key => group.members.contains key && visible key) <;> rfl
  · simp only [Value.rename_var]

theorem expose_renamed (p : Equiv.Perm String) (frame : Frame) (visible : Visibility)
    (order : List String) (term : Value) :
    expose (renameFrame p frame) (renameVisibility p visible) (order.map p)
      (RawBindingReadout.resolve (graph (renameFrame p frame))) (term.rename p) =
    (expose frame visible order (RawBindingReadout.resolve (graph frame)) term).rename p := by
  have aliases :
      liveAlias (renameFrame p frame) (renameVisibility p visible) (order.map p) =
        (fun name => (liveAlias frame visible order (p.symm name)).rename p) := by
    funext name
    obtain ⟨old,rfl⟩ := p.surjective name
    rw [Equiv.symm_apply_apply, liveAlias_renamed]
  unfold expose
  rw [← Value.substitute_rename]
  apply congrArg (fun substitution => (term.rename p).substitute .preserve substitution)
  funext name
  obtain ⟨old,rfl⟩ := p.surjective name
  simp only [Equiv.symm_apply_apply, departing_renamed]
  split
  · have observed :
        RawBindingReadout.resolve (graph (renameFrame p frame)) ⟨[],p old⟩ =
          (RawBindingReadout.resolve (graph frame) ⟨[],old⟩).rename p :=
      resolve_renames_reply p (graph_reads_renamed p frame) ⟨[],old⟩
    rw [observed]
    cases RawBindingReadout.resolve (graph frame) ⟨[],old⟩ with
    | missing | cycle => simp only [RawBindingReadout.Reply.rename, Value.rename_var]
    | value value =>
      simp only [RawBindingReadout.Reply.rename]
      rw [aliases, Value.substitute_rename]
  · simp only [Value.rename_var]

def Removal.rename (p : Equiv.Perm String) (edit : Removal) : Removal :=
  ⟨p edit.name,edit.preference.map p⟩

theorem afterName_renamed (p : Equiv.Perm String) (group : Class) (edit : Removal) :
    afterName (group.rename p) (edit.rename p) = (afterName group edit).map p := by
  simp only [afterName, Class.rename, Removal.rename, List.filter_map, Function.comp_def, bne, name_beq_renamed]

private theorem replacement_renamed (p : Equiv.Perm String) (group : Class) (members : List String) (root : String) :
    (replaceMembers group members root).rename p = replaceMembers (group.rename p) (members.map p) (p root) := rfl

private theorem detach_renamed (p : Equiv.Perm String) (group : Class) (name : String) :
    detach (group.rename p) (p name) = (detach group name).map (fun item => (p item.1,item.2.rename p)) := by
  cases value : group.payload <;> simp only [detach, Class.rename, value, Option.map_none, Option.map_some]

private theorem chosen_renamed (p : Equiv.Perm String) (pref members : List String) :
    (pref.map p).find? (members.map p).contains = (pref.find? members.contains).map p := by
  simp only [List.find?_map, Function.comp_def, contains_renamed]

theorem Removes.renamed (p : Equiv.Perm String) {edit : Removal} {before after : Frame}
    {detached : Option (String × Value)} (removed : Removes edit before after detached) :
    Removes (edit.rename p) (renameFrame p before) (renameFrame p after)
      (detached.map (fun item => (p item.1,item.2.rename p))) := by
  induction removed with
  | @last group rest inside gone =>
    rw [renameFrame_cons, ← detach_renamed]
    exact .last (List.mem_map_of_mem inside) (by rw [afterName_renamed, gone]; rfl)
  | @retained group rest inside remains kept =>
    simp only [renameFrame_cons, replacement_renamed, ← afterName_renamed, Option.map_none]
    exact .retained (List.mem_map_of_mem inside)
      (by rw [afterName_renamed]; simpa using remains) (fun same => kept (p.injective same))
  | @reselected group rest root inside remains taken preferred =>
    simp only [renameFrame_cons, replacement_renamed, ← afterName_renamed, Option.map_none]
    refine .reselected (List.mem_map_of_mem inside) (by rw [afterName_renamed]; simpa using remains)
      (congrArg p taken) ?_
    rw [afterName_renamed]
    simp only [Removal.rename, chosen_renamed, preferred, Option.map_some]
  | @later group rest survivors saved outside _ ih =>
    simp only [renameFrame_cons]
    exact .later (fun seen => outside (by simpa only [Removal.rename, Class.rename, List.mem_map_of_injective p.injective]
      using seen)) ih

theorem Retires.renamed (p : Equiv.Perm String) {edits : List Removal} {before after : Frame} {detached : Detached}
    (retired : Retires edits before after detached) :
    Retires (edits.map (Removal.rename p)) (renameFrame p before) (renameFrame p after)
      (Value.renameEnvironment p detached) := by
  induction retired with
  | nil frame => exact .nil _
  | @cons edit later before next survivors saved detached first _ ih =>
    have moved : Value.renameEnvironment p (saved.toList ++ detached) =
        (saved.map (fun item => (p item.1,item.2.rename p))).toList ++ Value.renameEnvironment p detached := by
      cases saved <;> rfl
    rw [List.map_cons, moved]
    exact .cons (first.renamed p) ih

theorem detachedGraph_renamed (p : Equiv.Perm String) (detached : Detached) :
    detachedGraph (Value.renameEnvironment p detached) = renamedGraph p (detachedGraph detached) := by
  simp only [detachedGraph, renamedGraph, Value.renameEnvironment, List.map_map, Function.comp_def, RawBindingReadout.Slot.rename]

theorem refresh_renamed (p : Equiv.Perm String) (detached : Detached) (group : Class) :
    refresh (Value.renameEnvironment p detached) (group.rename p) = (refresh detached group).rename p := by
  cases stored : group.payload with
  | none => simp only [refresh, Class.rename, stored, Option.map_none]
  | some term =>
    have same := materialize_renames_value p (renamedGraph_has_renamed_lookups p (detachedGraph detached)) term
    rw [← detachedGraph_renamed] at same
    simp only [refresh, Class.rename, stored, Option.map_some, same]

private theorem refreshed_renamed (p : Equiv.Perm String) (detached : Detached) {surviving kept : Frame}
    (refreshed : List.Forall₂ (Refreshes detached) surviving kept) :
    List.Forall₂ (Refreshes (Value.renameEnvironment p detached)) (renameFrame p surviving) (renameFrame p kept) := by
  induction refreshed with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons ((refreshes_iff ..).mpr (by rw [refresh_renamed, (refreshes_iff ..).mp first])) ih

def Schedule.rename (p : Equiv.Perm String) (schedule : Schedule) : Schedule :=
  ⟨schedule.exposeOrder.map p,schedule.removals.map (Removal.rename p)⟩

theorem complete_renamed (p : Equiv.Perm String) {frame : Frame} {visible : Visibility} {schedule : Schedule}
    (ready : complete frame visible schedule) :
    complete (renameFrame p frame) (renameVisibility p visible) (schedule.rename p) := by
  constructor
  · have moved := ready.1.map p
    simpa only [Schedule.rename, List.map_map, Function.comp_def, Removal.rename, names_renamed,
      List.filter_map, renameVisibility_at] using moved
  · intro name found
    rw [names_renamed] at found
    obtain ⟨prior,present,rfl⟩ := List.mem_map.mp found
    exact List.mem_map_of_mem (ready.2 prior present)

theorem Exits.renamed (p : Equiv.Perm String) {frame kept : Frame} {visible : Visibility} {schedule : Schedule}
    {term out : Value} (ran : Exits frame visible schedule term out kept) :
    Exits (renameFrame p frame) (renameVisibility p visible) (schedule.rename p) (term.rename p)
      (out.rename p) (renameFrame p kept) := by
  cases ran with
  | @returnToParent surviving detached allowed exposed retired refreshed =>
    refine .returnToParent (complete_renamed p allowed) ?_ (retired.renamed p) ?_
    · apply (exposes_iff ..).mpr
      change expose (renameFrame p frame) (renameVisibility p visible) (schedule.exposeOrder.map p)
        (RawBindingReadout.resolve (graph (renameFrame p frame))) (term.rename p) = out.rename p
      rw [expose_renamed, (exposes_iff ..).mp exposed]
    · exact refreshed_renamed p detached refreshed

private theorem map_cancel (p : Equiv.Perm String) (names : List String) : (names.map p).map p.symm = names := by
  simp [List.map_map, Function.comp_def]

theorem renameFrame_cancel (p : Equiv.Perm String) (frame : Frame) : renameFrame p.symm (renameFrame p frame) = frame := by
  induction frame with
  | nil => rfl
  | cons group rest ih =>
    have moved : (group.rename p).rename p.symm = group := by
      cases group with
      | mk members name payload =>
        cases payload <;> simp only [Class.rename, map_cancel, Equiv.symm_apply_apply,
          Option.map_none, Option.map_some, Value.rename_cancel]
    simp only [renameFrame_cons, moved, ih]

private theorem schedule_rename_cancel (p : Equiv.Perm String) (schedule : Schedule) :
    (schedule.rename p).rename p.symm = schedule := by
  have moves (edit : Removal) : (edit.rename p).rename p.symm = edit := by
    cases edit
    simp only [Removal.rename, Equiv.symm_apply_apply, map_cancel]
  have cancel (edits : List Removal) : (edits.map (Removal.rename p)).map (Removal.rename p.symm) = edits := by
    induction edits with
    | nil => rfl
    | cons first rest ih => simp only [List.map_cons, moves, ih]
  cases schedule
  simp only [Schedule.rename, map_cancel, cancel]

private theorem visibility_rename_cancel (p : Equiv.Perm String) (visible : Visibility) :
    renameVisibility p.symm (renameVisibility p visible) = visible := by
  funext name
  simp only [renameVisibility, Equiv.symm_symm, Equiv.symm_apply_apply]

theorem exits_renamed_iff (p : Equiv.Perm String) (frame : Frame) (visible : Visibility) (schedule : Schedule)
    (term out : Value) (kept : Frame) :
    Exits (renameFrame p frame) (renameVisibility p visible) (schedule.rename p) (term.rename p)
        (out.rename p) (renameFrame p kept) ↔ Exits frame visible schedule term out kept := by
  constructor
  · intro ran
    simpa only [renameFrame_cancel, visibility_rename_cancel, schedule_rename_cancel, Value.rename_cancel] using
      ran.renamed p.symm
  · exact Exits.renamed p

#print axioms expose_renamed
#print axioms Removes.renamed
#print axioms Retires.renamed
#print axioms Exits.renamed
#print axioms exits_renamed_iff

end Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
