module

public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
public import Mettapedia.Languages.MeTTa.HE.RawBindingReadoutRenaming

/-!
# A coherent variable action on raw binding frames

A renaming changes the members, representative, and annotated payload of
each class together. The presentation order stays fixed. This is a
coordinate change of raw classes, not reflection into a finite-tree model.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

open Spec.Eval.Entry (Value)
open RawBindingReadout (Slot)

def Class.rename (p : Equiv.Perm String) (group : Class) : Class :=
  ⟨group.members.map p,p group.representative,group.payload.map (Value.rename p)⟩

def renameFrame (p : Equiv.Perm String) (frame : Frame) : Frame :=
  frame.map (Class.rename p)

theorem name_beq_renamed (p : Equiv.Perm String) (first second : String) :
    (p first == p second) = (first == second) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,p.injective.eq_iff]

theorem contains_renamed (p : Equiv.Perm String) (items : List String) (name : String) :
    (items.map p).contains (p name) = items.contains name := by
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_map]

@[simp] theorem renameFrame_nil (p : Equiv.Perm String) : renameFrame p [] = [] := rfl

@[simp] theorem renameFrame_cons (p : Equiv.Perm String) (group : Class) (rest : Frame) :
    renameFrame p (group :: rest) = group.rename p :: renameFrame p rest := rfl

theorem renameFrame_append (p : Equiv.Perm String) (first second : Frame) :
    renameFrame p (first ++ second) = renameFrame p first ++ renameFrame p second :=
  List.map_append

theorem names_renamed (p : Equiv.Perm String) (frame : Frame) :
    names (renameFrame p frame) = (names frame).map p := by
  induction frame with
  | nil => rfl
  | cons group rest ih =>
    simp only [renameFrame_cons,names_cons,Class.rename,List.map_append,ih]

theorem graph_renamed (p : Equiv.Perm String) (frame : Frame) :
    graph (renameFrame p frame) = RawBindingReadout.renamedGraph p (graph frame) := by
  induction frame with
  | nil => rfl
  | cons group rest ih =>
    have localWord :
        ((group.rename p).members.map fun name =>
          (name,(group.rename p).payload.elim (.representative (group.rename p).representative) Slot.assigned)) =
          RawBindingReadout.renamedGraph p
            (group.members.map fun name => (name,group.payload.elim (.representative group.representative) Slot.assigned)) := by
      cases saved : group.payload <;>
        simp [Class.rename,saved,RawBindingReadout.renamedGraph,RawBindingReadout.Slot.rename,List.map_map,Function.comp_def]
    simp only [renameFrame_cons,graph,List.flatMap_cons,RawBindingReadout.renamedGraph,List.map_append] at localWord ih ⊢
    rw [localWord,ih]

theorem graph_reads_renamed (p : Equiv.Perm String) (frame : Frame) :
    RawBindingReadout.RenamesLookups p (graph frame) (graph (renameFrame p frame)) := by
  rw [graph_renamed]
  exact RawBindingReadout.renamedGraph_has_renamed_lookups p _

#print axioms names_renamed
#print axioms graph_reads_renamed

end Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
