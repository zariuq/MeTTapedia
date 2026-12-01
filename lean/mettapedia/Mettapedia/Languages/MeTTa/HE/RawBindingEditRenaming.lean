import Batteries.Tactic.OpenPrivate
import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation
import Mettapedia.Languages.MeTTa.HE.RawBindingFrameRenaming
import Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation

/-!
# Coordinate laws for raw binding edits

Renaming preserves the class a lookup visits, the representative a
splice chooses, and the ordered schedule of binding edits. Cyclic
classes are included. A declared source profile supplies comparison
and matching evidence for opaque atoms; their absence remains visible.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Spec.Eval.Entry (Value)
open Spec.Bindings.ScopeObservation (renameTypeVars_perm_injective)
open RawBindingScopeExit (Class Frame graph names renameFrame names_renamed
  graph_reads_renamed name_beq_renamed contains_renamed)
open private updateAt schedule from Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

def renameWord (p : Equiv.Perm String) (word : List Frame) : List Frame :=
  word.map (renameFrame p)

def renameReply (p : Equiv.Perm String) (reply : Reply) : Reply :=
  reply.map (renameWord p)

def Edit.rename (p : Equiv.Perm String) : Edit → Edit
  | .binding name value => .binding (p name) (value.rename p)
  | .equality first second => .equality (p first) (p second)

def Request.rename (p : Equiv.Perm String) : Request → Request
  | .atoms left right => .atoms (left.rename p) (right.rename p)
  | .lists left right seeds => .lists (left.map (Value.rename p)) (right.map (Value.rename p)) (renameWord p seeds)
  | .merge left right => .merge (renameFrame p left) (renameFrame p right)
  | .edit frame changed => .edit (renameFrame p frame) (changed.rename p)

structure ProfileRenaming (p : Equiv.Perm String) (before after_ : Profile) : Prop where
  visits : ∀ frame, after_.scan (renameFrame p frame) = (before.scan frame).map p
  equality : ∀ left right, after_.sameAtom (left.rename p) (right.rename p) = before.sameAtom left right
  hooked : ∀ token other, after_.matchGrounded token (other.rename p) = renameReply p (before.matchGrounded token other)

theorem structural_renaming (p : Equiv.Perm String) : ProfileRenaming p structural structural := by
  refine ⟨names_renamed p,?_,fun _ _ => rfl⟩
  intro left right
  simp only [structural,Value.rename_erase,Option.some.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,(renameTypeVars_perm_injective p).eq_iff]

theorem classOf_renamed (p : Equiv.Perm String) (frame : Frame) (name : String) :
    classOf (renameFrame p frame) (p name) = (classOf frame name).map (Class.rename p) := by
  induction frame with
  | nil => rfl
  | cons group rest ih =>
    have member : (group.rename p).members.contains (p name) = group.members.contains name :=
      contains_renamed p group.members name
    simp only [classOf,RawBindingScopeExit.renameFrame_cons,List.find?_cons,member] at ih ⊢
    cases group.members.contains name with
    | false => exact ih
    | true => rfl

theorem newlyAssigned_renamed (p : Equiv.Perm String) (name : String) (value : Value) :
    newlyAssigned (p name) (value.rename p) = (newlyAssigned name value).rename p := rfl

theorem newlyEqual_renamed (p : Equiv.Perm String) (left right : String) :
    newlyEqual (p left) (p right) = (newlyEqual left right).rename p := by
  simp only [newlyEqual,Class.rename,name_beq_renamed]
  cases left == right <;> rfl

private theorem update_renamed (p : Equiv.Perm String) (frame : Frame) (name : String)
    (before after_ : Class → Class) (agrees : ∀ group, after_ (group.rename p) = (before group).rename p) :
    updateAt (renameFrame p frame) (p name) after_ = renameFrame p (updateAt frame name before) := by
  induction frame with
  | nil => rfl
  | cons group rest ih =>
    have member : (group.rename p).members.contains (p name) = group.members.contains name :=
      contains_renamed p group.members name
    simp only [RawBindingScopeExit.renameFrame_cons,updateAt,member]
    split <;> simp only [RawBindingScopeExit.renameFrame_cons,agrees,ih]

theorem putValue_renamed (p : Equiv.Perm String) (frame : Frame) (name : String) (value : Value) :
    putValue (renameFrame p frame) (p name) (value.rename p) = renameFrame p (putValue frame name value) :=
  update_renamed p frame name _ _ (fun _ => rfl)

theorem attach_renamed (p : Equiv.Perm String) (frame : Frame) (name newName : String) :
    attach (renameFrame p frame) (p name) (p newName) = renameFrame p (attach frame name newName) := by
  apply update_renamed
  intro group
  simp only [Class.rename,List.map_append,List.map_cons,List.map_nil]

theorem join_renamed (p : Equiv.Perm String) (frame : Frame) (keep discard : String) (moved : Class) :
    join (renameFrame p frame) (p keep) (p discard) (moved.rename p) =
      renameFrame p (join frame keep discard moved) := by
  have same : ∀ group : Class, {group.rename p with members := (group.rename p).members ++ (moved.rename p).members} =
    ({group with members := group.members ++ moved.members} : Class).rename p := by
    intro group
    simp only [Class.rename,List.map_append]
  rw [join,join,update_renamed p frame keep _ _ same]
  simp only [renameFrame,List.filter_map,Function.comp_def,Class.rename,bne,name_beq_renamed]

private def renameSeen (p : Equiv.Perm String) (seen : List (String × String)) : List (String × String) :=
  seen.map fun (key,value) => (p key,p value)

private theorem lookup_renamed (p : Equiv.Perm String) (seen : List (String × String)) (key : String) :
    (renameSeen p seen).lookup (p key) = (seen.lookup key).map p := by
  induction seen with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨name,value⟩
    simp only [renameSeen,List.map_cons,List.lookup_cons,name_beq_renamed] at ih ⊢
    cases key == name <;> simp [ih]

private theorem schedule_renamed (p : Equiv.Perm String) (frame : Frame) (seen : List (String × String))
    (visited : List String) :
    schedule (renameFrame p frame) (renameSeen p seen) (visited.map p) =
      (schedule frame seen visited).map (Edit.rename p) := by
  induction visited generalizing seen with
  | nil => rfl
  | cons name rest ih =>
    simp only [List.map_cons,schedule,classOf_renamed]
    cases found : classOf frame name with
    | none => exact ih seen
    | some group =>
      have later := ih ((group.representative,name) :: seen)
      simp only [Option.map_some]
      change (match (renameSeen p seen).lookup (p group.representative) with
        | some prior => _ :: _
        | none => _ ++ _) = _
      rw [lookup_renamed]
      cases prior : seen.lookup group.representative with
      | some priorName =>
        simpa only [Option.map_some,List.map_cons,Edit.rename,renameSeen,Class.rename] using
          congrArg (List.cons (.equality (p priorName) (p name))) later
      | none =>
        cases value : group.payload <;>
          simp [Class.rename,value,Edit.rename,renameSeen] at later ⊢ <;> exact later

theorem mergeEdits_renamed (p : Equiv.Perm String) {before after_ : Profile}
    (source : ProfileRenaming p before after_) (frame : Frame) :
    mergeEdits after_ (renameFrame p frame) = (mergeEdits before frame).map (Edit.rename p) := by
  simp only [mergeEdits,source.visits]
  exact schedule_renamed p frame [] (before.scan frame)

theorem looping_renamed (p : Equiv.Perm String) (frame : Frame) :
    looping (renameFrame p frame) = looping frame := by
  simp only [looping,names_renamed,List.any_map]
  apply List.any_congr rfl
  intro name
  have same := RawBindingReadout.resolve_renames_reply p (graph_reads_renamed p frame) ⟨[],name⟩
  change RawBindingReadout.resolve (graph (renameFrame p frame)) ⟨[],p name⟩ =
    (RawBindingReadout.resolve (graph frame) ⟨[],name⟩).rename p at same
  simp only [Function.comp_apply,same]
  cases RawBindingReadout.resolve (graph frame) ⟨[],name⟩ <;> rfl

theorem nonLooping_renamed (p : Equiv.Perm String) (word : List Frame) :
    nonLooping (renameWord p word) = renameWord p (nonLooping word) := by
  simp only [nonLooping,renameWord,List.filter_map,Function.comp_def,looping_renamed]

#print axioms structural_renaming
#print axioms join_renamed
#print axioms mergeEdits_renamed
#print axioms looping_renamed

end Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation
