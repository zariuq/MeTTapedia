module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScope
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeResumeRenaming

/-!
# Names carried by an installed range check

The saved return program is built from the resumed arguments, the
original and reached scopes, and two private return names. Its support
is part of the actual check allocation's protected list. The outer
parent's visibility is read separately, not replaced by this list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value)
open HERawFunctionFrames (shared)
open RawBindingReconciliation (termSupport)
open RawBindingScopeExit (Frame)

protected theorem mem_shared_return {name binder : String} {body : Value} :
    name ∈ shared body (returnAtom (.var binder)) ↔ name ∈ termSupport body ∧ name = binder := by
  simp [shared,termSupport,returnAtom,Value.erase,atomVariables,atomListVariables]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation (mem_shared_return)

theorem checked_readback_supported (resumed : Resumption) (original reached : List String) (frame : Frame)
    (binder : String) :
    let layout := resumed.layout original reached
    (layout.checkedChild resumed.args binder).scope ++
      (layout.checkedWord resumed.args binder).flatMap ReturnAction.names ⊆
      binder :: rangeInputNames resumed original reached frame := by
  dsimp only
  intro name member
  simp only [Resumption.layout,ReturnLayout.checkedWord,ReturnLayout.checkedChild,ReturnLayout.finishWord,
    List.flatMap_cons,List.flatMap_append,List.flatMap_nil,ReturnAction.names,rangeInputNames,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,mem_shared_return] at member ⊢
  tauto

#print axioms checked_readback_supported

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value)
open RawBindingReconciliation (termSupport term_rename_agrees)

def SavedParent.names : SavedParent → List String
  | .fixed value => termSupport value
  | .capture surplus => surplus.flatMap termSupport
  | .unparented => []

theorem SavedParent.rename_agrees (parent : SavedParent) {p q : Equiv.Perm String} {live : List String}
    (known : parent.names ⊆ live) (same : ∀ name ∈ live, p name = q name) : parent.rename p = parent.rename q := by
  cases parent with
  | fixed value => exact congrArg SavedParent.fixed (term_rename_agrees value known same)
  | unparented => rfl
  | capture surplus =>
    apply congrArg (fun terms : List Value => SavedParent.capture terms)
    apply List.map_congr_left
    intro term present
    exact term_rename_agrees term (fun _ member => known (List.mem_flatMap.mpr ⟨term,present,member⟩)) same

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCast (atom_coordinates_agree)
open HERawRangeContinuation (Resumption rangeInputNames allocateCheck checked_readback_supported)
open HERawFunctionFrames (SavedParent)
open HELiveRawReturns (Session Site)
open RawBindingScopeExit (Frame)
open RawBindingReconciliation (termSupport term_rename_agrees)
open Spec.Type.RuntimeRefinement (renameTypeVars)

def ReturnDemand.names (demand : ReturnDemand) : List String :=
  atomVariables demand.caller ++ (termSupport demand.reduced ++ (atomVariables demand.expected ++
    (demand.live.flatMap atomVariables ++ demand.savedParent.toList.flatMap SavedParent.names)))

theorem ReturnDemand.rename_agrees (demand : ReturnDemand) {p q : Equiv.Perm String} {live : List String}
    (known : demand.names ⊆ live) (same : ∀ name ∈ live, p name = q name) :
    demand.rename p = demand.rename q := by
  have caller := atom_coordinates_agree p q live demand.caller
    (fun _ member => known (List.mem_append_left _ member)) same
  have reduced := term_rename_agrees demand.reduced
    (fun _ member => known (List.mem_append_right _ (List.mem_append_left _ member))) same
  have expected := atom_coordinates_agree p q live demand.expected
    (fun _ member => known (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ member)))) same
  have types : demand.live.map (renameTypeVars p) = demand.live.map (renameTypeVars q) := by
    apply List.map_congr_left
    intro term typed
    exact atom_coordinates_agree p q live term (fun _ member => known (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨term,typed,member⟩)))))) same
  have parent : demand.savedParent.map (SavedParent.rename p) = demand.savedParent.map (SavedParent.rename q) := by
    cases saved : demand.savedParent with
    | none => rfl
    | some attached =>
      apply congrArg some
      apply attached.rename_agrees (live := live) _ same
      intro name member
      apply known
      change name ∈ atomVariables demand.caller ++ (termSupport demand.reduced ++ (atomVariables demand.expected ++
        (demand.live.flatMap atomVariables ++ demand.savedParent.toList.flatMap SavedParent.names)))
      rw [saved]
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append]
      tauto
  simp only [ReturnDemand.rename,caller,reduced,expected,types,parent]

theorem installed_range_return_names {Context Parent World : Type} (site : Site Context Parent)
    (before : Session World Parent) (resumed : Resumption) (original reached live : List String) (frame : Frame)
    (caller : (site.visible before).toList.flatten ⊆ live) :
    let layout := resumed.layout original reached
    let a := prepareRangeCheck site resumed layout frame before
    let name := (allocateCheck before.names layout frame).binder
    a.1.returnNames (site.visible a.2) ⊆ name :: (live ++ rangeInputNames resumed original reached frame) := by
  dsimp only
  let layout := resumed.layout original reached
  let binder := (allocateCheck before.names layout frame).binder
  intro name member
  change name ∈ (layout.checkedChild resumed.args binder).scope ++
    ((layout.checkedWord resumed.args binder).flatMap HERawRangeContinuation.ReturnAction.names ++
      (site.visible before).toList.flatten) at member
  rw [← List.append_assoc] at member
  rcases List.mem_append.mp member with saved | outer
  · have included := checked_readback_supported resumed original reached frame binder saved
    rcases List.mem_cons.mp included with privateName | previous
    · exact List.mem_cons.mpr (.inl privateName)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ previous)
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (caller outer))

#print axioms ReturnDemand.rename_agrees
#print axioms installed_range_return_names

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
