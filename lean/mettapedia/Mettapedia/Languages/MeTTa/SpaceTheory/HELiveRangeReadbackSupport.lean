module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReportSupport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeInstalledScope

/-!
# Names used by a reached range readback

A stopped return introduces no binder. Its readback uses only the
decoded arguments and the saved and live scopes the return reached.
Checked delivery and overflow additionally use the already allocated
check binder; neither needs a new name from a type query.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

open Mettapedia.Languages.MeTTa.HE
open HERawFunctionFrames (Chain fill)
open RawBindingReconciliation (termSupport frameSupport)
open RawBindingScopeExit (Frame)
open Spec.Eval.Entry (Value)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation (mem_shared_return)

private theorem fill_support (binder : String) (value template : Value) {live : List String}
    (input : termSupport value ⊆ live) (saved : termSupport template ⊆ live) :
    termSupport (fill binder value template) ⊆ live := by
  apply RawBindingReadout.materialize_support _ template _ saved
  intro key slot found
  obtain ⟨before,after,walked,_⟩ := List.lookup_eq_some_iff.mp found
  have pair : (key,slot) ∈ ([(binder, .assigned value)] : RawBindingReadout.Graph) := by rw [walked]; simp
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp pair)
  exact input

private theorem decoded_names {template : Value} {resumed : Resumption}
    (decoded : decodeResumption template = some resumed) :
    resumed.returned :: resumed.args.scope ⊆ termSupport template := by
  unfold decodeResumption at decoded
  split at decoded
  · split at decoded
    · obtain rfl := Option.some.inj decoded
      intro name member
      simp only [Args.scope,termSupport,Value.erase,atomVariables,atomListVariables,List.map_cons,List.map_nil,
        List.nil_append,List.append_nil,List.mem_cons,List.mem_append] at member ⊢
      tauto
    · cases decoded
  · cases decoded

theorem resume_names_supported {saved : Chain} {value : Value} {resumed : Resumption} {live : List String}
    (decoded : resumeResumption saved value = some resumed) (input : termSupport value ⊆ live)
    (template : termSupport saved.template ⊆ live) :
    resumed.returned :: resumed.args.scope ⊆ live := by
  intro name member
  exact fill_support saved.binder value saved.template input template (decoded_names decoded member)

theorem Args.received_supported (args : Args) : termSupport args.received ⊆ args.scope := by
  intro name member
  exact List.mem_append_right _ (List.mem_append_left _ member)

theorem Args.shortcut_supported {args : Args} {value : Value} (stops : args.shortcut = some value) :
    termSupport value ⊆ args.scope := by
  unfold Args.shortcut at stops
  split at stops
  · obtain rfl := Option.some.inj stops
    exact fun _ member => List.mem_append_left _ member
  · split at stops
    · obtain rfl := Option.some.inj stops
      exact args.received_supported
    · cases stops

theorem Args.overflow_supported (args : Args) :
    termSupport (HERawStackDepth.diagnostic args.mettaInstruction) ⊆ args.scope := by
  intro name member
  simp only [termSupport,HERawStackDepth.diagnostic,Args.mettaInstruction,Value.erase,List.map_cons,List.map_nil,
    atomVariables,atomListVariables,List.nil_append,List.append_nil] at member
  apply List.mem_append_right (atomVariables args.invocation.erase)
  simpa only [atomListVariables,List.append_nil] using member

theorem shortcut_readback_supported (resumed : Resumption) (original reached : List String) (frame : Frame) :
    (resumed.layout original reached).shortcutWord.flatMap ReturnAction.names ⊆ rangeInputNames resumed original reached frame := by
  intro name member
  simp only [Resumption.layout,ReturnLayout.shortcutWord,ReturnLayout.finishWord,List.flatMap_cons,List.flatMap_nil,
    ReturnAction.names,rangeInputNames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,mem_shared_return] at member ⊢
  tauto

#print axioms resume_names_supported
#print axioms Args.shortcut_supported
#print axioms Args.overflow_supported
#print axioms shortcut_readback_supported

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

open Mettapedia.Languages.MeTTa.HE
open RawBindingReconciliation (termSupport frameSupport)
open RawBindingScopeExit (Frame Schedule)
open Spec.Eval.Entry (Value)

theorem Cursor.Exits.support {cursor : Cursor} {shared : SharedScopes} {frame kept : Frame}
    {schedule : Schedule} {value projected : Value} {live : List String}
    (exited : cursor.Exits shared frame schedule value projected kept)
    (bindings : frameSupport frame ⊆ live) (input : termSupport value ⊆ live) :
    termSupport projected ⊆ live ∧ frameSupport kept ⊆ live := by
  unfold Cursor.Exits at exited
  split at exited
  · obtain ⟨rfl,rfl⟩ := exited
    exact ⟨input,bindings⟩
  · split at exited
    · exact RawBindingScopeExit.Exits.support exited bindings input
    · exact exited.elim

#print axioms Cursor.Exits.support

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames
