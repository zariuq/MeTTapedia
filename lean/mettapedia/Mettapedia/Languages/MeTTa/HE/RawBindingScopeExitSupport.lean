module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReadoutSupport

/-!
# Scope exit cannot invent a logical name

The visited order may mention names outside the frame. A selected
representative, however, must still be a member of its class. Detached
payloads and the surviving frame therefore use only names present at
entry, and refreshing through a detached binding introduces no others.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

open Spec.Eval.Entry (Value RebuildPolicy)
open RawBindingReconciliation (termSupport classSupport frameSupport)
open RawBindingNarrowing (payloadNames)
open RawBindingReadout (Slot resolve frame_resolve_support materialize_support materializes_iff)

theorem substitute_supported (policy : RebuildPolicy) (replace : String → Value) (term : Value) (live : List String)
    (known : ∀ name ∈ termSupport term, termSupport (replace name) ⊆ live) :
    termSupport (term.substitute policy replace) ⊆ live := by
  induction term using Value.rec (motive_2 := fun children =>
    (∀ name ∈ atomListVariables (children.map Value.erase), termSupport (replace name) ⊆ live) →
      atomListVariables ((children.map (Value.substitute policy replace)).map Value.erase) ⊆ live) with
  | symbol | grounded => simp [Value.substitute,termSupport,Value.erase,atomVariables]
  | var name =>
    simpa only [Value.substitute] using known name (by simp [termSupport,Value.erase,atomVariables])
  | expression status children ih =>
    have inputs : ∀ name ∈ atomListVariables (children.map Value.erase), termSupport (replace name) ⊆ live := by
      simpa only [termSupport,Value.erase,atomVariables] using known
    simpa only [Value.substitute,termSupport,Value.erase,atomVariables] using ih inputs
  | nil => simp [atomListVariables]
  | cons child rest first later =>
    rename_i supported
    intro name member
    simp only [List.map_cons,atomListVariables,List.mem_append] at member
    rcases member with head | tail
    · exact first (fun key seen => supported key (List.mem_append_left _ seen)) head
    · exact later (fun key seen => supported key (List.mem_append_right _ seen)) tail

private theorem supported_group {frame : Frame} {group : Class} {live : List String}
    (known : frameSupport frame ⊆ live) (listed : group ∈ frame) : classSupport group ⊆ live :=
  fun _ name => known (List.mem_flatMap.mpr ⟨group,listed,name⟩)

private theorem supported_variable (name : String) {live : List String} (seen : name ∈ live) :
    termSupport (.var name) ⊆ live := by
  intro key member
  have listed : key ∈ [name] := by simpa only [termSupport,Value.erase,atomVariables] using member
  obtain rfl := List.mem_singleton.mp listed
  exact seen

private theorem alias_supported (frame : Frame) (visible : Visibility) (order : List String) (name : String)
    {live : List String} (namesKnown : frameSupport frame ⊆ live) (seen : name ∈ live) :
    termSupport (liveAlias frame visible order name) ⊆ live := by
  unfold liveAlias
  split
  · cases source : frame.find? (fun group => group.members.contains name) with
    | none => exact supported_variable name seen
    | some group =>
      change termSupport (.var ((order.find? (fun candidate => group.members.contains candidate && visible candidate)).getD name)) ⊆ live
      cases chosen : order.find? (fun candidate => group.members.contains candidate && visible candidate) with
      | none => exact supported_variable name seen
      | some nearest =>
        have accepted : nearest ∈ group.members ∧ visible nearest = true := by
          simpa using List.find?_some (p := fun candidate => group.members.contains candidate && visible candidate) chosen
        have belongs := accepted.1
        have alive := supported_group namesKnown (List.mem_of_find?_eq_some source) (List.mem_append_left _ belongs)
        exact supported_variable nearest alive
  · exact supported_variable name seen

theorem Exposes.support {frame : Frame} {visible : Visibility} {order : List String} {term out : Value} {live : List String}
    (source : Exposes frame visible order term out) (frameKnown : frameSupport frame ⊆ live) (input : termSupport term ⊆ live) :
    termSupport out ⊆ live := by
  rw [← (exposes_iff frame visible order term out).mp source]
  unfold expose
  apply substitute_supported
  intro name used
  split
  · have support := frame_resolve_support frame ⟨[],name⟩
    cases found : resolve (graph frame) ⟨[],name⟩ with
    | missing | cycle => exact supported_variable name (input used)
    | value read =>
      apply substitute_supported
      intro key seen
      apply alias_supported frame visible order key frameKnown
      exact frameKnown (support (by simpa only [found,RawBindingReadout.Reply.support] using seen))
  · exact supported_variable name (input used)

def detachedSupport (detached : Detached) : List String :=
  detached.flatMap fun (name,value) => name :: termSupport value

private theorem retained_group_support (group : Class) (edit : Removal) (root : String)
    (rootKnown : root ∈ group.members ∨ root = group.representative) :
    classSupport (replaceMembers group (afterName group edit) root) ⊆ classSupport group := by
  intro name present
  change name ∈ afterName group edit ++ root :: payloadNames group at present
  change name ∈ group.members ++ group.representative :: payloadNames group
  rcases List.mem_append.mp present with kept | other
  · exact List.mem_append_left _ (List.mem_filter.mp kept).1
  · rcases List.mem_cons.mp other with atRoot | payload
    · subst name
      exact rootKnown.elim (List.mem_append_left _) (fun same => List.mem_append_right _ (List.mem_cons.mpr (.inl same)))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ payload)

private theorem detached_from_group (group : Class) (name : String) (inside : name ∈ group.members) :
    detachedSupport (detach group name).toList ⊆ classSupport group := by
  cases stored : group.payload with
  | none => simp [detach,stored,detachedSupport]
  | some term =>
    intro key seen
    simp only [detach,stored,Option.map_some,Option.toList_some,detachedSupport,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_cons] at seen
    rcases seen with rfl | inValue
    · exact List.mem_append_left _ inside
    · apply List.mem_append_right
      apply List.mem_cons_of_mem
      simpa only [payloadNames,stored,Option.elim_some,termSupport,Function.comp_apply] using inValue

private theorem frame_cons_supported {group next : Class} {rest : Frame} (known : classSupport next ⊆ classSupport group) :
    frameSupport (next :: rest) ⊆ frameSupport (group :: rest) := by
  intro name member
  exact (List.mem_append.mp member).elim (fun head => List.mem_append_left _ (known head)) (List.mem_append_right _)

theorem Removes.support {edit : Removal} {before after : Frame} {saved : Option (String × Value)}
    (source : Removes edit before after saved) :
    frameSupport after ⊆ frameSupport before ∧ detachedSupport saved.toList ⊆ frameSupport before := by
  induction source with
  | @last group rest inside _ =>
    exact ⟨fun _ member => List.mem_append_right _ member,
      fun _ member => List.mem_append_left _ (detached_from_group group edit.name inside member)⟩
  | @retained group rest _ _ _ =>
    exact ⟨frame_cons_supported (retained_group_support group edit group.representative (.inr rfl)),by simp [detachedSupport]⟩
  | @reselected group rest root _ _ _ elected =>
    have chosen : root ∈ afterName group edit := List.contains_iff_mem.mp (List.find?_some elected)
    have present : root ∈ group.members := (List.mem_filter.mp chosen).1
    exact ⟨frame_cons_supported (retained_group_support group edit root (.inl present)),by simp [detachedSupport]⟩
  | @later group rest after saved outside removed ih =>
    refine ⟨?_,fun _ member => List.mem_append_right _ (ih.2 member)⟩
    intro name member
    exact (List.mem_append.mp member).elim (List.mem_append_left _) (fun later => List.mem_append_right _ (ih.1 later))

theorem Retires.support {edits : List Removal} {before after : Frame} {detached : Detached}
    (source : Retires edits before after detached) :
    frameSupport after ⊆ frameSupport before ∧ detachedSupport detached ⊆ frameSupport before := by
  induction source with
  | nil => exact ⟨fun _ member => member,by simp [detachedSupport]⟩
  | cons removed rest ih =>
    have step := removed.support
    refine ⟨fun _ member => step.1 (ih.1 member),?_⟩
    intro name member
    simp only [detachedSupport,List.flatMap_append,List.mem_append] at member
    exact member.elim (fun first => step.2 first) (fun tail => step.1 (ih.2 tail))

private theorem detached_slots_bounded (detached : Detached) :
    (detachedGraph detached).BoundedBy (detachedSupport detached) := by
  intro key slot lookup name mentioned
  obtain ⟨before,after,layout,_⟩ := List.lookup_eq_some_iff.mp lookup
  have seen : (key,slot) ∈ detachedGraph detached := by rw [layout]; simp
  obtain ⟨⟨field,value⟩,present,same⟩ := List.mem_map.mp seen
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  exact List.mem_flatMap.mpr ⟨(field,value),present,List.mem_cons_of_mem _ mentioned⟩

theorem Refreshes.support {detached : Detached} {group after : Class} {live : List String}
    (source : Refreshes detached group after) (old : classSupport group ⊆ live)
    (captured : detachedSupport detached ⊆ live) : classSupport after ⊆ live := by
  cases source with
  | empty => exact old
  | @stored term out payload read =>
    have oldTerm : termSupport term ⊆ live := by
      intro name member
      have known : name ∈ payloadNames group := by
        simpa only [payloadNames,payload,Option.elim_some,termSupport,Function.comp_apply] using member
      exact old (List.mem_append_right _ (List.mem_cons_of_mem _ known))
    have renewed := materialize_support (detachedGraph detached) term
      (fun key slot found _ name => captured (detached_slots_bounded detached key slot found name)) oldTerm
    rw [(materializes_iff ..).mp read] at renewed
    intro name member
    change name ∈ group.members ++ group.representative :: termSupport out at member
    rcases List.mem_append.mp member with inside | rest
    · exact old (List.mem_append_left _ inside)
    · exact (List.mem_cons.mp rest).elim
        (fun same => old (List.mem_append_right _ (List.mem_cons.mpr (.inl same)))) (fun payload => renewed payload)

private theorem refreshed_frame_support {detached : Detached} {before after : Frame} {live : List String}
    (trace : List.Forall₂ (Refreshes detached) before after) (old : frameSupport before ⊆ live)
    (captured : detachedSupport detached ⊆ live) : frameSupport after ⊆ live := by
  induction trace with
  | nil => exact fun _ member => by cases member
  | cons group _ ih =>
    intro name member
    exact (List.mem_append.mp member).elim
      (fun head => group.support (fun _ found => old (List.mem_append_left _ found)) captured head)
      (fun tail => ih (fun _ found => old (List.mem_append_right _ found)) tail)

theorem Exits.support {frame kept : Frame} {visible : Visibility} {schedule : Schedule} {term out : Value} {live : List String}
    (source : Exits frame visible schedule term out kept) (frameKnown : frameSupport frame ⊆ live)
    (input : termSupport term ⊆ live) : termSupport out ⊆ live ∧ frameSupport kept ⊆ live := by
  cases source with
  | returnToParent _ exposes retires refreshes =>
    exact ⟨exposes.support frameKnown input,
      refreshed_frame_support refreshes (fun _ member => frameKnown (retires.support.1 member))
        (fun _ member => frameKnown (retires.support.2 member))⟩

#print axioms Exposes.support
#print axioms Retires.support
#print axioms Refreshes.support
#print axioms Exits.support

end Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
