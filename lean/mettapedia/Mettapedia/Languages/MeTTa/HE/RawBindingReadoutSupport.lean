module

public import Mettapedia.Languages.MeTTa.HE.RawBindingSupport

/-!
# The names available to raw binding readback

Dereference and materialization can reuse names from the input and
from the reached slots, but cannot introduce new coordinates.
This holds for the actual marked traversal, including cyclic
assignments and the surface policy for unresolved variables.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReadout

open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value)
open RawBindingReconciliation (termSupport frameSupport classSupport)
open RawBindingScopeExit (Frame graph)
open RawBindingNarrowing (payloadNames)

def Slot.support : Slot → List String
  | .representative name => [name]
  | .assigned term => termSupport term

def Reply.support : Reply → List String
  | .missing | .cycle => []
  | .value term => termSupport term

def Graph.BoundedBy (bindings : Graph) (live : List String) : Prop :=
  ∀ name slot, bindings.lookup name = some slot → slot.support ⊆ live

private theorem walk_supported (position : Position) (path live : List String) (store : Request → Reply)
    (term : Value) :
    termSupport term ⊆ live →
      (∀ event ∈ (run store (walk position path term)).reads, event.2.support ⊆ live) →
      ∀ {result changed}, (run store (walk position path term)).answer = some (result,changed) →
        termSupport result ⊆ live := by
  induction term using Value.rec (motive_2 := fun children =>
    atomListVariables (children.map Value.erase) ⊆ live →
      (∀ event ∈ (run store (walkList position path children)).reads, event.2.support ⊆ live) →
      ∀ {results changed}, (run store (walkList position path children)).answer = some (results,changed) →
        atomListVariables (results.map Value.erase) ⊆ live) with
  | symbol | grounded =>
    intro input _ result _ complete
    cases Option.some.inj complete
    exact input
  | var name =>
    intro input seen result _ complete
    cases reply : store ⟨path,name⟩ with
    | missing =>
      simp only [walk, run, reply, consume, Option.some.injEq, Prod.mk.injEq] at complete
      rcases complete with ⟨rfl,_⟩
      exact input
    | cycle =>
      cases position with
      | stored => simp [walk, run, reply, consume] at complete
      | surface =>
        simp only [walk, run, reply, consume, Option.some.injEq, Prod.mk.injEq] at complete
        rcases complete with ⟨rfl,_⟩
        exact input
    | value value =>
      have observed := seen (⟨path,name⟩,.value value) (by simp only [walk, run, reply, List.mem_singleton])
      simp only [walk, run, reply, consume, Option.some.injEq, Prod.mk.injEq] at complete
      rcases complete with ⟨rfl,_⟩
      exact observed
  | expression status children ih =>
    intro input seen result _ complete
    simp only [walk, run_map] at seen complete
    obtain ⟨⟨terms,flag⟩,done,same⟩ := Option.map_eq_some_iff.mp complete
    cases same
    have childrenKnown : atomListVariables (children.map Value.erase) ⊆ live := by
      simpa only [termSupport, Value.erase, atomVariables] using input
    simpa only [termSupport, Value.erase, atomVariables] using ih childrenKnown seen done
  | nil =>
    rename_i results changed complete
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj complete)
    exact fun _ member => by cases member
  | cons first later headIH tailIH =>
    rename_i input seen results changed complete
    cases front : (run store (walk position path first)).answer with
    | none => simp [walkList, run_bind, front, run] at complete
    | some head =>
      rcases head with ⟨value,replaced⟩
      simp only [walkList, run_bind, front, run_map] at seen complete
      obtain ⟨⟨tail,flag⟩,done,same⟩ := Option.map_eq_some_iff.mp complete
      cases same
      have headNames := headIH (fun _ member => input (List.mem_append_left _ member))
        (fun event member => seen event (List.mem_append_left _ member)) front
      have tailNames := tailIH (fun _ member => input (List.mem_append_right _ member))
        (fun event member => seen event (List.mem_append_right _ member)) done
      intro name mentioned
      exact (List.mem_append.mp mentioned).elim (fun h => headNames h) (fun h => tailNames h)

theorem Resolves.support {bindings : Graph} {request : Request} {reply : Reply} {live : List String}
    (found : Resolves bindings request reply) (bound : bindings.BoundedBy live) : reply.support ⊆ live := by
  induction found with
  | repeated | missing => exact fun _ member => by cases member
  | representative _ seen =>
    simpa only [Slot.support, Reply.support, termSupport, Value.erase, atomVariables] using bound _ _ seen
  | @assigned request term store _ seen _ ih =>
    cases ran : (run store (walk .stored (request.name :: request.visited) term)).answer with
    | none => exact fun _ member => by cases member
    | some pair =>
      rcases pair with ⟨value,flag⟩
      exact walk_supported .stored (request.name :: request.visited) live store term (bound _ _ seen) ih ran

theorem materialize_support (bindings : Graph) (term : Value) {live : List String}
    (bound : bindings.BoundedBy live) (input : termSupport term ⊆ live) :
    termSupport (materialize bindings term) ⊆ live := by
  unfold materialize surface
  rw [run_map]
  cases observed : (run (resolve bindings) (walk .surface [] term)).answer with
  | none => exact input
  | some pair =>
    rcases pair with ⟨value,flag⟩
    have known := walk_supported .surface [] live (resolve bindings) term input (fun event member => by
      have answer := run_agrees _ _ event member
      rw [← answer]
      exact (resolves bindings event.1).support bound) observed
    cases flag <;> simpa [termSupport] using known

theorem frame_slots_bounded (frame : Frame) : (graph frame).BoundedBy (frameSupport frame) := by
  intro name slot received listed member
  obtain ⟨initial,later,layout,_⟩ := List.lookup_eq_some_iff.mp received
  have looks : (name,slot) ∈ graph frame := by simp [layout]
  obtain ⟨group,inside,entry⟩ := List.mem_flatMap.mp looks
  obtain ⟨_,_,same⟩ := List.mem_map.mp entry
  refine List.mem_flatMap.mpr ⟨group,inside,?_⟩
  rw [← (Prod.mk.inj same).2] at member
  cases value : group.payload with
  | none =>
    have representative : listed = group.representative :=
      List.mem_singleton.mp (by simpa only [value, Option.elim_none, Slot.support] using member)
    exact List.mem_append_right _ (List.mem_cons.mpr (.inl representative))
  | some term =>
    have payload : listed ∈ payloadNames group := by
      simpa only [value, Option.elim_some, Slot.support, payloadNames, termSupport, Function.comp_apply] using member
    exact List.mem_append_right _ (List.mem_cons_of_mem _ payload)

theorem frame_resolve_support (frame : Frame) (request : Request) :
    (resolve (graph frame) request).support ⊆ frameSupport frame :=
  (resolves (graph frame) request).support (frame_slots_bounded frame)

#print axioms Resolves.support
#print axioms materialize_support
#print axioms frame_resolve_support

end Mettapedia.Languages.MeTTa.HE.RawBindingReadout
