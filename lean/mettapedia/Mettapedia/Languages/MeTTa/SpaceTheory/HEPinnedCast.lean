module

public import Mettapedia.Languages.MeTTa.HE.ScopedCastSearch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HETraceExtension

/-! Normalize the type lookup at a fixed reached world and annotated input. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEPinnedCast

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Type.Presentation.TypeSubst (typeVars typeVarsList)
open HEWorldStepRenaming.TraceExtension (space_fixed atom_fixed frameNames frame_agrees value_agrees)
open ScopedInvocationSupport (boundedLookup)
open ScopedTypeCatalogue (queryAlphabet)
open CheckedCastChoices (Batch)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)

def fixedInputs (retained : List String) (space : Space) (frame : Frame) : List String :=
  retained ++ typeVarsList space.atoms ++ frameNames frame

def alphabet (retained scope : List String) (space : Space) (frame : Frame) (value : Entry.Value) (expected : Atom) :
    List String :=
  queryAlphabet (fixedInputs retained space frame) scope space frame.bindings value.erase expected

theorem represents (retained scope : List String) (space : Space) (p : Policy) (frame : Frame)
    (value : Entry.Value) (expected : Atom) {values : List Result}
    (source : Batch space p (scopedLookup scope space) frame value expected values) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧
      Batch space p (boundedLookup (alphabet retained scope space frame value expected) scope space)
        frame value expected (values.map (Result.rename names)) := by
  obtain ⟨names, fixed, placed⟩ := ScopedCastSearch.normalized_cast (fixedInputs retained space frame)
    scope space p frame value expected source
  have preserves {name : String} (member : name ∈ retained ∨ name ∈ typeVarsList space.atoms ∨
      name ∈ frameNames frame ∨ name ∈ scope ∨ name ∈ typeVars value.erase ∨ name ∈ typeVars expected) :
      names name = name := fixed name (by
    simp only [fixedInputs, invocationTypeScope, List.nil_append, typeVarsList, List.append_nil, List.mem_append]
    tauto)
  have sameScope : scope.map names = scope := by
    rw [show scope.map names = scope.map id from
      List.map_congr_left (fun _ used => preserves (by tauto)), List.map_id]
  have sameValue : value.rename names = value :=
    (value_agrees names (Equiv.refl String) value (fun _ used => preserves (by tauto))).trans (Entry.Value.rename_id _)
  have sameFrame := (frame_agrees names (Equiv.refl String) frame
    (fun _ used => preserves (by tauto))).trans frame.rename_id
  have sameDemand := atom_fixed names expected (fun _ used => preserves (by tauto))
  have sameSpace := space_fixed names space (fun _ used => preserves (by tauto))
  rw [sameScope, sameValue, sameFrame, sameDemand, sameSpace] at placed
  exact ⟨names, fun _ used => preserves (.inl used), placed⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEPinnedCast
