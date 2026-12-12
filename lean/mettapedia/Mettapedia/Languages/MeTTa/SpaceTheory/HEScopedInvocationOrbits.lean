module

public import Mettapedia.Languages.MeTTa.HE.ScopedInvocationSupport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEContinuationSupport

/-!
# A finite type convention with a live HE history

Apply one fresh-name adjustment to every query in a source decision. Fix the
actual saved frame, stored type declarations, enclosing work and previous
publications, while retaining the source's own smaller freshness test.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (WorldConfiguration)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.TypeSubst (typeVars typeVarsList)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open HEWorldStepRenaming (configuration renameTrace)
open HEWorldStepRenaming.ContinuationSupport (retainedNames configuration_agrees)
open HEWorldStepRenaming.TraceExtension (frameNames frame_agrees traceNames trace_agrees atom_fixed atoms_fixed)
open CheckedInvocationSelection (Profile)
open ScopedInvocationSupport (alphabet boundedLookup invocation_represents forget_bound profile_transport)

def inputNames (space : Space) (live : List Atom) (scope : List String)
    (operator : Atom) (operands : List Atom) (expected : Atom) (frame : Frame) : List String :=
  typeVarsList space.atoms ++ typeVarsList live ++ scope ++ typeVarsList (operator :: operands) ++
    typeVars expected ++ frameNames frame

def fixedNames {Context World : Type} (publicNames : List String)
    (state : WorldConfiguration Context World) (history : Trace Result)
    (space : Space) (live : List Atom) (scope : List String) (operator : Atom) (operands : List Atom)
    (expected : Atom) (before : Frame) : List String :=
  publicNames ++ retainedNames state ++ traceNames history ++ inputNames space live scope operator operands expected before

private theorem input_fixed (names : Equiv.Perm String) (space : Space) (live : List Atom) (scope : List String)
    (operator : Atom) (operands : List Atom) (expected : Atom) (before : Frame)
    (fixed : Fixes (inputNames space live scope operator operands expected before) names) :
    Renaming.space names space = space ∧ live.map (renameTypeVars names) = live ∧
      scope.map names = scope ∧ renameTypeVars names (.expression (operator :: operands)) = .expression (operator :: operands) ∧
      renameTypeVars names operator = operator ∧ renameTypeVars names expected = expected ∧ before.rename names = before := by
  have preserves {name : String} (member : name ∈ typeVarsList space.atoms ∨ name ∈ typeVarsList live ∨
      name ∈ scope ∨ name ∈ typeVarsList (operator :: operands) ∨ name ∈ typeVars expected ∨ name ∈ frameNames before) :
      names name = name := fixed name (by simp only [inputNames, List.mem_append]; tauto)
  have keepsAtoms := atoms_fixed names space.atoms (fun _ used => preserves (.inl used))
  have keepsOperands := atoms_fixed names (operator :: operands) (fun _ used => preserves (by tauto))
  have keepsExpected := atom_fixed names expected (fun _ used => preserves (by tauto))
  refine ⟨?_, atoms_fixed names live (fun _ used => preserves (by tauto)), ?_,
    ?_, (List.cons.inj keepsOperands).1, keepsExpected, ?_⟩
  · cases space
    exact congrArg Space.mk keepsAtoms
  · rw [show scope.map names = scope.map id from
      List.map_congr_left (fun _ used => preserves (by tauto)), List.map_id]
  · simpa only [renameTypeVars] using congrArg Atom.expression keepsOperands
  · exact (frame_agrees names (Equiv.refl String) before (fun _ used => preserves (by tauto))).trans before.rename_id

/-- The finite alphabet loses no scoped type decision and adds none, modulo
one permutation fixing the input and all externally retained names. -/
theorem orbit_iff (retained : List String) (profile : Profile) (space : Space) (p : Policy)
    (live : List Atom) (scope : List String) (operator : Atom) (operands : List Atom)
    (expected : Atom) (before : Frame) (result : InvocationSelection) :
    profile.service.selection space scopedLookup p live scope
      (.expression (operator :: operands)) operator expected before result ↔
    ∃ names : Equiv.Perm String, Fixes (retained ++ inputNames space live scope operator operands expected before) names ∧
      profile.service.selection space
        (boundedLookup (alphabet (retained ++ inputNames space live scope operator operands expected before)
          space operator operands)) p live scope
        (.expression (operator :: operands)) operator expected before (result.rename names) := by
  constructor
  · intro source
    obtain ⟨names, keeps, actual⟩ := invocation_represents
      (retained ++ inputNames space live scope operator operands expected before)
      profile space p live scope operator operands expected before source
    obtain ⟨spaceEq, liveEq, scopeEq, exprEq, headEq, expectedEq, frameEq⟩ :=
      input_fixed names space live scope operator operands expected before
        (fun name used => keeps name (List.mem_append_right _ used))
    rw [spaceEq, liveEq, scopeEq, exprEq, headEq, expectedEq, frameEq] at actual
    exact ⟨names, keeps, actual⟩
  · rintro ⟨names, keeps, actual⟩
    have source := profile_transport profile names.symm (forget_bound profile actual)
    obtain ⟨spaceEq, liveEq, scopeEq, exprEq, headEq, expectedEq, frameEq⟩ :=
      input_fixed names.symm space live scope operator operands expected before (fun name used => by
        have cancel := names.symm_apply_apply name
        rwa [keeps name (List.mem_append_right _ used)] at cancel)
    simpa only [renameCastLookup_scopedLookup, InvocationSelection.rename_cancel,
      spaceEq, liveEq, scopeEq, exprEq, headEq, expectedEq, frameEq] using source

/-- At the reached input, finite lookup names cover the looked-up source
decision under one adjustment. No prior observable name or continuation is
renamed away. A type lookup's local forbidden set is unchanged. -/
theorem represents {Context World : Type} (profile : Profile) (space : Space) (p : Policy)
    (live : List Atom) (scope : List String) (operator : Atom) (operands : List Atom) (expected : Atom) (before : Frame)
    (publicNames : List String) (state : WorldConfiguration Context World) (history : Trace Result)
    {result : InvocationSelection}
    (source : profile.service.selection space scopedLookup p live scope
      (.expression (operator :: operands)) operator expected before result) :
    ∃ names : Equiv.Perm String, Fixes publicNames names ∧
      configuration names (Equiv.refl World) state = state ∧ renameTrace names history = history ∧
      profile.service.selection space
        (boundedLookup (alphabet (fixedNames publicNames state history space live scope operator operands expected before)
          space operator operands)) p live scope
        (.expression (operator :: operands)) operator expected before (result.rename names) := by
  obtain ⟨names, keeps, actual⟩ := (orbit_iff (publicNames ++ retainedNames state ++ traceNames history)
    profile space p live scope operator operands expected before result).mp source
  have preserves {name : String} (member : name ∈ publicNames ∨ name ∈ retainedNames state ∨ name ∈ traceNames history) :
      names name = name := keeps name (by simp only [List.mem_append]; tauto)
  refine ⟨names, (fun _ used => preserves (.inl used)), ?_, ?_, actual⟩
  · have same := configuration_agrees (p := names) (q := Equiv.refl String)
      (Equiv.refl World) (Equiv.refl World) state rfl (fun _ used => preserves (.inr (.inl used)))
    have identity : configuration (Equiv.refl String) (Equiv.refl World) state = state := by
      cases state
      simp [configuration]
    exact same.trans identity
  · have same := trace_agrees names (Equiv.refl String) history (fun _ used => preserves (.inr (.inr used)))
    simpa [renameTrace, List.map_id, Function.comp_def] using same

end Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits
