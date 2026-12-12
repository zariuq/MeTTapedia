module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEBodyOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECastPresentationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEPresentationReplay

/-! A completed typed producer can be resumed with a different annotated
frame presentation. Keep needs no type scan. A cast uses the entries of
the reached view and the same finite name adjustment as atom entry. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEProducerPresentation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)
open RecursiveTasks.Contextual (Task Continuation)
open FramePresentation (Agrees)
open HEFocusPresentations (FocusAgrees Results singleton)
open HEFocused (Focus Parent Leaf)
open HENativeOnTransform (Presentation)
open HECoherentEquationReplay (nameFence)
open HECoherentTraceNames (Batches)
open HEWorldStepRenaming (renameFocus renameLeaf)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open ScopedInvocationSupport (boundedLookup)

def task (live : List Atom) (scope : List String) (caller : Option Atom) (original : Entry.Value)
    (expected : Atom) (value : Entry.Value) (frame : Frame) : Task :=
  .boundary live scope caller (.native original (some expected) .completed) value frame

variable {Context World : Type}

theorem fires (code : Presentation Context World) (env : WorldEnvironment Context World) (lookup : env.lookup = scopedLookup)
    (p : Policy) (world : World) (label : Context) (retained : List String)
    (live : List Atom) (scope : List String) (caller : Option Atom) (original value : Entry.Value) (expected : Atom)
    {before after : Frame} (same : Agrees before after)
    (oldShape : ¬CompletedNativeKeepRel value.erase expected → HEAssignmentsNonVariable before.bindings)
    (newShape : ¬CompletedNativeKeepRel value.erase expected → HEAssignmentsNonVariable after.bindings)
    {values : List Result}
    (source : NativeCompletedReturnRel (env.view world label)
      (scopedLookup (invocationTypeScope scope live original.erase expected before.bindings) (env.view world label))
      p value expected before values)
    {allowance : Nat} {catalogue : HEBodyOffers.Catalogue (env.view world label)
      (boundedLookup (HEBodyOffers.alphabetFor retained (env.view world label) (task live scope caller original expected value after)))
      p (task live scope caller original expected value after)}
    (compiled : HEBodyOffers.compile retained (env.view world label) p (task live scope caller original expected value after)
      allowance = some catalogue)
    (stack : List Continuation) (parents : List (Parent Context)) (seen : List Result) {physical : Store Expr}
    (ready : physical.WellFormed) (shown : Rows.bagOf physical = {(HEControlOnTransform.encodeFocus code
      ⟨world, label, .work (task live scope caller original expected value after), stack, parents, seen⟩)}) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧ ∃ results,
      Results (values.map (Result.rename names)) results ∧
      HEExecutablePorts.EncodedFiring code (HEBodyOffers.offers code env lookup p
        (task live scope caller original expected value after) world label catalogue) physical
        ⟨world, label, .returning results, stack, parents, seen⟩ := by
  let here := env.view world label
  let read := invocationTypeScope scope live original.erase expected after.bindings
  let bound := HEPinnedCast.alphabet retained read here after value expected
  have offer {results : List Result} (outcome : NativeCompletedReturnRel here (boundedLookup bound read here) p value expected after results) :
      HEExecutablePorts.EncodedFiring code (HEBodyOffers.offers code env lookup p
        (task live scope caller original expected value after) world label catalogue) physical
        ⟨world, label, .returning results, stack, parents, seen⟩ :=
    HEBodyOffers.fires_member code env lookup p _ world label catalogue stack parents seen ready shown
      ((catalogue.exact (.returning results, [])).mpr (.nativeCompletedTyped outcome))
  cases source with
  | keep kept =>
    refine ⟨Equiv.refl String, fun _ _ => rfl, [(value, after)], ?_, offer (.keep kept)⟩
    simpa only [List.map_cons, List.map_nil, Result.rename_id] using singleton value same
  | cast refused selected delivered =>
    obtain ⟨outcomes, nativeRun⟩ := HEBodyOffers.compiled_native_return compiled
    obtain ⟨casts, castRun⟩ := CheckedNativeReturn.cast_checked refused nativeRun
    obtain ⟨names, fixed, results, valid, agrees⟩ := HECastPresentationPort.checked retained here p
      (TypeFramePresentation.scope_support (fun _ => Iff.rfl) same.bindings live original.erase expected)
      same (oldShape refused) (newShape refused) value expected allowance ⟨_, selected, delivered⟩ castRun
    obtain ⟨_, raw, refined⟩ := (casts.exact results).mp valid
    exact ⟨names, fixed, results, agrees, offer (.cast refused raw refined)⟩

theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (world world' : World) (label : Context)
    (view : env.view world label = env.view world' label) (live : List Atom) (scope : List String)
    (caller : Option Atom) (original value : Entry.Value) (expected : Atom)
    {before after : Frame} (same : Agrees before after)
    (oldShape : ¬CompletedNativeKeepRel value.erase expected → HEAssignmentsNonVariable before.bindings)
    (newShape : ¬CompletedNativeKeepRel value.erase expected → HEAssignmentsNonVariable after.bindings)
    (stack stack' : List Continuation) (parents parents' : List (Parent Context)) (seen seen' : List Result)
    (past : Trace Result) (visible : List String) (worlds : World → World → Prop)
    (related : FocusAgrees worlds ⟨world, label, .work (task live scope caller original expected value before), stack, parents, seen⟩
      ⟨world', label, .work (task live scope caller original expected value after), stack', parents', seen'⟩)
    {earlier : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior earlier past)
    {allowance : Nat} {catalogue : HEBodyOffers.Catalogue (env.view world' label)
      (boundedLookup (HEBodyOffers.alphabetFor
        (nameFence ⟨world', label, .work (task live scope caller original expected value after), stack', parents', seen'⟩ past visible)
        (env.view world' label) (task live scope caller original expected value after))) p
      (task live scope caller original expected value after)}
    (compiled : HEBodyOffers.compile
      (nameFence ⟨world', label, .work (task live scope caller original expected value after), stack', parents', seen'⟩ past visible)
      (env.view world' label) p (task live scope caller original expected value after) allowance = some catalogue)
    {sourceNext : Focus Context World} (source : HEExecutablePorts.Move env p
      ⟨world, label, .work (task live scope caller original expected value before), stack, parents, seen⟩ sourceNext)
    {physical : Store Expr} (ready : physical.WellFormed) (shown : Rows.bagOf physical = {(HEControlOnTransform.encodeFocus code
      ⟨world', label, .work (task live scope caller original expected value after), stack', parents', seen'⟩)}) :
    let entered : Focus Context World := ⟨world', label, .work (task live scope caller original expected value after), stack', parents', seen'⟩
    ∃ names : Equiv.Perm String, Fixes (nameFence entered past visible) names ∧ Batches (names * prior) earlier past ∧
      ∃ reached, HEExecutablePorts.EncodedFiring code (HEBodyOffers.offers code env lookup p
        (task live scope caller original expected value after) world' label catalogue) physical reached ∧
        FocusAgrees worlds (renameFocus names (Equiv.refl World) sourceNext) reached := by
  obtain ⟨body, front, planned, rfl⟩ := (HEBodyEntry.step_iff env p _ rfl world label stack parents seen sourceNext).mp source
  cases planned with
  | nativeCompletedTyped result =>
    rw [view, lookup] at result
    obtain ⟨names, fixed, results, values, fired⟩ := fires code env lookup p world' label _ _ _ _ _ _ _ same
      oldShape newShape result compiled stack' parents' seen' ready shown
    obtain ⟨unchanged, history⟩ := HEPresentationReplay.keeps related fixed linked
    have stackEq : stack.map (Continuation.rename names) = stack := congrArg Focus.stack unchanged
    have parentsEq : parents.map (HEWorldStepRenaming.renameParent names) = parents := congrArg Focus.parents unchanged
    have seenEq : seen.map (Result.rename names) = seen := congrArg Focus.emitted unchanged
    refine ⟨names, fixed, history, _, fired, ?_⟩
    simpa only [renameFocus, renameLeaf, Equiv.refl_apply, List.nil_append, stackEq, parentsEq, seenEq]
      using (show FocusAgrees worlds ⟨world, label, .returning _, stack, parents, seen⟩
        ⟨world', label, .returning results, stack', parents', seen'⟩ from
          ⟨related.world, rfl, .returning values, related.stack, related.parents, related.published⟩)

end Mettapedia.Languages.MeTTa.SpaceTheory.HEProducerPresentation
