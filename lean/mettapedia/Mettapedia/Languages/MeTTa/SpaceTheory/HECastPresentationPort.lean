module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEPinnedCast
public import Mettapedia.Languages.MeTTa.HE.CheckedCastPresentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentationSupport

/-! A checked scoped cast uses the same finite name alphabet after a
change of frame presentation. The least available suffix depends on the
excluded names, not the number or order of their stored occurrences. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECastPresentationPort

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Type.Presentation.TypeSubst (typeVarsList)
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)
open FramePresentation (Agrees)
open EquationOrbitRows (spares)
open ScopedTypeCatalogue (queryAlphabet Within)
open ScopedInvocationSupport (boundedLookup)
open HEWorldStepRenaming.TraceExtension (frameNames bindingNames)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open CheckedCastChoices (Batch)
open CheckedNativeOutcome (ResultAgreement)
open HEAtomEntry (Request Reply Licensed)
open HEAtomCatalogue (Catalogue entry)
open HEFocused (Focus Parent restore)
open HEFocusPresentations (FocusAgrees Results)
open HECheckedCastPort (lookupScope)
open HECoherentEquationReplay (nameFence keeps_interface postcompose_history)
open HECoherentTraceNames (Batches)
open HEWorldStepRenaming (configuration renameFocus renameFocus_fixed renameLeaf)
open HENativeOnTransform (Presentation)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Continuation)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

private theorem free_suffix_same {first second : List String} (name : String)
    (same : ∀ key, key ∈ first ↔ key ∈ second) (left right start : Nat)
    (found : suffixName name (freeSuffix first name left start) ∉ first)
    (found' : suffixName name (freeSuffix second name right start) ∉ second) :
    freeSuffix first name left start = freeSuffix second name right start := by
  induction left generalizing right start with
  | zero =>
    have unused : suffixName name start ∉ second := fun present => found ((same _).mpr present)
    cases right <;> simp only [freeSuffix, unused, if_false]
  | succ left ih =>
    cases right with
    | zero =>
      have unused : suffixName name start ∉ first := fun present => found' ((same _).mp present)
      simp only [freeSuffix, unused, if_false]
    | succ right =>
      by_cases used : suffixName name start ∈ first
      · have used' := (same _).mp used
        simp only [freeSuffix, used, used', if_true] at found found' ⊢
        exact ih right (start + 1) found found'
      · have free : suffixName name start ∉ second := fun present => used ((same _).mpr present)
        simp only [freeSuffix, used, free, if_false]

theorem spares_same {first second : List String} (same : ∀ name, name ∈ first ↔ name ∈ second) (count : Nat) :
    spares first count = spares second count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    simp only [spares, ← ih, instanceName]
    apply congrArg (fun picked => suffixName "fresh" picked :: spares first n)
    exact free_suffix_same _ (fun key => by simp only [List.mem_append, same]) _ _ _
      (freeSuffix_not_mem _ _ _) (freeSuffix_not_mem _ _ _)

theorem alphabet_support (retained : List String) (space : Space) {scope scope' : List String}
    (sameScope : ∀ name, name ∈ scope ↔ name ∈ scope') {before after : Frame} (same : Agrees before after)
    (original : Entry.Value) (expected : Atom) (name : String) :
    name ∈ HEPinnedCast.alphabet retained scope space before original expected ↔
      name ∈ HEPinnedCast.alphabet retained scope' space after original expected := by
  let old := HEPinnedCast.fixedInputs retained space before ++ invocationTypeScope scope [] original.erase expected before.bindings
  let new := HEPinnedCast.fixedInputs retained space after ++ invocationTypeScope scope' [] original.erase expected after.bindings
  have agrees (name : String) : name ∈ old ↔ name ∈ new := by
    have frame : name ∈ frameNames before ↔ name ∈ frameNames after := by
      simp only [frameNames, List.mem_append, same.environment]
      exact or_congr (same.bindings.support name) Iff.rfl
    simp only [old, new, HEPinnedCast.fixedInputs, List.mem_append, frame,
      TypeFramePresentation.scope_support sameScope same.bindings [] original.erase expected]
  change name ∈ old ++ spares old _ ↔ name ∈ new ++ spares new _
  simp only [List.mem_append, spares_same agrees, agrees]

/-- One finite name map and one computed output transport the original
cast across both the fresh-name choice and the changed frame record. -/
theorem checked (retained : List String) (space : Space) (p : Policy) {scope scope' : List String}
    (sameScope : ∀ name, name ∈ scope ↔ name ∈ scope') {before after : Frame} (same : Agrees before after)
    (leftShape : HEAssignmentsNonVariable before.bindings) (rightShape : HEAssignmentsNonVariable after.bindings)
    (original : Entry.Value) (expected : Atom) (allowance : Nat) {values : List Result}
    (source : Batch space p (scopedLookup scope space) before original expected values)
    {catalogue : Cover (Batch space p (boundedLookup (HEPinnedCast.alphabet retained scope' space after original expected) scope' space)
      after original expected)}
    (compiled : ScopedCastSearch.checkSingleton (HEPinnedCast.alphabet retained scope' space after original expected)
      scope' space p after original expected allowance = some catalogue) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧
      ∃ realized ∈ catalogue.values, List.Forall₂ ResultAgreement (values.map (Result.rename names)) realized := by
  obtain ⟨names, fixed, placed⟩ := HEPinnedCast.represents retained scope space p before original expected source
  refine ⟨names, fixed, ?_⟩
  exact CheckedCastPresentation.represents_checked same leftShape rightShape
    (fun _ accepted => ⟨(TypeFramePresentation.scoped_lookup space sameScope same.bindings ..).mp accepted.1,
      fun name seen => (alphabet_support retained space sameScope same original expected name).mp (accepted.2 name seen)⟩)
    _ compiled placed

variable {Context World : Type}

theorem fires (code : Presentation Context World) (env : WorldEnvironment Context World) (lookup : env.lookup = scopedLookup)
    (p : Policy) (world : World) (label : Context) (request : Request) (retained : List String)
    {before : Frame} (same : Agrees before request.frame) (oldShape : HEAssignmentsNonVariable before.bindings)
    (newShape : HEAssignmentsNonVariable request.frame.bindings) {values : List Result}
    (source : Batch (env.view world label) p
      (scopedLookup (invocationTypeScope request.scope request.live (request.read p).erase request.expected before.bindings)
        (env.view world label)) before (request.read p) request.expected values)
    {allowance : Nat} {catalogue : Catalogue env.arguments (env.view world label) p request
      (boundedLookup (HEScopedCastPort.castAlphabet retained (env.view world label) p request)) .cast}
    (compiled : HEScopedCastPort.compile retained env.arguments (env.view world label) p request allowance = some catalogue)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) {physical : Store Expr}
    (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {HEAtomOnTransform.requestAtom code request world label stack parents emitted}) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧ ∃ realized,
      Results (values.map (Result.rename names)) realized ∧
      HEExecutablePorts.EncodedFiring code (HEScopedCastPort.offers code env lookup p request world label catalogue)
        physical ⟨world, label, .returning realized, stack, parents, emitted⟩ := by
  obtain ⟨cover, prepared⟩ := HEScopedCastPort.compiled_check compiled
  obtain ⟨names, fixed, realized, inCover, results⟩ := checked retained (env.view world label) p
    (TypeFramePresentation.scope_support (fun _ => Iff.rfl) same.bindings request.live (request.read p).erase request.expected)
    same oldShape newShape (request.read p) request.expected allowance source prepared
  have present : Licensed env.arguments (env.view world label)
      (boundedLookup (HEScopedCastPort.castAlphabet retained (env.view world label) p request)) p request (.cast realized) :=
    ⟨catalogue.active, (cover.exact _).mp inCover⟩
  obtain ⟨finished, ran, after⟩ := catalogue.firesBy code env p request world label
    (fun _ legal => lookup.symm ▸ HEScopedCastPort.forget_reply catalogue.active legal) stack parents emitted present ready shown
  rw [HEControlOnTransform.typed_outcome] at after
  exact ⟨names, fixed, realized, results, finished, ran, after⟩

/-- The actual reached store fires the existing typed-entry rule. The
freshening adjustment preserves both suspended continuations and the
already public history, across distinct frame presentations. -/
theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (world world' : World) (label : Context)
    (view : env.view world label = env.view world' label) (request : Request) {before : Frame}
    (same : Agrees before request.frame) (oldShape : HEAssignmentsNonVariable before.bindings)
    (newShape : HEAssignmentsNonVariable request.frame.bindings)
    (stack stack' : List Continuation) (parents parents' : List (Parent Context)) (seen seen' : List Result)
    (past : Trace Result) (visible : List String) (worlds : World → World → Prop)
    (tracked : FocusAgrees worlds (entry world label {request with frame := before} stack parents seen)
      (entry world' label request stack' parents' seen'))
    {earlier : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior earlier past)
    {allowance : Nat} {catalogue : Catalogue env.arguments (env.view world' label) p request
      (boundedLookup (HEScopedCastPort.castAlphabet (nameFence (entry world' label request stack' parents' seen') past visible)
        (env.view world' label) p request)) .cast}
    (compiled : HEScopedCastPort.compile (nameFence (entry world' label request stack' parents' seen') past visible)
      env.arguments (env.view world' label) p request allowance = some catalogue)
    {sourceNext : Focus Context World}
    (source : HEExecutablePorts.Move env p (entry world label {request with frame := before} stack parents seen) sourceNext)
    {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {HEAtomOnTransform.requestAtom code request world' label stack' parents' seen'}) :
    let active := entry world' label request stack' parents' seen'
    ∃ adjust : Equiv.Perm String, Fixes (nameFence active past visible) adjust ∧ Batches (adjust * prior) earlier past ∧
      ∃ reached, HEExecutablePorts.EncodedFiring code (HEScopedCastPort.offers code env lookup p request world' label catalogue)
        physical reached ∧ FocusAgrees worlds (renameFocus adjust (Equiv.refl World) sourceNext) reached := by
  let previous : Request := {request with frame := before}
  have read : previous.read p = request.read p := same.read p request.value
  have cast : previous.action p .cast := by
    unfold Request.action
    rw [read]
    exact catalogue.active
  obtain ⟨reply, allowed, rfl⟩ := (HEAtomEntry.step_iff env p previous world label stack parents seen sourceNext).mp source
  cases reply with
  | deliver | tuple _ _ | selected _ _ _ _ | fallback _ _ _ | failed _ _ _ => cases Entry.functional cast allowed.1
  | cast values =>
    let retained := nameFence (entry world' label request stack' parents' seen') past visible
    have oldBatch : Batch (env.view world' label) p
        (scopedLookup (invocationTypeScope request.scope request.live (request.read p).erase request.expected before.bindings)
          (env.view world' label)) before (request.read p) request.expected values := by
      rw [← view, ← lookup, ← read]
      exact allowed.2
    obtain ⟨adjust, fixed, realized, ordered, fired⟩ := fires code env lookup p world' label request retained
      same oldShape newShape oldBatch compiled stack' parents' seen' ready shown
    have oldFence : Fixes (nameFence (entry world label previous stack parents seen) past visible) adjust := by
      intro name known
      apply fixed name
      simpa only [retained, previous, nameFence, List.mem_append, tracked.support name] using known
    obtain ⟨_, sourceFixed, oldHistory⟩ := keeps_interface (entry world label previous stack parents seen) past visible oldFence
    have sourceSame := renameFocus_fixed sourceFixed
    have sameStack : stack.map (Continuation.rename adjust) = stack := congrArg Focus.stack sourceSame
    have sameParents : parents.map (HEWorldStepRenaming.renameParent adjust) = parents := congrArg Focus.parents sourceSame
    have sameSeen : seen.map (Result.rename adjust) = seen := congrArg Focus.emitted sourceSame
    have linked' := postcompose_history adjust prior linked
    rw [oldHistory] at linked'
    refine ⟨adjust, fixed, linked', _, fired, ?_⟩
    simpa only [HEAtomEntry.continuation, List.nil_append, renameFocus, renameLeaf, Equiv.refl_apply, sameStack, sameParents, sameSeen]
      using (show FocusAgrees worlds ⟨world, label, .returning (values.map (Result.rename adjust)), stack, parents, seen⟩
        ⟨world', label, .returning realized, stack', parents', seen'⟩ from
          ⟨tracked.world, rfl, .returning ordered, tracked.stack, tracked.parents, tracked.published⟩)

end Mettapedia.Languages.MeTTa.SpaceTheory.HECastPresentationPort
