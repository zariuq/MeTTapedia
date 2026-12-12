module

public import Mettapedia.Languages.MeTTa.HE.InvocationPresentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedApplicationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECastPresentationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEPresentationReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnPresentation

/-! Invoke the existing checked application catalogue across a change of
activation presentation. The argument service's ordered selection and
the independently permitted direct tuple reply remain different rules. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationPresentationPort

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Continuation)
open InvocationPresentation (Modelled Related SelectionRelated LookupPreserved)
open CheckedInvocationSelection (Profile)
open HEScopedInvocationOrbits (inputNames)
open ScopedInvocationSupport (alphabet boundedLookup)
open HEWorldStepRenaming.TraceExtension (frameNames)
open HEWorldStepRenaming (configuration renameFocus restore_renameFocus)
open HEAtomEntry (Request Reply Licensed)
open HEAtomCatalogue (Catalogue entry resumed)
open HECheckedApplicationPort (selectionReply)
open HEScopedApplicationPort (invocationAlphabet bounded_selection licensed_selection rename_resumed_selection offers fires_member)
open HECoherentEquationReplay (nameFence)
open HECoherentTraceNames (Batches)
open HENativeOnTransform (Presentation)
open HEFocused (Focus Parent restore)
open HEFocusPresentations (FocusAgrees Stacks Parents Results)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

private theorem alphabet_support (retained : List String) (space : Space) (p : Policy) (request : Request)
    {before : Frame} (same : Related before request.frame) (status : Entry.Status) (head : Entry.Value)
    (arguments : List Entry.Value) (read : request.read p = .expression status (head :: arguments)) (name : String) :
    name ∈ invocationAlphabet retained space p {request with frame := before} ↔
      name ∈ invocationAlphabet retained space p request := by
  have readOld : ({request with frame := before} : Request).read p = request.read p := same.agrees.read p request.value
  rw [invocationAlphabet, readOld, read, invocationAlphabet, read]
  let seen := arguments.map Entry.Value.erase
  let old := retained ++ inputNames space request.live request.scope head.erase seen request.expected before
  let new := retained ++ inputNames space request.live request.scope head.erase seen request.expected request.frame
  have agrees (name : String) : name ∈ old ↔ name ∈ new := by
    have held : name ∈ frameNames before ↔ name ∈ frameNames request.frame := by
      simp only [frameNames, List.mem_append, same.agrees.environment]
      exact or_congr (same.agrees.bindings.support name) Iff.rfl
    simp only [old, new, inputNames, List.mem_append, held]
  change name ∈ old ++ EquationOrbitRows.spares old _ ↔ name ∈ new ++ EquationOrbitRows.spares new _
  simp only [List.mem_append, HECastPresentationPort.spares_same agrees, agrees]

theorem represents (retained : List String) (profile : Profile) (space : Space) (p : Policy) (models : Modelled p)
    (request : Request) {before : Frame} (same : Related before request.frame) (status : Entry.Status) (head : Entry.Value)
    (arguments : List Entry.Value) (read : request.read p = .expression status (head :: arguments))
    {first : InvocationSelection}
    (source : profile.service.selection space scopedLookup p request.live request.scope
      (request.read p).erase head.erase request.expected before first) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧ ∃ second,
      profile.service.selection space (boundedLookup (invocationAlphabet retained space p request)) p request.live request.scope
        (request.read p).erase head.erase request.expected request.frame second ∧ SelectionRelated (first.rename names) second := by
  let old : Request := {request with frame := before}
  have readEq : old.read p = request.read p := same.agrees.read p request.value
  have firstView : old.read p = .expression status (head :: arguments) := readEq.trans read
  have chosen : profile.service.selection space scopedLookup p old.live old.scope
      (old.read p).erase head.erase old.expected old.frame first := by rw [readEq]; exact source
  obtain ⟨names, fixed, placed⟩ := bounded_selection retained profile space p old status head arguments firstView chosen
  let alphabet := invocationAlphabet retained space p old
  have observed : profile.service.selection space (boundedLookup alphabet) p request.live request.scope
      (request.read p).erase head.erase request.expected before (first.rename names) := by simpa only [readEq] using placed
  have queries : LookupPreserved
      (boundedLookup alphabet (invocationTypeScope request.scope request.live (request.read p).erase request.expected before.bindings) space)
      (boundedLookup (invocationAlphabet retained space p request)
        (invocationTypeScope request.scope request.live (request.read p).erase request.expected request.frame.bindings) space) := by
    intro a b live subject expected family query
    have scope := TypeFramePresentation.scope_support (first := request.scope) (second := request.scope)
      (fun _ => Iff.rfl) same.agrees.bindings
      request.live (request.read p).erase request.expected
    exact ⟨(TypeFramePresentation.scoped_lookup space scope live.agrees.bindings subject expected family).mp query.1,
      fun _ used => (alphabet_support retained space p request same status head arguments read _).mp (query.2 _ used)⟩
  obtain ⟨second, found, paired⟩ := InvocationPresentation.selection profile models same queries observed
  exact ⟨names, fun _ held => fixed _ (List.mem_append_left _ held), second, found, paired⟩

/-- For an accepted raw checker, meet the finite-model proof inside the
very same executable scan. This does not replace the raw profile by the
finite one on unchecked inputs. -/
theorem represents_checked (retained : List String) (profile : Profile) (space : Space) (p : Policy)
    (request : Request) {before : Frame} (same : Related before request.frame) (status : Entry.Status) (head : Entry.Value)
    (arguments : List Entry.Value) (read : request.read p = .expression status (head :: arguments))
    {first : InvocationSelection}
    (source : profile.service.selection space scopedLookup p request.live request.scope
      (request.read p).erase head.erase request.expected before first)
    {allowance : Nat} {catalogue : Catalogue profile.service space p request (boundedLookup (invocationAlphabet retained space p request))}
    (compiled : HEScopedApplicationPort.compile retained profile space p request allowance = some catalogue) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧ ∃ second,
      profile.service.selection space (boundedLookup (invocationAlphabet retained space p request)) p request.live request.scope
        (request.read p).erase head.erase request.expected request.frame second ∧ SelectionRelated (first.rename names) second := by
  let view := boundedLookup (invocationAlphabet retained space p request)
  let operands := arguments.map Entry.Value.erase
  let readScope := invocationTypeScope request.scope request.live (.expression (head.erase :: operands))
    request.expected request.frame.bindings
  let modelOnly := InvocationPresentation.finitePolicy p
  have source' := InvocationPresentation.selection_to_finite profile source
  obtain ⟨names, fixed, second, licensed, paired⟩ := represents retained profile space modelOnly
    (InvocationPresentation.finitePolicy_models p) request same status head arguments read source'
  obtain ⟨rawScan, ready⟩ := HEScopedApplicationPort.compiled_search compiled read
  have sameScan := CheckedInvocationSelection.select_erases profile space view p request.live request.scope
    head.erase operands request.expected request.frame allowance
    (ScopedInvocationSearch.reader (invocationAlphabet retained space p request) readScope space)
  change (ScopedInvocationSearch.select (invocationAlphabet retained space p request) profile space p request.live request.scope
    head.erase operands request.expected request.frame allowance).map Mettapedia.Algorithms.ExhaustiveSearch.Cover.values =
    (ScopedInvocationSearch.select (invocationAlphabet retained space p request) profile space modelOnly request.live request.scope
      head.erase operands request.expected request.frame allowance).map Mettapedia.Algorithms.ExhaustiveSearch.Cover.values at sameScan
  rw [ready] at sameScan
  cases modelRun : ScopedInvocationSearch.select (invocationAlphabet retained space p request) profile space modelOnly request.live request.scope
      head.erase operands request.expected request.frame allowance with
  | none => simp [modelRun] at sameScan
  | some finiteScan =>
    have equal : rawScan.values = finiteScan.values := by simpa only [modelRun, Option.map_some, Option.some.injEq] using sameScan
    have modelRead : request.read modelOnly = .expression status (head :: arguments) := read
    have sameAlphabet : invocationAlphabet retained space modelOnly request = invocationAlphabet retained space p request := rfl
    have accepted : second ∈ finiteScan.values := (finiteScan.exact _).mpr (by
      simpa only [operands, sameAlphabet, modelRead, Entry.Value.erase, List.map_cons] using licensed)
    have reflected := (rawScan.exact _).mp (equal.symm ▸ accepted)
    exact ⟨names, fixed, second, by simpa only [operands, read, Entry.Value.erase, List.map_cons] using reflected, paired⟩

variable {Context World : Type}

private theorem related_selection (p : Policy) {worlds : World → World → Prop} {world world' : World}
    (live : worlds world world') (label : Context) (request : Request) {before : Frame} (same : Related before request.frame)
    {stack stack' : List Continuation} (pending : Stacks stack stack') {parents parents' : List (Parent Context)}
    (saved : Parents Context parents parents') {seen seen' : List Result} (history : Results seen seen')
    (head : Entry.Value) (arguments : List Entry.Value) {first second : InvocationSelection} (selected : SelectionRelated first second) :
    FocusAgrees worlds (resumed world label p {request with frame := before} (selectionReply head arguments first) stack parents seen)
      (resumed world' label p request (selectionReply head arguments second) stack' parents' seen') := by
  have read : ({request with frame := before} : Request).read p = request.read p := same.agrees.read p request.value
  cases selected with
  | selected frames =>
    exact ⟨live, rfl, .work (.invocations (frames.imp (fun _ _ pair => pair.agrees))),
      .cons (by rw [read]; exact .publish _) pending, saved, history⟩
  | exhausted errors possible =>
    cases possible with
    | false => exact ⟨live, rfl, .returning (HEReturnPresentation.diagnostics_related errors same.agrees),
        .cons (by rw [read]; exact .publish _) pending, saved, history⟩
    | true => exact ⟨live, rfl, .work (.tuple same.agrees), .cons (.calls _ _ _)
        (.cons (.diagnostics same.agrees) (.cons (by rw [read]; exact .publish _) pending)), saved, history⟩

/-- One fresh-name adjustment places the whole scan in the finite
catalogue. Every prior publication and pending continuation keeps its
meaning even when a reached frame has a different constraint record. -/
theorem realizes_selection (code : Presentation Context World) (env : WorldEnvironment Context World)
    (profile : Profile) (choice : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (p : Policy) (world world' : World) (label : Context)
    (view : env.view world label = env.view world' label) (request : Request) {before : Frame} (same : Related before request.frame)
    (stack stack' : List Continuation) (parents parents' : List (Parent Context)) (seen seen' : List Result)
    (past : Trace Result) (visible : List String) (worlds : World → World → Prop)
    (related : FocusAgrees worlds (entry world label {request with frame := before} stack parents seen)
      (entry world' label request stack' parents' seen'))
    (catalogue : Catalogue env.arguments (env.view world' label) p request
      (boundedLookup (invocationAlphabet (nameFence (entry world' label request stack' parents' seen') past visible)
        (env.view world' label) p request)))
    (allowance : Nat)
    (compiled : HEScopedApplicationPort.compile (nameFence (entry world' label request stack' parents' seen') past visible)
      profile (env.view world' label) p request allowance = some (choice ▸ catalogue))
    {earlier : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior earlier past)
    (status : Entry.Status) (head : Entry.Value) (arguments : List Entry.Value)
    (read : request.read p = .expression status (head :: arguments)) {first : InvocationSelection}
    (source : env.arguments.selection (env.view world label) env.lookup p request.live request.scope
      (request.read p).erase head.erase request.expected before first)
    {physical : Store Expr} (ready : physical.WellFormed)
    (encoded : Rows.bagOf physical = {HEAtomOnTransform.requestAtom code request world' label stack' parents' seen'}) :
    let live := entry world' label request stack' parents' seen'
    ∃ adjust : Equiv.Perm String, Fixes (nameFence live past visible) adjust ∧ Batches (adjust * prior) earlier past ∧
      ∃ reached, HEExecutablePorts.EncodedFiring code (offers code env profile choice lookup p request world' label catalogue)
        physical reached ∧ FocusAgrees worlds (renameFocus adjust (Equiv.refl World)
          (resumed world label p {request with frame := before} (selectionReply head arguments first) stack parents seen)) reached := by
  have licensed : profile.service.selection (env.view world' label) scopedLookup p request.live request.scope
      (request.read p).erase head.erase request.expected before first := by rw [← view, ← choice, ← lookup]; exact source
  obtain ⟨adjust, fixed, target, selected, paired⟩ := represents_checked _ profile (env.view world' label) p request same
    status head arguments read licensed compiled
  have present := (catalogue.exact _).mpr (licensed_selection env.arguments (env.view world' label) _ p request head arguments
    catalogue.active ⟨status, read⟩ _ (choice.symm ▸ selected))
  obtain ⟨state, history⟩ := HEPresentationReplay.keeps related fixed linked
  have kept : configuration adjust (Equiv.refl World) (restore (entry world label {request with frame := before} stack parents seen)) =
      restore (entry world label {request with frame := before} stack parents seen) := by
    simpa only [restore_renameFocus] using congrArg restore state
  have oldRead : ({request with frame := before} : Request).read p = .expression status (head :: arguments) :=
    (same.agrees.read p request.value).trans read
  refine ⟨adjust, fixed, history, _, fires_member code env profile choice lookup p request world' label catalogue
    stack' parents' seen' ready encoded present, ?_⟩
  rw [rename_resumed_selection world label p {request with frame := before} stack parents seen adjust kept status head arguments oldRead]
  exact related_selection p related.world label request same related.stack related.parents related.published head arguments paired

/-- Direct tuple formation is an independent source move, even when the
same interpreted entry also licenses a selection-based fallback. -/
theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World)
    (profile : Profile) (choice : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (p : Policy) (world world' : World) (label : Context)
    (view : env.view world label = env.view world' label) (request : Request) {before : Frame} (same : Related before request.frame)
    (stack stack' : List Continuation) (parents parents' : List (Parent Context)) (seen seen' : List Result)
    (past : Trace Result) (visible : List String) (worlds : World → World → Prop)
    (related : FocusAgrees worlds (entry world label {request with frame := before} stack parents seen)
      (entry world' label request stack' parents' seen'))
    (catalogue : Catalogue env.arguments (env.view world' label) p request
      (boundedLookup (invocationAlphabet (nameFence (entry world' label request stack' parents' seen') past visible)
        (env.view world' label) p request)))
    (allowance : Nat)
    (compiled : HEScopedApplicationPort.compile (nameFence (entry world' label request stack' parents' seen') past visible)
      profile (env.view world' label) p request allowance = some (choice ▸ catalogue))
    {earlier : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior earlier past)
    {sourceNext : Focus Context World}
    (source : HEExecutablePorts.Move env p (entry world label {request with frame := before} stack parents seen) sourceNext)
    {physical : Store Expr} (ready : physical.WellFormed)
    (encoded : Rows.bagOf physical = {HEAtomOnTransform.requestAtom code request world' label stack' parents' seen'}) :
    let live := entry world' label request stack' parents' seen'
    ∃ adjust : Equiv.Perm String, Fixes (nameFence live past visible) adjust ∧ Batches (adjust * prior) earlier past ∧
      ∃ reached, HEExecutablePorts.EncodedFiring code (offers code env profile choice lookup p request world' label catalogue)
        physical reached ∧ FocusAgrees worlds (renameFocus adjust (Equiv.refl World) sourceNext) reached := by
  let old : Request := {request with frame := before}
  have oldRead : old.read p = request.read p := same.agrees.read p request.value
  have oldActive : old.action p .interpret := by
    simpa only [Request.action, oldRead] using catalogue.active
  obtain ⟨reply, licensed, rfl⟩ := (HEAtomEntry.step_iff env p old world label stack parents seen sourceNext).mp source
  cases reply with
  | deliver => cases Entry.functional oldActive licensed.1
  | cast _ => cases Entry.functional oldActive licensed.1
  | tuple head arguments =>
    obtain ⟨status, read⟩ := licensed.2.1
    have present := (catalogue.exact (.tuple head arguments)).mpr
      ⟨catalogue.active, ⟨status, oldRead.symm.trans read⟩, by rw [← view]; exact licensed.2.2⟩
    have fixed : Fixes (nameFence (entry world' label request stack' parents' seen') past visible)
        (Equiv.refl String) := fun _ _ => rfl
    obtain ⟨_, history⟩ := HEPresentationReplay.keeps related fixed linked
    refine ⟨Equiv.refl String, fixed, history, _, fires_member code env profile choice lookup p request world' label catalogue
      stack' parents' seen' ready encoded present, ?_⟩
    rw [HEWorldStepRenaming.renameFocus_refl]
    exact ⟨related.world, rfl, .work (.tuple same.agrees), .cons (.calls _ _ _)
      (.cons (by rw [oldRead]; exact .publish _) related.stack), related.parents, related.published⟩
  | selected head arguments signature frames =>
    obtain ⟨status, read⟩ := licensed.2.1
    exact realizes_selection code env profile choice lookup p world world' label view request same stack stack' parents
      parents' seen seen' past visible worlds related catalogue allowance compiled linked status head arguments
      (oldRead.symm.trans read) (first := .selected signature frames) (by simpa only [oldRead] using licensed.2.2) ready encoded
  | fallback head arguments errors =>
    obtain ⟨status, read⟩ := licensed.2.1
    exact realizes_selection code env profile choice lookup p world world' label view request same stack stack' parents
      parents' seen seen' past visible worlds related catalogue allowance compiled linked status head arguments
      (oldRead.symm.trans read) (first := .exhausted errors true) (by simpa only [oldRead] using licensed.2.2) ready encoded
  | failed head arguments errors =>
    obtain ⟨status, read⟩ := licensed.2.1
    exact realizes_selection code env profile choice lookup p world world' label view request same stack stack' parents
      parents' seen seen' past visible worlds related catalogue allowance compiled linked status head arguments
      (oldRead.symm.trans read) (first := .exhausted errors false) (by simpa only [oldRead] using licensed.2.2) ready encoded

end Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationPresentationPort
