module

public import Mettapedia.Languages.MeTTa.HE.ScopedInvocationSearch
public import Mettapedia.Languages.MeTTa.HE.CheckedApplicationReplay
public import Mettapedia.Languages.MeTTa.HE.EntryClassification
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusRenaming

/-!
# Executable scoped application offers

The finite checker uses the original scoped lookup restricted to one
alphabet. Every offered reply is licensed by the unrestricted input world.
Conversely, an unrestricted selection has a representative in the checked
offers, with one adjustment fixing the retained names and live request.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedApplicationPort

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open HEScopedInvocationOrbits (inputNames orbit_iff)
open ScopedInvocationSupport (alphabet boundedLookup forget_bound)
open CheckedInvocationSelection (Profile)
open HECheckedApplicationPort (selectionReply)
open HEAtomCatalogue (Catalogue CheckedReply entry resumed)
open HEAtomEntry (Request Reply Licensed)
open HEFocused (Focus Parent restore)
open HENativeOnTransform (Presentation)
open RecursiveTasks.Contextual (Continuation)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open HECoherentEquationReplay (nameFence keeps_interface postcompose_history)
open HEWorldStepRenaming (configuration renameFocus renameFocus_fixed renameLeaf)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open HECoherentTraceNames (Batches)

def invocationAlphabet (retained : List String) (space : Space) (p : Policy) (request : Request) : List String :=
  match request.read p with
  | .expression _ (head :: arguments) =>
    let operands := arguments.map Entry.Value.erase
    alphabet (retained ++ inputNames space request.live request.scope head.erase operands request.expected request.frame)
      space head.erase operands
  | _ => retained

def compileOnWith (batches : CheckedInvocationSelection.TypeBatches) (names : List String) (profile : Profile)
    (space : Space) (p : Policy)
    (request : Request) (allowance : Nat) :
    Option (Catalogue profile.service space p request (boundedLookup names)) :=
  HECheckedApplicationPort.compileWith profile space p request (fun head operands =>
    ScopedInvocationSearch.selectWith batches names profile space p request.live request.scope head operands
      request.expected request.frame allowance)

abbrev compileOn := compileOnWith .singleton

def compile (retained : List String) (profile : Profile) (space : Space) (p : Policy)
    (request : Request) (allowance : Nat) :
    Option (Catalogue profile.service space p request (boundedLookup (invocationAlphabet retained space p request))) :=
  compileOn (invocationAlphabet retained space p request) profile space p request allowance

def compileExact (retained : List String) (profile : Profile) (space : Space) (p : Policy)
    (request : Request) (allowance : Nat) :
    Option (Catalogue profile.service space p request (boundedLookup (invocationAlphabet retained space p request))) :=
  compileOnWith .alternatives (invocationAlphabet retained space p request) profile space p request allowance

theorem compiled_search {names : List String} {profile : Profile} {space : Space} {p : Policy}
    {request : Request} {allowance : Nat} {catalogue : Catalogue profile.service space p request (boundedLookup names)}
    (compiled : compileOn names profile space p request allowance = some catalogue)
    {status : Entry.Status} {head : Entry.Value} {arguments : List Entry.Value}
    (read : request.read p = .expression status (head :: arguments)) :
    ∃ selected, ScopedInvocationSearch.select names profile space p request.live request.scope head.erase
      (arguments.map Entry.Value.erase) request.expected request.frame allowance = some selected := by
  simp only [compileOn, compileOnWith, HECheckedApplicationPort.compileWith] at compiled
  split at compiled
  · rename_i state token rest shape
    obtain ⟨rfl, expression⟩ := Entry.Value.expression.inj (shape.symm.trans read)
    obtain ⟨rfl, rfl⟩ := List.cons.inj expression
    split at compiled
    · split at compiled
      · split at compiled
        · obtain ⟨choice, ready, _⟩ := Option.bind_eq_some_iff.mp compiled
          exact ⟨choice, ready⟩
        · cases compiled
      · cases compiled
    · cases compiled
  · cases compiled

theorem forget_reply (profile : Profile) {names : List String} {space : Space} {p : Policy}
    {request : Request} (active : request.action p .interpret) {reply : Reply}
    (legal : Licensed profile.service space (boundedLookup names) p request reply) :
    Licensed profile.service space scopedLookup p request reply := by
  cases reply with
  | deliver => cases Entry.functional active legal.1
  | cast _ => cases Entry.functional active legal.1
  | tuple _ _ => exact legal
  | selected _ _ _ _ => exact ⟨legal.1, legal.2.1, forget_bound profile legal.2.2⟩
  | fallback _ _ _ => exact ⟨legal.1, legal.2.1, forget_bound profile legal.2.2⟩
  | failed _ _ _ => exact ⟨legal.1, legal.2.1, forget_bound profile legal.2.2⟩

theorem licensed_selection (service : ArgumentService) (space : Space) (lookup : CastLookup)
    (p : Policy) (request : Request) (head : Entry.Value) (arguments : List Entry.Value)
    (active : request.action p .interpret) (seen : request.expression p head arguments)
    (outcome : InvocationSelection)
    (selected : service.selection space lookup p request.live request.scope
      (request.read p).erase head.erase request.expected request.frame outcome) :
    Licensed service space lookup p request (selectionReply head arguments outcome) := by
  cases outcome with
  | selected _ _ => exact ⟨active, seen, selected⟩
  | exhausted _ eligible => cases eligible <;> exact ⟨active, seen, selected⟩

theorem bounded_selection (retained : List String) (profile : Profile) (space : Space) (p : Policy)
    (request : Request)
    (status : Entry.Status) (head : Entry.Value) (arguments : List Entry.Value)
    (read : request.read p = .expression status (head :: arguments)) {outcome : InvocationSelection}
    (source : profile.service.selection space scopedLookup p request.live request.scope
      (request.read p).erase head.erase request.expected request.frame outcome) :
    ∃ names : Equiv.Perm String,
      Fixes (retained ++ inputNames space request.live request.scope head.erase (arguments.map Entry.Value.erase)
        request.expected request.frame) names ∧
      profile.service.selection space (boundedLookup (invocationAlphabet retained space p request)) p
        request.live request.scope (request.read p).erase head.erase request.expected request.frame (outcome.rename names) := by
  let operands := arguments.map Entry.Value.erase
  have input := (orbit_iff retained profile space p request.live request.scope head.erase operands
    request.expected request.frame outcome).mp (by
      simpa only [read, Entry.Value.erase, List.map_cons] using source)
  obtain ⟨names, fixed, bounded⟩ := input
  exact ⟨names, fixed, by simpa only [invocationAlphabet, read, Entry.Value.erase, List.map_cons] using bounded⟩

inductive Selection where
  | tuple
  | invocation (readDepth : Nat) (choice : CheckedApplicationReplay.InvocationChoice)

variable {Context World : Type}

protected def selectRead (env : WorldEnvironment Context World) (profile : Profile)
    (role : env.arguments = profile.service) (lookup : env.lookup = scopedLookup) (world : World) (label : Context)
    (p : Policy) (request : Request) (retained : List String) (allowance : Nat)
    (active : request.action p .interpret) (status : Entry.Status) (head : Entry.Value) (arguments : List Entry.Value)
    (shape : request.read p = .expression status (head :: arguments)) :
    Selection → Option (CheckedReply env world label p request)
  | .tuple =>
    if undefined : getAtomTypes (env.view world label) head.erase = [Atom.undefinedType] then
      some ⟨.tuple head arguments, active, ⟨status, shape⟩, (HECheckedApplicationPort.singleton_undefined ..).mp undefined⟩
    else none
  | .invocation readDepth recipe => do
    let space := env.view world label
    let names := invocationAlphabet retained space p request
    let operands := arguments.map Entry.Value.erase
    let scope := invocationTypeScope request.scope request.live (.expression (head.erase :: operands))
      request.expected request.frame.bindings
    let selected ← CheckedApplicationReplay.select profile space (boundedLookup names) p request.live request.scope
      head.erase operands request.expected request.frame readDepth allowance (ScopedInvocationSearch.reader names scope space) recipe
    let licensed := forget_bound profile selected.property
    have source : env.arguments.selection space env.lookup p request.live request.scope (request.read p).erase
        head.erase request.expected request.frame selected.val := by
      rw [role, lookup, shape]
      simpa only [Entry.Value.erase, List.map_cons, operands] using licensed
    return ⟨selectionReply head arguments selected.val,
      licensed_selection env.arguments space env.lookup p request head arguments active ⟨status, shape⟩ _ source⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedApplicationPort (selectRead)

def select (env : WorldEnvironment Context World) (profile : Profile)
    (role : env.arguments = profile.service) (lookup : env.lookup = scopedLookup) (world : World) (label : Context)
    (p : Policy) (request : Request) (retained : List String) (allowance : Nat)
    (proposal : Selection) : Option (CheckedReply env world label p request) :=
  let original := request.read p
  if action : (EntryClassification.classify p.reentry original.status original.erase request.expected).val = .interpret then
    let active : request.action p .interpret := (EntryClassification.classify_exact ..).mp action
    match shape : request.read p with
    | .expression status (head :: arguments) =>
      selectRead env profile role lookup world label p request retained allowance active status head arguments shape proposal
    | _ => none
  else none

private theorem select_read (env : WorldEnvironment Context World) (profile : Profile)
    (role : env.arguments = profile.service) (lookup : env.lookup = scopedLookup) (world : World) (label : Context)
    (p : Policy) (request : Request) (retained : List String) (allowance : Nat)
    (active : request.action p .interpret) (status : Entry.Status) (head : Entry.Value) (arguments : List Entry.Value)
    (shape : request.read p = .expression status (head :: arguments)) (proposal : Selection) :
    select env profile role lookup world label p request retained allowance proposal =
      selectRead env profile role lookup world label p request retained allowance active status head arguments shape proposal := by
  have action := (EntryClassification.classify_exact p.reentry (request.read p).status (request.read p).erase
    request.expected .interpret).mpr active
  simp only [select, dif_pos action]
  split
  · rename_i reached first rest known
    obtain ⟨rfl, values⟩ := Entry.Value.expression.inj (known.symm.trans shape)
    obtain ⟨rfl, rfl⟩ := List.cons.inj values
    rfl
  · rename_i different
    exact (different status head arguments shape).elim

/-- Direct tuple entry remains available independently of any selected
fallback, even when they both read the same reached expression. -/
theorem select_tuple (env : WorldEnvironment Context World) (profile : Profile)
    (role : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (world : World) (label : Context) (p : Policy) (request : Request) (retained : List String) (allowance : Nat)
    (head : Entry.Value) (arguments : List Entry.Value)
    (source : Licensed env.arguments (env.view world label) env.lookup p request (.tuple head arguments)) :
    ∃ chosen, select env profile role lookup world label p request retained allowance .tuple = some chosen ∧
      chosen.val = .tuple head arguments := by
  obtain ⟨active, ⟨status, shape⟩, typeAbsent⟩ := source
  rw [select_read env profile role lookup world label p request retained allowance active status head arguments shape]
  simp only [selectRead, dif_pos ((HECheckedApplicationPort.singleton_undefined ..).mpr typeAbsent)]
  exact ⟨_, rfl, rfl⟩

theorem select_eventually (env : WorldEnvironment Context World) (profile : Profile)
    (role : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (world : World) (label : Context) (p : Policy) (request : Request) (retained : List String)
    (active : request.action p .interpret) (status : Entry.Status) (head : Entry.Value) (arguments : List Entry.Value)
    (shape : request.read p = .expression status (head :: arguments)) {outcome : InvocationSelection}
    (source : env.arguments.selection (env.view world label) env.lookup p request.live request.scope
      (request.read p).erase head.erase request.expected request.frame outcome) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧
      ∃ depth budget recipe, ∀ allowance, budget ≤ allowance → ∃ chosen,
        select env profile role lookup world label p request retained allowance (.invocation depth recipe) = some chosen ∧
        chosen.val = selectionReply head arguments (outcome.rename names) := by
  rw [role, lookup] at source
  let space := env.view world label
  obtain ⟨names, fixed, bounded⟩ := bounded_selection retained profile space p request status head arguments shape source
  let operands := arguments.map Entry.Value.erase
  let scope := invocationTypeScope request.scope request.live (.expression (head.erase :: operands))
    request.expected request.frame.bindings
  let selectedNames := invocationAlphabet retained space p request
  have ready : profile.service.selection space (boundedLookup selectedNames) p request.live request.scope
      (.expression (head.erase :: operands)) head.erase request.expected request.frame (outcome.rename names) := by
    simpa only [shape, Entry.Value.erase, List.map_cons] using bounded
  obtain ⟨recipe, readDepth, budget, accepted⟩ := CheckedApplicationReplay.select_eventually
    profile space (boundedLookup selectedNames) p request.live request.scope head.erase operands request.expected
    request.frame (ScopedInvocationSearch.reader selectedNames scope space) ready
  refine ⟨names, fun _ held => fixed _ (List.mem_append_left _ held), readDepth, budget, recipe, fun allowance enough => ?_⟩
  obtain ⟨checked, chosen, same⟩ := accepted readDepth allowance le_rfl enough
  rw [select_read env profile role lookup world label p request retained allowance active status head arguments shape]
  change CheckedApplicationReplay.select .. = some checked at chosen
  dsimp only [selectRead]
  rw [chosen]
  exact ⟨_, rfl, congrArg (selectionReply head arguments) same⟩

/-- The result of any scoped source selection has a real offered reply,
using one name choice for the whole reached batch, diagnostics included. -/
theorem represents_selection (retained : List String) (profile : Profile) (space : Space) (p : Policy)
    (request : Request)
    (catalogue : Catalogue profile.service space p request (boundedLookup (invocationAlphabet retained space p request)))
    (status : Entry.Status) (head : Entry.Value) (arguments : List Entry.Value)
    (read : request.read p = .expression status (head :: arguments)) {outcome : InvocationSelection}
    (source : profile.service.selection space scopedLookup p request.live request.scope
      (request.read p).erase head.erase request.expected request.frame outcome) :
    ∃ names : Equiv.Perm String,
      Fixes (retained ++ inputNames space request.live request.scope head.erase (arguments.map Entry.Value.erase)
        request.expected request.frame) names ∧
      selectionReply head arguments (outcome.rename names) ∈ catalogue.replies := by
  obtain ⟨names, fixed, selected⟩ := bounded_selection retained profile space p request status head arguments read source
  exact ⟨names, fixed, (catalogue.exact _).mpr
    (licensed_selection profile.service space _ p request head arguments catalogue.active ⟨status, read⟩ _ selected)⟩

/-- The directly licensed tuple case consults occurrences, not selections,
so the finite alphabet does not restrict it. -/
theorem represents_tuple {names : List String} {profile : Profile} {space : Space} {p : Policy}
    {request : Request} (catalogue : Catalogue profile.service space p request (boundedLookup names))
    {head : Entry.Value} {arguments : List Entry.Value}
    (source : Licensed profile.service space scopedLookup p request (.tuple head arguments)) :
    .tuple head arguments ∈ catalogue.replies :=
  (catalogue.exact _).mpr source

variable {Context World : Type}

protected theorem accepted (env : WorldEnvironment Context World) (profile : Profile)
    (choice : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    {world : World} {scope : Context} {names : List String} {p : Policy} {request : Request}
    (catalogue : Catalogue env.arguments (env.view world scope) p request (boundedLookup names))
    (reply : Reply) (legal : Licensed env.arguments (env.view world scope) (boundedLookup names) p request reply) :
    Licensed env.arguments (env.view world scope) env.lookup p request reply := by
  rw [lookup, choice]
  exact forget_reply profile catalogue.active (choice ▸ legal)
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedApplicationPort (accepted)

def offers (code : Presentation Context World) (env : WorldEnvironment Context World) (profile : Profile)
    (choice : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (p : Policy) (request : Request) (world : World) (scope : Context) {names : List String}
    (catalogue : Catalogue env.arguments (env.view world scope) p request (boundedLookup names)) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  catalogue.offersBy code env p request world scope (accepted env profile choice lookup catalogue)

/-- Every listed scoped reply drives the existing Transform entry rule.
The source authority is the unrestricted scoped world, not the catalogue. -/
theorem fires_member (code : Presentation Context World) (env : WorldEnvironment Context World) (profile : Profile)
    (choice : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (p : Policy) (request : Request) (world : World) (scope : Context) {names : List String}
    (catalogue : Catalogue env.arguments (env.view world scope) p request (boundedLookup names))
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEAtomOnTransform.requestAtom code request world scope stack parents emitted})
    {reply : Reply} (present : reply ∈ catalogue.replies) :
    HEExecutablePorts.EncodedFiring code (offers code env profile choice lookup p request world scope catalogue) current
      ⟨world, scope, (HEAtomEntry.continuation p request reply).1,
        (HEAtomEntry.continuation p request reply).2 ++ stack, parents, emitted⟩ := by
  obtain ⟨next, fired, output⟩ := catalogue.firesBy code env p request world scope
    (accepted env profile choice lookup catalogue) stack parents emitted ((catalogue.exact _).mp present) ready encoded
  exact ⟨next, fired, output.trans (congrArg (fun expr : Expr => ({expr} : Multiset Expr))
    (HEControlOnTransform.typed_outcome p code request reply world scope stack parents emitted))⟩

theorem rename_resumed_selection (world : World) (scope : Context) (p : Policy) (request : Request)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    (names : Equiv.Perm String)
    (kept : configuration names (Equiv.refl World) (restore (entry world scope request stack parents emitted)) =
      restore (entry world scope request stack parents emitted))
    (status : Entry.Status) (head : Entry.Value) (arguments : List Entry.Value)
    (read : request.read p = .expression status (head :: arguments)) (outcome : InvocationSelection) :
    renameFocus names (Equiv.refl World)
      (resumed world scope p request (selectionReply head arguments outcome) stack parents emitted) =
      resumed world scope p request (selectionReply head arguments (outcome.rename names)) stack parents emitted := by
  have stable := renameFocus_fixed kept
  have stackEq : stack.map (Continuation.rename names) = stack := congrArg Focus.stack stable
  have parentsEq : parents.map (HEWorldStepRenaming.renameParent names) = parents := congrArg Focus.parents stable
  have emittedEq : emitted.map (Result.rename names) = emitted := congrArg Focus.emitted stable
  have taskEq : request.task.rename names = request.task :=
    HEFocused.Leaf.work.inj (congrArg Focus.leaf stable)
  have parts : request.live.map (renameTypeVars names) = request.live ∧
      request.scope.map names = request.scope ∧ request.value.rename names = request.value ∧
      renameTypeVars names request.expected = request.expected ∧ request.frame.rename names = request.frame := by
    simpa only [Request.task, RecursiveTasks.Contextual.Task.rename, RecursiveTasks.Contextual.Task.atom.injEq] using taskEq
  obtain ⟨liveEq, scopeEq, valueEq, expectedEq, frameEq⟩ := parts
  have readEq : (request.read p).rename names = request.read p := by
    rw [Request.read, ← Frame.read_rename, valueEq, frameEq]
  have named : renameTypeVars names (request.read p).erase = (request.read p).erase := by
    rw [← Entry.Value.rename_erase, readEq]
  rw [read, Entry.Value.rename_expression] at readEq
  obtain ⟨headEq, argumentsEq⟩ := List.cons.inj (Entry.Value.expression.inj readEq).2
  cases outcome with
  | selected sig frames =>
    simp [resumed, renameFocus, renameLeaf, HEAtomEntry.continuation, selectionReply, InvocationSelection.rename,
      RecursiveTasks.Contextual.Task.rename, Continuation.rename, named,
      liveEq, scopeEq, expectedEq, headEq, argumentsEq, stackEq, parentsEq, emittedEq]
  | exhausted errors possible =>
    cases possible <;>
      simp [resumed, renameFocus, renameLeaf, HEAtomEntry.continuation, selectionReply, InvocationSelection.rename,
        RecursiveTasks.Contextual.Task.rename, Continuation.rename, named,
        liveEq, scopeEq, frameEq, expectedEq, headEq, argumentsEq,
        stackEq, parentsEq, emittedEq, ← diagnosticResults_rename]

/-- A source selection has a firing at the actual request. One fresh-name
adjustment fixes the current continuation and extends the prior naming
convention without changing any earlier published occurrence. -/
theorem realizes_selection (code : Presentation Context World) (env : WorldEnvironment Context World)
    (profile : Profile) (choice : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    (past : Trace Result) (visible : List String)
    (catalogue : Catalogue env.arguments (env.view world scope) p request
      (boundedLookup (invocationAlphabet (nameFence (entry world scope request stack parents emitted) past visible)
        (env.view world scope) p request)))
    {earlier : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior earlier past)
    (status : Entry.Status) (head : Entry.Value) (arguments : List Entry.Value)
    (read : request.read p = .expression status (head :: arguments)) {outcome : InvocationSelection}
    (source : env.arguments.selection (env.view world scope) env.lookup p request.live request.scope
      (request.read p).erase head.erase request.expected request.frame outcome)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEAtomOnTransform.requestAtom code request world scope stack parents emitted}) :
    let entered := entry world scope request stack parents emitted
    ∃ adjust : Equiv.Perm String, Fixes (nameFence entered past visible) adjust ∧
      configuration adjust (Equiv.refl World) (restore entered) = restore entered ∧
      Batches (adjust * prior) earlier past ∧
      (∃ reply ∈ catalogue.replies, resumed world scope p request reply stack parents emitted =
        renameFocus adjust (Equiv.refl World)
          (resumed world scope p request (selectionReply head arguments outcome) stack parents emitted)) ∧
      HEExecutablePorts.EncodedFiring code (offers code env profile choice lookup p request world scope catalogue) current
        (renameFocus adjust (Equiv.refl World)
          (resumed world scope p request (selectionReply head arguments outcome) stack parents emitted)) := by
  let entered := entry world scope request stack parents emitted
  let keep := nameFence entered past visible
  have chosen : profile.service.selection (env.view world scope) scopedLookup p request.live request.scope
      (request.read p).erase head.erase request.expected request.frame outcome := by
    rw [← choice, ← lookup]
    exact source
  obtain ⟨adjust, fixed, rule⟩ :=
    bounded_selection keep profile (env.view world scope) p request status head arguments read chosen
  have fixedFence : Fixes keep adjust := fun name occurs => fixed name (List.mem_append_left _ occurs)
  obtain ⟨_, keptState, keptHistory⟩ := keeps_interface entered past visible fixedFence
  have before := postcompose_history adjust prior linked
  rw [keptHistory] at before
  let selected := selectionReply head arguments (outcome.rename adjust)
  have present : selected ∈ catalogue.replies := (catalogue.exact _).mpr
    (licensed_selection env.arguments (env.view world scope) _ p request head arguments
      catalogue.active ⟨status, read⟩ _ (choice.symm ▸ rule))
  have renamed := rename_resumed_selection world scope p request stack parents emitted adjust keptState status head arguments read outcome
  refine ⟨adjust, fixedFence, keptState, before, ⟨selected, present, renamed.symm⟩, ?_⟩
  rw [renamed]
  exact fires_member code env profile choice lookup p request world scope catalogue stack parents emitted ready encoded present

/-- Any source move at the checked interpreted entry can run on the common
machine, up to an extension of the already retained name correspondence.
This includes both the direct tuple and selection-driven fallback. -/
theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World)
    (profile : Profile) (choice : env.arguments = profile.service) (lookup : env.lookup = scopedLookup)
    (p : Policy) (request : Request) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    (past : Trace Result) (visible : List String)
    (catalogue : Catalogue env.arguments (env.view world scope) p request
      (boundedLookup (invocationAlphabet (nameFence (entry world scope request stack parents emitted) past visible)
        (env.view world scope) p request)))
    {earlier : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior earlier past)
    {after : Focus Context World}
    (source : HEExecutablePorts.Move env p (entry world scope request stack parents emitted) after)
    {current : Store Expr} (ready : current.WellFormed)
    (encoded : Rows.bagOf current = {HEAtomOnTransform.requestAtom code request world scope stack parents emitted}) :
    let entered := entry world scope request stack parents emitted
    ∃ adjust : Equiv.Perm String, Fixes (nameFence entered past visible) adjust ∧
      configuration adjust (Equiv.refl World) (restore entered) = restore entered ∧
      Batches (adjust * prior) earlier past ∧
      (∃ reply ∈ catalogue.replies, resumed world scope p request reply stack parents emitted =
        renameFocus adjust (Equiv.refl World) after) ∧
      HEExecutablePorts.EncodedFiring code (offers code env profile choice lookup p request world scope catalogue)
        current (renameFocus adjust (Equiv.refl World) after) := by
  obtain ⟨reply, licensed, rfl⟩ :=
    (HEAtomEntry.step_iff env p request world scope stack parents emitted after).mp source
  cases reply with
  | deliver => cases Entry.functional catalogue.active licensed.1
  | cast _ => cases Entry.functional catalogue.active licensed.1
  | tuple head arguments =>
    let entered := entry world scope request stack parents emitted
    let keep := Equiv.refl String
    have fixed : Fixes (nameFence entered past visible) keep := fun _ _ => rfl
    obtain ⟨_, keptState, keptHistory⟩ := keeps_interface entered past visible fixed
    have before := postcompose_history keep prior linked
    rw [keptHistory] at before
    have present : Reply.tuple head arguments ∈ catalogue.replies := (catalogue.exact _).mpr licensed
    refine ⟨keep, fixed, keptState, before, ⟨.tuple head arguments, present, ?_⟩, ?_⟩
    · rw [HEWorldStepRenaming.renameFocus_refl]; rfl
    · rw [HEWorldStepRenaming.renameFocus_refl]
      exact fires_member code env profile choice lookup p request world scope catalogue stack parents emitted ready encoded present
  | selected head arguments signature frames =>
    obtain ⟨status, read⟩ := licensed.2.1
    exact realizes_selection code env profile choice lookup p request world scope stack parents emitted past visible
      catalogue linked status head arguments read (outcome := .selected signature frames) licensed.2.2 ready encoded
  | fallback head arguments errors =>
    obtain ⟨status, read⟩ := licensed.2.1
    exact realizes_selection code env profile choice lookup p request world scope stack parents emitted past visible
      catalogue linked status head arguments read (outcome := .exhausted errors true) licensed.2.2 ready encoded
  | failed head arguments errors =>
    obtain ⟨status, read⟩ := licensed.2.1
    exact realizes_selection code env profile choice lookup p request world scope stack parents emitted past visible
      catalogue linked status head arguments read (outcome := .exhausted errors false) licensed.2.2 ready encoded

end Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedApplicationPort
