module

public import Mettapedia.Languages.MeTTa.HE.ScopedCastSearch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedCastPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEAtomCatalogue
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEPinnedCast

/-!
# Coherent scoped cast offers

Compute all bounded cast batches at the entered view. Each gives a reply
to the existing cast rule. One name adjustment, fixing the actual frame,
continuation, world view, and earlier publications, covers every scoped
cast that the checked catalogue represents.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Continuation)
open HEAtomCatalogue (Catalogue entry resumed)
open HEAtomEntry (Request Reply Licensed)
open HECheckedCastPort (lookupScope canCast canCast_exact)
open HECoherentEquationReplay (nameFence keeps_interface postcompose_history)
open HECoherentTraceNames (Batches)
open HEFocused (Focus Parent restore)
open HEWorldStepRenaming (configuration renameFocus renameFocus_fixed renameLeaf)
open HENativeOnTransform (Presentation)
open ScopedInvocationSupport (boundedLookup)
open CheckedCastChoices (Batch FamilyChoice)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

def castAlphabet (retained : List String) (space : Space) (p : Policy) (request : Request) : List String :=
  HEPinnedCast.alphabet retained (lookupScope p request) space request.frame
    (request.read p) request.expected

def compileWith (alphabet : List String) (service : ArgumentService) (space : Space) (p : Policy)
    (request : Request) (answers : Unit → Option (Cover
      (Batch space p (boundedLookup alphabet (lookupScope p request) space) request.frame (request.read p) request.expected))) :
    Option (Catalogue service space p request (boundedLookup alphabet) .cast) :=
  let original := request.read p
  if gate : canCast p.reentry original.status original.erase request.expected then do
    let ready ← answers ()
    let active : request.action p .cast := (canCast_exact ..).mp gate
    return ⟨active, ready.values.map Reply.cast, fun reply => by
      constructor
      · intro listed
        obtain ⟨values, justified, rfl⟩ := List.mem_map.mp listed
        exact ⟨active, (ready.exact _).mp justified⟩
      · intro legal
        cases reply with
        | cast values => exact List.mem_map.mpr ⟨values, (ready.exact _).mpr legal.2, rfl⟩
        | deliver | tuple _ _ | selected _ _ _ _ | fallback _ _ _ | failed _ _ _ =>
          cases Entry.functional active legal.1⟩
  else none

def compileOn (alphabet : List String) (service : ArgumentService) (space : Space) (p : Policy)
    (request : Request) (allowance : Nat) :
    Option (Catalogue service space p request (boundedLookup alphabet) .cast) :=
  compileWith alphabet service space p request (fun _ => ScopedCastSearch.checkSingleton alphabet (lookupScope p request)
    space p request.frame (request.read p) request.expected allowance)

def compile (retained : List String) (service : ArgumentService) (space : Space) (p : Policy)
    (request : Request) (allowance : Nat) :
    Option (Catalogue service space p request (boundedLookup (castAlphabet retained space p request)) .cast) :=
  compileOn (castAlphabet retained space p request) service space p request allowance

def compileExact (retained : List String) (service : ArgumentService) (space : Space) (p : Policy)
    (request : Request) (allowance : Nat) :
    Option (Catalogue service space p request (boundedLookup (castAlphabet retained space p request)) .cast) :=
  let alphabet := castAlphabet retained space p request
  compileWith alphabet service space p request (fun _ => ScopedCastSearch.check alphabet (lookupScope p request)
    space p request.frame (request.read p) request.expected allowance)

theorem compiled_check {alphabet : List String} {service : ArgumentService} {space : Space} {p : Policy}
    {request : Request} {allowance : Nat} {catalogue : Catalogue service space p request (boundedLookup alphabet) .cast}
    (accepted : compileOn alphabet service space p request allowance = some catalogue) :
    ∃ checked, ScopedCastSearch.checkSingleton alphabet (lookupScope p request) space p request.frame
      (request.read p) request.expected allowance = some checked := by
  by_cases gate : canCast p.reentry (request.read p).status (request.read p).erase request.expected = true
  · simp only [compileOn, compileWith, dif_pos gate] at accepted
    obtain ⟨checked, ready, _⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨checked, ready⟩
  · simp only [compileOn, compileWith, dif_neg gate] at accepted
    cases accepted

theorem represents (retained : List String) (space : Space) (p : Policy) (request : Request)
    {values : List Result}
    (source : Batch space p (scopedLookup (lookupScope p request) space) request.frame
      (request.read p) request.expected values) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧
      Batch space p (boundedLookup (castAlphabet retained space p request) (lookupScope p request) space)
        request.frame (request.read p) request.expected (values.map (Result.rename names)) :=
  HEPinnedCast.represents retained (lookupScope p request) space p request.frame (request.read p) request.expected source

def families (retained : List String) (space : Space) (p : Policy) (request : Request) :=
  ScopedCastSearch.reader (castAlphabet retained space p request) (lookupScope p request) space
    request.frame (request.read p) request.expected

variable {Context World : Type}

def select (env : WorldEnvironment Context World) (lookup : env.lookup = scopedLookup) (world : World) (scope : Context)
    (p : Policy) (request : Request) (retained : List String) (allowance familyIndex : Nat)
    (choice : FamilyChoice) : Option (HECheckedCastPort.Compiled env world scope p request) :=
  let original := request.read p
  let space := env.view world scope
  if gate : canCast p.reentry original.status original.erase request.expected then do
    let checked ← ScopedCastSearch.select (castAlphabet retained space p request) (lookupScope p request)
      space p request.frame original request.expected allowance familyIndex choice
    return ⟨checked.val, ⟨(canCast_exact ..).mp gate, by
      rw [lookup]
      exact ScopedCastSearch.forget_bound checked.property⟩⟩
  else none

theorem select_eventually (env : WorldEnvironment Context World) (lookup : env.lookup = scopedLookup)
    (world : World) (scope : Context) (p : Policy) (request : Request) (retained : List String)
    (earlierFuel familyIndex : Nat) (earlier later : List Atom) (actual : Atom) (after : Frame)
    (active : request.action p .cast)
    (read : (families retained (env.view world scope) p request).values[familyIndex]? = some (earlier ++ actual :: later))
    {negative : PLift (∀ tested ∈ earlier, ∀ out, ¬p.matching.Rel request.expected tested request.frame.bindings out)}
    (skipped : CheckedCastChoices.rejectPrefix p request.frame request.expected earlierFuel earlier = some negative)
    (chosen : Frame.TypeRenewRel p request.expected actual request.frame after) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ checked,
      select env lookup world scope p request retained earlierFuel familyIndex
        (.matched earlier.length allowance after.bindings) = some checked ∧
      checked.values = [castResult (request.read p) (request.read p).erase after] := by
  let space := env.view world scope
  obtain ⟨lower, finds⟩ := ScopedCastSearch.select_eventually
    (castAlphabet retained space p request) (lookupScope p request) space p request.frame after
    (request.read p) request.expected actual earlier later earlierFuel familyIndex read skipped chosen
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨selected, ready, exactBatch⟩ := finds allowance enough
  have gate := (canCast_exact p.reentry (request.read p).status (request.read p).erase request.expected).mpr active
  dsimp only [space] at ready
  simp only [select, dif_pos gate, ready, bind, Option.bind_some]
  exact ⟨_, rfl, exactBatch⟩

/-- Every licensed scoped cast, including an exhausted family, has a
checked command. The adjustment is for the whole batch and fixes the
caller-supplied names as well as the pinned type inputs. -/
theorem select_batch_eventually (env : WorldEnvironment Context World) (lookup : env.lookup = scopedLookup)
    (world : World) (scope : Context) (p : Policy) (request : Request) (retained : List String)
    {values : List Result}
    (source : Licensed env.arguments (env.view world scope) env.lookup p request (.cast values)) :
    ∃ names : Equiv.Perm String, Fixes retained names ∧
      ∃ familyIndex choice lower, ∀ allowance, lower ≤ allowance → ∃ checked,
        select env lookup world scope p request retained allowance familyIndex choice = some checked ∧
        checked.values = values.map (Result.rename names) := by
  have batch := source.2
  rw [lookup] at batch
  obtain ⟨names, fixed, represented⟩ := represents retained (env.view world scope) p request batch
  obtain ⟨index, choice, lower, ready⟩ := ScopedCastSearch.select_batch_eventually
    (castAlphabet retained (env.view world scope) p request) (lookupScope p request) (env.view world scope) p
    request.frame (request.read p) request.expected represented
  refine ⟨names, fixed, index, choice, lower, fun allowance enough => ?_⟩
  obtain ⟨selected, computed, exactBatch⟩ := ready allowance enough
  have gate := (canCast_exact p.reentry (request.read p).status (request.read p).erase request.expected).mpr source.1
  simp only [select, dif_pos gate, computed, bind, Option.bind_some]
  exact ⟨_, rfl, exactBatch⟩

theorem rename_resumed_cast (world : World) (scope : Context) (p : Policy) (request : Request)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted values : List Result)
    (names : Equiv.Perm String)
    (kept : configuration names (Equiv.refl World) (restore (entry world scope request stack parents emitted)) =
      restore (entry world scope request stack parents emitted)) :
    renameFocus names (Equiv.refl World)
      (resumed world scope p request (.cast values) stack parents emitted) =
    resumed world scope p request (.cast (values.map (Result.rename names))) stack parents emitted := by
  have focusEq := renameFocus_fixed kept
  have stackEq : stack.map (Continuation.rename names) = stack := congrArg Focus.stack focusEq
  have parentsEq : parents.map (HEWorldStepRenaming.renameParent names) = parents := congrArg Focus.parents focusEq
  have emittedEq : emitted.map (Result.rename names) = emitted := congrArg Focus.emitted focusEq
  simp [resumed, renameFocus, renameLeaf, HEAtomEntry.continuation, stackEq, parentsEq, emittedEq]

theorem forget_reply {alphabet : List String} {service : ArgumentService} {space : Space}
    {p : Policy} {request : Request} (active : request.action p .cast) {reply : Reply}
    (legal : Licensed service space (boundedLookup alphabet) p request reply) :
    Licensed service space scopedLookup p request reply := by
  cases reply with
  | cast values => exact ⟨legal.1, ScopedCastSearch.forget_bound legal.2⟩
  | deliver | tuple _ _ | selected _ _ _ _ | fallback _ _ _ | failed _ _ _ =>
    cases Entry.functional active legal.1

theorem accepted (env : WorldEnvironment Context World) (lookup : env.lookup = scopedLookup)
    {world : World} {scope : Context} {alphabet : List String} {p : Policy} {request : Request}
    (catalogue : Catalogue env.arguments (env.view world scope) p request (boundedLookup alphabet) .cast)
    (reply : Reply) (legal : Licensed env.arguments (env.view world scope) (boundedLookup alphabet) p request reply) :
    Licensed env.arguments (env.view world scope) env.lookup p request reply :=
  lookup.symm ▸ forget_reply catalogue.active legal

def offers (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (request : Request) (world : World) (scope : Context)
    {alphabet : List String} (catalogue : Catalogue env.arguments (env.view world scope) p request (boundedLookup alphabet) .cast) :
    List (Offer (HEControlOnTransform.operations code env p)) :=
  catalogue.offersBy code env p request world scope (accepted env lookup catalogue)

theorem realizes_move (code : Presentation Context World) (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (p : Policy) (request : Request) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    (past : Trace Result) (visible : List String)
    (catalogue : Catalogue env.arguments (env.view world scope) p request
      (boundedLookup (castAlphabet (nameFence (entry world scope request stack parents emitted) past visible)
        (env.view world scope) p request)) .cast)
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
      HEExecutablePorts.EncodedFiring code (offers code env lookup p request world scope catalogue)
        current (renameFocus adjust (Equiv.refl World) after) := by
  obtain ⟨reply, licensed, rfl⟩ :=
    (HEAtomEntry.step_iff env p request world scope stack parents emitted after).mp source
  cases reply with
  | deliver | tuple _ _ | selected _ _ _ _ | fallback _ _ _ | failed _ _ _ =>
    cases Entry.functional catalogue.active licensed.1
  | cast values =>
    let entered := entry world scope request stack parents emitted
    let keep := nameFence entered past visible
    have sourceBatch : Batch (env.view world scope) p (scopedLookup (lookupScope p request) (env.view world scope))
        request.frame (request.read p) request.expected values := by
      rw [← lookup]
      exact licensed.2
    obtain ⟨names, fixed, represented⟩ := represents keep (env.view world scope) p request sourceBatch
    obtain ⟨_, keptState, keptHistory⟩ := keeps_interface entered past visible fixed
    have coherent := postcompose_history names prior linked
    rw [keptHistory] at coherent
    let reply := Reply.cast (values.map (Result.rename names))
    have licensed : Licensed env.arguments (env.view world scope)
        (boundedLookup (castAlphabet keep (env.view world scope) p request)) p request reply :=
      ⟨catalogue.active, represented⟩
    obtain ⟨physical, fired, shown⟩ := catalogue.firesBy code env p request world scope
      (accepted env lookup catalogue) stack parents emitted licensed ready encoded
    have reached : resumed world scope p request reply stack parents emitted =
        renameFocus names (Equiv.refl World)
          (resumed world scope p request (.cast values) stack parents emitted) := by
      exact (rename_resumed_cast world scope p request stack parents emitted values names keptState).symm
    refine ⟨names, fixed, keptState, coherent, ⟨reply, (catalogue.exact reply).mpr licensed, reached⟩, physical, fired, ?_⟩
    rw [HEControlOnTransform.typed_outcome p code request reply world scope stack parents emitted] at shown
    change Rows.bagOf physical = {HEControlOnTransform.encodeFocus code (renameFocus names (Equiv.refl World)
      (resumed world scope p request (.cast values) stack parents emitted))}
    rw [← reached]
    exact shown

end Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort
