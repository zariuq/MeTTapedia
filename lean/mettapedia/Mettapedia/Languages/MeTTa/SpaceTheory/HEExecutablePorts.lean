module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFinitePorts
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEControlOnTransform
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries

/-!
# Executable native and context offers on the HE machine

The native authority is an explicit list service. A context provider enumerates identities,
not distinct payloads. The machine matches the offers against its reached request, and
retains the surrounding continuation. Exactness is at that request, not a claim that a
finite catalogue answers every other request in the world.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval
open Spec.Eval.Completed (Policy Result WorldEnvironment)
open RecursiveTasks.Contextual (Continuation)
open ContextualData (taskData)
open HEFocused (Focus Parent NativeRequest)
open HENativeOnTransform (Presentation atom)
open HEFinitePorts (NativeList listService)
open HEControlOnTransform (encodeFocus operations rules)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Machines (ReadsBag)
open RuleSyntax.Presentation.Schematic (readsAs_unique)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer forRequest listedRelation listed_forRequest listed_append portPoints portPoints_sound)

variable {Context World : Type}

/-- Only the representation of the native port is selected here. Other live services and
the evaluation policy remain the same. -/
def listEnvironment (env : WorldEnvironment Context World) (fetch : NativeList Context World) : WorldEnvironment Context World :=
  { env with services := listService env.services fetch }

abbrev Move (env : WorldEnvironment Context World) (p : Policy) :=
  HEFocused.Move env.arguments env.view env.services env.dispatch env.lookup p

abbrev EncodedFiring (code : Presentation Context World) {env : WorldEnvironment Context World} {p : Policy}
    (available : List (Offer (operations code env p))) (physical : Store Expr) (target : Focus Context World) : Prop :=
  ∃ next, Fires Rows.matcher (Rows.answers (portPoints available)) rules physical next ∧
    Rows.bagOf next = {encodeFocus code target}

private theorem shape : Rows.Fragment rules :=
  ⟨fun _ member => (HEControlOnTransform.ordinary_rule_shape member).1,
    fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.1,
    fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.2⟩

theorem reflects_some (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (available : List (Offer (operations code env p))) {physical result : Store Expr} {before : Focus Context World}
    (ready : physical.WellFormed) (shown : Rows.bagOf physical = {encodeFocus code before})
    (fired : Fires Rows.matcher (Rows.answers (portPoints available)) rules physical result) :
    ∃ target, Move env p before target ∧ Rows.bagOf result = {encodeFocus code target} := by
  obtain ⟨abstract, read⟩ := Rows.exists_readsBag physical ready.1
  have startShows : HEControlOnTransform.Shows code (HEFocused.restore before) abstract := by
    change ReadsBag abstract {encodeFocus code (HEFocused.focus (HEFocused.restore before))}
    rw [HEFocused.focus_restore, ← shown]
    exact read
  obtain ⟨_, step, readBack⟩ := Rows.theory_step_of_fires shape (portPoints_sound available) ready read fired
  obtain ⟨actual, sourceStep, output⟩ := HEControlOnTransform.reflect_step env p code startShows step
  have evidence : Rows.bagOf result = {encodeFocus code (HEFocused.focus actual)} :=
    readsAs_unique readBack.readsAs.1 readBack.readsAs.2 output.readsAs.2
  refine ⟨HEFocused.focus actual, ?_, evidence⟩
  simpa only [HEFocused.focus_restore] using
    HEFocused.focus_step ((HEControlOnTransform.source_step_iff env p _ _).mp sourceStep)

theorem reflects (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (available : List (Offer (operations code env p))) {physical : Store Expr} {before target : Focus Context World}
    (ready : physical.WellFormed) (shown : Rows.bagOf physical = {encodeFocus code before})
    (executed : EncodedFiring code available physical target) : Move env p before target := by
  obtain ⟨_, fired, encoded⟩ := executed
  obtain ⟨found, moved, foundEncoding⟩ := reflects_some code env p available ready shown fired
  have same : found = target := HEControlOnTransform.encodeFocus_injective code
    (Multiset.singleton_inj.mp (foundEncoding.symm.trans encoded))
  exact same ▸ moved

/-- Returning through an empty active stack needs no extra offer. The same rules either
resume the saved parent in the reached world or publish exactly one root occurrence. -/
theorem return_fires_iff (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (available : List (Offer (operations code env p))) (world : World) (scope : Context)
    (answers : List Result) (parents : List (Parent Context)) (emitted : List Result)
    {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {encodeFocus code ⟨world, scope, .returning answers, [], parents, emitted⟩})
    (target : Focus Context World) :
    EncodedFiring code available physical target ↔ HEFocused.returnNext world scope answers parents emitted = some target := by
  constructor
  · intro executed
    exact (HEFocused.return_step_iff world scope answers parents emitted target).mp
      (reflects code env p available ready shown executed)
  · intro returned
    cases parents with
    | cons parent outer =>
      change some ⟨world, parent.scope, .returning answers, parent.stack, outer, emitted⟩ = some target at returned
      obtain rfl := Option.some.inj returned
      have rule : HEControlOnTransform.resumeRule ∈ rules := by simp [rules]
      apply FinitePortQueries.realizes_listed_step available shape ready rule
      rw [shown, HEControlOnTransform.encode_return]
      exact (HEControlOnTransform.resume_rewrite_iff code (listedRelation available) world scope
        answers [] (parent :: outer) emitted _).mpr ⟨parent, outer, rfl, rfl, rfl⟩
    | nil =>
      cases answers with
      | nil => cases returned
      | cons first rest =>
        change some ⟨world, scope, .returning rest, [], [], emitted ++ [first]⟩ = some target at returned
        obtain rfl := Option.some.inj returned
        have rule : HEControlOnTransform.publishRule ∈ rules := by simp [rules]
        apply FinitePortQueries.realizes_listed_step available shape ready rule
        rw [shown, HEControlOnTransform.encode_return]
        exact (HEControlOnTransform.publish_rewrite_iff code (listedRelation available) world scope
          (first :: rest) [] [] emitted _).mpr ⟨first, rest, rfl, rfl, rfl, rfl⟩

section Native

variable (code : Presentation Context World) (env : WorldEnvironment Context World)
  (fetch : NativeList Context World) (p : Policy)

def nativeOffers (request : NativeRequest) (world : World) (scope : Context) :
    List (Offer (operations code (listEnvironment env fetch) p)) :=
  forRequest 0 (HENativeOnTransform.requestArguments code request world scope)
    (HEFinitePorts.nativeReplies code fetch scope world request.name.erase request.operation.erase request.argument.erase request.frame)
    (fun reply seen => (HEFinitePorts.native_exact code env.services fetch scope world
      request.name.erase request.operation.erase request.argument.erase request.frame reply).mp seen)

theorem native_listed (request : NativeRequest) (world : World) (scope : Context) (reply : Expr) :
    listedRelation (nativeOffers code env fetch p request world scope)
      0 (HENativeOnTransform.requestArguments code request world scope) reply ↔
      HENativeOnTransform.operations code (listEnvironment env fetch).services
        0 (HENativeOnTransform.requestArguments code request world scope) reply := by
  rw [nativeOffers]
  erw [listed_forRequest]
  simpa [listEnvironment, HENativeOnTransform.requestArguments, HENativeOnTransform.nativeExtras,
    HEFinitePorts.nativeArguments] using (HEFinitePorts.native_exact code env.services fetch scope world request.name.erase
    request.operation.erase request.argument.erase request.frame reply)

/-- Every reply of the modeled native service is reachable on the same rules, and no
other successor is introduced. An empty answer batch can still carry a changed world. -/
theorem native_fires_iff (request : NativeRequest) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) {physical : Store Expr}
    (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {encodeFocus code ⟨world, scope, .work request.task, stack, parents, emitted⟩})
    (target : Focus Context World) :
    EncodedFiring code (nativeOffers code env fetch p request world scope) physical target ↔
      Move (listEnvironment env fetch) p ⟨world, scope, .work request.task, stack, parents, emitted⟩ target := by
  constructor
  · exact reflects code (listEnvironment env fetch) p _ ready shown
  · intro moved
    obtain ⟨answers, updated, authorized, rfl⟩ :=
      (HEFocused.native_step_iff request world scope stack parents emitted target).mp moved
    have rule : HENativeOnTransform.rule ∈ rules := by simp [rules]
    apply FinitePortQueries.realizes_listed_step (nativeOffers code env fetch p request world scope) shape ready rule
    rw [shown, HEControlOnTransform.encode_native, HEControlOnTransform.encode_return]
    exact (HENativeOnTransform.native_rewrite_at code (listEnvironment env fetch).services _
      request world scope stack parents emitted _ (native_listed code env fetch p request world scope)).mpr
      ⟨answers, updated, authorized, rfl⟩

end Native

section Context

variable (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)

def enterOffers (candidates : List Context) (request : HEContextEntry.Request) : List (Offer (operations code env p)) :=
  forRequest 1 [atom (taskData request.task)] (HEFinitePorts.enterReplies code env.services p candidates request)
    (HEFinitePorts.enter_sound code env.services p candidates request)

def currentOffers (scope : Context) (request : HEContextEntry.Request) : List (Offer (operations code env p)) :=
  forRequest 2 [atom (code.context scope), atom (taskData request.task)] (HEFinitePorts.currentReplies env.services p scope request)
    (fun reply member => (HEFinitePorts.current_exact code env.services p scope request reply).mp member)

def contextOffers (candidates : List Context) (scope : Context) (request : HEContextEntry.Request) :
    List (Offer (operations code env p)) := enterOffers code env p candidates request ++ currentOffers code env p scope request

abbrev CoversChildren (candidates : List Context) (request : HEContextEntry.Request) : Prop :=
  ∀ handle task child, request.childTask p = some (handle, task) → env.services.contextPayload child = handle → child ∈ candidates

theorem enter_listed (candidates : List Context) (scope : Context) (request : HEContextEntry.Request)
    (covers : CoversChildren env p candidates request) (reply : Expr) :
    listedRelation (contextOffers code env p candidates scope request) 1 [atom (taskData request.task)] reply ↔
      HEContextOnTransform.enterRead code env.services p [atom (taskData request.task)] reply := by
  rw [contextOffers, listed_append, enterOffers, currentOffers]
  erw [listed_forRequest, listed_forRequest]
  simpa using (HEFinitePorts.enter_exact code env.services p candidates request reply covers)

theorem current_listed (candidates : List Context) (scope : Context) (request : HEContextEntry.Request) (reply : Expr) :
    listedRelation (contextOffers code env p candidates scope request) 2 [atom (code.context scope), atom (taskData request.task)] reply ↔
      HEContextOnTransform.currentRead code env.services p [atom (code.context scope), atom (taskData request.task)] reply := by
  rw [contextOffers, listed_append, enterOffers, currentOffers]
  erw [listed_forRequest, listed_forRequest]
  simpa using (HEFinitePorts.current_exact code env.services p scope request reply)

/-- At a represented context request, every identity with the requested handle must be
in the catalogue. Reading the current handle requires no such enumeration. -/
theorem context_fires_iff (candidates : List Context) (request : HEContextEntry.Request)
    (covers : CoversChildren env p candidates request) (world : World) (scope : Context)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) {physical : Store Expr}
    (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {encodeFocus code ⟨world, scope, .work request.task, stack, parents, emitted⟩})
    (target : Focus Context World) :
    EncodedFiring code (contextOffers code env p candidates scope request) physical target ↔
      Move env p ⟨world, scope, .work request.task, stack, parents, emitted⟩ target := by
  constructor
  · exact reflects code env p _ ready shown
  · intro moved
    have outcome := (HEContextEntry.step_iff request world scope stack parents emitted target).mp moved
    cases prepared : request.childTask p with
    | none =>
      simp only [HEContextEntry.Resulting, prepared] at outcome
      subst target
      have rule : HEContextOnTransform.currentRule ∈ rules := by simp [rules]
      apply FinitePortQueries.realizes_listed_step (contextOffers code env p candidates scope request) shape ready rule
      rw [shown, HEControlOnTransform.encode_scope, HEControlOnTransform.encode_return]
      exact (HEContextOnTransform.current_exact_at code env.services p _ request world scope stack parents emitted _
        (current_listed code env p candidates scope request)).mpr ⟨prepared, rfl⟩
    | some pair =>
      obtain ⟨handle, task⟩ := pair
      simp only [HEContextEntry.Resulting, prepared] at outcome
      obtain ⟨child, named, rfl⟩ := outcome
      obtain ⟨notNative, notContext⟩ := HEContextOnTransform.child_is_ordinary p prepared
      have rule : HEContextOnTransform.enterRule ∈ rules := by simp [rules]
      apply FinitePortQueries.realizes_listed_step (contextOffers code env p candidates scope request) shape ready rule
      rw [shown, HEControlOnTransform.encode_scope,
        HEControlOnTransform.encode_ordinary code task world child [] _ emitted notNative notContext]
      exact (HEContextOnTransform.enter_exact_at code env.services p _ request world scope stack parents emitted _
        (enter_listed code env p candidates scope request covers)).mpr ⟨handle, task, child, prepared, named, rfl⟩

end Context

#print axioms native_fires_iff
#print axioms context_fires_iff
#print axioms return_fires_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts
