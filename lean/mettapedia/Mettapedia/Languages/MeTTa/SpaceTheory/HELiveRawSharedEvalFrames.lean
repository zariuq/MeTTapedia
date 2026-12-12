module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

@[expose] public section

/-!
# The shared invocation is retained by every installed sibling

The frame installer may put several chains and function delimiters
above a child. It leaves the actual saved invocation below them. Ready
ordinary answers do not pass through that invocation's handler.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Spec.Eval (NativeBindingMode)
open Spec.Eval.Entry (Value)
open HERawFunctionFrames (Cursor Finish Sections)
open HERawEquationEntry (Call)
open HELiveRawReturns (Site)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open ScheduledAlternatives (Offer)

variable {Context Parent : Type}

/-- Even malformed nested wrappers keep the realized outer frame,
including its original invocation subject and shared address. -/
theorem activate_sections_keeps_outer {outside : List String} {finish : Finish}
    {demand : ReturnDemand} {parents : LocalParents} {sections : Sections}
    {entry : BodyEntry} {activation : BodyActivation}
    (installed : activateSections outside finish demand parents entry sections = some activation) :
    ∃ (newer : List Cursor) (outer : Cursor),
      activation.cursor :: activation.parents.map Prod.snd = newer ++ outer :: parents.map Prod.snd ∧
      outer.finish = finish ∧ outer.outside = outside := by
  induction sections generalizing entry activation with
  | outside chains =>
    change some ⟨entry,demand,⟨entry.subject,outside,chains,finish⟩,parents⟩ = some activation at installed
    cases installed
    exact ⟨[],_,rfl,rfl,rfl⟩
  | function chains status scope farther ih =>
    let saved := (HERawFunctionFrames.WrapperFrame.function status scope).savedAtom
    cases opened : activateSections outside finish demand parents (.pending saved) farther with
    | none =>
      simp [activateSections,saved,opened] at installed
    | some caller =>
      cases nearest : farther.savedParent finish.savedParent with
      | none => simp [activateSections,saved,opened,nearest] at installed
      | some parent =>
        dsimp only [saved] at opened
        simp only [activateSections,opened,nearest,Option.some.injEq] at installed
        subst activation
        obtain ⟨newer,outer,spine,sameFinish,sameScope⟩ := ih opened
        refine ⟨⟨entry.subject,scope,chains,.functionResult status⟩ :: newer,outer,?_,sameFinish,sameScope⟩
        simp only [List.map_cons,List.cons_append]
        exact congrArg (List.cons _) spine

theorem invocation_child_keeps_its_handler {render : Value → Option String}
    {invocation output : Value} {scope : List String} {address : Nat}
    {demand : ReturnDemand} {receiver : Receiver} {activation : BodyActivation}
    (installed : installInvocationChild render invocation scope address demand receiver output = some activation) :
    ∃ (newer : List Cursor) (outer : Cursor),
      activation.cursor :: activation.parents.map Prod.snd = newer ++ outer :: receiver.parents.map Prod.snd ∧
      outer.finish = .callResult invocation address ∧ outer.outside = scope := by
  let plan := HERawFunctionFrames.plan .throughFunctions scope output []
  change activateInstallation render scope (.callResult invocation address) demand receiver.parents plan =
    some activation at installed
  cases shape : plan.leaf with
  | pending value =>
    simp only [activateInstallation,shape] at installed
    exact activate_sections_keeps_outer installed
  | rejected kind value =>
    simp only [activateInstallation,shape,Option.bind_eq_some_iff] at installed
    obtain ⟨_,_,prepared⟩ := installed
    exact activate_sections_keeps_outer prepared

theorem preparing_eval_offer_keeps_ready_answer {render : Value → Option String} {address : Nat}
    {site : Site Context Parent} {call : Call} {receiver : Receiver}
    {source ready : Offer (Work Context Parent) Answer}
    (prepared : PreparesEvalOffer render address site call receiver source ready) :
    ready.answer? = source.answer? := by
  cases prepared with
  | plain _ => rfl
  | function selected _ _ =>
    cases source with
    | finished _ => cases selected
    | pending _ => rfl

theorem preparing_eval_word_keeps_ready_answers {render : Value → Option String} {address : Nat}
    {site : Site Context Parent} {call : Call} {receiver : Receiver}
    {source ready : List (Offer (Work Context Parent) Answer)}
    (prepared : PreparesEvalWord render address site call receiver source ready) :
    ready.filterMap Offer.answer? = source.filterMap Offer.answer? := by
  induction prepared with
  | nil => rfl
  | cons prepared _ ih =>
    simp only [List.filterMap_cons,preparing_eval_offer_keeps_ready_answer prepared,ih]

private theorem installed_leaf_is_not_an_uninstalled_offer (activation : BodyActivation) (site : Site Context Parent)
    (projected : Value) (kept : RawBindingScopeExit.Frame) :
    offeredFunction (.pending (activation.enqueue site projected kept)) = none := by
  cases entry : activation.entry <;> simp [BodyActivation.enqueue,entry,offeredFunction]

theorem prepared_eval_offer_has_no_late_function {render : Value → Option String} {address : Nat}
    {site : Site Context Parent} {call : Call} {receiver : Receiver}
    {source ready : Offer (Work Context Parent) Answer}
    (prepared : PreparesEvalOffer render address site call receiver source ready) :
    offeredFunction ready = none := by
  cases prepared with
  | plain absent => exact absent
  | function _ _ _ => exact installed_leaf_is_not_an_uninstalled_offer ..

theorem prepared_eval_word_has_no_late_function {render : Value → Option String} {address : Nat}
    {site : Site Context Parent} {call : Call} {receiver : Receiver}
    {source ready : List (Offer (Work Context Parent) Answer)}
    (prepared : PreparesEvalWord render address site call receiver source ready) :
    hasOfferedFunction ready = false := by
  induction prepared with
  | nil => rfl
  | cons one _ ih =>
    simpa only [hasOfferedFunction,List.any_cons,prepared_eval_offer_has_no_late_function one,Option.isSome_none,Bool.false_or]
      using ih

theorem queued_eval_offer_has_no_late_function {render : Value → Option String} {address : Nat}
    {site : Site Context Parent} {call : Call} {receiver : Receiver}
    {source ready : List (Offer (Work Context Parent) Answer)} {offer : Offer (Work Context Parent) Answer}
    (prepared : PreparesEvalWord render address site call receiver source ready) (queued : offer ∈ ready) :
    offeredFunction offer = none := by
  have absent := List.any_eq_false.mp (prepared_eval_word_has_no_late_function prepared) offer queued
  cases shape : offeredFunction offer with
  | none => rfl
  | some _ => simp [shape] at absent

theorem queued_equation_job_is_plain {render : Value → Option String} {address : Nat}
    {site : Site Context Parent} {call : Call} {receiver : Receiver} {demand : ReturnDemand}
    {source ready : List (Offer (Work Context Parent) Answer)} {hit : HERawSpaceQuery.Hit}
    (prepared : PreparesEvalWord render address site call receiver source ready)
    (queued : Offer.pending (.equationResult site demand hit receiver) ∈ ready) :
    ¬ functionHead hit.result := by
  intro function
  have absent := queued_eval_offer_has_no_late_function prepared queued
  simp [offeredFunction,(starts_function_exact _).mpr function] at absent

theorem queued_grounded_emission_is_plain {render : Value → Option String} {address : Nat}
    {site : Site Context Parent} {call : Call} {receiver : Receiver} {mode : NativeBindingMode}
    {source ready : List (Offer (Work Context Parent) Answer)} {emission : HERawGroundedInvocation.NativeOccurrence}
    (prepared : PreparesEvalWord render address site call receiver source ready)
    (queued : Offer.pending (.nativeOccurrence site receiver call mode .emitted emission) ∈ ready) :
    ¬ functionHead (HERawGroundedInvocation.readValue mode emission.2 emission.1) := by
  intro function
  have absent := queued_eval_offer_has_no_late_function prepared queued
  simp [offeredFunction,(starts_function_exact _).mpr function] at absent

theorem one_eval_address_is_opened {shared : HERawFunctionFrames.SharedScopes}
    {call : Call} {receiver : Receiver} {word : List (Offer (Work Context Parent) Answer)}
    (needed : hasOfferedFunction word = true) :
    (scopesAfterEval shared call receiver word)[shared.length]? = some (evalInvocationScope call receiver) ∧
      (scopesAfterEval shared call receiver word).length = shared.length + 1 := by
  rw [scopesAfterEval,ite_eq_left needed]
  exact ⟨HERawFunctionFrames.SharedScopes.append_opens_at_length _ _,by simp⟩

theorem eval_installation_keeps_older_scopes {shared : HERawFunctionFrames.SharedScopes}
    {call : Call} {receiver : Receiver} {word : List (Offer (Work Context Parent) Answer)}
    {address : Nat} (older : address < shared.length) :
    (scopesAfterEval shared call receiver word)[address]? = shared[address]? := by
  unfold scopesAfterEval
  split
  · exact List.getElem?_append_left older
  · rfl

theorem exit_through_reached_eval_scope {cursor : Cursor} {shared : HERawFunctionFrames.SharedScopes}
    {scope : List String} {frame kept : RawBindingScopeExit.Frame}
    {schedule : RawBindingScopeExit.Schedule} {value projected : Value}
    (notRoot : cursor.atRoot = false) (reached : cursor.returnScope shared = some scope)
    (exposes : RawBindingScopeExit.Exits frame scope.contains schedule value projected kept) :
    cursor.Exits shared frame schedule value projected kept := by
  simpa only [Cursor.Exits,notRoot,Bool.false_eq_true,ite_false,reached] using exposes

theorem prepared_function_offer_keeps_the_invocation_address {render : Value → Option String} {address : Nat}
    {site : Site Context Parent} {call : Call} {receiver : Receiver}
    {source ready : Offer (Work Context Parent) Answer}
    (prepared : PreparesEvalOffer render address site call receiver source ready)
    (starts : (offeredFunction source).isSome = true) :
    ∃ (activation : BodyActivation) (projected : Value) (kept : RawBindingScopeExit.Frame)
      (newer : List Cursor) (outer : Cursor),
      ready = .pending (activation.enqueue site projected kept) ∧
      activation.cursor :: activation.parents.map Prod.snd = newer ++ outer :: receiver.parents.map Prod.snd ∧
      outer.finish = .callResult call.input address ∧ outer.outside = evalInvocationScope call receiver := by
  cases prepared with
  | plain none => simp [none] at starts
  | function _ installed _ =>
    obtain ⟨newer,outer,spine,handler,scope⟩ := invocation_child_keeps_its_handler installed
    exact ⟨_,_,_,newer,outer,rfl,spine,handler,scope⟩

/-- For a typed result the invocation handler sits below the function
body and above the generated range. They are not the same frame. -/
theorem invocation_child_keeps_the_typed_range {render : Value → Option String} {call : Call}
    {range : TypedRangeFrame} {space : GroundedValue} {rangeAddress invocationAddress : Nat}
    {output : Value} {activation : BodyActivation}
    (installed :
      let receiver := range.receiver call space rangeAddress
      installInvocationChild render call.input (evalInvocationScope call receiver) invocationAddress
        (ReturnDemand.ofCall call call.range) receiver output = some activation) :
    ∃ (newer : List Cursor) (invocation : Cursor),
      activation.cursor :: activation.parents.map Prod.snd =
        newer ++ [invocation,range.cursor call space rangeAddress] ∧
      invocation.finish = .callResult call.input invocationAddress := by
  obtain ⟨newer,invocation,steps,finish,_⟩ := invocation_child_keeps_its_handler installed
  exact ⟨newer,invocation,steps,finish⟩

#print axioms activate_sections_keeps_outer
#print axioms invocation_child_keeps_its_handler
#print axioms preparing_eval_word_keeps_ready_answers
#print axioms prepared_eval_word_has_no_late_function
#print axioms queued_equation_job_is_plain
#print axioms queued_grounded_emission_is_plain
#print axioms one_eval_address_is_opened
#print axioms eval_installation_keeps_older_scopes
#print axioms prepared_function_offer_keeps_the_invocation_address
#print axioms invocation_child_keeps_the_typed_range

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
