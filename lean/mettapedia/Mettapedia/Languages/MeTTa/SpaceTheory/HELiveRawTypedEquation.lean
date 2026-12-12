module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedWrapper

@[expose] public section

/-!
# Ordinary equations under the generated HE return frame

The entered evalc supplies the saved receiver and the name supply of the
space query. Matching is still the space's ordered query followed by the
caller's consumption. The generated range frame keeps the variables of
the declared type until the range instruction has run.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (NonGroundedCallRel IsErrorRel)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads)
open HERawInvocationSyntax (Target)
open HERawFunctionFrames (Chain Cursor SharedScopes)
open HERawRangeContinuation (Args)
open ScheduledAlternatives (SourceStep EvalAgenda Offer)

variable {Context World Parent : Type}

theorem enter_typed_evalc_iff (env : Environment Context World) (site : Site Context Parent)
    (target : Target Context) (before : Session World Parent) (call : Call) (entered : EnteredEvalc Context World Parent) :
    enterEvalc env site .typed target before call = some entered ↔
      ∃ visible, site.visible before = some visible ∧
        enterTypedEvalc env site (target.read site.typeContext) before visible call = entered :=
  Option.map_eq_some_iff

theorem TypedRangeFrame.reached_scope (space token : GroundedValue) (before : Session World Parent)
    (visible : List String) (call : Call) :
    let range := prepareTypedRange space token before.names visible call
    (range.cursor call space before.sharedScopes.length).returnScope (range.install before).sharedScopes =
      some range.saved.scope :=
  SharedScopes.append_opens_at_length _ _

theorem TypedRangeFrame.declared_names (space token : GroundedValue) (before : TypeReadSupply.Supply)
    (visible : List String) (call : Call) {name : String} (used : name ∈ atomVariables call.range) :
    name ∈ (prepareTypedRange space token before visible call).saved.scope := by
  unfold prepareTypedRange HERawRangeContinuation.chain
  apply List.mem_append.mpr
  left
  simp [HERawRangeContinuation.enclosingNames,Value.erase,atomVariables,atomListVariables,used]

theorem TypedRangeFrame.resumes (space token : GroundedValue) (before : TypeReadSupply.Supply)
    (visible : List String) (call : Call) (value : Value) :
    let range := prepareTypedRange space token before visible call
    HERawRangeContinuation.resume range.saved value = some
      ⟨call.reduced,HERawRangeContinuation.resultSlot range.allocation.names.result value,.ofAtom call.range,space⟩ :=
  HERawRangeContinuation.resume_allocated before visible call space token value

private theorem names_of_refreshed (source kept : RawBindingScopeExit.Frame)
    (detached : RawBindingScopeExit.Detached) (refreshed : List.Forall₂ (RawBindingScopeExit.Refreshes detached) source kept) :
    RawBindingScopeExit.names kept = RawBindingScopeExit.names source := by
  induction refreshed with
  | nil => rfl
  | cons first _ ih =>
    have shape := (RawBindingScopeExit.refreshes_iff ..).mp first
    subst_vars
    simp [RawBindingScopeExit.names_cons,RawBindingScopeExit.refresh,ih]

/-- The private result frame may drop equation-local variables, but it
cannot retire a class member still mentioned by the declared type. -/
theorem TypedRangeFrame.retains_declared_name
    {space token : GroundedValue} {before : Session World Parent} {visible : List String} {call : Call}
    {frame kept : RawBindingScopeExit.Frame} {schedule : RawBindingScopeExit.Schedule} {value projected : Value}
    {name : String} (used : name ∈ atomVariables call.range)
    (bound : name ∈ RawBindingScopeExit.names frame) (unique : (RawBindingScopeExit.names frame).Nodup)
    (exits : let range := prepareTypedRange space token before.names visible call
      (range.cursor call space before.sharedScopes.length).Exits (range.install before).sharedScopes
        frame schedule value projected kept) : name ∈ RawBindingScopeExit.names kept := by
  let range := prepareTypedRange space token before.names visible call
  have saved : name ∈ range.saved.scope := TypedRangeFrame.declared_names _ _ _ _ _ used
  have cursor : (range.cursor call space before.sharedScopes.length).atRoot = false := rfl
  have reached :
      (range.cursor call space before.sharedScopes.length).returnScope (range.install before).sharedScopes =
        some range.saved.scope := TypedRangeFrame.reached_scope space token before visible call
  change (range.cursor call space before.sharedScopes.length).Exits (range.install before).sharedScopes
    frame schedule value projected kept at exits
  simp only [HERawFunctionFrames.Cursor.Exits,cursor,Bool.false_eq_true,ite_false,reached] at exits
  cases exits with
  | returnToParent complete _ retired refreshed =>
    rw [names_of_refreshed _ _ _ refreshed,retired.surviving_members unique]
    refine ⟨bound,fun removed => ?_⟩
    have invisible := (List.mem_filter.mp (complete.1.mem_iff.mp removed)).2
    change (!range.saved.scope.contains name) = true at invisible
    have seen : range.saved.scope.contains name = true := by simpa using saved
    rw [seen] at invisible
    cases invisible

variable [DecidableEq Parent]

/-- A completed ordinary call uses the actual ordered space reply.
Exhaustion and a suspended query are separated before any range work. -/
theorem completed_entered_equation_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {receiver : Receiver} {targetSpace : Target Context} {before reached : Session World Parent} {reports : List Answer}
    (clean : receiver.mayInvoke call.reduced) (ordinary : NonGroundedCallRel env.dispatch call.input.erase)
    (queries : HERawInvocationSyntax.refusesQuery call.input.erase = false) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.invoke site call receiver targetSpace) reports reached ↔
      ∃ entered word decision queried supplied offers later,
        enterEvalc env site receiver targetSpace before call = some entered ∧
        (let query := HERawSpaceQuery.queryTarget call entered.state.names
         let profile := env.bindingProfile entered.state entered.lookup
         env.equations entered.state.ambient entered.lookup profile bounds query = some (word,queried) ∧
         HERawSpaceQuery.receiveAfter profile bounds call query word queried = some (decision,supplied)) ∧
        PreparesEvalWord (env.diagnostics.display entered.state.ambient) entered.state.sharedScopes.length
          entered.site call entered.receiver (opened entered.site call entered.receiver decision) offers ∧
        EvalAgenda (machineInstruction env policy casts bounds)
          (installEvalScopes {entered.state with names := supplied} call entered.receiver
            (opened entered.site call entered.receiver decision))
          ((offers.filterMap Offer.work?).map ExpressionCollection.Job.ordinary).reverse later reached ∧
        reports = offers.filterMap Offer.answer? ++ later := by
  constructor
  · intro complete
    cases complete with
    | direct step rest =>
      obtain ⟨entered,decision,supplied,installed,read,prepared,rfl⟩ :=
        (ordinary_query_step_iff clean ordinary queries).mp step
      obtain ⟨word,queried,space,consumed⟩ := (HERawSpaceQuery.dispatchFrom_exact ..).mp read
      exact ⟨entered,word,decision,queried,supplied,_,_,installed,⟨space,consumed⟩,prepared,rest,rfl⟩
    | delimited opened _ _ => cases opened
  · rintro ⟨entered,word,decision,queried,supplied,offers,later,installed,⟨space,consumed⟩,prepared,rest,rfl⟩
    have query : env.readEquation entered.state entered.lookup bounds call = some (decision,supplied) :=
      (HERawSpaceQuery.dispatchFrom_exact ..).mpr ⟨word,queried,space,consumed⟩
    exact .direct ((ordinary_query_step_iff clean ordinary queries).mpr
      ⟨entered,decision,supplied,installed,query,prepared,rfl⟩) rest

#print axioms enter_typed_evalc_iff
#print axioms TypedRangeFrame.reached_scope
#print axioms TypedRangeFrame.declared_names
#print axioms TypedRangeFrame.resumes
#print axioms TypedRangeFrame.retains_declared_name
#print axioms completed_entered_equation_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
