module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEntryCoordinates
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedEmissionRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedEvaluation

/-!
# Ordinary native dispatch to the generated typed return

Install the typed receiver before executing the grounded operator.
The operator may change the world. The renewed emission word is then
queued in order in that reached world, without publishing any part of
it at the producer boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HERawGroundedInvocation (ExecuteBindings NativeOccurrence PrimitiveReply Outcome installExecution reached_emission_renamed
  renameOccurrence readValue readValue_renamed)
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads)
open HERawRangeContinuation (ReturnLayout allocateCheck allocated_check_is_private prior_check_names_protected)
open HERawInvocationSyntax (Target)
open HELiveRawReturns (Session Site)
open RawBindingScopeExit (Frame)
open IndexedSpaceQuery (NameExtension)
open RawBindingReconciliation (ProfileRenaming)
open Spec.Eval (IsErrorRel)
open Spec.Eval.Entry (Value isErrorAtom_renameTypeVars)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (SourceStep EvalWork)

theorem startsFunction_renamed (p : Equiv.Perm String) (value : Value) : startsFunction (value.rename p) = startsFunction value := by
  unfold startsFunction
  rw [Value.rename_erase]
  cases value.erase with
  | symbol | var | grounded => simp
  | expression children =>
    cases children with
    | nil => simp
    | cons head tail => cases head <;> simp

private theorem emitted_word_has_no_function {Context Parent : Type} (site : Site Context Parent)
    (receiver : Receiver) (call : Call) (word : List NativeOccurrence) (notRoot : receiver.atRoot = false)
    (plain : ∀ one ∈ word, startsFunction (readValue .materialized one.2 one.1) = false) :
    hasOfferedFunction (nativeOffers site receiver call .materialized .emitted (.occurrences word)) = false := by
  simp only [hasOfferedFunction,nativeOffers,notRoot,Bool.false_and,Bool.false_eq_true,if_false,
    List.any_map,Function.comp_def,List.any_eq_false]
  intro one member
  simp [offeredFunction,plain one member]

abbrev nativePendingWord {Context Parent : Type} (site : Site Context Parent) (receiver : Receiver)
    (call : Call) (word : List NativeOccurrence) : List (ExpressionCollection.Job (Work Context Parent) Atom Answer) :=
  word.map fun one => .ordinary (.nativeOccurrence site receiver call .materialized .emitted one)

/-- A later check cannot reuse the name of any retained occurrence,
including an older sibling that the scheduler has not yet visited. -/
theorem checked_binder_avoids_native_packet {World Parent : Type} (before : Session World Parent) (after : World)
    (packet : Outcome) (layout : ReturnLayout) (frame : Frame) :
    (allocateCheck (afterGrounded before after packet).names layout frame).binder ∉ packet.support := by
  intro inPacket
  let names := (afterGrounded before after packet).names
  let chosen := (allocateCheck names layout frame).binder
  have seen : chosen ∈ names.used := (packet.mem_reserved before.names chosen).mpr (.inr inPacket)
  exact (allocated_check_is_private names layout frame).1 (prior_check_names_protected names layout frame seen)

variable {Context Parent World : Type} [DecidableEq Parent]

/-- A non-function occurrence is read in its own renewed binding frame
before it reaches the generated receiver. These two source instructions
do not alter the reached world or publish an occurrence themselves. -/
theorem native_occurrence_runs_receiver {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {receiver : Receiver} {call : Call}
    {before after : Session World Parent} {one : NativeOccurrence} {reports : List Answer}
    (plain : startsFunction (readValue .materialized one.2 one.1) = false)
    (ran : EvalWork (machineInstruction env policy casts bounds) before
      (.ordinary (receiveProduced site (ReturnDemand.ofCall call call.range) (readValue .materialized one.2 one.1) one.2 receiver))
      reports after) :
    EvalWork (machineInstruction env policy casts bounds) before
      (.ordinary (.nativeOccurrence site receiver call .materialized .emitted one)) reports after := by
  have ordinary : ¬functionHead (readValue .materialized one.2 one.1) := by
    intro starts
    have wrong := (starts_function_exact _).mpr starts
    rw [plain] at wrong
    cases wrong
  have continued := EvalWork.fire (instruction := machineInstruction env policy casts bounds)
    (ExpressionCollection.Instruction.ordinary (Instruction.emittedValue ordinary))
    (ScheduledAlternatives.EvalAgenda.singleton_iff.mpr ran)
  exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
    (ExpressionCollection.Instruction.ordinary (Instruction.nativeOccurrence (reply := one)))
    (ScheduledAlternatives.EvalAgenda.singleton_iff.mpr continued)

/-- Both source steps start at ordinary typed invocation. The callback
effects and reached profiles are explicit. The receiver allocation,
binding merge, name map and queued word are derived from the existing
judgments. Already published reports are unchanged. -/
theorem paired_typed_emission_dispatch (base : Environment Context World)
    (execute otherExecute : ExecuteBindings Context World) (policy : Policy) (bounds : Nat)
    (casts : Context → CastReads World) (site otherSite : Site Context Parent) (target otherTarget : Target Context)
    (first second : Session World Parent) (after otherAfter : World) (call : Call) (word : List NativeOccurrence)
    (p : Equiv.Perm String) (live visible : List String)
    (waiting otherWaiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer)) (past otherPast : List Answer)
    (clean : ¬IsErrorRel call.reduced.erase)
    (beforeScope : site.visible first = some visible) (otherScope : otherSite.visible second = some (visible.map p))
    (spaces : base.services.contextPayload (target.read site.typeContext) =
      base.services.contextPayload (otherTarget.read otherSite.typeContext))
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (oldScopes : second.sharedScopes = first.sharedScopes.map (List.map p)) (known : first.sharedScopes.flatten ⊆ live)
    (profiles : ∀ next names, NameExtension p (live ++ (visible ++ call.support)) next names →
      ProfileRenaming next (base.bindingProfile {first with ambient := after} (target.read site.typeContext))
        (base.bindingProfile {second with ambient := otherAfter} (otherTarget.read otherSite.typeContext)))
    (effects : ∀ next names, NameExtension p (live ++ (visible ++ call.support)) next names →
      ∀ operator arguments reply, execute (target.read site.typeContext) first.ambient operator arguments reply after →
        otherExecute (otherTarget.read otherSite.typeContext) second.ambient operator (arguments.map (Value.rename next))
          (PrimitiveReply.rename next reply) otherAfter)
    (served : let a := enterTypedEvalc base site (target.read site.typeContext) first visible call
      (installExecution base execute).groundedAt a.state a.lookup call bounds .materialized .emitted (.occurrences word) after)
    (plain : ∀ one ∈ word, startsFunction (readValue .materialized one.2 one.1) = false) :
    let a := enterTypedEvalc base site (target.read site.typeContext) first visible call
    let b := enterTypedEvalc base otherSite (otherTarget.read otherSite.typeContext) second (visible.map p) (call.rename p)
    ∃ (next : Equiv.Perm String) (names : List String),
      NameExtension p (live ++ (visible ++ call.support)) next names ∧ b.receiver = a.receiver.rename next ∧
      b.state.sharedScopes = a.state.sharedScopes.map (List.map next) ∧
      (TypedReplyEntry.atInvocation first visible call).support (base.services.contextPayload a.lookup) base.rangeReturnToken ⊆ names ∧
      a.state.sharedScopes.flatten ⊆ names ∧
      (Outcome.occurrences word).support ⊆ names ∧
      names ⊆ (afterGrounded a.state after (.occurrences word)).names.used ∧
      names.map next ⊆ (afterGrounded b.state otherAfter (.occurrences (word.map (renameOccurrence next)))).names.used ∧
      SourceStep (machineInstruction (installExecution base execute) policy casts bounds)
        ⟨first,waiting ++ [.ordinary (.invoke site call .typed target)],past⟩
        ⟨afterGrounded a.state after (.occurrences word),waiting ++ nativePendingWord a.site a.receiver call word,past⟩ ∧
      (∀ otherCasts, SourceStep (machineInstruction (installExecution base otherExecute) policy otherCasts bounds)
        ⟨second,otherWaiting ++ [.ordinary (.invoke otherSite (call.rename p) .typed otherTarget)],otherPast⟩
        ⟨afterGrounded b.state otherAfter (.occurrences (word.map (renameOccurrence next))),otherWaiting ++
          nativePendingWord b.site b.receiver (call.rename p) (word.map (renameOccurrence next)),otherPast⟩) := by
  dsimp only
  let context := target.read site.typeContext
  let otherContext := otherTarget.read otherSite.typeContext
  let a := enterTypedEvalc base site context first visible call
  let b := enterTypedEvalc base otherSite otherContext second (visible.map p) (call.rename p)
  obtain ⟨next,registered,receiver,shared,leftUsed,rightUsed⟩ :=
    enterTypedEvalc_related base site otherSite context otherContext first second p live visible call spaces
      leftNames rightNames oldScopes known
  have callStable : call.rename next = call.rename p :=
    call.rename_agrees (fun _ member => List.mem_append_right _ (List.mem_append_right _ member)) registered.agrees
  have otherServed := reached_emission_renamed base execute otherExecute next a.state b.state context otherContext
    after otherAfter call bounds (profiles next _ registered) (effects next _ registered) served
  rw [callStable] at otherServed
  have cleanRight : ¬IsErrorRel (call.rename p).reduced.erase := by
    intro bad
    apply clean
    have yes := (Spec.Type.Conformance.isErrorRel_iff_isErrorAtom _).mp bad
    simp only [Call.rename,Value.rename_erase,isErrorAtom_renameTypeVars] at yes
    exact (Spec.Type.Conformance.isErrorRel_iff_isErrorAtom _).mpr yes
  have otherPlain : ∀ one ∈ word.map (renameOccurrence next), startsFunction (readValue .materialized one.2 one.1) = false := by
    intro one member
    obtain ⟨original,issued,rfl⟩ := List.mem_map.mp member
    simpa only [renameOccurrence,readValue_renamed,startsFunction_renamed] using plain original issued
  have notRoot : a.receiver.atRoot = false := rfl
  have rightNotRoot : b.receiver.atRoot = false := rfl
  let packet := Outcome.occurrences word
  let moved := Outcome.occurrences (word.map (renameOccurrence next))
  have support : moved.support = packet.support.map next := Outcome.support_renamed next packet
  have protectedNames := typed_invocation_protected base site context first call live visible known
  refine ⟨next,_,registered.trans (NameExtension.expose next _ packet.support),receiver,shared,
    (fun _ name => List.mem_append_left _ (protectedNames.1 name)),(fun _ name => List.mem_append_left _ (protectedNames.2 name)),
    (fun _ name => List.mem_append_right _ name),?_,?_,
    generated_plain_grounded_word_step (installExecution base execute) policy casts bounds site target first visible call
      .materialized word after waiting past clean beforeScope served (emitted_word_has_no_function _ _ _ _ notRoot plain),
    fun otherCasts => generated_plain_grounded_word_step (installExecution base otherExecute) policy otherCasts bounds otherSite otherTarget second
      (visible.map p) (call.rename p) .materialized (word.map (renameOccurrence next)) otherAfter otherWaiting otherPast
      cleanRight otherScope otherServed (emitted_word_has_no_function _ _ _ _ rightNotRoot otherPlain)⟩
  · intro name member
    exact (packet.mem_reserved a.state.names name).mpr ((List.mem_append.mp member).imp (fun old => leftUsed old) id)
  · intro name member
    simp only [List.map_append,← support] at member
    exact (moved.mem_reserved b.state.names name).mpr ((List.mem_append.mp member).imp (fun old => rightUsed old) id)

#print axioms startsFunction_renamed
#print axioms native_occurrence_runs_receiver
#print axioms paired_typed_emission_dispatch
#print axioms checked_binder_avoids_native_packet

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
