module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultEvaluation

/-!
# Jobs carrying replies to an installed typed call

A native occurrence is materialized in its own renewed frame. An
equation hit has already been read by the equation consumer. These
are separate source jobs, even when they deliver the same symbol to
the same receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawGroundedInvocation (NativeOccurrence occurrenceSupport renameOccurrence readValue readValue_renamed readValue_supported)
open HERawSpaceQuery (Hit)
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads)
open RawBindingReconciliation (termSupport frameSupport term_rename_agrees frame_rename_agrees)
open RawBindingScopeExit (Frame renameFrame)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork EvalAgenda Offer)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies (malformed_has_function_head)

abbrev EmittedReply := NativeOccurrence ⊕ Hit

namespace EmittedReply

def value : EmittedReply → Value
  | .inl native => readValue .materialized native.2 native.1
  | .inr equation => equation.result

def frame : EmittedReply → Frame
  | .inl native => native.2
  | .inr equation => equation.frame

def support : EmittedReply → List String
  | .inl native => occurrenceSupport native
  | .inr equation => equation.support

def rename (p : Equiv.Perm String) : EmittedReply → EmittedReply
  | .inl native => .inl (renameOccurrence p native)
  | .inr equation => .inr (equation.rename p)

theorem value_renamed (item : EmittedReply) (p : Equiv.Perm String) :
    (item.rename p).value = item.value.rename p := by
  cases item with
  | inl native => exact readValue_renamed p .materialized native.2 native.1
  | inr equation => rfl

theorem frame_renamed (item : EmittedReply) (p : Equiv.Perm String) :
    (item.rename p).frame = renameFrame p item.frame := by cases item <;> rfl

theorem value_supported (item : EmittedReply) : termSupport item.value ⊆ item.support := by
  cases item with
  | inl native => exact readValue_supported .materialized native
  | inr _ => exact fun _ name => List.mem_append_left _ name

theorem frame_supported (item : EmittedReply) : frameSupport item.frame ⊆ item.support := by
  cases item <;> exact fun _ name => List.mem_append_right _ name

theorem plain_renamed (item : EmittedReply) (p : Equiv.Perm String) :
    startsFunction (item.rename p).value = startsFunction item.value := by
  rw [value_renamed,startsFunction_renamed]

theorem rename_agrees (item : EmittedReply) {p q : Equiv.Perm String} {live : List String}
    (known : item.support ⊆ live) (same : ∀ name ∈ live, p name = q name) : item.rename p = item.rename q := by
  cases item with
  | inl native =>
    have term := term_rename_agrees native.1 (fun _ name => known (List.mem_append_left _ name)) same
    have frame := frame_rename_agrees native.2 (fun _ name => known (List.mem_append_right _ name)) same
    simp only [rename,renameOccurrence,term,frame]
  | inr equation => exact congrArg Sum.inr (equation.rename_agrees known same)

def job {Context Parent : Type} (site : Site Context Parent) (call : Call) (receiver : Receiver) :
    EmittedReply → ExpressionCollection.Job (Work Context Parent) Atom Answer
  | .inl native => .ordinary (.nativeOccurrence site receiver call .materialized .emitted native)
  | .inr equation => .ordinary (.equationResult site (ReturnDemand.ofCall call call.range) equation receiver)

end EmittedReply

private theorem emitted_plain_iff {Context Parent World : Type} [DecidableEq Parent]
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World} {bounds : Nat}
    {site : Site Context Parent} {receiver : Receiver} {demand : ReturnDemand} {frame : Frame} {value : Value}
    {first last : Session World Parent} {reports : List Answer} (plain : ¬functionHead value) :
    EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (.produced site receiver demand .emitted value frame)) reports last ↔
    EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (receiveProduced site demand value frame receiver)) reports last := by
  constructor
  · intro ran
    cases ran with
    | fire starts pending =>
      cases starts with
      | enter impossible => cases impossible
      | ordinary step =>
        cases step with
        | emittedValue _ => exact EvalAgenda.singleton_iff.mp pending
        | emittedFunction shaped _ _ _ =>
          exact (plain ⟨_,by rw [shaped]; simp only [Value.erase,List.map_cons,List.map_nil]; rfl⟩).elim
        | rejectedFunction shaped _ _ _ => exact (plain (malformed_has_function_head shaped)).elim
  · intro ran
    exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
      (ExpressionCollection.Instruction.ordinary (Instruction.emittedValue plain)) (EvalAgenda.singleton_iff.mpr ran)

theorem EmittedReply.plain_job_iff {Context Parent World : Type} [DecidableEq Parent]
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World} {bounds : Nat}
    {site : Site Context Parent} {receiver : Receiver} {call : Call} {item : EmittedReply}
    {first last : Session World Parent} {reports : List Answer} (plain : startsFunction item.value = false) :
    EvalWork (machineInstruction env policy casts bounds) first (item.job site call receiver) reports last ↔
    EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (receiveProduced site (ReturnDemand.ofCall call call.range) item.value item.frame receiver))
      reports last := by
  have ordinary : ¬functionHead item.value := by
    intro starts
    have wrong := (starts_function_exact _).mpr starts
    rw [plain] at wrong
    cases wrong
  constructor
  · intro ran
    have produced : EvalWork (machineInstruction env policy casts bounds) first
        (.ordinary (.produced site receiver (ReturnDemand.ofCall call call.range) .emitted item.value item.frame))
        reports last := by
      cases item with
      | inl native =>
        cases ran with
        | fire starts pending =>
          cases starts with
          | enter impossible => cases impossible
          | ordinary step => cases step; exact EvalAgenda.singleton_iff.mp pending
      | inr equation =>
        cases ran with
        | fire starts pending =>
          cases starts with
          | enter impossible => cases impossible
          | ordinary step => cases step; exact EvalAgenda.singleton_iff.mp pending
    exact (emitted_plain_iff ordinary).mp produced
  · intro ran
    have produced := (emitted_plain_iff ordinary).mpr ran
    cases item with
    | inl native =>
      exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
        (ExpressionCollection.Instruction.ordinary Instruction.nativeOccurrence) (EvalAgenda.singleton_iff.mpr produced)
    | inr equation =>
      exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
        (ExpressionCollection.Instruction.ordinary Instruction.equationResult) (EvalAgenda.singleton_iff.mpr produced)

theorem EmittedReply.symbol_job_iff {Context Parent World : Type} [DecidableEq Parent]
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World} {bounds : Nat}
    {site : Site Context Parent} {receiver : Receiver} {call : Call} {item : EmittedReply} {subject : String}
    {first last : Session World Parent} {reports : List Answer} (symbolic : item.value = .symbol subject) :
    EvalWork (machineInstruction env policy casts bounds) first (item.job site call receiver) reports last ↔
    EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (receiveProduced site (ReturnDemand.ofCall call call.range) (.symbol subject) item.frame receiver)) reports last := by
  have plain : startsFunction item.value = false := by simp [symbolic,startsFunction,Value.erase]
  rw [← symbolic]
  exact EmittedReply.plain_job_iff plain

theorem native_pending_emitted_jobs {Context Parent : Type} (site : Site Context Parent) (receiver : Receiver)
    (call : Call) (word : List NativeOccurrence) :
    nativePendingWord site receiver call word = (word.map Sum.inl).map (EmittedReply.job site call receiver) := by
  rw [List.map_map]
  rfl

theorem equation_pending_emitted_jobs {Context Parent : Type} (site : Site Context Parent) (receiver : Receiver)
    (call : Call) (first : Hit) (rest : List Hit) (waiting : receiver.atRoot = false) :
    equationPendingWord site call receiver (.bodies call.range first rest) =
      ((first :: rest).map Sum.inr).map (EmittedReply.job site call receiver) := by
  simp only [equationPendingWord,opened,waiting,Bool.false_and,Bool.false_eq_true,if_false,List.filterMap_map,
    List.map_map,Function.comp_def,Offer.work?,List.filterMap_eq_map',EmittedReply.job]

#print axioms EmittedReply.rename_agrees
#print axioms EmittedReply.value_supported
#print axioms EmittedReply.plain_job_iff
#print axioms EmittedReply.symbol_job_iff
#print axioms native_pending_emitted_jobs
#print axioms equation_pending_emitted_jobs

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
