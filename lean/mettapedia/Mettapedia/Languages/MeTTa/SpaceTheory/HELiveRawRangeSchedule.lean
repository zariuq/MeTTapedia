module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives.Completed

@[expose] public section

/-!
# Scheduling the reached HE range return

An installed range is either a stopped result with a readback, or a
pending range instruction with its fresh private result name. Every
scope exit and private fill is scheduled before the outer return.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session Site)
open HERawFunctionFrames (Chain Cursor)
open HERawRangeContinuation (Resumption ReturnLayout Readback ReturnAction Reply)
open HERawTypedPreparation (CastReads)
open ScheduledAlternatives (Offer SourceStep EvalAgenda EvalWork)

variable {Context World Parent : Type}

theorem resume_range_exact {env : Environment Context World} {site : Site Context Parent} {demand : ReturnDemand}
    {saved : Chain} {address : Nat} {value : Value} {frame : RawBindingScopeExit.Frame} {before reached : Session World Parent}
    {next : Work Context Parent} :
    resumeRange env site demand saved address value frame before = some (next,reached) ↔
      ∃ resumed layout, HERawRangeContinuation.reachedReadback saved before.sharedScopes address value = some (resumed,layout) ∧
        resumed.args.space = env.services.contextPayload site.typeContext ∧
        prepareRange site demand resumed layout frame before = (next,reached) := by
  constructor
  · intro ready
    obtain ⟨⟨resumed,layout⟩,read,pending⟩ := Option.bind_eq_some_iff.mp ready
    change (if resumed.args.space = env.services.contextPayload site.typeContext then
      some (prepareRange site demand resumed layout frame before) else none) = some (next,reached) at pending
    split at pending
    · rename_i named
      exact ⟨resumed,layout,read,named,Option.some.inj pending⟩
    · cases pending
  · rintro ⟨resumed,layout,read,named,pending⟩
    apply Option.bind_eq_some_iff.mpr
    refine ⟨(resumed,layout),read,?_⟩
    change (if resumed.args.space = env.services.contextPayload site.typeContext then
      some (prepareRange site demand resumed layout frame before) else none) = some (next,reached)
    rw [ite_eq_left named,pending]

/-- A stopped result skips the range check, not the return through
the handlers. It does not consume a private name for a nonexistent child. -/
theorem prepare_stopped_range {site : Site Context Parent} {demand : ReturnDemand} {resumed : Resumption} {layout : ReturnLayout}
    {frame : RawBindingScopeExit.Frame} {before : Session World Parent} {value : Value}
    (stopped : resumed.args.shortcut = some value) :
    prepareRange site demand resumed layout frame before = (.rangeReadback site layout.shortcutWord value frame,before) := by
  simp only [prepareRange,stopped]

theorem prepare_checked_range {site : Site Context Parent} {demand : ReturnDemand} {resumed : Resumption} {layout : ReturnLayout}
    {frame : RawBindingScopeExit.Frame} {before : Session World Parent}
    (checks : resumed.args.shortcut = none) :
    prepareRange site demand resumed layout frame before =
      let ready := prepareRangeCheck site resumed layout frame before
      (.rangeCheck site demand ready.1 frame,ready.2) := by
  simp only [prepareRange,checks]

@[simp] theorem pending_range_unbounded (range : PendingRange) (site : Site Context Parent) (demand : ReturnDemand)
    (frame : RawBindingScopeExit.Frame) : range.afterGuard 0 site demand frame = some (range.enter site demand frame) := by
  simp only [PendingRange.afterGuard,PendingRange.guard,HERawStackDepth.no_limit]

variable [DecidableEq Parent]

theorem Instruction.deliverAtomRange {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {range : PendingRange} {frame : RawBindingScopeExit.Frame} {before : Session World Parent}
    (expected : range.args.range.erase = Atom.atomType) :
    Instruction env policy casts bounds (range.enter site demand frame) before
      [.pending (.rangeReadback site range.readback range.args.received frame)] before := by
  apply Instruction.deliver
  change HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status range.args.received.erase
    range.args.range.erase = .deliver
  rw [expected]
  exact HERawInvocationSyntax.metta_atom_demand ..

theorem range_guard_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {range : PendingRange} {frame : RawBindingScopeExit.Frame} {before reached : Session World Parent}
    {offers : List (Offer (Work Context Parent) Answer)} :
    Instruction env policy casts bounds (.rangeCheck site demand range frame) before offers reached ↔
      ∃ next, range.afterGuard env.maxStackDepth site demand frame = some next ∧ reached = before ∧ offers = [.pending next] := by
  constructor
  · intro step
    cases step with
    | rangeGuard read => exact ⟨_,read,rfl,rfl⟩
  · rintro ⟨_,read,rfl,rfl⟩
    exact .rangeGuard read

/-- Resume after the first scope exit. The range may allocate an inner
result name, but it does not publish or move the earlier alternatives. -/
theorem range_receives_at_suffix {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {saved : Chain} {address : Nat} {before reached : Session World Parent}
    {value projected : Value} {frame kept : RawBindingScopeExit.Frame} {schedule : RawBindingScopeExit.Schedule}
    {next : Work Context Parent}
    (waiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer)) (reports : List Answer)
    (generated : cursor.finish = .rangeResult saved address) (empty : cursor.chains = [])
    (exits : cursor.Exits before.sharedScopes frame schedule value projected kept)
    (launched : resumeRange env site demand saved address projected kept before = some (next,reached)) :
    Relation.ReflTransGen (SourceStep (machineInstruction env policy casts bounds))
      ⟨before,waiting ++ [.ordinary (.functionValue site demand cursor value frame)],reports⟩
      ⟨reached,waiting ++ [.ordinary next],reports⟩ := by
  apply Relation.ReflTransGen.tail
    (b := ⟨before,waiting ++ [.ordinary (.functionChild site demand cursor projected kept)],reports⟩)
  · exact Relation.ReflTransGen.single (SourceStep.pop (waiting := waiting) (past := reports)
      (ExpressionCollection.Instruction.ordinary (Instruction.functionValue exits)))
  · exact SourceStep.pop (waiting := waiting) (past := reports)
      (ExpressionCollection.Instruction.ordinary (Instruction.rangeDone generated empty launched))

private theorem range_readback_via {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {before : Session World Parent}
    {word : List ReturnAction} {source result : Reply}
    {Configuration : Type} {move : Configuration → Configuration → Prop}
    (asWork : Work Context Parent → Configuration)
    (step : ∀ {work next}, Instruction env policy casts bounds work before [.pending next] before → move (asWork work) (asWork next))
    (read : Readback word source result) :
    Relation.ReflTransGen move (asWork (.rangeReadback site word source.1 source.2))
      (asWork (.returnValue site result.1 result.2)) := by
  induction read with
  | done result => exact .single (step (Instruction.rangeReport (site := site)))
  | expose exit _ later =>
    exact (Relation.ReflTransGen.single (step (Instruction.rangeExpose (site := site) exit))).trans later
  | fill _ later =>
    exact (Relation.ReflTransGen.single (step (Instruction.rangeFill (site := site)))).trans later

/-- One agenda step per readback action, followed by dispatch to the
outer scope. The readback itself never publishes. -/
theorem range_readback_at_suffix {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {before : Session World Parent}
    {word : List ReturnAction} {source result : Reply}
    (waiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer)) (reports : List Answer)
    (read : Readback word source result) :
    Relation.ReflTransGen (SourceStep (machineInstruction env policy casts bounds))
      ⟨before,waiting ++ [.ordinary (.rangeReadback site word source.1 source.2)],reports⟩
      ⟨before,waiting ++ [.ordinary (.returnValue site result.1 result.2)],reports⟩ :=
  range_readback_via (site := site) (move := SourceStep (machineInstruction env policy casts bounds))
    (fun work => ⟨before,waiting ++ [.ordinary work],reports⟩)
    (fun fire => SourceStep.pop (waiting := waiting) (past := reports) (ExpressionCollection.Instruction.ordinary fire)) read

theorem fixed_raw_range_readback_at_suffix {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {before : Session World Parent}
    {word : List ReturnAction} {value : Value} {frame : RawBindingScopeExit.Frame}
    (waiting : List (Work Context Parent)) (reports : List Answer)
    (fixed : word.all (ReturnAction.fixes? value frame) = true) :
    Relation.ReflTransGen (SourceStep (Instruction env policy casts bounds))
      ⟨before,waiting ++ [.rangeReadback site word value frame],reports⟩
      ⟨before,waiting ++ [.returnValue site value frame],reports⟩ :=
  range_readback_via (site := site) (move := SourceStep (Instruction env policy casts bounds))
    (fun work => ⟨before,waiting ++ [work],reports⟩)
    (fun fire => SourceStep.pop (waiting := waiting) (past := reports) fire) (HERawRangeContinuation.readback_of_fixed_word fixed)

theorem fixed_range_readback_at_suffix {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {before : Session World Parent}
    {word : List ReturnAction} {value : Value} {frame : RawBindingScopeExit.Frame}
    (waiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer)) (reports : List Answer)
    (fixed : word.all (ReturnAction.fixes? value frame) = true) :
    Relation.ReflTransGen (SourceStep (machineInstruction env policy casts bounds))
      ⟨before,waiting ++ [.ordinary (.rangeReadback site word value frame)],reports⟩
      ⟨before,waiting ++ [.ordinary (.returnValue site value frame)],reports⟩ :=
  range_readback_at_suffix waiting reports (HERawRangeContinuation.readback_of_fixed_word fixed)

private theorem completed_range_has_readback {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {before reached : Session World Parent}
    {word : List ReturnAction} {value : Value} {frame : RawBindingScopeExit.Frame} {reports : List Answer}
    (ran : EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.rangeReadback site word value frame))
      reports reached) :
    ∃ result : Reply, Readback word (value,frame) result ∧
      EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.returnValue site result.1 result.2)) reports reached := by
  induction word generalizing value frame with
  | nil =>
    cases ran with
    | fire enters children =>
      cases enters with
      | enter impossible => cases impossible
      | ordinary first =>
        cases first with
        | rangeReport => exact ⟨(value,frame),.done _,EvalAgenda.singleton_iff.mp children⟩
  | cons action remaining ih =>
    cases action with
    | expose scope =>
      cases ran with
      | fire enters children =>
        cases enters with
        | enter impossible => cases impossible
        | ordinary first =>
          cases first with
          | rangeExpose step =>
            obtain ⟨result,reads,outer⟩ := ih (EvalAgenda.singleton_iff.mp children)
            exact ⟨result,.expose step reads,outer⟩
    | fillPrivate name =>
      cases ran with
      | fire enters children =>
        cases enters with
        | enter impossible => cases impossible
        | ordinary first =>
          cases first with
          | rangeFill =>
            obtain ⟨result,reads,outer⟩ := ih (EvalAgenda.singleton_iff.mp children)
            exact ⟨result,.fill reads,outer⟩

/-- A completed scheduled range goes through exactly the scope and
private-name word before it starts the separate outer return. -/
theorem completed_range_readback_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {before reached : Session World Parent}
    {word : List ReturnAction} {value : Value} {frame : RawBindingScopeExit.Frame} {reports : List Answer} :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.rangeReadback site word value frame)) reports reached ↔
      ∃ result : Reply, Readback word (value,frame) result ∧
        EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.returnValue site result.1 result.2)) reports reached := by
  constructor
  · exact completed_range_has_readback
  · rintro ⟨result,reads,rest⟩
    have suffix := (ScheduledAlternatives.completed_source_run_iff (machineInstruction env policy casts bounds)
      before reached [.ordinary (.returnValue site result.1 result.2)] reports).mp (EvalAgenda.singleton_iff.mpr rest)
    exact EvalAgenda.singleton_iff.mp ((ScheduledAlternatives.completed_source_run_iff _ _ _ [_] _).mpr
      ((range_readback_at_suffix [] [] reads).trans suffix))

theorem fixed_range_readback_then {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {before reached : Session World Parent}
    {word : List ReturnAction} {value : Value} {frame : RawBindingScopeExit.Frame} {reports : List Answer}
    (fixed : word.all (ReturnAction.fixes? value frame) = true)
    (rest : EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.returnValue site value frame)) reports reached) :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.rangeReadback site word value frame)) reports reached :=
  completed_range_readback_iff.mpr ⟨(value,frame),HERawRangeContinuation.readback_of_fixed_word fixed,rest⟩

#print axioms resume_range_exact
#print axioms prepare_stopped_range
#print axioms prepare_checked_range
#print axioms Instruction.deliverAtomRange
#print axioms range_guard_step_iff
#print axioms range_receives_at_suffix
#print axioms range_readback_at_suffix
#print axioms completed_range_readback_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
