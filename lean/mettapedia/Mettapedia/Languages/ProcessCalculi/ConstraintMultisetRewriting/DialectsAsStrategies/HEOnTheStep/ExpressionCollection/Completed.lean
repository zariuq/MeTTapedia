module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives.Completed

/-!
# Completed evaluation of an expression boundary

Child evaluation ends in its reached world and retains the full private
word. Completion either marks and releases selected values or submits
that full word to a batch consumer. Nested selection runs the saved
continuations in newest-first order, rather than publishing their inputs.
The equivalence below also recovers this decomposition from a completed
collector, without assuming that its body is pure or deterministic.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection

open ScheduledAlternatives (Offer Source SourceStep EvalWork EvalAgenda completed_source_run_iff)
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)

variable {World Work Original Answer : Type}

/-- Complete private evaluation, including the prefix already received on
entry. Each child runs against the prefix reached at its own step. -/
abbrev PrivateRun
    (semantics : ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer)
    (completion : Completion Work Answer) (before : World) (inside : List (Job Work Original Answer))
    (received : List Answer) (middle : World) (raw : List Answer) : Prop :=
  Relation.ReflTransGen (ChildStep semantics completion) ⟨before,inside,received⟩ ⟨middle,[],raw⟩

theorem PrivateRun.of_plain_agenda
    {semantics : ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer}
    {completion : Completion Work Answer} {before reached : World}
    {inside : List (Job Work Original Answer)} {received reports : List Answer}
    (plain : completion.Plain Original) (ran : EvalAgenda semantics before inside.reverse reports reached) :
    PrivateRun semantics completion before inside received reached (received ++ reports) := by
  have steps : Relation.ReflTransGen (SourceStep semantics)
      ⟨before,inside,received⟩ ⟨reached,[],received ++ reports⟩ := by
    simpa only [List.nil_append,List.reverse_reverse] using ran.to_source_run [] received
  exact Relation.ReflTransGen.mono (fun _ _ step => ChildStep.of_plain plain step) _ _ steps

theorem PrivateRun.to_plain_agenda
    {semantics : ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer}
    {completion : Completion Work Answer} {before reached : World}
    {inside : List (Job Work Original Answer)} {reports : List Answer}
    (ran : PrivateRun semantics completion before inside [] reached reports)
    (plain : completion.Plain Original) : EvalAgenda semantics before inside.reverse reports reached :=
  (completed_source_run_iff ..).mpr (Relation.ReflTransGen.mono (fun _ _ step => ChildStep.to_plain step plain) _ _ ran)

inductive Closes (semantics : ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer)
    (policy : Policy Original Answer) : Original → Completion Work Answer → World → List Answer → List Answer → World → Prop where
  | publish {original : Original} {world : World} {raw chosen : List Answer} :
      SuccessPriorityRel policy.isError (raw.filter policy.keep) chosen →
      Closes semantics policy original (.selected none) world raw (chosen.map (policy.mark original)).reverse world
  | resume {original : Original} {resume : Answer → Work} {world reached : World} {raw chosen reports : List Answer} :
      SuccessPriorityRel policy.isError (raw.filter policy.keep) chosen →
      EvalAgenda semantics world (chosen.map (fun answer => Job.ordinary (resume (policy.mark original answer)))).reverse reports reached →
      Closes semantics policy original (.selected (some resume)) world raw reports reached
  | batch {original : Original} {resume : List Answer → Work} {observe : List Answer → Work → Work}
      {interrupt : List Answer → Option Work}
      {world reached : World} {raw reports : List Answer} :
      EvalWork semantics world (.ordinary (resume raw)) reports reached →
      Closes semantics policy original (.batch resume observe interrupt) world raw reports reached

variable {underlying : ScheduledAlternatives.Instruction World Work Answer}
  {policy : Policy Original Answer} {opening : Opening World Work Original Answer}

private theorem delivery_exact (issued : List Answer) {before reached : World} {reports : List Answer}
    (ran : EvalAgenda (Instruction underlying policy opening) before (issued.map Job.deliver) reports reached) :
    reached = before ∧ reports = issued := by
  induction issued generalizing before reached reports with
  | nil => cases ran with | empty _ => exact ⟨rfl,rfl⟩
  | cons answer rest ih =>
    cases ran with
    | cons first remaining =>
      cases first with
      | fire sent noWork =>
        cases sent with
        | deliver =>
          cases noWork with
          | empty _ =>
            obtain ⟨rfl,rfl⟩ := ih remaining
            exact ⟨rfl,rfl⟩

private def Projects (semantics : ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer)
    (policy : Policy Original Answer) (before : World) (job : Job Work Original Answer) (reports : List Answer)
    (reached : World) : Prop :=
  ∀ original inside received completion, job = .collect original inside received completion →
    ∃ middle raw, PrivateRun semantics completion before inside received middle raw ∧
      Closes semantics policy original completion middle raw reports reached

private def SingletonProjects (semantics : ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer)
    (policy : Policy Original Answer) (before : World) (jobs : List (Job Work Original Answer)) (reports : List Answer)
    (reached : World) : Prop :=
  ∀ job, jobs = [job] → Projects semantics policy before job reports reached

private theorem project_empty (world : World) :
    SingletonProjects (Instruction underlying policy opening) policy world [] [] world := by
  intro job impossible
  cases impossible

private theorem project_cons {job : Job Work Original Answer} {jobs : List (Job Work Original Answer)}
    {before between reached : World} {first rest : List Answer}
    (_ : EvalWork (Instruction underlying policy opening) before job first between)
    (later : EvalAgenda (Instruction underlying policy opening) between jobs rest reached)
    (initial : Projects (Instruction underlying policy opening) policy before job first between)
    (_ : SingletonProjects (Instruction underlying policy opening) policy between jobs rest reached) :
    SingletonProjects (Instruction underlying policy opening) policy before (job :: jobs) (first ++ rest) reached := by
  intro single equal
  obtain ⟨rfl,rfl⟩ := List.cons.inj equal
  cases later with
  | empty _ => simpa only [List.append_nil] using initial

private theorem project_fire {job : Job Work Original Answer} {before entered reached : World}
    {offers : List (Offer (Job Work Original Answer) Answer)} {children : List Answer}
    (performed : Instruction underlying policy opening job before offers entered)
    (continued : EvalAgenda (Instruction underlying policy opening) entered (offers.filterMap Offer.work?).reverse children reached)
    (smaller : SingletonProjects (Instruction underlying policy opening) policy entered
      (offers.filterMap Offer.work?).reverse children reached) :
    Projects (Instruction underlying policy opening) policy before job (offers.filterMap Offer.answer? ++ children) reached := by
  intro original inside received completion isCollect
  subst job
  rw [collection_is_private performed,List.nil_append]
  by_cases empty : inside = []
  · subst inside
    cases completion with
    | selected resume =>
      obtain ⟨rfl,chosen,priority,rfl⟩ := close_exact.mp performed
      rw [release_pending policy.mark original chosen resume] at continued
      cases resume with
      | none =>
        have delivery : receive (Original := Original) (none : Option (Answer → Work)) = Job.deliver := rfl
        have decoded : EvalAgenda (Instruction underlying policy opening) entered
            ((chosen.map (policy.mark original)).reverse.map Job.deliver) children reached := by
          simpa only [delivery,List.map_reverse] using continued
        obtain ⟨rfl,rfl⟩ := delivery_exact _ decoded
        exact ⟨_,received,.refl,Closes.publish priority⟩
      | some resume =>
        have decoded : EvalAgenda (Instruction underlying policy opening) entered
            (chosen.map (fun answer => Job.ordinary (resume (policy.mark original answer)))).reverse children reached := by
          simpa only [receive,List.map_map,Function.comp_def] using continued
        exact ⟨entered,received,.refl,Closes.resume priority decoded⟩
    | batch resume observe interrupt =>
      obtain ⟨rfl,rfl⟩ := close_batch_exact.mp performed
      have next : EvalWork (Instruction underlying policy opening) entered (.ordinary (resume received)) children reached :=
        EvalAgenda.singleton_iff.mp continued
      exact ⟨entered,received,.refl,Closes.batch next⟩
  · obtain ⟨pending,seen,childStep,rfl⟩ := unfinished_requires_child performed empty
    have projection := smaller (.collect original pending seen completion) rfl
    obtain ⟨middle,raw,child,closes⟩ := projection original pending seen completion rfl
    exact ⟨middle,raw,(Relation.ReflTransGen.single childStep).trans child,closes⟩

theorem recover_collection {before reached : World} {original : Original}
    {inside : List (Job Work Original Answer)} {received reports : List Answer} {completion : Completion Work Answer}
    (ran : EvalWork (Instruction underlying policy opening) before (.collect original inside received completion) reports reached) :
    ∃ middle raw, PrivateRun (Instruction underlying policy opening) completion before inside received middle raw ∧
      Closes (Instruction underlying policy opening) policy original completion middle raw reports reached :=
  EvalWork.rec
    (motive_1 := fun world job word after _ => Projects (Instruction underlying policy opening) policy world job word after)
    (motive_2 := fun world jobs word after _ => SingletonProjects (Instruction underlying policy opening) policy world jobs word after)
    project_fire project_empty project_cons ran original inside received completion rfl

theorem complete_collection {before middle reached : World} {original : Original}
    {inside : List (Job Work Original Answer)} {received raw reports : List Answer} {completion : Completion Work Answer}
    (child : PrivateRun (Instruction underlying policy opening) completion before inside received middle raw)
    (closes : Closes (Instruction underlying policy opening) policy original completion middle raw reports reached) :
    EvalWork (Instruction underlying policy opening) before (.collect original inside received completion) reports reached := by
  have inner := collect_observed_run [] original [] child
  have finishing : Relation.ReflTransGen (SourceStep (Instruction underlying policy opening))
      ⟨middle,[.collect original [] raw completion],[]⟩ ⟨reached,[],reports⟩ := by
    cases closes with
    | publish priority => exact completed_expression [] original [] .refl priority
    | resume priority after =>
      exact (completed_nested_expression [] original [] _ .refl priority).trans (by
        simpa only [List.nil_append,List.reverse_reverse] using after.to_source_run [] [])
    | @batch resume observe interrupt _ _ _ _ after =>
      exact (completed_observed_batch [] original [] resume observe (interrupt := interrupt) .refl).trans (by
        simpa only [List.nil_append] using after.to_source_run [] [])
  have outer : Relation.ReflTransGen (SourceStep (Instruction underlying policy opening))
      ⟨before,[.collect original inside received completion],[]⟩ ⟨reached,[],reports⟩ :=
    inner.trans finishing
  apply EvalAgenda.singleton_iff.mp
  simpa only [List.reverse_singleton] using (completed_source_run_iff _ _ _ _ _).mpr outer

theorem completed_collection_iff {before reached : World} {original : Original}
    {inside : List (Job Work Original Answer)} {received reports : List Answer} {completion : Completion Work Answer} :
    EvalWork (Instruction underlying policy opening) before (.collect original inside received completion) reports reached ↔
      ∃ middle raw, PrivateRun (Instruction underlying policy opening) completion before inside received middle raw ∧
        Closes (Instruction underlying policy opening) policy original completion middle raw reports reached :=
  ⟨recover_collection,fun ⟨_,_,child,closes⟩ => complete_collection child closes⟩

theorem blocked_child_prevents_completion {before reached : World} {original : Original}
    {older : List (Job Work Original Answer)} {child : Job Work Original Answer}
    {received reports : List Answer} {completion : Completion Work Answer}
    (blocked : ∀ offers after, ¬ Instruction underlying policy opening (completion.atChild received child) before offers after) :
    ¬ EvalWork (Instruction underlying policy opening) before (.collect original (older ++ [child]) received completion)
      reports reached := by
  intro finished
  cases finished with
  | fire performed _ =>
    obtain ⟨_,_,step,_⟩ := unfinished_requires_child performed (by simp)
    generalize pending : older ++ [child] = inside at step
    cases step with
    | pop first =>
      have same := congrArg List.reverse pending
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at same
      exact blocked _ _ (same.1 ▸ first)

protected theorem embedded_results (offers : List (Offer Work Answer)) :
    (offers.map (embedOffer (Original := Original))).filterMap Offer.answer? = offers.filterMap Offer.answer? := by
  induction offers with
  | nil => rfl
  | cons first rest ih => cases first <;> simp only [List.map_cons,List.filterMap_cons,embedOffer,Offer.answer?,ih]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection (embedded_results)

protected theorem embedded_tasks (offers : List (Offer Work Answer)) :
    (offers.map (embedOffer (Original := Original))).filterMap Offer.work? = (offers.filterMap Offer.work?).map Job.ordinary := by
  induction offers with
  | nil => rfl
  | cons first rest ih => cases first <;> simp only [List.map_cons,List.filterMap_cons,embedOffer,Offer.work?,ih]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection (embedded_tasks)

def ordinaryAgenda (state : Source World Work Answer) : Source World (Job Work Original Answer) Answer :=
  ⟨state.world,state.agenda.map Job.ordinary,state.reports⟩

theorem lift_ordinary_step (policy : Policy Original Answer) (opening : Opening World Work Original Answer)
    {before after : Source World Work Answer} (move : SourceStep underlying before after) :
    SourceStep (Instruction underlying policy opening) (ordinaryAgenda before) (ordinaryAgenda after) := by
  cases move with
  | @pop world reached waiting work offers past ran =>
    have event := SourceStep.pop (waiting := waiting.map (Job.ordinary (Original := Original) (Answer := Answer)))
      (past := past) (Instruction.ordinary (policy := policy) (opening := opening) ran)
    simpa only [ordinaryAgenda,ScheduledAlternatives.pushes_exact,List.map_append,List.map_cons,List.map_nil,
      embedded_tasks,embedded_results] using event

theorem lift_ordinary_run (policy : Policy Original Answer) (opening : Opening World Work Original Answer)
    {before after : Source World Work Answer} (ran : Relation.ReflTransGen (SourceStep underlying) before after) :
    Relation.ReflTransGen (SourceStep (Instruction underlying policy opening)) (ordinaryAgenda before) (ordinaryAgenda after) :=
  Relation.ReflTransGen.lift ordinaryAgenda (fun _ _ move => lift_ordinary_step policy opening move) _ _ ran

/-- One completed source invocation either evaluates the local offers,
or finishes its private child agenda before invoking the enclosing
continuation. The latter rule has no administrative collector job. -/
inductive CompletedCall (underlying : ScheduledAlternatives.Instruction World Work Answer) (policy : Policy Original Answer)
    (opening : Opening World Work Original Answer) : World → Work → List Answer → World → Prop where
  | direct {before entered reached : World} {work : Work} {offers : List (Offer Work Answer)} {reports : List Answer} :
      underlying work before offers entered →
      EvalAgenda (Instruction underlying policy opening) entered ((offers.filterMap Offer.work?).map Job.ordinary).reverse reports reached →
      CompletedCall underlying policy opening before work (offers.filterMap Offer.answer? ++ reports) reached
  | delimited {before entered between reached : World} {work : Work} {region : Region Work Original Answer}
      {raw reports : List Answer} :
      opening before work region entered →
      PrivateRun (Instruction underlying policy opening) region.completion entered
        (region.agenda.map Job.ordinary) [] between raw →
      Closes (Instruction underlying policy opening) policy region.original region.completion between raw reports reached →
      CompletedCall underlying policy opening before work reports reached

theorem completed_call_iff {before reached : World} {work : Work} {reports : List Answer} :
    CompletedCall underlying policy opening before work reports reached ↔
      EvalWork (Instruction underlying policy opening) before (.ordinary work) reports reached := by
  constructor
  · intro completed
    cases completed with
    | direct step after =>
      simpa only [embedded_results] using EvalWork.fire (Instruction.ordinary step)
        (by simpa only [embedded_tasks] using after)
    | delimited opened child boundary =>
      have drained := complete_collection (received := []) child boundary
      exact EvalWork.fire (Instruction.enter opened) (EvalAgenda.singleton_iff.mpr drained)
  · intro completed
    cases completed with
    | fire entered drained =>
      cases entered with
      | ordinary step =>
        rw [embedded_results]
        exact .direct step (by simpa only [embedded_tasks] using drained)
      | enter opened =>
        have finished := EvalAgenda.singleton_iff.mp drained
        obtain ⟨between,raw,child,boundary⟩ := recover_collection finished
        exact .delimited opened child boundary

#print axioms recover_collection
#print axioms PrivateRun.of_plain_agenda
#print axioms PrivateRun.to_plain_agenda
#print axioms completed_collection_iff
#print axioms blocked_child_prevents_completion
#print axioms lift_ordinary_run
#print axioms completed_call_iff

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection
