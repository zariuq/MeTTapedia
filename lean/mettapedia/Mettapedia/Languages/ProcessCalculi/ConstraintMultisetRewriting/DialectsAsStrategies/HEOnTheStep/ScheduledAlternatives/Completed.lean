module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives

/-!
# Compositional completion of ordered alternatives

A completed invocation publishes its immediately finished occurrences,
then evaluates all its pending occurrences, newest first. The next
older invocation starts in the world reached by this complete subtree.
These are recursive evaluation judgments, not paths of the agenda
machine. The correspondence recovers the boundary between a subtree and
the older work from any complete agenda run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives

open Mettapedia.Machines.ProgressObservation (observePath)

variable {World Work Answer : Type}

mutual
inductive EvalWork (instruction : Instruction World Work Answer) : World → Work → List Answer → World → Prop where
  | fire {work before entered reached offers children} : instruction work before offers entered →
      EvalAgenda instruction entered (offers.filterMap Offer.work?).reverse children reached →
      EvalWork instruction before work (offers.filterMap Offer.answer? ++ children) reached

/-- Evaluation order is newest first. The source agenda and the framed
machine are compared only after making their storage orders explicit. -/
inductive EvalAgenda (instruction : Instruction World Work Answer) : World → List Work → List Answer → World → Prop where
  | empty (world : World) : EvalAgenda instruction world [] [] world
  | cons {work remaining before between reached answers later} :
      EvalWork instruction before work answers between → EvalAgenda instruction between remaining later reached →
      EvalAgenda instruction before (work :: remaining) (answers ++ later) reached
end

variable {instruction : Instruction World Work Answer}

theorem EvalAgenda.append {before between reached : World} {jobs later : List Work} {first rest : List Answer}
    (head : EvalAgenda instruction before jobs first between) (tail : EvalAgenda instruction between later rest reached) :
    EvalAgenda instruction before (jobs ++ later) (first ++ rest) reached := by
  induction jobs generalizing before first with
  | nil => cases head with | empty _ => exact tail
  | cons work remaining ih =>
    cases head with
    | cons ran continues => simpa only [List.cons_append,List.append_assoc] using EvalAgenda.cons ran (ih continues)

theorem EvalAgenda.split_append (jobs later : List Work) {before reached : World} {reports : List Answer}
    (ran : EvalAgenda instruction before (jobs ++ later) reports reached) :
    ∃ between first rest, EvalAgenda instruction before jobs first between ∧
      EvalAgenda instruction between later rest reached ∧ reports = first ++ rest := by
  induction jobs generalizing before reached reports with
  | nil => exact ⟨before,[],reports,.empty _,ran,rfl⟩
  | cons work remaining ih =>
    cases ran with
    | cons current pending =>
      obtain ⟨middle,first,rest,young,old,ordered⟩ := ih pending
      refine ⟨middle,_,rest,.cons current young,old,?_⟩
      rw [ordered,List.append_assoc]

private def WorkTraces (instruction : Instruction World Work Answer) (before : World) (work : Work)
    (reports : List Answer) (reached : World) : Prop :=
  ∀ waiting past, Relation.ReflTransGen (SourceStep instruction)
    ⟨before,waiting ++ [work],past⟩ ⟨reached,waiting,past ++ reports⟩

private def AgendaTraces (instruction : Instruction World Work Answer) (before : World) (agenda : List Work)
    (reports : List Answer) (reached : World) : Prop :=
  ∀ waiting past, Relation.ReflTransGen (SourceStep instruction)
    ⟨before,waiting ++ agenda.reverse,past⟩ ⟨reached,waiting,past ++ reports⟩

private theorem trace_fire {job : Work} {before entered reached : World} {offers : List (Offer Work Answer)}
    {children : List Answer} (enteredWork : instruction job before offers entered)
    (_ : EvalAgenda instruction entered (offers.filterMap Offer.work?).reverse children reached)
    (continuation : AgendaTraces instruction entered (offers.filterMap Offer.work?).reverse children reached) :
    WorkTraces instruction before job (offers.filterMap Offer.answer? ++ children) reached := by
  intro waiting past
  have first := SourceStep.pop (waiting := waiting) (past := past) enteredWork
  rw [pushes_exact] at first
  exact (Relation.ReflTransGen.single first).trans (by
    simpa only [List.reverse_reverse,List.append_assoc] using
      continuation waiting (past ++ offers.filterMap Offer.answer?))

private theorem trace_empty (world : World) : AgendaTraces instruction world [] [] world := by
  intro waiting past
  simpa only [List.reverse_nil,List.append_nil] using Relation.ReflTransGen.refl

private theorem trace_cons {work : Work} {remaining : List Work} {before between reached : World}
    {answers later : List Answer} (_ : EvalWork instruction before work answers between)
    (_ : EvalAgenda instruction between remaining later reached)
    (first : WorkTraces instruction before work answers between)
    (rest : AgendaTraces instruction between remaining later reached) :
    AgendaTraces instruction before (work :: remaining) (answers ++ later) reached := by
  intro waiting past
  have ranWork := first (waiting ++ remaining.reverse) past
  have ranTail := rest waiting (past ++ answers)
  simpa only [List.reverse_cons,List.append_assoc] using ranWork.trans ranTail

theorem EvalWork.to_source_run {before reached : World} {work : Work} {reports : List Answer}
    (ran : EvalWork instruction before work reports reached) (waiting : List Work) (past : List Answer) :
    Relation.ReflTransGen (SourceStep instruction)
      ⟨before,waiting ++ [work],past⟩ ⟨reached,waiting,past ++ reports⟩ :=
  EvalWork.rec (motive_1 := fun world work word after _ => WorkTraces instruction world work word after)
    (motive_2 := fun world jobs word after _ => AgendaTraces instruction world jobs word after)
    trace_fire trace_empty trace_cons ran waiting past

theorem EvalAgenda.to_source_run {before reached : World} {agenda : List Work} {reports : List Answer}
    (ran : EvalAgenda instruction before agenda reports reached) (waiting : List Work) (past : List Answer) :
    Relation.ReflTransGen (SourceStep instruction)
      ⟨before,waiting ++ agenda.reverse,past⟩ ⟨reached,waiting,past ++ reports⟩ :=
  EvalAgenda.rec (motive_1 := fun world work word after _ => WorkTraces instruction world work word after)
    (motive_2 := fun world jobs word after _ => AgendaTraces instruction world jobs word after)
    trace_fire trace_empty trace_cons ran waiting past

theorem SourceStep.recover_evaluation {before after : Source World Work Answer}
    (step : SourceStep instruction before after) {reports : List Answer} {reached : World}
    (ran : EvalAgenda instruction after.world after.agenda.reverse reports reached) :
    ∃ total, EvalAgenda instruction before.world before.agenda.reverse total reached ∧
      before.reports ++ total = after.reports ++ reports := by
  cases step with
  | @pop world entered waiting work word past fired =>
    simp only [pushes_exact,List.reverse_append] at ran ⊢
    obtain ⟨between,first,later,child,old,order⟩ :=
      ran.split_append (word.filterMap Offer.work?).reverse waiting.reverse
    refine ⟨(word.filterMap Offer.answer? ++ first) ++ later, .cons (.fire fired child) old,?_⟩
    rw [order]
    simp only [List.append_assoc]

theorem recover_evaluation {before after : Source World Work Answer}
    (steps : Relation.ReflTransGen (SourceStep instruction) before after)
    {reports : List Answer} {reached : World}
    (finish : EvalAgenda instruction after.world after.agenda.reverse reports reached) :
    ∃ total, EvalAgenda instruction before.world before.agenda.reverse total reached ∧
      before.reports ++ total = after.reports ++ reports := by
  induction steps generalizing reports reached with
  | refl => exact ⟨reports,finish,rfl⟩
  | tail _ step ih =>
    obtain ⟨part,continues,suffix⟩ := step.recover_evaluation finish
    obtain ⟨total,ran,front⟩ := ih continues
    exact ⟨total,ran,front.trans suffix⟩

theorem completed_source_run_iff (instruction : Instruction World Work Answer) (before reached : World)
    (pending : List Work) (reports : List Answer) :
    EvalAgenda instruction before pending.reverse reports reached ↔
      Relation.ReflTransGen (SourceStep instruction) ⟨before,pending,[]⟩ ⟨reached,[],reports⟩ := by
  constructor
  · intro ran
    simpa only [List.nil_append,List.reverse_reverse] using ran.to_source_run [] []
  · intro trace
    obtain ⟨total,evaluates,same⟩ := recover_evaluation trace (.empty reached)
    simp only [List.nil_append,List.append_nil] at same
    simpa only [same] using evaluates

theorem completed_framed_run_iff (Frame : Type) (instruction : Instruction World Work Answer) (before reached : World)
    (pending : List Work) (reports : List Answer) :
    EvalAgenda instruction before pending.reverse reports reached ↔
      Relation.ReflTransGen (machine Frame instruction).Step
        (quiescent Frame ⟨before,pending,[]⟩) (quiescent Frame ⟨reached,[],reports⟩) :=
  (completed_source_run_iff ..).trans (run_iff ..)

@[simp] theorem EvalAgenda.singleton_iff {before reached : World} {job : Work} {reports : List Answer} :
    EvalAgenda instruction before [job] reports reached ↔ EvalWork instruction before job reports reached := by
  constructor
  · intro agenda
    cases agenda with
    | cons first rest =>
      cases rest with
      | empty _ => simpa only [List.append_nil] using first
  · intro completed
    simpa only [List.append_nil] using EvalAgenda.cons completed (.empty reached)

private theorem config_eq_from_fields {ControlType Frame : Type} {first last : Config World ControlType Frame Answer}
    (world : first.world = last.world) (control : first.control = last.control)
    (stack : first.stack = last.stack) (emitted : first.emitted = last.emitted) : first = last := by
  cases first
  cases last
  simp_all

/-- The physical endpoint represents the answer bag. To identify its
exact report word, use the path's ordered publications. This applies
at any settled agenda, not just a completed run. -/
theorem source_firing_iff (Frame : Type) (instruction : Instruction World Work Answer)
    (before reached : Source World Work Answer) :
    Relation.ReflTransGen (SourceStep instruction) before reached ↔
      ∃ (first last : Fired (machine Frame instruction)) (path : Quiver.Path first last),
        Represents first (quiescent Frame before) ∧ Represents last (quiescent Frame reached) ∧
        reached.reports = before.reports ++ observePath (publication (machine Frame instruction)) path := by
  constructor
  · intro source
    have walked := (run_iff Frame instruction before reached).mp source
    obtain ⟨first, start⟩ := exists_represents (quiescent Frame before)
    obtain ⟨_, _, traced⟩ := (machine Frame instruction).path_has_answerTrace walked
    obtain ⟨last,path,finishes,_,observed⟩ := answerTrace_fires (machine_local Frame instruction) start traced
    refine ⟨first,last,path,start,finishes,?_⟩
    rw [observed]
    exact FramedMachine.answerTrace_emitted traced
  · rintro ⟨first,last,path,origin,endpoint,word⟩
    obtain ⟨actual,trace,observedLast⟩ := firing_path_reads_answers origin path
    let expected := quiescent Frame reached
    have readout : actual.emitted = expected.emitted := by
      change actual.emitted = reached.reports
      rw [word]
      exact FramedMachine.answerTrace_emitted trace
    have same : actual = expected := by
      have shape := (encode_eq_iff actual expected).mp (observedLast.2.symm.trans endpoint.2)
      obtain ⟨world,control,stack,_⟩ := shape
      exact config_eq_from_fields world control stack readout
    rw [same] at trace
    exact (run_iff Frame instruction before reached).mpr (FramedMachine.answerTrace_path trace)

theorem completed_firing_iff (Frame : Type) (instruction : Instruction World Work Answer) (before reached : World)
    (pending : List Work) (reports : List Answer) :
    EvalAgenda instruction before pending.reverse reports reached ↔
      ∃ (first last : Fired (machine Frame instruction)) (path : Quiver.Path first last),
        Represents first (quiescent Frame ⟨before,pending,[]⟩) ∧
        Represents last (quiescent Frame ⟨reached,[],reports⟩) ∧
        observePath (publication (machine Frame instruction)) path = reports := by
  rw [completed_source_run_iff, source_firing_iff Frame]
  simp only [List.nil_append, eq_comm]

#print axioms EvalAgenda.split_append
#print axioms EvalAgenda.to_source_run
#print axioms recover_evaluation
#print axioms completed_framed_run_iff
#print axioms source_firing_iff
#print axioms completed_firing_iff

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives
