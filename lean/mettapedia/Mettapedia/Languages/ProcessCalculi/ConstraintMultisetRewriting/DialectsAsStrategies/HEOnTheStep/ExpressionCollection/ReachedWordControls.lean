import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection.Completed

/-!
# Reached private words

A later child reads the prior occurrences, including duplicates, in
completion order. Only the finished packet is published.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection.ReachedWordControls

open ScheduledAlternatives (EvalAgenda EvalWork)
open Mettapedia.Machines.ProgressObservation (observePath)

inductive Answer where
  | value (n : Nat)
  | saw (prior : List Answer)
  | packet (contents : List Answer)

inductive Task where
  | enter
  | emit (n : Nat)
  | read
  | inspect (prior : List Answer)
  | pack (contents : List Answer)

private def observe : List Answer → Task → Task
  | first :: rest, .read => .inspect (first :: rest)
  | _, task => task

private def completion : Completion Task Answer := .batch .pack observe

private inductive Core : ScheduledAlternatives.Instruction Unit Task Answer where
  | emit {n : Nat} : Core (.emit n) () [.finished (.value n)] ()
  | inspect {first : Answer} {rest : List Answer} :
      Core (.inspect (first :: rest)) () [.finished (.saw (first :: rest))] ()
  | packet {word : List Answer} : Core (.pack word) () [.finished (.packet word)] ()

private def policy : Policy Unit Answer where
  keep := fun _ => true
  isError := fun _ => false
  mark := fun _ answer => answer

private inductive Opens : Opening Unit Task Unit Answer where
  | enter : Opens () .enter ⟨(),[.read,.emit 9,.emit 7,.emit 7],completion⟩ ()

private abbrev Jobs := Job Task Unit Answer
private abbrev semantics := Instruction Core policy Opens
private def prior : List Answer := [.value 7,.value 7,.value 9]
private def raw : List Answer := prior ++ [.saw prior]

private theorem emit (inside : List Jobs) (received : List Answer) (n : Nat) :
    ChildStep semantics completion ⟨(),inside ++ [.ordinary (.emit n)],received⟩
      ⟨(),inside,received ++ [.value n]⟩ := by
  have fired : semantics (completion.atChild received (.ordinary (.emit n))) ()
      [.finished (.value n)] () := by
    cases received <;> exact .ordinary Core.emit
  exact ChildStep.pop (inside := inside) (work := .ordinary (.emit n)) fired

private theorem private_children :
    PrivateRun semantics completion ()
      [.ordinary .read,.ordinary (.emit 9),.ordinary (.emit 7),.ordinary (.emit 7)] [] () raw := by
  have first := emit [.ordinary .read,.ordinary (.emit 9),.ordinary (.emit 7)] [] 7
  have second := emit [.ordinary .read,.ordinary (.emit 9)] [.value 7] 7
  have third := emit [.ordinary .read] [.value 7,.value 7] 9
  have read : semantics (completion.atChild prior (.ordinary .read)) ()
      [.finished (.saw prior)] () := .ordinary Core.inspect
  have last : ChildStep semantics completion ⟨(),[.ordinary .read],prior⟩ ⟨(),[],raw⟩ :=
    ChildStep.pop (inside := []) (work := Job.ordinary Task.read) read
  exact (((Relation.ReflTransGen.single first).tail second).tail third).tail last

theorem the_later_child_reads_the_actual_ordered_prefix :
    CompletedCall Core policy Opens () .enter [.packet raw] () := by
  have closed : EvalWork semantics () (.ordinary (.pack raw)) [.packet raw] () :=
    EvalWork.fire (Instruction.ordinary (policy := policy) (opening := Opens) (Core.packet (word := raw))) (.empty ())
  exact .delimited Opens.enter private_children (.batch closed)

theorem only_the_finished_packet_is_published :
    ∃ (start last : Fired (ScheduledAlternatives.machine Unit semantics)) (path : Quiver.Path start last),
      Represents start (ScheduledAlternatives.quiescent Unit ⟨(),[.ordinary .enter],[]⟩) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ⟨(),[],[.packet raw]⟩) ∧
      observePath (publication (ScheduledAlternatives.machine Unit semantics)) path = [.packet raw] := by
  apply (ScheduledAlternatives.completed_firing_iff Unit semantics () () [.ordinary .enter] [.packet raw]).mp
  exact EvalAgenda.singleton_iff.mpr (completed_call_iff.mp the_later_child_reads_the_actual_ordered_prefix)

theorem no_future_answer_can_be_read :
    ¬ EvalWork semantics () (.collect () [.ordinary (.emit 7),.ordinary .read] [] completion)
      [.packet raw] () := by
  refine blocked_child_prevents_completion (older := [.ordinary (.emit 7)])
    (child := Job.ordinary Task.read) ?_
  intro offers after step
  change semantics (.ordinary .read) () offers after at step
  cases step with
  | ordinary fired => cases fired
  | enter opened => cases opened

#print axioms the_later_child_reads_the_actual_ordered_prefix
#print axioms only_the_finished_packet_is_published
#print axioms no_future_answer_can_be_read

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection.ReachedWordControls
