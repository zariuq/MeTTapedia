module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives
public import Mettapedia.Machines.OrderedProtocol

/-!
# A completed expression collects before issuing its results

The child agenda is a delimited part of the pending work. A child step
uses the same instruction relation as its parent, but puts its immediate
answers in the child's collected word. Closing the delimiter requires an
empty child agenda. The selected word becomes pending returns, so its
subsequent execution order is not necessarily its collection order.
Nested returns resume the enclosing work instead of publishing. A batch
consumer receives the entire word once, without selection or marking.
-/


@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection

open ScheduledAlternatives (Offer Source SourceStep)
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)

variable {World Work Original Answer : Type}

structure Policy (Original Answer : Type) where
  keep : Answer → Bool
  isError : Answer → Bool
  mark : Original → Answer → Answer

inductive Completion (Work Answer : Type) where
  | selected (resume : Option (Answer → Work))
  | batch (resume : List Answer → Work) (observe : List Answer → Work → Work := fun _ => id)
      (interrupt : List Answer → Option Work := fun _ => none)

inductive Job (Work Original Answer : Type) where
  | ordinary (work : Work)
  | collect (original : Original) (inside : List (Job Work Original Answer)) (received : List Answer)
      (completion : Completion Work Answer := .selected none)
  | deliver (answer : Answer)

/-- A batch can expose its reached, still private word to a direct child.
A batch can also ask to act on that word before running another child.
Unless interrupted, a nested collection retains its own boundary. This
selection does not rewrite the suspended tasks or publish the prefix. -/
def Completion.atChild (completion : Completion Work Answer) (received : List Answer) :
    Job Work Original Answer → Job Work Original Answer :=
  match completion with
  | .selected _ => id
  | .batch _ observe interrupt => fun job =>
    match interrupt received with
    | some pending => .ordinary pending
    | none =>
      match job with
      | .ordinary work => .ordinary (observe received work)
      | other => other

theorem Completion.interrupts_child {resume : List Answer → Work} {observe : List Answer → Work → Work}
    {interrupt : List Answer → Option Work} {received : List Answer} {pending : Work}
    (stops : interrupt received = some pending) (job : Job Work Original Answer) :
    (Completion.batch resume observe interrupt).atChild received job = .ordinary pending := by
  simp only [Completion.atChild,stops]

def Completion.Plain (Original : Type) (completion : Completion Work Answer) : Prop :=
  ∀ received (job : Job Work Original Answer), completion.atChild received job = job

theorem Completion.selected_plain (Original : Type) (resume : Option (Answer → Work)) :
    (Completion.selected resume).Plain Original := by intro _ job; cases job <;> rfl

theorem Completion.batch_plain (Original : Type) (resume : List Answer → Work) :
    (Completion.batch resume).Plain Original := by intro _ job; cases job <;> rfl

structure Region (Work Original Answer : Type) where
  original : Original
  agenda : List Work
  completion : Completion Work Answer

abbrev Opening (World Work Original Answer : Type) := World → Work → Region Work Original Answer → World → Prop

def embedOffer : Offer Work Answer → Offer (Job Work Original Answer) Answer
  | .pending work => .pending (.ordinary work)
  | .finished answer => .finished answer

def receive (resume : Option (Answer → Work)) (answer : Answer) : Job Work Original Answer :=
  match resume with
  | none => .deliver answer
  | some parent => .ordinary (parent answer)

def release (mark : Original → Answer → Answer) (original : Original) (chosen : List Answer)
    (resume : Option (Answer → Work) := none) :
    List (Offer (Job Work Original Answer) Answer) :=
  chosen.map fun answer => .pending (receive resume (mark original answer))

inductive Instruction (underlying : ScheduledAlternatives.Instruction World Work Answer) (policy : Policy Original Answer)
    (opening : Opening World Work Original Answer := fun _ _ _ _ => False) :
    ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer where
  | ordinary {work before after word} : underlying work before word after →
      Instruction underlying policy opening (.ordinary work) before (word.map embedOffer) after
  | enter {work before region after} : opening before work region after →
      Instruction underlying policy opening (.ordinary work) before
        [.pending (.collect region.original (region.agenda.map Job.ordinary) [] region.completion)] after
  | child {original before after inside work received completion word} :
      Instruction underlying policy opening (completion.atChild received work) before word after →
      Instruction underlying policy opening (.collect original (inside ++ [work]) received completion) before
        [.pending (.collect original (word.foldl ScheduledAlternatives.push (inside, received)).1
          (word.foldl ScheduledAlternatives.push (inside, received)).2 completion)] after
  | close {original world received selected resume} :
      SuccessPriorityRel policy.isError (received.filter policy.keep) selected →
      Instruction underlying policy opening (.collect original [] received (.selected resume)) world
        (release policy.mark original selected resume) world
  | closeBatch {original world received resume observe interrupt} :
      Instruction underlying policy opening (.collect original [] received (.batch resume observe interrupt)) world
        [.pending (.ordinary (resume received))] world
  | deliver {answer world} :
      Instruction underlying policy opening (.deliver answer) world [.finished answer] world

theorem collection_is_private {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    {original inside received completion before after word}
    (ran : Instruction underlying policy opening (.collect original inside received completion) before word after) :
    word.filterMap Offer.answer? = [] := by
  cases ran with
  | child _ => rfl
  | close _ => simp [release, List.filterMap_map, Function.comp_def, Offer.answer?]
  | closeBatch => rfl

def enclose (older : List (Job Work Original Answer)) (original : Original) (past : List Answer)
    (child : Source World (Job Work Original Answer) Answer)
    (completion : Completion Work Answer := .selected none) :
    Source World (Job Work Original Answer) Answer :=
  ⟨child.world,older ++ [.collect original child.agenda child.reports completion],past⟩

/-- The private agenda takes a step at its reached answer word. The
context is read for the active job only; the next agenda is not stamped
with that word. -/
inductive ChildStep (semantics : ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer)
    (completion : Completion Work Answer) :
    Source World (Job Work Original Answer) Answer → Source World (Job Work Original Answer) Answer → Prop where
  | pop {before after inside work received offers} :
      semantics (completion.atChild received work) before offers after →
      ChildStep semantics completion ⟨before,inside ++ [work],received⟩
        ⟨after,(offers.foldl ScheduledAlternatives.push (inside,received)).1,
          (offers.foldl ScheduledAlternatives.push (inside,received)).2⟩

theorem ChildStep.of_plain {semantics : ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer}
    {completion : Completion Work Answer} {before after : Source World (Job Work Original Answer) Answer}
    (plain : completion.Plain Original) (step : SourceStep semantics before after) :
    ChildStep semantics completion before after := by
  cases step with
  | pop fired => exact .pop (by rwa [plain])

theorem ChildStep.to_plain {semantics : ScheduledAlternatives.Instruction World (Job Work Original Answer) Answer}
    {completion : Completion Work Answer} {before after : Source World (Job Work Original Answer) Answer}
    (step : ChildStep semantics completion before after) (plain : completion.Plain Original) :
    SourceStep semantics before after := by
  cases step with
  | pop fired =>
    rw [plain _ _] at fired
    exact .pop fired

theorem collect_observed_step {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    (older : List (Job Work Original Answer)) (original : Original) (past : List Answer)
    {before after : Source World (Job Work Original Answer) Answer} {completion : Completion Work Answer}
    (ran : ChildStep (Instruction underlying policy opening) completion before after) :
    SourceStep (Instruction underlying policy opening) (enclose older original past before completion)
      (enclose older original past after completion) := by
  cases ran with
  | pop next => exact SourceStep.pop (Instruction.child next)

theorem collect_observed_run {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    (older : List (Job Work Original Answer)) (original : Original) (past : List Answer)
    {before after : Source World (Job Work Original Answer) Answer} {completion : Completion Work Answer}
    (ran : Relation.ReflTransGen (ChildStep (Instruction underlying policy opening) completion) before after) :
    Relation.ReflTransGen (SourceStep (Instruction underlying policy opening))
      (enclose older original past before completion) (enclose older original past after completion) :=
  Relation.ReflTransGen.lift (fun child => enclose older original past child completion)
    (fun _ _ next => collect_observed_step older original past next) _ _ ran

theorem collect_step {underlying : ScheduledAlternatives.Instruction World Work Answer} {policy : Policy Original Answer}
    {opening : Opening World Work Original Answer}
    (older : List (Job Work Original Answer)) (original : Original) (past : List Answer)
    {before after : Source World (Job Work Original Answer) Answer}
    (ran : SourceStep (Instruction underlying policy opening) before after)
    (completion : Completion Work Answer := .selected none)
    (plain : completion.Plain Original := by intro _ job; cases job <;> rfl) :
    SourceStep (Instruction underlying policy opening) (enclose older original past before completion)
      (enclose older original past after completion) := by
  exact collect_observed_step older original past (ChildStep.of_plain plain ran)

theorem collect_run {underlying : ScheduledAlternatives.Instruction World Work Answer} {policy : Policy Original Answer}
    {opening : Opening World Work Original Answer}
    (older : List (Job Work Original Answer)) (original : Original) (past : List Answer)
    {before after : Source World (Job Work Original Answer) Answer}
    (ran : Relation.ReflTransGen (SourceStep (Instruction underlying policy opening)) before after)
    (completion : Completion Work Answer := .selected none)
    (plain : completion.Plain Original := by intro _ job; cases job <;> rfl) :
    Relation.ReflTransGen (SourceStep (Instruction underlying policy opening))
      (enclose older original past before completion) (enclose older original past after completion) :=
  Relation.ReflTransGen.lift (fun child => enclose older original past child completion)
    (fun _ _ next => collect_step older original past next completion plain) _ _ ran

/-- A nonempty child cannot take the closing step, even if the received
prefix already includes a successful value. -/
theorem unfinished_requires_child {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    {original inside received completion before after word}
    (ran : Instruction underlying policy opening (.collect original inside received completion) before word after)
    (pending : inside ≠ []) :
    ∃ next reports, ChildStep (Instruction underlying policy opening) completion ⟨before,inside,received⟩ ⟨after,next,reports⟩ ∧
      word = [.pending (.collect original next reports completion)] := by
  cases ran with
  | child childStep => exact ⟨_,_,.pop childStep,rfl⟩
  | close _ => exact (pending rfl).elim
  | closeBatch => exact (pending rfl).elim

theorem close_exact {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    {original received before after word} {resume : Option (Answer → Work)} :
    Instruction underlying policy opening (.collect original [] received (.selected resume)) before word after ↔
      after = before ∧ ∃ chosen, SuccessPriorityRel policy.isError (received.filter policy.keep) chosen ∧
        word = release policy.mark original chosen resume := by
  constructor
  · intro finished
    generalize empty : ([] : List (Job Work Original Answer)) = inside at finished
    cases finished with
    | child _ => simp at empty
    | close priority => exact ⟨rfl,_,priority,rfl⟩
  · rintro ⟨rfl,_,priority,rfl⟩
    exact .close priority

theorem close_batch_exact {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    {original received before after word} {resume : List Answer → Work} {observe : List Answer → Work → Work}
    {interrupt : List Answer → Option Work} :
    Instruction underlying policy opening (.collect original [] received (.batch resume observe interrupt)) before word after ↔
      after = before ∧ word = [.pending (.ordinary (resume received))] := by
  constructor
  · intro done
    generalize empty : ([] : List (Job Work Original Answer)) = inside at done
    cases done with
    | child _ => simp at empty
    | closeBatch => exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .closeBatch

theorem release_runs {underlying : ScheduledAlternatives.Instruction World Work Answer} {policy : Policy Original Answer}
    {opening : Opening World Work Original Answer}
    (world : World) (older : List (Job Work Original Answer)) (issued past : List Answer) :
    Relation.ReflTransGen (SourceStep (Instruction underlying policy opening))
      ⟨world,older ++ issued.map Job.deliver,past⟩ ⟨world,older,past ++ issued.reverse⟩ := by
  induction issued using List.reverseRecOn generalizing past with
  | nil => simpa only [List.map_nil, List.reverse_nil, List.append_nil] using Relation.ReflTransGen.refl
  | append_singleton remaining answer ih =>
    have first := SourceStep.pop (waiting := older ++ remaining.map Job.deliver) (past := past)
      (Instruction.deliver (underlying := underlying) (policy := policy) (opening := opening)
        (answer := answer) (world := world))
    simp only [List.foldl_cons, List.foldl_nil, ScheduledAlternatives.push] at first
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_singleton, List.singleton_append] at ⊢
    simpa only [List.append_assoc, List.singleton_append] using
      (Relation.ReflTransGen.single first).trans (ih (past ++ [answer]))

theorem release_pending (mark : Original → Answer → Answer) (original : Original) (chosen : List Answer)
    (resume : Option (Answer → Work) := none) :
    (release mark original chosen resume).filterMap Offer.work? =
      (chosen.map (mark original)).map (receive resume) := by
  induction chosen with
  | nil => rfl
  | cons answer rest ih =>
    change (Offer.pending (receive resume (mark original answer)) ::
      release mark original rest resume).filterMap Offer.work? = _
    simp only [List.filterMap_cons, Offer.work?, List.map_cons, ih]

theorem completed_expression {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    (older : List (Job Work Original Answer)) (original : Original) (past : List Answer)
    {before : Source World (Job Work Original Answer) Answer} {world received chosen}
    (ran : Relation.ReflTransGen (SourceStep (Instruction underlying policy opening)) before ⟨world,[],received⟩)
    (priority : SuccessPriorityRel policy.isError (received.filter policy.keep) chosen) :
    Relation.ReflTransGen (SourceStep (Instruction underlying policy opening)) (enclose older original past before)
      ⟨world,older,past ++ (chosen.map (policy.mark original)).reverse⟩ := by
  have collect := collect_run older original past ran
  have issue := SourceStep.pop (waiting := older) (past := past)
    (Instruction.close (underlying := underlying) (opening := opening) (original := original)
      (resume := none) (world := world) priority)
  have agenda := release_pending (Work := Work) policy.mark original chosen
  have silent := collection_is_private (Instruction.close (underlying := underlying) (opening := opening)
    (original := original) (resume := none) (world := world) priority)
  rw [ScheduledAlternatives.pushes_exact, agenda, silent, List.append_nil] at issue
  exact (collect.tail issue).trans (release_runs world older _ past)

/-- Closing a nested expression offers its selected occurrences to the
saved continuation. None is published before that continuation runs. -/
theorem completed_nested_expression {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    (older : List (Job Work Original Answer)) (original : Original) (past : List Answer) (resume : Answer → Work)
    {before : Source World (Job Work Original Answer) Answer} {world received chosen}
    (ran : Relation.ReflTransGen (SourceStep (Instruction underlying policy opening)) before ⟨world,[],received⟩)
    (priority : SuccessPriorityRel policy.isError (received.filter policy.keep) chosen) :
    Relation.ReflTransGen (SourceStep (Instruction underlying policy opening))
      (enclose older original past before (.selected (some resume)))
      ⟨world,older ++ chosen.map (fun answer => .ordinary (resume (policy.mark original answer))),past⟩ := by
  have collect := collect_run older original past ran (.selected (some resume))
  have close := Instruction.close (underlying := underlying) (opening := opening) (original := original)
    (resume := some resume) (world := world) priority
  have issue := SourceStep.pop (waiting := older) (past := past) close
  rw [ScheduledAlternatives.pushes_exact, collection_is_private close, List.append_nil] at issue
  rw [release_pending policy.mark original chosen (some resume)] at issue
  simpa only [List.map_map, Function.comp_def, receive] using collect.tail issue

/-- The child run hands its whole word to one continuation. The
continuation starts in the reached world, with occurrence order intact. -/
theorem completed_observed_batch {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    (older : List (Job Work Original Answer)) (original : Original) (past : List Answer)
    (resume : List Answer → Work) (observe : List Answer → Work → Work)
    {interrupt : List Answer → Option Work}
    {before : Source World (Job Work Original Answer) Answer}
    {world received} (ran : Relation.ReflTransGen
      (ChildStep (Instruction underlying policy opening) (.batch resume observe interrupt)) before ⟨world,[],received⟩) :
    Relation.ReflTransGen (SourceStep (Instruction underlying policy opening))
      (enclose older original past before (.batch resume observe interrupt))
      ⟨world,older ++ [.ordinary (resume received)],past⟩ := by
  have children := collect_observed_run older original past ran
  have finish : SourceStep (Instruction underlying policy opening)
      (enclose older original past ⟨world,[],received⟩ (.batch resume observe interrupt))
      ⟨world,older ++ [.ordinary (resume received)],past⟩ :=
    SourceStep.pop (waiting := older) (past := past) Instruction.closeBatch
  exact children.tail finish

theorem completed_batch {underlying : ScheduledAlternatives.Instruction World Work Answer}
    {policy : Policy Original Answer} {opening : Opening World Work Original Answer}
    (older : List (Job Work Original Answer)) (original : Original) (past : List Answer)
    (resume : List Answer → Work) {before : Source World (Job Work Original Answer) Answer}
    {world received} (ran : Relation.ReflTransGen (SourceStep (Instruction underlying policy opening))
      before ⟨world,[],received⟩) :
    Relation.ReflTransGen (SourceStep (Instruction underlying policy opening))
      (enclose older original past before (.batch resume))
      ⟨world,older ++ [.ordinary (resume received)],past⟩ :=
  completed_observed_batch older original past resume _ (Relation.ReflTransGen.mono
    (fun _ _ step => ChildStep.of_plain (Completion.batch_plain _ resume) step) _ _ ran)

#print axioms collection_is_private
#print axioms collect_run
#print axioms unfinished_requires_child
#print axioms close_exact
#print axioms close_batch_exact
#print axioms release_pending
#print axioms completed_expression
#print axioms completed_nested_expression
#print axioms completed_observed_batch
#print axioms completed_batch

namespace Controls

open Mettapedia.Machines.ProgressObservation (observePath)

inductive FixtureAnswer where
  | success (answer : Nat)
  | failed
  | received (answer world : Nat)

inductive FixtureWork where
  | enter
  | early
  | late
  | resume (answer : FixtureAnswer)

def policy : Policy Unit FixtureAnswer where
  keep := fun _ => true
  isError := fun | .failed => true | _ => false
  mark := fun _ answer => answer

inductive Core : ScheduledAlternatives.Instruction Nat FixtureWork FixtureAnswer where
  | success {world} : Core .early world [.finished (.success 5)] world
  | lateError {world} : Core .late world [.finished .failed] (world + 1)
  | receives {world value} : Core (.resume (.success value)) world [.finished (.received value world)] world

inductive Opens : Opening Nat FixtureWork Unit FixtureAnswer where
  | nested {world} : Opens world .enter ⟨(), [.late, .early, .early], .selected (some FixtureWork.resume)⟩ world

private abbrev Jobs := Job FixtureWork Unit FixtureAnswer
abbrev Step := SourceStep (Instruction Core policy Opens)

private theorem early (agenda : List Jobs) (past : List FixtureAnswer) :
    Step ⟨0, agenda ++ [.ordinary .early], past⟩ ⟨0, agenda, past ++ [.success 5]⟩ :=
  SourceStep.pop (waiting := agenda) (past := past) (world := 0)
    (Instruction.ordinary (policy := policy) (opening := Opens) Core.success)

private theorem late (past : List FixtureAnswer) :
    Step ⟨0, [.ordinary .late], past⟩ ⟨1, [], past ++ [.failed]⟩ :=
  SourceStep.pop (waiting := []) (past := past) (world := 0)
    (Instruction.ordinary (policy := policy) (opening := Opens) Core.lateError)

/-- Two successful occurrences survive, the later error is suppressed, and
both resumptions happen in the world left by the failed child. -/
theorem the_parent_gets_each_success_after_the_later_effect :
    Relation.ReflTransGen Step
      ⟨0,[.ordinary .enter],[]⟩ ⟨1,[],[.received 5 1,.received 5 1]⟩ := by
  let inside : Source Nat Jobs FixtureAnswer := ⟨0,[.ordinary .late,.ordinary .early,.ordinary .early],[]⟩
  have entering : Step ⟨0,[.ordinary .enter],[]⟩
      (enclose [] () [] inside (.selected (some FixtureWork.resume))) :=
    SourceStep.pop (waiting := []) (past := []) (world := 0)
      (Instruction.enter (underlying := Core) (policy := policy) Opens.nested)
  have first : Step inside ⟨0,[.ordinary .late,.ordinary .early],[.success 5]⟩ :=
    early [.ordinary .late,.ordinary .early] []
  have second := early [.ordinary .late] [.success 5]
  have finish := late [.success 5,.success 5]
  have children : Relation.ReflTransGen Step inside ⟨1,[],[.success 5,.success 5,.failed]⟩ :=
    ((Relation.ReflTransGen.single first).tail second).tail finish
  have priority : SuccessPriorityRel policy.isError
      ([.success 5,.success 5,.failed].filter policy.keep) [.success 5,.success 5] := by
    exact .successes ⟨.success 5, List.mem_cons_self, rfl⟩
  have closed := completed_nested_expression [] () [] FixtureWork.resume children priority
  have parentFirst : Step ⟨1,[.ordinary (.resume (.success 5)),.ordinary (.resume (.success 5))],[]⟩
      ⟨1,[.ordinary (.resume (.success 5))],[.received 5 1]⟩ :=
    SourceStep.pop (waiting := ([.ordinary (.resume (.success 5))] : List Jobs)) (past := []) (world := 1)
      (Instruction.ordinary (policy := policy) (opening := Opens) (Core.receives (value := 5)))
  have parentLast : Step ⟨1,[.ordinary (.resume (.success 5))],[.received 5 1]⟩
      ⟨1,[],[.received 5 1,.received 5 1]⟩ :=
    SourceStep.pop (waiting := []) (past := [FixtureAnswer.received 5 1]) (world := 1)
      (Instruction.ordinary (policy := policy) (opening := Opens) (Core.receives (value := 5)))
  exact (((Relation.ReflTransGen.single entering).trans closed).tail parentFirst).tail parentLast

abbrev compiled := ScheduledAlternatives.machine Unit (Instruction Core policy Opens)

theorem only_parent_answers_publish_on_transform :
    ∃ (start last : Fired compiled) (path : Quiver.Path start last),
      Represents start (ScheduledAlternatives.quiescent Unit ⟨0,[.ordinary .enter],[]⟩) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ⟨1,[],[.received 5 1,.received 5 1]⟩) ∧
      observePath (publication compiled) path = [.received 5 1,.received 5 1] :=
  ScheduledAlternatives.source_run_fires Unit the_parent_gets_each_success_after_the_later_effect

theorem early_success_cannot_resume_before_a_pending_child :
    ¬ Instruction Core policy Opens
      (.collect () [.ordinary .late] [.success 5] (.selected (some FixtureWork.resume)))
      0 [.pending (.ordinary (.resume (.success 5)))] 0 := by
  intro run
  obtain ⟨_,_,_,offered⟩ := unfinished_requires_child run (by simp)
  cases List.singleton_inj.mp offered

theorem a_batch_consumer_receives_the_older_error_and_both_duplicates
    (receiveWord : List FixtureAnswer → FixtureWork) :
    Relation.ReflTransGen Step
      (enclose [] () [] ⟨0,[.ordinary .late,.ordinary .early,.ordinary .early],[]⟩ (.batch receiveWord))
      ⟨1,[.ordinary (receiveWord [.success 5,.success 5,.failed])],[]⟩ := by
  apply completed_batch
  exact ((Relation.ReflTransGen.single (early [.ordinary .late,.ordinary .early] [])).tail
    (early [.ordinary .late] [.success 5])).tail (late [.success 5,.success 5])

#print axioms the_parent_gets_each_success_after_the_later_effect
#print axioms only_parent_answers_publish_on_transform
#print axioms early_success_cannot_resume_before_a_pending_child
#print axioms a_batch_consumer_receives_the_older_error_and_both_duplicates

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection
