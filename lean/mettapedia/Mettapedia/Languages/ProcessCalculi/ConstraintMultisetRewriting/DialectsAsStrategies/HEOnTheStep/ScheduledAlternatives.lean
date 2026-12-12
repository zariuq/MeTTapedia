module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.FramedMachines

/-!
# Pending alternatives and immediate answers

An HE instruction issues a word of pending alternatives and finished
top-level answers. A push appends a pending alternative to the source
agenda, or appends a finished answer to the report word. The next source
instruction pops the latest pending alternative. In the framed machine,
the stack's top is first and immediate answers are drained through the
existing single-answer publication instruction before the next pop.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives

open Mettapedia.Machines.ProgressObservation (observePath)

variable {W Work Frame Answer : Type}

inductive Offer (Work Answer : Type) where
  | pending (work : Work)
  | finished (answer : Answer)

def Offer.work? : Offer Work Answer → Option Work
  | .pending work => some work
  | .finished _ => none

def Offer.answer? : Offer Work Answer → Option Answer
  | .pending _ => none
  | .finished answer => some answer

def push (state : List Work × List Answer) : Offer Work Answer → List Work × List Answer
  | .pending work => (state.1 ++ [work], state.2)
  | .finished answer => (state.1, state.2 ++ [answer])

theorem pushes_exact (word : List (Offer Work Answer)) (agenda : List Work) (past : List Answer) :
    word.foldl push (agenda,past) = (agenda ++ word.filterMap Offer.work?, past ++ word.filterMap Offer.answer?) := by
  induction word generalizing agenda past with
  | nil => simp
  | cons offer rest ih =>
    cases offer <;> simp [List.foldl_cons, push, ih, List.filterMap_cons, Offer.work?, Offer.answer?, List.append_assoc]

abbrev Instruction (W Work Answer : Type) := Work → W → List (Offer Work Answer) → W → Prop

structure Source (W Work Answer : Type) where
  world : W
  agenda : List Work
  reports : List Answer

/-- The source agenda is oldest first. Publication is part of the push,
not a second search over the list of pending continuations. -/
inductive SourceStep (instruction : Instruction W Work Answer) : Source W Work Answer → Source W Work Answer → Prop where
  | pop {world reached waiting work word past} : instruction work world word reached →
      SourceStep instruction ⟨world,waiting ++ [work],past⟩
        ⟨reached,(word.foldl push (waiting,past)).1,(word.foldl push (waiting,past)).2⟩

structure Control (Work Answer : Type) where
  pending : List Work
  ready : List Answer

def publishNext (control : Control Work Answer) : Option (Answer × Control Work Answer) :=
  match control.ready with
  | [] => none
  | answer :: remaining => some (answer, {control with ready := remaining})

def machine (Frame : Type) (instruction : Instruction W Work Answer) : FramedMachine W (Control Work Answer) Frame Answer where
  transition world before reached after :=
    ∃ work waiting word, before.1 = ⟨work :: waiting,[]⟩ ∧
      after.1 = ⟨(word.filterMap Offer.work?).reverse ++ waiting,word.filterMap Offer.answer?⟩ ∧
      after.2 = before.2 ∧ instruction work world word reached
  publish := publishNext

def quiescent (Frame : Type) (state : Source W Work Answer) : Config W (Control Work Answer) Frame Answer :=
  ⟨state.world,⟨state.agenda.reverse,[]⟩,[],state.reports⟩

def settled (state : Config W (Control Work Answer) Frame Answer) : Source W Work Answer :=
  ⟨state.world,state.control.pending.reverse,state.emitted ++ state.control.ready⟩

@[simp] theorem settled_quiescent (Frame : Type) (state : Source W Work Answer) :
    settled (quiescent Frame state) = state := by cases state; simp [settled, quiescent]

theorem machine_local (Frame : Type) (instruction : Instruction W Work Answer) : (machine Frame instruction).Local := by
  intro world reached current next stack after move
  obtain ⟨work, waiting, word, shape, planned, same, fired⟩ := move
  exact ⟨[],[],stack,rfl,same,fun _ => ⟨work,waiting,word,shape,planned,rfl,fired⟩⟩

theorem dispatch {instruction : Instruction W Work Answer} {work waiting world reached word}
    (run : instruction work world word reached) (frames : List Frame) (past : List Answer) :
    (machine Frame instruction).Step ⟨world,⟨work :: waiting,[]⟩,frames,past⟩
      ⟨reached,⟨(word.filterMap Offer.work?).reverse ++ waiting,word.filterMap Offer.answer?⟩,frames,past⟩ :=
  .internal ⟨work, waiting, word, rfl, rfl, rfl, run⟩

theorem next_report_forced {instruction : Instruction W Work Answer} (world : W) (waiting : List Work)
    (answer : Answer) (later past : List Answer) {after : Config W (Control Work Answer) Frame Answer} :
    (machine Frame instruction).Step ⟨world,⟨waiting,answer :: later⟩,[],past⟩ after ↔
      after = ⟨world,⟨waiting,later⟩,[],past ++ [answer]⟩ := by
  constructor
  · intro step
    cases step with
    | internal moved =>
      obtain ⟨_,_,_,control,_,_,_⟩ := moved
      have impossible : answer :: later = [] := congrArg Control.ready control
      cases impossible
    | publish published =>
      change some (answer, Control.mk waiting later) = some _ at published
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj published)
      rfl
  · rintro rfl
    exact .publish rfl

theorem drain {instruction : Instruction W Work Answer} (world : W) (waiting : List Work)
    (ready past : List Answer) : Relation.ReflTransGen (machine Frame instruction).Step
      ⟨world,⟨waiting,ready⟩,[],past⟩ ⟨world,⟨waiting,[]⟩,[],past ++ ready⟩ := by
  induction ready generalizing past with
  | nil => simpa only [List.append_nil] using Relation.ReflTransGen.refl
  | cons answer rest ih =>
    have first : (machine Frame instruction).Step ⟨world,⟨waiting,answer :: rest⟩,[],past⟩
        ⟨world,⟨waiting,rest⟩,[],past ++ [answer]⟩ := .publish rfl
    exact (Relation.ReflTransGen.single first).trans (by
      simpa only [List.append_assoc, List.singleton_append] using ih (past ++ [answer]))

theorem SourceStep.lift {instruction : Instruction W Work Answer} {before after : Source W Work Answer}
    (move : SourceStep instruction before after) : Relation.ReflTransGen (machine Frame instruction).Step
      (quiescent Frame before) (quiescent Frame after) := by
  cases move with
  | @pop world reached waiting work word past ran =>
    simp only [pushes_exact, quiescent, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact (Relation.ReflTransGen.single (dispatch ran [] past)).trans (drain ..)

theorem reflects {instruction : Instruction W Work Answer}
    {before after : Config W (Control Work Answer) Frame Answer} (move : (machine Frame instruction).Step before after) :
    Relation.ReflTransGen (SourceStep instruction) (settled before) (settled after) := by
  cases move with
  | @internal world reached current next stack changed past moved =>
    obtain ⟨work, waiting, word, shape, planned, _, fired⟩ := moved
    change current = _ at shape
    change next = _ at planned
    subst current
    subst next
    apply Relation.ReflTransGen.single
    simpa only [settled, pushes_exact, List.reverse_cons, List.reverse_append, List.reverse_reverse, List.append_nil] using
      (SourceStep.pop (waiting := waiting.reverse) (past := past) fired)
  | @publish world current next first past emitted =>
    obtain ⟨pending, ready⟩ := current
    cases ready with
    | nil => cases emitted
    | cons answer rest =>
      change some (answer, ⟨pending,rest⟩) = some (first,next) at emitted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj emitted)
      simpa only [settled, List.append_assoc, List.singleton_append] using Relation.ReflTransGen.refl

/-- A finite source run agrees with the corresponding framed run between
publication boundaries. Intermediate draining is silent in the source;
no pending task is run during it. -/
theorem run_iff (Frame : Type) (instruction : Instruction W Work Answer) (before after : Source W Work Answer) :
    Relation.ReflTransGen (SourceStep instruction) before after ↔
      Relation.ReflTransGen (machine Frame instruction).Step (quiescent Frame before) (quiescent Frame after) := by
  constructor
  · intro run
    induction run with
    | refl => exact .refl
    | tail _ move ih => exact ih.trans move.lift
  · intro run
    have projection {first last : Config W (Control Work Answer) Frame Answer}
        (path : Relation.ReflTransGen (machine Frame instruction).Step first last) :
        Relation.ReflTransGen (SourceStep instruction) (settled first) (settled last) := by
      induction path with
      | refl => exact .refl
      | tail _ move ih => exact ih.trans (reflects move)
    simpa only [settled_quiescent] using projection run

theorem source_run_fires (Frame : Type) {instruction : Instruction W Work Answer} {before after : Source W Work Answer}
    (run : Relation.ReflTransGen (SourceStep instruction) before after) :
    ∃ (first last : Fired (machine Frame instruction)) (path : Quiver.Path first last),
      Represents first (quiescent Frame before) ∧ Represents last (quiescent Frame after) ∧
      observePath (publication (machine Frame instruction)) path = after.reports.drop before.reports.length := by
  have walked := (run_iff Frame instruction before after).mp run
  obtain ⟨first, start⟩ := exists_represents (quiescent Frame before)
  obtain ⟨_, word, traced⟩ := (machine Frame instruction).path_has_answerTrace walked
  obtain ⟨last, path, finishes, _, observed⟩ := answerTrace_fires (machine_local Frame instruction) start traced
  have final : after.reports = before.reports ++ word := FramedMachine.answerTrace_emitted traced
  exact ⟨first,last,path,start,finishes,by rw [observed,final,List.drop_left]⟩

#print axioms pushes_exact
#print axioms machine_local
#print axioms next_report_forced
#print axioms run_iff
#print axioms source_run_fires

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ScheduledAlternatives
