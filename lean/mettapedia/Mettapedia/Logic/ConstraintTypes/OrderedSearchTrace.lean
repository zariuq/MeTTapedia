module

public import Mettapedia.Logic.ConstraintTypes.OrderedSearch
public import Mettapedia.Logic.ConstraintTypes.Execution

/-! Adequacy of the ordered word rules for the compositional trace
operations. The source rules need not inspect an executable evaluator.
The only parameter of the comparison is the contract for atomic actions. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ConstraintTypes.OrderedSearch

variable {Atom Frame Issue : Type}

abbrev Search (Frame Issue : Type) := Trace Frame Issue Empty

def emit (frames : List Frame) (after : Search Frame Issue) : Search Frame Issue :=
  match frames with
  | [] => after
  | first :: rest => .answer first (emit rest after)

def Word.trace (word : Word Frame Issue) : Search Frame Issue :=
  emit word.frames (word.stop.elim .done .fault)

def Word.read (result : Search Frame Issue) : Word Frame Issue :=
  ⟨result.answers, result.terminalFault⟩

@[simp] theorem Word.trace_read (result : Search Frame Issue) : (Word.read result).trace = result := by
  induction result with
  | done => rfl
  | fault _ => rfl
  | effect impossible _ => cases impossible
  | answer first rest ih => exact congrArg (Trace.answer first) ih

@[simp] theorem Word.read_trace (word : Word Frame Issue) : Word.read word.trace = word := by
  rcases word with ⟨frames, status⟩
  induction frames with
  | nil => cases status <;> rfl
  | cons first rest ih =>
    have answersAgree := congrArg Word.frames ih
    have statusAgrees := congrArg Word.stop ih
    change Word.mk (first :: (Word.read (Word.trace ⟨rest, status⟩)).frames)
      (Word.read (Word.trace ⟨rest, status⟩)).stop = _
    rw [answersAgree, statusAgrees]

private theorem append_exhausted (first : List Frame) (last : Word Frame Issue) :
    (Word.trace ⟨first, none⟩).append last.trace = Word.trace ⟨first ++ last.frames, last.stop⟩ := by
  induction first with
  | nil => rfl
  | cons head rest ih => exact congrArg (Trace.answer head) ih

private theorem append_stopped (first : List Frame) (reason : Issue) (later : Search Frame Issue) :
    (Word.trace ⟨first, some reason⟩).append later = Word.trace ⟨first, some reason⟩ := by
  induction first with
  | nil => rfl
  | cons head rest ih => exact congrArg (Trace.answer head) ih

/-- Interpret the search constructors in the trace algebra. This is only
the comparison presentation, not the source definition of search. -/
def traceOf (primitive : Atom → Search Frame Issue) : Plan Atom Frame Issue → Search Frame Issue
  | .failure => .done
  | .offer frame => .answer frame .done
  | .stopped reason => .fault reason
  | .atomic action => primitive action
  | .choice left right => (traceOf primitive left).append (traceOf primitive right)
  | .seq first next => (traceOf primitive first).bind fun frame => traceOf primitive (next frame)
  | .consume word next => word.trace.bind fun frame => traceOf primitive (next frame)
  | .inspect test select => traceOf primitive (select (Word.read (traceOf primitive test)))
termination_by structural plan => plan

theorem traceOf_probe (primitive : Atom → Search Frame Issue) (test present absent : Plan Atom Frame Issue) :
    traceOf primitive (Plan.probe test present absent) =
      match traceOf primitive test with
      | .done => traceOf primitive absent
      | .answer _ _ => traceOf primitive present
      | .fault reason => .fault reason
      | .effect impossible _ => nomatch impossible := by
  unfold Plan.probe
  rw [traceOf]
  cases examined : traceOf primitive test with
  | done => rfl
  | answer first rest => rfl
  | fault reason => rfl
  | effect impossible _ => cases impossible

theorem traceOf_soft (primitive : Atom → Search Frame Issue) (test : Plan Atom Frame Issue)
    (present : Frame → Plan Atom Frame Issue) (absent : Plan Atom Frame Issue) :
    traceOf primitive (Plan.soft test present absent) =
      match traceOf primitive test with
      | .done => traceOf primitive absent
      | .answer first rest => (Trace.answer first rest).bind (fun frame => traceOf primitive (present frame))
      | .fault reason => .fault reason
      | .effect impossible _ => nomatch impossible := by
  unfold Plan.soft
  rw [traceOf]
  cases examined : traceOf primitive test with
  | done => rfl
  | fault reason => rfl
  | effect impossible _ => cases impossible
  | answer first rest =>
    change traceOf primitive (.consume (Word.read (Trace.answer first rest)) present) = _
    simp only [traceOf, Word.trace_read]

def AtomicAgreement (primitive : Atom → Search Frame Issue) (judgment : Atom → Word Frame Issue → Prop) : Prop :=
  ∀ action word, judgment action word ↔ primitive action = word.trace

private theorem traceOf_consume_cons (primitive : Atom → Search Frame Issue) (frame : Frame)
    (rest : List Frame) (stop : Option Issue) (next : Frame → Plan Atom Frame Issue) :
    traceOf primitive (.consume ⟨frame :: rest, stop⟩ next) =
      (traceOf primitive (next frame)).append (traceOf primitive (.consume ⟨rest, stop⟩ next)) := by
  simp only [traceOf, Word.trace, emit, Trace.bind]

theorem Searches.sound {primitive : Atom → Search Frame Issue} {judgment : Atom → Word Frame Issue → Prop}
    (atoms : AtomicAgreement primitive judgment) {plan : Plan Atom Frame Issue} {word : Word Frame Issue}
    (source : Searches judgment plan word) : traceOf primitive plan = word.trace := by
  induction source with
  | failure | offer _ | stopped _ => rfl
  | atom observed => exact (atoms _ _).mp observed
  | choiceNext _ _ left right => simpa only [traceOf, left, right] using append_exhausted _ _
  | choiceStops _ left => simpa only [traceOf, left] using append_stopped _ _ _
  | seq _ _ first after => simpa only [traceOf, first] using after
  | @consumeEnd status next => cases status <;> rfl
  | consumeNext _ _ first after =>
    rw [traceOf_consume_cons, first, after, append_exhausted]
  | consumeStops _ first =>
    rw [traceOf_consume_cons, first, append_stopped]
  | inspect _ _ probe selected => simpa only [traceOf, probe, Word.read_trace] using selected

private theorem read_append_exhausted (first last : Search Frame Issue) (ended : first.terminalFault = none) :
    Word.read (first.append last) = ⟨first.answers ++ last.answers, last.terminalFault⟩ := by
  have firstTrace : first = (Word.mk first.answers (none : Option Issue)).trace :=
    (Word.trace_read first).symm.trans (congrArg Word.trace (by simp only [Word.read, ended]))
  have glued := (congrArg (fun part => part.append last) firstTrace).trans
    (congrArg (Trace.append _) (Word.trace_read last).symm)
  rw [glued, append_exhausted, Word.read_trace]
  rfl

private theorem read_append_stopped (first last : Search Frame Issue) (issue : Issue)
    (stopped : first.terminalFault = some issue) : Word.read (first.append last) = ⟨first.answers, some issue⟩ := by
  have firstTrace : first = (Word.mk first.answers (some issue)).trace :=
    (Word.trace_read first).symm.trans (congrArg Word.trace (by simp only [Word.read, stopped]))
  have glued := congrArg (fun part => part.append last) firstTrace
  rw [glued, append_stopped, Word.read_trace]

private theorem split_complete {judgment : Atom → Word Frame Issue → Prop} {left right : Plan Atom Frame Issue}
    {first last : Search Frame Issue} (runLeft : Searches judgment left (Word.read first))
    (runRight : Searches judgment right (Word.read last)) :
    Searches judgment (.choice left right) (Word.read (first.append last)) := by
  cases ended : first.terminalFault with
  | none =>
    rw [read_append_exhausted first last ended]
    exact .choiceNext (by simpa only [Word.read, ended] using runLeft) runRight
  | some issue =>
    rw [read_append_stopped first last issue ended]
    exact .choiceStops (by simpa only [Word.read, ended] using runLeft)

private theorem consume_complete {judgment : Atom → Word Frame Issue → Prop} (step : Frame → Plan Atom Frame Issue)
    (visited : Frame → Search Frame Issue) (each : ∀ frame, Searches judgment (step frame) (Word.read (visited frame)))
    (word : Word Frame Issue) : Searches judgment (.consume word step) (Word.read (word.trace.bind visited)) := by
  obtain ⟨frames, status⟩ := word
  induction frames with
  | nil => cases status <;> exact .consumeEnd
  | cons frame rest ih =>
    change Searches judgment (.consume ⟨frame :: rest, status⟩ step)
      (Word.read ((visited frame).append ((Word.trace ⟨rest, status⟩).bind visited)))
    cases ended : (visited frame).terminalFault with
    | none =>
      rw [read_append_exhausted _ _ ended]
      exact .consumeNext (by simpa only [Word.read, ended] using each frame) ih
    | some reason =>
      rw [read_append_stopped _ _ reason ended]
      exact .consumeStops (by simpa only [Word.read, ended] using each frame)

theorem Searches.complete {primitive : Atom → Search Frame Issue} {judgment : Atom → Word Frame Issue → Prop}
    (atoms : AtomicAgreement primitive judgment) (plan : Plan Atom Frame Issue) :
    Searches judgment plan (Word.read (traceOf primitive plan)) := by
  induction plan with
  | failure => exact .failure
  | offer frame => exact .offer frame
  | stopped issue => exact .stopped issue
  | atomic action => exact .atom ((atoms action _).mpr (Word.trace_read _).symm)
  | choice _ _ left right => exact split_complete left right
  | seq start next first each =>
    apply Searches.seq first
    simpa only [traceOf, Word.trace_read] using consume_complete next _ each (Word.read (traceOf primitive start))
  | consume word next each => exact consume_complete next _ each word
  | inspect _ _ test onWord => exact .inspect test (onWord _)

theorem search_iff {primitive : Atom → Search Frame Issue} {judgment : Atom → Word Frame Issue → Prop}
    (atoms : AtomicAgreement primitive judgment) (plan : Plan Atom Frame Issue) (word : Word Frame Issue) :
    Searches judgment plan word ↔ Word.read (traceOf primitive plan) = word := by
  constructor
  · intro derived
    rw [derived.sound atoms, Word.read_trace]
  · intro fires
    exact fires ▸ Searches.complete atoms plan

end Mettapedia.Logic.ConstraintTypes.OrderedSearch
