module

public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietFold

/-!
# When a streaming fold can run over a collected bag

The streaming implementation uses the last answer of each callback.
The proposed replacement collects the entire generator, chooses a
listing and takes the first update at each element. The observation
includes writes, errors and unfinished computations.

Three local tests characterize the replacement for every generator,
initial state and bag listing. One input tests the callback choice.
Two inputs test exchange. A later fault or pause tests whether the
callback can be deferred at all. This proof uses two distinguishable
stops, a pause and an inhabitant of the error type. A particular
generator can have weaker admissibility conditions.

The callback is a fixed trace function of the input and accumulator.
If it depends on an external store, either fix the captured read view or
justify that moving those reads is safe before applying this result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Quiet.Fold

open Mettapedia.Logic.ConstraintTypes (Trace)

variable {A B F E : Type}

def delayed (step : A → B → Run B F E) (order : List A → List A) (gen : Run A F E) (b : B) :=
  collectInto gen fun xs => drive .first step (Trace.ofAnswers (order xs)) b

def Silent (t : Run B F E) := t.terminalFault = none ∧ t.effects = []

variable (step : A → B → Run B F E)

def results (a : A) (b : B) := (step a b).answers

/-- Syntactic order is recoverable from a list but need not be
recoverable from a bag. Test every admissible listing. -/
def MayCollect : Prop :=
  ∀ order : List A → List A, (∀ xs, (order xs).Perm xs) →
    ∀ gen b, drive .last step gen b = delayed step order gen b

theorem MayCollect.choice (h : MayCollect step) (a : A) (b : B) :
    Compatible (step a b) := by
  have one := h id (fun _ => .refl _) (yields a) b
  change drive .last step (yields a) b = drive .first step (yields a) b at one
  rw [drive_one,drive_one] at one
  exact (commit_iff b _).mp one.symm

/-- A later failure must remain observable. An event followed by a
pause can distinguish a premature pause even with no possible errors. -/
theorem silent_before_failure (witness : F ⊕ E) (t : Run B F E)
    (k : List B → Run B F E)
    (neutral : ∀ failure, (collectInto t k).bind (fun _ => .fault failure) =
      (Trace.fault failure : Run B F E))
    (visible : ∀ e, (collectInto t k).bind (fun _ => .effect e (.fault .pending)) =
      (Trace.effect e (.fault .pending) : Run B F E)) : Silent t := by
  induction t generalizing k with
  | done => exact ⟨rfl,rfl⟩
  | answer x t ih => exact ih (fun xs => k (x::xs)) neutral visible
  | effect => cases neutral .pending
  | fault f =>
    cases f with
    | pending =>
      cases witness with
      | inl f => cases neutral (.raised f)
      | inr e => cases visible e
    | raised => cases neutral .pending

theorem MayCollect.silent (h : MayCollect step) (witness : F) (a : A) (b : B) :
    Silent (step a b) := by
  refine silent_before_failure (.inl witness) _ (fun xs => yields (xs.getLast?.getD b)) ?_ ?_
  · exact fun f => h id (fun _ => .refl _) (.answer a (.fault f)) b
  · exact fun e => h id (fun _ => .refl _) (.answer a (.effect e (.fault .pending))) b

theorem commit_silent (t : Run B F E) (silent : Silent t) (b : B) :
    commit .last b t = yields (update .last b t.answers) := by
  rw [commit_result b (c := .last) (t := t) silent.1,select,silent.2,emit]

/-- Delaying a silent update preserves even a generator that is
interrupted after an arbitrary prefix. -/
theorem delay_last (silent : ∀ a b, Silent (step a b)) (gen : Run A F E) (b : B) :
    drive .last step gen b = collectInto gen
      (fun xs => yields (iterate (results step) .last xs b)) := by
  induction gen generalizing b with
  | done | fault => rfl
  | effect e t ih => exact congrArg (Trace.effect e) (ih b)
  | answer a t ih =>
    rw [drive,commit_silent _ (silent a b),yields,Trace.bind_answer,ih]
    rfl

theorem iterate_delayed (silent : ∀ a b, Silent (step a b))
    (choice : ∀ a b, Compatible (step a b)) (xs : List A) (b : B) :
    drive .first step (Trace.ofAnswers xs) b = yields (iterate (results step) .last xs b) := by
  rw [(drive_iff step).mpr choice,delay_last step silent,collect_word]

/-- The order test is on actual state updates, even when two updates
would yield the same *number* of answers. -/
def Exchange : Prop :=
  ∀ x y b, next (results step) .last y (next (results step) .last x b) =
    next (results step) .last x (next (results step) .last y b)

theorem MayCollect.exchange (h : MayCollect step) (witness : F) : Exchange step := by
  intro x y b
  have observed := h List.reverse List.reverse_perm (Trace.ofAnswers [x,y]) b
  have silent := MayCollect.silent step h witness
  rw [delay_last step silent,collect_word,delayed,collect_word,
    iterate_delayed step silent (MayCollect.choice step h)] at observed
  exact (Trace.answer.inj observed).1

theorem mayCollect_of_local (silent : ∀ x b, Silent (step x b))
    (choice : ∀ x b, Compatible (step x b)) (swap : Exchange step) : MayCollect step := by
  intro order perm gen b
  rw [delay_last step silent,delayed]
  apply congrArg (collectInto gen)
  funext xs
  rw [iterate_delayed step silent choice,(exchanges _ .last).mpr swap b _ _ (perm xs)]

theorem mayCollect_iff (witness : F) :
    MayCollect step ↔ (∀ x b, Silent (step x b)) ∧
      (∀ x b, Compatible (step x b)) ∧ Exchange step := by
  constructor
  · intro h
    exact ⟨MayCollect.silent step h witness,(MayCollect.choice step h),MayCollect.exchange step h witness⟩
  · exact fun ⟨silent,choice,swap⟩ => mayCollect_of_local step silent choice swap

end Mettapedia.GSLT.Compilation.AnswerSearch.Quiet.Fold
