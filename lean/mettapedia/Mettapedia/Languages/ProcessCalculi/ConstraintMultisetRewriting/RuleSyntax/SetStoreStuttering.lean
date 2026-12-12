module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreDisciplines

/-!
# Stuttering firings on the set store

A firing on the set store stutters when its result is the state, up to the names of its unknowns
(`SetStore.SameRows`). The set-store step `SetStore.Step` counts no stuttering firing, so a firing that takes a row and
makes it again is not a step there, although it is one on the bag store. Which stuttering firings are steps is an axis
of the set store (`SetStore.Stuttering`), with two points:
- `none`: no stuttering firing is a step. This is `SetStore.Step` (`stepWith_none`), and
  `SetStoreSyntax.DisciplinedStep` with a discipline (`disciplinedStepWith_none`).
- `taking`: a stuttering firing that takes a row is a step.

A stuttering firing that takes nothing is a step at neither point, so a rule that only reads and makes fires once for
each instance.

* **Every step at `none` is a step at `taking`** (`stepWith_of_step`).
* **The two points agree on programs whose rules take nothing** (`stepWith_taking_iff_of_no_takes`,
  `disciplinedStepWith_taking_iff_of_no_takes`), so read-only programs sit at both.
* **They differ exactly at stuttering firings that take a row** (`stepWith_taking_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore

open Mettapedia.Logic.LP
open OneFrame (Terms frames ext)
open JointFirings

/-- **Which stuttering firings are steps on the set store.** A firing stutters when its result is the state, up to the
names of its unknowns. -/
inductive Stuttering where
  /-- No stuttering firing is a step. -/
  | none
  /-- A stuttering firing is a step when it takes a row. -/
  | taking
  deriving DecidableEq

variable {signature : LPSignature} [DecidableEq signature.vars]
  [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
  {P : Program (Terms (Term signature))}

/-- **Whether a firing is a step** at a point of the stuttering axis. Under `none` its result must not be the state;
under `taking` only a firing that takes no row must change the state. -/
def Counts : Stuttering → Candidate P → Rows signature → Rows signature → Prop
  | .none, _, rows, after => ¬ SameRows rows after
  | .taking, candidate, rows, after => candidate.selection.taken = [] → ¬ SameRows rows after

/-- **The set-store step at a point of the stuttering axis.** -/
def StepWith (stuttering : Stuttering) (timing : AskTiming) (P : Program (Terms (Term signature)))
    (rows after : Rows signature) : Prop :=
  ∃ candidate : Candidate P, candidate.members ≠ [] ∧ admitted timing rows candidate ∧
    ∃ answer : Subst signature,
      unifyTotal (candidate.information X (represent rows)) = some answer ∧
      after = setResult rows candidate answer ∧ Counts stuttering candidate rows after

/-- **The set-store step is the point where no stuttering firing is a step.** -/
theorem stepWith_none (timing : AskTiming) (P : Program (Terms (Term signature))) :
    StepWith .none timing P = Step timing P := rfl

/-- **Every step that changes the state is a step at every point of the axis.** -/
theorem stepWith_of_step {stuttering : Stuttering} {timing : AskTiming} {rows after : Rows signature}
    (step : Step timing P rows after) : StepWith stuttering timing P rows after := by
  obtain ⟨candidate, nonempty, yes, answer, accepted, result, changed⟩ := step
  refine ⟨candidate, nonempty, yes, answer, accepted, result, ?_⟩
  cases stuttering
  · exact changed
  · exact fun _ => changed

/-- **An admitted firing takes no row exactly when no rule of its members takes.** -/
theorem taken_eq_nil_iff {rows : Rows signature} {candidate : Candidate P}
    (yes : candidate.Admits X (represent rows)) :
    candidate.selection.taken = [] ↔ ∀ m ∈ candidate.members, m.rule.body.take = [] := by
  constructor
  · intro none m inside
    have lengths := (yes.1.2.2.2 m inside).1
    have empty : m.selection.taken = [] := List.flatMap_eq_nil_iff.mp none m inside
    rw [empty, List.length_nil] at lengths
    exact List.eq_nil_of_length_eq_zero lengths
  · intro noTake
    apply List.flatMap_eq_nil_iff.mpr
    intro m inside
    have lengths := (yes.1.2.2.2 m inside).1
    rw [noTake m inside, List.length_nil] at lengths
    exact List.eq_nil_of_length_eq_zero lengths.symm

/-- **On programs whose rules take nothing the two points agree.** -/
theorem stepWith_taking_iff_of_no_takes (noTake : ∀ rule ∈ P, rule.body.take = []) {timing : AskTiming}
    {rows after : Rows signature} : StepWith .taking timing P rows after ↔ Step timing P rows after := by
  constructor
  · rintro ⟨candidate, nonempty, yes, answer, accepted, result, counts⟩
    exact ⟨candidate, nonempty, yes, answer, accepted, result,
      counts ((taken_eq_nil_iff (admitted_after yes)).mpr fun m _ => noTake m.rule m.member)⟩
  · exact stepWith_of_step

/-- **The two points differ exactly at stuttering firings that take a row**: a step at `taking` is a step that
changes the state, or an admitted firing that takes a row and whose result is the state up to the names of its
unknowns. -/
theorem stepWith_taking_iff {timing : AskTiming} {rows after : Rows signature} :
    StepWith .taking timing P rows after ↔
      Step timing P rows after ∨
        ∃ candidate : Candidate P, candidate.members ≠ [] ∧ admitted timing rows candidate ∧
          candidate.selection.taken ≠ [] ∧ ∃ answer : Subst signature,
            unifyTotal (candidate.information X (represent rows)) = some answer ∧
            after = setResult rows candidate answer ∧ SameRows rows after := by
  classical
  constructor
  · rintro ⟨candidate, nonempty, yes, answer, accepted, result, counts⟩
    by_cases same : SameRows rows after
    · by_cases takes : candidate.selection.taken = []
      · exact absurd same (counts takes)
      · exact .inr ⟨candidate, nonempty, yes, takes, answer, accepted, result, same⟩
    · exact .inl ⟨candidate, nonempty, yes, answer, accepted, result, same⟩
  · rintro (step | ⟨candidate, nonempty, yes, takes, answer, accepted, result, -⟩)
    · exact stepWith_of_step step
    · exact ⟨candidate, nonempty, yes, answer, accepted, result, fun none => absurd none takes⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSyntax

open Mettapedia.Logic.LP
open OneFrame (Terms frames ext)
open JointFirings

variable {signature : LPSignature} [DecidableEq signature.vars]
  [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]
  {P : Program (Terms (Term signature))}

/-- **The set-store step with a discipline, at a point of the stuttering axis.** -/
def DisciplinedStepWith (stuttering : SetStore.Stuttering) (discipline : Discipline) (timing : SetStore.AskTiming)
    (P : Program (Terms (Term signature))) (rows after : Finset (Term signature)) : Prop :=
  ∃ bag : SetStore.Candidate P, bag.members ≠ [] ∧ SetStore.admitted timing rows bag ∧ Allowed discipline rows bag ∧
    ∃ answer, unifyTotal (bag.information X (SetStore.represent rows)) = some answer ∧
      after = SetStore.setResult rows bag answer ∧ SetStore.Counts stuttering bag rows after

/-- **The disciplined set-store step is the point where no stuttering firing is a step.** -/
theorem disciplinedStepWith_none (discipline : Discipline) (timing : SetStore.AskTiming)
    (P : Program (Terms (Term signature))) :
    DisciplinedStepWith .none discipline timing P = DisciplinedStep discipline timing P := rfl

/-- A disciplined step at a point of the axis is a step at that point. -/
theorem disciplinedStepWith_is_stepWith {stuttering : SetStore.Stuttering} {discipline : Discipline}
    {timing : SetStore.AskTiming} {rows after : Finset (Term signature)}
    (yes : DisciplinedStepWith stuttering discipline timing P rows after) :
    SetStore.StepWith stuttering timing P rows after := by
  obtain ⟨bag, nonempty, admitted, _, answer, accepted, result, counts⟩ := yes
  exact ⟨bag, nonempty, admitted, answer, accepted, result, counts⟩

/-- **On programs whose rules take nothing the two points agree**, for every discipline. -/
theorem disciplinedStepWith_taking_iff_of_no_takes (noTake : ∀ rule ∈ P, rule.body.take = [])
    {discipline : Discipline} {timing : SetStore.AskTiming} {rows after : Finset (Term signature)} :
    DisciplinedStepWith .taking discipline timing P rows after ↔ DisciplinedStep discipline timing P rows after := by
  constructor
  · rintro ⟨bag, nonempty, admitted, allowed, answer, accepted, result, counts⟩
    exact ⟨bag, nonempty, admitted, allowed, answer, accepted, result,
      counts ((SetStore.taken_eq_nil_iff (SetStore.admitted_after admitted)).mpr fun m _ =>
        noTake m.rule m.member)⟩
  · rintro ⟨bag, nonempty, admitted, allowed, answer, accepted, result, changed⟩
    exact ⟨bag, nonempty, admitted, allowed, answer, accepted, result, fun _ => changed⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSyntax

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.stepWith_taking_iff
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.stepWith_taking_iff_of_no_takes
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSyntax.disciplinedStepWith_taking_iff_of_no_takes
