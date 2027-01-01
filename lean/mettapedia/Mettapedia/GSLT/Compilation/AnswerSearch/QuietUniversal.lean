module

public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietPolicy

/-!
# Universal search, its first counterexample and error placement

Each generator answer is tested for a successful predicate packet.
A counterexample requires a completed negative predicate search. One
counterexample suffices even if the remaining generator never finishes.
The universal answer requires completion of the generator itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Quiet

open Mettapedia.Logic.ConstraintTypes (Trace)

variable {A B C F E : Type}

def exhaustedEmpty (t : Run A F E) : Prop :=
  t.terminalFault = none ∧ t.answers = []

theorem empty_append (t u : Run A F E) :
    exhaustedEmpty (t.append u) ↔ exhaustedEmpty t ∧ exhaustedEmpty u := by
  cases done : t.terminalFault with
  | none =>
    obtain ⟨answers, _, endBoth, _⟩ := append_ended u done
    simp [exhaustedEmpty, answers, endBoth, done, and_comm, and_assoc]
  | some stop =>
    rw [append_stopped _ done]
    simp [exhaustedEmpty, done]

theorem empty_bind (t : Run A F E) (k : A → Run B F E) :
    exhaustedEmpty (t.bind k) ↔
      t.terminalFault = none ∧ ∀ a ∈ t.answers, exhaustedEmpty (k a) := by
  induction t with
  | done | fault => simp [exhaustedEmpty, Trace.bind, Trace.terminalFault, Trace.answers]
  | effect _ _ ih => exact ih
  | answer x t ih =>
    rw [Trace.bind, empty_append, ih]
    simp [Trace.terminalFault, Trace.answers, and_left_comm]

/-- Only an exhausted predicate with no true answer yields a witness.
A suspended or raising predicate still has its original status. -/
def reject (ok : B → Bool) (x : A) (p : Run B F E) : Run A F E :=
  collectInto (probe ok p) fun seen => if seen.isEmpty then yields x else .done

theorem reject_empty_iff (ok : B → Bool) (x : A) (p : Run B F E) :
    exhaustedEmpty (reject ok x p) ↔ p.answers.any ok = true := by
  have reached := probe_nonempty ok p
  rw [exhaustedEmpty, reject, collect_terminal, collect_answers, probe_terminal]
  cases found : p.answers.any ok <;> cases seen : (probe ok p).answers.isEmpty <;>
    simp [found, seen, yields, Trace.answers, Trace.terminalFault] at reached ⊢
  cases p.terminalFault <;> simp

theorem reject_iff (ok : B → Bool) (x : A) (p : Run B F E) :
    (reject ok x p).answers = [x] ↔ p.terminalFault = none ∧ p.answers.any ok = false := by
  have reached := probe_nonempty ok p
  rw [reject, collect_answers, probe_terminal]
  cases found : p.answers.any ok <;> cases seen : (probe ok p).answers.isEmpty <;>
    simp [found, seen, yields, Trace.answers] at reached ⊢
  cases p.terminalFault <;> simp

def counterexamples (ok : B → Bool) (pred : A → Run B F E) (generator : Run A F E) : Run A F E :=
  generator.bind fun x => reject ok x (pred x)

def absence (t : Run A F E) : Run Bool F E :=
  collectInto (first t) (fun xs => yields xs.isEmpty)

theorem absence_iff (t : Run A F E) :
    report (absence t) = .done [true] ↔ exhaustedEmpty t := by
  rw [report, absence, collect_terminal, collect_answers, first_answers, first_terminal]
  cases h : t.answers <;> cases hf : t.terminalFault <;>
    simp [exhaustedEmpty, h, hf, yields, Trace.answers, Trace.terminalFault, Option.or]

theorem counterexample_iff (t : Run A F E) :
    report (absence t) = .done [false] ↔ t.answers ≠ [] := by
  rw [report, absence, collect_terminal, collect_answers, first_answers, first_terminal]
  cases t.answers <;> cases t.terminalFault <;>
    simp [yields, Trace.answers, Trace.terminalFault, Option.or]

def allPass (ok : B → Bool) (pred : A → Run B F E) (generator : Run A F E) : Run Bool F E :=
  absence (counterexamples ok pred generator)

theorem all_true_iff (ok : B → Bool) (pred : A → Run B F E) (generator : Run A F E) :
    report (allPass ok pred generator) = .done [true] ↔
      generator.terminalFault = none ∧ ∀ x ∈ generator.answers, (pred x).answers.any ok = true := by
  rw [allPass, absence_iff, counterexamples, empty_bind]
  simp only [reject_empty_iff]

theorem all_false_iff (ok : B → Bool) (pred : A → Run B F E) (generator : Run A F E) :
    report (allPass ok pred generator) = .done [false] ↔
      (counterexamples ok pred generator).answers ≠ [] :=
  counterexample_iff _

/-- Errors that the new wrapper converts to exhaustion can fabricate
truth exactly on a prefix in which every emitted item passed. -/
theorem wrapped_truth_iff (ok : B → Bool) (pred : A → Run B F E) (generator : Run A F E) :
    (report (allPass ok pred (quiet generator)) = .done [true] ∧
      report (allPass ok pred generator) ≠ .done [true]) ↔
    raised? generator ≠ none ∧ ∀ x ∈ generator.answers, (pred x).answers.any ok = true := by
  rw [all_true_iff, Ne, all_true_iff, quiet_terminal, quiet_answers, raised?, pending?]
  cases generator.terminalFault with
  | none => simp
  | some reason => cases reason <;> simp

/-- Stopping on the first counterexample discards all later generator
effects, even if a later evaluation would have raised. -/
theorem short_circuit (ok : B → Bool) (pred : A → Run B F E) {x : A}
    (miss : (pred x).terminalFault = none ∧ (pred x).answers.any ok = false)
    (tail : Run A F E) :
    allPass ok pred (.answer x tail) = allPass ok pred (yields x) := by
  have yes : (reject ok x (pred x)).answers ≠ [] := by rw [(reject_iff ..).mpr miss]; simp
  rw [allPass, allPass, counterexamples, counterexamples, Trace.bind, yields, Trace.bind_answer,
    absence, absence, first_ignores_suffix _ _ yes]

namespace UniversalControls

theorem hidden_generator (x : A) (error : F) (E : Type) :
    let generator : Run A F E := .answer x (.fault (.raised error))
    let pass : A → Run Bool F E := fun _ => yields true
    (allPass id pass generator).terminalFault = some (.raised error) ∧
    report (allPass id pass (quiet generator)) = .done [true] := ⟨rfl,rfl⟩

theorem unfinished (x : A) (F E : Type) :
    let generator : Run A F E := .answer x (.fault .pending)
    report (allPass id (fun _ => yields true) (quiet generator)) = .more [] ∧
    report (allPass id (fun _ => yields false) generator) = .done [false] ∧
    report (allPass id (fun _ => .fault .pending) generator) = .more [] := ⟨rfl,rfl,rfl⟩

end UniversalControls

end Mettapedia.GSLT.Compilation.AnswerSearch.Quiet
