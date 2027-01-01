module

public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietBranches

/-!
# List traversal with a delimited predicate

A relational map enumerates the depth-first Cartesian product. A fold
feeds every partial accumulator to the remaining steps. A filter only
needs the first successful predicate answer. Rejecting an item instead
requires the predicate's completed negative search. All statements keep
duplicated occurrences and the emitted effects of the work actually done.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Quiet

open Mettapedia.Logic.ConstraintTypes (Trace)

variable {A B C F E : Type}

theorem map_answers (g : A → B) (t : Run A F E) :
    (t.map g).answers = t.answers.map g := by
  induction t with
  | done | fault => rfl
  | answer x _ ih => exact congrArg (List.cons (g x)) ih
  | effect x _ ih => exact ih

theorem map_effects (g : A → B) (t : Run A F E) :
    (t.map g).effects = t.effects := by
  induction t with
  | done | fault => rfl
  | answer x _ ih => exact ih
  | effect x _ ih => exact congrArg (List.cons x) ih

theorem map_terminal (g : A → B) (t : Run A F E) :
    (t.map g).terminalFault = t.terminalFault := by
  induction t with
  | done | fault => rfl
  | answer _ _ ih | effect _ _ ih => exact ih

theorem bind_completed {t : Run A F E} {k : A → Run B F E}
    (initial : t.terminalFault = none) (next : ∀ a ∈ t.answers, (k a).terminalFault = none) :
    (t.bind k).terminalFault = none ∧ (t.bind k).answers = t.answers.flatMap (fun x => (k x).answers) := by
  induction t with
  | done => exact ⟨rfl, rfl⟩
  | fault => cases initial
  | effect _ _ ih => exact ih initial next
  | answer x t ih =>
    obtain ⟨settled, out⟩ := ih initial (fun a mem => next a (List.mem_cons_of_mem _ mem))
    obtain ⟨vals, _, last, _⟩ := append_ended (t.bind k) (next x List.mem_cons_self)
    exact ⟨last.trans settled, vals.trans (congrArg (Trace.answers (k x) ++ ·) out)⟩

theorem collect_bind (t : Run A F E) (k : List A → Run B F E) (h : B → Run C F E) :
    (collectInto t k).bind h = collectInto t (fun xs => (k xs).bind h) := by
  induction t generalizing k with
  | done | fault => rfl
  | effect e _ ih => exact congrArg (Trace.effect e) (ih _)
  | answer x _ ih => exact ih (fun xs => k (x :: xs))

theorem first_terminal (t : Run A F E) :
    (first t).terminalFault = if t.answers.isEmpty then t.terminalFault else none := by
  induction t with
  | done | fault | answer => rfl
  | effect _ _ ih => exact ih

def probe (ok : A → Bool) (t : Run A F E) : Run A F E := first (t.filter ok)

def hit (ok : A → Bool) (t : Run A F E) : Run Bool F E :=
  collectInto (probe ok t) (fun seen => yields (!seen.isEmpty))

theorem probe_terminal (ok : A → Bool) (t : Run A F E) :
    (probe ok t).terminalFault =
      if t.answers.any ok then none else t.terminalFault := by
  rw [probe, first_terminal, Trace.fault_filter, Trace.answers_filter]
  induction t.answers with
  | nil => rfl
  | cons x xs ih =>
    cases h : ok x with
    | true => simp [h]
    | false => simpa [h] using ih

theorem probe_nonempty (ok : A → Bool) (t : Run A F E) :
    (!(probe ok t).answers.isEmpty) = t.answers.any ok := by
  rw [probe, first_answers, Trace.answers_filter]
  induction t.answers with
  | nil => rfl
  | cons x xs ih =>
    cases h : ok x with
    | true => simp [h]
    | false => simpa [h] using ih

theorem hit_report (ok : A → Bool) (t : Run A F E) :
    report (hit ok t) = if t.answers.any ok then .done [true] else
      if t.terminalFault.isSome then .more [] else .done [false] := by
  rw [report, hit, collect_terminal, collect_answers, probe_terminal]
  cases truth : t.answers.any ok <;> cases last : t.terminalFault <;>
    simp [yields, Trace.terminalFault, Trace.answers, probe_nonempty, truth, Option.or]

theorem hit_true_iff (ok : A → Bool) (t : Run A F E) :
    view (hit ok t) (.done [true]) ↔ ∃ a ∈ t.answers, ok a = true := by
  rw [view, hit_report, ← List.any_eq_true]
  cases t.answers.any ok <;> cases t.terminalFault <;> simp

theorem hit_false_iff (ok : A → Bool) (t : Run A F E) :
    view (hit ok t) (.done [false]) ↔ t.terminalFault = none ∧ t.answers.any ok = false := by
  rw [view, hit_report]
  cases t.answers.any ok <;> cases t.terminalFault <;> simp

/-- Only the prefix of effects through the first hit is needed. A
completed miss also visits its predicate once. -/
theorem hit_effects (ok : A → Bool) (t : Run A F E) :
    (hit ok t).effects = (probe ok t).effects := by
  rw [hit, collect_effects]
  cases (probe ok t).terminalFault <;> simp [yields, Trace.effects]

theorem probe_short_circuit {ok : A → Bool} {t : Run A F E}
    (hit : ∃ a ∈ t.answers, ok a = true) (u : Run A F E) :
    probe ok (t.append u) = probe ok t := by
  induction t with
  | done | fault => simp [Trace.answers] at hit
  | effect x _ ih => exact congrArg (Trace.effect x) (ih hit)
  | answer a t ih =>
    cases h : ok a with
    | true => simp [probe, Trace.append, Trace.filter, h, first]
    | false =>
      simp [Trace.answers, h] at hit
      simpa [probe, Trace.append, Trace.filter, h] using ih hit

def mapAll (f : A → Run B F E) : List A → Run (List B) F E
  | [] => yields []
  | x :: xs => (f x).bind fun y => (mapAll f xs).map (List.cons y)

def foldAll (f : B → A → Run B F E) : List A → B → Run B F E
  | [], acc => yields acc
  | x :: xs, acc => (f acc x).bind fun y => foldAll f xs y

def filterAll (ok : B → Bool) (f : A → Run B F E) : List A → Run (List A) F E
  | [] => yields []
  | x :: xs => (hit ok (f x)).bind fun keep =>
      (filterAll ok f xs).map (fun ys => if keep then x :: ys else ys)

def products (f : A → List B) : List A → List (List B)
  | [] => [[]]
  | x :: xs => (f x).flatMap fun y => (products f xs).map (List.cons y)

def thread (f : B → A → List B) : List A → B → List B
  | [], acc => [acc]
  | x :: xs, acc => (f acc x).flatMap fun y => thread f xs y

theorem map_complete (f : A → Run B F E) (xs : List A)
    (ready : ∀ x ∈ xs, (f x).terminalFault = none) :
    (mapAll f xs).terminalFault = none ∧
      (mapAll f xs).answers = products (fun x => (f x).answers) xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨done, eq⟩ := ih (fun a mem => ready a (List.mem_cons_of_mem _ mem))
    rw [mapAll, products]
    have result := bind_completed (k := fun y => (mapAll f xs).map (List.cons y))
      (ready x List.mem_cons_self) (fun _ _ => (map_terminal ..).trans done)
    simpa only [map_answers, eq] using result

theorem fold_complete (f : B → A → Run B F E) (xs : List A) (acc : B)
    (ready : ∀ x ∈ xs, ∀ b, (f b x).terminalFault = none) :
    (foldAll f xs acc).terminalFault = none ∧
      (foldAll f xs acc).answers = thread (fun b x => (f b x).answers) xs acc := by
  induction xs generalizing acc with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have rest := fun b => ih b (fun a mem => ready a (List.mem_cons_of_mem _ mem))
    rw [foldAll, thread]
    have result := bind_completed (k := fun y => foldAll f xs y)
      (ready x List.mem_cons_self acc) (fun y _ => (rest y).1)
    exact ⟨result.1, result.2.trans (by simp only [fun y => (rest y).2])⟩

/-- No termination assumption is needed on alternatives following a
true answer. A stopped predicate that produced no hit blocks the filter. -/
theorem filter_complete (ok : B → Bool) (f : A → Run B F E) (xs : List A)
    (ready : ∀ x ∈ xs, (f x).answers.any ok = true ∨ (f x).terminalFault = none) :
    (filterAll ok f xs).terminalFault = none ∧
    (filterAll ok f xs).answers = [xs.filter fun x => (f x).answers.any ok] ∧
    (filterAll ok f xs).effects = xs.flatMap (fun x => (probe ok (f x)).effects) := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨done, ans, effects⟩ := ih (fun a mem => ready a (List.mem_cons_of_mem _ mem))
    have endProbe : (probe ok (f x)).terminalFault = none := by
      rw [probe_terminal]
      rcases ready x List.mem_cons_self with hit | final
      · rw [hit]; rfl
      · simp [final]
    rw [filterAll, hit, collect_bind, collect_terminal, collect_answers, collect_effects,
        endProbe]
    simp only [yields, Trace.bind_answer, Option.or, map_terminal, map_answers, map_effects,
      probe_nonempty, done, ans, effects, List.map_singleton, List.flatMap_cons]
    cases h : (f x).answers.any ok <;> simp [h]

end Mettapedia.GSLT.Compilation.AnswerSearch.Quiet
