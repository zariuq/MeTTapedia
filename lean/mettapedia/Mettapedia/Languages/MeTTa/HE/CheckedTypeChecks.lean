module

public import Mettapedia.Languages.MeTTa.HE.CheckedCastBatch
public import Mettapedia.Algorithms.ErasedCover

/-!
# Complete contextual checks of an ordered type family

An inferred argument or a return check must consider every applicable type
occurrence, not just the first one. A supported comparison computes its one
certified outcome; a declined comparison does not supply an error outcome.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedTypeChecks

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval
open Spec.Eval.Completed
open Spec.Type Spec.Type.RuntimeRefinement Spec.Type.Presentation

/-- An executable result with a proof that it exhausts the local judgment. -/
structure Exact {α : Type*} (judgment : α → Prop) where
  result : α
  sound : judgment result
  unique : ∀ other, judgment other → other = result

theorem Exact.iff_result {α : Type*} {judgment : α → Prop}
    (run : Exact judgment) (out : α) : judgment out ↔ out = run.result :=
  ⟨run.unique out, fun same => same.symm ▸ run.sound⟩

def Exact.pair {α β : Type*} {judgment : α → β → Prop}
    (one : ∀ value, Option (Exact (judgment value))) :
    (xs : List α) → Option (Exact (List.Forall₂ judgment xs))
  | [] => some ⟨[], .nil, fun _ source => by cases source; rfl⟩
  | x :: xs => do
    let first ← one x
    let rest ← Exact.pair one xs
    return ⟨first.result :: rest.result, .cons first.sound rest.sound, fun _ source => by
      cases source with
      | cons head tail =>
        exact congrArg₂ List.cons (first.unique _ head) (rest.unique _ tail)⟩

def rejected (p : Policy) (before : Frame) (expected actual : Atom)
    (noMatch : ∀ out, ¬TypeMatchRel expected actual before.bindings out) :
    Exact (TypeCheckRel p expected before actual) :=
  let denied := CheckedTypeComparison.not_policy_match noMatch p.matching
  ⟨.inl actual, .rejected denied, fun _ source => by
    cases source with
    | rejected => rfl
    | accepted advanced => exact (noMatch _ advanced.source).elim⟩

def retained (p : Policy) (before : Frame) (expected actual : Atom)
    (matching : TypeMatchRel expected actual before.bindings before.bindings)
    (only : ∀ out, TypeMatchRel expected actual before.bindings out → out = before.bindings) :
    Exact (TypeCheckRel p expected before actual) :=
  let valid := before.preserved_type_match p matching
  ⟨.inr before, .accepted (.unchanged valid), fun _ source => by
    cases source with
    | rejected impossible => exact (impossible _ valid).elim
    | @accepted after advanced =>
      cases advanced with
      | unchanged => rfl
      | unified matched unified =>
        have same := only after.bindings matched.source
        exact congrArg Sum.inr (CheckedCastBatch.frame_ext same
          (CheckedAnnotatedUnification.unchanged_of_same_theory unified
            before.certified (same ▸ after.certified)))⟩

def changed (p : Policy) (before : Frame) (expected actual : Atom)
    (output : Bindings) (different : output ≠ before.bindings)
    (matching : TypeMatchRel expected actual before.bindings output)
    (only : ∀ out, TypeMatchRel expected actual before.bindings out → out = output)
    (model : ∃ valuation, TypeBindingSatisfied valuation output)
    (environment : Entry.Value.Environment)
    (unified : Entry.Value.UnifyRel p.rebuilding before.environment
      (Entry.Value.ofAtom expected) (Entry.Value.ofAtom actual) environment) :
    Exact (TypeCheckRel p expected before actual) :=
  let next : Frame := ⟨output, environment,
    unified.certifies_constraint before.certified (CheckedCastBatch.modelled_candidate matching different model)⟩
  let valid := CheckedTypeComparison.policy_match matching model p.matching
  ⟨.inr next, .accepted (.unified valid unified), fun _ source => by
    cases source with
    | rejected impossible => exact (impossible _ valid).elim
    | @accepted other advanced =>
      cases advanced with
      | unchanged matched => exact (different (only _ matched.source).symm).elim
      | unified matched reached =>
        exact congrArg Sum.inr (CheckedCastBatch.frame_ext (only other.bindings matched.source)
          (CheckedAnnotatedUnification.environment_unique reached unified))⟩

def ofComparison (p : Policy) (before : Frame) (expected actual : Atom) (allowance : Nat)
    (decision : CheckedTypeComparison.Decision expected actual before.bindings) :
    Option (Exact (TypeCheckRel p expected before actual)) :=
  match decision with
  | .mismatch incompatible => some (rejected p before expected actual incompatible)
  | .success output matching only model =>
    if same : output = before.bindings then
      some (retained p before expected actual (same ▸ matching) (fun out other => (only out other).trans same))
    else
      match found : CheckedAnnotatedUnification.solve p.rebuilding allowance before.environment
          (Entry.Value.ofAtom expected) (Entry.Value.ofAtom actual) with
      | none => none
      | some environment => some (changed p before expected actual output same matching only model environment
          (CheckedAnnotatedUnification.solve_sound p.rebuilding allowance found))

def check (p : Policy) (before : Frame) (expected actual : Atom) (allowance : Nat) :
    Option (Exact (TypeCheckRel p expected before actual)) :=
  (CheckedTypeComparison.compare before expected actual).bind (ofComparison p before expected actual allowance)

/-- Within the compared fragment, a refusal caused only by the allowance is
not permanent. The source candidate produces a finite annotated unifier. -/
theorem eventually_checked (p : Policy) (before : Frame) (expected actual : Atom)
    (decision : CheckedTypeComparison.Decision expected actual before.bindings) :
    ∃ needed, ∀ allowance, needed ≤ allowance →
      ∃ checked, ofComparison p before expected actual allowance decision = some checked := by
  cases decision with
  | mismatch => exact ⟨0, fun _ _ => ⟨_, rfl⟩⟩
  | success output matching only model =>
    by_cases same : output = before.bindings
    · refine ⟨0, fun allowance _ => ?_⟩
      simp only [ofComparison, dif_pos same]
      exact ⟨_, rfl⟩
    · obtain ⟨environment, unified, _⟩ :=
        Entry.Value.UnifyRel.of_source_constraint (policy := p.rebuilding) before.certified
          (CheckedCastBatch.modelled_candidate matching same model)
      obtain ⟨needed, runs⟩ := CheckedAnnotatedUnification.solve_eventually p.rebuilding unified
      refine ⟨needed, fun fuel enough => ?_⟩
      simp only [ofComparison, dif_neg same]
      split
      · rename_i missed
        rw [runs fuel enough] at missed
        contradiction
      · exact ⟨_, rfl⟩

def inferred (p : Policy) (before : Frame) (expected : Atom) (allowance : Nat) (actuals : List Atom) :
    Option (Exact (List.Forall₂ (TypeCheckRel p expected before) actuals)) :=
  Exact.pair (fun actual => check p before expected actual allowance) actuals

def returned (p : Policy) (expected actual : Atom) (allowance : Nat) (frames : List Frame) :
    Option (Exact (List.Forall₂ (fun before => TypeCheckRel p expected before actual) frames)) :=
  Exact.pair (fun before => check p before expected actual allowance) frames

open Mettapedia.Algorithms.ExhaustiveSearch (project_bind)

theorem check_erases (p : Policy) (before : Frame) (expected actual : Atom) (allowance : Nat) :
    (check p before expected actual allowance).map Exact.result =
      (check {p with matching := .finite} before expected actual allowance).map Exact.result := by
  unfold check
  cases decision : CheckedTypeComparison.compare before expected actual with
  | none => rfl
  | some compared =>
    change (ofComparison p before expected actual allowance compared).map Exact.result =
      (ofComparison {p with matching := .finite} before expected actual allowance compared).map Exact.result
    cases compared with
    | mismatch _ => rfl
    | success _ _ _ _ =>
      simp only [ofComparison]
      split
      · rfl
      · split <;> rfl

theorem Exact.pair_erases {A B : Type*} {P Q : A → B → Prop}
    (first : ∀ a, Option (Exact (P a))) (second : ∀ a, Option (Exact (Q a)))
    (per : ∀ a, (first a).map Exact.result = (second a).map Exact.result) (inputs : List A) :
    (Exact.pair first inputs).map Exact.result = (Exact.pair second inputs).map Exact.result := by
  induction inputs with
  | nil => rfl
  | cons head tail ih =>
    simp only [Exact.pair]
    apply project_bind Exact.result Exact.result Exact.result Exact.result (per head)
    intro a b same
    apply project_bind Exact.result Exact.result Exact.result Exact.result ih
    intro items rest matching
    change some (a.result :: items.result) = some (b.result :: rest.result)
    exact congrArg some (congrArg₂ List.cons same matching)

theorem inferred_erases (p : Policy) (before : Frame) (expected : Atom) (allowance : Nat) (actuals : List Atom) :
    (inferred p before expected allowance actuals).map Exact.result =
      (inferred {p with matching := .finite} before expected allowance actuals).map Exact.result :=
  Exact.pair_erases _ _ (fun actual => check_erases p before expected actual allowance) actuals

theorem returned_erases (p : Policy) (expected actual : Atom) (allowance : Nat) (frames : List Frame) :
    (returned p expected actual allowance frames).map Exact.result =
      (returned {p with matching := .finite} expected actual allowance frames).map Exact.result :=
  Exact.pair_erases _ _ (fun before => check_erases p before expected actual allowance) frames

end Mettapedia.Languages.MeTTa.HE.CheckedTypeChecks
