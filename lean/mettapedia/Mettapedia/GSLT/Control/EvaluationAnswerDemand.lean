module

public import Mettapedia.GSLT.Control.EvaluationMachineQueries
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
meta import Mettapedia.GSLT.Control.EvaluationMachineQueries
meta import Mettapedia.Tools.ExposedRepr
import Mettapedia.GSLT.Control.AuthoredStrategyReadbacks

@[expose] public section

/-! # Fair first, finite-prefix, and exhaustive queries on derived evaluators

Successive frontiers retain each successor occurrence, including repetitions.
A query may finish on the current reporting layer before opening its successors.
The budget counts reporting layers, starting with the initial configuration.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation
open FairOccurrenceEnumeration
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

inductive AnswerDemand where
  | take (count : Nat)
  | all
  deriving DecidableEq
derive_exposed_repr Mettapedia.GSLT.Control.AuthoredEvaluation.AnswerDemand

abbrev AnswerDemand.first := AnswerDemand.take 1

inductive AnswerStatus where
  | satisfied
  | exhausted
  | pending
  deriving DecidableEq
derive_exposed_repr Mettapedia.GSLT.Control.AuthoredEvaluation.AnswerStatus

structure AnswerResult (A : Type*) where
  answers : List A
  status : AnswerStatus
  deriving Repr, DecidableEq

namespace AnswerDemand
variable {A S : Type*}

def finish : Status → AnswerStatus
  | .complete => .exhausted
  | .pending => .pending

/-- Observation of an independent ordered prefix. A request for zero answers
is already satisfied, even before inspecting the first state. -/
def observe (request : AnswerDemand) (answers : List A) (status : Status) : AnswerResult A :=
  match request with
  | .all => ⟨answers, finish status⟩
  | .take n =>
    if n ≤ answers.length then ⟨answers.take n, .satisfied⟩ else ⟨answers, finish status⟩

theorem observe_take_answers (quota : Nat) (answers : List A) (status : Status) :
    ((AnswerDemand.take quota).observe answers status).answers = answers.take quota := by
  by_cases fits : quota ≤ answers.length
  · simp [AnswerDemand.observe, fits]
  · simp [AnswerDemand.observe, fits, List.take_of_length_le (Nat.le_of_not_ge fits)]

def prepend (xs : List A) (result : AnswerResult A) : AnswerResult A :=
  ⟨xs ++ result.answers, result.status⟩

def consume (request : AnswerDemand) (xs : List A)
    (tail : AnswerDemand → AnswerResult A) : AnswerResult A :=
  match request with
  | .all => prepend xs (tail .all)
  | .take k =>
    if k ≤ xs.length then ⟨xs.take k, .satisfied⟩
    else prepend xs (tail (.take (k - xs.length)))

private theorem consume_observe (request : AnswerDemand) (xs ys : List A) (s : Status) :
    consume request xs (fun q => q.observe ys s) = request.observe (xs ++ ys) s := by
  cases request with
  | all => rfl
  | take k =>
    by_cases inBatch : k ≤ xs.length
    · have enough : k ≤ xs.length + ys.length := by omega
      simp [consume, observe, inBatch, enough, List.take_append_of_le_length]
    · have past : xs.length ≤ k := by omega
      by_cases enough : k - xs.length ≤ ys.length
      · have total : k ≤ xs.length + ys.length := by omega
        simp [consume, observe, inBatch, enough, total, prepend, List.take_append, List.take_of_length_le past]
      · have total : ¬ k ≤ xs.length + ys.length := by omega
        simp [consume, observe, inBatch, enough, total, prepend]

/-- Open each frontier at most once. A satisfied finite demand returns
immediately. A live frontier at the budget boundary returns a pending prefix. -/
def run (next : S → List S) (report : S → Option A) :
    Nat → List S → AnswerDemand → AnswerResult A
  | 0, roots, q => q.observe [] (if roots.isEmpty then .complete else .pending)
  | _+1, [], q => q.observe [] .complete
  | n+1, a :: as, q =>
    if q = .take 0 then ⟨[], .satisfied⟩ else
    consume q ((a :: as).filterMap report) (fun remaining =>
      run next report n ((a :: as).flatMap next) remaining)

theorem layer_shift (next : S → List S) (roots : List S) (n : Nat) :
    layer next n (roots.flatMap next) = layer next (n+1) roots := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.flatMap next) ih

private theorem prefix_shift (next : S → List S) (report : S → Option A) (roots : List S) (n : Nat) :
    prefixAnswers next report roots (n+1) =
      roots.filterMap report ++ prefixAnswers next report (roots.flatMap next) n := by
  induction n with
  | zero => simp [prefixAnswers, batch, layer]
  | succ n ih =>
    rw [prefix_succ, ih, prefix_succ]
    simp only [batch, layer_shift, List.append_assoc]

private theorem prefix_empty (next : S → List S) (report : S → Option A) (n : Nat) :
    prefixAnswers next report [] n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [prefix_shift, List.flatMap_nil, List.filterMap_nil, List.nil_append] using ih

/-- The early-returning, single-pass algorithm gives exactly the observation
of the breadth-first sequence of all finite derivation occurrences. -/
theorem run_exact (next : S → List S) (report : S → Option A) (n : Nat) (roots : List S) (q : AnswerDemand) :
    run next report n roots q =
      q.observe (prefixAnswers next report roots n) (status next roots n) := by
  induction n generalizing roots q with
  | zero => rfl
  | succ n ih =>
    cases roots with
    | nil =>
      have empty := empty_stays_empty (next := next) (roots := []) (n := 0) rfl (n+1)
      simp only [Nat.zero_add] at empty
      simp [run, prefix_empty, status, empty]
    | cons a as =>
      by_cases zero : q = .take 0
      · subst q
        simp [run, observe]
      · simp only [run, zero, ↓reduceIte, ih, consume_observe, prefix_shift, status, layer_shift]

/-- A finite demand succeeds precisely at budgets containing the requested
number of reporting occurrences, even if they all carry the same value. -/
theorem take_satisfied_iff (next : S → List S) (report : S → Option A)
    (n : Nat) (roots : List S) (k : Nat) :
    (run next report n roots (.take k)).status = .satisfied ↔
      k ≤ (prefixAnswers next report roots n).length := by
  rw [run_exact]
  cases h : status next roots n <;> simp only [observe] <;> split <;> simp_all [finish]

private theorem prefix_extends (next : S → List S) (report : S → Option A)
    (roots : List S) (n more : Nat) :
    ∃ tail, prefixAnswers next report roots (n+more) = prefixAnswers next report roots n ++ tail := by
  induction more with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ k ih =>
    obtain ⟨tail, old⟩ := ih
    exact ⟨tail ++ batch next report roots (n+k), by rw [Nat.add_succ, prefix_succ, old, List.append_assoc]⟩

theorem satisfied_stays (next : S → List S) (report : S → Option A) (n : Nat) (roots : List S)
    (k : Nat) (enough : (run next report n roots (.take k)).status = .satisfied) (more : Nat) :
    run next report (n+more) roots (.take k) = run next report n roots (.take k) := by
  have full := (take_satisfied_iff ..).mp enough
  obtain ⟨tail, later⟩ := prefix_extends next report roots n more
  rw [run_exact, run_exact, later]
  have full' : k ≤ (prefixAnswers next report roots n).length + tail.length := by omega
  simp [observe, full, full', List.take_append_of_le_length]

/-- Search exhaustion is certified by an empty next frontier. Arbitrarily
long silent runs remain pending if a path of the indicated length exists. -/
theorem all_exhausted_iff (next : S → List S) {step : S → S → Prop}
    (exactStep : ∀ s t, t ∈ next s ↔ step s t) (read : S → Option A) (roots : List S) (n : Nat) :
    (run next read n roots .all).status = .exhausted ↔ ¬ ∃ s, AtDepth step roots n s := by
  rw [run_exact]
  simp only [observe, status]
  cases hl : layer next n roots with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, finish, true_iff, not_exists]
    intro t h
    have := (mem_layer_iff next exactStep roots n t).mpr h
    simp [hl] at this
  | cons s ss =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, finish, reduceCtorEq, false_iff, not_not]
    exact ⟨s, (mem_layer_iff next exactStep roots n s).mp (by simp [hl])⟩

/-- A sibling may loop even after the last answer has been seen. Its single
self-edge suffices to rule out a finite certificate of search exhaustion. -/
theorem live_loop (next : S → List S) (report : S → Option A) (roots : List S)
    (n : Nat) (s : S) (entered : s ∈ layer next n roots) (loop : s ∈ next s) (more : Nat) :
    (run next report (n+more) roots .all).status = .pending := by
  have live : s ∈ layer next (n+more) roots := by
    induction more with
    | zero => exact entered
    | succ k ih => exact List.mem_flatMap.mpr ⟨s, ih, loop⟩
  rw [run_exact]
  cases h : layer next (n+more) roots with
  | nil => simp [h] at live
  | cons a as => simp [observe, status, h, finish]

theorem exhausted_stays (next : S → List S) (report : S → Option A) (roots : List S)
    (n : Nat) (done_ : (run next report n roots .all).status = .exhausted) (more : Nat) :
    run next report (n+more) roots .all = run next report n roots .all := by
  have closed : status next roots n = .complete := by
    rw [run_exact] at done_
    cases h : status next roots n <;> simp_all [observe, finish]
  have noMore (k : Nat) := complete_no_later_answers closed report k
  have unchanged : prefixAnswers next report roots (n+more) = prefixAnswers next report roots n := by
    induction more with
    | zero => rfl
    | succ k ih => simp only [Nat.add_succ, prefix_succ, ih, noMore, List.append_nil]
  have empty : layer next n roots = [] := by
    cases h : layer next n roots <;> simp_all [status]
  have later := empty_stays_empty empty more
  simp only [run_exact, unchanged, status, empty, later]

private theorem prefix_project {B : Type*} (next : S → List S) (read : S → Option A)
    (project : A → Option B) (roots : List S) (n : Nat) :
    prefixAnswers next (fun s => (read s).bind project) roots n =
      (prefixAnswers next read roots n).filterMap project := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefix_succ, ih, List.filterMap_append, batch, List.filterMap_filterMap]

end AnswerDemand

/-- Report only values. Clients can instead keep failures or all reports. -/
def Report.value? : Report → Option Pattern
  | .value p => some p
  | .blocked _ | .unmatched _ => none

def Machine.askAnswers {A : Type*} (m : Machine) (env : RelationEnv) (q : AnswerDemand)
    (project : Report → Option A) (budget : Nat) (t : Pattern) : AnswerResult A :=
  if q = .take 0 then ⟨[], .satisfied⟩ else
    AnswerDemand.run (m.settled env).step (fun state => (m.readResult env state).bind project)
      budget (m.load env t) q

theorem askAnswers_query {A : Type*} (m : Machine) (env : RelationEnv) (q : AnswerDemand)
    (project : Report → Option A) (budget : Nat) (t : Pattern) :
    m.askAnswers env q project budget t =
      q.observe ((m.query env budget t).reports.filterMap project) (m.query env budget t).status := by
  by_cases zero : q = .take 0
  · subst q; simp [Machine.askAnswers, AnswerDemand.observe]
  · simp only [Machine.askAnswers, zero, ↓reduceIte, AnswerDemand.run_exact, AnswerDemand.prefix_project]
    rfl

/-- The source side uses whole-term decomposition and the authored rule and
witness order. Every term in the returned list keeps its occurrence. -/
theorem askAnswers_source {A : Type*} (m : Machine) (env : RelationEnv) (q : AnswerDemand)
    (project : Report → Option A) (budget : Nat) (t : Pattern) :
    m.askAnswers env q project budget t =
      q.observe (prefixAnswers (sourceNext env m.language m.spec)
        (fun s => (sourceReport env m.language m.spec s).bind project) [t] budget)
        (status (sourceNext env m.language m.spec) [t] budget) := by
  rw [askAnswers_query, independent_query, AnswerDemand.prefix_project]

/-- Public two-input entry. Admission failures preserve the derivation error. -/
def askModuleAnswers {A : Type*} (library : List (String × LanguageDef.ModuleSource.Module))
    (module_ : LanguageDef.ModuleSource.Module) (strategy : String) (env : RelationEnv)
    (q : AnswerDemand) (project : Report → Option A) (budget : Nat) (t : Pattern)
    (policy : LanguageDef.ModuleSource.ApplicationPolicy := .nominal) : Except DerivationError (AnswerResult A) :=
  match deriveModule library module_ strategy policy with
  | .error problem => .error problem
  | .ok machine => .ok (machine.askAnswers env q project budget t)

namespace AnswerControls
open Examples

attribute [local cbv_eval] read_fair

private def sample (q : AnswerDemand) (budget : Nat) (head : String) :=
  (askModuleAnswers [] FairAlternatives.module "(evaluation (values \"Answer\"))" RelationEnv.empty
    q Report.value? budget (node head)).toOption

#guard (deriveModule [] FairAlternatives.module "(evaluation (values \"Answer\"))").toOption.any
  (fun m => let step := sourceNext RelationEnv.empty m.language m.spec
            step (node "Start") == [node "Spin",node "Answer",node "Answer"] &&
            step (node "Spin") == [node "Spin"])

#guard sample .first 1 "Start" == some ⟨[], .pending⟩
#guard sample .first 2 "Start" == some ⟨[node "Answer"], .satisfied⟩
#guard sample (.take 2) 2 "Start" == some ⟨[node "Answer", node "Answer"], .satisfied⟩
#guard sample (.take 3) 4 "Start" == some ⟨[node "Answer", node "Answer"], .pending⟩
#guard sample .all 4 "Start" == some ⟨[node "Answer", node "Answer"], .pending⟩
#guard sample (.take 0) 0 "Spin" == some ⟨[], .satisfied⟩
#guard sample .all 1 "Answer" == some ⟨[node "Answer"], .exhausted⟩
#guard sample (.take 2) 1 "Answer" == some ⟨[node "Answer"], .exhausted⟩
#guard (askModuleAnswers [] CallByValue.module cbv RelationEnv.empty .all Report.value? 2 ignored).toOption ==
  some ⟨[], .exhausted⟩

def fairStrategy := "(evaluation (values \"Answer\"))"
private def fairReading (machine : Machine) :=
  let states := [node "Start", node "Spin", node "Answer"]
  (states.map (sourceNext RelationEnv.empty machine.language machine.spec),
    states.map (sourceReport RelationEnv.empty machine.language machine.spec))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem fair_reading :
    (deriveModule [] FairAlternatives.module fairStrategy).toOption.map fairReading =
      some ([[node "Spin", node "Answer", node "Answer"],[node "Spin"],[]],
        [none, none, some (.value (node "Answer"))]) := by
  decide_cbv

/-- Starting at depth one, the fork publishes two copies of its value. Every
deeper frontier consists only of the looping sibling. Consequently no future
budget can turn the exhaustive answer into a completed list. -/
theorem fairAlternatives_after_two (q : AnswerDemand) (more : Nat) :
    (askModuleAnswers [] FairAlternatives.module fairStrategy RelationEnv.empty q Report.value?
      (2+more) (node "Start")).toOption = some (q.observe [node "Answer",node "Answer"] .pending) := by
  have observed := fair_reading
  cases derived : deriveModule [] FairAlternatives.module fairStrategy with
  | error err => simp [derived, Except.toOption] at observed
  | ok m =>
    let step := sourceNext RelationEnv.empty m.language m.spec
    let read := sourceReport RelationEnv.empty m.language m.spec
    change (deriveModule [] FairAlternatives.module fairStrategy).toOption.map
      (fun machine => fairReading machine) = _ at observed
    rw [derived] at observed
    change some ([node "Start",node "Spin",node "Answer"].map step,
      [node "Start",node "Spin",node "Answer"].map read) = _ at observed
    simp only [Option.some.injEq, Prod.mk.injEq, List.map_cons, List.map_nil, List.cons.injEq,
      and_true] at observed
    obtain ⟨⟨fromStart, fromSpin, fromAnswer⟩, rStart, rSpin, rAnswer⟩ := observed
    let emit := fun s => (read s).bind Report.value?
    have one : layer step 1 [node "Start"] = [node "Spin",node "Answer",node "Answer"] := by
      simpa only [layer, List.flatMap_cons, List.flatMap_nil, List.append_nil] using fromStart
    have past (k : Nat) : layer step (2+k) [node "Start"] = [node "Spin"] := by
      induction k with
      | zero => change (layer step 1 [node "Start"]).flatMap step = _
                simp [one, fromSpin, fromAnswer]
      | succ k ih => change (layer step (2+k) [node "Start"]).flatMap step = _
                     simp [ih, fromSpin]
    have two : prefixAnswers step emit [node "Start"] 2 = [node "Answer",node "Answer"] := by
      rw [prefix_succ, prefix_succ]
      simp [prefixAnswers, batch, layer, fromStart, emit, rStart, rSpin, rAnswer, Report.value?]
    have answers : prefixAnswers step emit [node "Start"] (2+more) = [node "Answer",node "Answer"] := by
      induction more with
      | zero => exact two
      | succ k ih => simp only [Nat.add_succ, prefix_succ, ih, batch, past, emit, rSpin,
                       Option.bind_none, List.filterMap_cons_none, List.filterMap_nil, List.append_nil]
    have pending : status step [node "Start"] (2+more) = .pending := by simp [status, past]
    simp only [askModuleAnswers, derived, Except.toOption, askAnswers_source]
    exact congrArg some (congrArg₂ q.observe answers pending)

#print axioms fairAlternatives_after_two
#print axioms askAnswers_source
#print axioms AnswerDemand.satisfied_stays
#print axioms AnswerDemand.exhausted_stays
#print axioms AnswerDemand.all_exhausted_iff

end AnswerControls
end Mettapedia.GSLT.Control.AuthoredEvaluation
