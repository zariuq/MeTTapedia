module

public import Mettapedia.Logic.Supervaluation
public import Mettapedia.GSLT.Contracts.PrefixObservation
public import Mettapedia.GSLT.Compilation.FiniteMustQuery
public import Mettapedia.GSLT.Core.PrefixTopology
public import Mettapedia.GSLT.Compilation.TemporalPrefixVerdicts
public import Mettapedia.GSLT.Core.PrefixVerdictComputability

/-!
# Early answers of observations are supervaluations

Each early-answer procedure of the observation library is the exact policy of `Logic.Supervaluation` for its own
admissible completions, so the general laws apply to it without a further proof:

* **Occurrence queries** (`PrefixObservation.reply`): completions are the completed traces compatible with the
  published batches. `reply_exact`; a waiting reply has two compatible completions that disagree
  (`reply_eq_none_iff`); a reply survives more batches and completion (`reply_stable`); every executor's early
  return is a sound policy, hence a reply (`executor_reply`, the general form of
  `PrefixObservation.accepts_executor_reply`).
* **Universal reachability on a partially known graph** (`FiniteMustQuery.Snapshot.ask`): completions are graphs
  extending the published successor lists. `ask_exact`; the pessimistic and optimistic graphs are an extremal pair,
  hence a witness basis (`extremalBasis`), and its finite evaluation is the verdict (`ask_eq_basis`).
* **LTL₃ good and bad prefixes** (Bauer, Leucker and Schallhart): completions are the executions of a finite system
  compatible with the reports. `temporal_exact`; a good or bad prefix stays good or bad under more reports
  (`temporal_stable`); on streams, every cylinder answer persists (`prefix_answer_stable`).
* **The limit** (`UniversalProbe`): the supervaluation is settled at every state, yet no computable policy is exact
  (`no_computable_exact`). Permission to stop exists; finding it is not effective.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Supervaluation.Observations

open Mettapedia.Logic.Supervaluation
open Mettapedia.GSLT
open Mettapedia.GSLT.PrefixVerdicts (Verdict)

/-! ## Occurrence queries -/

section Occurrences

open Contracts.OccurrenceObservers Contracts.PrefixObservation

variable {A : Type} [Decidable (Nonempty A)]

/-- The information state of a producer: whether it certified completion, and the batches published. -/
abbrev Published (A : Type) := Bool × Trace A

/-- The completed traces a published state admits. -/
def admitsRun (s : Published A) (run : Trace A) : Prop := Compatible s.1 s.2 run

omit [Decidable (Nonempty A)] in
theorem published_realizable (s : Published A) : Realizable admitsRun s := by
  refine ⟨s.2, ?_⟩
  cases h : s.1
  · simp only [admitsRun, Compatible, h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨[], (List.append_nil _).symm⟩
  · simp [admitsRun, Compatible, h]

/-- **The earliest exact reply is the exact policy** for the compatible completed traces. -/
theorem reply_exact (d : Demand) :
    Exact admitsRun (observe (A := A) d) fun s => reply d s.1 s.2 :=
  fun s _ a => reply_iff d s.1 s.2 a

/-- A reply waits exactly when two compatible completed traces observe differently. -/
theorem reply_eq_none_iff (d : Demand) (finished : Bool) (past : Trace A) :
    reply d finished past = none ↔
      ∃ run₁ run₂, Compatible finished past run₁ ∧ Compatible finished past run₂ ∧
        observe d run₁ ≠ observe d run₂ :=
  (reply_exact d).eq_none_iff (published_realizable (finished, past))

omit [Decidable (Nonempty A)] in
/-- Publishing more batches, or certifying completion, refines what the producer published. -/
theorem published_refines (past more : Trace A) (finished : Bool) :
    Refines admitsRun ((false : Bool), past) (finished, past ++ more) := by
  intro run admitted
  cases finished
  · obtain ⟨tail, rfl⟩ := admitted
    exact ⟨more ++ tail, (List.append_assoc _ _ _)⟩
  · simp only [admitsRun, Compatible, ↓reduceIte] at admitted
    exact ⟨more, admitted⟩

/-- **A reply survives**: once a reply is given, more batches and a completion certificate keep it. -/
theorem reply_stable (d : Demand) {past : Trace A} {answer : Result A d} (replied : reply d false past = some answer)
    (more : Trace A) (finished : Bool) : reply d finished (past ++ more) = some answer :=
  (reply_exact d).stable (s := (false, past)) (t := (finished, past ++ more)) (published_refines past more finished)
    (published_realizable _) replied

/-- An executor's early return, as a policy on published states. -/
def executorPolicy {State : Type} {d : Demand} (e : Contracts.ObservationExecutors.Executor A State (Result A d))
    (s : Published A) : Option (Result A d) :=
  if s.1 then some (e.run s.2) else e.stopIn e.start s.2

omit [Decidable (Nonempty A)] in
/-- An executor computing the demand on completed traces answers early only what is settled. -/
theorem executorPolicy_sound {State : Type} {d : Demand}
    (e : Contracts.ObservationExecutors.Executor A State (Result A d)) (correct : ∀ run, e.run run = observe d run) :
    Sound admitsRun (observe d) (executorPolicy e) := by
  rintro ⟨finished, past⟩ a decided
  apply settles_iff.mpr
  intro run admitted
  cases finished
  · obtain ⟨tail, rfl⟩ := admitted
    simp only [executorPolicy, Bool.false_eq_true, ↓reduceIte] at decided
    exact (correct _).symm.trans (Contracts.ObservationExecutors.Executor.runFrom_append_of_stopIn decided tail)
  · simp only [admitsRun, Compatible, ↓reduceIte] at admitted
    simp only [executorPolicy, ↓reduceIte, Option.some.injEq] at decided
    rw [admitted, ← correct, decided]

/-- **Every early return of a correct executor is a reply**: the exact policy is the greatest sound one. -/
theorem executor_reply {State : Type} {d : Demand}
    (e : Contracts.ObservationExecutors.Executor A State (Result A d)) (correct : ∀ run, e.run run = observe d run)
    {past : Trace A} {answer : Result A d} (early : e.stopIn e.start past = some answer) :
    reply d false past = some answer :=
  (executorPolicy_sound e correct).le_exact (reply_exact d) (published_realizable (false, past)) early

end Occurrences

/-! ## Universal reachability on a partially known graph -/

section Must

open Compilation.FiniteMustQuery InevitableObservation

variable {X : Type*} [Fintype X] [DecidableEq X]

open Classical in
/-- Whether every maximal run of a completed graph reaches the goal. -/
noncomputable def must (goal : Finset X) (x : X) (g : Graph X) : Bool :=
  decide (Inevitable (fun a b => b ∈ g a) (· ∈ goal) x)

omit [Fintype X] in
theorem must_eq_true {goal : Finset X} {x : X} {g : Graph X} :
    must goal x g = true ↔ Inevitable (fun a b => b ∈ g a) (· ∈ goal) x := by
  classical
  simp [must]

/-- **The two fixed points decide the supervaluation over graph completions.** -/
theorem ask_exact (goal : Finset X) (x : X) :
    Exact (fun (snap : Snapshot X) g => snap.Admits g) (must goal x) fun snap => ofVerdict (snap.ask goal x) :=
  exact_of_verdict fun snap _ => by
    simpa only [must_eq_true] using snap.computes_verdict goal x

/-- **Two completions suffice**: the pessimistic and the optimistic graph are an extremal pair. -/
noncomputable def extremalBasis (goal : Finset X) (x : X) (snap : Snapshot X) :
    Basis (fun (snap : Snapshot X) g => snap.Admits g) (must goal x) snap :=
  Basis.ofExtremal snap.pessimistic (snap.optimistic goal) snap.admits_pessimistic (snap.admits_optimistic goal)
    (fun low g admitted => by
      have yes : snap.ask goal x = .yes := by
        simp [Snapshot.ask, (winning_iff ..).mpr (must_eq_true.mp low)]
      exact must_eq_true.mpr ((snap.yes_iff goal x).mp yes g admitted))
    (fun g admitted wins => by
      by_cases low : x ∈ winning snap.pessimistic goal
      · exact must_eq_true.mpr
          ((snap.yes_iff goal x).mp (by simp [Snapshot.ask, low]) _ (snap.admits_optimistic goal))
      · by_cases high : x ∈ winning (snap.optimistic goal) goal
        · exact must_eq_true.mpr ((winning_iff ..).mp high)
        · have no : snap.ask goal x = .no := by simp [Snapshot.ask, low, high]
          exact ((snap.no_iff goal x).mp no g admitted (must_eq_true.mp wins)).elim)

/-- The verdict is the finite evaluation of the extremal basis. -/
theorem ask_eq_basis (goal : Finset X) (x : X) (snap : Snapshot X) :
    ofVerdict (snap.ask goal x) = (extremalBasis goal x snap).policy :=
  (ask_exact goal x).unique (exact_of_bases (extremalBasis goal x)) ⟨_, snap.admits_pessimistic⟩

end Must

/-! ## LTL₃ good and bad prefixes -/

section Temporal

open Logic.FutureLTL Logic.Relation.GeneralizedBuchi Compilation.TemporalPrefixVerdicts

variable {X P : Type} [Fintype X] [DecidableEq X] [DecidableEq P]

open Classical in
/-- Whether an execution satisfies the formula at time zero. -/
noncomputable def holds (read : X → P → Bool) (f : Formula P) (path : Nat → X) : Bool :=
  decide (Holds read path f 0)

omit [Fintype X] [DecidableEq X] [DecidableEq P] in
theorem holds_eq_true {read : X → P → Bool} {f : Formula P} {path : Nat → X} :
    holds read f path = true ↔ Holds read path f 0 := by
  classical
  simp [holds]

/-- **The LTL₃ verdict of a finite system is the exact policy** over compatible executions: ⊤ on a good prefix,
⊥ on a bad prefix, inconclusive otherwise. -/
theorem temporal_exact (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P) :
    Exact (Compatible next start) (holds read f)
      fun tests => ofVerdict ((verdict next start read tests f).getD .pending) :=
  exact_of_verdict fun tests real => by
    have computed := exact next start read tests f
    obtain ⟨v, hv⟩ : ∃ v, PrefixVerdicts.verdict (Compatible next start) (fun path => Holds read path f 0) tests =
        some v := by
      cases h : PrefixVerdicts.verdict (Compatible next start) (fun path => Holds read path f 0) tests with
      | some v => exact ⟨v, rfl⟩
      | none => exact ((PrefixVerdicts.impossible_iff _ _ _).mp h real).elim
    simp only [holds_eq_true]
    rw [hv, computed, hv]
    rfl

omit [Fintype X] [DecidableEq X] in
theorem fits_of_append {tests more : List (X → Bool)} {path : Nat → X} (fits : Fits (tests ++ more) path) :
    Fits tests path := by
  induction tests generalizing path with
  | nil => trivial
  | cons test rest ih => exact ⟨fits.1, ih fits.2⟩

/-- **A good or bad prefix stays good or bad** as reports arrive, while some execution still fits them. -/
theorem temporal_stable (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P)
    {tests : List (X → Bool)} (more : List (X → Bool)) (real : Realizable (Compatible next start) (tests ++ more))
    {b : Bool} (decided : ofVerdict ((verdict next start read tests f).getD .pending) = some b) :
    ofVerdict ((verdict next start read (tests ++ more) f).getD .pending) = some b :=
  (temporal_exact next start read f).stable
    (fun _ ⟨initial, steps, fits⟩ => ⟨initial, steps, fits_of_append fits⟩) real decided

/-- **On streams, every cylinder answer persists**: a longer observation of the same stream keeps a good or bad
prefix good or bad. -/
theorem prefix_answer_stable {A : Type*} (property : Set (Nat → A)) (x : Nat → A) {n m : Nat} (longer : n ≤ m)
    {v : Verdict} (definitive : v ≠ .pending) (decided : PrefixTopology.answer property x n = some v) :
    PrefixTopology.answer property x m = some v :=
  PrefixVerdicts.definitive_stable
    (fun y later => (PrefixTopology.completes_word x y n).mpr
      (PiNat.cylinder_anti x longer ((PrefixTopology.completes_word x y m).mp later)))
    ⟨x, (PrefixTopology.completes_word x x m).mpr (PiNat.self_mem_cylinder _ _)⟩ definitive decided

end Temporal

/-! ## The limit: settled everywhere, computable nowhere -/

section Limit

open PrefixVerdicts.UniversalProbe

open Classical in
/-- Whether a trace of the universal evaluator reports a return. -/
noncomputable def reportsReturn (trace : Nat → Option Nat) : Bool := decide (returns trace)

/-- **The supervaluation is settled at every program**: one trace is admissible, so its report is the answer. -/
theorem settled_everywhere (i : Nat) : ∃ b, Settles possible reportsReturn i b :=
  ⟨reportsReturn (reports i), settles_iff.mpr fun trace allowed => by
    rw [show trace = reports i from funext allowed]⟩

/-- An exact policy exists, as it does for every supervaluation. -/
theorem exists_exact_probe : ∃ p : Nat → Option Bool, Exact possible reportsReturn p := exists_exact

/-- **No computable policy is exact**: deciding where the answer is settled true would decide halting. -/
theorem no_computable_exact :
    ¬ ∃ p : Nat → Option Bool, Computable p ∧ Exact possible reportsReturn p := by
  rintro ⟨p, computable, exact⟩
  apply no_total_verdict_decision
  have iff (i : Nat) : p i = some true ↔ PrefixVerdicts.verdict possible returns i = some .yes := by
    have computed := verdict_eq_of_exact exact (realizes i)
    have same : (fun trace => reportsReturn trace = true) = returns := by
      funext trace
      classical
      simp [reportsReturn]
    rw [same] at computed
    rw [computed]
    rcases h : p i with _ | _ | _ <;> simp [toVerdict]
  have decides : ComputablePred fun i => p i = some true := by
    refine ComputablePred.computable_iff.mpr ⟨fun i => (p i).getD false, ?_, ?_⟩
    · exact Computable.option_getD computable (Computable.const false)
    · funext i
      rcases h : p i with _ | _ | _ <;> simp [h]
  exact ComputablePred.of_eq decides iff

end Limit

end Mettapedia.Logic.Supervaluation.Observations
