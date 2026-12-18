module

public import Mettapedia.GSLT.Termination.Controls

/-!
# Selected strategies, budgeted runners and search, apart from the semantics

The semantics of a system is its step relation. Three further objects read it:

* **A deterministic strategy** (`DeterministicStrategy`) proposes at most one step and stops only
  at normal forms. Its own runs form the system `steps`. For such a strategy, strong
  normalization of the system implies termination of the strategy, which implies weak
  normalization (`stronglyNormalizing_strategy`, `weaklyNormalizing_of_strategy`). Neither
  converse holds (`twoStrategies`): on the system with a normalizing and a divergent branch, one
  strategy follows the loop forever and another stops at once.
* **A budgeted runner** (`DeterministicStrategy.run`) follows the strategy for a bounded number of
  steps and reports a normal form or the state where its budget ran out (`RunOutcome`). A reported
  normal form is reached and normal (`run_normal`); a reported exhaustion is a reachable redex, never
  a normal form (`run_exhausted`). Some budget reports a normal form exactly when the strategy
  terminates (`run_normal_iff`), and more budget never changes a reported normal form
  (`run_normal_add`). Exhaustion at every budget is compatible with weak normalization
  (`exhaustion_is_not_a_verdict`): the budget belongs to the runner, not to the guest language.
* **Exhaustive search** follows every run. It can stop only when run lengths are bounded
  (`BoundedRuns`), which implies strong normalization (`stronglyNormalizing_of_boundedRuns`).
  Strong normalization does not bound run lengths when a state has infinitely many successors
  (`Controls.Branching`, `unbounded_but_terminating`), and weak normalization does not even give
  strong normalization (`Controls.Branches`).

A correspondence and a scheduler are separate: a normal form reported by any runner of the target
certifies a finite evaluation of the source with its result (`source_evaluation_of_run`), while
the same correspondence admits schedulers that never report one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.Strategies

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Relation (ReflTransGen)

universe uA uB

/-- **A deterministic strategy**: at most one proposed step, every proposal a step of the system,
and no proposal only at normal forms. -/
structure DeterministicStrategy (S : GSLT.{uA}) where
  next : S.Term → Option S.Term
  sound : ∀ {x y : S.Term}, next x = some y → S.Step x y
  stopsAtNormal : ∀ {x : S.Term}, next x = none → S.IsNormalForm x

/-- What a budgeted runner reports. -/
inductive RunOutcome (X : Type uA) where
  | normal (x : X)
  | exhausted (x : X)
  deriving DecidableEq

namespace DeterministicStrategy

variable {S : GSLT.{uA}} (s : DeterministicStrategy S)

/-- The system of the steps the strategy proposes. -/
abbrev steps : GSLT.{uA} := equalityGSLT S.Term (fun x y => s.next x = some y)

theorem isNormalForm_iff (x : S.Term) : S.IsNormalForm x ↔ s.next x = none := by
  constructor
  · intro normal
    cases proposal : s.next x with
    | none => rfl
    | some y => exact False.elim (normal ⟨y, s.sound proposal⟩)
  · exact s.stopsAtNormal

/-- **Strong normalization of the system gives termination of every strategy.** -/
theorem stronglyNormalizing_strategy {x : S.Term} (normalizing : StronglyNormalizing S x) :
    StronglyNormalizing s.steps x :=
  Subrelation.accessible (fun proposal => s.sound proposal) normalizing

/-- **A terminating strategy reaches a normal form of the system.** -/
theorem weaklyNormalizing_of_strategy {x : S.Term} (terminates : StronglyNormalizing s.steps x) :
    WeaklyNormalizing S x := by
  induction terminates with
  | intro x _ ih =>
      cases proposal : s.next x with
      | none => exact weaklyNormalizing_of_isNormalForm (s.stopsAtNormal proposal)
      | some y => exact weaklyNormalizing_of_multiStep (.step (s.sound proposal) (.refl y)) (ih y proposal)

/-- Run the strategy with a budget of `fuel` proposed steps. -/
def run : ℕ → S.Term → RunOutcome S.Term
  | 0, x => match s.next x with
      | none => .normal x
      | some _ => .exhausted x
  | fuel + 1, x => match s.next x with
      | none => .normal x
      | some y => run fuel y

/-- **A reported normal form is reached and normal.** -/
theorem run_normal {fuel : ℕ} {x n : S.Term} (reported : s.run fuel x = .normal n) :
    S.MultiStep x n ∧ S.IsNormalForm n := by
  induction fuel generalizing x with
  | zero =>
      unfold run at reported
      cases proposal : s.next x with
      | none =>
          rw [proposal] at reported
          cases reported
          exact ⟨.refl _, s.stopsAtNormal proposal⟩
      | some y =>
          rw [proposal] at reported
          cases reported
  | succ fuel ih =>
      unfold run at reported
      cases proposal : s.next x with
      | none =>
          rw [proposal] at reported
          cases reported
          exact ⟨.refl _, s.stopsAtNormal proposal⟩
      | some y =>
          rw [proposal] at reported
          obtain ⟨path, normal⟩ := ih reported
          exact ⟨.step (s.sound proposal) path, normal⟩

/-- **A reported exhaustion is a reachable redex**, never a normal form. -/
theorem run_exhausted {fuel : ℕ} {x r : S.Term} (reported : s.run fuel x = .exhausted r) :
    S.MultiStep x r ∧ S.IsRedex r := by
  induction fuel generalizing x with
  | zero =>
      unfold run at reported
      cases proposal : s.next x with
      | none =>
          rw [proposal] at reported
          cases reported
      | some y =>
          rw [proposal] at reported
          cases reported
          exact ⟨.refl _, y, s.sound proposal⟩
  | succ fuel ih =>
      unfold run at reported
      cases proposal : s.next x with
      | none =>
          rw [proposal] at reported
          cases reported
      | some y =>
          rw [proposal] at reported
          obtain ⟨path, redex⟩ := ih reported
          exact ⟨.step (s.sound proposal) path, redex⟩

/-- **More budget never revises a reported normal form.** -/
theorem run_normal_add {fuel : ℕ} {x n : S.Term} (reported : s.run fuel x = .normal n) (more : ℕ) :
    s.run (fuel + more) x = .normal n := by
  induction fuel generalizing x with
  | zero =>
      unfold run at reported
      cases proposal : s.next x with
      | none =>
          rw [proposal] at reported
          cases reported
          cases more with
          | zero => unfold run; rw [proposal]
          | succ more => unfold run; rw [proposal]
      | some y =>
          rw [proposal] at reported
          cases reported
  | succ fuel ih =>
      unfold run at reported
      cases proposal : s.next x with
      | none =>
          rw [proposal] at reported
          cases reported
          rw [show fuel + 1 + more = (fuel + more) + 1 by omega]
          unfold run
          rw [proposal]
      | some y =>
          rw [proposal] at reported
          rw [show fuel + 1 + more = (fuel + more) + 1 by omega]
          unfold run
          rw [proposal]
          exact ih reported

/-- **Some budget reports a normal form exactly when the strategy terminates.** -/
theorem run_normal_iff (x : S.Term) :
    (∃ fuel n, s.run fuel x = .normal n) ↔ StronglyNormalizing s.steps x := by
  constructor
  · rintro ⟨fuel, n, reported⟩
    induction fuel generalizing x with
    | zero =>
        unfold run at reported
        cases proposal : s.next x with
        | none =>
            refine Acc.intro x fun y step => ?_
            exact absurd (proposal.symm.trans step) (by simp)
        | some y =>
            rw [proposal] at reported
            cases reported
    | succ fuel ih =>
        unfold run at reported
        cases proposal : s.next x with
        | none =>
            refine Acc.intro x fun y step => ?_
            exact absurd (proposal.symm.trans step) (by simp)
        | some y =>
            rw [proposal] at reported
            refine Acc.intro x fun z step => ?_
            have same : z = y := Option.some.inj (step.symm.trans proposal)
            subst same
            exact ih z reported
  · intro terminates
    induction terminates with
    | intro x _ ih =>
        cases proposal : s.next x with
        | none => exact ⟨0, x, by unfold run; rw [proposal]⟩
        | some y =>
            obtain ⟨fuel, n, reported⟩ := ih y proposal
            exact ⟨fuel + 1, n, by unfold run; rw [proposal]; exact reported⟩

end DeterministicStrategy

/-! ## Two strategies for one system -/

section TwoStrategies

open Controls.Branches (system true_normal)

/-- Follow the loop. -/
def looping : DeterministicStrategy system where
  next b := match (b : Bool) with
    | false => some false
    | true => none
  sound := by
    intro x y proposal
    cases x with
    | false =>
        change some false = some y at proposal
        cases proposal
        exact rfl
    | true =>
        change (none : Option Bool) = some y at proposal
        cases proposal
  stopsAtNormal := by
    intro x proposal
    cases x with
    | false =>
        change some false = (none : Option Bool) at proposal
        cases proposal
    | true => exact true_normal

/-- Take the exit. -/
def exiting : DeterministicStrategy system where
  next b := match (b : Bool) with
    | false => some true
    | true => none
  sound := by
    intro x y proposal
    cases x with
    | false =>
        change some true = some y at proposal
        cases proposal
        exact rfl
    | true =>
        change (none : Option Bool) = some y at proposal
        cases proposal
  stopsAtNormal := by
    intro x proposal
    cases x with
    | false =>
        change some true = (none : Option Bool) at proposal
        cases proposal
    | true => exact true_normal

theorem looping_exhausts (fuel : ℕ) : looping.run fuel false = .exhausted false := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => exact ih

theorem exiting_reports : exiting.run 1 false = .normal true := rfl

/-- **Strategy termination is neither system termination nor its consequence.** With a loop and
an exit, one strategy runs forever, another stops at once; the system is weakly but not strongly
normalizing. -/
theorem twoStrategies :
    ¬ StronglyNormalizing looping.steps false ∧ StronglyNormalizing exiting.steps false ∧
      WeaklyNormalizing system false ∧ ¬ StronglyNormalizing system false := by
  refine ⟨fun terminates => ?_, (exiting.run_normal_iff false).mp ⟨1, true, exiting_reports⟩,
    Controls.Branches.weak_not_strong.1, Controls.Branches.weak_not_strong.2⟩
  obtain ⟨fuel, n, reported⟩ := (looping.run_normal_iff false).mpr terminates
  rw [looping_exhausts] at reported
  cases reported

/-- **Exhaustion of a budget is not a verdict**: at every budget the looping strategy is
exhausted, yet the system may terminate, and another strategy reports a normal form. -/
theorem exhaustion_is_not_a_verdict :
    (∀ fuel, looping.run fuel false = .exhausted false) ∧ WeaklyNormalizing system false ∧
      exiting.run 1 false = .normal true :=
  ⟨looping_exhausts, Controls.Branches.weak_not_strong.1, exiting_reports⟩

end TwoStrategies

/-! ## Exhaustive search -/

section Search

variable {S : GSLT.{uA}}

/-- **Bounded runs**: every finite run from `x` has at most `bound` steps. A search that explores
the runs breadth-first has nothing left to explore past such a bound when every state has finitely
many successors; with infinitely many successors, as at the fan whose start steps to every
`some n`, a bound on run lengths does not make the search finite. -/
def BoundedRuns (S : GSLT.{uA}) (x : S.Term) : Prop :=
  ∃ bound : ℕ, ∀ y (path : ExecutionPath S x y), path.length ≤ bound

theorem stronglyNormalizing_of_boundedRuns {x : S.Term} (bounded : BoundedRuns S x) :
    StronglyNormalizing S x := by
  obtain ⟨bound, within⟩ := bounded
  rw [stronglyNormalizing_iff_not_diverges]
  rintro ⟨run, rfl, steps⟩
  have prefixPath : ∀ k, ∃ path : ExecutionPath S (run 0) (run k), path.length = k := by
    intro k
    induction k with
    | zero => exact ⟨.refl (run 0), rfl⟩
    | succ k ih =>
        obtain ⟨path, length⟩ := ih
        refine ⟨path.append (.cons ⟨steps k⟩ (.refl _)), ?_⟩
        rw [Mettapedia.GSLT.Ultrainfinite.Route.length_append, length]
        rfl
  obtain ⟨path, length⟩ := prefixPath (bound + 1)
  have := within _ path
  omega

/-- **Strong normalization does not bound run lengths**: in the realization of
`Controls.Branching` the start has runs of every length, and none is infinite. -/
theorem unbounded_but_terminating :
    StronglyNormalizing Controls.Branching.growing.limit none ∧
      ¬ BoundedRuns Controls.Branching.growing.limit none := by
  refine ⟨Controls.Branching.limit_stronglyNormalizing none, ?_⟩
  rintro ⟨bound, within⟩
  have along : ∀ i, i ≤ bound + 1 →
      ∃ path : ExecutionPath Controls.Branching.growing.limit none (some (bound + 1, i)),
        path.length = i + 1 := by
    intro i
    induction i with
    | zero =>
        intro _
        exact ⟨.cons ⟨⟨bound + 1, .enter le_rfl⟩⟩ (.refl _), rfl⟩
    | succ i ih =>
        intro small
        obtain ⟨path, length⟩ := ih (by omega)
        refine ⟨path.append (.cons ⟨⟨0, .advance (by omega)⟩⟩ (.refl _)), ?_⟩
        exact (Mettapedia.GSLT.Ultrainfinite.Route.length_append path _).trans
          (congrArg (· + _) length)
  obtain ⟨path, length⟩ := along (bound + 1) le_rfl
  have := within _ path
  omega

end Search

/-! ## The scheduler is not the hosting -/

section Scheduling

variable {A : GSLT.{uA}} {B : GSLT.{uB}}

/-- **A normal form reported by any runner of the target certifies a source evaluation** with its
result, given nonempty implementation blocks. No property of the runner beyond soundness is used,
and exhaustion certifies nothing. -/
theorem source_evaluation_of_run (C : OperationalCorrespondence A B)
    (positive : PositiveImplementation C.related) (scheduler : DeterministicStrategy B)
    {a : A.Term} {t final : B.Term} (related : C.related a t) {fuel : ℕ}
    (reported : scheduler.run fuel t = .normal final) :
    ∃ n, A.MultiStep a n ∧ A.IsNormalForm n ∧ C.related n final := by
  obtain ⟨path, normal⟩ := scheduler.run_normal reported
  exact evaluation_reflected C positive related path normal

end Scheduling

#print axioms DeterministicStrategy.stronglyNormalizing_strategy
#print axioms DeterministicStrategy.weaklyNormalizing_of_strategy
#print axioms DeterministicStrategy.run_normal
#print axioms DeterministicStrategy.run_exhausted
#print axioms DeterministicStrategy.run_normal_add
#print axioms DeterministicStrategy.run_normal_iff
#print axioms twoStrategies
#print axioms exhaustion_is_not_a_verdict
#print axioms stronglyNormalizing_of_boundedRuns
#print axioms unbounded_but_terminating
#print axioms source_evaluation_of_run

end Mettapedia.GSLT.Termination.Strategies
