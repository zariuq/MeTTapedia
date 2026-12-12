module

public import Mettapedia.GSLT.Control.EvaluationMachineQueries
public import Mettapedia.GSLT.Core.NonFactorization

/-! # What a settled frame-machine state must retain

At a reachable decision point the focus, plugged into its stack, determines
the future ordered publications and the future frontier at every source-round
depth. The theorem concerns the declared finite rule scan, the fixed relation
environment, and settled states. A machine partway through testing a candidate
can still have outstanding work at the same plugged term.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.FrameView

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Machines.Refocusing
open Mettapedia.GSLT.Distinction
open FairOccurrenceEnumeration

abbrev State (m : Machine) := Configuration m.spec.declaration.signature Nat ()

abbrev Represents (m : Machine) (env : RelationEnv) :=
  BlockSimulation.StableRelated Configuration.stable
    ((m.strategy env).Block (m.spec.declaration.decompose ()))

private theorem simulation (m : Machine) (env : RelationEnv) :
    OrderedSimulation (m.listing env) (m.settled env) (Represents m env) :=
  (m.strategy env).orderedSimulation _ (m.spec.declaration.unique m.admitted.strategy.wellFormed ())

private theorem readback_eq {m : Machine} {env : RelationEnv} {t : Pattern} {q : State m}
    (h : Represents m env t q) : q.readback = t := by
  obtain ⟨single,stable⟩ := h
  cases q with
  | attempt => contradiction
  | search | focus | blocked => exact (List.singleton_inj.mp single.1).symm

private theorem readbacks {m : Machine} {env : RelationEnv} {xs : List Pattern} {qs : List (State m)}
    (h : List.Forall₂ (Represents m env) xs qs) : qs.map Configuration.readback = xs := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons (readback_eq h) ih

private theorem is_represented {m : Machine} {env : RelationEnv} {xs : List Pattern} {qs : List (State m)}
    (h : List.Forall₂ (Represents m env) xs qs) {q : State m} (mem : q ∈ qs) :
    Represents m env q.readback q := by
  induction h with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact (readback_eq h).symm ▸ h
    · exact ih later

/-- Each state in an actually loaded and explored layer is represented by
its own plugged term. -/
theorem reachable {m : Machine} {env : RelationEnv} {initial : Pattern} {depth : Nat} {q : State m}
    (reached : q ∈ layer (m.settled env).step depth (m.load env initial)) :
    Represents m env q.readback q := by
  have roots := (m.strategy env).frontiers (m.spec.declaration.credits m.admitted.strategy.wellFormed) (m.spec.declaration.unique m.admitted.strategy.wellFormed ()) 0 initial
  exact is_represented (layer_related (simulation m env) roots depth) reached

/-- The non-probabilistic transition law on this view retains all repeated
successor occurrences in order. -/
theorem next {m : Machine} {env : RelationEnv} {t : Pattern} {q : State m}
    (h : Represents m env t q) :
    ((m.settled env).step q).map Configuration.readback = sourceNext env m.language m.spec t :=
  (readbacks ((simulation m env).step h)).trans (listing_eq m env t)

/-- The plug also computes the full ordered future at any finite depth. -/
theorem future {m : Machine} {env : RelationEnv} {t : Pattern} {q : State m}
    (h : Represents m env t q) (n : Nat) :
    (layer (m.settled env).step n [q]).map Configuration.readback =
      layer (sourceNext env m.language m.spec) n [t] := by
  rw [← funext (listing_eq m env)]
  exact readbacks (layer_related (simulation m env) (List.Forall₂.cons h List.Forall₂.nil) n)

private theorem same_report {m : Machine} {env : RelationEnv} {t : Pattern} {q : State m}
    (h : Represents m env t q) : m.sourceResult env t = m.readResult env q := by
  have r := (m.strategy env).outcome_agreement h
  cases a : (m.strategy env).sourceOutcome (m.spec.declaration.decompose ()) t <;>
    cases b : (m.strategy env).outcome q <;> rw [a,b] at r <;> cases r <;>
    simp_all [Machine.sourceResult,Machine.readResult]

theorem publications {m : Machine} {env : RelationEnv} {t : Pattern} {q : State m}
    (h : Represents m env t q) (n : Nat) :
    prefixAnswers (m.settled env).step (m.readResult env) [q] n =
      prefixAnswers (sourceNext env m.language m.spec) (sourceReport env m.language m.spec) [t] n := by
  rw [← funext (listing_eq m env),← funext (sourceResult_eq m env)]
  exact (prefix_equal (simulation m env) (List.Forall₂.cons h List.Forall₂.nil) _ _
    (fun _ _ => same_report) n).symm

/-- If two reachable decision points have the same plugged term, the same
source query can be reused for every remaining number of rounds. -/
theorem same_future {m : Machine} {env : RelationEnv} {t u : Pattern} {i j : Nat} {p q : State m}
    (seenP : p ∈ layer (m.settled env).step i (m.load env t))
    (seenQ : q ∈ layer (m.settled env).step j (m.load env u))
    (same : p.readback = q.readback) (n : Nat) :
    prefixAnswers (m.settled env).step (m.readResult env) [p] n =
      prefixAnswers (m.settled env).step (m.readResult env) [q] n := by
  rw [publications (reachable seenP),publications (reachable seenQ),same]

/-- The factor map is executable: run the sourced query on the plugged
term. No choice of a representative in each reachable fibre is needed. -/
theorem report_factors (m : Machine) (env : RelationEnv) (n : Nat) :
    let Reachable := {q : State m // ∃ t d, q ∈ layer (m.settled env).step d (m.load env t)}
    Core.NonFactorization.Factors (fun q : Reachable => q.val.readback)
      (fun q => prefixAnswers (m.settled env).step (m.readResult env) [q.val] n) := by
  refine ⟨fun t => prefixAnswers (sourceNext env m.language m.spec)
    (sourceReport env m.language m.spec) [t] n,?_⟩
  rintro ⟨q,t,d,reached⟩
  exact (publications (reachable reached) n).symm

/-- A focus-only interface forgets the enclosing frame(s). -/
def focused? {m : Machine} : State m → Option Pattern
  | .focus _ r => some r.val
  | _ => none



end Mettapedia.GSLT.Control.AuthoredEvaluation.FrameView
