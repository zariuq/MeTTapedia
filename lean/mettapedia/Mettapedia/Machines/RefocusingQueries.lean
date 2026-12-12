module

public import Mettapedia.Machines.Refocusing
public import Mettapedia.GSLT.Contracts.AdministrationJoins

/-!
# Query-stage emissions as a refocusing strategy

A query is a redex, an emitted result a value and a classified failure a blocked term, with no
frames. The ordered branching machine over query candidates is a block simulation of the
query-stage reduction semantics, and the first success of its frontiers is the first success of the
source's.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Refocusing

open Mettapedia.GSLT.Distinction.ProductiveBlocks

/-! ## Query-stage emissions

An emitted result is complete for this query stage even when its payload still
needs evaluation. Failure classification and an evaluated-result observer are
explicit policies. This adapter neither evaluates emitted payloads nor proves
that native rejected attempts preserve effects, ownership or execution cost.
-/

namespace QueryEmission

inductive Term (Query Result Failure : Type) where
  | pending (query : Query)
  | emitted (result : Result)
  | failed (result : Result) (failure : Failure)
  deriving DecidableEq, Repr

variable {Query Result Failure Candidate : Type}

def signature (Query Result Failure : Type) : Signature where
  Term := Term Query Result Failure
  Kind := Unit
  Frame _ _ := Empty
  Value _ := Result
  Redex _ := Query
  plugFrame frame _ := frame.elim
  valueTerm := Term.emitted
  redexTerm := Term.pending

def traversal : Traversal (signature Query Result Failure) where
  inspect _
    | .pending query => .redex query
    | .emitted result => .value result
    | .failed result failure => .blocked (.failed result failure)
  resume frame _ := frame.elim
  inspect_correct _ term := by cases term <;> rfl
  resume_correct frame _ := frame.elim

/-- Failure records retain the original result or receipt beside its classifier. -/
def classify (failure : Result → Option Failure) (result : Result) : Term Query Result Failure :=
  match failure result with
  | none => .emitted result
  | some reason => .failed result reason

def strategy (candidates : Query → List Candidate) (attempt : Query → Candidate → List Result)
    (failure : Result → Option Failure) : BranchingStrategy (signature Query Result Failure) Candidate where
  toTraversal := traversal
  candidates := candidates
  attempt query candidate := (attempt query candidate).map (classify failure)

def decompose : Term Query Result Failure → Decomposition (signature Query Result Failure) ()
  | .pending query => .redex .nil query
  | .emitted result => .value result
  | .failed result failure => .blocked .nil (.failed result failure)

def credits : SearchCredits (traversal (Query := Query) (Result := Result) (Failure := Failure)) where
  term _ term := match term with | .emitted _ => 1 | _ => 0
  frame frame := frame.elim
  inspect_value := by
    intro kind term result inspected
    cases term <;> simp_all [traversal]
  inspect_descend := by
    intro outer term inner child frame
    exact frame.elim
  resume_value _ _ frame := frame.elim
  resume_descend _ _ _ frame := frame.elim

theorem unique :
    (traversal (Query := Query) (Result := Result) (Failure := Failure)).UniqueDecomposition decompose where
  value _ := rfl
  redex context query := by
    cases context with
    | nil => rfl
    | cons _ frame => exact frame.elim
  inspect_blocked context term blocked inspected := by
    cases context with
    | nil =>
        cases term with
        | pending query => simp [traversal] at inspected
        | emitted result => simp [traversal] at inspected
        | failed result failure =>
            have same : Term.failed result failure = blocked := Decision.blocked.inj inspected
            subst blocked
            rfl
    | cons _ frame => exact frame.elim
  resume_blocked _ frame := frame.elim

/-- An independent one-layer specification: candidates produce an ordered
flatMap of results; emitted and declared failure records do not run again. -/
def source (candidates : Query → List Candidate) (attempt : Query → Candidate → List Result)
    (failure : Result → Option Failure) : Mettapedia.GSLT.Distinction.OrderedSystem
      (Term Query Result Failure) where
  step
    | .pending query => ((candidates query).flatMap (attempt query)).map (classify failure)
    | _ => []
  halted
    | .emitted _ => true
    | _ => false

theorem source_agreement (candidates : Query → List Candidate)
    (attempt : Query → Candidate → List Result) (failure : Result → Option Failure) :
    (strategy candidates attempt failure).source decompose = source candidates attempt failure := by
  apply congrArg₂ (@Mettapedia.GSLT.Distinction.OrderedSystem.mk (Term Query Result Failure))
  · funext term
    cases term with
    | pending query =>
        change (((candidates query).flatMap fun candidate =>
          (attempt query candidate).map (classify failure)).map id) =
            ((candidates query).flatMap (attempt query)).map (classify failure)
        rw [List.map_id, List.map_flatMap]
    | emitted => rfl
    | failed => rfl
  · funext term
    cases term <;> rfl

theorem orderedSimulation (candidates : Query → List Candidate)
    (attempt : Query → Candidate → List Result) (failure : Result → Option Failure) :
    Mettapedia.GSLT.Distinction.OrderedSimulation (source candidates attempt failure)
      ((strategy candidates attempt failure).saturated credits ())
      (Mettapedia.GSLT.Distinction.BlockSimulation.StableRelated Configuration.stable
        ((strategy candidates attempt failure).Block decompose)) :=
  source_agreement candidates attempt failure ▸
    BranchingStrategy.orderedSimulation (strategy := strategy candidates attempt failure)
      (root := ()) (decompose := decompose) credits unique

theorem outcomes (candidates : Query → List Candidate)
    (attempt : Query → Candidate → List Result) (failure : Result → Option Failure)
    (fuel : Nat) (term : Term Query Result Failure) :
    ((source candidates attempt failure).runFrontier fuel [term]).filterMap
        ((strategy candidates attempt failure).sourceOutcome decompose) =
      (((strategy candidates attempt failure).saturated credits ()).runFrontier fuel
        ((strategy candidates attempt failure).entry credits () term)).filterMap
        (strategy candidates attempt failure).outcome := by
  rw [← source_agreement candidates attempt failure]
  exact BranchingStrategy.outcomes (strategy := strategy candidates attempt failure)
    (root := ()) (decompose := decompose) credits unique fuel term

def querySuccess (candidates : Query → List Candidate) (attempt : Query → Candidate → List Result)
    (failure : Result → Option Failure) :
    Configuration (signature Query Result Failure) Candidate () → Bool :=
  (strategy candidates attempt failure).succeeded

/-- This stricter observer uses a caller's declared evaluated-result predicate;
it does not supply an evaluator or equate evaluation with query completion. -/
def evaluatedSuccess (candidates : Query → List Candidate) (attempt : Query → Candidate → List Result)
    (failure : Result → Option Failure) (evaluated : Result → Bool)
    (configuration : Configuration (signature Query Result Failure) Candidate ()) : Bool :=
  match (strategy candidates attempt failure).outcome configuration with
  | some (.value result) => evaluated result
  | _ => false

theorem query_success_halts (candidates : Query → List Candidate)
    (attempt : Query → Candidate → List Result) (failure : Result → Option Failure)
    {configuration : Configuration (signature Query Result Failure) Candidate ()}
    (success : querySuccess candidates attempt failure configuration = true) :
    ((strategy candidates attempt failure).saturated credits ()).halted configuration = true :=
  BranchingStrategy.succeeded_halts (strategy := strategy candidates attempt failure) success

theorem evaluated_success_implies_query (candidates : Query → List Candidate)
    (attempt : Query → Candidate → List Result) (failure : Result → Option Failure)
    (evaluated : Result → Bool) (configuration : Configuration (signature Query Result Failure) Candidate ())
    (success : evaluatedSuccess candidates attempt failure evaluated configuration = true) :
    querySuccess candidates attempt failure configuration = true := by
  unfold evaluatedSuccess at success
  unfold querySuccess BranchingStrategy.succeeded
  cases observed : (strategy candidates attempt failure).outcome configuration with
  | none => simp [observed] at success
  | some outcome => cases outcome <;> simp_all

/-- Pruning is licensed at an emitted query result, including a payload that
the separate evaluated-result observer does not yet accept. -/
theorem first_success_prune (candidates : Query → List Candidate)
    (attempt : Query → Candidate → List Result) (failure : Result → Option Failure)
    (fuel : Nat) (before after : List (Configuration (signature Query Result Failure) Candidate ()))
    {answer : Configuration (signature Query Result Failure) Candidate ()}
    (success : querySuccess candidates attempt failure answer = true) :
    Mettapedia.GSLT.Contracts.Joins.firstSuccess (querySuccess candidates attempt failure)
        (((strategy candidates attempt failure).saturated credits ()).runFrontier fuel
          (before ++ answer :: after)) =
      Mettapedia.GSLT.Contracts.Joins.firstSuccess (querySuccess candidates attempt failure)
        (((strategy candidates attempt failure).saturated credits ()).runFrontier fuel
          (before ++ [answer])) :=
  Mettapedia.GSLT.Contracts.Joins.firstSuccess_prune
    (BranchingStrategy.saturate_halted_inert (strategy := strategy candidates attempt failure) credits ())
    (fun _ accepted => query_success_halts candidates attempt failure accepted)
    fuel before after success

end QueryEmission

end Mettapedia.Machines.Refocusing
