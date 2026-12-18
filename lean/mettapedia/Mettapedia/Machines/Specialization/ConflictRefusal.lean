module

public import Mettapedia.Machines.CompilerRefusalReport

/-!
# Remembering a conflict in a generic region

An executor which can end an entire region at an empty producer must
decline a region that can still owe an earlier argument diagnostic.
This is a sufficient refusal policy. It is conservative even for branches
which cannot be taken together.

The scan is over generic operations in the current demand's program.
It makes no inference from the outcome of an individual call. Publication
uses the existing refusal cache and its authority and generation checks.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.ConflictRefusal

open CompilerDemandTrace CompilerRefusalReport
open PreparedRefusalCache (Callee)

inductive Operation where
  | typedComputation
  | emptyProducer
  | ordinary
  deriving DecidableEq

/-- Stop as soon as both operations have been observed. -/
def scan (typed empty : Bool) : List Operation → Bool
  | [] => typed && empty
  | op :: more =>
    if typed && empty then true
    else scan (typed || op == .typedComputation) (empty || op == .emptyProducer) more

theorem scan_iff (typed empty : Bool) (ops : List Operation) :
    scan typed empty ops = true ↔
      (typed = true ∨ .typedComputation ∈ ops) ∧ (empty = true ∨ .emptyProducer ∈ ops) := by
  induction ops generalizing typed empty with
  | nil => simp [scan]
  | cons op more ih =>
    cases op <;> cases typed <;> cases empty <;> simp [scan, ih]

variable {Plan : Type}

def check (ops : List Operation) (rest : Script Plan) : Script Plan :=
  if scan false false ops then .refuse (.stable 0) else rest

/-- The two result demands may generate different regions. -/
def prepare (ops : Demand → List Operation) (rest : Demand → Script Plan) : Script Plan :=
  .demand (check (ops .scalar) (rest .scalar)) (check (ops .answers) (rest .answers))

variable (ops : Demand → List Operation) (rest : Demand → Script Plan) (current : Demand)

theorem prepare_result :
    reference current (prepare ops rest) =
      if .typedComputation ∈ ops current ∧ .emptyProducer ∈ ops current then
        .error (.stable 0)
      else reference current (rest current) := by
  cases current <;> simp [prepare, reference, check, scan_iff] <;> split <;> rfl

theorem records_only_current
    (typed : .typedComputation ∈ ops current) (empty : .emptyProducer ∈ ops current) :
    let receipt := build (prepare ops rest) current true true true false
    receipt.status = .stableRefused ∧ selected receipt current = some 0 ∧
      ∀ other, other ≠ current → selected receipt other = none := by
  have found : scan false false (ops current) = true :=
    (scan_iff _ _ _).mpr ⟨.inr typed, .inr empty⟩
  cases current <;>
    simp [build, prepare, check, found, inspect, certificate, currentFact, stableResult,
      Report.sharedRefusal, earlyAnswerGate, forbiddenBeforeRead, selected] <;>
    intro other <;> cases other <;> simp

/-- Every input makes its own ordinary observation even on a hit. It
can include an error, a suspension, effects and a residual state. -/
theorem fallback_after_publication {Stamp Key Input Reply : Type}
    [DecidableEq Stamp] [DecidableEq Key]
    (world : Stamp → Key → Callee Plan) (stamp : Stamp) (key : Key)
    (source : (world stamp key).compiler = prepare ops rest)
    (typed : .typedComputation ∈ ops current) (empty : .emptyProducer ∈ ops current)
    (cache : PreparedRefusalCache.Cache Stamp Key)
    (valid : PreparedRefusalCache.Valid world cache)
    (run : Plan → Input → Reply) (ordinary : Input → Reply) (input : Input) :
    PreparedRefusalCache.executeCached world stamp key current
      (publish world stamp stamp key current true true false true cache)
      (fun p => run p input) (ordinary input) = ordinary input := by
  rw [execution_after_publication _ _ _ _ _ _ _ _ _ _ valid]
  simp [PreparedRefusalCache.execute, PreparedRefusalCache.worker, source,
    prepare_result, typed, empty, Except.toOption]

theorem separated :
    let ops : Demand → List Operation := fun d =>
      match d with
      | .scalar => [.ordinary, .typedComputation, .ordinary, .emptyProducer]
      | .answers => [.typedComputation]
    let rest : Demand → Script Nat := fun _ => .done 3
    reference .scalar (prepare ops rest) = .error (.stable 0) ∧
    reference .answers (prepare ops rest) = .ok 3 ∧
    reference .scalar (prepare (fun _ => [.emptyProducer]) rest) = .ok 3 := by
  simp [prepare_result, reference]

end Mettapedia.Machines.Specialization.ConflictRefusal
