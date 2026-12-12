module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableService
public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableAnswerExamples

/-!
# A bound argument, two possible continuations, and a productive cycle

The ordinary condition service recognizes a grounded input and returns its occurrences; it does
not consult the compiled catalog. Both the count cover and the support cover are proved for every
variant of the recorded request, including different input and output variable names.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableExamples

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (rowSig)
open RuleSyntax.ComputedConditions (Condition)
open NamesOnTheStep (Expr)
open Rows (Bindings matcher)
open ScopedCallTable (Entry Request Same)
open ScopedTableService
open AnswerTable

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

def query (arg output : Nat) : Condition Nat RTm := ⟨.var output, 17, [.var arg]⟩

def seed : Request rowSig Nat Nat := Request.ofCondition 5 (query 0 1) [(0, Rows.toGround (.sym 11))]

def sourceRows (request : Request rowSig Nat Nat) : List Expr :=
  match request.function, request.batch with
  | 17, [.const (.sym 11), .var _] => [.sym 7, .sym 7, .sym 7, .sym 7]
  | 18, [.const (.sym 7), .var _] => [.sym 2, .sym 3]
  | _, _ => []

def source : Answers Nat RTm Expr Bindings :=
  ⟨⟨fun _ _ output => output⟩, fun c θ => sourceRows (Request.ofCondition 5 c θ)⟩

private theorem source_at_variant (c : Condition Nat RTm) (θ : Bindings)
    (same : Same seed (Request.ofCondition 5 c θ)) :
    source.list c θ = [.sym 7, .sym 7, .sym 7, .sym 7] := by
  obtain ⟨_, callable, rename, _, shape⟩ := same
  have head : (Request.ofCondition 5 c θ).function = 17 := callable.symm
  have view : (Request.ofCondition 5 c θ).batch = [.const (.sym 11), .var (rename 1)] := shape.symm
  change sourceRows (Request.ofCondition 5 c θ) = _
  unfold sourceRows
  rw [head, view]
  rfl

def store : Store Expr := ⟨[], 0⟩
def started : PointedMatch Expr Bindings :=
  ⟨{ Match.start matcher with bindings := [(6, Rows.toGround (.sym 11))] }, []⟩
def entered : Condition Nat RTm := query 6 8
def suffix : List (Goal Nat RTm) :=
  [.condition ⟨.var 9, 18, [.var 8]⟩, .determinate (.produce (.var 9))]
def payload {n : Nat} : Fin n → Expr := fun _ => .sym 7

def finiteEntries : List (Entry rowSig Nat Nat 2) := [⟨seed, [1]⟩]
abbrev finite := TableAnswerExamples.product

theorem covers_finite : CoversCount finiteEntries 5 payload source finite 2 := by
  intro e member c θ same
  obtain rfl : e = ⟨seed, [1]⟩ := List.mem_singleton.mp member
  rw [source_at_variant c θ same]
  have generated : TableAnswers.expand finite 2 [1] payload = [.sym 7, .sym 7, .sym 7, .sym 7] := by
    decide +kernel
  rw [generated]

theorem counted_run_agrees : count? finiteEntries 5 payload source matcher store entered started suffix
    (countMachine finite 2) = some (solve matcher source store (.condition entered :: suffix) started).length :=
  count_agrees finiteEntries 5 payload source finite matcher store entered started suffix
    (values := #v[2, 4]) (keys := [1])
    ScheduleExamples.four_answers_reach_quiescence (by decide +kernel) covers_finite

theorem four_proofs_times_two_continuations :
    count? finiteEntries 5 payload source matcher store entered started suffix (countMachine finite 2) = some 8 := by
  decide +kernel

theorem count_of_other_snapshot_declined :
    count? finiteEntries 6 payload source matcher store entered started suffix (countMachine finite 2) = none := by
  decide +kernel

def cyclic : List (Clause 1) := [⟨0, []⟩, ⟨0, [0]⟩]
def cyclicEntries : List (Entry rowSig Nat Nat 1) := [⟨seed, [0]⟩]

theorem covered_support : CoversSupport cyclicEntries 5 payload source cyclic := by
  intro e member c θ same point
  obtain rfl : e = ⟨seed, [0]⟩ := List.mem_singleton.mp member
  rw [source_at_variant c θ same]
  have witness : ∃ proof, Derives cyclic 0 proof := (presence_complete cyclic 0).mp (by decide +kernel)
  constructor
  · intro seen
    have same : point = .sym 7 := by simpa using seen
    exact ⟨0, List.mem_singleton_self _, witness, same.symm⟩
  · rintro ⟨_, _, _, same⟩
    simp [payload] at same
    simp [← same]

theorem productive_count_declines (fuel : Nat) :
    count? cyclicEntries 5 payload source matcher store entered started suffix (countMachine cyclic fuel) = none := by
  have infinite : Infinite (AnswerWitness cyclic 0) := productive_cycle_has_infinite_derivations
  rw [infinite_counts_exhaust cyclic 0 infinite fuel]
  have hit : selector cyclicEntries 5 entered started.base.bindings = some [0] := by decide +kernel
  simp only [count?, hit, Option.bind_some, TableConsumption.completedCount]

theorem productive_presence_exact :
    present? cyclicEntries 5 payload source matcher store entered started suffix (presenceMachine cyclic 1) = some true ↔
      ∃ result, result ∈ solve matcher source store (.condition entered :: suffix) started :=
  presence_agrees cyclicEntries 5 payload source cyclic matcher store entered started suffix
    (keys := [0])
    (by decide +kernel) covered_support

theorem productive_presence_returns :
    present? cyclicEntries 5 payload source matcher store entered started suffix (presenceMachine cyclic 1) = some true := by
  decide +kernel

def wrongBinding : List (Goal Nat RTm) :=
  [.determinate (.check (.equal (.var 8) (Rows.toGround (.sym 8)).toTerm))]

theorem proof_exists_but_its_continuation_can_fail :
    present? cyclicEntries 5 payload source matcher store entered started wrongBinding (presenceMachine cyclic 1) = some false := by
  decide +kernel

theorem neither_table_supplies_the_first_occurrence :
    terminal? finiteEntries 5 payload source matcher store entered started suffix
      (countMachine finite 2) (presenceMachine finite 2) .first = none := rfl

end Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableExamples
