module

public import Mettapedia.Machines.ReadOnlyQueryDemand
public import Mettapedia.Machines.StoreAndDemand.FirstContinuation

/-!
# Root demand and strict operand read obligations

A read-only prefix needs the views it actually reaches. A strict operand
cannot use the footprint of a shorter observation to certify completion.
An upper bound on the strict operand's possible reads is a conservative
way to establish coverage, without assuming that two answer words agree.

The declarations below use the existing optional-read semantics and the
existing strict/streaming decision theorem. They neither introduce a new
query runner nor account for any source-side effects already paid.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StoreAndDemand.FirstFactReads

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ReadOnlyQueryDemand
open FirstContinuation (Signal)

variable {Key Reply Output : Type}

/-- Every reply is considered, even ones that a particular store will not
give. A successful static check is sufficient, not always necessary. -/
inductive BoundedBy (allowed : List Key) : Program Key Reply Output → Prop where
  | pure (value : Output) : BoundedBy allowed (.pure value)
  | read {key : Key} {next : Reply → Program Key Reply Output}
      (member : key ∈ allowed) (branches : ∀ reply, BoundedBy allowed (next reply)) :
      BoundedBy allowed (.read key next)

theorem reached_key_bounded (source : Key → Reply) {allowed : List Key}
    {program : Program Key Reply Output} (bounded : BoundedBy allowed program)
    {observation : Key × Reply} (found : observation ∈ (run source program).reads) :
    observation.1 ∈ allowed := by
  induction bounded with
  | pure v => simp [run] at found
  | @read key next member branches ih =>
    simp only [run, List.mem_cons] at found
    rcases found with rfl | rest
    · exact member
    · exact ih (source key) rest

def hasViews (available : Key → Option Reply) (allowed : List Key) : Bool :=
  allowed.all fun key => (available key).isSome

/-- No callback is run to manufacture a missing view. Once every key in the
static bound is available and true of the live source, the complete operand
has the source's exact ordered decisions and queries. -/
theorem strict_word_exact (source : Key → Reply) (available : Key → Option Reply)
    (truthful : Truthful source available) {allowed : List Key}
    {program : Program Key Reply Output} (bounded : BoundedBy allowed program)
    (checked : hasViews available allowed = true) :
    run available (demand program) = lifted (run source program) := by
  apply demand_eq_of_covered
  intro observation member
  have present := List.all_eq_true.mp checked observation.1
    (reached_key_bounded source bounded member)
  cases found : available observation.1 with
  | none => simp [found] at present
  | some value =>
    rw [truthful _ _ found, run_agrees source program observation member]

variable {Input Answer Event Reason : Type}

/-- The retained prefix computation can compose with a strict operand only
after proving coverage and real completion. The conclusion is decision
equality, not equal source fuel or equal effects. -/
theorem strict_operand_then_first
    (source : Key → Reply) (available : Key → Option Reply)
    (truthful : Truthful source available) {allowed : List Key}
    {operand : Program Key Reply (List (Signal Input Event Reason))}
    (bounded : BoundedBy allowed operand) (checked : hasViews available allowed = true)
    (receive : Input → List (Signal Answer Event Reason)) {values : List Input}
    (complete : FirstContinuation.gatherOperand (run source operand).answer = .ok values) :
    (run available (demand operand)).answer.map (fun word =>
        (FirstContinuation.run receive word).decision) =
      some (FirstContinuation.afterOperand receive (run source operand).answer) := by
  rw [strict_word_exact source available truthful bounded checked]
  simp only [lifted, Option.map_some, Option.some.injEq]
  exact FirstContinuation.completed_operand_decision receive complete

namespace Controls

def available : Bool → Option Nat
  | false => some 7
  | true => none

def rootPrefix : Program Bool Nat Nat := .read false .pure

def finishedOperand : Program Bool Nat (List (Signal Nat Unit Unit)) :=
  .read false fun first => .read true fun later => .pure [.offer first, .offer later]

theorem a_root_hit_is_not_a_completed_operand :
    (run available (demand rootPrefix)).answer = some 7 ∧
      hasViews available [false, true] = false ∧
      (run available (demand finishedOperand)).answer = none := by
  simp [run, demand, available, hasViews, rootPrefix, finishedOperand]

theorem finishing_the_operand_reads_the_suffix :
    let oracle : Bool → Nat := fun key => if key then 11 else 7
    hasViews (some ∘ oracle) [false, true] = true ∧
      (run (some ∘ oracle) (demand finishedOperand)).reads =
        [(false, some 7), (true, some 11)] := by
  simp [run, demand, hasViews, finishedOperand]

end Controls
end Mettapedia.Machines.StoreAndDemand.FirstFactReads
