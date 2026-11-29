import Mettapedia.Machines.TIsa.Derivation.Conditions.CapturedAskCompilation
import Mettapedia.Machines.Specialization.InterleavedDriving

/-!
# Pricing a compiled question at its entry boundary

An entry that fits runs one compiled segment instead of its primitive transitions. A
price for the whole workload also charges the initial observations and comparisons, the
installation of the block, and validation and lookup on entry. This is a work model for
repeated invocations of one known question, not a statement about wall time or cache hits
after arbitrary edits.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.AskWork

open Mettapedia.Machines.Specialization.Driving (Advance Interleaved)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Tabulation)

section Driving

variable {X : Type} (machine : MachineCore X)

private theorem ordinary_counts (fuel : Nat) (start : machine.State) :
    let run := Interleaved.run machine (fun _ => none) fuel start
    run.ordinary = run.used ∧ run.compiled = 0 := by
  induction fuel generalizing start with
  | zero => simp [Interleaved.run]
  | succ n ih =>
    simp only [Interleaved.run]
    split
    · exact ⟨rfl, rfl⟩
    · rename_i next _
      have counts := ih next
      exact ⟨congrArg (· + 1) counts.1, counts.2⟩

private theorem one_segment (offer : (start : machine.State) → Option (Advance machine start)) (fuel : Nat)
    (start : machine.State) (segment : Advance machine start) (ready : offer start = some segment)
    (debit : segment.debit = fuel) :
    let run := Interleaved.run machine offer fuel start
    run.ordinary = 0 ∧ run.compiled = 1 := by
  cases fuel with
  | zero => exact (Nat.lt_irrefl 0 (debit ▸ segment.positive)).elim
  | succ n =>
    simp only [Interleaved.run, ready, debit, le_refl, dite_true]
    have noCredit : n + 1 - segment.debit = 0 := by omega
    rw [noCredit]
    simp [Interleaved.run]

end Driving

variable {F T V B : Type} [DecidableEq F] [DecidableEq T] [DecidableEq V] [DecidableEq B]

/-- Counts come from the actual driving loop, whose endpoint and source debit agree in
both routes. This includes the entry into the ask and its continuation, not later retries. -/
theorem dispatches (M : Matcher T V B) (A : Answers F T V B) (rules : List (RuleWithCondition F T))
    (plan : SpecializedAsks M A) (capacity : Nat) (store : Store V) (question : Condition F T)
    (pending : List (Goal F T)) (bindings : PointedMatch V B)
    (success : Success F T) (failure : Failure F T V B)
    (block : { b : StaticAsk V B // b = StaticAsk.compile M A question bindings.base.bindings })
    (ready : plan.resolve? question bindings.base.bindings = some block) :
    let machine := core M A rules
    let start : Config F T V B := .solve capacity store (.condition question :: pending) bindings success failure
    let fuel := block.val.debit + 1
    let ordinary := Interleaved.run machine (fun _ => none) fuel start
    let optimized := Interleaved.run machine (plan.prepare rules) fuel start
    ordinary.ordinary = fuel ∧ ordinary.compiled = 0 ∧ optimized.ordinary = 0 ∧ optimized.compiled = 1 ∧
      (ordinary.target, ordinary.used) = (optimized.target, optimized.used) := by
  let machine := core M A rules
  let start : Config F T V B := .solve capacity store (.condition question :: pending) bindings success failure
  let offer := plan.prepare rules
  let segment := block.val.advance M A rules capacity store question pending bindings success failure block.property
  have prepared : offer start = some segment := by simp [offer, start, SpecializedAsks.prepare, ready, segment]
  have counts := one_segment machine offer segment.debit start segment prepared rfl
  have plain := ordinary_counts machine segment.debit start
  have same := (Interleaved.run machine (fun _ => none) segment.debit start).exactSlice
  have exactEnd := same.symm.trans (Interleaved.run machine offer segment.debit start).exactSlice
  have debit := congrArg Prod.snd (same.symm.trans segment.follows)
  exact ⟨plain.1.trans debit, plain.2, counts.1, counts.2, exactEnd⟩

/-! ## Charging the quoted work -/

/-- Prices not fixed by the transition semantics. `install` can charge construction and
key metadata beyond the counted query reads and candidate tests. `lookup` can charge
finding the entry; `validate` is the price per inspected dependency stamp cell. -/
structure Prices where
  primitive : Nat
  segment : Nat
  readCell : Nat
  testCandidate : Nat
  install : Nat
  lookup : Nat
  validate : Nat

def candidateTests (block : StaticAsk V B) : Nat := block.debit - 1

def ordinaryBill (p : Prices) (calls reads : Nat) (block : StaticAsk V B) : Nat :=
  calls * ((block.debit + 1) * p.primitive + reads * p.readCell)

def compiledBill (p : Prices) (calls reads checks : Nat) (block : StaticAsk V B) : Nat :=
  reads * p.readCell + candidateTests block * p.testCandidate + p.install +
    calls * (p.segment + p.lookup + checks * p.validate)

omit [DecidableEq V] [DecidableEq B] in
/-- Reuse pays exactly when its per-call savings repay preparation. The subtraction
is truncated: a nonpositive per-call saving can never win by reuse. -/
theorem work_wins_iff (p : Prices) (calls reads checks : Nat) (block : StaticAsk V B) :
    compiledBill p calls reads checks block < ordinaryBill p calls reads block ↔
      reads * p.readCell + candidateTests block * p.testCandidate + p.install <
        calls * ((block.debit + 1) * p.primitive + reads * p.readCell -
          (p.segment + p.lookup + checks * p.validate)) := by
  unfold compiledBill ordinaryBill
  rw [Nat.mul_sub_left_distrib]
  omega

omit [DecidableEq V] [DecidableEq B] in
/-- A dispatch saving does not pay for compilation when its per-entry bill already
exceeds the whole ordinary run. It cannot be repaired by increasing the reuse count. -/
theorem no_win_for_expensive_entry (p : Prices) (calls reads checks : Nat) (block : StaticAsk V B)
    (expensive : (block.debit + 1) * p.primitive + reads * p.readCell ≤ p.segment + p.lookup + checks * p.validate) :
    ordinaryBill p calls reads block ≤ compiledBill p calls reads checks block :=
  (Nat.mul_le_mul_left _ expensive).trans (Nat.le_add_left _ _)

namespace Examples

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Machines.VersionedValidation

private def matcher : Matcher Nat Nat Unit :=
  ⟨(), fun _ term value => if term = value then some () else none, fun _ value => some value⟩

private def question : Condition Nat Nat := ⟨11, 1, []⟩
private def rule : RuleWithCondition Nat Nat := ⟨⟨PUnit.unit, ⟨[], [], [], [], [11]⟩, []⟩, [question]⟩
private def rules : List (RuleWithCondition Nat Nat) := [rule]
private def table : Tabulation Nat Nat := ⟨fun _ _ value => value⟩
private def replies (n : Nat) : List Nat := List.replicate n 0 ++ [11]
private def history (n : Nat) : History 0 Unit (List Nat) := fun _ _ => replies n
private def query : Query Nat Nat Unit Nat Unit (List Nat) := fun _ => .read () .pure
private def version : Cut 0 → Unit → Nat := fun _ _ => 0
private theorem fixed (n : Nat) : IsVersioning (history n) id version :=
  ⟨fun i _ => Fin.elim0 i, fun i _ _ => Fin.elim0 i⟩

private def captured (n : Nat) :=
  StampedAsks.compileKnown matcher table query (history n) id version 0 (fun _ => true) [(rule, ())]

private def answers (n : Nat) : Answers Nat Nat Nat Unit := snapshotAnswers table query (history n 0)
private def plan (n : Nat) : SpecializedAsks matcher (answers n) := (captured n).cache.retain (fixed n) le_rfl
private def block (n : Nat) : StaticAsk Nat Unit := StaticAsk.compile matcher (answers n) question ()

private theorem block_shape (n : Nat) : block n = .hit n 11 () [] :=
  StaticAsk.build_rejected_then_hit matcher 11 () () 0 11 [] rfl rfl n

private def start : Config Nat Nat Nat Unit :=
  .solve 1 ⟨[], 0⟩ [.condition question] (PointedMatch.start matcher) .fire .quiescent

private theorem resolves (n : Nat) : (plan n).resolve? question () = some ⟨block n, rfl⟩ := rfl

theorem long_rejection_prefix_dispatches (n : Nat) :
    let machine := core matcher (answers n) rules
    let full := Interleaved.run machine (fun _ => none) (n + 3) start
    let fast := Interleaved.run machine ((plan n).prepare rules) (n + 3) start
    full.ordinary = n + 3 ∧ fast.ordinary = 0 ∧ fast.compiled = 1 ∧ (full.target, full.used) = (fast.target, fast.used) := by
  have counts := dispatches matcher (answers n) rules (plan n) 1 ⟨[], 0⟩ question []
    (PointedMatch.start matcher) .fire .quiescent ⟨block n, rfl⟩ (resolves n)
  have debit : (block n).debit + 1 = n + 3 := by rw [block_shape]; rfl
  rw [debit] at counts
  exact ⟨counts.1, counts.2.2⟩

/-- Example prices: building the block has a fixed cost, each entry checks one cell,
and running the residual does not repeat any of its candidate tests. -/
private def prices : Prices := ⟨1, 1, 1, 1, 8, 1, 1⟩

private def checkedCells (n : Nat) : Nat := ((captured n).cache.entries.map fun e => e.2.length).sum

theorem actual_reads_and_stamp_size (n : Nat) : (captured n).queryReads = 1 ∧ checkedCells n = 1 :=
  ⟨rfl, rfl⟩

theorem short_calls_lose_despite_dispatch_savings :
    ordinaryBill prices 2 (captured 0).queryReads (block 0) <
      compiledBill prices 2 (captured 0).queryReads (checkedCells 0) (block 0) := by decide +kernel

theorem longer_calls_win_after_reuse :
    compiledBill prices 2 (captured 20).queryReads (checkedCells 20) (block 20) <
      ordinaryBill prices 2 (captured 20).queryReads (block 20) := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.Derivation.Conditions.AskWork
