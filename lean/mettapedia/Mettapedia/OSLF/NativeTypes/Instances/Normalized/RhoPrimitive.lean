module

public import Mettapedia.OSLF.MeTTaIL.GeneralRhoStandardSites
public import Mettapedia.OSLF.MeTTaIL.GeneralRuleJobCoverage
public import Mettapedia.OSLF.NativeTypes.Decision.Machine.Interface

import all Mettapedia.OSLF.MeTTaIL.GeneralRhoStandardSites
import all Mettapedia.OSLF.MeTTaIL.GeneralRuleJobCoverage
import all Mettapedia.OSLF.NativeTypes.Decision.Machine.Interface
import all Mettapedia.OSLF.NativeTypes.Decision.Stream
import all Mettapedia.OSLF.NativeTypes.Decision.Reference.Core
import all Mettapedia.OSLF.MeTTaIL.GeneralRuleJobExecution
import all Mettapedia.OSLF.MeTTaIL.GeneralPlanEnvironment
@[expose] public section

/-!
# Finite original primitive receipts for rho's standard reduction contexts

The finite readout completes the actual licensed rule jobs in declaration and
site order. Coverage is of complete receipt values, including assignments,
matcher choices and premise histories; it does not follow from eventual
reachable-state exploration. The outer native cursor suspends the complete
readout as one operation, so its logical budget is not a physical cost bound.
-/

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Instances.Normalized.RhoPrimitive

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.Framework GSLTTypeSynthesis
open Mettapedia.OSLF.NativeTypes.Decision.Reference.Core
open Mettapedia.OSLF.NativeTypes.Decision.Machine
open Mettapedia.OSLF.NativeTypes.Decision.Scheduling

abbrev plan := GeneralRho.Standard.plan
abbrev proc : TypeExpr := .base "Proc"

@[expose] def Source (source : Pattern) : Prop :=
  OpenPatternWellSorted plan.snapshot.language plan.snapshot.free [] proc source

@[expose] def raw : Mettapedia.GSLT.GSLT := equalityGSLT Pattern fun source target =>
  ∃ receipt, GeneralOccurrenceSemantics.Primitive plan [] proc source receipt ∧ receipt.target = target

@[expose] def receipts (source : Pattern) : List GeneralRuleJobs.Receipt :=
  GeneralRuleJobExecution.completedReceipts plan [] proc source

theorem receipts_exact (source : Pattern) (receipt : GeneralRuleJobs.Receipt) :
    receipt ∈ receipts source ↔ GeneralOccurrenceSemantics.Primitive plan [] proc source receipt :=
  GeneralRuleJobExecution.mem_completedReceipts_iff plan [] proc source GeneralRho.Standard.stratified receipt

theorem receipts_source_step {source : Pattern} {receipt : GeneralRuleJobs.Receipt}
    (member : receipt ∈ receipts source) : raw.Step source receipt.target :=
  ⟨receipt, (receipts_exact source receipt).mp member, rfl⟩

theorem receipts_target_typed {source : Pattern} {receipt : GeneralRuleJobs.Receipt}
    (member : receipt ∈ receipts source) : Source receipt.target :=
  (GeneralPlanEnvironment.typing_iff plan [] proc receipt.target).mp
    ((receipts_exact source receipt).mp member).2.2.2.2

@[expose] def frontier (budget : Nat) (source : Pattern) := (receipts source).take budget

@[expose] def backend : Backend raw Source where
  Receipt _ := GeneralRuleJobs.Receipt
  target _ receipt := receipt.target
  frontier := frontier
  closed budget source := decide ((receipts source).length ≤ budget)
  sound _ _ _ member := receipts_source_step (List.mem_of_mem_take member)
  coverage budget source closed target stepped := by
    obtain ⟨receipt, valid, same⟩ := stepped
    refine ⟨receipt, ?_, same.symm⟩
    change receipt ∈ (receipts source).take budget
    rw [List.take_of_length_le (of_decide_eq_true closed)]
    exact (receipts_exact source receipt).mpr valid
  target_admitted _ _ _ _ member := receipts_target_typed (List.mem_of_mem_take member)
  completionBudget source := (receipts source).length
  complete_at _ _ := by simp
  frontier_stable source budget enough := by
    change (receipts source).take budget = (receipts source).take (receipts source).length
    rw [List.take_of_length_le enough, List.take_length]
  closed_stable _ _ enough := by
    simp [enough]

theorem cursor_sound (source : Pattern) (receipt : GeneralRuleJobs.Receipt)
    (member : receipt ∈ (Stream.pause fun _ => Stream.ofList (receipts source)).flatten) :
    raw.Step source receipt.target :=
  receipts_source_step (by simpa only [Stream.flatten, Stream.flatten_ofList] using member)

theorem cursor_coverage (source : Pattern) (_ : Source source) (target : Pattern)
    (stepped : raw.Step source target) :
    ∃ receipt ∈ (Stream.pause fun _ => Stream.ofList (receipts source)).flatten,
      raw.Equiv target receipt.target := by
  obtain ⟨receipt, valid, same⟩ := stepped
  exact ⟨receipt, by simpa only [Stream.flatten, Stream.flatten_ofList] using
    (receipts_exact source receipt).mpr valid, same.symm⟩

theorem cursor_target_admitted (source : Pattern) (_ : Source source)
    (receipt : GeneralRuleJobs.Receipt)
    (member : receipt ∈ (Stream.pause fun _ => Stream.ofList (receipts source)).flatten) :
    Source receipt.target :=
  receipts_target_typed (by simpa only [Stream.flatten, Stream.flatten_ofList] using member)

@[expose] def cursor : CursorBackend raw Source where
  Receipt _ := GeneralRuleJobs.Receipt
  target _ receipt := receipt.target
  tasks source := .pause fun _ => Stream.ofList (receipts source)
  sound source receipt member := cursor_sound source receipt member
  coverage source admitted target stepped := cursor_coverage source admitted target stepped
  target_admitted source admitted receipt member := cursor_target_admitted source admitted receipt member

/-- Every original primitive receipt remains in the finite cursor. -/
theorem cursor_receipts_exact (source : Pattern) :
    (cursor.tasks source).flatten = receipts source := Stream.flatten_ofList _

end Mettapedia.OSLF.NativeTypes.Instances.Normalized.RhoPrimitive

end
