module

public import Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedUnification
public import Mettapedia.Languages.MeTTa.HE.FramePresentation

/-! A finite raw record is a choice of representation, not a proof of
its authority. Check the name support and entailment in both directions
using the actual solved substitutions. Checking a requested record does
not require enumerating the other records in its fibre. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedRawRecord

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value RebuildPolicy)
open Spec.Eval.Completed (Frame)
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.Presentation.Theory (TypeSubstSatisfied presentedValuation normal_presentedValuation_satisfied
  applyTypeValuation_presented_eq_apply)
open Spec.Type.Presentation.BindingTheory (ReadoutCertificate bindingLeftPacket bindingRightPacket bindingPacket_equation_iff)
open Spec.Type.Presentation.Completeness
open Spec.Bindings.ScopeObservation
  (specBindingVars LogicalMergeRel bindingSatisfied_append_iff mem_specBindingVars_append)
open CheckedAnnotatedUnification (solve solve_sound solve_eventually)
open FramePresentation (Agrees)

def entails (table : TypeSubst) (candidate : Bindings) : Bool :=
  decide (table.apply (bindingLeftPacket candidate) = table.apply (bindingRightPacket candidate))

/-- A solved table's own valuation tests every equation at once. Any
model of the table absorbs its substitution, so passing this test is
entailment, not just the discovery of a common model. -/
theorem entails_iff (table : TypeSubst) (normal : table.Normal) (candidate : Bindings) :
    entails table candidate = true ↔
      ∀ valuation, TypeSubstSatisfied valuation table → TypeBindingSatisfied valuation candidate := by
  constructor
  · intro accepted valuation model
    have equal : table.apply (bindingLeftPacket candidate) = table.apply (bindingRightPacket candidate) :=
      of_decide_eq_true accepted
    apply (bindingPacket_equation_iff valuation candidate).mp
    rw [← model.absorbs (bindingLeftPacket candidate), ← model.absorbs (bindingRightPacket candidate), equal]
  · intro valid
    let principal := presentedValuation table
    have model := valid principal (normal_presentedValuation_satisfied normal)
    apply decide_eq_true
    simpa only [principal, applyTypeValuation_presented_eq_apply] using (bindingPacket_equation_iff principal candidate).mpr model

def sameSupport (left right : List String) : Bool :=
  left.all right.contains && right.all left.contains

theorem sameSupport_iff (left right : List String) :
    sameSupport left right = true ↔ ∀ name, name ∈ left ↔ name ∈ right := by
  simp only [sameSupport, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun both name => ⟨both.1 name, both.2 name⟩, fun both => ⟨fun name => (both name).mp, fun name => (both name).mpr⟩⟩

structure Solved (record : Bindings) where
  table : TypeSubst
  certified : ReadoutCertificate record table

private theorem empty_models (valuation : String → Atom) :
    TypeSubstSatisfied valuation (Value.eraseEnvironment Frame.empty.environment) := by
  simp [Frame.empty, Value.eraseEnvironment, TypeSubstSatisfied]

def solveRecord (record : Bindings) (allowance : Nat) : Option (Solved record) := do
  let left := Value.ofAtom (bindingLeftPacket record)
  let right := Value.ofAtom (bindingRightPacket record)
  let accepted ← (solve .preserve allowance Frame.empty.environment left right).attach
  let derivation := solve_sound .preserve allowance accepted.property
  let normal := Frame.empty.certified.normal
  return ⟨Value.eraseEnvironment accepted.val,
    ReadoutCertificate.of_normal_theory (derivation.output_normal normal) (fun valuation => by
      rw [derivation.solutions normal valuation]
      simp only [left, right, Value.erase_ofAtom, bindingPacket_equation_iff, empty_models, true_and])⟩

theorem solveRecord_eventually {record : Bindings}
    (modelled : ∃ valuation, TypeBindingSatisfied valuation record) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted, solveRecord record allowance = some accepted := by
  obtain ⟨valuation, model⟩ := modelled
  let left := Value.ofAtom (bindingLeftPacket record)
  let right := Value.ofAtom (bindingRightPacket record)
  have equation : applyTypeValuation valuation left.erase = applyTypeValuation valuation right.erase := by
    simpa only [left, right, Value.erase_ofAtom] using (bindingPacket_equation_iff valuation record).mpr model
  obtain ⟨_, principal, _, _⟩ := AppliedTypePresentationMatchRel.exists_of_satisfied
    Frame.empty.certified.normal (empty_models valuation) left.erase right.erase equation
  obtain ⟨out, derivation, _⟩ := Value.UnifyRel.lift (policy := .preserve)
    (environment := Frame.empty.environment) (left := left) (right := right) principal
  obtain ⟨lower, computed⟩ := solve_eventually .preserve derivation
  refine ⟨lower, fun allowance enough => ?_⟩
  unfold solveRecord
  dsimp only
  rw [Option.attach_eq_some _ ⟨out, computed allowance enough⟩]
  exact ⟨_, rfl⟩

theorem table_record (valuation : String → Atom) (table : TypeSubst) :
    TypeBindingSatisfied valuation ⟨table, []⟩ ↔ TypeSubstSatisfied valuation table := by
  simp [TypeBindingSatisfied, TypeSubstSatisfied]

structure Checked (table : TypeSubst) (expected : List String) (record : Bindings) : Prop where
  certified : ReadoutCertificate record table
  support : ∀ name, name ∈ specBindingVars record ↔ name ∈ expected

def checkAgainst (table : TypeSubst) (normal : table.Normal) (expected : List String)
    (record : Bindings) (allowance : Nat) : Option (PLift (Checked table expected record)) := do
  if support : sameSupport (specBindingVars record) expected = true then
    if forward : entails table record = true then
      let after ← solveRecord record allowance
      if backward : entails after.table ⟨table, []⟩ = true then
        some ⟨⟨ReadoutCertificate.of_normal_theory normal (fun valuation =>
          ⟨fun old => (entails_iff table normal record).mp forward valuation old,
            fun new => (table_record valuation table).mp
              ((entails_iff after.table after.certified.normal ⟨table, []⟩).mp backward valuation
                ((after.certified.theory valuation).mpr new))⟩),
            (sameSupport_iff ..).mp support⟩⟩
      else none
    else none
  else none

/-- Every equivalent finite record is eventually checked. No choice of
normal representatives of two syntactically different tables is needed. -/
theorem checkAgainst_eventually (table : TypeSubst) (normal : table.Normal) (expected : List String)
    (record : Bindings) (same : Checked table expected record) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted, checkAgainst table normal expected record allowance = some accepted := by
  have support := (sameSupport_iff _ _).mpr same.support
  have forward := (entails_iff table normal record).mpr fun valuation model => (same.certified.theory valuation).mp model
  obtain ⟨lower, computed⟩ := solveRecord_eventually same.certified.satisfiable
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨after, ready⟩ := computed allowance enough
  have back := (entails_iff _ after.certified.normal ⟨table, []⟩).mpr fun valuation model =>
    (table_record valuation table).mpr ((same.certified.theory valuation).mpr ((after.certified.theory valuation).mp model))
  refine ⟨⟨same⟩, ?_⟩
  simp only [checkAgainst, dif_pos support, dif_pos forward, ready, Bind.bind, Option.bind, dif_pos back]

def select (known : Frame) (record : Bindings) (allowance : Nat) :
    Option {out : Frame // out.bindings = record ∧ Agrees known out} :=
  (checkAgainst (Value.eraseEnvironment known.environment) known.certified.normal
    (specBindingVars known.bindings) record allowance).map fun accepted =>
    ⟨⟨record, known.environment, accepted.down.certified⟩, rfl, rfl,
      ⟨fun valuation => ((known.certified.theory valuation).symm).trans (accepted.down.certified.theory valuation),
        fun name => (accepted.down.support name).symm⟩⟩

theorem select_eventually (known : Frame) (record : Bindings) (same : BindingSourceAgreement known.bindings record) :
    ∃ lower, ∀ allowance, lower ≤ allowance →
      ∃ accepted, select known record allowance = some accepted := by
  obtain ⟨lower, ready⟩ := checkAgainst_eventually _ known.certified.normal (specBindingVars known.bindings) record
    ⟨ReadoutCertificate.of_normal_theory known.certified.normal (fun model =>
      (known.certified.theory model).trans (same.solutions model)), fun name => (same.support name).symm⟩
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨accepted, covered⟩ := ready allowance enough
  simp only [select, covered, Option.map_some]
  exact ⟨_, rfl⟩

/-- The record of a successful conjunction may vary; the actual
annotated solver and the packet already fix its theory and support. -/
structure Conjunction (policy : RebuildPolicy) (before : Frame) (extra : Bindings) (left right : Value)
    (record : Bindings) where
  reached : Frame
  exactRecord : reached.bindings = record
  merged : LogicalMergeRel extra before.bindings reached.bindings
  annotated : Value.UnifyRel policy before.environment left right reached.environment

def PacketTheory (left right : Value) (extra : Bindings) : Prop :=
  ∀ valuation, applyTypeValuation valuation left.erase = applyTypeValuation valuation right.erase ↔
    TypeBindingSatisfied valuation extra

def conjoin (policy : RebuildPolicy) (before : Frame) (extra : Bindings) (left right : Value)
    (packet : PacketTheory left right extra) (record : Bindings) (allowance : Nat) :
    Option (Conjunction policy before extra left right record) := do
  let solved ← (solve policy allowance before.environment left right).attach
  let annotated := solve_sound policy allowance solved.property
  let checked ← checkAgainst (Value.eraseEnvironment solved.val) (annotated.output_normal before.certified.normal)
    (specBindingVars extra ++ specBindingVars before.bindings) record allowance
  let reached : Frame := ⟨record, solved.val, checked.down.certified⟩
  have merged : LogicalMergeRel extra before.bindings reached.bindings := by
    refine ⟨⟨?_, ?_⟩, reached.certified.satisfiable⟩
    · intro model
      rw [← reached.certified.theory model, annotated.solutions before.certified.normal model,
        before.certified.theory model, packet model, bindingSatisfied_append_iff, and_comm]
    · intro name
      exact (checked.down.support name).trans ((List.mem_append).trans (mem_specBindingVars_append ..).symm)
  return ⟨reached, rfl, merged, annotated⟩

theorem conjoin_eventually (policy : RebuildPolicy) (before : Frame) (extra : Bindings) (left right : Value)
    (packet : PacketTheory left right extra) (after : Frame)
    (merged : LogicalMergeRel extra before.bindings after.bindings)
    (annotated : Value.UnifyRel policy before.environment left right after.environment) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted,
      conjoin policy before extra left right packet after.bindings allowance = some accepted ∧ accepted.reached = after := by
  have supported : ∀ name, name ∈ specBindingVars after.bindings ↔
      name ∈ specBindingVars extra ++ specBindingVars before.bindings := by
    intro name
    exact (merged.support name).trans List.mem_append.symm
  obtain ⟨solverFuel, ran⟩ := solve_eventually policy annotated
  obtain ⟨checkerFuel, checked⟩ := checkAgainst_eventually _ after.certified.normal _ after.bindings
    ⟨after.certified, supported⟩
  refine ⟨max solverFuel checkerFuel, fun allowance enough => ?_⟩
  obtain ⟨sealed, proved⟩ := checked allowance ((Nat.le_max_right ..).trans enough)
  unfold conjoin
  rw [Option.attach_eq_some _ ⟨after.environment, ran allowance ((Nat.le_max_left ..).trans enough)⟩]
  dsimp only [Bind.bind, Option.bind]
  rw [proved]
  exact ⟨_, rfl, by cases after; rfl⟩

end Mettapedia.Languages.MeTTa.HE.CheckedRawRecord
