module

public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsPeTTaLookup
import all Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsPeTTaLookup
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledReports
import all Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.Specialize
import all Mettapedia.Machines.TIsa.Derivation.Conditions.Specialize
public import Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterCode
import all Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterCode
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
import all Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public import Mettapedia.Machines.Specialization.InterleavedDriving
import all Mettapedia.Machines.Specialization.InterleavedDriving
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Multiset.Defs
/-!
# Specializing PeTTa's real equation-lookup rule

After argument evaluation of `(f)`, the evaluator asks which equations apply. This example drives
that question against the known definition `(= (f) done)`, using the rules produced by PeTTa's
existing presentation and compiler. Rule selection, publication and later calls still run on the
conditions machine. `petta-equation-head` is deliberately left as an ordinary question.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSpecialization

open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (labelCode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)
open RuleSyntax.Presentation.Schematic (Tm)
open NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store Outcome publish)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Rows (Bindings matcher answers)
open Mettapedia.Machines.Specialization.Driving (Interleaved)
open MachineReports.Enumerations.PeTTaLookup (storeAt stores program call lookup selected entered answered
  collected returned done asksApplication)
open MachineReports.Enumerations.PeTTaRows (enumeration)
open Mettapedia.GSLT.Compilation.Uniform.RowReadback (readPattern readPattern_encode)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (reports completed)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand observe)
open Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
open EvaluationObservations (pettaView pettaEmit)
open PeTTaCompiledReports (readReturned)

abbrev Rule := RuleWithCondition Nat Tm

/-- The premises and computed conditions preceding the actual application's question. -/
def prelude (ρ : Rule) : List (Goal Nat Tm) :=
  (goals ρ).takeWhile fun
    | .condition c => c.name != labelCode "petta-application"
    | _ => true

/-- Bindings exposed by this finite prelude in the known configuration. The compile-time
observation is just enough to prepare a question; it does not publish the lookup or its result. -/
def knownMatches (rules : List Rule) (store : Store Expr) : List (Rule × PointedMatch Expr Bindings) :=
  (rules.filter asksApplication).flatMap fun ρ =>
    (solve matcher (answers enumeration) store (prelude ρ) (PointedMatch.start matcher)).map
      fun m => (ρ, m)

def knownEntries (rules : List Rule) (store : Store Expr) : List (Rule × Bindings) :=
  (knownMatches rules store).map fun (ρ, m) => (ρ, m.base.bindings)

def plan (rules : List Rule) : SpecializedAsks matcher (answers enumeration) :=
  SpecializedAsks.compile matcher (answers enumeration)
    (fun key => key.condition.name == labelCode "petta-application")
    (knownEntries rules (storeAt 1 lookup))

/-- Use the original executable compiler. The fallback on the error branch is not used:
`EvalOnTheStep.evaluator_compiles` proves this presentation compiles. -/
def checkCompiled (test : List Rule → Bool) : Bool :=
  match QueryRulesOnTheStep.compile EvalOnTheStep.inputs ConfigurationLanguageDef.language with
  | .ok rules => test (rules.map PeTTaLiveOnTheStep.scopeRule)
  | .error _ => false

theorem checkCompiled_eq (test : List Rule → Bool) :
    checkCompiled test = test PeTTaLiveOnTheStep.rules := by
  simp only [checkCompiled, EvalOnTheStep.compiledRules_compiled, PeTTaLiveOnTheStep.rules]

/-- The specialized lookup uses its compiled question once. The single engine dispatch subsumes
three primitive transitions (ask, extend and resume). The original firing allowance is respected. -/
def lookupCheck (rules : List Rule) : Bool :=
  let result := Interleaved.run (core matcher (answers enumeration) rules) ((plan rules).prepare rules)
    256 (.run 1 (storeAt 1 lookup))
  result.target.outcome? == some (.exhausted (storeAt 2 selected)) &&
    result.compiled == 1 && result.ordinary + result.compiled + 2 == result.used

theorem compiled_lookup_dispatches : checkCompiled lookupCheck = true := by
  decide +kernel

theorem actual_lookup_dispatches : lookupCheck PeTTaLiveOnTheStep.rules = true := by
  rw [← checkCompiled_eq lookupCheck]
  exact compiled_lookup_dispatches

/-- Negative control: declaring the application successful without passing its learned binding
does not fill the output of this rule. In particular, the matched source atom cannot be replaced
by a term with the application output missing. -/
def dropsOutputBinding (rules : List Rule) : Bool :=
  let known := knownEntries rules (storeAt 1 lookup)
  !known.isEmpty && known.all fun (ρ, bindings) =>
    (ρ.rule.body.produce.mapM (matcher.instantiate bindings)).isNone

theorem application_binding_needed : checkCompiled dropsOutputBinding = true := by
  decide +kernel

/-- The same head and argument list in a different theory select a different result. -/
def changedState : Effects.State := NamedSpaces.Store.new
  [.expression [.symbol "=", .expression [.symbol "f"], .symbol "changed"]] []

def changedLookup : Eval.Configuration := { lookup with state := changedState }

def changedSelected : Eval.Configuration :=
  { selected with state := changedState, control := .sequence [.evaluate [] (.symbol "changed")] [] }

def changedCheck (rules : List Rule) : Bool :=
  let result := Interleaved.run (core matcher (answers enumeration) rules) ((plan rules).prepare rules)
    256 (.run 1 (storeAt 1 changedLookup))
  result.compiled == 0 && result.target.outcome? == some (.exhausted (storeAt 2 changedSelected))

theorem changed_definition_uses_ordinary_lookup : checkCompiled changedCheck = true := by
  decide +kernel

/-- Exact source budget, endpoint and debit at each pause, including pauses inside the uncompiled
premises or before a compiled question that does not yet fit the available budget. -/
theorem lookup_every_source_boundary (rules : List Rule) (budget : Nat) :
    let machine := core matcher (answers enumeration) rules
    let before : Config Nat Tm Expr Bindings := .run 1 (storeAt 1 lookup)
    let specialized := Interleaved.run machine ((plan rules).prepare rules) budget before
    machine.runSlice budget before = (specialized.target, specialized.used) :=
  (Interleaved.run _ _ budget _).exactSlice

/-- Use the static application block, then run the determinate suffix on a register. The original
take is retained and the register's make is the real evaluator configuration. -/
def registerCheck (rules : List Rule) : Bool :=
  let store := storeAt 1 lookup
  match knownMatches rules store with
  | [(ρ, m)] =>
    let start : Config Nat Tm Expr Bindings :=
      .solve 1 store ((goals ρ).drop (prelude ρ).length) m .fire .quiescent
    match (plan rules).prepare rules false start with
    | none => false
    | some segment =>
      match segment.target with
      | .solve _ store rest next _ _ =>
        match RegisterCode.compile rest with
        | none => false
        | some code =>
          match RegisterCode.execute matcher (answers enumeration) store code next with
          | .one output => output.base.taken == [1] && publish store output.base == storeAt 2 selected
          | _ => false
      | _ => false
  | _ => false

theorem lookup_register_retains_take_and_make : checkCompiled registerCheck = true := by
  decide +kernel

/-- When a condition produces two occurrences of the same row, the register code gives back
the already-computed alternatives. Their first publication would be equal, but the counts differ. -/
def duplicateCheck (rules : List Rule) : Bool :=
  let store := storeAt 1 lookup
  match knownMatches rules store with
  | [(ρ, m)] =>
    match RegisterCode.compile ((goals ρ).drop (prelude ρ).length) with
    | none => false
    | some code =>
      let double := answers fun c θ => enumeration c θ ++ enumeration c θ
      let result := RegisterCode.execute matcher double store code m
      match result with
      | .choice _ _ [_, _] _ =>
        let resumed := result.enter 1 store .fire .quiescent
        (resumed.pending matcher double rules).map (fun next => publish store next.base) ==
          [storeAt 2 selected, storeAt 2 selected]
      | _ => false
  | _ => false

theorem duplicate_equal_rows_require_search : checkCompiled duplicateCheck = true := by
  decide +kernel

def observedTransition (before after : Store Expr) : List Atom := pettaEmit (readReturned before) (readReturned after)

def observedPublication (event : FiringSchedule.Publication Expr) : List Atom :=
  observedTransition event.before event.after

def fullLookup (rules : List Rule) : FiringSchedule.Packet Nat Tm Expr Bindings :=
  FiringSchedule.follow (FiringCursor.compiled matcher (answers enumeration) rules (plan rules))
    512 (fun _ => true) (List.replicate 6 .publish ++ [.pass]) (.run 6 (storeAt 0 call))

def transitions (packet : FiringSchedule.Packet Nat Tm Expr Bindings) : List (Store Expr × Store Expr) :=
  packet.effects.map fun e => (e.before, e.after)

theorem full_lookup_check : checkCompiled (fun rules =>
    let packet := fullLookup rules
    packet.rest.outcome? == some (.quiescent (storeAt 6 returned)) &&
      transitions packet == stores.zip (stores.drop 1)) = true := by
  decide +kernel

theorem readReturned_storeAt (i : Nat) (config : Eval.Configuration) (state : config.state = program) :
    readReturned (storeAt i config) = pettaView config := by
  have vacant : NamedSpaces.Store.EmptyTail config.state [] := by
    rw [state]
    exact NamedSpaces.Store.new_emptyTail _ _
  have covers : ∀ n, n ∉ ([] : List String) → config.state.cells n = none := by
    intro n _
    rw [state]
    rfl
  simp only [readReturned, storeAt, PeTTaLiveOnTheStep.configurationCode, readPattern_encode]
  change (ConfigurationEncoding.decode (ConfigurationEncoding.encode config [])).bind pettaView = _
  rw [ConfigurationEncoding.decode_encode config [] vacant covers]
  rfl

theorem expected_effects : (stores.zip (stores.drop 1)).map (fun p => observedTransition p.1 p.2) =
    [[], [], [], [], [], [done]] := by
  change [observedTransition (storeAt 0 call) (storeAt 1 lookup),
    observedTransition (storeAt 1 lookup) (storeAt 2 selected),
    observedTransition (storeAt 2 selected) (storeAt 3 entered),
    observedTransition (storeAt 3 entered) (storeAt 4 answered),
    observedTransition (storeAt 4 answered) (storeAt 5 collected),
    observedTransition (storeAt 5 collected) (storeAt 6 returned)] = _
  simp only [observedTransition, readReturned_storeAt 0 call rfl, readReturned_storeAt 1 lookup rfl,
    readReturned_storeAt 2 selected rfl, readReturned_storeAt 3 entered rfl,
    readReturned_storeAt 4 answered rfl, readReturned_storeAt 5 collected rfl,
    readReturned_storeAt 6 returned rfl]
  rfl

/-- Six firings and the final quiescence check. This is the timed trace of `lookup_evaluates`,
using the dialect's decoder instead of recognizing a particular example's encoding. -/
theorem lookup_timed_trace :
    (fullLookup PeTTaLiveOnTheStep.rules).report? observedPublication .timed =
      some [[], [], [], [], [], [done]] := by
  have checked := full_lookup_check
  rw [checkCompiled_eq] at checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  have asPairs : (fullLookup PeTTaLiveOnTheStep.rules).effects.map observedPublication =
      (transitions (fullLookup PeTTaLiveOnTheStep.rules)).map (fun p => observedTransition p.1 p.2) := by
    simp only [transitions, List.map_map, Function.comp_def]
    rfl
  simp only [FiringSchedule.Packet.report?, checked.1,
    Mettapedia.GSLT.Contracts.OccurrenceObservers.observe, asPairs, checked.2, expected_effects]
  rfl

/-! ## Hand back the entered continuation before the caller's report -/

def lookupPrefix (rules : List Rule) : FiringSchedule.Packet Nat Tm Expr Bindings :=
  FiringSchedule.follow (FiringCursor.compiled matcher (answers enumeration) rules (plan rules))
    512 (fun _ => true) [.publish, .publish] (.run 6 (storeAt 0 call))

def lookupSuffix (rules : List Rule) (state : Config Nat Tm Expr Bindings) :
    FiringSchedule.Packet Nat Tm Expr Bindings :=
  FiringSchedule.follow (FiringCursor.ordinary matcher (answers enumeration) rules)
    512 (fun _ => true) (List.replicate 4 .publish) state

/-- Run the application using its static condition block, then finish with ordinary code from
the published continuation. Earlier publications are history, not re-executed instructions. -/
def lookupHandback (rules : List Rule) : FiringSchedule.Packet Nat Tm Expr Bindings :=
  let first := lookupPrefix rules
  let last := lookupSuffix rules first.rest
  { last with effects := first.effects ++ last.effects, used := first.used + last.used }

def lookupUninterrupted (rules : List Rule) : FiringSchedule.Packet Nat Tm Expr Bindings :=
  FiringSchedule.follow (FiringCursor.compiled matcher (answers enumeration) rules (plan rules))
    512 (fun _ => true) ([.publish, .publish] ++ List.replicate 4 .publish) (.run 6 (storeAt 0 call))

private def position? : Config Nat Tm Expr Bindings → Option (Nat × Store Expr)
  | .run allowance store => some (allowance, store)
  | _ => none

private theorem position?_eq {state : Config Nat Tm Expr Bindings} {allowance : Nat} {store : Store Expr}
    (found : position? state = some (allowance, store)) : state = .run allowance store := by
  cases state <;> simp_all [position?]

private theorem handback_checked : checkCompiled (fun rules =>
    let entered := lookupPrefix rules
    let finished := lookupHandback rules
    (position? entered.rest == some (4, storeAt 2 selected) && entered.todo.isEmpty) &&
    (position? finished.rest == some (0, storeAt 6 returned) && finished.todo.isEmpty) &&
    transitions finished == stores.zip (stores.drop 1)) = true := by
  decide +kernel

theorem handback_boundaries :
    let entered := lookupPrefix PeTTaLiveOnTheStep.rules
    let finished := lookupHandback PeTTaLiveOnTheStep.rules
    (entered.rest = .run 4 (storeAt 2 selected) ∧ entered.todo = []) ∧
    (finished.rest = .run 0 (storeAt 6 returned) ∧ finished.todo = []) ∧
    transitions finished = stores.zip (stores.drop 1) := by
  have checked := handback_checked
  rw [checkCompiled_eq] at checked
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at checked
  exact ⟨⟨position?_eq checked.1.1.1, checked.1.1.2⟩,
    ⟨position?_eq checked.1.2.1, checked.1.2.2⟩, checked.2⟩

/-- Keeping the residual versus putting it back on ordinary code is unobservable, including
the emitted history, remaining selection instructions and original machine budget. -/
theorem handback_exact : lookupHandback PeTTaLiveOnTheStep.rules = lookupUninterrupted PeTTaLiveOnTheStep.rules := by
  let rules := PeTTaLiveOnTheStep.rules
  have stopped := handback_boundaries.1.1
  have consumed := handback_boundaries.1.2
  unfold lookupPrefix at stopped consumed
  rw [FiringCursor.compiled_eq] at stopped consumed
  have append := FiringSequence.append_after_search (FiringCursor.ordinary matcher (answers enumeration) rules)
    512 (fun _ => true) [.publish, .publish] (List.replicate 4 .publish)
    (.run 6 (storeAt 0 call)) 4 (storeAt 2 selected) stopped consumed
  unfold lookupHandback lookupUninterrupted lookupPrefix lookupSuffix
  rw [FiringCursor.compiled_eq]
  dsimp only
  rw [stopped]
  exact append.symm

theorem handback_all_demands (demand : Demand) :
    FiringSequence.report? (lookupHandback PeTTaLiveOnTheStep.rules) readReturned Option.isSome pettaEmit demand =
      some (observe demand ([[], [], [], [], [], [done]] : List (List Atom))) := by
  obtain ⟨_, ⟨rest, consumed⟩, traced⟩ := handback_boundaries
  refine (FiringSequence.report?_exact ..).mpr ⟨0, storeAt 6 returned, rest, consumed, ?_, ?_⟩
  · rw [readReturned_storeAt 6 returned rfl]
    rfl
  · have same : (lookupHandback PeTTaLiveOnTheStep.rules).effects.map observedPublication =
        (transitions (lookupHandback PeTTaLiveOnTheStep.rules)).map (fun p => observedTransition p.1 p.2) := by
      simp only [transitions, List.map_map, Function.comp_def]
      rfl
    change observe demand ((lookupHandback PeTTaLiveOnTheStep.rules).effects.map observedPublication) = _
    rw [same, traced, expected_effects]

/-- The checked handback run supplies an actual PeTTa source report, at any caller demand. -/
theorem handback_source_reports (demand : Demand) :
    reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit call) demand
      (observe demand ([[], [], [], [], [], [done]] : List (List Atom))) := by
  refine (PeTTaCompiledReports.compiled_reports_iff (plan PeTTaLiveOnTheStep.rules) call []
    (NamedSpaces.Store.new_emptyTail _ _) (fun _ _ => rfl) demand _).mpr ?_
  refine ⟨6, 512, [.publish, .publish] ++ List.replicate 4 .publish, ?_⟩
  change FiringSequence.report? (lookupUninterrupted PeTTaLiveOnTheStep.rules) readReturned Option.isSome pettaEmit demand = _
  rw [← handback_exact]
  exact handback_all_demands demand

/-- Passing the only initial firing reaches a drained cursor, but did not evaluate `(f)`.
Quiescence-only reporting would invent a completed absence. -/
def skippedOnly (rules : List Rule) : FiringSchedule.Packet Nat Tm Expr Bindings :=
  FiringSchedule.follow (FiringCursor.compiled matcher (answers enumeration) rules (plan rules))
    512 (fun _ => true) [.pass, .pass] (.run 6 (storeAt 0 call))

private theorem skipped_checked : checkCompiled (fun rules =>
    let skipped := skippedOnly rules
    let raw : Option Bool := skipped.report? observedPublication .absence
    decide (raw = some true) &&
      (FiringSequence.report? skipped readReturned Option.isSome pettaEmit .absence).isNone) = true := by
  decide +kernel

theorem skipping_is_not_source_absence :
    (skippedOnly PeTTaLiveOnTheStep.rules).report? observedPublication .absence = some true ∧
    FiringSequence.report? (skippedOnly PeTTaLiveOnTheStep.rules) readReturned Option.isSome pettaEmit .absence = none := by
  have checked := skipped_checked
  rw [checkCompiled_eq] at checked
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at checked
  exact ⟨checked.1, checked.2⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSpecialization
