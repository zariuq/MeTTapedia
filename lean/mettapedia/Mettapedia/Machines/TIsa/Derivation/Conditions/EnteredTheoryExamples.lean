module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory
public import Mettapedia.Machines.TIsa.Derivation.Conditions.CapturedAskCompilation

/-!
A read of a head can depend on an equation and a type assignment as well as on the
definition itself. Here a compiled call can wait for permission across a live edit.
The waiting call keeps its read view; a new call sees the newly admitted answer.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory.Examples

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.GSLT.Core.PolicyFamily.ContextClosure (family)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Tabulation)
open VersionedValidation FiringSchedule

abbrev Key := Fin 5

def theory (definition : List Nat) : Key → List Nat
  | 0 => []             -- Equational aliases to the warm head
  | 1 => definition     -- Cold head, possibly absent
  | 2 => [33]           -- Warm head
  | 3 => [11, 22, 33]   -- Selected compatibility class
  | 4 => [99]           -- Unrelated head

def history (definition : List Nat) (changed : Key) (value : List Nat) : History 1 Key (List Nat) :=
  fun current => if current.val = 0 then theory definition else Function.update (theory definition) changed value

inductive Term where
  | literal (value : Nat)
  | result
  deriving DecidableEq

abbrev Binding := Option Nat

def matcher : Matcher Term Nat Binding where
  empty := none
  extend binding term value := match term, binding with
    | .literal expected, _ => if value = expected then some binding else none
    | .result, none => some (some value)
    | .result, some old => if value = old then some (some old) else none
  instantiate binding term := match term with
    | .literal value => some value
    | .result => binding

def table : Tabulation Nat Term := ⟨fun _ _ value => value⟩

def lookup : Condition Nat Term := ⟨.result, 7, []⟩

def rule : RuleWithCondition Nat Term :=
  ⟨⟨PUnit.unit, ⟨[.literal 0], [], [], [], [.result]⟩, []⟩, [lookup]⟩

def query : Query Nat Term Binding Nat Key (List Nat) := fun _ =>
  .read 0 fun aliases => .read (if aliases.contains 2 then 2 else 1) fun definitions =>
    if definitions.isEmpty then .pure []
    else .read 3 fun types => .pure (definitions.filter types.contains)

def opening : Cut 1 := 0
def edited : Cut 1 := 1

def compileCalls (store : History 1 Key (List Nat)) (static : AskKey Nat Term Binding → Bool) :=
  StampedAsks.compileKnown matcher table query store id (countingVersion store id) opening static
    [(rule, none), (rule, none)]

def world (definition : List Nat) (key : Key) (value : List Nat) : World 1 Nat Term Nat Binding Key (List Nat) Key :=
  let store := history definition key value
  let version := countingVersion store id
  ⟨matcher, table, [rule], query, store, id, version, countingVersion_isVersioning, opening,
    (compileCalls store (fun _ => true)).cache,
    fun cut publication => decide (cut.val ≠ 0) && (publication.taken == [0])⟩

theorem repeated_static_question_has_one_read_trace :
    let compilation := compileCalls (history [11, 11] 4 [100]) (fun _ => true)
    compilation.queryReads = 3 ∧ compilation.cache.entries.length = 1 ∧
      (compilation.cache.entries.flatMap fun entry => entry.1.residual.reads.map Prod.snd) = [[11, 11]] := by
  decide +kernel

theorem dynamic_question_is_not_read_at_preparation :
    let compilation := compileCalls (history [11] 4 [100]) (fun _ => false)
    compilation.queryReads = 0 ∧ compilation.cache.entries.isEmpty = true := by
  decide +kernel

def plansAfter (definition : List Nat) (key : Key) (value : List Nat) : Option (StaticAsk Nat Binding) :=
  (((world definition key value).planAt edited).resolve? lookup none).map Subtype.val

theorem unrelated_edit_reuses_the_actual_binding : plansAfter [11] 4 [100] = some (.hit 0 11 (some 11) []) := by
  decide +kernel

theorem type_edit_invalidates_without_changing_the_definition :
    plansAfter [11] 3 [22] = none ∧ history [11] 3 [22] edited 1 = [11] ∧
    ((world [11] 3 [22]).service edited).list lookup none = [] := by decide +kernel

theorem addition_invalidates_a_negative_definition_read :
    plansAfter [] 1 [11] = none ∧ ((world [] 1 [11]).service edited).list lookup none = [11] := by
  decide +kernel

theorem alias_invalidates_a_negative_head_even_without_a_definition_edit :
    plansAfter [] 0 [2] = none ∧ history [] 0 [2] edited 1 = [] ∧
    ((world [] 0 [2]).service edited).list lookup none = [33] := by decide +kernel

abbrev Call := Entered 1 Nat Term Nat Binding

def start : Config Nat Term Nat Binding := .run 1 ⟨[(0, 0)], 1⟩

def original : Call := begin opening .compiled start [.publish]
def replaced := world [11] 1 [22]
def denied := replaced.advance 32 [] original
def resumed := replaced.advance 32 [.pass] (handback (edit denied edited))
def enteredLater := nextCall (edit denied edited) .compiled (fun _ => start) [.publish]
def fresh := replaced.advance 32 [.pass] enteredLater

def orderedReport (call : Call) : Option (List Nat) :=
  call.packet.report? Publication.made .ordered

theorem denied_publication_waits :
    denied.packet.effects = [] ∧ denied.packet.todo = [.publish] ∧ denied.snapshot = opening := by
  decide +kernel

theorem resumed_read_is_old_but_authority_is_live :
    orderedReport resumed = some [11] ∧ resumed.live = edited ∧ resumed.snapshot = opening := by
  decide +kernel

theorem newly_entered_uses_current_theory :
    orderedReport fresh = some [22] ∧ fresh.live = edited ∧ fresh.snapshot = edited := by
  decide +kernel

/-- Even a call suspended before asking, not just one with a precomputed result,
retains its snapshot when the ordinary suffix is resumed. -/
theorem not_yet_asked_keeps_its_view :
    let waiting := replaced.advance 0 [] original
    orderedReport (replaced.advance 32 [.pass] (handback (edit waiting edited))) = some [11] := by
  decide +kernel

private def atOldView := edit original edited
def pendingPresence (call : Call) : Option Bool := call.packet.report? Publication.made .presence
abbrev active : Scope 1 := .activation
def workload := family (execute replaced) (observation fun d packet => packet.report? Publication.made d) active
private def observeAfter : workload.Policy :=
  ⟨active, (show active ⟶ active from Operation.advance 32 [.pass]).toPath, Observe.result .ordered⟩

private theorem retained_view_changes_the_result :
    orderedReport (replaced.advance 32 [.pass] atOldView) ≠ orderedReport fresh := by decide +kernel

/-- Before a call fires, both presence readouts are `none`. One allowed future resumption
distinguishes the actual old and fresh calls. Retaining that readout alone is unsound. -/
theorem presence_alone_cannot_resume : ¬ workload.SupportsReadout pendingPresence := by
  exact workload.not_supportsReadout_of_policy_collision pendingPresence
    (first := atOldView) (second := enteredLater) rfl observeAfter retained_view_changes_the_result

/-- Equal configuration and live view do not justify replacing the invocation's read view. -/
theorem live_view_and_packet_cannot_resume :
    ¬ workload.SupportsReadout (fun call => (call.live, call.packet)) := by
  exact workload.not_supportsReadout_of_policy_collision _
    (first := atOldView) (second := enteredLater) rfl observeAfter retained_view_changes_the_result

/-- Equal read view and configuration do not confer identical authority to publish. -/
theorem read_view_and_packet_cannot_resume :
    ¬ workload.SupportsReadout (fun call => (call.snapshot, call.packet)) := by
  apply workload.not_supportsReadout_of_policy_collision _ (first := original) (second := atOldView) rfl observeAfter
  exact (show orderedReport (replaced.advance 32 [.pass] original) ≠
    orderedReport (replaced.advance 32 [.pass] atOldView) from by decide +kernel)

private def withoutInput : Call := edit (begin opening .compiled (.run 1 ⟨[], 0⟩) [.publish]) edited

/-- The views also do not determine the remaining computation. In one call the taken
occurrence is present in the entered store; in the other it is absent. -/
theorem views_and_presence_cannot_resume :
    ¬ workload.SupportsReadout (fun call => (call.snapshot, call.live, pendingPresence call)) := by
  apply workload.not_supportsReadout_of_policy_collision _ (first := atOldView) (second := withoutInput) rfl observeAfter
  exact (show orderedReport (replaced.advance 32 [.pass] atOldView) ≠
    orderedReport (replaced.advance 32 [.pass] withoutInput) from by decide +kernel)

end Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory.Examples
