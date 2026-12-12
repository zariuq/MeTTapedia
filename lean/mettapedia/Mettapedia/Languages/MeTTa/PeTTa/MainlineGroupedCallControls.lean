module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedRecursive

public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedRecursive
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedRecursive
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
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Controls for grouped PeTTa call occurrences

Two declarations can admit the same value without duplicating its body.
Two distinct producer occurrences of that value still run two bodies,
including when the producer is itself a grouped typed call.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedCallControls

open MainlineTypeQueryGSLT
open MainlineGroupedCalls
open Mettapedia.Logic.ConstraintTypes
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK

abbrev Ops := Operations Nat String String
abbrev Events := Trace (Reached Nat) String String

def one : Term := .number "1"
def two : Term := .number "2"
def three : Term := .number "3"
def bad : Term := .atom "wrong"
def foreignHead : ArrowDeclaration := ⟨7, "foreign", [numberType], numberType⟩
def otherArity : ArrowDeclaration := ⟨6, "f", [numberType, numberType], numberType⟩
def byNumber : ArrowDeclaration := ⟨3, "f", [numberType], numberType⟩
def byKind : ArrowDeclaration := ⟨4, "f", [groundedMetaType], numberType⟩
def producer : ArrowDeclaration := ⟨0, "pick", [], numberType⟩
def snapshot : Snapshot := ⟨0, [producer, byNumber, foreignHead, byKind, otherArity], [], ["pick","f"]⟩

theorem snapshot_has_real_competing_declarations : snapshot.WellFormed ∧
    declarationsAt snapshot "f" 1 = [byNumber, byKind] ∧
    advance snapshot 0 one [byNumber, byKind] = [byNumber, byKind] := by
  decide +kernel

def base : Ops where
  view _ := snapshot
  evaluate world argument := .effect "ordinary-argument" (.answer (argument,world) .done)
  invoke world head _ :=
    if head = "pick" then .effect "producer"
      (.answer (one,world) (.answer (one,world) .done))
    else .effect "body"
      (.answer (two,world) (.answer (.atom "true",world) (.answer (two,world) .done)))

def nested : Ops :=
  { base with evaluate := fun world argument =>
    if argument = .list [.atom "pick"] then run base world "pick" []
    else base.evaluate world argument }

def call : Events := run nested 0 "f" [.list [.atom "pick"]]

theorem two_producer_occurrences_keep_four_body_answers :
    call.answers = [(two,0),(two,0),(two,0),(two,0)] ∧
      call.effects = ["producer", "body", "body"] ∧ call.terminalFault = none := by
  decide +kernel

theorem source_readback_keeps_the_nested_multiset :
    ((sourceRun nested 0 "f" [.list [.atom "pick"]]).answers : Multiset (Reached Nat)) =
      [(two,0),(two,0),(two,0),(two,0)] := by
  rw [source_run_exact]
  exact congrArg (fun word : List (Reached Nat) => (word : Multiset (Reached Nat)))
    two_producer_occurrences_keep_four_body_answers.1

theorem refusing_every_declaration_does_not_run_the_body :
    run nested 0 "f" [bad] = .effect "ordinary-argument" .done := by
  decide +kernel

def numberFirst : ArrowDeclaration := ⟨1,"h",[numberType,atomType],atomType⟩
def boolFirst : ArrowDeclaration := ⟨2,"h",[boolType,numberType],numberType⟩
def expression : Term := .list [.atom "+",one,two]
def mixed : Ops where
  view _ := ⟨0,[numberFirst,boolFirst],[],["h"]⟩
  evaluate world argument := if argument = expression then
      .effect "second-argument" (.answer (three,world) .done)
    else .answer (argument,world) .done
  invoke world _ arguments := .answer (arguments[1]?.getD bad, world) .done

/-- Number excludes the second declaration before the second argument.
Its authored demand still participates in the entry-time delivery mode. -/
theorem later_delivery_does_not_change_after_filtering :
    advance (mixed.view 0) 0 one [numberFirst,boolFirst] = [numberFirst] ∧
    heldAt [numberFirst] 1 = true ∧ heldAt [numberFirst,boolFirst] 1 = false ∧
    (run mixed 0 "h" [one,expression]).answers = [(three,0)] ∧
    (run mixed 0 "h" [one,expression]).effects = ["second-argument"] := by
  decide +kernel

def inputType : Term := .atom "CallInput"
def outputType : Term := .atom "CallOutput"
def delivered : Term := .atom "new-member"
def returned : Term := .atom "new-result"
def liveView (world : Nat) : Snapshot :=
  ⟨world, [⟨1,"live",[inputType],outputType⟩],
    (if 1 ≤ world then [⟨2,delivered,inputType⟩] else []) ++
      (if 2 ≤ world then [⟨3,returned,outputType⟩] else []),
    ["live"]⟩

def live : Ops where
  view := liveView
  evaluate _ _ := .effect "new-input-type" (.answer (delivered,1) .done)
  invoke _ _ _ := .effect "new-result-type" (.answer (returned,2) .done)

theorem guards_use_reached_worlds_not_the_entry_snapshot :
    (run live 0 "live" [expression]).answers = [(returned,2)] ∧
    (run live 0 "live" [expression]).effects = ["new-input-type","new-result-type"] ∧
    (run { live with view := fun _ => liveView 0 } 0 "live" [expression]).answers = [] ∧
    (run { live with view := fun _ => liveView 0 } 0 "live" [expression]).effects = ["new-input-type"] := by
  decide +kernel

namespace Recursive

open MainlineGroupedRecursive (Source BodyReply)

def twiceRow : ArrowDeclaration := ⟨8,"twice",[numberType],numberType⟩

def host : Source Nat String String where
  view _ := { snapshot with
    declarations := snapshot.declarations ++ [twiceRow]
    registeredFunctions := snapshot.registeredFunctions ++ ["twice"] }
  call := fun _ expression => match expression with
    | .list (.atom head :: arguments) =>
        if (head = "pick" ∧ arguments = []) ∨
          ((head = "f" ∨ head = "twice") ∧ arguments.length = 1) then some ⟨head,arguments⟩ else none
    | _ => none
  ordinary world value := .answer (value,world) .done
  enterBody world head _ :=
    if head = "pick" then .effect "typed-argument-producer"
      (.answer (.value one,world) (.answer (.value one,world) .done))
    else if head = "f" then .effect "outer-body"
      (.answer (.expression (.list [.atom "twice",two]),world) .done)
    else .effect "typed-body-call"
      (.answer (.value two,world) (.answer (.value two,world) .done))

def expression : Term := .list [.atom "f", .list [.atom "pick"]]
def evaluated := MainlineGroupedRecursive.evaluate host .incremental 8 0 expression

theorem recursion_in_both_positions_retains_all_occurrences :
    evaluated.answers = [(two,0),(two,0),(two,0),(two,0)] ∧
    evaluated.effects =
      ["typed-argument-producer","outer-body","typed-body-call","outer-body","typed-body-call"] ∧
    evaluated.terminalFault = none := by
  decide +kernel

theorem recursive_prefix_and_incremental_bags_are_the_same :
    ((MainlineGroupedRecursive.evaluate host .wholePrefix 8 0 expression).answers :
      Multiset (Reached Nat)) = [(two,0),(two,0),(two,0),(two,0)] := by
  rw [MainlineGroupedRecursive.recursive_multiset]
  exact congrArg (fun word : List (Reached Nat) => (word : Multiset (Reached Nat)))
    recursion_in_both_positions_retains_all_occurrences.1

theorem unfinished_argument_is_not_a_guard_refusal :
    (MainlineGroupedRecursive.evaluate host .incremental 1 0 expression).terminalFault =
      some (.unfoldingLimit 0 (.list [.atom "pick"])) := by
  decide +kernel

#print axioms recursion_in_both_positions_retains_all_occurrences
#print axioms recursive_prefix_and_incremental_bags_are_the_same
#print axioms unfinished_argument_is_not_a_guard_refusal

end Recursive

namespace OpenResults

open MainlineGroupedVariants

def sharing : Reply := ⟨[.var "x"], .var "x"⟩
def sharingRenamed : Reply := ⟨[.var "fresh"], .var "fresh"⟩
def apart : Reply := ⟨[.var "x"], .var "y"⟩

theorem separate_normalizations_would_hide_a_result_dependency :
    VariantReadout.each (sharing.value :: sharing.arguments) =
      VariantReadout.each (apart.value :: apart.arguments) ∧
    replyKey sharing = replyKey sharingRenamed ∧ replyKey sharing ≠ replyKey apart := by
  decide +kernel

def witnesses : List (Reply × String) :=
  [(sharing,"first"), (apart,"independent"), (sharingRenamed,"renamed")]

def observed : List (Atom × List String) :=
  (outputs witnesses).map fun fibre => (fibre.first.value, fibre.members.map Prod.snd)

theorem grouped_variants_keep_the_first_representative_and_all_witnesses :
    observed = [(.var "x",["first","renamed"]), (.var "y",["independent"])] := by
  decide +kernel

def produced : Trace Unit String String := .effect "producer" (.answer () (.answer () (.fault "raised")))
def grouped : Trace (Atom × List String) String String := perOccurrence produced (fun _ => observed)

theorem equal_open_answer_occurrences_are_not_grouped_across_the_producer :
    grouped.answers = observed ++ observed ∧ grouped.effects = ["producer"] ∧
      grouped.terminalFault = some "raised" := by
  decide +kernel

#print axioms separate_normalizations_would_hide_a_result_dependency
#print axioms grouped_variants_keep_the_first_representative_and_all_witnesses
#print axioms equal_open_answer_occurrences_are_not_grouped_across_the_producer

end OpenResults

#print axioms snapshot_has_real_competing_declarations
#print axioms two_producer_occurrences_keep_four_body_answers
#print axioms source_readback_keeps_the_nested_multiset
#print axioms refusing_every_declaration_does_not_run_the_body
#print axioms later_delivery_does_not_change_after_filtering
#print axioms guards_use_reached_worlds_not_the_entry_snapshot

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedCallControls

end
