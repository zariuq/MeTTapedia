module

public import Mettapedia.GSLT.Compilation.EvaluationPremiseMachine
public import Mettapedia.Tools.Formats.GSLT.TermGraph
public import Mettapedia.Tools.Formats.GSLT.CallScheduleJournal

/-! # Root evaluation journal format

A report carries a term, a sequence of demands and publications, and the replies at the root.
Term and proof nodes share the same graph with earlier references. Constructor and proof ordinals
are decoded using the authored presentation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Tools.Formats.GSLT
open Lean (Json)

mutual
/-- The proof part of a first-order root reply, in the native wire's shape. -/
def key : Witness → Option Pattern
  | .rule ordinal _ premises => (keys premises).map (.apply s!"PcProof{ordinal}")
  | .premiseStep proof .. => key proof
  | .base _ | .forAll _ => none

def keys : List Witness → Option (List Pattern)
  | [] => some []
  | proof :: rest => (key proof).bind fun first => (keys rest).map (first :: ·)
end

abbrev WireAnswer := Pattern × Pattern

def observeAnswer (answer : Witness × Pattern) : Option WireAnswer := (key answer.1).map (answer.2, ·)

inductive JournalEntry where
  | demand (subject : Pattern)
  | publish (subject : Pattern) (reply : WireAnswer)

structure Journal where
  subject : Pattern
  entries : List JournalEntry
  replies : List WireAnswer
  closed : Bool

inductive Node where
  | term (value : Pattern)
  | proof (value : Pattern)

def asTerm : Node → Except String Pattern
  | .term value => pure value
  | .proof _ => throw "expected an object term in the journal"

def asProof : Node → Except String Pattern
  | .proof value => pure value
  | .term _ => throw "expected a proof key in the journal"

def readLabel (constructors : Array GrammarRule) (rules : Array (Option EvaluationPremiseMachine.Clause))
    (label : String) (children : List Node) : Except String Node := do
  if let some index := TermGraph.taggedOrdinal "PcCtor" label then
    let some row := constructors[index]? | throw s!"unknown constructor {label}"
    unless row.params.length == children.length do throw s!"wrong arity for {row.label}"
    return .term (.apply row.label (← children.mapM asTerm))
  if let some index := TermGraph.taggedOrdinal "PcProof" label then
    let some clause := rules[index]?.join
      | throw s!"unknown rule key {label}"
    unless clause.requests.length == children.length do throw s!"wrong premise count for {clause.rule.name}"
    return .proof (.apply label (← children.mapM asProof))
  throw s!"label {label} is outside the first-order root journal"

def readAnswer (read : Json → Except String Node) (value proof : Json) : Except String WireAnswer := do
  return (← asTerm (← read value), ← asProof (← read proof))

/-- Read the native root journal in its ordinary constructor fragment.
Shared node identities are resolved once, in allocation order. -/
def readReport (language : LanguageDef.Source) (packet : Json) : Except String (Nat × Journal) := do
  let [status,work,subject,events,answers,dag] := (← packet.getArr?).toList | throw "expected a root-journal report"
  let spent ← work.getNat?
  let closed ← match ← status.getStr? with
    | "table-closed" => pure true
    | "pending" => pure false
    | _ => throw "unrecognized root-journal status"
  let reader : TermGraph.Reader Node :=
    ⟨readLabel language.terms.toArray (EvaluationPremiseMachine.table language).toArray,
      fun _ => throw "bound reference is outside the first-order root journal"⟩
  let nodes ← TermGraph.readNodes reader (← dag.getArr?)
  let read := TermGraph.readRef reader nodes
  let root ← asTerm (← read subject)
  let entries ← (← events.getArr?).toList.mapM fun row => do
    match (← row.getArr?).toList with
    | [request] => return .demand (← asTerm (← read request))
    | [request,value,proof] =>
      return .publish (← asTerm (← read request)) (← readAnswer read value proof)
    | _ => throw "invalid root-journal event"
  let replies ← (← answers.getArr?).toList.mapM fun row => do
    let [value,proof] := (← row.getArr?).toList | throw "invalid root reply"
    readAnswer read value proof
  return (spent, ⟨root, entries, replies, closed⟩)

def readWire (language : LanguageDef.Source) (packet : Json) : Except String Journal :=
  (readReport language packet).map Prod.snd

def readIdentity (identity : Json) : Except String (Nat × Option Nat) := do
  match (← identity.getArr?).toList with
  | [handle] => return (← handle.getNat?, none)
  | [handle,id] => return (← handle.getNat?, some (← id.getNat?))
  | _ => throw "root journal entry has the wrong identity shape"

structure ActivationReport where
  work : Nat
  journal : Journal
  events : List PrivateCalls.Schedule.Event
  identities : List (Nat × Option Nat)

def readActivationReport (language : LanguageDef.Source) (wire : Json) : Except String ActivationReport := do
  let [indexed,rawEvents] := (← wire.getArr?).toList | throw "expected a root activation journal"
  let [report,attachments] := (← indexed.getArr?).toList | throw "expected a root journal and its identities"
  let (work,journal) ← readReport language report
  let events ← PrivateCalls.Schedule.readEvents rawEvents
  let identities ← (← attachments.getArr?).toList.mapM readIdentity
  return ⟨work,journal,events,identities⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root
