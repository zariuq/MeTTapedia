module

public import Mettapedia.Tools.Formats.GSLT.ScopedEvaluationWire

/-! # Megalodon comparison trace format

Decode trace edges and the terms cited by a primitive event. Event ordinals
and definition ranks are claims supplied by the packet.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Megalodon.ComparisonTrace

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Tools.Formats.GSLT
open TermGraph (Table taggedOrdinal)

inductive Event where
  | rewrite (ordinal : Nat) (source target : Pattern)
  | unfold (source : Pattern) (rank : Nat) (target : Pattern)
  | equation (ordinal : Nat) (head value : Pattern)

def readNode (language : LanguageDef.Source) (nodes : Table Pattern) (tag : String) (fields : List Json) :
    Except String (List Json × Option Event) := do
  let read := TermGraph.readRef ScopedEvaluationWire.reader nodes
  let object := fun ref => read ref >>= ScopedEvaluationWire.term language
  match tag,fields with
  | "PcCmpSeq", [first,rest] | "PcCmpSpine", [first,rest] => return ([first,rest],none)
  | "PcCmpRetry", [_,rest] | "PcCmpField", [_,rest] => return ([rest],none)
  | "PcLazyTrace", [first,second,rest] => return ([first,second,rest],none)
  | "PcCmpUnder", [_,body] | "PcBinder", [body] => return ([body],none)
  | "PcHeadFire", [before,after,proof,_,rest] =>
    let .apply label _ ← read proof | throw "bad root witness"
    let some ordinal := taggedOrdinal "PcProof" label | throw "bad rewrite ordinal"
    return ([rest],some (.rewrite ordinal (← object before) (← object after)))
  | "PcDefinitionUse", [_,_,head,order,body,_,rest] =>
    let rankText ← order.getStr?
    let some rank := rankText.toNat? | throw "bad definition rank"
    unless rankText == toString rank do throw "bad definition rank"
    return ([rest],some (.unfold (← object head) rank (← object body)))
  | "PcCmpEta", [_,equation,neutral,value,body] =>
    let some ordinal := taggedOrdinal "PcView" (← equation.getStr?) | throw "bad equation ordinal"
    return ([body],some (.equation ordinal (← object neutral) (← object value)))
  | _,_ => throw s!"unsupported native comparison trace node {tag}"

/-- Follow only trace ports. Term fields can share constructors with the
trace carrier without becoming additional evidence. -/
def read (language : LanguageDef.Source) (nodes : Table Pattern) (root : Json)
    (wireNodes : Array Json) : Except String (List Event) := do
  let mut wire : Table (String × List Json) := ∅
  for node in wireNodes do
    let [id,tag,fields] := (← node.getArr?).toList | throw "bad comparison node"
    wire := wire.insert (← id.getNat?) (← tag.getStr?,(← fields.getArr?).toList)
  let mut pending := [root]
  let mut seen : Std.HashSet Nat := ∅
  let mut found := []
  for _ in [:3 * wireNodes.size + 1] do
    let ref :: rest := pending | break
    pending := rest
    if ref == .str "PcEnd" then continue
    let id ← ref.getNat?
    if seen.contains id then continue
    seen := seen.insert id
    let some (tag,fields) := wire[id]? | throw "missing comparison trace node"
    let (children,event) ← readNode language nodes tag fields
    if let some event := event then found := event :: found
    pending := children ++ pending
  unless pending.isEmpty do throw "the native comparison trace did not close"
  return found.reverse

end Mettapedia.Tools.Formats.Megalodon.ComparisonTrace
