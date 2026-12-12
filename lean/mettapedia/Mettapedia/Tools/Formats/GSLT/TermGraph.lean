module

public import Lean.Data.Json

/-! The native observers encode leaves and earlier node references in
one allocation-ordered DAG. Readers supply the meaning of its labels. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.GSLT.TermGraph

open Lean (Json)

structure Reader (α : Type) where
  label : String → List α → Except String α
  bound : Nat → Except String α

abbrev Table (α : Type) := Std.HashMap Nat α

def taggedOrdinal (stem label : String) : Option Nat := do
  guard (label.startsWith stem)
  let index ← (label.drop stem.length).toString.toNat?
  guard (label == stem ++ toString index)
  return index

def readRef {α : Type} (reader : Reader α) (nodes : Table α) (ref : Json) : Except String α := do
  match ref with
  | .str text => reader.label text []
  | .num _ =>
    let id ← ref.getNat?
    let some node := nodes[id]? | throw s!"missing earlier journal node {id}"
    return node
  | .arr fields =>
    let [.str "bound", index] := fields.toList | throw "unrecognized native DAG reference"
    reader.bound (← index.getNat?)
  | _ => throw "unrecognized native DAG reference"

def readNodes {α : Type} (reader : Reader α) (packet : Array Json) : Except String (Table α) := do
  let mut nodes : Table α := ∅
  let mut greatest := 0
  for row in packet do
    let [idField,labelField,childrenField] := (← row.getArr?).toList | throw "invalid journal DAG row"
    let id ← idField.getNat?
    unless greatest < id do throw "journal node identifiers must increase in allocation order"
    let label ← labelField.getStr?
    let children ← (← childrenField.getArr?).toList.mapM (readRef reader nodes)
    nodes := nodes.insert id (← reader.label label children)
    greatest := id
  return nodes

end Mettapedia.Tools.Formats.GSLT.TermGraph
