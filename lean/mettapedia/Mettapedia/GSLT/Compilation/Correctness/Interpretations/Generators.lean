module

public import Mettapedia.GSLT.Compilation.Correctness.Families.Actions
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EmbeddedPatterns

/-! # Interpretations and changes of index in authored diagrams -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open IndCompiler.Contextual
open LbnfDecode (Decode)
open DependentJudgments

namespace Receiving

open Mettapedia.GSLT.Control.OperatorTemplates (Rule)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

structure PortImage where
  name : String
  arity : Nat
  terms : Option (List Rule)

structure Hop where
  before : Vertex
  after : Vertex
  label : Atom
  sorts : List (String × String)
  ops : List (String × Rule)
  modes : List (String × PortImage)
  /-- Retain rule, equation and other action declarations in written order.
  A syntax action alone gives no proof of their semantic laws. -/
  actions : List Atom

def visible (p : Program) : List String :=
  p.root.entry.view.filterMap fun v =>
    if v.source.available && v.source.kind == .operation && v.source.fields.isEmpty then
      some v.source.label
    else none

def templates (reader : ModuleGrammar.Reader) (p : Program) (params : List String)
    (label : String) (term : Atom) : Decode Rule := do
  let .grounded (.string sourceText) := term | throw "expected a term string"
  let op ← EmbeddedPatterns.operation reader (visible p) params label sourceText
  for (key,n) in op.image.constructorRefs do
    if let .constructor name := Pattern.Head.read key then
      let some d := constructor p.root.entry key | throw s!"unknown target operation {name}"
      unless d.before.arity == n do throw s!"wrong arity at {name}"
  return op

def unique {α : Type} (pairs : List (String × α)) : Decode (List (String × α)) := do
  unless (pairs.map Prod.fst).Nodup do throw "more than one image for a declaration"
  return pairs

def readSort (x y : Program) (row : Atom) :
    Decode (String × String) := do
  let .expression [.grounded (.string src),.grounded (.string dst)] := row
    | throw "expected two sort names"
  unless (DependentJudgments.types x.root.entry src).isSome &&
      (DependentJudgments.types y.root.entry dst).isSome do throw "unknown sort in a map"
  return (src,dst)

def readOperator (reader : ModuleGrammar.Reader) (x y : Program) (row : Atom) :
    Decode (String × Rule) := do
  let .expression [.grounded (.string src),t] := row | throw "missing operation body"
  let some d := ConstructorNames.lookup x.root.entry.view .operation (Pattern.literalHead src)
    | throw s!"unknown source operation {src}"
  return (src,← templates reader y d.source.fields src t)

def readPort (reader : ModuleGrammar.Reader) (x y : Program) (row : Atom) :
    Decode (String × PortImage) := do
  let .expression (.grounded (.string src) :: .grounded (.string dst) :: rest) := row
    | throw "missing judgment image"
  let some a := x.root.judgments.find? (·.header.name == src) | throw s!"no judgment {src}"
  let some b := y.root.judgments.find? (·.header.name == dst) | throw s!"no judgment {dst}"
  if rest.isEmpty then
    unless a.count == b.count do throw "a change of arity needs port images"
    return (src,PortImage.mk dst a.count none)
  let [ports] := rest | throw "surplus judgment image"
  unless a.header.observation == .ordinary && b.header.observation == .ordinary do
    throw "a computed judgment must keep its observation ports"
  let args ← fields "ports" ports
  unless args.length == b.count do throw "expected one term per target port"
  let names := (List.range a.count).map (fun i => s!"port{i}")
  return (src,PortImage.mk dst a.count (some (← args.mapM (templates reader y names src))))

def readHop (reader : ModuleGrammar.Reader) (v w : Vertex) (x y : Program)
    (label : Atom) : Decode Hop := do
  let types :: ops :: modes :: actions ← fields "interpret" label | throw "incomplete interpretation"
  let sorts ← (← fields "sorts" types).mapM (readSort x y)
  let operations ← (← fields "operators" ops).mapM (readOperator reader x y)
  let judgments ← (← fields "judgments" modes).mapM (readPort reader x y)
  return ⟨v,w,label,← unique sorts,← unique operations,← unique judgments,actions⟩

/-- A visit may first change the indexing diagram. Retain the incoming
legs explicitly, even if a source and target share a theory name. -/
structure Plan (n : Nat) where
  square : Square n
  origins : List (Vertex × Fin (n+1) × List Hop)
  maps : List Hop

def diagram (reader : ModuleGrammar.Reader) (lookup : String → Option Document)
    (raw : Atom) : Decode (Σ n, Plan n) := do
  let (base,prior) ← match raw with
    | .expression [.symbol "along",a,ls,b] => do
      let ⟨_,src⟩ ← readSquare a
      let legs ← fields "legs" ls
      unless legs.length == src.vertices.entries.size do throw "missing change of index"
      pure (b,some (src.vertices.entries.toList.zip legs))
    | _ => pure (raw,none)
  let ⟨n,d⟩ ← readSquare base
  let vs := d.vertices.entries
  let installed ← vs.toList.mapM fun v => do return (← submit reader lookup v.site).program
  let maps ← d.shape.arrows.mapM fun edge => do
    let some x := installed[edge.source.val]? | throw "missing source stage"
    let some y := installed[edge.target.val]? | throw "missing target stage"
    readHop reader vs[edge.source] vs[edge.target] x y edge.label
  let mut origins : List (Vertex × Fin (n+1) × List Hop) := []
  match prior with
  | none =>
    for i in List.finRange (n+1) do
      origins := (vs[i],i,[]) :: origins
  | some legs =>
    for (source,leg) in legs do
      let mut current := source
      let mut chain := []
      let mut fromStage ← submit reader lookup source.site
      for data in ← fields "via" leg do
        let [dst,action] ← fields "to" data | throw "malformed reindexing"
        let target ← vertex dst
        let next ← submit reader lookup target.site
        let step ← readHop reader current target fromStage.program next.program action
        chain := step :: chain
        current := target
        fromStage := next
      let some i := (List.finRange (n+1)).find? (fun i => vs[i] == current)
        | throw "reindexing misses the receiving diagram"
      origins := (source,i,chain.reverse) :: origins
  return ⟨n,d,origins.reverse,maps⟩

end Receiving
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
