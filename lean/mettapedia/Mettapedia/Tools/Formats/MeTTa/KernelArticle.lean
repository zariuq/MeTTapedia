module

public import Mettapedia.Tools.Formats.MeTTa.InductionPrinciple
public import Mettapedia.Validation.MeTTa.Relay.KernelReplay

/-!
# Ordered Relay presentations for independent kernel interpretation

Use the scoped declaration reader. A family becomes available after
its declaration, including as the head of a labelled elimination in a
later definition. No list of axioms, target names or translations is
accepted from the sender.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.KernelArticle

open Mettapedia.Languages.MeTTa.Relay
open InductionArticle SignatureFormation InductionClient
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Tools.Formats.MeTTa.Induction
open Mettapedia.Tools.Formats.MeTTa.SignatureFormation
open Mettapedia.Validation.MeTTa.Relay.KernelReplay (unitValue booleanValue)

structure Catalog where
  names : Sizes := fun _ => none
  uses : List Request := []

def term (s : Catalog) (fuel : Nat) (t : J) : Except Verdict (ATm Nat 0) := do
  let ops := Mettapedia.Tools.Formats.MeTTa.InductionPrinciple.lower s.uses
  surfaceUsing true ops s.names fuel t
  requireSome .outside (readUsing (some ⟨unitValue,booleanValue⟩) ops true true fuel 0 t)

def item (s : Catalog) (fuel : Nat) (j : J) : Except Verdict (Catalog × Item) := do
  if let some [.str ":",.str name,value] := items j then
    if let some [.str tag,T,t] := items value then
      if tag == "Definition" || tag == "Opaque" then
        if reserved name || (s.names name).isSome then throw .conflict
        let b : SignatureFormation.Binding := ⟨Lean.Name.mkSimple name,
          ← term s fuel T,← term s fuel t,tag == "Opaque"⟩
        return ({s with names := extend s.names name .reference},.definition b)
  let (next,d) ← declaration fuel s.names j
  return (⟨next,⟨d,0⟩ :: s.uses⟩,.family d)

def claim (s : Catalog) (fuel : Nat) (j : J) : Except Verdict Claim := do
  let [.str "Has",t,T] ← requireSome .outside (items j) | throw .outside
  return ⟨← term s fuel T, ← term s fuel t⟩

open Mettapedia.Validation.MeTTa.Relay.KernelReplay (Reader Result)

/-- Bound the depth of a unary target level by its own article row,
not by unrelated questions in the same batch. -/
def sized (fuel : Nat) (input : J) : Bool :=
  let rec check : Nat → J → Bool
    | 0,_ => false
    | n+1,.arr nodes => nodes.all (check n)
    | _,.num number => number.exponent == 0 && number.mantissa ≤ fuel
    | _,_ => true
  check fuel input

def parseRow {A : Type} (f : Nat → J → Except Verdict A) (input : J) : Result A :=
  let fuel := input.compress.utf8ByteSize
  if sized fuel input then (f fuel input).mapError Verdict.print
  else .error "Outside"

/-- Require the receiver's numeral basis verbatim, not a homonymous
family supplied by the sender. -/
def natural : J := .arr #[.str ":",.str "Nat",.arr #[.str "Inductive", .num 0,
    .arr #[.str "Sort",.num 0], .arr #[.str "Constructors", .arr #[.str "zero",.str "Nat"],
      .arr #[.str "succ",.arr #[.str "Pi",.str "Nat",.str "Nat"]]]]]

def reader : Reader Catalog J :=
  ⟨fun s j => if s.uses.isEmpty && j != natural then .error "Outside"
              else parseRow (item s) j,
   fun s => parseRow (claim s)⟩

/-- Diagnostic readout of declarations already admitted by the target.
The pretty-printed terms are not accepted as proofs by the reader. -/
def displayEntry (env : Lean.Environment) (n : Lean.Name) : Result J := do
  let some info := env.find? n | throw "missing target"
  let value := match info.value? (allowOpaque := true) with
    | none => .null
    | some v => .str (toString v)
  return .arr #[.str (toString n), .str (toString info.type), value]

def display (start : Lean.Environment) (rows qs : List J) : Result J := do
  let mut s : Mettapedia.Validation.MeTTa.Relay.KernelReplay.Snapshot Catalog := ⟨{},start⟩
  let mut declarations := #[]
  for row in rows do
    s ← Mettapedia.Validation.MeTTa.Relay.KernelReplay.step reader s row
    let some [.str ":",.str name,_] := items row | throw "Outside"
    declarations := declarations.push (← displayEntry s.env
      (Mettapedia.Validation.MeTTa.Relay.KernelReplay.source (Lean.Name.mkSimple name)))
  let claims ← qs.mapM fun q => do
    let c ← reader.goal s.names q
    let env ← Mettapedia.Validation.MeTTa.Relay.KernelReplay.define s.env `Answer c true
    displayEntry env `Answer
  return .arr #[.arr declarations,.arr claims.toArray]

end Mettapedia.Tools.Formats.MeTTa.KernelArticle
