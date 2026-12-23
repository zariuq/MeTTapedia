module

public import Mettapedia.Tools.Formats.MeTTa.SignatureFormation
public import Mettapedia.Validation.MeTTa.Relay.InductionPrinciple

/-!
# Reading IndG as a use of a generated, locally bound principle

Labels can appear in any order. The order of parameters, indices,
case arguments and the major premise is fixed by the declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.InductionPrinciple

open Mettapedia.Languages.MeTTa.Relay
open InductionArticle SignatureFormation InductionClient
open Mettapedia.Languages.MeTTa.Relay.InductionPrinciple
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Validation.MeTTa.Relay.InductionPrinciple
open Mettapedia.Validation.MeTTa.Relay.SignatureFormation (ReviewOptions)
open Mettapedia.Tools.Formats.MeTTa.Induction
open Mettapedia.Tools.Formats.MeTTa.SignatureFormation

def arm (j : J) : Option (DeclName × J) := do
  let [.str "Case",.str name,term] ← items j | none
  return (Lean.Name.mkSimple name,term)

def lower (ops : List Request) : Elimination := fun parts => do
  let [.str family,ps,motive,cs,ns,major] := parts | none
  let op ← ops.find? (fun q => q.family.name == Lean.Name.mkSimple family)
  let .str "Params" :: params ← items ps | none
  let .str "Cases" :: cases ← items cs | none
  let .str "Indices" :: indices ← items ns | none
  let w ← arity op.family.kind
  guard (params.length == op.family.params && params.length + indices.length == w)
  let ordered ← arrange (op.family.constructors.map Entry.label) (← cases.mapM arm)
  return (op.key,params ++ [motive] ++ ordered ++ indices ++ [major])

def request (ds : List Item) (j : J) : Except Verdict (Located ds) := do
  let [.str name,useLevel] ← requireSome .outside (items j) | throw .outside
  let level ← requireSome .outside useLevel.getNat?.toOption
  if level >= 2^63-1 then throw .outside
  requireSome .unknown (locate (Lean.Name.mkSimple name) level ds)

def operand (ops : List Request) (fuel : Nat) (s : Sizes) (v : J) :
    Except Verdict (ATm Nat 0) := do
  surfaceWith (lower ops) s fuel v
  requireSome .outside (readWith (lower ops) true true fuel 0 v)

def client (ops : List Request) (fuel : Nat) (s : Sizes) (j : J) :
    Except Verdict Claim := do
  let [.str "Has",t,T] ← requireSome .outside (items j) | throw .outside
  return ⟨← operand ops fuel s T,← operand ops fuel s t⟩

/-- Target terms are closed terms in the receiver's natural-number
tower. The caller cannot declare more target operations. -/
def given (ops : List Request) (fuel : Nat) (j : J) :
    Except Verdict (DeclName × ATm Tower.Head 0) := do
  let [label,v] ← requireSome .outside (items j) | throw .outside
  let key ← match label with
    | .str name => pure (Lean.Name.mkSimple name)
    | _ => do
      let [.str "Elim",.str name] ← requireSome .outside (items label) | throw .outside
      let q ← requireSome .unknown (ops.find? (fun p => p.family.name == Lean.Name.mkSimple name))
      pure q.key
  let a ← requireSome .outside (operand [] fuel base v).toOption
  return (key,← requireSome .outside (SignatureFormation.readSource Frame.empty a))

def checkAt {ds : List Item} (allCases : Bool) (ops : List (Located ds)) (fuel : Nat) (budget : ReviewOptions)
    (s : Sizes) (args : List J) : Except Verdict Verdict := do
  let env :: tests := args | throw .outside
  if tests.isEmpty then throw .outside
  let rows ← requireSome .outside (items env)
  let access := ops.map Subtype.val
  let vs ← rows.mapM (given access fuel)
  let term := operand access fuel s
  let pairs ← tests.mapM fun j => do
    let [.str "At",x,y,T] ← requireSome .outside (items j) | throw .outside
    return TransparentComparison.Comparison.mk (← term x) (← term y) (← term T)
  if allCases then
    match Mettapedia.Validation.MeTTa.Relay.InductionPrinciple.compute budget ops vs pairs with
    | .ok true => return .computes
    | .ok false => throw .unresolved
    | .error reason => throw (failed reason)
  let [c] := pairs | throw .outside
  match Mettapedia.Validation.MeTTa.Relay.InductionPrinciple.interpret budget ops vs c with
  | .ok _ => return .interpreted
  | .error reason => throw (failed reason)

def examine (fuel : Nat) (args : List J) : Except Verdict Verdict := do
  let limit :: decls :: wanted :: queries := args | throw .outside
  let budget ← readOptions limit
  let .str "Declarations" :: rows ← requireSome .outside (items decls) | throw .outside
  let selected ← requireSome .outside (items wanted)
  if selected.isEmpty || queries.isEmpty then throw .outside
  let (s,ds) ← block fuel base rows
  let ops ← selected.mapM (request ds)
  let access := ops.map Subtype.val
  unless (access.map (fun q => q.family.name)).Nodup do throw .conflict
  if let [j] := queries then
    if let some (.str "Interpret" :: args) := items j then
      return ← checkAt false ops fuel budget s args
    if let some (.str "Compute" :: args) := items j then
      return ← checkAt true ops fuel budget s args
  let cs ← queries.mapM (client access fuel s)
  match Mettapedia.Validation.MeTTa.Relay.InductionPrinciple.replay budget ops cs with
  | .ok _ => return .abstracted
  | .error reason => throw (failed reason)

def reviewInput (fuel : Nat) (j : J) : Except Verdict Verdict := do
  if let some (.str "Elimination" :: args) := items j then
    return ← examine fuel args
  Mettapedia.Tools.Formats.MeTTa.SignatureFormation.reviewInput fuel j

def review (line : String) : Except Verdict Verdict := do
  reviewInput line.utf8ByteSize (← requireSome .outside (Lean.Json.parse line).toOption)

end Mettapedia.Tools.Formats.MeTTa.InductionPrinciple
