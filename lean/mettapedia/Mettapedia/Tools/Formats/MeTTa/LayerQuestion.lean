module

public import Mettapedia.Tools.Formats.MeTTa.FamilyQuestion
public import Mettapedia.Languages.MeTTa.Relay.ConstructorLayer

/-!
# Recover a one-layer question from ordinary induction syntax

The receiver parses the original and the proposed residual separately.
A suspended call denotes an elimination with the same closed operator,
motive and methods, not a call to a similarly spelled local variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.LayerQuestion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily IndexedSource.Ground TypedEquality TypedEquality.Normalization
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.MeTTa.Relay.InductionClient (Request)
open Mettapedia.Languages.MeTTa.Relay.InductionArticle (Article Entry)
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation (Item Claim)
open Mettapedia.Languages.MeTTa.Relay.InductionPrinciple (arrange)
open Induction SignatureFormation

abbrev A := ATm Nat 0

structure Reading where
  subject : FamilyQuestion.Request
  level : ℕ
  motive : A
  methods : List (DeclName × A)
  original : A
  residual : A
  resultType : A

def Reading.operation (r : Reading) : Request :=
  ⟨Mettapedia.Languages.MeTTa.Relay.IndexExpansion.openArticle
     r.subject.family r.subject.definitions,r.level⟩

def Reading.methodTerms (r : Reading) : List (DeclName × Raw) :=
  r.methods.map fun p => (p.1,p.2.erase)

def Reading.clients (r : Reading) : List Claim :=
  [⟨r.resultType,r.original⟩,⟨r.resultType,r.residual⟩]

def read (ds labels : Atom) (level : ℕ) (e result T : Atom) : Except String Reading := do
  let .expr [.sym "IndG",.sym family,.expr [.sym "Params"],motive,.expr (.sym "Cases"::cs),
       .expr (.sym "Indices"::args),word] := e | throw "expected a closed elimination"
  if level >= 2^63-1 then throw "unsupported motive level"
  let goal := if args.isEmpty then Atom.sym family else .expr (.sym family :: args)
  let subject ← FamilyQuestion.request ds labels word goal
  let some (.arr rows) := FamilyQuestion.syntaxJson ds | throw "invalid declarations"
  let bytes := fun a => ((FamilyQuestion.syntaxJson a).getD .null).compress.utf8ByteSize
  let fuel := bytes ds + bytes e + bytes result + bytes T
  let (s,_) ← (block fuel base (rows.toList.drop 1)).mapError Verdict.print
  let op : Request := ⟨subject.family,level⟩
  let term (x : Atom) : Except String A := do
    let some j := FamilyQuestion.syntaxJson x | throw "not a term"
    (InductionPrinciple.operand [op] fuel s j).mapError Verdict.print
  let arms ← cs.mapM fun x => do
    let .expr [.sym "Case",.sym name,t] := x | throw "invalid method"
    return (Lean.Name.mkSimple name,← term t)
  return ⟨subject,level,← term motive,arms,← term e,← term result,← term T⟩

open FamilyQuestion (fields build)

/-- In an open term the operator telescope must be the weakening
of the original closed one. The recursive child itself is ground. -/
def pending {n : ℕ} (decl : Request) (operator : List Raw) (t : Tm Nat n) :
    Option Pattern := do
  guard (!operator.isEmpty)
  let args ← Paths.spine decl.key t []
  guard (args.take operator.length = operator.map liftClosed)
  let child :: revIs := (args.drop operator.length).reverse | none
  let xs ← revIs.reverse.mapM fun i => build [] i []
  let w ← build (decl.family.constructors.map Entry.label) child []
  return .apply "Again" [fields xs,w]

def expression (op : Request) (code : List Raw) : {n : ℕ} → ATm Nat n → Option Pattern
  | _,.var i => some (.bvar i)
  | _,.const `Nat => some (.apply "Nat" [])
  | _,.const `zero => some (.apply "Zero" [])
  | _,.pi a b => return .apply "Pi" [← expression op code a,.lambda none (← expression op code b)]
  | _,.sigma a b => return .apply "Sigma" [← expression op code a,.lambda none (← expression op code b)]
  | _,.lamTyped a b => return .apply "Lam" [← expression op code a,.lambda none (← expression op code b)]
  | _,.id a x y => return .apply "Id" [← expression op code a,← expression op code x,← expression op code y]
  | _,.refl x => return .apply "Refl" [← expression op code x]
  | _,.pair x y => return .apply "Pair" [← expression op code x,← expression op code y]
  | _,.fst x => return .apply "Fst" [← expression op code x]
  | _,.snd x => return .apply "Snd" [← expression op code x]
  | _,.app (.const `succ) x => return .apply "Succ" [← expression op code x]
  | _,t@(.app f x) =>
      pending op code t.erase <|>
        build (op.family.constructors.map Entry.label) t.erase [] <|>
        (do return .apply "App" [← expression op code f,← expression op code x])
  | _,.const k => build (op.family.constructors.map Entry.label) (.const (n := 0) k) []
  | _,_ => none

def method (op : Request) : ℕ → {n : ℕ} → ATm Nat n → Option Pattern
  | 0,_,body => return .apply "Return" [← expression op [] body]
  | k+1,_,.lamBare b => return .apply "Accept" [.lambda none (← method op k b)]
  | _,_,_ => none

open Mettapedia.Languages.MeTTa.Relay.ConstructorLayer (arity)

def Reading.head (r : Reading) (arms : List Raw) : Option Raw := do
  let indices ← Paths.spine r.operation.family.name r.subject.target []
  return .app (applyArgs (Mettapedia.Languages.MeTTa.Relay.ConstructorLayer.operation r.operation r.motive.erase arms) indices) r.subject.word

def Reading.arguments (r : Reading) : Option (List Pattern) := do
  let [methods,rows,t,indices] ← r.subject.arguments | none
  let cs := r.operation.family.constructors
  let arranged ← arrange (cs.map Entry.label) r.methods
  guard (arranged.length == cs.length)
  let bodies ← (cs.zip arranged).mapM fun (e,b) =>
    method r.operation (arity e.printed) b
  let arms := bodies.foldr (fun b rest => Pattern.apply "Row" [b,rest]) (.apply "EndRows" [])
  let code := r.motive.erase :: arranged.map ATm.erase
  let value ← expression r.operation code r.residual
  return [methods,rows,arms,t,indices,value]

end Mettapedia.Tools.Formats.MeTTa.LayerQuestion
