module

public import Mettapedia.Tools.Formats.MeTTa.FamilyQuestion

/-!
# A ground question over several family declarations

Binders retain their local indices. Table positions are computed
from the actual declaration order, with a second, local position
for each constructor. Neither table stores the source spellings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.CatalogueQuestion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.MeTTa.Relay.InductionArticle (Article)
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation (Item Claim)
open Induction SignatureFormation
open FamilyQuestion (slot fields)

def resolve (ds : List Article) (key : DeclName) (args : List Pattern) : Option Pattern := do
  let names := ds.map (·.name)
  if let some i := slot key names then
    return .apply "AppliedFamily" [i,fields args]
  let d ← ds.find? (fun row => row.constructors.any (fun c => c.label == key))
  let i ← slot d.name names
  let j ← slot key (d.constructors.map (·.label))
  return .apply "Issued" [i,.apply "Build" [j,fields args]]

def read (ds : List Article) : {n : ℕ} → Tm Nat n → List Pattern → Option Pattern
  | _,.var i,[] => some (.bvar i)
  | _,.head 0,[] => some (.apply "Sort" [.apply "Base" []])
  | _,.const `zero,[] => some (.apply "Zero" [])
  | _,.const `Nat,[] => some (.apply "Nat" [])
  | _,.const `succ,[x] => some (.apply "Succ" [x])
  | _,.const k,xs => resolve ds k xs
  | _,.app a b,more => do
    let x ← read ds b []
    read ds a (x :: more)
  | _,.pi a b,[] => return .apply "Pi" [← read ds a [],.lambda none (← read ds b [])]
  | _,.sigma a b,[] => return .apply "Sigma" [← read ds a [],.lambda none (← read ds b [])]
  | _,.pair l r,[] => return .apply "Pair" [← read ds l [],← read ds r []]
  | _,_,_ => none

def rows (xs : List Pattern) : Pattern :=
  xs.foldr (fun t rest => .apply "Row" [t,rest]) (.apply "EndRows" [])

def table (ds : List Article) : Option Pattern := do
  let entries ← ds.mapM fun a => do
    let h ← read ds a.kind []
    let rs ← a.constructors.mapM fun c => read ds c.body []
    return Pattern.apply "FamilyRows" [h,rows rs]
  return rows entries

structure Request where
  families : List Article
  claim : Claim

def Request.arguments (q : Request) : Option (List Pattern) := do
  let w ← read q.families q.claim.term.erase []
  let t ← read q.families q.claim.type.erase []
  let .apply "Issued" [u,_] := w | none
  let .apply "AppliedFamily" [v,_] := t | none
  -- The chosen term and target determine the issuing family. An
  -- actual parameter can have been declared later than this family.
  guard (u == v)
  return [← table q.families,w,t]

def familiesOnly : Item → Except String Article
  | .family d => .ok d
  | _ => .error "not a family declaration"

def request (source names witness target : Atom) : Except String Request := do
  let (ds,fuel,t,T) ← FamilyQuestion.named source names witness target
  let families ← ds.mapM familiesOnly
  let some term := readAnnotated false true fuel 0 t | throw "unsupported witness"
  let some type := readAnnotated false true fuel 0 T | throw "unsupported target"
  return ⟨families,⟨type,term⟩⟩

end Mettapedia.Tools.Formats.MeTTa.CatalogueQuestion
