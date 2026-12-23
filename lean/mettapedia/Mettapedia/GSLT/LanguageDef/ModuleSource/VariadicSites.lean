module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.VariadicSupport

/-!
# All occurrences of judgment requests in a selected program

Hypotheses, conclusions, fresh scopes and collections contribute
requests. The source order determines internal telescope positions.
The original head and the field shapes are recoverable from each
position. No rule is replicated when the number of uses grows.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextualOperationDeclarations (Argument)
open JudgmentTelescopes (Header Library)
open LbnfDecode (Decode node list)
open ParametricDecode (Hypothesis)
open MovementTelescopes (Statement Site Declarations Origin)

def questions : Hypothesis TypeExpr → List Judgments.Call
  | .call c => [c]
  | .fresh _ _ ps => ps.flatMap questions
  | .assuming h ps => h :: ps.flatMap questions
  | .each _ _ p => questions p
  | .absent .. | .proving .. => []

def premises : Judgments.Premise → List Judgments.Call
  | .call c => [c]
  | .fresh _ _ ps => ps.flatMap premises
  | .assuming h ps => h :: ps.flatMap premises
  | .proving .. => []

def mentioned : Statement → List Judgments.Call
  | .movement m => m.premises.flatMap questions
  | .inference r => r.premises.flatMap premises ++ [r.conclusion]

inductive Part
  | families (items : List Family)
  | other (content : Declarations)

def Part.names : Part → List Family
  | .families fs => fs
  | .other _ => []

def Part.sites : Part → List Site
  | .families _ => []
  | .other d => d.sites

def parse (origin : MovementTelescopes.Origin) (b : Atom) : Decode (List Part) := do
  match ← node b with
  | ("BJudgments",[items]) => return [.families (← (← list items).mapM family)]
  | _ => return [.other (← MovementTelescopes.sectionAt origin b)]

def parts (library : Library) (root : Atom) (name : Option String) :
    Decode (Path × List Part) := do
  unless (library.map Prod.fst).Nodup do throw "duplicate dependency key"
  let plan ← MovementTelescopes.selected root name
  let ps ← MovementTelescopes.foldLayers parse List.flatten library (library.length + 1) [] plan
  return (plan.target,ps)

def users (ps : List Part) := (ps.flatMap Part.sites).flatMap fun s => mentioned s.statement

namespace Support

variable (s : Support)

def header (d : Family) (k : Key) : Decode Header := do
  unless decide (k ∈ s.keys) && d.name == k.1 do throw "unregistered field profile"
  let h ← d.atShape k.2
  return {h with name := position s.keys k}

def headers (d : Family) : Decode (List Header) :=
  (s.keys.filter (fun k => d.name == k.1)).mapM (s.header d)

mutual
def inside : Hypothesis TypeExpr → Decode (Hypothesis TypeExpr)
  | .call c => return .call (← s.call c)
  | .fresh x a ps => return .fresh x a (← insideList ps)
  | .assuming c ps => return .assuming (← s.call c) (← insideList ps)
  | .each bag x p => return .each bag x (← inside p)
  | p => return p
termination_by structural p => p

def insideList : List (Hypothesis TypeExpr) → Decode (List (Hypothesis TypeExpr))
  | [] => return []
  | p :: ps => return (← inside p) :: (← insideList ps)
termination_by structural ps => ps
end

mutual
def premise : Judgments.Premise → Decode Judgments.Premise
  | .call c => return .call (← s.call c)
  | .fresh x a ps => return .fresh x a (← premiseList ps)
  | .assuming c ps => return .assuming (← s.call c) (← premiseList ps)
  | p => return p
termination_by structural p => p

def premiseList : List Judgments.Premise → Decode (List Judgments.Premise)
  | [] => return []
  | p :: ps => return (← premise p) :: (← premiseList ps)
termination_by structural ps => ps
end

def read : Statement → Decode Statement
  | .movement m => return .movement {m with premises := ← s.insideList m.premises}
  | .inference r => do
    let ps ← s.premiseList r.premises
    let c ← s.call r.conclusion
    return .inference {r with premises := ps, conclusion := c}

def site (x : Site) : Decode Site := do
  return {x with statement := ← s.read x.statement}

def elaborate : Part → Decode Declarations
  | .families fs => return {parts := [.judgments (← fs.mapM s.headers).flatten]}
  | .other d => return {d with sites := ← d.sites.mapM s.site}

/-- Internal head changes leave every pattern in the call untouched.
The readback test also retains order and repeated occurrences. -/
def recorded (x : Site) : Decode (List Judgments.Call) :=
  (mentioned x.statement).mapM s.call

def checkSite (x y : Site) : Bool :=
  x.origin == y.origin && x.statement.name == y.statement.name &&
    (s.recorded x).toOption == some (mentioned y.statement)

theorem at_site (x y : Site) (h : s.checkSite x y) :
    x.origin = y.origin ∧ x.statement.name = y.statement.name ∧
    (s.recorded x).toOption = some (mentioned y.statement) := by
  simpa [checkSite,and_assoc] using h

end Support

end Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic
