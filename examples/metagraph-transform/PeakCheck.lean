import Lean.Data.Json
import Algorithms.MeTTa.Simple.Parser
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralRunConfluence
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleObservationControls

/-! A rule is a pair of finite literal atoms. These vectors compare all
nonjoinable overlaps, not just the first reported counterexample. -/
namespace PeakVectors
open Lean
open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RuleObservationControls (spelling sym)
open AddressedConfluenceCheck
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

def readTree : Nat → SExpr → Except String Tree
  | 0,_ => throw "invalid term size"
  | _+1,.atom a => pure (sym a)
  | n+1,.list (.atom tag :: xs) => return .node (spelling.literal tag.toList) (← xs.mapM (readTree n))
  | _,_ => throw "expected a constructor head"
def parse (s : String) : Except String Tree := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)
  readTree (s.length+1) stx

structure Law where
  lhs : String
  rhs : String
  deriving FromJson
structure Port where
  tag : String
  index : Nat
  deriving FromJson
structure Price where
  atom : String
  rank : Nat
  deriving FromJson
structure Overlap where
  outer : Nat
  inner : Nat
  path : List Nat
  afterInner : String
  deriving FromJson
structure Case where
  name : String
  rules : List Law
  blocked : List Port
  leafRanks : List Price
  verdict : String
  conflicts : List Overlap
  deriving FromJson
structure Suite where
  version : Nat
  programs : List Case
  deriving FromJson
abbrev Witness := AddressedCriticalPairs.Rule × List Nat × AddressedCriticalPairs.Rule × Tree
def observation (p : Peak) : Witness := (p.outer,p.path,p.inner,p.afterInner)

def check (c : Case) : Except String Bool := do
  let rs ← c.rules.mapM fun r => return (← parse r.lhs,← parse r.rhs)
  let denied := c.blocked.map (fun p => (spelling.literal p.tag.toList,p.index))
  let prices := c.leafRanks.map (fun p => (spelling.literal p.atom.toList,p.rank))
  if !(prices.map Prod.fst).Nodup then throw "two ranks for one atom"
  let mu : AddressedCriticalPairs.Map := fun tag i => !decide ((tag,i) ∈ denied)
  let w : Weights := ⟨fun a => (prices.lookup a).getD 1,fun _ => 1⟩
  let expected ← c.conflicts.mapM fun v => do
    let some r := rs[v.outer]? | throw "outer rule out of range"
    let some s := rs[v.inner]? | throw "inner rule out of range"
    return (r,v.path,s,← parse v.afterInner)
  match diagnose mu w rs with
  | .unranked => return c.verdict == "unranked" && expected.isEmpty
  | result =>
    let found := ((peaks mu rs).filter (fun p => !(meet mu w rs p.outer.2 p.afterInner))).map observation
    let allAgree := decide (found.Perm expected)
    match result with
    | .conflict p => return c.verdict == "conflict" && allAgree && decide (observation p ∈ expected)
    | .confluent => return c.verdict == "confluent" && allAgree && expected.isEmpty
    | .unranked => throw "unexpected rank verdict"

end PeakVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one critical-pair suite")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let s ← IO.ofExcept (Lean.fromJson? (α := PeakVectors.Suite) json)
  if s.version != 1 || s.programs.isEmpty then throw (IO.userError "unsupported or empty suite")
  for c in s.programs do
    unless ← IO.ofExcept (PeakVectors.check c) do throw (IO.userError s!"critical overlap: {c.name}")
  IO.println s!"{s.programs.length} critical overlap conformance vectors passed"
