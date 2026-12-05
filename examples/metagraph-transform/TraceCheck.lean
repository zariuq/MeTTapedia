import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedTraceExplorer
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveTraceFiringExplorer
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontierCost

/-! Run reference trace-class observations without imposing an enumeration
order on a native engine. The prefix explorer stores an actual witness;
the live oracle checks the concrete prefix and is independently compared
both by orbit membership and by its canonical representative. -/
namespace TraceVectors
open Lean
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open TraceFiringExplorer TraceProjections JointRound PrefixExchange

structure PairCase where
  name : String
  left : List Nat
  right : List Nat
  fixed : Bool
  live : Bool
  resultL : Option (List Nat)
  resultR : Option (List Nat)
  deriving FromJson
structure Layer where
  depth : Nat
  examples : List (List Nat)
  deriving FromJson
structure SizeCase where
  catalogue : List Nat
  depth : Nat
  full : Nat
  kept : Nat
  deriving FromJson
structure ClassWeight where
  word : List Nat
  weight : Int
  deriving FromJson
structure WeightedCase where
  name : String
  depth : Nat
  left : Int
  rightBefore : Int
  rightAfter : Int
  alarm : Int
  total : Int
  byClass : List ClassWeight
  deriving FromJson
structure Suite where
  version : Nat
  pairs : List PairCase
  layers : List Layer
  counts : List SizeCase
  weights : List WeightedCase
  deriving FromJson

def validWord (w : List Nat) := w.all (fun i => i < 3)
def memberSet (xs : Option (List Nat)) : Except String (Option (Finset Nat)) := do
  if xs.any (fun w => !validWord w || !w.Nodup) then throw "invalid final occurrence set"
  return xs.map List.toFinset

def pair (v : PairCase) : Except String Bool := do
  if !validWord v.left || !validWord v.right then throw "unknown event label"
  let expectedL ← memberSet v.resultL
  let expectedR ← memberSet v.resultR
  let test := LiveTraceFiringExplorer.checks
  return ((key apart catalogue v.left == key apart catalogue v.right) == v.fixed) &&
    (decide (v.right ∈ orbit test v.left) == v.live) &&
    ((representative test v.left == representative test v.right) == v.live) &&
    run exampleStep start v.left == expectedL && run exampleStep start v.right == expectedR

def layer (v : Layer) : Except String Bool := do
  if !v.examples.all (fun w => validWord w && w.length == v.depth) then throw "invalid representative word"
  let nodes := frontier v.depth
  let keys := nodes.map (·.signature)
  let wanted := v.examples.map (TraceFrontiers.classKey apart catalogue)
  -- A different member of the same class is a valid returned witness.
  return decide (keys.Perm wanted) && keys.Nodup &&
    nodes.all (fun n => run exampleStep start n.history.reverse == some n.state) &&
    v.examples.all (fun w => (run exampleStep start w).isSome)

def count (v : SizeCase) : Except String Bool := do
  if !v.catalogue.Nodup then throw "duplicate single-use occurrence identity"
  return (CollectionMembers.search v.depth v.catalogue).length == v.full &&
    (TraceFrontierCost.frontier v.catalogue v.depth).length == v.kept

def weights (v : WeightedCase) : Except String Bool := do
  let price (s : Finset Nat) (i : Nat) (_ : Finset Nat) :=
    if i = 0 then v.left else if i = 1 then (if 0 ∈ s then v.rightBefore else v.rightAfter) else v.alarm
  let nodes : List (TraceFrontiers.Node Nat (Finset Nat) × Int) := WeightedTraceExplorer.weighted exampleStep id price catalogue (TraceFrontiers.pairs apart catalogue) start v.depth
  let full := WeightedTraceExplorer.full exampleStep id price catalogue (fun _ => 1) v.depth start
  let expected : List (List (List Nat) × Int) := v.byClass.map fun c => (TraceFrontiers.classKey apart catalogue c.word,c.weight)
  if !v.byClass.all (fun c => validWord c.word && c.word.length == v.depth && (run exampleStep start c.word).isSome)
    || !(expected.map Prod.fst).Nodup then throw "invalid or repeated weighted class"
  return full == v.total && TraceClassWeights.total (fun _ => 1) nodes == v.total &&
    decide ((nodes.map (fun p => (p.1.signature,p.2))).Perm expected)

def check (s : Suite) : Except String Nat := do
  if s.version != 1 || s.pairs.isEmpty || s.layers.isEmpty || s.counts.isEmpty || s.weights.isEmpty then throw "unsupported or empty trace suite"
  for v in s.pairs do unless ← pair v do throw s!"trace: {v.name}"
  for v in s.layers do unless ← layer v do throw s!"frontier: depth {v.depth}"
  for v in s.counts do unless ← count v do throw s!"size: {v.catalogue.length} occurrences at depth {v.depth}"
  for v in s.weights do unless ← weights v do throw s!"weighted: {v.name}"
  return s.pairs.length+s.layers.length+s.counts.length+s.weights.length
end TraceVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one trace vector file")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let s ← IO.ofExcept (Lean.fromJson? (α := TraceVectors.Suite) json)
  let n ← IO.ofExcept (TraceVectors.check s)
  IO.println s!"{n} trace conformance vectors passed"
