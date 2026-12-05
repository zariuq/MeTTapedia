import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonContainment
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonPathCounts
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReachedGraphComparison
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonReadFootprint
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonPresentation

/-! Stored literal observers, ordered occurrences, and current versus
substituted values. Handle identity in a scan is supplied as fixture
evidence and checked separately by the native driver; it is not guessed
from a printed term, particularly not for NaNs. -/
namespace StoredComparisonVectors
open Lean Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open StoredDialectComparison
abbrev Presented := ComparisonPresentation.stored sig (Nat × String)

def bits (s : String) : Except String UInt64 := do
  if s.length != 16 then throw "expected exactly sixteen hex digits"
  let mut n : UInt64 := 0
  for c in s.toList do
    let d := if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
      else if 'a' ≤ c && c ≤ 'f' then 10 + c.toNat - 'a'.toNat
      else if 'A' ≤ c && c ≤ 'F' then 10 + c.toNat - 'A'.toNat else 16
    if d == 16 then throw "invalid binary64 payload"
    n := n * 16 + d.toUInt64
  return n

def scalar (s : String) : Except String (Term Presented) := do
  match s.splitOn ":" with
  | [kind,n,name] =>
    if (kind != "v" && kind != "named") || name.isEmpty then throw "invalid variable presentation"
    let some v := n.toNat? | throw "invalid variable identity"
    return .var (v,kind ++ ":" ++ name)
  | ["sym",v] => return .const (.symbol v)
  | ["str",v] => return .const (.string v)
  | ["bool","true"] => return .const (.truth true)
  | ["bool","false"] => return .const (.truth false)
  | ["i",v] | ["b",v] =>
    let some n := v.toInt? | throw "invalid integer"
    let fits := decide (-(2^63 : Int) ≤ n ∧ n < 2^63)
    if s.startsWith "i:" != fits then throw "noncanonical integer tag"
    return .const (if fits then .small n else .big n)
  | ["q",v] =>
    let [a,b] := v.splitOn "/" | throw "expected numerator/denominator"
    let some n := a.toInt? | throw "invalid numerator"
    let some d := b.toNat? | throw "invalid denominator"
    if d ≤ 1 || n.natAbs.gcd d != 1 then throw "expected reduced proper rational representation"
    return .const (.rational ((n : Rat) / d))
  | ["f",v] => return .const (.floatBits (← bits v))
  | ["cell",v] =>
    let some n := v.toNat? | throw "bad cell"
    if n > 1 then throw "cell outside fixture"
    return .const (.intCell n)
  | _ => throw "unknown stored literal"

def value (s : String) : Except String T := return ComparisonPresentation.read (σ := sig) Prod.fst (← scalar s)
def modes : List Observer := [.heExact,.heCompat,.pettaStored]
def lifted (v side : T) : Nat → T
  | 0 => v
  | n+1 => expr [lifted v side n,side]

structure PairCase where
  name : String
  left : String
  right : String
  depth : Nat
  side : String
  cells : List Int
  want : List Bool
  deriving FromJson
structure Scan where
  name : String
  q : String
  store : List String
  picks : List (List Nat)
  distinct : List Bool
  sameHandle : List Bool
  deriving FromJson
structure Edit where
  name : String
  input : String
  changed : Nat
  «to» : String
  before : List Bool
  after : List Bool
  deriving FromJson
inductive Lab where | ctor (s : String) | var (v : Nat) | lit (c : Leaf)
  deriving DecidableEq
def key (obs : Observer) (cells : Cells) : Lab → Option (String ⊕ (Nat ⊕ Class))
  | .ctor s => some (.inl s)
  | .var v => some (.inr (.inl v))
  | .lit c => (classify obs cells c).map (fun x => .inr (.inr x))

structure GraphData where
  nodes : List (String × List Nat)
  root : Nat
  deriving FromJson
structure GraphCase where
  name : String
  left : GraphData
  right : GraphData
  cells : List Int
  want : List Bool
  self : List Bool
  visits : List Nat
  deriving FromJson
open Mettapedia.Machines.RationalTermGraph (Graph)
def graph (s : GraphData) : Except String ((n : Nat) × (Fin n × Graph (Fin n) Lab)) := do
  let n := s.nodes.length
  if n > 24 then throw "outside small reference inventory"
  let nodes ← s.nodes.mapM fun (label,kids) => do
    let l ← if label.startsWith "node:" then pure (.ctor (label.drop 5).toString) else do
      unless kids.isEmpty do throw "a literal cannot have child ports"
      match ← value label with
      | .var v => pure (.var v) | .const c => pure (.lit c) | _ => throw "expected a scalar label"
    let children ← kids.mapM fun i => if h : i < n then pure (⟨i,h⟩ : Fin n) else throw "bad child handle"
    pure ((l : Lab),children)
  if h : s.root < n then
    if len : n = nodes.length then
      let record := fun i : Fin n => nodes.get (i.cast len)
      return ⟨n,⟨s.root,h⟩,⟨fun i => (record i).1,fun i => (record i).2⟩⟩
    else throw "incomplete graph inventory"
  else throw "bad root handle"

def graphCase (c : GraphCase) : Except String Bool := do
  let ⟨_,a,g⟩ ← graph c.left
  let ⟨_,b,h⟩ ← graph c.right
  let [x,y] := c.cells | throw "expected two cell values"
  let mut results := []
  let mut domains := []
  let mut counts := []
  for mode in modes do
    let m := key mode (fun n => if n = 0 then x else y)
    let result := ReachedGraphComparison.compareRoots m g h a b
    if result != PartialGraphComparison.compareGraphs m g h a b then throw "rooted and whole-product comparisons differ"
    let q := ReachedGraphComparison.search (g.mapLabel (PartialGraphComparison.tag false ∘ m))
      (h.mapLabel (PartialGraphComparison.tag true ∘ m)) a b
    unless q.queue.Nodup && q.offset == q.queue.length do throw "incorrect visited-pair accounting"
    results := results ++ [result]
    domains := domains ++ [PartialGraphComparison.selfCheck m g a]
    counts := counts ++ [q.offset]
  return results == c.want && domains == c.self && counts == c.visits

structure Paths where
  name : String
  depth : Nat
  physical : Nat
  logical : Nat
  deriving FromJson
def countCase (c : Paths) : Except String Bool := do
  if c.depth > 60 then throw "outside unsaturated host count range"
  let graph := ComparisonPathCounts.doubled c.depth
  let root := c.depth+2
  let raw := (PathMultiplicity.counts graph 0).bind fun xs => xs[root]?
  let readback := fun (s : KolmogorovComplexity.BinString) =>
    if s.isEmpty then ("x",42) else ("named-left",42)
  let logical := (ComparisonPathCounts.counts (fun s => decide ((readback s).2 = 42)) graph).bind fun xs => xs[root]?
  return raw == some c.physical && logical == some c.logical

structure Selection where
  physical : List Nat
  logical : List Nat
  deriving FromJson
structure ContainmentCase where
  initial : Selection
  extended : Selection
  deriving FromJson

def contains (c : ContainmentCase) :=
  [(1,c.initial),(5,c.extended)].all fun (n,s) =>
    ComparisonContainment.exampleSelection n false == s.physical &&
    ComparisonContainment.exampleSelection n true == s.logical

structure Suite where
  version : Nat
  comparisons : List PairCase
  scans : List Scan
  substitutions : List Edit
  graphs : List GraphCase
  paths : List Paths
  containment : ContainmentCase
  deriving FromJson

def pairCase (c : PairCase) : Except String Bool := do
  let [x,y] := c.cells | throw "expected two integer cell values"
  if c.depth > 256 then throw "depth outside fixture"
  let cells := fun i : Nat => if i = 0 then x else y
  let side ← value c.side
  let a := lifted (← value c.left) side c.depth
  let b := lifted (← value c.right) side c.depth
  return modes.map (fun m => test m cells a b) == c.want

def scan (s : Scan) : Except String Bool := do
  let q ← value s.q
  let xs ← s.store.mapM value
  if xs.length != s.sameHandle.length then throw "missing handle evidence"
  let occs := List.range xs.length
  let label := fun i : Nat => xs[i]?.getD q
  let handles := fun i : Nat => if s.sameHandle[i]?.getD false then 0 else i+1
  let get := fun h : Nat => if h = 0 then q else label (h-1)
  let mut answers := []
  let mut certificates := []
  for m in modes do
    let cmp := test m (fun _ => 4)
    let eq := fun i j => cmp (get i) (get j)
    let no := ComparisonHandleShortcuts.uniqueHere eq (occs.map handles) 0
    let yes := cmp q q
    let safe := ComparisonHandleShortcuts.fast eq (fun _ => yes) (fun _ => no)
    let direct := OccurrenceComparison.scan cmp q label occs
    if direct != OccurrenceComparison.scan safe 0 handles occs then return false
    answers := answers ++ [direct]
    certificates := certificates ++ [no]
  return answers == s.picks && certificates == s.distinct

def edit (c : Edit) : Except String Bool := do
  let a := lifted (← value c.input) (.const (.symbol "binder-free")) 2
  let out ← value c.to
  let θ : Subst sig := fun x => if x = c.changed then out else .var x
  let now := θ.applyTerm a
  return modes.map (fun m => test m (fun _ => 4) a a) == c.before &&
    modes.map (fun m => test m (fun _ => 4) now now) == c.after

end StoredComparisonVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected stored comparison suite")
  let s ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= Lean.fromJson? (α := StoredComparisonVectors.Suite))
  if s.version != 1 || s.comparisons.isEmpty || s.scans.isEmpty || s.substitutions.isEmpty || s.graphs.isEmpty || s.paths.isEmpty then
    throw (IO.userError "empty or unsupported suite")
  for c in s.comparisons do unless ← IO.ofExcept (StoredComparisonVectors.pairCase c) do
    throw (IO.userError s!"comparison: {c.name}")
  for c in s.scans do unless ← IO.ofExcept (StoredComparisonVectors.scan c) do throw (IO.userError s!"scan: {c.name}")
  for c in s.substitutions do unless ← IO.ofExcept (StoredComparisonVectors.edit c) do throw (IO.userError s!"substitution: {c.name}")
  for c in s.graphs do unless ← IO.ofExcept (StoredComparisonVectors.graphCase c) do throw (IO.userError s!"graph: {c.name}")
  for c in s.paths do unless ← IO.ofExcept (StoredComparisonVectors.countCase c) do throw (IO.userError s!"path count: {c.name}")
  unless StoredComparisonVectors.contains s.containment do throw (IO.userError "containment: wrong occurrence list")
  IO.println s!"two containment stages, {s.comparisons.length} comparisons, {s.scans.length} ordered scans, {s.substitutions.length} substitutions and {s.graphs.length} graph comparisons passed in three profiles; {s.paths.length} physical/logical path counts passed"
