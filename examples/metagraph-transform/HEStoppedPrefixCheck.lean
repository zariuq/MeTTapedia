import Mettapedia.Languages.MeTTa.SpaceTheory.HEStoppedEquationPrefix
import Lean.Data.Json

/-! Compare the stopped visitor with an independent declaration-order scan.
Run the scan only through the last observed occurrence. A separate control
tries the whole store: it fails at the bounded matcher on a later equation. -/
namespace HEStoppedPrefixCheck
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open Mettapedia.Languages.MeTTa.SpaceTheory
open HEAddressedEquationBranch (Call)
open HEStampedEquationOrigins (Entries Offer)
open EquationVisits

def assert_ (b : Bool) (why : String) : IO Unit := unless b do throw <| IO.userError why
def invoke (q : Atom) : Call := ⟨[],[],Entry.Value.ofAtom q,.symbol "T",Completed.Frame.empty,[]⟩
def hash_ (s : IndexedEquationFrontier.Shape) : Fin 2 := if s.2.2="wanted" then 0 else 1
def eqn (l r : Atom) := Atom.expression [.symbol "=",l,r]
def app (h x : Atom) := Atom.expression [h,x,.symbol "end"]
def present (p : Nat × Offer) := (p.1,p.2.slot,ContextualData.equationWorkData p.2.work)

def inspect_ (es : Entries) (q : Atom) (fuel : Nat) (seen : List Nat) (last : Nat) (count : Nat)
    (ranked : List Nat) (accepted : Bool) (full : Bool) : IO Unit := do
  let c := invoke q
  let f := HEIndexedEmissionVisit.matcher es c [] 0 fuel
  let skip := HEIndexedEmissionVisit.excludes hash_ es q fuel
  let .prefix_ .visitorStop xs := assess es.length f skip seen (.cut .visitorStop (some (last,count)))
    | throw <| IO.userError "the traversal was not an original visitor stop"
  assert_ (xs.map Prod.fst == ranked) "wrong emitted ranks"
  assert_ (HEStoppedEquationPrefix.earlier f skip last seen == accepted) "wrong order/coverage decision"
  let some head := run f seen | throw <| IO.userError "uncovered actual visited candidate"
  let required := HEIndexedEmissionVisit.required (IndexedEquationFrontier.compile hash_ (HEStampedEquationOrigins.space es)) q fuel
  assert_ (HEStoppedEquationPrefix.postedEarlier required seen.contains (head.map Prod.fst) last == accepted)
    "prepared posting disagrees with prefix coverage"
  let expected := run f (List.range (last+1))
  assert_ ((expected.map (List.map present) == some (xs.map present)) == accepted) "wrong original ordered offers"
  assert_ ((HEStampedEquationOrigins.capture es c [] 0 fuel).isSome == full) "unexpected full scan coverage"

def nesting : Nat → Atom
  | 0 => .symbol "end"
  | n+1 => .expression [.symbol "wrap",nesting n]

def actual : IO Unit := do
  let q := app (.symbol "pick") (.symbol "wanted")
  let broad := eqn (app (.var "head") (.symbol "wanted")) (.symbol "answer")
  let exact := eqn q (.symbol "answer")
  let miss := eqn (app (.symbol "pick") (.symbol "other")) (.symbol "unreached")
  let es := [(7,.symbol "meta"),(41,broad),(9,exact),(77,miss),(32,exact)]
  -- Match the source order; high-rank checked misses may be repeated.
  inspect_ es q 32 [3,3] 1 1 [1] true true
  inspect_ es q 32 [3,1] 2 1 [1,2] true true
  -- Same printed body. The earlier unvisited wildcard is not an index exclusion.
  inspect_ es q 32 [] 2 1 [2] false true
  let posted := HEIndexedEmissionVisit.required (IndexedEquationFrontier.compile hash_ (HEStampedEquationOrigins.space es)) q 32
  assert_ (HEStoppedEquationPrefix.postedEarlier posted (fun _ => true) [] 2) "bad origination control"
  let reads := fun (s : List Nat) => (Mettapedia.Machines.ReadOnlyQuery.run s.contains
    (HEStoppedEquationPrefix.coverageQuery 4 posted)).reads
  assert_ (reads [1] == [(1,true),(2,false)] && reads [1,2] == [(1,true),(2,true)]) "wrong number of original checked-rank probes"
  -- Even if all earlier successes were visited, their order can be wrong.
  inspect_ es q 32 [2,1] 4 1 [2,1,4] false true
  -- A later successful occurrence is not an earlier one.
  inspect_ es q 32 [4,1] 2 1 [4,1,2] false true
  let t := nesting 12
  let open_ := eqn (.var "x") (.expression [.symbol "hold",.var "x",.var "private"])
  let deep := eqn t (.symbol "late")
  let guarded : Entries := [(81,.symbol "note"),(42,open_),(53,deep)]
  inspect_ guarded t 6 [] 1 1 [1] true false
  let before : Entries := [(53,deep),(42,open_)]
  inspect_ before t 6 [] 1 1 [1] false false
  IO.println "7 bounded HE controls: missing wildcard, repeated miss, duplicate body, out-of-order success, and unknown before/after stop."

def finite : IO Unit := do
  let options : List (Option (List Nat)) := [none,some [],some [7]]
  let words : List (List Nat) := [[]] ++ [0,1,2].map (·::[]) ++ [0,1,2].flatMap (fun x => [0,1,2].map (fun y => [x,y]))
  let mut total := 0
  let mut pass := 0
  let mut noFull := 0
  for x in options do for y in options do for z in options do
    let f : Blocks Nat := fun n => ([x,y,z][n]?).join
    let skip := fun n => f n == some []
    for seen in words do for i in [:3] do
      let .prefix_ .visitorStop offers := assess 3 f skip seen (.cut .visitorStop (some (i,1))) | continue
      let aperture := run f (List.range (i+1))
      let good := HEStoppedEquationPrefix.earlier f skip i seen
      -- This deliberately complete miss oracle makes the sufficient gate
      -- exact on this finite family, without requiring the suffix to finish.
      assert_ (good == (aperture == some offers)) "finite ranked-prefix control"
      total := total+1
      if good then
        pass := pass+1
        if (run f [0,1,2]).isNone then noFull := noFull+1
  assert_ (0 < noFull && noFull < pass && pass < total) "tests did not distinguish the cases"
  IO.println s!"{total} genuinely stopped finite traversals; {pass} canonical prefixes, {noFull} with no completed full comparison."

structure Native where
  id : String
  layout : String
  visits : List Nat
  offeredRanks : List Nat
  visitorStopped : Bool
  canonical : Bool
  deriving Lean.FromJson

def native (v : Native) : IO Unit := do
  let q := app (.symbol "visit-pick") (.symbol "wanted")
  let mut es : Entries := []
  for (code,rank) in v.layout.toList.zipIdx do
    let body : Atom := .grounded (.int rank)
    let atom ← match code with
      | '.' => pure (.symbol "metadata")
      | 'E' => pure (eqn q body)
      | 'M' => pure (eqn (app (.symbol "visit-pick") (.symbol "other")) body)
      | 'W' => pure (eqn (app (.var "H") (.symbol "wanted")) body)
      | 'O' => pure (eqn (app (.symbol "visit-pick") (.var "X")) body)
      | _ => throw <| IO.userError "unknown fixture declaration"
    es := es ++ [(rank,atom)]
  let some i := v.visits.getLast? | throw <| IO.userError "no actual visit"
  assert_ (v.visitorStopped && v.offeredRanks.getLast? == some i) "no actual stopping emission"
  inspect_ es q 32 v.visits.dropLast i 1 v.offeredRanks v.canonical true
  -- In this specimen ONLY, each original RHS is its rank. The evidence
  -- comes from the two actual callbacks, not a reconstruction from values.
  let f := HEIndexedEmissionVisit.matcher es (invoke q) [] 0 32
  let some offers := run f v.visits | throw <| IO.userError v.id
  for ((rank,o),reported) in offers.zip v.offeredRanks do
    assert_ (rank == reported && o.slot == rank && o.work.body == .grounded (.int reported)) v.id

end HEStoppedPrefixCheck
def main (args : List String) : IO Unit := do
  HEStoppedPrefixCheck.actual
  HEStoppedPrefixCheck.finite
  match args with
  | [] => pure ()
  | ["--native-stdin"] =>
    let input ← (← IO.getStdin).readToEnd
    let samples : List HEStoppedPrefixCheck.Native ← IO.ofExcept (Lean.Json.parse input >>= Lean.fromJson?)
    unless !samples.isEmpty do throw <| IO.userError "no native words"
    samples.forM HEStoppedPrefixCheck.native
    IO.println s!"{samples.length} actual CeTTa visitor stops checked against the bounded HE relation."
  | _ => throw <| IO.userError "expected no arguments or --native-stdin"

