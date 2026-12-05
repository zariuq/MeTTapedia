import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedSaturationRounds
import Mettapedia.GSLT.Causality.SemiringFactRouting
import Lean.Data.Json

/-! Compare full derivation trees, resident scalar rounds, and bounded set
saturation with answers supplied by an independent finite reference. -/
open Lean Mettapedia.GSLT.Causality.ResourceInteraction
open Deltas Deltas.Resident
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedSaturationRounds (guest)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Presence)

structure Clause where
  reads : List Nat
  makes : List Nat
  coefficient : Nat
  deriving FromJson
structure Stage where
  total : List Nat
  delta : List Nat
  visited : List Nat
  steady : Bool
  deriving FromJson
structure Forest where
  old : List (List String)
  newProofs : List (List String)
  deriving FromJson
structure Sample where
  name : String
  size : Nat
  seeds : List (Nat × Nat)
  clauses : List Clause
  stages : List Stage
  forests : List Forest
  reachable : List (List Nat × Bool)
  deriving FromJson

def sys : System Nat where
  Site := Unit
  Instance := fun _ => Clause
  consume _ := 0
  read c := c.reads
  produce c := c.makes
def present : Proofs.Presentation sys where
  args e := e.2.reads
  exact _ := rfl
  makes e := e.2.makes
  ports _ := rfl
def serial : Proofs.Witness Nat → String
  | .seed i w => s!"s{i}:{w}"
  | .fire i j w xs => s!"f{i}.{j}:{w}(" ++ String.intercalate "," (xs.attach.map (fun x => serial x.val)) ++ ")"
termination_by p => sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem x.property) (by simp_wf)
def sorted (xs : List (Proofs.Witness Nat)) := (xs.map serial).mergeSort

def check {w : Nat} (key : Nat → Fin w) (s : Sample) : IO Unit := do
  let keys := List.range s.size
  let es := s.clauses.map (fun c => (⟨(),c⟩ : sys.Entry))
  let weight := fun (e : sys.Entry) => e.2.coefficient
  let tab := prepare sys present key es
  let t : Postings.Cost.Tariff := ⟨1,1,1,1⟩
  let router := Routing.compile sys present key t (fun e => 3 + e.2.reads.length*4 + e.2.makes.length) es
  let start_ : World Nat Nat := .entry (addAll ∅ s.seeds)
  let mut cursor := start_
  let mut firstStop : Option (List Nat) := none
  for (st,n) in s.stages.zipIdx do
    let ids := match cursor with
      | .entry _ => List.range es.length
      | .ready u => (Postings.visits key tab.index (active u)).mergeSort
    unless ids == st.visited do throw (IO.userError s!"{s.name} {n} visited {ids} vs {st.visited}")
    let next := move sys present tab weight cursor
    if let .ready u := cursor then
      for priced in [Routing.step sys present t 1 router weight u,Routing.route sys present false tab weight u] do
        unless keys.map (get priced.old) == keys.map (get next.old) &&
               keys.map (get priced.delta) == keys.map (get next.delta) do
          throw (IO.userError s!"{s.name} {n} route changed a contribution")
    cursor := .ready next
    unless keys.map (value cursor) == st.total && keys.map (get next.delta) == st.delta && steady next == st.steady do
      throw (IO.userError s!"{s.name} {n} wrong resident round")
    if st.steady && firstStop.isNone then firstStop := some st.total
    let (end_,done_) := play sys present tab weight start_ (n+1)
    unless keys.map (value end_) == firstStop.getD st.total && done_ == firstStop.isSome do
      throw (IO.userError s!"{s.name} {n} wrong stop")
  for (f,n) in s.forests.zipIdx do
    let l := Proofs.layers sys present es weight s.seeds n
    for r in keys do
      let old := (f.old[r]?.getD []).mergeSort
      let new_ := (f.newProofs[r]?.getD []).mergeSort
      unless sorted (l.old r) == old && sorted (l.new_ r) == new_ &&
          sorted (Proofs.full sys present es weight s.seeds (n+1) r) == (old++new_).mergeSort do
        throw (IO.userError s!"{s.name} proof history {n} at {r}")
  for ((expected,status),n) in s.reachable.zipIdx do
    let some (result,bit) := guest sys present key es (s.seeds.map Prod.fst) n
      | throw (IO.userError "positive rule declined")
    unless bit == status && keys.filter (fun r => (result r).present) == expected do
      throw (IO.userError s!"{s.name} public set round {n}")

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected finite cases")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let cases ← IO.ofExcept (fromJson? (α := List Sample) json)
  for s in cases do
    check (fun _ => (0 : Fin 1)) s
    check (fun x => (⟨x%7,Nat.mod_lt _ (by decide)⟩ : Fin 7)) s
  IO.println s!"{cases.length} catalogues agree on both hash layouts."

