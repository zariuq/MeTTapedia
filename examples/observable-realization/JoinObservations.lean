import Mettapedia.Machines.Specialization.JoinTreeObservation

/-! Compare the existing ordered semijoin plan to enumeration and an
independent rectangular count. The separator is the provider. -/

open Mettapedia.Machines.Specialization OrderedJoinTree

namespace Panels

abbrev Row := Nat × Nat

def buckets : PathJoin.Tables Nat Row := PathJoin.functional

def providers := 8
def fields := 6

/-- IDs 0 through 7 name the membership of the provider. The remaining
IDs name individual row occurrences, indexed by field, provider, copy. -/
def token (k site i copies : Nat) := providers + (k * providers + site) * copies + i

def observations (k copies : Nat) : List Row :=
  (List.range providers).flatMap fun site =>
    (List.range copies).map fun i => (token k site i copies,site)

def panel (copies : Nat) : Input Nat Row :=
  let children := (List.range fields).foldr (fun k cs =>
    Forest.cons Prod.snd (.node (Prod.snd,observations k copies) .nil) cs) Forest.nil
  .node (fun _ => 0,(List.range providers).map fun site => (site,site)) children

def uses (row : Row) : List Nat := [row.1]

def cuts (copies : Nat) : List (Finset Nat) :=
  [∅,{0},{token 0 0 0 copies},{token 0 0 0 copies,token 5 1 0 copies},
   {0,token 2 0 0 copies},{token 3 2 0 copies,token 5 2 0 copies},
   (List.range copies).foldl (fun s i => insert (token 4 5 i copies) s) ∅,
   Finset.range providers]

def expected (copies : Nat) (cut : Finset Nat) :=
  ((List.range providers).map fun site =>
    if site ∈ cut then 0 else
      ((List.range fields).map fun k =>
        (List.range copies).countP fun i => token k site i copies ∉ cut).prod).sum

def run (copies : Nat) : IO Unit := do
  let tree := panel copies
  let raw := enumerate referenceBucket tree 0
  let (prepared,work) := prepare buckets tree
  let proofs := enumerate buckets.read prepared 0
  if raw != proofs then throw <| IO.userError "prepared rows changed order or witness identity"
  let mut answers := #[]
  for r in cuts copies do
    let grouped := survivors buckets uses prepared 0 r
    let actual := proofs.countP fun path => path.all fun row => decide (row.1 ∉ r)
    if actual != grouped || actual != expected copies r then
      throw <| IO.userError s!"wrong count at {copies} copies, withdrawal {r.sort}"
    answers := answers.push actual
  let rows := providers * (fields * copies + 1)
  IO.println s!"copies per field {copies}: {rows} rows; prepare work {work}; {proofs.length} proofs; {answers}"

end Panels

def main : IO Unit := do
  for n in [1,2,3,4] do Panels.run n
