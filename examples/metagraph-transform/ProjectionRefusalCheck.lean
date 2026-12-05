import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionCapacityFault

/-! Run actual guarded bag transitions with a history-dependent private
buffer. Keys in the fixture name ground atoms; expected bags retain copies. -/
namespace ProjectionRefusalCheck
open Lean
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Metagraph
abbrev BagData := List (Nat × Nat)
def decode (arity : Nat) (xs : BagData) : Except String (List Nat) := do
  for (i,n) in xs do
    if i ≥ arity || n == 0 then throw "invalid counted atom"
  return xs.flatMap fun (i,n) => List.replicate n i
structure Rule where
  take : BagData
  make : BagData
  deriving FromJson
structure Recovery where
  fuel : Nat
  cut : String
  states : Nat
  totalWork : Nat
  terminals : List BagData
  deriving FromJson
structure Check where
  fuel : Nat
  growth : Nat
  cut : String
  states : Nat
  work : Nat
  terminals : List BagData
  repairs : Option (List Recovery)
  deriving FromJson
structure Program where
  name : String
  atoms : List String
  input : BagData
  rules : List Rule
  halt : List Nat
  checks : List Check
  deriving FromJson
structure Suite where
  version : Nat
  programs : List Program
  deriving FromJson
def check (p : Program) : Except String Unit := do
  let arity := p.atoms.length
  unless p.atoms.Nodup && !p.checks.isEmpty && p.halt.all (· < arity) do
    throw "invalid program"
  let rs ← p.rules.mapM fun r => do
    return (⟨⟨← decode arity r.take,[],[],← decode arity r.make⟩,.yes⟩ : StableCountRuns.Law Nat)
  let seed ← decode arity p.input
  let f := Search.StructuralBreadthFirst.start (seed.mergeSort)
  let halt := fun (xs : List Nat) => p.halt.any (· ∈ xs)
  for c in p.checks do
    let deny := if c.growth == 0 then none else some c.growth
    let read := ProjectionCapacityFault.read 64 deny ProjectedBagExploration.singletonForm
      halt (ProjectedBagExploration.guarded rs)
    let obs := AcknowledgedExploration.run read c.fuel f (ProjectionCapacityFault.empty Nat)
    let cut := match obs.cut with
      | .finished _ => "finished" | .budget _ => "budget" | .refused _ => "refused"
    let want ← c.terminals.mapM fun xs => return (← decode arity xs).mergeSort
    unless cut == c.cut && obs.frontier.seen.card == c.states && obs.work == c.work &&
        obs.frontier.terminals == want do
      throw s!"{p.name}, fuel={c.fuel} deny={c.growth}: {cut}, states={obs.frontier.seen.card}, work={obs.work}, terminals={obs.frontier.terminals}"
    for r in c.repairs.getD [] do
      unless cut == "refused" do throw "rebuilding requires a refused view"
      let clean := ProjectionCapacityFault.read 64 none ProjectedBagExploration.singletonForm
        halt (ProjectedBagExploration.guarded rs)
      let later := AcknowledgedExploration.run clean r.fuel obs.frontier (ProjectionCapacityFault.empty Nat)
      let want ← r.terminals.mapM fun xs => return (← decode arity xs).mergeSort
      let stop := match later.cut with
        | .finished _ => "finished" | .budget _ => "budget" | .refused _ => "refused"
      unless stop == r.cut && later.frontier.seen.card == r.states &&
          obs.work + later.work == r.totalWork && later.frontier.terminals == want do
        throw s!"{p.name}: wrong rebuilt frontier or lost charge"
end ProjectionRefusalCheck

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected projection-refusal fixtures")
  let s ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= Lean.fromJson? (α := ProjectionRefusalCheck.Suite))
  unless s.version == 1 && !s.programs.isEmpty do throw (IO.userError "empty or unsupported suite")
  for p in s.programs do IO.ofExcept (ProjectionRefusalCheck.check p)
  let checks := s.programs.flatMap (·.checks)
  IO.println s!"{checks.length} projection-refusal observations and {(checks.map (fun c => (c.repairs.getD []).length)).sum} fresh-view recovery cases passed"
