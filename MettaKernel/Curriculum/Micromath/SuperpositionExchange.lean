import Mettapedia.Logic.TierZero.Adequacy.SuperpositionInterpretation
import Mettapedia.Languages.Micromath.SharedCheckingControls
import Mettapedia.Logic.TierZero.LeastProofSlice
import Lean.Data.Json

/-! Exchange static shared superposition proofs across two interpretations.
The receiver rechecks the returned proof against its own translated axioms
and verifies the origin and ordered references at every source occurrence. -/

namespace SuperpositionExchange
open Lean Mettapedia.Languages.Micromath
open Mettapedia.Logic.TierZero.MetagraphReplay (Vertex Port)
open Mettapedia.Logic.TierZero.Adequacy.SuperpositionInterpretation
abbrev Row := SharedChecking.Node Nat
structure Wire where
  world : Nat
  origin : Nat
  tag : Nat
  parents : List Nat
  symbols : List Nat
  evidence : List Nat
  alternatives : List Nat
  deriving ToJson, FromJson, BEq

def shift : SymbolMap := ⟨fun i => if i < 2 then i else i+1, rfl,rfl⟩
def exchange : SymbolMap := ⟨fun i => if i = 4 then 7 else if i = 7 then 4 else i,rfl,rfl⟩
def both : SymbolMap := ⟨fun i => exchange.map (shift.map i),rfl,rfl⟩
def source := SharedCheckingControls.graph ++ SharedCheckingControls.sharedGraph.map
  (fun r => {r with parents := r.parents.map (· + 6), origin := r.origin+6})
def basis := CheckingControls.seeds ++ [KernelControls.diagonalAnd, KernelControls.firstIdentity]

def tags := [Checking.RuleTag.assumption,.projectionFirst,.projectionSecond,.reflexivity,.substitute1,.substitute2]

def wire (world : Nat) (r : Row) : Wire :=
  let operands := [r.conclusion.out,r.conclusion.f,r.conclusion.x,r.conclusion.y]
  ⟨world,r.origin,tags.idxOf r.witness,r.parents,operands,operands,
    [(r.origin+1) % source.length,r.origin]⟩

def vertex? (s : Wire) : Option (Vertex Nat Claim Checking.RuleTag Nat Symbol) := do
  let [a,b,c,d] := s.symbols | none
  let tag ← tags[s.tag]?
  return ⟨s.world,⟨a,b,c,d⟩,tag,s.origin,
    s.evidence.map Port.evidence ++ s.parents.map Port.premise ++ s.alternatives.map Port.alternative⟩

def checked (f : SymbolMap) (world : Nat) (submitted : List Wire) : Bool := Id.run do
  let some vertices := submitted.mapM vertex? | return false
  let some results := Mettapedia.Logic.TierZero.MetagraphReplay.replay
    (Checking.interface (basis.map (act f))) world ports #[] vertices | return false
  return results.size = source.length && submitted == (source.map (translateRow f)).map (wire world)

def emit : IO Unit := do
  unless (SharedChecking.replay basis source).isSome do throw (IO.userError "source proof refused")
  let slice := Mettapedia.Logic.TierZero.CheckedProofSlice.exportRoot (Checking.interface basis)
  let some (short,root) := slice source 8 | throw (IO.userError "slice dropped a required citation")
  unless root == 2 && short.map (·.origin) == [6,7,8] &&
    short.map (·.parents) == [[],[],[0,1,1,1]] && (SharedChecking.replay basis short).isSome do
    throw (IO.userError "sliced proof changed an ordered occurrence")
  let bad : Row := ⟨symbolEquality 2 3,.reflexivity,[],20⟩
  if (slice (source ++ [bad]) 8).isSome then throw (IO.userError "invalid unused suffix survived")
  let syms := ((source.map (wire 0)).flatMap (·.symbols)).eraseDups
  IO.println (Json.mkObj [("source",toJson (source.map (wire 0))),
    ("first",toJson (syms.map fun i => (i,shift.map i))),
    ("second",toJson ((syms.map shift.map).map fun i => (i,exchange.map i))),
    ("direct",toJson (syms.map fun i => (i,both.map i)))]).compress

def run (args : List String) : IO Unit := do
  match args with
  | ["emit"] => emit
  | ["check",mode,file] =>
    let rows ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson? (α := List Wire))
    let (f,world) ← match mode with
      | "middle" => pure (shift,1) | "target" => pure (both,2) | _ => throw (IO.userError "unknown target theory")
    unless checked f world rows do throw (IO.userError "receiving proof or occurrence comparison failed")
    IO.println s!"accepted {rows.length} shared occurrences"
  | _ => throw (IO.userError "expected emit or check middle|target FILE")
end SuperpositionExchange

def main := SuperpositionExchange.run
