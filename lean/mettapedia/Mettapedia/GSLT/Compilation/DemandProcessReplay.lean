import Mettapedia.GSLT.Compilation.CompiledDemandRunner
import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus
import Mettapedia.GSLT.Corpus.Rho

/-!
# Executable controls for the compiled process calculi

The ρ control asks for QuoteDrop and then the communication separately.
The π control checks the swapped intermediate before asking for COMM.
These are bounded positive replays of the real emitted clauses. The π
presentation carries the core binding declaration used by its compilation
theorem.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DemandProcessReplay

open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus (piDeclaredCanonical)
open Mettapedia.GSLT.Compilation.DemandCompletion (runFrom)
open Mettapedia.GSLT.Corpus (rho)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

private def rhoZero : Pattern := .apply "PZero" []
private def rhoName : Pattern := .apply "NQuote" [rhoZero]
private def rhoReceive (channel : Pattern) : Pattern := .apply "PInput" [channel, .lambda none rhoZero]
private def rhoSend : Pattern := .apply "POutput" [rhoName, rhoZero]
private def rhoQuoted : Pattern := .apply "NQuote" [.apply "PDrop" [rhoName]]
private def bag (parts : List Pattern) : Pattern := .collection .hashBag parts none
private def piZero : Pattern := .apply "PiNil" []
private def scope (process : Pattern) : Pattern := .apply "PiNu" [.lambda none process]

private def piPair (channel datum : Nat) : Pattern :=
  scope (scope (bag [.apply "PiInp" [.bvar channel, .lambda none piZero],
    .apply "PiOut" [.bvar channel, .bvar datum]]))

private def replay (language : LanguageDef) (label : String) (first last : Pattern) (limit : Nat) : IO Bool := do
  let canonical := language.eraseBinderMetadata
  let .ok clauses := EquationRules.clausesOf canonical [] | do
    IO.println s!"{label} was refused by the compiler"
    return false
  let input := EquationRules.placeRow [] (.base "Proc") first
  let output := EquationRules.placeRow [] (.base "Proc") last
  let goal := answer EquationRules.moveRelation input output
  let source := DemandPremises.source RelationEnv.empty canonical
  let rules := DemandRunner.readRules clauses EquationRules.moves
  let mut rows := [current input]
  for stage in List.range limit do
    match runFrom source rules 1 stage rows with
    | .complete final =>
        let found := final.contains goal
        IO.println s!"{label} completed at {stage} with target present = {found}"
        return found
    | .pending _ next =>
        if next.contains goal then
          IO.println s!"{label} reached at {stage + 1} with {next.length} rows"
          return true
        rows := next
  IO.println s!"{label} pending at {limit} with {rows.length} rows"
  return false

def run : IO UInt32 := do
  let rhoEquation ← replay rho "ρ QuoteDrop" (bag [rhoReceive rhoQuoted, rhoSend])
    (bag [rhoReceive rhoName, rhoSend]) 60
  let rhoComm ← replay rho "ρ COMM" (bag [rhoReceive rhoName, rhoSend]) (bag [rhoZero]) 60
  let piEquation ← replay piDeclaredCanonical "π exchange" (piPair 0 1) (piPair 1 0) 110
  let piComm ← replay piDeclaredCanonical "π COMM" (piPair 1 0) (scope (scope (bag [piZero]))) 60
  return if rhoEquation && rhoComm && piEquation && piComm then 0 else 1

end Mettapedia.GSLT.Compilation.DemandProcessReplay

def main : IO UInt32 := Mettapedia.GSLT.Compilation.DemandProcessReplay.run
