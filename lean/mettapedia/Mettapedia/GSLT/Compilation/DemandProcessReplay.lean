import Mettapedia.GSLT.Compilation.ModuleMoveQuery
import Mettapedia.GSLT.Corpus.Pi
import Mettapedia.GSLT.Corpus.Rho

/-! # Executing the public source modules for ρ and π

Each file is elaborated and compiled once at Proc. For each query, a yes
verdict witnesses the requested move. The next query starts at the
destination that the previous query established. Each table may return
as soon as its answer row appears.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.DemandProcessReplay

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Corpus

private def procSort : TypeExpr := .base "Proc"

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

private def replay (program : ModuleProgram.Output procSort) (start : Pattern)
    (queries : List (String × Pattern × Nat)) : IO Bool := do
  let typed := Mettapedia.GSLT.LanguageDef.WellSorted.checkOpenPatternWellSorted program.entry.language.eraseBinderMetadata
    Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext.empty [] procSort
  unless typed start && queries.all (fun (_,target,_) => typed target) do
    IO.println "A requested process failed admission at Proc"
    return false
  let mut source := start
  for (label, target, fuel) in queries do
    match program.askMove RelationEnv.empty [] source target fuel with
    | .yes => IO.println s!"{label} reached"; source := target
    | .no => IO.println s!"{label} excluded by a completed table"; return false
    | .pending => IO.println s!"{label} pending at fuel {fuel}"; return false
  return true

def run : IO UInt32 := do
  let .ok rhoProgram := ModuleProgram.compileAt RhoCalc.library RhoCalc.module procSort [] |
    IO.println "Rho.module failed its Proc compilation"; return 1
  let .ok piProgram := ModuleProgram.compileAt PiCalc.library PiCalc.module procSort [] |
    IO.println "Pi.module failed its Proc compilation"; return 1
  let rhoMoves ← replay rhoProgram (bag [rhoReceive rhoQuoted, rhoSend])
    [("ρ QuoteDrop",bag [rhoReceive rhoName,rhoSend],60),("ρ COMM",bag [rhoZero],60)]
  let piMoves ← replay piProgram (piPair 0 1)
    [("π exchange",piPair 1 0,110),("π COMM",scope (scope (bag [piZero])),60)]
  return if rhoMoves && piMoves then 0 else 1

end Mettapedia.GSLT.Compilation.DemandProcessReplay

def main : IO UInt32 := Mettapedia.GSLT.Compilation.DemandProcessReplay.run
