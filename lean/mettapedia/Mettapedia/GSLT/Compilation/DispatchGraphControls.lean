module

public import Mettapedia.GSLT.Compilation.DispatchGraphQueries
public meta import Mettapedia.GSLT.Compilation.DispatchGraphQueries
public import Mettapedia.GSLT.Compilation.DispatchRunControls
public meta import Mettapedia.GSLT.Compilation.DispatchRunControls

/-! # A guard that may proceed or wait forever

Both programs in each comparison pass the public module generator. Pairing
one guest declaration with the other's emitted code exercises the comparison
on an incorrect lowering as well as a faithful one.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchGraphObservations.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open DispatchRunRefinement (Budget guest)
open AuthoredDispatchMachine (modeName)
open GuardedResolution.DispatchMachine (Mode)
open ServiceReplyGraph (Summary)
open DispatchSourceResolution (Result)

private def term (op : String) : Pattern := .apply op []
private def program (entry : String) (mode : Mode := .immediate) :=
  let input := {DispatchRunRefinement.Controls.EffectfulDispatch.module with entry := some ([entry],[])}
  let control := "(dispatch (arms \"Draft\" \"Offer\") (effects " ++ modeName mode ++ "))"
  (DerivedEvaluator.compile [] input control []).toOption

private def comparison (src target initial : String) (mode : Mode := .immediate) (b : Budget := ⟨1,4,50⟩) := do
  let declared ← program src mode
  let .dispatch d := declared.boundary | none
  let emitted ← if src == target then some declared else program target mode
  let tested := {emitted with boundary := .dispatch d}
  let c ← compareGraphs tested RelationEnv.empty b (term initial)
  return (agrees tested d c,c.source.replies.card,c.emitted.replies.card,c.source.total,c.emitted.total)

#guard comparison "Cycling" "Cycling" "Clean" = some (true,1,1,false,false)
#guard comparison "Cycling" "Cycling" "Written" = some (true,1,1,true,true)
#guard comparison "Cycling" "Trials" "Clean" = some (false,1,1,false,true)
#guard comparison "Trials" "Branching" "Clean" = some (false,1,2,true,true)
#guard comparison "Branching" "Branching" "Clean" = some (true,2,2,true,true)
#guard comparison "ForkTrial" "ForkTrial" "Clean" .speculative = some (true,2,2,true,true)
#guard comparison "Cycling" "Cycling" "Clean" .immediate ⟨1,4,1⟩ = none
#guard comparison "Cycling" "Cycling" "Clean" .immediate ⟨0,4,50⟩ = none

private def positive (entry : String) (budget : Nat) (answer : String) := do
  let out ← program entry
  let .dispatch d := out.boundary | none
  let wanted : Result := (.commit "Offer" (term answer),term "Written")
  return DispatchPositiveSearch.ask (guest d RelationEnv.empty) d.declaration.arms (term "Clean") (· == wanted) budget

#guard positive "Cycling" 0 "ReadWritten" = some .pending
#guard positive "Cycling" 1 "ReadWritten" = some .yes
#guard positive "Cycling" 3 "ReadClean" = some .pending
#guard positive "Branching" 1 "ReadClean" = some .yes
#guard positive "Branching" 1 "ReadWritten" = some .yes
end Mettapedia.GSLT.Compilation.DispatchGraphObservations.Controls
