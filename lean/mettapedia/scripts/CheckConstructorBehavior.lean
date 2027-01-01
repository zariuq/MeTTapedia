import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.Compilation.Correctness.BehavioralFamilies
import Mettapedia.GSLT.Compilation.Correctness.ConstructorInvariants

/-!
Run with CETTA_ROOT set to the CeTTa checkout. Read the actual grammar
tree of the growing stages. Compare observable classes on the original
declarations and run one of the translated calls under two binders.
-/

set_option autoImplicit false

namespace CheckConstructorBehavior

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness
open ConstructorBehavior

def roots : List Key := [("Start",1),("Begin",1),("Middle",1)]

def load (src : Module) (name : String) : IO LanguageDef.Source := do
  match elaborateTheoryAuthored [] src [name] with
  | .error e => throw (IO.userError s!"{name} {repr e}")
  | .ok lang => pure lang

def render : Pattern → Except String String
  | .apply f xs => do
    let args ← xs.mapM fun t => do pure (" " ++ (← render t))
    return "(" ++ (Lean.toJson f).compress ++ String.join args ++ ")"
  | .lambda _ t => do return "(lam " ++ (← render t) ++ ")"
  | .bvar i => pure ("^" ++ toString i)
  | _ => throw "expected a closed constructor term"

def inspect : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let tree ← CheckJudgmentSources.readTree root (root / "tests" / "tcalc" / "stage_search.module")
  let src ← IO.ofExcept (LbnfDecode.decode tree)
  for name in ["Growing", "Loops", "Inspecting", "Redundant", "PayloadChanges", "Crosses"] do
    let l ← load src name
    let uniform := certified l roots
    let stable := respects l roots
    let status := if uniform && stable then
        if compare l roots ("Start",1) ("Begin",1) then "same" else "different"
      else "inspect"
    IO.println s!"classes {name} {l.rewrites.length} {status}"
  let growing ← load src "Growing"
  let loops ← load src "Loops"
  let inspecting ← load src "Inspecting"
  let crossing ← load src "Crosses"
  let single := [("Start",1)]
  let withSeed := ("Seed",0) :: single
  unless ConstructorInvariants.closed growing single && respects growing single &&
      !(ConstructorInvariants.closed inspecting single) &&
      ConstructorInvariants.closed inspecting withSeed && respects inspecting withSeed &&
      ConstructorInvariants.closed crossing single && !(respects crossing single) do
    throw (IO.userError "the local invariant must account for both rewrites and equations")
  IO.println "separation Growing Inspecting without Crosses"
  let toBegin := fun k : Key => if k.1 = "Start" then ("Begin",k.2) else k
  let toReady := fun k : Key => if k.1 = "Begin" then ("Ready",k.2) else k
  let larger := ("Ready",1) :: ("Seed",0) :: roots
  unless certified growing roots && respects growing roots &&
      certified loops larger && respects loops larger do
    throw (IO.userError "the constructor family is no longer closed")
  unless preserves growing loops roots larger toBegin && !(preserves growing loops roots larger toReady) do
    throw (IO.userError "unexpected result for the two operation images")
  let p := Pattern.apply "Start" [.apply "Box" [.lambda (some "original") (.bvar 0)]]
  let image := PresentedCalls.code Engine.RelationEnv.empty growing
  let next := ListedExecution.endpoints (fun x => [x]) image 1 p
  let [step] := next | throw (IO.userError "expected one step from Start")
  let expected := Pattern.apply "Start" [.apply "Box" [.lambda (some "v")
    (.apply "Box" [.lambda (some "original") (.bvar 0)])]]
  unless step == expected do throw (IO.userError "a binder name or use changed")
  IO.println s!"next {← IO.ofExcept (render step)}"

#eval inspect

end CheckConstructorBehavior
