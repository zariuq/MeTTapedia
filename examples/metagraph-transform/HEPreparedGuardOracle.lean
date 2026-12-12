import Mettapedia.Logic.LP.PreparedGuardEvidence
import Lean.Data.Json

/-! Independent signed-integer inputs and answers for the prepared-cursor
fixture. The native test reads the exported data, not this executable. -/

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.PreparedGuardEvidence

namespace HEPreparedGuardOracle

abbrev Sig : LPSignature :=
  { constants := Int, vars := Nat, functionSymbols := Unit,
    functionArity := fun _ => 0, relationSymbols := Unit, relationArity := fun _ => 0 }

def operands : List Int :=
  [-9223372036854775808, -9007199254740993, -1, 0, 1,
    9007199254740992, 9007199254740993, 9223372036854775807]

def answers (strict : Bool) (x y : Int) : List String := Id.run do
  let pattern : List (Term Sig × Term Sig) := [(.var 0,.const x),(.var 1,.const y)]
  let some subst := DirectionalMatching.matchMany pattern | return []
  let first : Guard Nat := ⟨if strict then .lt else .le,.argument 0,.argument 1,true⟩
  let second : Guard Nat := ⟨if strict then .gt else .ge,.argument 0,.argument 1,false⟩
  let arms := [(first,"kept",false),(second,"other",true)]
  return arms.filterMap fun (guard,head,flip) => do
    let word ← read (σ := Sig) some subst guard
    if word.passes then
      let a := if flip then word.right else word.left
      let b := if flip then word.left else word.right
      some s!"({head} {a} {b})"
    else none

def caseOf (i : Nat) (strict : Bool) (x y : Int) : Lean.Json :=
  let head := if strict then "attempt-host" else "attempt-nonstrict"
  Lean.Json.mkObj [
    ("name",Lean.toJson s!"signed-{i}"),
    ("call",Lean.toJson s!"({head} {x} {y})"),
    ("answers",Lean.toJson (answers strict x y))]

end HEPreparedGuardOracle

def main : IO Unit := do
  let pairs := HEPreparedGuardOracle.operands.product HEPreparedGuardOracle.operands
  let inputs := [true,false].flatMap fun strict => pairs.map (strict, ·)
  let cases := inputs.zipIdx.map fun ((strict,x,y),i) => HEPreparedGuardOracle.caseOf i strict x y
  IO.println (Lean.Json.mkObj [("cases",Lean.toJson cases)]).compress
