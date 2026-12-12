import Mettapedia.Logic.LP.ProjectedUnifierWords
import Lean.Data.Json

/-! Independent finite two-sided opening data for HE. Each side is open
and uses its own variable identities; the corpus excludes occurs loops. -/

open Mettapedia.Logic.LP

namespace HEBothOpenOracle

abbrev Sig : LPSignature :=
  { constants := Bool, vars := Nat, functionSymbols := Unit,
    functionArity := fun _ => 2, relationSymbols := Unit, relationArity := fun _ => 0 }

def pair (left right : Term Sig) : Term Sig := .app () ![left, right]

def render (stem : String) : Term Sig → String
  | .var n => "$" ++ stem ++ toString n
  | .const a => if a then "a" else "b"
  | .app _ args => "(pair-data " ++ render stem (args 0) ++ " " ++ render stem (args 1) ++ ")"

def inputs : List (Term Sig) :=
  [.var 0, .var 1, .var 2,
   pair (.var 0) (.var 0), pair (.var 0) (.var 1), pair (.var 1) (.var 2),
   pair (.var 1) (.var 0), pair (.const true) (.var 0),
   pair (.var 0) (.const false), pair (.var 2) (.const true),
   pair (.const false) (.var 0), pair (.var 1) (.const true)]

def openRule : Subst Sig := fun n => .var (n + 10)

def caseOf (index : Nat) (written subject : Term Sig) : Lean.Json := Id.run do
  let head := "both-open-vector-" ++ toString index
  let schema := openRule.applyTerm written
  let names := (List.range 3).filter (fun i => decide (i + 10 ∈ schema.freeVars))
  let right := names.foldr (fun i rest => pair (.var (i + 10)) rest)
    (pair (.var 42) (.var 42))
  let caller : List Nat := [0, 1, 2]
  let vars := String.intercalate " " (caller.map fun i => "$caller" ++ toString i)
  let call := "(" ++ head ++ " " ++ render "caller" subject ++ ")"
  let rule := "(= (" ++ head ++ " " ++ render "schema" schema ++ ") " ++ render "schema" right ++ ")"
  let guest := "!(collapse (let $body " ++ call ++ " (quote (seen " ++ vars ++ " $body))))"
  let answer := unifyTotal [(schema, subject)]
  let row := match answer with
    | none => "(seen " ++ vars ++ " " ++ call ++ ")"
    | some theta =>
      let word := (ProjectedUnifierWords.observation caller right).map theta.applyTerm
      "(seen " ++ String.intercalate " " (word.map (render "image")) ++ ")"
  return Lean.Json.mkObj [
    ("rule", Lean.toJson rule), ("call", Lean.toJson guest), ("matches", Lean.toJson answer.isSome),
    ("expected", Lean.toJson ("((quote " ++ row ++ "))"))]

end HEBothOpenOracle

def main : IO Unit := do
  let pairs := HEBothOpenOracle.inputs.product HEBothOpenOracle.inputs
  let cases := pairs.zipIdx.map fun (p, i) => HEBothOpenOracle.caseOf i p.1 p.2
  IO.println (Lean.Json.mkObj [("cases", Lean.toJson cases)]).compress
