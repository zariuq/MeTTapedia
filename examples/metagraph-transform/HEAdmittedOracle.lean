import Mettapedia.Logic.LP.ProtectedTargetMatching
import Lean.Data.Json

/-! Finite independent reference data for directional HE applications. -/

open Mettapedia.Logic.LP

namespace HEAdmittedOracle

abbrev Sig : LPSignature :=
  { constants := Bool, vars := Nat, functionSymbols := Unit,
    functionArity := fun _ => 2, relationSymbols := Unit, relationArity := fun _ => 0 }

def pair (left right : Term Sig) : Term Sig := .app () ![left, right]

def render (stem : String) : Term Sig → String
  | .var n => "$" ++ stem ++ toString n
  | .const a => if a then "a" else "b"
  | .app _ args => "(pair-data " ++ render stem (args 0) ++ " " ++ render stem (args 1) ++ ")"

def corpus : List (Term Sig) :=
  [.var 0, .var 1, .var 2, .const true, .const false,
   pair (.var 0) (.var 0), pair (.var 0) (.var 1), pair (.var 1) (.var 2),
   pair (.var 1) (.var 0), pair (.const true) (.const false),
   pair (.var 2) (.const true), pair (pair (.var 0) (.var 1)) (.var 0)]

def openRule : Subst Sig := fun n => .var (n + 10)

def caseOf (idx : Nat) (pat subject : Term Sig) : Option Lean.Json := do
  let head := "admitted-vector-" ++ toString idx
  let vars := (List.range 3).filter (fun i => decide (i ∈ pat.freeVars))
  let openPat := openRule.applyTerm pat
  let renderImages (answer : Subst Sig) :=
    vars.map (fun v => render "caller" (answer (v + 10)))
  let rigid := (DirectionalMatching.matchMany [(openPat, subject)]).map renderImages
  let ground := (ProtectedTargetMatching.decideMatch openPat subject).map renderImages
  if rigid != ground then none else
    let ruleHead := "(" ++ head ++ " " ++ render "schema" pat ++ ")"
    let call := "(" ++ head ++ " " ++ render "caller" subject ++ ")"
    let decl := "(=% " ++ ruleHead ++ " (" ++
      String.intercalate " " ("witness" :: vars.map (fun v => "$schema" ++ toString v)) ++ "))"
    let observed := match rigid with
      | none => "[(" ++ call ++ ")]"
      | some images => "[((" ++ String.intercalate " " ("witness" :: images) ++ "))]"
    some <| Lean.Json.mkObj [
      ("rule", Lean.toJson decl), ("call", Lean.toJson ("!(collapse " ++ call ++ ")")),
      ("expected", Lean.toJson observed), ("matches", Lean.toJson rigid.isSome)]

end HEAdmittedOracle

def main : IO Unit := do
  let choices := HEAdmittedOracle.corpus.product HEAdmittedOracle.corpus
  let some rows := choices.zipIdx.mapM
      (fun (item, index) => HEAdmittedOracle.caseOf index item.1 item.2) |
    throw <| IO.userError "protected and ground-target reference observations differ"
  IO.println (Lean.Json.mkObj [("cases", Lean.toJson rows)]).compress
