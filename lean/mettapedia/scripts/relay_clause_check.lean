import Mettapedia.Languages.MeTTa.Relay.ClauseExclusion
import Lean.Data.Json

/-!
One article per line: closed clause input and an address program, finite
function and predicate tables, or a complete family of failed assignments. JSON arrays encode applications,
strings encode atoms, including the decimal ordinals. This transport is
not the parser for the original problem file.
-/

open Mettapedia.Logic.LP.ClauseModels.Addressed
open Mettapedia.Languages.MeTTa.Relay.ClauseArticle

private abbrev J := Lean.Json

private def elements : J → Option (List J)
  | .arr xs => some xs.toList
  | _ => none

private def atom : J → Option String
  | .str name => some name
  | _ => none

private def value (x : J) : Option Nat := do
  let s ← atom x
  let n ← s.toNat?
  guard (s == toString n)
  return n

private def tagged {α : Type} (decode : J → Option α) (m : J) :
    Option (List (String × α)) := do
  (← elements m).mapM fun entry => do
    let [f,v] ← elements entry | none
    return (← atom f,← decode v)

private def termAt : Nat → J → Option Expr
  | 0, _ => none
  | _, .str s => some (.node s [])
  | k+1, .arr xs => do
    match xs.toList with
    | [.str "idx",i] => return .slot (← value i)
    | .str f :: args => return .node f (← args.mapM (termAt k))
    | _ => none
  | _, _ => none

private def openRow : Nat → J → Option (List J)
  | 0, body => elements body
  | n+1, body => do
    let [.str "lam",inner] ← elements body | none
    openRow n inner

private def choice (left right : String) (s : J) : Option Bool := do
  let name ← atom s
  if name == left then return false
  if name == right then return true
  none

private def readClause (fuel : Nat) (line : J) :
    Option (Nat × List (Bool × Expr)) := do
  let [.str "Contextual",size,body] ← elements line | none
  let k ← value size
  let lits ← openRow k body
  let row ← lits.mapM fun l => do
    let [sign,e] ← elements l | none
    return (← choice "Neg" "Pos" sign, ← termAt fuel e)
  return (k,row)

private def reverseSide := choice "forward" "backward"

private def command (row : J) : Option Instruction := do
  match ← elements row with
  | [.str "Resolve", a, i, b, j] =>
    return .resolve (← value a) (← value i) (← value b) (← value j)
  | [.str "Delete", a, i] => return .delete (← value a) (← value i)
  | [.str "Factor", a, i, j] => return .factor (← value a) (← value i) (← value j)
  | [.str "Merge", a, i, side, j, other] =>
    return .merge (← value a) (← value i) (← reverseSide side) (← value j) (← reverseSide other)
  | [.str "Super", order, a, i, side, b, j, path] =>
    -- The logical check is independent of the search ordering.
    guard (["either","decreasing"].contains (← atom order))
    return .superpose (← value a) (← value i) (← reverseSide side)
      (← value b) (← value j) (← (← elements path).mapM value)
  | _ => none

private def counter (row : J) : Option Cover.Against := do
  let [.str "Against",n,r,c,values] ← elements row | none
  return ⟨← value n, ← value r, ← value c, ← (← elements values).mapM value⟩

private def checkArticle (line : String) : Option Bool := do
  let j ← (Lean.Json.parse line).toOption
  let [inputs,evidence] ← elements j | none
  let [.str "Inputs",alphabet,rows] ← elements inputs | none
  let [.str "Signature",ops,tests] ← elements alphabet | none
  let d : Alphabet := ⟨← tagged value ops, ← tagged value tests⟩
  let cs ← (← elements rows).mapM (readClause line.utf8ByteSize)
  match ← elements evidence with
  | [.str "Proof",steps] => return refutes d cs (← (← elements steps).mapM command)
  | [.str "Cover",rows] =>
    return Cover.verify d cs (← (← elements rows).mapM counter).toArray
  | [.str "Model",size,fs,ps] =>
    let ops ← tagged (fun vs => do (← elements vs).mapM value) fs
    let preds ← tagged (fun vs => do (← elements vs).mapM (choice "False" "True")) ps
    return satisfies d cs ⟨← value size,ops,preds⟩
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println <| match checkArticle line with
      | some true => "Accepted"
      | some false => "Rejected"
      | none => "Malformed"
