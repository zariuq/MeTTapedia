import TCalcSpec.Sets
import TCalcSpec.Text

/-! Independently check the reference receipt of the authored `check-hypotheses`
admission, including each provider return and the occurrence that was made. -/

set_option autoImplicit false

open TCalcSpec (Term)
open TCalcSpec.Sets (mem_removeC removeC setC setMembers setOf setTerm singletonOf unionOf)

private structure Command where
  key : Term
  left : Term
  right : Term
  removed : Term
  wanted : Term

private def command : Term → Except String Command
  | .app "arguments" [key, left, right, removed, wanted] => .ok ⟨key, left, right, removed, wanted⟩
  | _ => throw "malformed hypotheses command"

private structure Computation where
  name : String
  input : Term
  output : Term
  evidence : Term
  deriving DecidableEq

private def computation : Term → Except String Computation
  | .app name [input, output, evidence] => .ok ⟨name, input, output, evidence⟩
  | _ => throw "malformed provider receipt"

private def args (items : List Term) : Term := .app "arguments" items

private def observed (name : String) (input output : List Term) : Computation :=
  ⟨name, args input, args output, args input⟩

private structure Checked (request : Command) (published : Term) where
  remaining : List Term
  result : published = .app "proved" [request.key, setTerm remaining]
  removed : request.removed ∉ remaining

private def check (request : Command) (published : Term) (uses : List Computation) :
    Except String (Checked request published) := do
  let some joined := unionOf request.left request.right | throw "union inputs must be sets"
  let some members := setMembers joined | throw "union must have members"
  unless decide (request.removed ∈ members) do throw "the requested member is absent"
  let member := request.removed
  let remaining := removeC member (setC members)
  let rest := setTerm remaining
  unless setOf request.wanted = some rest do throw "the claimed remainder differs"
  let expected := [observed "union-of" [request.left, request.right] [joined],
    observed "member-of" [member, joined] [], observed "singleton-of" [member] [singletonOf member],
    observed "remove-of" [member, joined] [rest], observed "set-of" [request.wanted] [rest]]
  unless uses = expected do throw "the provider calls or returns differ from the written premises"
  if h : published = .app "proved" [request.key, rest] then
    return ⟨remaining, h, fun present => (mem_removeC.mp present).2 rfl⟩
  else throw "publication changed the prepared atom"

def main (arguments : List String) : IO Unit := do
  let [path] := arguments | throw (IO.userError "expected the reviewed reference admission file")
  let contents ← IO.FS.readFile path
  let .ok [.form (.app "reference-admission" [.app "command" [input], .app "published" [published],
    .app "computations" computations])] := TCalcSpec.Text.readFile contents
    | throw (IO.userError "invalid reference admission file")
  let request ← IO.ofExcept (command input)
  let uses ← IO.ofExcept (computations.mapM computation)
  let checked ← IO.ofExcept (check request published uses)
  let first :: later := uses | throw (IO.userError "expected a union receipt")
  let forged := {first with output := args []}
  if (check request published (forged :: later)).isOk then
    throw (IO.userError "accepted an altered union result")
  if (check request published uses.reverse).isOk then
    throw (IO.userError "accepted reordered computed premises")
  if (check request (.app "proved" [request.key, request.wanted]) uses).isOk then
    throw (IO.userError "accepted a different occurrence than the one the firing made")
  IO.println s!"Lean replayed {uses.length} reviewed reference computations and checked the {checked.remaining.length}-member publication."

#print axioms check
