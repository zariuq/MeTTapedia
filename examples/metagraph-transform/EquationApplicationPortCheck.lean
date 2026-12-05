import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStoredApplicationHost
import Lean.Data.Json

/-! Exercise the selected declarations and the actual application wire.
The host evaluator still owns demand, effects and ordering of execution. -/
open Lean
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.OSLFCore.Bridge.GroundData (encode decode)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.SpaceTheory

private def sym := Atom.symbol
private def var_ := Atom.var
private def box := Atom.expression
private def head := "branch"
private def eqn (xs : List Atom) (body : Atom) := box [sym "=",box (sym head ::xs),body]
private def text (n : String) := encode (.grounded (.string n))
private def observed (atoms : List Atom) (args : List Atom) :=
  let wire := [text head,encode (box args),encode (sym "unbound-port")]
  (PeTTaStoredApplicationHost.answer atoms wire).filterMap fun row =>
    row[2]?.bind fun field => (decode field).bind ConfigurationEncoding.readControl

def main : IO Unit := do
  let pair := eqn [box [sym "cons",var_ "x",var_ "xs"]] (var_ "x")
  let literal := eqn [sym "a"] (sym "exact")
  let atoms := [literal,sym "metadata",pair,literal]
  let check_ := fun (name : String) (ok : Bool) => unless ok do throw (IO.userError name)
  let controls := fun (c : List Eval.Control) => c.map ConfigurationEncoding.controlData
  let hits := PeTTaStoredApplication.hits atoms head [sym "a"]
  check_ "literal duplicate occurrence IDs" (hits.map (·.id) == [0,3])
  let compare_ := fun (s : List Atom) (args : List Atom) (expected : Eval.Control) =>
    decide (controls (observed s args) = controls [expected])
  check_ "duplicate body" (compare_ atoms [sym "a"] (.sequence [.evaluate [] (sym "exact"),.evaluate [] (sym "exact")] []))
  check_ "one argument uses the list view" ((PeTTaStoredApplication.hits atoms head [box [sym "a",sym "b"]]).map (·.id) == [2])
  check_ "same arity but no matching pattern" (compare_ atoms [sym "b"] (.sequence [] []))
  check_ "too few inputs" (compare_ atoms [] (.returned [Eval.partialValue head []]))
  check_ "too many inputs" (compare_ atoms [sym "a",sym "b"] (.fault (.overApplication head [1] 2)))
  check_ "no declaration at application port" (compare_ [] [sym "a"] (.returned [Eval.partialValue head [sym "a"]]))
  check_ "empty argument list matches a nullary rule" (compare_ [eqn [] (sym "ok")] [] (.sequence [.evaluate [] (sym "ok")] []))
  let repeated := [eqn [var_ "x",var_ "x"] (var_ "x")]
  check_ "repeated binder disagreement" (compare_ repeated [sym "a",sym "b"] (.sequence [] []))
  check_ "malformed argument payload" ((PeTTaStoredApplicationHost.answer atoms [text head,encode (sym "bad"),text "out"]).isEmpty)
  check_ "malformed head" ((PeTTaStoredApplicationHost.answer atoms [encode (sym head),encode (box []),text "out"]).isEmpty)
  check_ "missing wire port" ((PeTTaStoredApplicationHost.answer atoms [text head,encode (box [])]).isEmpty)
  IO.println "12 physical PeTTa application-port controls passed (selection, classified absence and malformed requests)"
