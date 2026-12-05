import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationEmission
import Mettapedia.Languages.MeTTa.PeTTa.StdLib
import Lean.Data.Json

/-! Inspect a raw atom list captured at the original call boundary. In
this finite symbol-headed fixture bodies print one symbol each. The
boundary projects away neither declaration positions nor multiplicity;
open-frame alignment would require an additional observation. -/
open Lean
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open Mettapedia.Languages.MeTTa.SpaceTheory
open HEAddressedEquationBranch (Call raw)
private def read (s : String) : IO Atom :=
  match Mettapedia.Languages.MeTTa.PeTTa.StdLib.parseAtom (.symbol s) with
  | .ok a => pure a
  | .error _ => throw (IO.userError ("bad structural fixture data "++s))

structure Request where
  declarations : List (Nat × String)
  query : String
  deriving FromJson
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected query-entry snapshots")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let requests ← IO.ofExcept (fromJson? (α:=List Request) json)
  for sample in requests do
    let es ← sample.declarations.mapM fun (slot,text) => do pure (slot,← read text)
    unless (es.map Prod.fst).Pairwise (· < ·) do throw (IO.userError "source not in raw occurrence order")
    let q ← read sample.query
    let call : Call := ⟨[],[],Entry.Value.ofAtom q,.symbol "T",Completed.Frame.empty,[]⟩
    let some offers := HEEquationEmission.captureAtEmission es call [] 0 64
      | throw (IO.userError "incomplete reference matcher is not an empty result")
    let ids ← offers.mapM fun o => do
      let .expression [.symbol "println!",.symbol arg] := o.work.body
        | throw (IO.userError "only reached, ground print bodies are part of this fixture")
      unless es[o.work.position]?==some (o.slot,raw o.work) do throw (IO.userError "mismatched physical declaration")
      let image ← match q with
        | .expression [_,_,.var who] => do
          let some (.symbol value) := o.work.bindings.resolveAtomAux 64 [] (.var who)
            | throw (IO.userError "caller projection not a resolved symbol")
          pure (some value)
        | _ => pure (none : Option String)
      return Json.mkObj [("slot",toJson o.slot),("effect",toJson arg),("caller",toJson image)]
    IO.println (Json.mkObj [("issued",toJson ids)]).compress

