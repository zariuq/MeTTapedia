module

import Mettapedia.Tools.Formats.MeTTa.KernelArticle
meta import Mettapedia.Tools.Formats.MeTTa.KernelArticle

/-!
Test a target interpretation which has the intended induction type and
agrees at all closed numerals, but does not reduce by the requested open
successor equation. The alternative lives only in this test environment.
-/

open Lean
open Mettapedia.Validation.MeTTa.Relay
open KernelReplay PairedFields
open Mettapedia.Tools.Formats.MeTTa.KernelArticle
open Mettapedia.Languages.MeTTa.Relay

/-- At successor, ignore the recursive hypothesis and re-evaluate the
predecessor using the ordinary recursor. -/
private def alternative (start : Environment) : KernelReplay.Result Unit := do
  let .ok (_, .family d) := reader.row {} natural | throw "numeral family"
  let env ← family (← basis start) d
  let n := source d.name
  let v := Level.param `v
  let some op := InductionPrinciple.principle d 0 | throw "induction type"
  let T ← methodType v 0 {env} op
  let mut context := #[]
  let mut result := T
  for _ in [:4] do
    let (A,B) ← pi result
    let x := fresh `arg context A
    context := context.push x
    result := B.instantiate1 x.var
  let [P,z,s,t] := (context.map Binder.var).toList | throw "arity"
  let recFn := mkConst (.str n "rec") [v.succ]
  let base := mkApp2 recFn P z
  let m := mkFVar ⟨`argN⟩
  let step := close #[⟨m,mkConst n⟩,⟨mkFVar ⟨`unused⟩,mkApp P m⟩]
    (mkApp2 s m (mkApp2 base s m)) true
  let body := close context (mkApp2 base step t) true
  let changed ← introduceChecked env (adapterName n) T body [`v]
  let succ := mkConst (source `succ)
  let zero := mkConst (source `zero)
  let N := mkConst n
  let motive := mkLambda `x .default N N
  let pass := mkLambda `x .default N (mkLambda `ih .default N (mkApp succ (mkBVar 0)))
  let apply := mkApp3 (mkConst (adapterName n) [.zero]) motive zero pass
  let mut arg := zero
  for _ in [:12] do
    let eq := mkApp3 (mkConst `Path [.zero]) N (mkApp apply arg) arg
    let proof := mkApp2 (mkConst `Path.refl [.zero]) N arg
    discard (introduceChecked changed `Closed eq proof)
    arg := mkApp succ arg
  checkEquation changed d 0
  match checkEquation changed d 1 with
  | .error message =>
    if !(message.endsWith "declaration type") then throw message
  | .ok _ => throw "the symbolic successor equation should not pass"

public def main : IO Unit := do
  match alternative (← mkEmptyEnvironment) with
  | .ok _ => IO.println "PASS typed alternative, twelve closed equations, zero law and refused open successor law"
  | .error msg => throw (IO.userError msg)
