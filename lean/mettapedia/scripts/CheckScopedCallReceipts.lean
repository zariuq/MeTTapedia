import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCallReceipts
import Mettapedia.GSLT.Compilation.Hosting.EngineStep.FreshReceiptControls
import Mettapedia.GSLT.Compilation.Hosting.EngineStep.IndexedCaseReceipts
import TCalcSpec.Sets
import TCalcSpec.Text

/-! Replay the reports exported by the rulec shared-premise controls. The declarations
of that fixture determine the rule numbers and the permitted snapshot read. -/

set_option autoImplicit false

open TCalcSpec (Term)
open TCalcSpec.Notation (Sx readSx)
open TCalcSpec.Sets (Carrier members)
open TCalcSpec.Theory (ScopedPrem)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCallReceipts
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCalls (Judgment Request)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.FreshReceiptControls (checkReport)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.IndexedCaseReceipts (checkGoal)

private def number : Sx → Option Nat
  | .atom n => n.toNat?
  | _ => none

private def term (sx : Sx) : Option Term := readSx [] [] sx

private def assumption : Sx → Option (Nat × Judgment)
  | .list f [j, input, output] => do
      return (← f.toNat?, ← number j, ← term input, ← term output)
  | _ => none

private def source : Sx → Option (Sum Nat Nat)
  | .list "assumed" [f] => Sum.inl <$> number f
  | .list "rule" [r] => Sum.inr <$> number r
  | _ => none

private def receipt : Sx → Option Receipt
  | .list "receipt" [origin, judgment, input, output, .list "context" ctx,
      .list "parents" parents, .list "reads" reads, .list "computations" computations, .list "openings" openings] => do
      return ⟨← source origin, ← ctx.mapM assumption,
        (← number judgment, ← term input, ← term output),
        ← parents.mapM number, ← reads.mapM number, ← computations.mapM term, ← openings.mapM number⟩
  | _ => none

private def report : Sx → Option Report
  | .list "report" (judgment :: input :: .list "answers" addresses :: evidence) => do
      return ⟨([], ← number judgment, ← term input), ← evidence.mapM receipt, ← addresses.mapM number⟩
  | _ => none

private def reports (text : String) : Option (List Report) := do
  let .list "reports" entries ← TCalcSpec.Text.parseText text | none
  entries.mapM report

private def atom (name : String) : Term := .app name []
private def args (terms : List Term) : Term := .app "arguments" terms

private def oneItem (key value : String) : Production :=
  ⟨⟨[], (0, args [atom key], args [atom value])⟩, [], []⟩

private def storedScan (request : Request) : Option Production := do
  let .app "arguments" [collection, expected] := request.2.2 | none
  let elements ← members (.spine "cons" "nil") collection
  let premises := elements.map fun member => ScopedPrem.req (13, args [member, expected], args [])
  return ⟨⟨premises, (6, request.2.2, args [])⟩, [], []⟩

private def itemScan (kind : Carrier) (judge : Nat) (computes : Bool) (request : Request) :
    Option Production := do
  let .app "arguments" [collection, expected] := request.2.2 | none
  let elements ← members kind collection
  let premises := elements.map fun member => ScopedPrem.req (0, args [member], args [expected])
  return ⟨⟨premises, (judge, request.2.2, args [])⟩, [],
    if computes then [args [collection]] else []⟩

private def fixture : Plan
  | 0, _, _ => some (oneItem "a" "no")
  | 1, _, _ => some (oneItem "a" "yes")
  | 2, _, _ => some (oneItem "b" "yes")
  | 3, q, _ => itemScan (.spine "cons" "nil") 2 false q
  | 4, q, _ => itemScan (.args "subst") 3 false q
  | 5, q, _ => itemScan .set 4 true q
  | 6, q, _ => do
      let .app "arguments" [collection] := q.2.2 | none
      let elements ← members (.spine "cons" "nil") collection
      let premises := elements.map fun member =>
        let j : Judgment := (1, args [member], args [member])
        ScopedPrem.withAssump 0 j (.req j)
      return ⟨⟨premises ++ [.empty [0]], (5, q.2.2, args [])⟩, [], []⟩
  | 7, q, _ => storedScan q
  | 10, _, _ => some ⟨⟨[], (7, args [], args [atom "no"])⟩, [], []⟩
  | 11, _, _ => some ⟨⟨[], (7, args [], args [atom "yes"])⟩, [], []⟩
  | 12, q, output => do
      let .app "arguments" [collection] := q.2.2 | none
      let .app "arguments" [.app "pair" [answer, witness]] := output | none
      let elements ← members (.spine "cons" "nil") collection
      let checks := elements.map fun member => ScopedPrem.req (0, args [member], args [answer])
      let scopes := elements.map fun member =>
        let claim : Judgment := (1, args [member], args [member])
        ScopedPrem.withAssump 0 claim (.req claim)
      let premises := [.req (7, args [], args [answer])] ++ checks ++ scopes ++
        [.req (0, args [atom "a"], args [witness])]
      return ⟨⟨premises, (8, q.2.2, output)⟩, [], []⟩
  | 17, _, _ => some ⟨⟨[], (11, args [atom "a"], args [])⟩, [], []⟩
  | 18, _, _ => some ⟨⟨[], (11, args [atom "c"], args [])⟩, [], []⟩
  | 19, q, _ => do
      let .app "arguments" [collection] := q.2.2 | none
      let elements ← members (.spine "cons" "nil") collection
      let checks := elements.map fun member => ScopedPrem.req (11, args [member], args [])
      return ⟨⟨checks, (12, q.2.2, args [])⟩, [], []⟩
  | 20, _, _ =>
      let proved : Term := .app "set" [atom "a", atom "c", atom "d"]
      some ⟨⟨[], (13, args [atom "sets", proved], args [])⟩, [1], []⟩
  | _, _, _ => none

private def editAnswer (r : Report) (edit : Receipt → Receipt) : Report :=
  match r.answers with
  | (id + 1) :: _ => { r with evidence := r.evidence.modify id edit }
  | _ => r

private def swapFirst (xs : List Nat) : List Nat :=
  match xs with
  | a :: b :: rest => b :: a :: rest
  | _ => xs

private def mutations (spine canonical withItems stored : Report) : List (String × Report) :=
  [("reordered parents", editAnswer spine fun r => { r with parents := swapFirst r.parents }),
   ("lost repeated parent", editAnswer spine fun r => { r with parents := r.parents.dropLast }),
   ("forward citation", editAnswer spine fun r => { r with parents := spine.answers ++ r.parents.drop 1 }),
   ("missing answer", { spine with answers := [] }),
   ("unexpected opening", editAnswer spine fun r => { r with openings := [0] }),
   ("wrong rule", editAnswer spine fun r => { r with source := .inr 4 }),
   ("wrong canonicalization receipt", editAnswer canonical fun r => { r with computations := [atom "wrong"] }),
   ("assumption from another context", { withItems with evidence := withItems.evidence.map fun r =>
     match r.source with
     | .inl _ => { r with context := [] }
     | .inr _ => r }),
   ("changed occurrence read", { stored with evidence := stored.evidence.map fun r =>
     if r.reads.isEmpty then r else { r with reads := [0] } })]

def main (argv : List String) : IO Unit := do
  let [path] := argv | throw (IO.userError "expected the rulec premises receipts.sexp")
  let text ← IO.FS.readFile path
  let some all := reports text | throw (IO.userError "invalid scoped call report")
  let [spine, _, _, canonical, withItems, stored, combined, _, fresh, vacuous] := all
    | throw (IO.userError "expected ten generated reports")
  for r in all.take 8 do
    unless check fixture r do
      throw (IO.userError s!"report failed replay at judgment {r.request.2.1}")
  for (label, bad) in mutations spine canonical withItems stored do
    if check fixture bad then throw (IO.userError s!"accepted {label}")
  let misScoped := editAnswer combined fun r =>
    match r.parents[1]? with
    | some unscoped => { r with parents := r.parents.set 4 unscoped }
    | none => r
  if check fixture misScoped then
    throw (IO.userError "accepted an unscoped parent in the second collection")
  let (Γ, j, input) := spine.request
  let expected := (j, input, args [])
  let checkCase := checkGoal fixture (FreshChecks.empty fixture).allowed
  unless checkCase ⟨Γ, expected⟩ spine do
    throw (IO.userError "case did not check its exact judgment")
  if checkCase ⟨Γ, (j, input, args [atom "wrong"])⟩ spine then
    throw (IO.userError "case accepted a different output")
  if checkCase ⟨(7, expected) :: Γ, expected⟩ spine then
    throw (IO.userError "case accepted a different context")
  unless checkReport fresh do throw (IO.userError "fresh report failed replay")
  if checkReport (editAnswer fresh fun r => { r with openings := [] }) then
    throw (IO.userError "accepted a binder with no recorded opening")
  if checkReport (editAnswer fresh fun r => { r with openings := r.openings.map (· + 1) }) then
    throw (IO.userError "accepted the wrong opening")
  unless checkReport vacuous do throw (IO.userError "vacuous binder failed replay")
  if checkReport (editAnswer vacuous fun r => { r with openings := [] }) then
    throw (IO.userError "accepted a vacuous binder with no recorded opening")
  unless checkReport (editAnswer vacuous fun r => { r with openings := r.openings.map (· + 1) }) do
    throw (IO.userError "refused a renaming of a vacuous opening")
  IO.println "Lean replay checked ten C reports and refused thirteen altered receipts."
  IO.println "Case replay also refused a different output and a different context."
