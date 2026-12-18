import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewedTransferControls

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open ReviewCases

open Mettapedia.GSLT.Memo
open Mettapedia.Machines.ReadOnlyQuery

def readers : ℕ → List (Calls Nat Bool Bool)
  | 0 => [.pure false,.pure true]
  | n + 1 =>
    let sub := readers n
    [.pure false,.pure true] ++ [1,2].flatMap fun k => sub.flatMap fun l =>
      sub.map fun r => .call k (fun b => if b then r else l)

def checkReaders : IO Unit := do
  let stocks : List (List Nat) := [[],[1],[2],[1,2]]
  let ask := fun i : Nat => Mettapedia.Machines.ReadOnlyQuery.Program.read i
    (fun b : Bool => .pure b)
  let programs := readers 2
  if programs.length != 202 then throw <| IO.userError "incomplete program family"
  for c in programs do
    let ok := stocks.all fun x => stocks.all fun y =>
      !(x.all y.contains) || !(c.run x.contains) || c.run y.contains
    if (PositiveReads.conflicts id c).isEmpty != ok then
      throw <| IO.userError "monotonicity mismatch"
    let compiled := ScopedTransfers.Reviewed.Programs.plan ask c
    for s in stocks do
      if (run s.contains compiled).answer != c.run s.contains then
        throw <| IO.userError "incorrect compiled verdict"
  IO.println "202 adaptive programs × 4 stocks checked"

def main : IO Unit := do
  checkReaders
  if !(Adaptive.accepts false Adaptive.combined) || Adaptive.accepts true Adaptive.combined ||
      !(Adaptive.accepts true (atVersion 1)) then
    throw <| IO.userError "wrong fallback verdict"
  if Adaptive.questions 1 != (2,1) || Adaptive.questions 2 != (1,2) then
    throw <| IO.userError "wrong read order"
  IO.println "policy reads: (direct, compiled) = (2,1) or (1,2)"
  for (mode, test, budget, outcome) in
      [(LiveKnowledge.Mode.equal, LiveKnowledge.Specimen.Atom.xx, 12, none),
       (.equal, .rb, 12, some LiveKnowledge.Publication.Stop.guard),
       (.different, .xr, 0, some .unresolved)] do
    let actual := runGuard mode test budget
    if actual != outcome then
      throw <| IO.userError s!"expected {repr outcome}, got {repr actual}"
    IO.println (match actual with
      | none => "published"
      | some .guard => "guard refused"
      | some .unresolved => "unresolved"
      | some other => reprStr other)
  if !(emitted 1 1).any (LiveKnowledge.Specimen.markerEq
      (ScopedOpening.Controls.pack ScopedOpening.Controls.input
        ScopedOpening.Controls.input ScopedOpening.Controls.blank)) ||
      (emitted 1 2).isSome then
    throw <| IO.userError "wrong scoped output or stale review accepted"
  IO.println "binder and changed review checked"
