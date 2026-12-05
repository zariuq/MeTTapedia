import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleResumption
import Lean.Data.Json
/-! Replay portable, occurrence-identified schedules against the actual rule
checker. For the four-job fixture, an independent oracle knows only that
the consumer cannot precede producer 0. No Alpha equality on unordered
prints is used to infer that a particular schedule was legal. -/
open Lean
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open NominalScheduleControls

private structure ScheduleCase where
  name : String
  source : List Nat
  target : List Nat
  fresh : List Nat
  swaps : List Nat
  history : List (Nat × Nat)
  accepted : Bool
  deriving FromJson
private structure Route where
  name : String
  source : List Nat
  swaps : List Nat
  orders : List (List Nat)
  writer : String
  accepted : Bool
  deriving FromJson
private structure Corpus where
  version : Nat
  words : List ScheduleCase
  routes : List Route
  deriving FromJson

private def expect (msg : String) (ok : Bool) : IO Unit := unless ok do throw (IO.userError msg)

private def inputs (ids names : List Nat) : IO (List (NominalScheduleOpenings.Request FreshExchangeControls.sig Nat)) := do
  unless ids.length = names.length && ids.all (· ≤ 3) do throw (IO.userError "bad request shape")
  return requests ids names

private def vectors (file : String) : IO Unit := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson? (α:=Corpus))
  expect "unknown or empty suite" (data.version == 1 && !data.words.isEmpty && !data.routes.isEmpty)
  for r in data.words do
    expect "unknown source choice" (r.source.all (· ≤ 3))
    let target ← inputs r.target r.fresh
    let got := NominalScheduleOpenings.verify choose start caller r.history r.source r.swaps target
    expect r.name (got.isSome == r.accepted)
  for r in data.routes do
    expect "unknown route choice" (r.source.all (· ≤ 3) && r.orders.all (fun o => o.all (· ≤ 3)))
    expect "one order per swap" (r.swaps.length == r.orders.length)
    let hops := (r.swaps.zip r.orders).map fun (i,ids) => hop i ids
    let can ← match r.writer with
      | "open" => pure openWriter | "first-take" => pure writer | "literal-write" => pure literalWriter
      | _ => throw (IO.userError "unknown writer")
    expect r.name (NominalSchedulePublication.check choose start caller previously can r.source hops == r.accepted)
  IO.println s!"{data.words.length} schedule/opening vectors and {data.routes.length} authority-route vectors passed"

private def oracle (word : List Nat) := decide (word.idxOf 0 < word.idxOf 3)
private def adjacent : List Nat → List (List Nat)
  | [] | [_] => []
  | a::b::xs => (b::a::xs) :: (adjacent (b::xs)).map (a::·)

/-- Ordinary insertion bubbling, independent of the firing and swap checkers. -/
private def plan (source target : List Nat) : Option (List Nat) := do
  let mut cur := source
  let mut moves := []
  for (x,i) in target.zipIdx do
    let mut pos := cur.idxOf x
    if pos < i || pos ≥ cur.length then return ← none
    for _ in [:pos-i] do
      let j := pos-1
      let a ← cur[j]?
      let b ← cur[pos]?
      cur := (cur.set j b).set pos a
      moves := moves ++ [j]
      pos := j
  if cur = target then return moves else return ← none

private def exhaustive : IO Unit := do
  let ws := src.permutations
  let mut valid := 0
  let mut goodSwap := 0
  let mut badSwap := 0
  let mut plans := 0
  for l in ws do
    let run := JointRound.run (NominalScheduleExchange.fire choose) start l
    expect s!"source eligibility {l}" (run.isSome == oracle l)
    if oracle l then
      valid := valid+1
      for (r,idx) in (adjacent l).zipIdx do
        let actual := (NominalScheduleOpenings.verify choose start caller previously l [idx] (allocate r)).isSome
        expect s!"adjacent {idx}: {l} -> {r}" (actual == oracle r)
        if actual then goodSwap := goodSwap+1 else badSwap := badSwap+1
      for r in ws do
        let some swaps := plan l r | throw (IO.userError "permutation lost an occurrence")
        let got := (NominalScheduleOpenings.verify choose start caller previously l swaps (allocate r)).isSome
        expect s!"selected certificate {l}->{r} via {swaps}" (got == oracle r)
        plans := plans+1
  expect "positive and negative controls" (valid == 12 && goodSwap > 0 && badSwap > 0)
  IO.println s!"{ws.length} orders, {valid} enabled; {goodSwap} adjacent swaps accepted, {badSwap} refused; {plans} whole-word certificates checked"

private def resumption : IO Unit := do
  let source := [0,1,2]
  let targets := allocate [2,1,0]
  let some ms := NominalScheduleOpenings.verify choose start caller previously source [0,1,0] targets
    | throw (IO.userError "initial exchange refused")
  let p := NameAlignment.perm ms
  let left := NominalFiringRuns.finish start (NominalScheduleExchange.word choose source)
  let right := NominalFiringRuns.finish start (NominalScheduleOpenings.actual choose targets)
  let pins := [20,21,22,40]
  let again := fun old names fresh =>
    NominalScheduleResumption.resume choose left p caller old names (requests [3] [fresh])
  let some qs := again previously pins 800 | throw (IO.userError "new allocator rejected on valid suffix")
  let q := NameAlignment.perm qs
  expect "arbitrary part of earlier permutation must not be frozen" (p 23 == 23 && q 23 == 800)
  expect "current label and knowledge names retained" (pins.all (fun x => p x == q x))
  expect "old external record dropped" ((again ((23,23)::previously) pins 800).isNone)
  expect "knowledge-only input missing" ((again previously [20,21,22] 800).isNone)
  expect "reused observed target name" ((again previously pins 100).isNone)
  let rightStep := FiniteOpeningObservation.opening (choose 3) (opening 800)
  expect "original and accepted continuation are both admitted"
    (FreshExchangeAdmission.ready left (choose 3).firing && FreshExchangeAdmission.ready right rightStep.firing)
  IO.println "independent suffix: new name accepted; historical mismatch, incomplete support and alias rejected"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected nominal-schedules.json")
  vectors file
  exhaustive
  resumption

