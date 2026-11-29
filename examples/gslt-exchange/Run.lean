import Mettapedia.GSLT.Compilation.HornExchange

/-! Replay the mixed compiler on the authored Journey GSLT. -/

set_option autoImplicit false

open Mettapedia.GSLT.Compilation Mettapedia.GSLT.Parsing
open HornCertificate HornExchange
open Mettapedia.GSLT.LanguageDef.CanonicalSourceGSLT (Source)
open Mettapedia.Languages.MeTTa.PeTTa
open HornFactEncoding (Syntax fact readFact)
open Algorithms.MeTTa.Simple.Parser (parseSExprProgramWithDetailed)

private def readJourney (contents : String) : Except String Source := do
  let parsed ← (parseSExprProgramWithDetailed MeTTailCore.MeTTaSyntax.petta contents).mapError toString
  let [(_, source)] := parsed | throw "expected one GSLT presentation"
  let some decoded := Mettapedia.GSLT.LanguageDef.CanonicalSourceGSLT.decode source
    | throw "expected canonical GSLT source"
  pure decoded

private def runProgram (command : String) (args : Array String) : IO String := do
  let output ← IO.Process.output { cmd := command, args }
  unless output.exitCode == 0 do
    throw (IO.userError s!"{command} exited with {output.exitCode}\n{output.stdout}\n{output.stderr}")
  pure output.stdout

private def encodeFacts (known : List GroundAtom) : IO (List String) := do
  let some rows := (known.map (fact "known")).mapM ReadAfterRender.render?
    | throw (IO.userError "cannot render exchange facts")
  pure rows

private def decodeFacts (tag : String) (rows : List Syntax) : IO (List GroundAtom) := do
  let some result := rows.mapM (readFact tag)
    | throw (IO.userError s!"invalid {tag} fact in engine output")
  pure result

private def peTTaRound (runner : String) (file : System.FilePath) (queries : List String)
    (known : List GroundAtom) : IO (List GroundAtom) := do
  let rows ← encodeFacts known
  IO.FS.writeFile file (String.intercalate "\n" (rows ++ queries.map ("!" ++ ·)) ++ "\n")
  let output ← runProgram runner #[file.toString, "--silent"]
  let results ← IO.ofExcept (SpaceSemantics.readSource output)
  unless queries.length == results.length do
    throw (IO.userError s!"PeTTa did not complete all {queries.length} queries: {output}")
  let answers ← results.mapM fun result => match result with
    | .expression rows => decodeFacts "published" rows
    | _ => throw (IO.userError "expected a PeTTa list of published facts")
  pure answers.flatten

private def transformRound (cetta : String) (file : System.FilePath) (rules : List String)
    (known : List GroundAtom) : IO (List GroundAtom) := do
  let rows ← encodeFacts known
  IO.FS.writeFile file (String.intercalate "\n" (["(store set)", "(step every)"] ++ rows ++ rules) ++ "\n")
  let output ← runProgram cetta #["--lang", "tcalc", file.toString]
  let forms ← IO.ofExcept (SpaceSemantics.readSource output)
  let outcomes := forms.filterMap fun form => match form with
    | .expression (.symbol "outcome" :: rows) => some rows
    | _ => none
  let completed := forms.any fun form => match form with
    | .expression (.symbol "explored" :: fields) =>
        fields.contains (.expression [.symbol "finished", .grounded (.bool true)])
    | _ => false
  let [result] := outcomes | throw (IO.userError s!"expected one Transform outcome: {output}")
  unless completed do throw (IO.userError s!"unfinished Transform round: {output}")
  let (retained, published) := result.partition fun row => (readFact "known" row).isSome
  unless (← decodeFacts "known" retained).toFinset = known.toFinset do
    throw (IO.userError "Transform changed the input snapshot")
  decodeFacts "published" published

private def renderResult (value : GroundAtom) : String :=
  (ReadAfterRender.render? (fact "published" value)).getD "<unprintable>"

private def newFacts (known found : List GroundAtom) : List GroundAtom :=
  found.eraseDups.filter fun value => !known.contains value

private def replay (runner cetta : String) (work : System.FilePath) (label : String)
    (emission : Emission) (usePeTTa useTransform : Bool) : IO (List GroundAtom × List (Nat × Nat)) := do
  let mut known := emission.partition.seed.eraseDups
  let mut progress := []
  for index in [1:12] do
    let stem := s!"{label}-{index}"
    let left ← if usePeTTa then
      peTTaRound runner (work / (stem ++ ".metta")) emission.petta known
      else pure []
    let right ← if useTransform then
      transformRound cetta (work / (stem ++ ".tcalc")) emission.transform known
      else pure []
    if usePeTTa && left.toFinset != (FiniteHornRounds.round emission.partition.petta known).toFinset then
      throw (IO.userError s!"PeTTa's round {index} disagrees with the source rule instances")
    if useTransform && right.toFinset != (FiniteHornRounds.round emission.partition.transform known).toFinset then
      throw (IO.userError s!"Transform's round {index} disagrees with the source rule instances")
    let addedLeft := newFacts known left
    let addedRight := newFacts known right
    progress := (addedLeft.length, addedRight.length) :: progress
    IO.println s!"{label} round {index} · PeTTa +{addedLeft.length} · Transform +{addedRight.length}"
    for value in addedLeft ++ addedRight do
      IO.println s!"  {renderResult value}"
    let added := (addedLeft ++ addedRight).eraseDups
    if added.isEmpty then return (known, progress.reverse)
    known := known ++ added
  throw (IO.userError s!"{label} did not settle within the example's round budget")

private def arrival (ticket : String) : GroundAtom :=
  let stop := GroundTerm.atom
  let node (head : String) (args : List GroundTerm) := GroundTerm.app head (GroundTerms.ofList args)
  { relation := "reachable"
    arguments := GroundTerms.ofList [stop "East", stop "Pier",
      node "via" [stop "West", node "via" [stop "Hub", node "rail-proof" [stop "train-17", stop ticket],
        stop "ferry-8"], stop "bus-3"]] }

def main (args : List String) : IO Unit := do
  let [sourcePath, workPath, runner, cetta] := args
    | throw (IO.userError "usage: Run.lean SOURCE WORK-DIR PETTA-RUNNER CETTA")
  let source ← IO.ofExcept (readJourney (← IO.FS.readFile sourcePath))
  let some emission := HornExchange.emit? [source] (fun rule => if rule.name == "connect" then .transform else .petta)
    | throw (IO.userError "the source or its emitted rules were refused")
  let work := System.FilePath.mk workPath
  IO.FS.createDirAll work
  let (both, rounds) ← replay runner cetta work "mixed" emission true true
  let (left, _) ← replay runner cetta work "petta-only" emission true false
  let (right, _) ← replay runner cetta work "transform-only" emission false true
  let arrivals := (both.filter fun value => value.relation == "reachable").toFinset
  unless arrivals = {arrival "ticket-1", arrival "ticket-2"} && rounds = [(2, 0), (0, 2), (2, 0), (0, 0)] do
    throw (IO.userError "expected two checked itineraries in PeTTa–Transform–PeTTa order")
  unless !(left ++ right).any (fun value => value.relation == "reachable") do
    throw (IO.userError "a single route derived an arrival")
  IO.println "East reaches Pier with two distinct ticket witnesses. Both single-route controls miss it."
