import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseRun
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.UniformExtraction
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.Gate
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.RestartCompiler
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.PositiveWitness

/-!
# Problems, witnesses and profiles for the recognition runs

Usage:
  lake env lean --run Mettapedia/Tools/Formats/SaturatedModels/Recognition/GateProblems.lean list
  lake env lean --run Mettapedia/Tools/Formats/SaturatedModels/Recognition/GateProblems.lean print NAME DC1C2
  lake env lean --run Mettapedia/Tools/Formats/SaturatedModels/Recognition/GateProblems.lean check NAME DC1C2 PROBLEM REPORT [ACTIVE]
  lake env lean --run Mettapedia/Tools/Formats/SaturatedModels/Recognition/GateProblems.lean stats
  lake env lean --run Mettapedia/Tools/Formats/SaturatedModels/Recognition/GateProblems.lean dump-witnesses OUT.json

Exports finite printed TPTP CNF presentations, checks prover outputs against the verified
checkers (`problemCheck`, `reportCheck`, `activeCheck`, `orderCheck`), reports syntactic statistics
for the test problems (including the indistinguishable `flip-hard`/`flip-easy` pair), and dumps
Relay-replayable `PartitionWitness` wire bundles.
-/

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree (BTree BPat bNum)
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-- Concrete choice-free computable `Code` returning `[0]` (`Turing.ToPartrec.Code.zero`). -/
def restartConstZero : System := restartSystem Turing.ToPartrec.Code.zero 0

/-- Duplicate-variable / open-gate control: `parity` gating `machine` (open at even 0, blocked at odd 1). -/
def gateParityOpen : System := gateComposite1 parity machine (askEven (bNum 0)) 8 9
def gateParityBlocked : System := gateComposite1 parity machine (askEven (bNum 1)) 8 9

/-- Named operational suite covering the reductions, positive witnesses, controls, and the shared `clocked-gate-v1` boundary. -/
def recognitionSystems : List (String × System × String) :=
  [("gatev1-open",           exampleGated (bNum 2),             "shared-fixture-open-finite"),
   ("gatev1-blocked",        exampleGated (bNum 1),             "shared-fixture-blocked-finite"),
   ("gatev1-cycling",        exampleGated (bNum 3),             "shared-fixture-cycling-finite"),
   ("gatev1-broken-blocked", exampleGatedNoReset (bNum 1),  "control-broken-reset-leaks"),
   ("flip-hard",             openGateMachine,                           "hard-no-computable-model"),
   ("flip-easy",             blockedGateMachine,                           "easy-certified-same-profile"),
   ("mod-2",                 modFamily 0,                        "g4-infinite-family-k0-parity"),
   ("mod-3",                 modFamily 1,                        "g4-infinite-family-k1"),
   ("mod-5",                 modFamily 3,                        "g4-infinite-family-k3"),
   ("compare",               compare,                            "computable-no-finite-no-partition"),
   ("parity",                parity,                             "finite-model-control"),
   ("machine",               machine,                            "hard-universal-machine-control"),
   ("restart-machine-l",     restart machine .leaf,              "all-positive-restart-control"),
   ("gate-parity-open",      gateParityOpen,                     "control-open-var-gate-hard"),
   ("gate-parity-blocked",   gateParityBlocked,                  "control-blocked-var-gate-easy"),
   ("fenced-zero",           restartConstZero,                    "g2-concrete-fenced-restart-pos")]

def findRecSystem (name : String) : Option System :=
  (recognitionSystems.find? fun x => x.1 == name).map fun x => x.2.1

def readSwitches (s : String) : Option Switches :=
  match s.toList with
  | [a, b, c] => if [a, b, c].all fun x => x == '0' || x == '1' then
      some ⟨a == '1', b == '1', c == '1'⟩ else none
  | _ => none

def showBody (C : List Literal) : String :=
  let text := String.ofList (print [⟨['c'], .axiom_, C⟩])
  text.trimAscii.toString

def sameEntry (a b : Entry) : Bool :=
  print [a] == print [b]

def problemReasons (S : System) (k : Switches) (text : List Char) : List String :=
  match parse text with
  | none => ["not readable"]
  | some P =>
    let want := inputEntries S k
    let named (Q : List Entry) (e : Entry) := Q.find? fun f => f.name == e.name
    let lost := want.filterMap fun e => match named P e with
      | none => some s!"clause {String.ofList e.name} is missing"
      | some f => if sameEntry e f then none else some s!"clause {String.ofList e.name} differs"
    let extra := (P.filter fun e => (named want e).isNone).map fun e =>
      s!"clause {String.ofList e.name} is not in the problem"
    if lost.isEmpty && extra.isEmpty then
      if P.length == want.length then ["same clauses, other layout or order"] else ["a clause occurs twice"]
    else lost ++ extra

def reportReasons (S : System) (d : Bool) (R : Report) : List String :=
  let want := finalBodies S d
  (if R.status == satisfiableName then [] else [s!"status {String.ofList R.status}"]) ++
  (if R.updates.isEmpty then [] else [s!"{R.updates.length} lines of definitions or model updates"]) ++
  ((R.clauses.filter fun e => e.role != .axiom_).map fun e => s!"clause {String.ofList e.name} has another role") ++
  ((R.clauses.filter fun e => !want.any fun D => covers D e.body).map fun e =>
    s!"clause {String.ofList e.name} is not a final clause") ++
  ((want.filter fun D => !R.clauses.any fun e => covers e.body D).map fun D => s!"missing {showBody D}") ++
  (if R.clauses.length == want.length then [] else [s!"{R.clauses.length} clauses, expected {want.length}"])

def activeReasons (S : System) (d : Bool) (text : List Char) : List String :=
  match readActives text with
  | none => ["not readable"]
  | some as =>
    let want := finalBodies S d
    ((as.filter fun a => a.2 != 1).map fun a => s!"{a.2} marked literals in {showBody a.1}") ++
    ((as.filter fun a => !(outBodies S).any fun D => coversFirst D a.1).map fun a =>
      s!"another clause or another marked literal: {showBody a.1}") ++
    ((want.filter fun D => !as.any fun a => covers a.1 D).map fun D => s!"missing {showBody D}") ++
    (if as.length == want.length then [] else [s!"{as.length} active clauses, expected {want.length}"])

/-! ## JSON serialization for Relay-replayable `PartitionWitness` bundles -/

def treeToJson : BTree → String
  | .leaf => "\"leaf\""
  | .pair a b => s!"[\"pair\", {treeToJson a}, {treeToJson b}]"

def patToJson : BPat → String
  | .var v => s!"[\"var\", {v}]"
  | .leaf => "\"leaf\""
  | .pair a b => s!"[\"pair\", {patToJson a}, {patToJson b}]"

def systemToJson (S : System) : String :=
  let rs := ", ".intercalate (S.rules.map fun r => s!"[{patToJson r.1}, {patToJson r.2}]")
  "{" ++ s!"\"out0\": {treeToJson S.out0}, \"out1\": {treeToJson S.out1}, \"rules\": [{rs}]" ++ "}"

def natListToJson (xs : List ℕ) : String :=
  "[" ++ ", ".intercalate (xs.map toString) ++ "]"

def queryToJson (name : String) (t : BTree) (exp : Bool) : String :=
  "{" ++ s!"\"name\": \"{name}\", \"tree\": {treeToJson t}, \"expected\": {if exp then "true" else "false"}" ++ "}"

def witnessEntryJson (name : String) (S : System) (w : PartitionWitness) (expectAccept : Bool)
    (queries : List (String × BTree × Bool)) : String :=
  let qs := ", ".intercalate (queries.map fun (n, t, b) => queryToJson n t b)
  "{" ++
    s!"\"name\": \"{name}\", " ++
    s!"\"expect_accept\": {if expectAccept then "true" else "false"}, " ++
    s!"\"states\": {w.states}, " ++
    s!"\"rule_count\": {S.rules.length}, " ++
    s!"\"witness_wire\": {natListToJson (encodeWitness w)}, " ++
    s!"\"system\": {systemToJson S}, " ++
    s!"\"queries\": [{qs}]" ++
  "}"

def witnessBundleJson : String :=
  let entries : List String :=
    [witnessEntryJson "parity" parity parityWitness true
      [("even_0", askEven (bNum 0), true),
       ("odd_1", askEven (bNum 1), false),
       ("even_6", askEven (bNum 6), true),
       ("odd_7", askEven (bNum 7), false)],
     witnessEntryJson "gatev1-blocked" (exampleGated (bNum 1)) exampleBlockedWitness true
      [("B(2,4)_reaches_8", box (bNum 2) (bNum 4), true),
       ("B(0,6)_silent", box (bNum 0) (bNum 6), false),
       ("out0_8", bNum 8, true),
       ("out1_9", bNum 9, false)],
     witnessEntryJson "gatev1-cycling" (exampleGated (bNum 3)) exampleBlockedWitness true
      [("B(2,4)_reaches_8", box (bNum 2) (bNum 4), true),
       ("B(0,6)_cycles", box (bNum 0) (bNum 6), false),
       ("out0_8", bNum 8, true),
       ("out1_9", bNum 9, false)],
     witnessEntryJson "gatev1-open-with-blocked-witness-NEGATIVE" (exampleGated (bNum 2)) exampleBlockedWitness false [],
     witnessEntryJson "gatev1-open" (exampleGated (bNum 2)) exampleOpenWitness true
      [("B(2,6)_4steps_to_8", box (bNum 2) (bNum 6), true),
       ("B(2,7)_4steps_to_9", box (bNum 2) (bNum 7), false),
       ("B(1,5)_silent", box (bNum 1) (bNum 5), false)],
     witnessEntryJson "mod-3" (modFamily 1) (modWitness 1) true
      [("mod3_0", askMod (bNum 0), true),
       ("mod3_9", askMod (bNum 9), true),
       ("mod3_10", askMod (bNum 10), false)],
     witnessEntryJson "mod-5" (modFamily 3) (modWitness 3) true
      [("mod5_15", askMod (bNum 15), true),
       ("mod5_16", askMod (bNum 16), false)],
     witnessEntryJson "flip-easy" blockedGateMachine blockedGateWitness true
      [("out0_8", bNum 8, true),
       ("out1_9", bNum 9, false),
       ("box1_tHard_u0", box1 openingTree machine.out0, true),
       ("box1_tEasy_u0_blocked", box1 blockingTree machine.out0, false)],
     witnessEntryJson "flip-hard-with-easy-witness-NEGATIVE" openGateMachine blockedGateWitness false []]
  "{\n  \"schema\": \"partition-witness-bundle/1\",\n  \"entries\": [\n    " ++
  ",\n    ".intercalate entries ++
  "\n  ]\n}\n"

/-! ## Syntactic statistics printer -/

def maxRuleDepth (S : System) : ℕ :=
  S.rules.foldl (fun m r => max m (max (patStats r.1).2.2.2 (patStats r.2).2.2.2)) 0

def maxRuleVars (S : System) : ℕ :=
  S.rules.foldl (fun m r => max m (max (patStats r.1).2.2.1 (patStats r.2).2.2.1)) 0

def printStats : IO Unit := do
  IO.println "name\tcategory\trules\tinput_111\tfinal_111\tmax_depth\tmax_vars\tselected\tcheck11"
  for (name, S, cat) in recognitionSystems do
    let inp := (inputEntries S ⟨true, true, true⟩).length
    let fin := (finalBodies S true).length
    let sel := ((outNClauses S).filter fun C => (clockedNSel.sel C).isSome).length
    let ok11 := S.check 11
    IO.println s!"{name}\t{cat}\t{S.rules.length}\t{inp}\t{fin}\t{maxRuleDepth S}\t{maxRuleVars S}\t{sel}\t{ok11}"
  IO.println s!"flip_profiles_equal={decide (syntacticProfile openGateMachine = syntacticProfile blockedGateMachine)}"

def checkOne (S : System) (k : Switches) (files : List String) : IO (Bool × List String) := do
  let mut lines : List String := []
  let say (what : String) (b : Bool) (why : List String) : Bool × String :=
    let why := if why.isEmpty then "no reason found" else "; ".intercalate why
    (b, s!"{what}: {if b then "pass" else s!"FAIL ({why})"}")
  let texts ← files.mapM fun f => do return (← IO.FS.readFile f).toList
  match texts with
  | p :: r :: rest =>
    let (okP, lnP) := say "problem" (problemCheck S k p) (problemReasons S k p)
    let mut ok := okP
    lines := lines ++ [lnP]
    match readReport r with
    | none =>
      lines := lines ++ ["report: FAIL (not readable)"]
      ok := false
    | some R =>
      lines := lines ++ [s!"status: {String.ofList R.status}, {R.clauses.length} clauses, {R.updates.length} update lines"]
      let (okR, lnR) := say "report" (reportCheck S k.dist R) (reportReasons S k.dist R)
      lines := lines ++ [lnR]
      ok := okR && ok
    for a in rest do
      let (okA, lnA) := say "active" ((readActives a).any (activeCheck S k.dist)) (activeReasons S k.dist a)
      let (okO, lnO) := say "order" (orderCheck a) ["function precedences are not the expected ones"]
      lines := lines ++ [lnA, lnO]
      ok := okA && okO && ok
    return (ok, lines)
  | _ => return (false, ["need PROBLEM and REPORT"])

def main (args : List String) : IO UInt32 := do
  match args with
  | ["list"] =>
    for (name, _, cat) in recognitionSystems do
      IO.println s!"{name}\t{cat}"
    return 0
  | ["stats"] =>
    printStats
    return 0
  | ["dump-witnesses", outPath] =>
    IO.FS.writeFile outPath witnessBundleJson
    IO.println s!"wrote witness bundle to {outPath}"
    return 0
  | ["print", n, k] =>
    match findRecSystem n, readSwitches k with
    | some S, some k => IO.print (String.ofList (print (inputEntries S k))); return 0
    | _, _ => IO.eprintln s!"unknown system or switches: {n} {k}"; return 2
  | ["print-all", outDir, kStr] =>
    match readSwitches kStr with
    | none => IO.eprintln s!"unknown switches: {kStr}"; return 2
    | some k =>
      for (name, S, _) in recognitionSystems do
        IO.FS.writeFile s!"{outDir}/{name}-{kStr}.p" (String.ofList (print (inputEntries S k)))
      IO.println s!"printed {recognitionSystems.length} problems to {outDir}"
      return 0
  | "check-all" :: runsDir :: kStr :: names =>
    match readSwitches kStr with
    | none => IO.eprintln s!"unknown switches: {kStr}"; return 2
    | some k =>
      let targets := if names.isEmpty then recognitionSystems.map Prod.fst else names
      let mut allOk := true
      for name in targets do
        match findRecSystem name with
        | none =>
          IO.eprintln s!"unknown system: {name}"
          return 2
        | some S =>
          let pf := s!"{runsDir}/problems/{name}-{kStr}.p"
          let rf := s!"{runsDir}/raw/{name}-{kStr}.fixed.txt"
          let af := s!"{runsDir}/raw/{name}-{kStr}.fixed-trace.txt"
          let (ok, lines) ← checkOne S k [pf, rf, af]
          if !ok then allOk := false
          let statusStr := if ok then "PASS" else "FAIL"
          IO.println s!"{name}-{kStr}\t{statusStr}\t{" | ".intercalate lines}"
      return if allOk then 0 else 1
  | "check" :: n :: k :: files =>
    match findRecSystem n, readSwitches k with
    | some S, some k =>
      let (ok, lines) ← checkOne S k files
      for ln in lines do IO.println ln
      return if ok then 0 else 1
    | _, _ => IO.eprintln s!"unknown system or switches: {n} {k}"; return 2
  | _ =>
    IO.eprintln "usage: list | stats | dump-witnesses OUT.json | print NAME DC1C2 | print-all DIR DC1C2 | check NAME DC1C2 PROBLEM REPORT [ACTIVE] | check-all RUNS_DIR DC1C2 [NAMES...]"
    return 2
