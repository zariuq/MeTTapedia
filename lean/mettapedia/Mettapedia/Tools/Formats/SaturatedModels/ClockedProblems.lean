import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseRun
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.UniformExtraction
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.SecondMachine

/-! Write clocked problems, and apply the checks of `ClauseRun` to files.

    lake env lean --run ClockedProblems.lean list
    lake env lean --run ClockedProblems.lean print SYSTEM DC1C2
    lake env lean --run ClockedProblems.lean check SYSTEM DC1C2 PROBLEM REPORT [ACTIVE]

`SYSTEM` is `machine`, `machine2` (the same machine under a tag), `compare` or `parity`, or `restart-SYSTEM-TREE` for the system of
`UniformExtraction`, with the tree in prefix notation (`pll` is `p(l,l)`). `DC1C2` is three binary digits for the clauses
`h0 != h1`, `c1` and `c2`. `check` prints one line per check. The decision is made by the functions
of the theorems, run by the interpreter; the reasons after `FAIL` only explain it. Theorems about
particular texts are in `Validation`. -/

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree (BTree)

def systems : List (String × System) :=
  [("machine", machine), ("machine2", machine2), ("compare", compare), ("parity", parity)]

/-- A tree in prefix notation, and the rest of the text. -/
partial def readTree : List Char → Option (BTree × List Char)
  | 'l' :: s => some (.leaf, s)
  | 'p' :: s => do
    let (a, s) ← readTree s
    let (b, s) ← readTree s
    return (.pair a b, s)
  | _ => none

def findSystem (name : String) : Option System :=
  match name.splitOn "-" with
  | [n] => systems.lookup n
  | ["restart", n, t] =>
    match systems.lookup n, readTree t.toList with
    | some S, some (t, []) => some (restart S t)
    | _, _ => none
  | _ => none

def readSwitches (s : String) : Option Switches :=
  match s.toList with
  | [a, b, c] => if [a, b, c].all fun x => x == '0' || x == '1' then
      some ⟨a == '1', b == '1', c == '1'⟩ else none
  | _ => none

/-! ## Reasons for a refusal -/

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

def main (args : List String) : IO UInt32 := do
  match args with
  | ["list"] =>
    for (n, _) in systems do
      for d in ["1", "0"] do for a in ["1", "0"] do for b in ["1", "0"] do IO.println s!"{n} {d}{a}{b}"
    return 0
  | ["print", n, k] =>
    match findSystem n, readSwitches k with
    | some S, some k => IO.print (String.ofList (print (inputEntries S k))); return 0
    | _, _ => IO.eprintln "unknown system or switches"; return 2
  | "check" :: n :: k :: files =>
    match findSystem n, readSwitches k with
    | some S, some k =>
      let say (what : String) (b : Bool) (why : List String) : IO Bool := do
        let why := if why.isEmpty then "no reason found" else "; ".intercalate why
        IO.println s!"{what}: {if b then "pass" else s!"FAIL ({why})"}"; return b
      let texts ← files.mapM fun f => do return (← IO.FS.readFile f).toList
      match texts with
      | p :: r :: rest =>
        let mut ok ← say "problem" (problemCheck S k p) (problemReasons S k p)
        match readReport r with
        | none => IO.println "report: FAIL (not readable)"; ok := false
        | some R =>
          IO.println s!"status: {String.ofList R.status}, {R.clauses.length} clauses, {R.updates.length} update lines"
          ok := (← say "report" (reportCheck S k.dist R) (reportReasons S k.dist R)) && ok
        for a in rest do
          ok := (← say "active" ((readActives a).any (activeCheck S k.dist)) (activeReasons S k.dist a)) && ok
          ok := (← say "order" (orderCheck a) ["function precedences are not the expected ones"]) && ok
        return if ok then 0 else 1
      | _ => IO.eprintln "need PROBLEM and REPORT"; return 2
    | _, _ => IO.eprintln "unknown system or switches"; return 2
  | _ => IO.eprintln "usage: list | print SYSTEM DC1C2 | check SYSTEM DC1C2 PROBLEM REPORT [ACTIVE]"; return 2
