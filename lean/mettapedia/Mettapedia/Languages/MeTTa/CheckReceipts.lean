import Mettapedia.Languages.MeTTa.PeTTaDefinition
import Mettapedia.Languages.MeTTa.HEDefinition

/-!
# Receipts checked

    lake env lean --run Mettapedia/Languages/MeTTa/CheckReceipts.lean petta|petta-text|he LIST [full]

Each line of LIST names a program, as `cetta --print-syntax atoms` prints it, the receipt that the program built by
CeTTa's `tools/definition_build.sh` writes with `--receipt`, and, as a third file, the events which that run printed.

A receipt is accepted when `Receipts.replies` gives the replies of the whole program along it and no rule is left over.
By `Receipts.replies_sound` the rules of the definition then derive a first state and, from statement to statement, these
replies, up to the end of the program or to a query that the definition says it does not state.  With the third file the
events are written again from the replies, and the run is accepted only where it printed the same.  With `full` the
replies are printed.

What is not said: that no other replies are derived; anything about a program with a query whose evaluation does not
end, since such a run has no receipt.  What is trusted: the reading of the program below and of the module files, the
events written below, and Lean's evaluator, which runs this file.
-/

open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule LanguageDef.Source)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.Receipts

namespace Mettapedia.Languages.MeTTa.CheckReceipts

/-! ## A program read -/

inductive Token
  | opening | closing
  | text (s : String)
  | word (s : String)

partial def tokens : List Char → List Token → List Token
  | [], seen => seen.reverse
  | '(' :: rest, seen => tokens rest (.opening :: seen)
  | ')' :: rest, seen => tokens rest (.closing :: seen)
  | '"' :: rest, seen =>
      let rec quoted : List Char → List Char → String × List Char
        | '"' :: rest, s => (String.ofList s.reverse, rest)
        | '\\' :: 'n' :: rest, s => quoted rest ('\n' :: s)
        | '\\' :: 't' :: rest, s => quoted rest ('\t' :: s)
        | '\\' :: 'r' :: rest, s => quoted rest ('\r' :: s)
        | '\\' :: c :: rest, s => quoted rest (c :: s)
        | c :: rest, s => quoted rest (c :: s)
        | [], s => (String.ofList s.reverse, [])
      let (s, rest) := quoted rest []
      tokens rest (.text s :: seen)
  | c :: rest, seen =>
      if c.isWhitespace then tokens rest seen
      else
        let w := (c :: rest).takeWhile fun c => !c.isWhitespace && c != '(' && c != ')'
        tokens ((c :: rest).drop w.length) (.word (String.ofList w) :: seen)

def constant (s : String) : Closed := .node s []
def unary (h : String) (x : Closed) : Closed := .node h [x]
def list (xs : List Closed) : Closed := xs.foldr (fun x rest => .node "::" [x, rest]) (constant "[]")
/-- A grounded value that is written without quotes: an integer, a truth value, or known by its text only. -/
def grounded (s : String) : Closed :=
  unary "grounded" <|
    if s.toInt?.isSome then unary "int" (constant s)
    else if s == "True" then unary "bool" (constant "tt")
    else if s == "False" then unary "bool" (constant "ff")
    else unary "opaque" (constant s)

mutual
  /-- An atom; the variables of one statement are named apart from every other statement's by its number `n`. -/
  partial def atom (n : Nat) : List Token → Option (Closed × List Token)
    | .opening :: .word "sym" :: .text s :: .closing :: rest => some (unary "symbol" (constant s), rest)
    | .opening :: .word "str" :: .text s :: .closing :: rest => some (unary "grounded" (unary "string" (constant s)), rest)
    | .opening :: .word "gnd" :: .text s :: .closing :: rest => some (grounded s, rest)
    | .opening :: .word "var" :: .text s :: .word k :: .closing :: rest =>
        some (unary "variable" (constant s!"{s}#{n}.{k}"), rest)
    | .opening :: rest => do
        let (xs, rest) ← atoms n rest
        return (unary "expression" (list xs), rest)
    | _ => none
  partial def atoms (n : Nat) : List Token → Option (List Closed × List Token)
    | .closing :: rest => some ([], rest)
    | rest => do
        let (x, rest) ← atom n rest
        let (xs, rest) ← atoms n rest
        return (x :: xs, rest)
end

/-- The statements of a program, and whether each is a query. -/
partial def statements (n : Nat) : List Token → Option (List (Bool × Closed))
  | [] => some []
  | .opening :: .word "run" :: rest => do
      let (x, rest) ← atom n rest
      match rest with
      | .closing :: rest => return (true, x) :: (← statements (n + 1) rest)
      | _ => none
  | rest => do
      let (x, rest) ← atom n rest
      return (false, x) :: (← statements (n + 1) rest)

/-! ## Replies shown -/

partial def items : Closed → List Closed
  | .node "::" [x, rest] => x :: items rest
  | _ => []

/-- The output of a reply, its texts one after the other. -/
partial def outputText : Closed → String
  | .node "text" [.node t [], rest] => t ++ outputText rest
  | _ => ""

partial def shown : Closed → String
  | .node "symbol" [x] | .node "variable" [x] | .node "grounded" [x] | .node "int" [x] | .node "bool" [x]
  | .node "opaque" [x] => shown x
  | .node "string" [x] => "\"" ++ shown x ++ "\""
  | .node "[]" [] => "()"
  | .node "::" [x, rest] => "(" ++ " ".intercalate ((x :: items rest).map shown) ++ ")"
  | .node "expression" [xs] => "(" ++ " ".intercalate ((items xs).map shown) ++ ")"
  | .node h [] => h
  | .node h xs => "(" ++ h ++ " " ++ " ".intercalate (xs.map shown) ++ ")"

/-! ## The events of a run, in the form of cetta --run-observation -/

def hex (s : String) : String :=
  String.join (s.toUTF8.toList.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

/-- The number that a decimal numeral with a fraction or an exponent spells, or an infinity. -/
def float? (s : String) : Option Float := do
  if s == "inf" then return 1.0 / 0.0
  if s == "-inf" then return -1.0 / 0.0
  let (negative, s) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  let (mantissa, exponent) ← match (s.map Char.toLower).splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m, e] => (if e.startsWith "+" then (e.drop 1).toString else e).toInt?.map fun power => (m, power)
    | _ => none
  let (whole, fraction) ← match mantissa.splitOn "." with
    | [w] => some (w, "")
    | [w, f] => some (w, f)
    | _ => none
  let digits ← (whole ++ fraction).toNat?
  let power := exponent - fraction.length
  let x := Float.ofScientific digits (power < 0) power.natAbs
  return if negative then -x else x

def sixteen (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

/-- The tokens of an answer; the variables of a run are numbered as they are met. -/
partial def value : Closed → StateM (Array String) (List String)
  | .node "expression" [xs] => do
      let parts ← (items xs).mapM value
      return s!"[\"expression\",{parts.length}]" :: parts.flatten
  | .node "symbol" [.node x _] => return [s!"[\"symbol\",\"{hex x}\"]"]
  | .node "variable" [.node x _] => do
      let seen ← get
      match seen.idxOf? x with
      | some i => return [s!"[\"variable\",{i}]"]
      | none => set (seen.push x); return [s!"[\"variable\",{seen.size}]"]
  | .node "grounded" [.node kind [.node x _]] => return [match kind with
      | "int" => match x.toInt? with
          | some i => if -(2 ^ 63 : Int) ≤ i && i < (2 ^ 63 : Int) then s!"[\"integer\",\"{i}\"]" else s!"[\"big-integer\",\"{hex x}\"]"
          | none => s!"[\"integer\",\"{x}\"]"
      | "string" => s!"[\"string\",\"{hex x}\"]"
      | "bool" => s!"[\"boolean\",{x == "tt"}]"
      | "opaque" => match float? x with
          | some d => s!"[\"float64\",\"{sixteen d.toBits.toNat}\"]"
          | none => "[\"value\",\"(opaque 1)\"]"
      | "space" => s!"[\"space\",{x}]"
      | "mark" => s!"[\"internal-tag\",{x}]"
      | other => s!"[\"value\",\"({other} 1)\"]"]
  | .node "grounded" [.node h xs] => return [s!"[\"value\",\"({h} {xs.length})\"]"]
  | .node h xs => return [s!"[\"unobserved\",\"{if xs.isEmpty then h else s!"({h} {xs.length})"}\"]"]

/-- A reason as a reader sees it, within the quotes of an event. -/
partial def reason : Closed → String
  | .node "symbol" [x] | .node "grounded" [x] | .node "int" [x] | .node "bool" [x] | .node "opaque" [x] => reason x
  | .node "variable" [x] => "$" ++ reason x
  | .node "string" [x] => "\\\"" ++ reason x ++ "\\\""
  | .node "expression" [xs] => "(" ++ " ".intercalate ((items xs).map reason) ++ ")"
  | .node "[]" [] => "()"
  | .node "::" [x, rest] => "(" ++ " ".intercalate ((x :: items rest).map reason) ++ ")"
  | .node h xs =>
      let name := String.join (h.toList.map fun c =>
        if c == '"' || c == '\\' then s!"\\{c}" else if c.toNat < 0x20 then "\\u" ++ ((sixteen c.toNat).drop 12).toString else c.toString)
      if xs.isEmpty then name else "(" ++ name ++ String.join (xs.map fun x => " " ++ reason x) ++ ")"

/-- The events of the replies to a program of `declared` queries. -/
def printed (declared : Nat) (rs : List Closed) : List String := Id.run do
  let mut lines := ["{\"event\":\"header\",\"version\":1,\"answers\":\"definition\"}"]
  let mut seen : Array String := #[]
  let mut query := 0
  let mut settled := 0
  let mut opened := false
  for r in rs do
    let .node how [given, output, _] := r | continue
    query := query + 1
    lines := s!"\{\"event\":\"begin\",\"query\":{query}}" :: lines
    if let .node "text" _ := output then
      lines := s!"\{\"event\":\"effect\",\"query\":{query},\"channel\":0,\"bytes\":\"{hex (outputText output)}\"}" :: lines
    if how == "reply" then
      for x in items given do
        let (tokens, seen') := (value x).run seen
        seen := seen'
        lines := s!"\{\"event\":\"answer\",\"query\":{query},\"value\":[{",".intercalate tokens}],\"complete\":true}" :: lines
      lines := s!"\{\"event\":\"end\",\"query\":{query},\"stop\":0}" :: lines
      settled := settled + 1
    else
      opened := given matches .node "notStated" _
      lines := s!"\{\"event\":\"end\",\"query\":{query},\"stop\":{if opened then "\"uncovered\"" else "4"},\"reason\":\"{reason given}\"}" :: lines
  let status := if opened then 6 else if settled < query then 2 else 0
  lines := s!"\{\"event\":\"final\",\"dialect_exit\":{status},\"queries_declared\":{declared},\"queries_unsettled\":{declared - settled}}" :: lines
  return lines.reverse

/-! ## The check -/

/-- The replies of a program along its receipt (`Receipts.replies_sound`), and the number of events left. -/
def check (rules : Array RewriteRule) (program : List (Bool × Closed)) (receipt : List Nat) : Option (List Closed × Nat) := do
  let ask := replay rules (receipt.length + 1)
  let (s, rest) ← ask (constant "initial") receipt
  let (rs, left) ← replies ask s program rest
  return (rs, left.length)

/-- How many statements a refused receipt gets through. -/
def through (rules : Array RewriteRule) (program : List (Bool × Closed)) (receipt : List Nat) : Nat :=
  ((List.range program.length).reverse.find? fun n => (check rules (program.take n) receipt).isSome).getD 0

def shownReply (n : Nat) : Closed → String
  | .node how [given, output, _] =>
      let said := if how == "reply" then " ".intercalate ((items given).map shown) else "failure " ++ shown given
      s!"  {n}: {said}{if outputText output == "" then "" else "   output " ++ (outputText output).quote}"
  | _ => s!"  {n}: ?"

/-- Whether `rules` are the rules of the theory that a module file names last, with all it is made of, and that theory has
no equations: the rules that CeTTa compiles, no more and no fewer. -/
def isTheDefinition (language : Except Mettapedia.GSLT.LanguageDef.ModuleSource.Error LanguageDef.Source) (rules : List RewriteRule) : Bool :=
  match language with
  | .ok l => l.rewrites == rules && l.equations.isEmpty
  | .error _ => false

/- Re-read the module tree at the replay boundary. An old build of
the definition cannot authorize a receipt against a changed rule. -/
namespace ReplaySource
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/module/definitions/PeTTaText.module" as Current
end ReplaySource

#guard isTheDefinition ReplaySource.PeTTa.language PeTTaDefinition.rules
#guard isTheDefinition ReplaySource.PeTTaText.language PeTTaDefinition.textRules
#guard isTheDefinition HEDefinition.Source.HE.language HEDefinition.rules

/-- The events of a receipt that name rules, 16 bits each, the low byte first. -/
def readReceipt (path : String) : IO (List Nat) := do
  let bytes ← IO.FS.readBinFile path
  unless bytes.size % 2 == 0 do throw (IO.userError "incomplete receipt word")
  let events := (List.range (bytes.size / 2)).map fun i => bytes[2 * i]!.toNat + 256 * bytes[2 * i + 1]!.toNat
  return events.filter (· < 0xE000)

end Mettapedia.Languages.MeTTa.CheckReceipts

open Mettapedia.Languages.MeTTa.CheckReceipts in
def main (args : List String) : IO UInt32 := do
  let usage := IO.userError "petta|petta-text|he LIST [full]"
  let language :: path :: options := args | throw usage
  let rules ← match language with
    | "petta" => pure Mettapedia.Languages.MeTTa.PeTTaDefinition.rules
    | "petta-text" => pure Mettapedia.Languages.MeTTa.PeTTaDefinition.textRules
    | "he" => pure Mettapedia.Languages.MeTTa.HEDefinition.rules
    | _ => throw usage
  let table := rules.toArray
  let mut refused := 0
  let entries := ((← IO.FS.readFile path).splitOn "\n").map String.trimAscii |>.filter (!·.isEmpty)
  if entries.isEmpty then throw (IO.userError "empty receipt list")
  for line in entries do
    let fields := (line.toString.splitOn " ").filter (!·.isEmpty)
    let program :: receipt :: more := fields | throw (IO.userError s!"missing receipt in {line}")
    unless more.length ≤ 1 do throw (IO.userError s!"unexpected fields in {line}")
    let some read := statements 0 (tokens (← IO.FS.readFile program).toList []) | throw (IO.userError s!"{program} cannot be read")
    let events ← readReceipt receipt
    let declared := (read.filter (·.1)).length
    let refuse (what : String) : IO Unit := IO.println s!"refused {program}: {what}"
    match check table read events with
    | some (rs, 0) =>
        let same ← match more with
          | file :: _ => do pure ((← IO.FS.readFile file).splitOn "\n" == printed declared rs ++ [""])
          | [] => pure true
        if same then
          IO.println s!"accepted {program}: {events.length} rules, replies to {rs.length} of {declared} queries{if more.isEmpty then "; what the run printed is not looked at" else ", as printed"}"
          if options.contains "full" then IO.println ("\n".intercalate (rs.zipIdx.map fun (r, i) => shownReply (i + 1) r))
        else
          refused := refused + 1
          refuse "the run did not print the replies that its receipt gives"
    | some (_, left) => refused := refused + 1; refuse s!"{left} rules after the last query"
    | none => refused := refused + 1; refuse s!"at statement {through table read events + 1}"
  return if refused == 0 then 0 else 1
