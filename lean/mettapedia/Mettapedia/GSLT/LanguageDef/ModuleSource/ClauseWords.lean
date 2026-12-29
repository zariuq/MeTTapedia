module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Clause boundaries in a language with its own notation

The module grammar supplies declarations. The terms of a clause may
also contain the terminals of its theory. The scanner preserves quoted
labels, ignores comments and keeps balanced delimiters together. A
semicolon inside a collection or a quoted literal does not end a row.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
open Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation (quoted block longest)
open LbnfDecode (Decode)

abbrev Words := List String

def scanFrom : Nat → List Char → Decode Words
  | _,[] => return []
  | 0,_ => throw "unconsumed module text"
  | n+1,'-' :: '-' :: rest => scanFrom n (rest.dropWhile (· != '\n'))
  | n+1,'{' :: '-' :: rest => do
    let some after := block 0 rest | throw "unclosed block comment"
    scanFrom n after
  | n+1,'"' :: rest => do
    let some (_,after) := quoted '"' rest | throw "unclosed string"
    let raw := String.ofList ('"' :: rest.take (rest.length-after.length))
    return raw :: (← scanFrom n after)
  | n+1,'«' :: rest => do
    let inside := rest.takeWhile (· != '»')
    let _ :: more := rest.drop inside.length | throw "unclosed quoted identifier"
    return ("«" ++ String.ofList inside ++ "»") :: (← scanFrom n more)
  | n+1,c :: rest => do
    if c.isWhitespace then return ← scanFrom n rest
    if Identifier.initial c then
      let (name,xs) := Identifier.read c rest
      return String.ofList name :: (← scanFrom n xs)
    if c.isDigit then
      let digits := rest.takeWhile Char.isDigit
      return String.ofList (c :: digits) :: (← scanFrom n (rest.drop digits.length))
    let mark := longest ["::=","|-","->","<-","::","~>*","~>","...","/=","==","!=","\\/"] (c :: rest)
    if mark.isEmpty then return String.singleton c :: (← scanFrom n rest)
    return String.ofList mark :: (← scanFrom n ((c :: rest).drop mark.length))

def scan (s : String) := scanFrom s.length s.toList

def matching : String → Option String
  | "(" => some ")"
  | "[" => some "]"
  | "{" => some "}"
  | _ => none

def closing (x : String) : Bool := [")","]","}"].contains x

def balanced (xs : Words) : Bool := Id.run do
  let mut stack := []
  for x in xs do
    if let some stop := matching x then stack := stop :: stack
    else if closing x then
      if stack.head? != some x then return false
      stack := stack.drop 1
  return stack.isEmpty

/-- All the positions at which a connective belongs to this level.
A connective which is also a terminal can have more than one candidate. -/
def positions (word : String) (xs : Words) : List Nat := Id.run do
  let mut stack := []
  let mut found := #[]
  for (x,i) in xs.zipIdx do
    if stack.isEmpty && x == word then found := found.push i
    if let some stop := matching x then stack := stop :: stack
    else if closing x then stack := stack.drop 1
  return found.toList

def cuts (word : String) (xs : Words) : List (Words × Words) :=
  (positions word xs).map fun i => (xs.take i,xs.drop (i+1))

def divide (word : String) (xs : Words) : List Words := Id.run do
  let mut start := 0
  let mut out := #[]
  for i in positions word xs do
    out := out.push ((xs.drop start).take (i-start))
    start := i+1
  return (out.push (xs.drop start)).toList

def inside (left : String) (xs : Words) : Option Words := do
  let right ← matching left
  guard (xs.head? == some left && xs.getLast? == some right)
  let body := (xs.drop 1).dropLast
  guard (balanced body)
  return body

def name (s : String) : Bool :=
  if s.startsWith "«" then s.endsWith "»"
  else match s.toList with
    | c::cs => Identifier.initial c && cs.all Identifier.subsequent
    | _ => false

def localName (s : String) : String := Id.run do
  if s.startsWith "«" && s.endsWith "»" then
    let raw := ((s.drop 1).dropEnd 1).toString
    if name raw then return raw
  return s

def joint : Words → Words
  | "!" :: "[" :: rest => "![" :: joint rest
  | x :: rest => x :: joint rest
  | [] => []

def code (xs : Words) := String.intercalate " " (joint xs)

structure Part where
  header : Words
  body : Words
  deriving DecidableEq, Repr

/-- A stream of named sections. The last part can contain the file
entry or a theory reference with no following block. -/
def sections (xs : Words) : Decode (List Part) := do
  let mut stack := []
  let mut start := 0
  let mut body := 0
  let mut out := #[]
  for (x,i) in xs.zipIdx do
    if let some stop := matching x then
      if x == "{" && stack.isEmpty then body := i+1
      stack := stop :: stack
    else if closing x then
      unless stack.head? == some x do throw s!"unmatched delimiter {x}"
      stack := stack.drop 1
      if x == "}" && stack.isEmpty then
        out := out.push (Part.mk ((xs.drop start).take (body-start-1)) ((xs.drop body).take (i-body)))
        start := i+1
  unless stack.isEmpty do throw "missing closing delimiter"
  if start < xs.length then out := out.push ⟨xs.drop start,[]⟩
  return out.toList

#guard balanced ["{","x","[","y","]","}"]
#guard !(balanced ["(","]"])
#guard divide "," ["a","(","x",",","y",")",",","b"] == [["a","(","x",",","y",")"],["b"]]
#guard (scan "x {- -- -} → {- a {- b -} -} ?p[x]").toOption == some ["x","→","?","p","[","x","]"]

-- An unquoted theory join is one grammar terminal. Whitespace between
-- the two characters must not manufacture a join.
#guard (scan "A()\\/B()").toOption == some ["A","(",")","\\/","B","(",")"]
#guard (scan "A()\\ /B()").toOption == some ["A","(",")","\\","/","B","(",")"]

end Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
