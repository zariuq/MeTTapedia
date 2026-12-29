module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseTerms

/-!
# Reading clauses after their vocabulary

A constructor notation and a judgment notation can contain the same
word. Check the sort at each port before choosing a reading. In
particular, a word such as "not" at the beginning of a premise can
have an object reading as well as a logical reading.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
open LbnfDecode (Decode)

def namedCall (head : String) (args : Words) : String :=
  head ++ "(" ++ Printer.commas args ++ ")"

/-- A standalone underscore in a positive judgment requires a binding
of the name `_`. Nested terms and quoted constructors keep their
ordinary spelling. -/
def admissible (negative bound : Bool) (args : Words) :=
  negative || bound || !args.contains "_"

theorem positive_iff (bound : Bool) (args : Words) :
    admissible false bound args ↔ bound ∨ "_" ∉ args := by
  simp [admissible]

def statements (v : Vocabulary) (t : Chart) (negative bound : Bool) (xs : Words) : List String := Id.run do
  let mut found := #[]
  for j in v.judgments do
    if xs.head? == some j.head then
      if let some args := inside "(" (xs.drop 1) then
        let arities := [j.sorts.length,j.optional.count false] ++ (if negative then [j.inputs] else [])
        for n in arities.eraseDups do
          let some types := if negative && j.inputs == n then some (j.sorts.take n) else j.columns n
            | continue
          for values in typedArgs v t types args do
            if admissible negative bound values then found := found.push (namedCall j.head values)
    for form in j.forms do
      let .ok s := j.reading form | continue
      for args in matchesOf v t s true {} s.places xs do
        if admissible negative bound args then found := found.push (namedCall j.head args)
  return found.toList.eraseDups

def movement (v : Vocabulary) (t : Chart) (sign : String) (xs : Words) (sort : String := "") : List String := Id.run do
  let mut rows := #[]
  for (left,right) in cuts sign xs do
    for p in offered v t left sort do
      for q in offered v t right sort do
        rows := rows.push (p.text ++ " " ++ sign ++ " " ++ q.text)
  return rows.toList.eraseDups

def parameters (xs : Words) : Types := Id.run do
  let mut fields := []
  for row in divide "," xs do
    if let x :: ":" :: dom := row then
      if let some ty := dom.getLast? then fields := (x,ty) :: fields
  return fields

def explicit (xs : Words) : Types :=
  match xs with
  | _ :: "." :: declarations => parameters declarations
  | _ :: fields => parameters ((inside "(" fields).getD [])
  | [] => []

def simpleTest (v : Vocabulary) (t : Chart) (xs : Words) (bound diagnose : Bool) : List String := Id.run do
  let mut out := statements v t diagnose bound xs
  if let "not" :: rest := xs then
    out := out ++ (statements v t true bound rest).map ("not " ++ ·)
  if let x :: "#" :: arg := xs then
    out := out ++ (offered v t arg).map fun p => x ++ " # " ++ p.text
  if let "[" :: ty :: "]" :: rest := xs then
    for sign in ["==","/=","~>","~>*"] do
      out := out ++ (movement v t sign rest ty).map (("[" ++ ty ++ "] ") ++ ·)
  return (out ++ movement v t "~>" xs ++ movement v t "~>*" xs).eraseDups

def tests (v : Vocabulary) (known : Types) (diagnose : Bool) : Nat → Words → List String
  | 0,_ => []
  | n+1,xs => Id.run do
    let mut result := #[]
    if let "fresh" :: x :: ":" :: ty :: "in" :: fields := xs then
      if let some inner := inside "{" fields then
        for body in tests v ((x,ty) :: known) diagnose n inner do
          result := result.push ("fresh " ++ localName x ++ ":" ++ ty ++ " in { " ++ body ++ " }")
    let bound := (known.lookup "_").isSome
    for reading in simpleTest v (chart v known xs) xs bound diagnose do result := result.push reading
    for (a,b) in cuts "," xs do
      let firsts := if a.head? == some "fresh" then tests v known diagnose n a
        else simpleTest v (chart v known a) a bound diagnose
      for first in firsts do
        for rest in tests v known diagnose n b do result := result.push (first ++ ", " ++ rest)
    return result.toList.eraseDups

inductive Section where
  | equations | rewrites | inferences
  deriving BEq, Repr

structure Header where
  before : Words
  tests : Words
  conclusion : Words
  named : Bool
  turnstile : Bool
  deriving BEq, Repr

def headers (xs : Words) : List Header := Id.run do
  if let [(left,right)] := cuts "|-" xs then
    if let (decl,ps) :: _ := cuts "|" left then
      return [⟨decl,ps,right,true,true⟩]
    return [⟨left,[],right,true,true⟩]
  let (before,body) := ((cuts ":" xs).head?).getD ([],xs)
  let nameGiven := !before.isEmpty
  if let "if" :: rest := body then
    return (cuts "then" rest).map fun (ps,out) => ⟨before,ps,out,nameGiven,false⟩
  return [⟨before,[],body,nameGiven,false⟩]

def Header.render (h : Header) (ps conclusion : String) : String := Id.run do
  if h.turnstile then
    return code h.before ++ (if ps.isEmpty then "" else " | " ++ ps) ++ " |- " ++ conclusion
  let label := if h.named then code h.before ++ ": " else ""
  return label ++ (if ps.isEmpty then "" else "if " ++ ps ++ " then ") ++ conclusion

/-- The diagnostic pass asks whether permitting the output spelling
of a negative call would explain a failure. Only the ordinary pass
can supply the text of a clause. -/
def readingCandidates (v : Vocabulary) (kind : Section) (known : Types) (words : Words)
    (diagnose : Bool) : List String := Id.run do
  let mut result := #[]
  for h in headers words do
    let types := explicit h.before ++ known
    let pre := if h.tests.isEmpty then [""] else tests v types diagnose (h.tests.length+1) h.tests
    if pre.isEmpty then continue
    let t := chart v types h.conclusion
    let cs := match kind with
      | .equations => movement v t "=" h.conclusion ++ movement v t "==" h.conclusion
      | .rewrites => movement v t "~>" h.conclusion
      | .inferences => statements v t diagnose (types.lookup "_").isSome h.conclusion
    for ps in pre do
      for c in cs do result := result.push (h.render ps c)
  return result.toList.eraseDups

/-- A word without a declared sort can occur at several typed places.
For instance the same name can be a field of a constructor and the
argument of a judgment. Try the sorts connected by silent productions
in the chart. The most general compatible sort must be unique. A
reading requiring no conversion already has all of its constructors.
Only the word grammar can introduce these implicit constructors. -/
def sharedWordSorts (v : Vocabulary) (kind : Section) (known : Types)
    (words : Words) (plain : String) : Types := Id.run do
  let edges := v.constructors.filterMap fun op => op.injection.map (·,op.sort)
  if edges.isEmpty then return []
  let sorts := (edges.flatMap fun (s,t) => [s,t]).eraseDups
  let [h] := headers words | return []
  let fixed := explicit h.before ++ known
  let input := h.tests ++ h.conclusion
  let mut inferred := []
  for x in input.eraseDups do
    if !name x || keyword v x || (fixed.lookup x).isSome || input.count x < 2 then continue
    let candidates := sorts.filterMap fun s =>
      let rs := readingCandidates v kind ((x,s) :: known) words false
      if rs.isEmpty then none else some (s,rs)
    if candidates.any (fun (_,rs) => rs.contains plain) then continue
    let greatest := candidates.filter fun (s,_) => candidates.all fun (t,_) =>
      !(injections v {sort := t,text := x} s).isEmpty
    if let [(s,_)] := greatest then inferred := (x,s) :: inferred
  return inferred

def clause (v : Vocabulary) (kind : Section) (known : Types) (words : Words) : Decode String := do
  match readingCandidates v kind known words false with
  | [one] =>
    let more := sharedWordSorts v kind known words one
    if more.isEmpty then return one
    match readingCandidates v kind (more ++ known) words false with
    | [resolved] => return resolved
    | [] => throw s!"no reading of {code words}"
    | a::b::_ => throw s!"a clause has two readings: {a} and {b}"
  | [] =>
    if !(readingCandidates v kind known words true).isEmpty then
      throw "an output is left out or written _ only after not"
    throw s!"no reading of {code words}"
  | a::b::_ => throw s!"a clause has two readings: {a} and {b}"

end Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseWords
