module

public import Mettapedia.Tools.ProofsByCases.Search
public meta import Mettapedia.Tools.ProofsByCases.Search
public import Mettapedia.Tools.ProofsByCases.Writing
public meta import Mettapedia.Tools.ProofsByCases.Writing

/-!
# Finding proofs by cases: a program with hints

A `Page` has the clauses that are to be shown, each from clauses before it. `Page.run` is a program that looks for their
proofs. What the search cannot see by itself is said in a file with hints.

A line of this file has a kind, the names of the clauses that are meant, a colon, and what is said. `X*` means every
name that begins with `X`. For a clause `F` that is shown by induction over its first premise, `F/C` is the case in
which this premise holds by the clause `C`. A line that begins with a space goes on with the line before it, and a line
that begins with `--` is not read. These are the kinds.

* `cases F : J ...`: premises with these judgments are looked at by cases, and with `whole F : J ...` they are not.
* `argument 0 1 : J ...`: only if one of these arguments begins with an operation.
* `begins O ... : J ...`: only if this argument begins with one of the operations `O`.
* `open F : J ...`: what is known of these judgments becomes a premise, and with `close F : J ...` it does not.
* `variable F : J ...`: this only for a variable.
* `use F : C ...`: these clauses may be used for a goal, although their judgments have definitions. With `not F : C ...`
  they are not used.
* `known F : C ...`: these clauses are used on what is known, which is their first premise. With `without F : C ...`
  they are not. `again F : C ...`: also on what such a clause gave, and `single F : C ...`: if only the first argument
  begins with an operation. `forward F : C ...`: these have two premises, and both have to be known.
* `equation F : C ...`: these clauses are used for equations.
* `ask F : J ...`: these judgments may be asked although nothing is known of them. `with O : J ...`: the same for every
  clause in which the operation `O` stands.
* `seek F : J ...`: the clauses of `use` are tried for these judgments even if something in the goal is unknown.
  `late F : J ...`: they are tried before the definition of the judgment. `loose F : J ...`: the definition is used even
  if something is unknown. `soon F : J ...`: such a judgment says what an unknown is, if one of the arguments that
  `argument` names begins with an operation.
* `first F : j <- p ; q`: `j` is shown first in every state that has the premises `p` and `q`.
* `way F : a = b ; c`: an equation with the left side `a` is shown through `b` and `c`. Without `a =` it is every
  equation of the clause.
* `induction : C ...`: these clauses are shown by induction over their first premise.
* `set F : O ...`: options. `extending`, `splitting`, `postponed` and `ending` are those of `Guide`, and with `every`
  the lines `begins` do not count.

`first F 2 : ...` and `way F 2 : ...` are only for states with two more unknowns than the clause. In both a number is an
unknown of the clause, `x0` is a bound variable, and a capital letter stands for anything (`Notation.pattern`).
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Tools.ProofsByCases

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness CodedDerivations
open Search (schemeNumber)
open TypedSearch (TypedGuide)

/-- **A page for which proofs are looked for.** -/
structure Page where
  /-- What a proof may use, the clauses, and the names of everything. -/
  names : Notation
  /-- The operations. -/
  table : DefinitionCode
  /-- A clause is shown from the clauses before this place. -/
  limit : Nat → Nat
  /-- The clauses from this place on, up to `firstShown`, are definitions of judgments. -/
  firstDefinition : Nat
  /-- The first clause that is to be shown. The clauses before it say when the judgments hold. -/
  firstShown : Nat
  /-- The equations of the logic. -/
  logic : TypedGuide
  /-- The clause by which equal arguments give equal terms for an unknown. -/
  replacing : Nat

/-! ## Reading hints -/

/-- A line of a file with hints. -/
structure Hint where
  kind : String
  about : List String
  text : String

/-- The kinds of lines. -/
def hintKinds : List String :=
  ["cases", "whole", "argument", "begins", "open", "close", "variable", "use", "not", "known", "without", "again",
    "single", "forward", "equation", "ask", "with", "seek", "late", "loose", "soon", "first", "way", "induction", "set"]

/-- The words of a line. -/
def wordsIn (text : String) : List String := (text.splitOn " ").filter (· ≠ "")

/-- The lines of a file. -/
def hintsOf (text : String) : Except String (List Hint) :=
  let lines := (text.splitOn "\n").filter fun line => !line.startsWith "--"
  (ProofTexts.entries ("\n".intercalate lines)).mapM fun (head, text) => match wordsIn head with
    | kind :: about =>
        if hintKinds.contains kind then return ⟨kind, about, text⟩ else throw s!"no kind of hints: {kind}"
    | [] => throw s!"a line without a kind: {text}"

/-- Whether a clause is meant. -/
def isMeant (name pattern : String) : Bool :=
  if pattern.endsWith "*" then name.startsWith (pattern.dropEnd 1).toString else name == pattern

/-- The lines of a kind for a clause. -/
def hintsFor (hints : List Hint) (kind name : String) : List Hint :=
  hints.filter fun h => h.kind == kind && (h.about.head?).any (isMeant name)

/-- The number of a name. -/
def placeOf (names : Std.HashMap String Nat) (what name : String) : Except String Nat := match names[name]? with
  | some i => return i
  | none => throw s!"no {what} has the name {name}"

mutual
/-- Whether an operation stands in a term. -/
partial def hasOperation (i : Nat) : SchemeTree → Bool
  | .idx _ => false
  | .node (.inl (.operation j _)) fields => i == j || hasOperations i fields
  | .node _ fields => hasOperations i fields

partial def hasOperations (i : Nat) : Fields (HeadCode ⊕ Nat) → Bool
  | .nil => false
  | .cons _ t rest => hasOperation i t || hasOperations i rest
end

/-- The clauses that say when a judgment holds. -/
def Page.meaningsOf (P : Page) (judgment : Nat) : List Nat :=
  (P.names.subject.clauses.toList.take P.firstShown).zipIdx.filterMap fun (c, i) =>
    if schemeNumber c.conclusion == some judgment then some i else none

/-- **What the search is told for one clause**, and the judgments that may be asked although nothing is known of them.
The clause stands at `place`, and `c` is what is asked: the clause itself or a case of it. -/
def Page.guide (P : Page) (hints : List Hint) (place : Nat) (name : String) (c : InferenceCode) :
    Except String (Guide × List Nat) := do
  let S := P.names.subject
  let words (kind : String) : List String := (hintsFor hints kind name).flatMap fun h => wordsIn h.text
  let judgmentsIn (names : List String) : Except String (List Nat) := names.mapM (placeOf S.judgments "judgment")
  let judgments (kind : String) : Except String (List Nat) := judgmentsIn (words kind)
  let clauses (kind : String) : Except String (List Nat) := do
    return (← (words kind).mapM (placeOf S.names "clause")).filter (· < P.limit place)
  let pattern (text : String) : Except String Tree := match (ProofTexts.phrases (ProofTexts.wordsOf text)).1 with
    | [p] => P.names.pattern p
    | _ => throw s!"this is not one term: {text}"
  let patterns (text : String) : Except String (List Tree) := (text.splitOn " ; ").mapM pattern
  let number (h : Hint) : Option Nat := (h.about[1]?).bind String.toNat?
  let options := words "set"
  let isCase := name.contains '/'
  -- premises by cases
  let whole ← judgments "whole"
  let least := ((← judgments "cases").filter fun j => !whole.contains j).map fun j => (j, P.meaningsOf j)
  let arguments ← (hints.filter (·.kind == "argument")).mapM fun h =>
    return (h.about.filterMap String.toNat?, ← judgmentsIn (wordsIn h.text))
  let beginnings ← (hints.filter (·.kind == "begins")).mapM fun h =>
    return (← h.about.mapM (placeOf S.operations "operation"), ← judgmentsIn (wordsIn h.text))
  -- what is known
  let close ← judgments "close"
  let concluded := (((S.clauses[place]?).bind fun F => schemeNumber F.conclusion).toList).filter (· != P.logic.relation)
  let without ← clauses "without"
  let known := (← clauses "known").filter fun i => !without.contains i
  -- goals
  let not ← clauses "not"
  let first ← (hintsFor hints "first" name).mapM fun h => do
    let (shown, premises) := match h.text.splitOn " <- " with
      | [shown, premises] => (shown, premises)
      | _ => (h.text, "")
    let premises ← if premises.isEmpty then pure [] else patterns premises
    return (number h, premises.map (schemeOf id 0), schemeOf id 0 (← pattern shown))
  let ways ← (hintsFor hints "way" name).mapM fun h => match h.text.splitOn " = " with
    | [left, terms] => return (number h, some (← pattern left), ← patterns terms)
    | _ => return (number h, none, ← patterns h.text)
  let asked ← (hints.filter fun h => h.kind == "with").mapM fun h => do
    let operations ← h.about.mapM (placeOf S.operations "operation")
    let stands (o : Nat) : Bool := hasOperation o c.conclusion || c.premises.any fun p => hasOperation o p.judgment
    if operations.any stands then judgmentsIn (wordsIn h.text) else return []
  let guide : Guide := { P.logic with
    others := P.logic.others ++ (← clauses "equation")
    excluded := P.logic.excluded ++ not
    isDefinition := fun i => P.firstDefinition ≤ i && i < P.firstShown
    through := ways.flatMap fun (_, left, terms) => if left.isNone then terms else []
    least := fun j => (least.find? (·.1 == j)).map (·.2)
    principal := fun j => (arguments.filter (·.2.contains j)).flatMap (·.1)
    heads := fun j => if options.contains "every" then none else (beginnings.find? (·.2.contains j)).map (·.1)
    opening := ((if isCase then concluded else []) ++ (← judgments "open")).filter fun j => !close.contains j
    ofVariables := ← judgments "variable"
    admissible := (← clauses "use").filter fun i => !not.contains i
    inductions := known.filterMap fun i =>
      (((S.clauses[i]?).bind fun F => F.premises.head?).bind fun p => schemeNumber p.judgment).map (·, i)
    repeated := ← clauses "again"
    single := ← clauses "single"
    forward := ← clauses "forward"
    sought := ← judgments "seek"
    late := ← judgments "late"
    loose := ← judgments "loose"
    showing := ← judgments "soon"
    cuts := first
    ways := ways.filterMap fun (n, left, terms) => left.map fun a => (n, a, terms)
    extending := options.contains "extending"
    splitting := options.contains "splitting"
    postponed := options.contains "postponed"
    ending := options.contains "ending"
    -- The first premise of a case has been looked at by cases already.
    taken := if isCase then [0] else []
    replacing := P.replacing }
  return (guide, asked.flatten ++ (← judgments "ask"))

/-! ## Looking for proofs -/

/-- The cases of an induction over the first premise of a clause, each with its name. -/
def Page.casesOf (P : Page) (name : String) (c : InferenceCode) : List (String × InferenceCode) :=
  let R := P.names.subject.reasoning
  match c.premises with
  | ⟨[], [], h⟩ :: _ => ((schemeNumber h).map P.meaningsOf).getD [] |>.filterMap fun i => do
      let r ← P.names.subject.clauses[i]?
      let hypotheses := r.premises.filterMap (inductionHypothesis R.arity c 0 h r.unknowns)
      return (s!"{name}/{(P.names.clauses[i]?).getD "?"}", ← c.caseOf R.arity R.fuel h r hypotheses)
  | _ => []

/-- What is asked for a clause, each with its name: the clause itself, or the cases of an induction. -/
def Page.goals (P : Page) (hints : List Hint) (name : String) (c : InferenceCode) : List (String × InferenceCode) :=
  if hints.any fun h => h.kind == "induction" && (wordsIn h.text).contains name then P.casesOf name c
  else [(name, c)]

/-- What was found for a clause: the text of its proof, or a message. The number of steps comes first. -/
abbrev Found := Nat × Except String String

/-- **Looks for the proof of a clause**, up to the depth `depth` and with so many steps for each depth. The proof is
checked, and so is what the reader makes of its text. -/
def Page.find (P : Page) (hints : List Hint) (trace : Bool) (depth steps : Nat) (name : String) : Found := Id.run do
  let S := P.names.subject
  let some place := S.names[name]? | return (0, throw s!"no clause has the name {name}")
  let some c := S.clauses[place]? | return (0, throw s!"no clause has the name {name}")
  if place < P.firstShown then
    return (0, throw s!"{name} needs no proof: it belongs to the logic or to the definition of a judgment")
  let before := S.clauses.toList.take (P.limit place)
  let T := { P.table with inferences := before }
  let known (i : Nat) : Option InferenceCode := if i < before.length then S.known i else none
  let right (p : Reasoning.Proof) : Bool := p.proves S.reasoning known c
  let goals := P.goals hints name c
  let mut proofs : List Reasoning.Proof := []
  let mut missing : List String := []
  let mut spent := 0
  for (goal, c) in goals do
    match P.guide hints place goal c with
    | .error message => return (spent, throw s!"{goal}: {message}")
    | .ok (guide, asked) =>
      let guide := { guide with trace := if trace then some P.names.state else none }
      let mut found := false
      for n in List.range (depth + 1) do
        let (p, memory) := attempt T S.reasoning guide asked n steps c
        spent := spent + (steps - memory.steps)
        if let some p := p then
          proofs := proofs ++ [p]
          found := true
          break
      unless found do missing := missing ++ [goal]
  unless missing.isEmpty do return (spent, throw s!"no proof: {" ".intercalate missing}")
  let proof : Reasoning.Proof := match goals, proofs with
    | [(goal, _)], [p] => if goal == name then p else .step (.induction 0) (.cons p .nil)
    | _, ps => .step (.induction 0) (ps.foldr .cons .nil)
  unless right proof do return (spent, throw s!"what was found is not a proof of {name}")
  let text := P.names.entry name c proof
  match S.proofs [text] with
  | ([], [(_, p)]) =>
      if right p then return (spent, return text) else return (spent, throw s!"the text says something else: {text}")
  | (messages, _) => return (spent, throw s!"the text is not read: {" ".intercalate messages}")

/-! ## The program -/

/-- What the program is asked. -/
structure Request where
  hints : System.FilePath
  depth : Nat := 8
  steps : Nat := 60000
  jobs : Nat := 1
  words : List String := []

/-- Reads the options. What is left are the command and the names. -/
partial def Request.read (r : Request) : List String → Request
  | "--hints" :: file :: rest => { r with hints := file }.read rest
  | "--depth" :: n :: rest => { r with depth := n.toNat! }.read rest
  | "--steps" :: n :: rest => { r with steps := n.toNat! }.read rest
  | "--jobs" :: n :: rest => { r with jobs := n.toNat! }.read rest
  | words => { r with words }

/-- How the program is used. -/
def usage : String := "find NAME ...    looks for the proofs of these clauses, or of all clauses if there is no name
trace NAME       the same for one clause, and writes every state that is taken up
show NAME ...    writes what is asked for these clauses, with the cases of an induction

options, before the command:
--hints FILE     the file with the hints
--depth N        how many definitions and inferences are used one after the other at most
--steps N        how many steps are spent at most for each depth
--jobs N         how many proofs are looked for at the same time"

/-- Runs the search for these clauses. The proofs are written to the output, and what else there is to say to the error
output. The result is the number of clauses without a proof. -/
def Page.findAll (P : Page) (r : Request) (hints : List Hint) (trace : Bool) (names : List String) : IO Nat := do
  let out ← IO.getStdout
  let names := names.toArray
  let next ← IO.mkRef 0
  let missing ← IO.mkRef 0
  let worker : IO Unit := do
    repeat
      let some name := names[← next.modifyGet fun k => (k, k + 1)]? | break
      let start ← IO.monoMsNow
      let (steps, result) := P.find hints trace r.depth r.steps name
      match result with
      | .ok text => out.putStr (text ++ "\n")
      | .error message =>
          missing.modify (· + 1)
          IO.eprintln message
      out.flush
      IO.eprintln s!"{name}: {steps} steps, {(← IO.monoMsNow) - start} ms"
  let workers ← (List.range (max 1 r.jobs)).mapM fun _ => IO.asTask worker .dedicated
  for w in workers do IO.ofExcept w.get
  missing.get

/-- **The program**: `find`, `trace` and `show`, as `usage` says. -/
def Page.run (P : Page) (file : System.FilePath) (args : List String) : IO UInt32 := do
  let r := Request.read { hints := file } args
  let S := P.names.subject
  let hints ← match hintsOf (← IO.FS.readFile r.hints) with
    | .ok hints => pure hints
    | .error message => throw (IO.userError s!"{r.hints}: {message}")
  match r.words with
  | "find" :: names =>
      let all := P.names.clauses.toList.drop P.firstShown
      let missing ← P.findAll r hints false (if names.isEmpty then all else names)
      IO.eprintln s!"{missing} without a proof"
      return if missing == 0 then 0 else 1
  | ["trace", name] => return if (← P.findAll r hints true [name]) == 0 then 0 else 1
  | "show" :: names =>
      for name in names do
        let some c := (S.names[name]?).bind (S.clauses[·]?) | IO.eprintln s!"no clause has the name {name}"
        for (goal, c) in P.goals hints name c do IO.println s!"{goal}: {P.names.state c}"
      return 0
  | _ =>
      IO.println usage
      return 2

end Mettapedia.Tools.ProofsByCases
