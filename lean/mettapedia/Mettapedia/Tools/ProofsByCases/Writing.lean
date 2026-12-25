module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofTexts
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofTexts
public import Mettapedia.Tools.ProofsByCases.States
public meta import Mettapedia.Tools.ProofsByCases.States

/-!
# Finding proofs by cases: texts

`CodedDerivations.ProofTexts` reads the proof of a clause from a text, and it finds most values of the steps by itself.
This file goes the other way.

* `Notation.proof`: the text of a proof. A value is written only if the reader does not find it.
* `Notation.entry`: the same with the name of the clause, in lines, as `proofs%` reads it.
* `Notation.state`: a state as a text, for a person who wants to know what is asked.
* `Notation.pattern`: reads a term in which something is left open.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.Tools.ProofsByCases

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness CodedDerivations
open Search (fieldsOf)
open Reasoning (Proofs)
open ProofTexts (Subject Phrase Used)

/-- **How a page is written**: the names of its operations, its judgments and its clauses, for reading and for
writing. -/
structure Notation where
  subject : Subject
  operations : Array String
  judgments : Array String
  clauses : Array String

/-- The notation with these names. -/
def Notation.ofNames (R : Reasoning) (operations judgments names : List String) (clauses : List InferenceCode) :
    Notation :=
  ⟨ProofTexts.subject R operations judgments names clauses, operations.toArray, judgments.toArray, names.toArray⟩

/-! ## Terms and states -/

/-- A word with what follows it. -/
def group (w : String) (parts : List Phrase) : Phrase :=
  if parts.isEmpty then .word w else .group (.word w :: parts)

/-- The name of a head. -/
def Notation.head (N : Notation) : HeadCode → String
  | .operation i _ => (N.operations[i]?).getD "?"
  | .judgment i _ => (N.judgments[i]?).getD "?"
  | .lambda _ _ => "fun"
  | _ => "?"

mutual
/-- A term. -/
partial def Notation.term (N : Notation) : SchemeTree → Phrase
  | .idx i => .word s!"x{i}"
  | .node (.inl h) fs => group (N.head h) (N.fields fs)
  | .node (.inr n) fs => group (toString n) (N.fields fs)

partial def Notation.fields (N : Notation) : Fields (HeadCode ⊕ Nat) → List Phrase
  | .nil => []
  | .cons _ t rest => N.term t :: N.fields rest
end

/-- A premise: its variables, what it assumes, and what it states. -/
def Notation.premise (N : Notation) (p : PremiseCode) : String :=
  let bound := (List.range p.binders.length).reverse.map fun i => s!"x{i}"
  (if bound.isEmpty then "" else " ".intercalate bound ++ " . ") ++
    String.join (p.hypotheses.map fun h => (N.term h).text ++ " => ") ++ (N.term p.judgment).text

/-- **A state**: what is to be shown, and its premises. The premises have the numbers 0, 1, 2 in this order. -/
def Notation.state (N : Notation) (g : InferenceCode) : String :=
  (N.term g.conclusion).text ++ " <- " ++ " ; ".intercalate (g.premises.map N.premise)

/-- **Reads a pattern.** A number is an unknown of the clause, `x0` a bound variable, and a capital letter stands for
anything. -/
partial def Notation.pattern (N : Notation) (p : Phrase) : Except String Tree := do
  let (w, parts) := p.split
  if let some i := (w.drop 1).toNat? then
    if w.startsWith "x" && parts.isEmpty then return .idx i
  if w.length == 1 && w.front.isUpper then
    return .node (.unknown (firstLetter + (w.front.toNat - 'A'.toNat))) (fieldsOf (← parts.mapM N.pattern))
  if let some i := w.toNat? then return .node (.unknown i) (fieldsOf (← parts.mapM N.pattern))
  let h : HeadCode ← match N.subject.operations[w]?, N.subject.judgments[w]? with
    | some i, _ => pure (.operation i [])
    | none, some i => pure (.judgment i [])
    | none, none => throw s!"no operation and no judgment has the name {w}: {p.text}"
  let some (fields, _) := N.subject.reasoning.arity h | throw s!"the fields of {w} are not known"
  if fields.length ≠ parts.length then throw s!"{w} has {fields.length} fields: {p.text}"
  let terms ← (fields.zip parts).mapM fun (a, q) => return (a.1.length, ← N.pattern q)
  return .node h (terms.foldr (fun (n, t) rest => .cons n t rest) .nil)

/-! ## Proofs -/

/-- The proofs of a list. -/
def listed : Proofs → List Reasoning.Proof
  | .nil => []
  | .cons p ps => p :: listed ps

/-- The values that have to be written for a step: as long as the reader finds another value or none for an unknown,
the first such value is added. -/
partial def Notation.needed (N : Notation) (g : InferenceCode) (u : Used) (parts : List Phrase)
    (values : List SchemeTree) (written : List (Nat × SchemeTree)) : List (Nat × SchemeTree) :=
  let found := N.subject.values g u written parts
  let open' := (values.zipIdx.zip found).find? fun ((v, _), t) => t.all fun t => (N.term t).text != (N.term v).text
  match open' with
  | none => written
  | some ((v, i), _) => if written.any (·.1 == i) then written else N.needed g u parts values (written ++ [(i, v)])

/-- A step that uses a premise or a clause. -/
def Notation.use (N : Notation) (g : InferenceCode) (w : String) (values : List SchemeTree) (parts : List Phrase) :
    Phrase :=
  match N.subject.used g w with
  | none => .word "?"
  | some u => group w (((N.needed g u parts values []).flatMap fun (i, t) => [.word s!"{i}=", N.term t]) ++ parts)

/-- **The text of a proof of a state.** -/
partial def Notation.proof (N : Notation) (g : InferenceCode) : Reasoning.Proof → Phrase
  | .step s ps =>
    let states := (N.subject.reasoning.asked N.subject.known g s).getD []
    let parts := (states.zip (listed ps)).map fun (g, p) => N.proof g p
    let place (k : Nat) : Phrase := .word (toString k)
    match s with
    | .cut p =>
      -- What is shown first is written only if it is not seen from its proof.
      let seen := (parts.head?.bind (N.subject.shows g)).any fun j => (N.term j).text == (N.term p.judgment).text
      group "first" (if seen then parts else N.term p.judgment :: parts)
    | .given k values => N.use g s!"#{k}" values parts
    | .clause i values => N.use g ((N.clauses[i]?).getD "?") values parts
    | .cases k => group "cases" (place k :: parts)
    | .induction k => group "induction" (place k :: parts)
    | .identify k => group "same" (place k :: parts)
    | .absurd k => group "never" [place k]
    | .extend _ hypotheses values => group "more" (place values.length :: values.map N.term ++
        place hypotheses.length :: hypotheses.map N.term ++ parts)

/-- A text in lines with at most so many characters, as long as it has spaces. Each line but the first one begins with
a space. -/
def inLines (width : Nat) (text : String) : String :=
  let (done, last) := (text.splitOn " ").foldl (init := (([] : List String), "")) fun (done, line) w =>
    if line.isEmpty then (done, w)
    else if line.length + 1 + w.length ≤ width then (done, line ++ " " ++ w)
    else (line :: done, " " ++ w)
  "\n".intercalate (last :: done).reverse

/-- **The entry of a clause**: its name and its proof. -/
def Notation.entry (N : Notation) (name : String) (c : InferenceCode) (p : Reasoning.Proof) : String :=
  inLines 118 s!"{name}: {(N.proof c p).text}"

end Mettapedia.Tools.ProofsByCases
