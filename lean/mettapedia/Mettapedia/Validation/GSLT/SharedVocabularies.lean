module

public import Mettapedia.Validation.GSLT.IndexedMembers
public import Mettapedia.GSLT.Compilation.Correctness.DependentRefusal

/-!
# Shared object declarations under independent changes of vocabulary

The branches can reach the same exposed family through different
intermediate names. A guarded inference can use another arm's exposed
constructor in either order. The ability to use a name does not grant
the ability to rename its declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.SharedVocabularies

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open IndexedMembers (variant)
open DependentJudgments (chosen literal allowance)
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards (read)

def rename := "Exports { Point => Vertex; }"
def via := "Exports { Point => Middle; Middle => Vertex; }"

def pair (left right : String) (reverse : Bool := false) : String :=
  let first := "Theory L(p:Points) { Badges(p) " ++ left ++ " } "
  let second := "Theory R(p:Points) { Batches(p) " ++ right ++ " } "
  let arms := if reverse then "R(p) \\/ L(p)" else "L(p) \\/ R(p)"
  variant ("let p = Points() in (" ++ arms ++ ")") (first ++ second)

def audit (ty : String) (claim : String := "Issue") :=
  "Judgments { audit[x:Point] -> [t:" ++ ty ++ " x]; } " ++
  "Inferences { Audit . |- audit(\"A\"(),\"" ++ claim ++ "\"(\"A\"())); }"

def together (kind : String) (reverse : Bool := false) (renamed : Bool := false)
    (action : String := "") (term : String := "Issue") : String :=
  let first := if renamed then
      "Theory Stage(p:Points) { Badges(p) Exports { Ticket => Badge; } } "
    else "Theory Stage(p:Points) { Badges(p) } "
  let second := "Theory Other(p:Points) { p " ++ audit kind term ++ " " ++ action ++ " } "
  let arms := if reverse then "Batches(p) \\/ Other(p) \\/ Stage(p)"
    else "Stage(p) \\/ Other(p) \\/ Batches(p)"
  variant ("let p = Points() in (" ++ arms ++ ")") (first ++ second)

def again (family symbol : String) : String :=
  variant ("Shared(Points()) Exports { Point => Vertex; } " ++
    "Types { Point; } Terms { Q. |- \"q\" : Point; } " ++
    "Judgments { audit[x:" ++ family ++ "]; } " ++
    "Inferences { Audit . |- audit(\"" ++ symbol ++ "\"()); }")

inductive Expected where
  | compatible (point term : String)
  | evidence (point : String) (indexed : Bool)
  | incompatible
  | absent (why : String)

def tests : List (String × Expected) :=
  let replacement := "Replacements { A => Alpha. |- \"alpha\" : Point; }"
  let conflict := Expected.absent "incompatible object declarations in a joint theory"
  [(pair rename rename,.compatible "Vertex" "A"),
   (pair rename via true,.compatible "Vertex" "A"),
   (pair via rename,.compatible "Vertex" "A"),
   (pair replacement replacement,.compatible "Point" "Alpha"),
   (pair rename "",conflict),
   (pair rename "Exports { Point => Elsewhere; }",conflict),
   (together "Ticket",.evidence "A" true),
   (together "Ticket" true,.evidence "A" true),
   (together "Badge" false true,.evidence "A" true),
   (together "Ticket" false true,.absent "ill-scoped judgment declaration"),
   (together "Missing",.absent "ill-scoped judgment declaration"),
   (together "Ticket" (term := "Missing"),.absent "ill-scoped inference"),
   (together "Ticket" (action := "Exports { Ticket => Badge; }"),.absent "unknown object declaration"),
   (variant ("Shared(Points()) " ++ audit "Ticket"),.evidence "A" true),
   (again "Point" "Q",.evidence "Q" false),
   (again "Vertex" "A",.evidence "A" false),
   (again "Point" "A",.incompatible),
   (again "Vertex" "Q",.incompatible)]

/-- Check the proof of the selected assertion, including its original
arguments. Distinct indices require a positive refutation. -/
def inspect (files : ModuleGrammar.Files Atom) (expected : Expected) : Decode Unit := do
  match read files,expected with
  | .error msg,.absent why =>
    unless msg == why do throw s!"expected {why}, received {msg}"
  | .error msg,_ => throw msg
  | .ok _,.absent msg => throw s!"expected refusal {msg}"
  | .ok r,.incompatible =>
    unless DependentJudgments.refuted r.conditions do throw "missing separation of distinct indices"
  | .ok r,.compatible x a =>
    let l := r.conditions
    unless l.entry.symbols.map (·.label) = [x,a,"B","C","Ticket","Issue"] do
      throw "a sibling's spelling changed another declaration"
    let good ← IndexedMembers.citation l a "First"
    unless DependentJudgments.admitted l && DependentJudgments.Guards.verified
        (DependentJudgments.Guards.Caller.empty l) good do throw "renamed membership failed"
  | .ok r,.evidence point indexed =>
    let l := r.conditions
    let ticket ← chosen l "Audit" .nil []
    let q := DependentJudgments.result l ticket
    let wanted := if indexed then [literal point,.app (literal "Issue") (literal point)]
      else [literal point]
    unless DependentJudgments.arguments l q == some wanted do throw "a judgment changed its operands"
    let some valid := DependentJudgments.propose l.entry (allowance l.entry) l.declarations
      | throw "the declarations remain unchecked"
    let some _ := DependentJudgments.submit l valid [(q,DependentJudgments.leaf l ticket)]
      | throw "the joined judgment did not replay"

end Mettapedia.Validation.GSLT.SharedVocabularies
