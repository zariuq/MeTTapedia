module

public import Mettapedia.Validation.GSLT.AuthoredSteps
public import Mettapedia.GSLT.Compilation.Correctness.ApplicationCertification
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
public import Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
meta import Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer

/-!
# Constructor, formal and body applications in one language

The public reader selects the six declarations in `application_roles.module`.
The first two consume and produce a two-argument object called `$eval`.
The four others apply a function or substitute into a captured body.
The same input and output witnesses exercise both source readers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ApplicationRoles

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Entry Reader Files)
open AuthoredSteps (Examples Sample atom)

/-- No spelling of the object constructor can be mistaken for an
application, even if its first field is a formal. -/
theorem literal_distinct (name x : String) (args : List Pattern) :
    Pattern.apply (Pattern.literalHead name) (.fvar x :: args) ≠
      Pattern.apply Pattern.evalHead (.fvar x :: args) := by
  intro same
  exact (Pattern.literalHead_ordinary name).2.2 (Pattern.apply.inj same).1

theorem printed (name : String) (fields : List (Option String)) :
    Printer.pattern fields (.apply (Pattern.literalHead name) []) = Printer.stringLiteral name := by
  rw [Printer.pattern_nullary,Pattern.display_literalHead]

open Judgments.Decode.Controls in
def distinct (name : String) : Bool :=
  let given := Pattern.literalHead name
  let v := Pattern.fvar "f"
  let n := Pattern.fvar "n"
  let pair := Pattern.apply given [v,n]
  let body := binder "x" (var "x")
  let actual := fun a => (LbnfDecode.pattern a).toOption.map (CoreReduction.resolve [])
  let op := tokenOf "String" name
  ((LbnfDecode.pattern (constant name [var "f",var "n"])).toOption == some pair) &&
    ((LbnfDecode.pattern (nodeOf "PConst" [op])).toOption == some (.apply given [])) &&
    (actual (constant name [body,var "n"]) == some (.apply given [.lambda (some "x") (.bvar 0),n])) &&
    (actual (nodeOf "PSubst" [body,var "n"]) == some (.subst (.bvar 0) n)) &&
    (actual (nodeOf "PInstantiate" [var "n",tokenOf "Integer" "0",var "f"]) == some (.subst v n)) &&
    (actual (applyFormal "f" [var "n"]) == some (.eval v n)) &&
    (pair.constructorRefs == [(given,2)]) &&
    (Printer.pattern [] pair == Printer.stringLiteral name ++ "(? \"f\", ? \"n\")")

def names := ["$eval","$map","$zip","$$eval","$$zip","$$map","$$$eval","invoke","open-body","@apply"]

#guard names.all distinct

def lam (body : Pattern) := Pattern.apply "Lam" [.lambda (some "input") body]
def varName (name : Pattern) := Pattern.apply "Var" [name]

def casesFor (label : String) (i : Nat) (args : Match.Bindings)
    (start positive negative : Pattern) : Examples :=
  let s : Sample := ⟨[],.base "Term",start,.rule i args [],positive,[i],true⟩
  [(label,s,true),(label ++ " changed result",{s with expected := negative},false),
    (label ++ " wrong origin",{s with sites := [(i+1)%6]},false)]

def observations (name : String) : Examples :=
  let a := varName (atom "A")
  let b := varName (atom "B")
  let wrapped := Pattern.apply (Pattern.literalHead name) [a,atom "B"]
  let fs := [("n",atom "B"),("f",a)]
  let body := varName (.bvar 0)
  let inputs := fun (f : String) => [("n",atom "B"),(f,body)]
  let call := fun (head : String) => Pattern.apply head [lam body,atom "B"]
  let inner := lam (.apply (Pattern.literalHead name) [varName (.bvar 1),.bvar 0])
  let actual := lam (.apply (Pattern.literalHead name) [b,.bvar 0])
  let captured := lam (.apply (Pattern.literalHead name) [varName (.bvar 0),.bvar 0])
  let under := fun label i f head => casesFor label i [("n",atom "B"),(f,inner)]
    (.apply head [lam inner,atom "B"]) actual captured
  casesFor "literal pattern" 0 fs (.apply "Read" [wrapped]) a b ++
  casesFor "literal result" 1 fs (.apply "Write" [a,atom "B"]) wrapped b ++
  casesFor "formal" 2 (inputs "f") (call "Run") b a ++
  casesFor "function" 3 (inputs "f") (call "Send") b a ++
  casesFor "bare slot" 4 (inputs "p") (call "Bare") b a ++
  casesFor "named slot" 5 (inputs "p") (call "Body") b a ++
  under "open formal" 2 "f" "Run" ++
  under "open function" 3 "f" "Send" ++
  under "open bare body" 4 "p" "Bare" ++
  under "open named body" 5 "p" "Body"

def read (name : String) (e : Entry) : Except String Examples := do
  let .ok published := elaborateValue e.name e.value | throw "the public declaration was refused"
  unless published.1 == e.language do throw "the two readers installed different declarations"
  unless e.language.terms.any (fun g => g.label == Pattern.literalHead name) do
    throw "the constructor spelling was lost"
  return observations name

/-- Both the inferred application signature and the independent source
signature have to survive checking, at the same declaration ordinals. -/
def issued (e : Entry) : Except String Unit := do
  let direct ← AuthoredCompilation.resolve e
  let candidate ← AuthoredCompilation.Selection.tryAt e none (.application .inferred)
  let inferred ← candidate.issue
  unless direct.language == inferred.chosen.language do
    throw "the issued source and application declarations disagree"

def replay (head : String) (trees : Files Atom) : Except String Nat := do
  let some e := Reader.ordinary .nominal trees | throw "no application entry"
  let examples ← read head e
  issued e
  for (label,test,result) in examples do
    unless AuthoredSteps.check e test == result do throw s!"{head} changed {label}"
  return examples.length

/-- An operation obtained through an imported parameter followed by
two aliases and a replacement still has its written object meaning. -/
def throughImport :=
  r#"
import "Base.module" as u
Module OperatorsViaImport {
  Theory Rename(t:u.Operators) {
    t
    Replacements {
      Pair => "$$eval" . f:Term, n:Name |- "pair" f n : Term;
    }
  }
  Theory Alias(t:u.Operators) { Rename(t) }
  theory Alias(u.Operators())
}
"#

def exampleText (lhs rhs : String) :=
  r#"
Module OpenAt {
  Theory Try() {
    Types { Name; Term; }
    Terms {
      A . |- "a" : Name;
      B . |- "b" : Name;
      Var . x:Name |- "var" x : Term;
      Lam . ^x.p:[Name -> Term] |- "lam" p : Term;
      Test . l:Term, n:Name |- "test" l n : Term;
    }
    Rewrites {
      Use . p:Term, n:Name |- "Test"("# ++ lhs ++ ",n) ~> " ++ rhs ++ r#";
    }
  }
  theory Try()
}
"#

def closedExample (label : String) := "\"Lam\"(^" ++ label ++ ".p)"
def nestedExample (inner : String) := "\"Lam\"(^s.\"Lam\"(" ++ inner ++ "))"

def nestedForms : List (String × String × Bool) :=
  [("retained",exampleText (nestedExample "^x.p") "\"Lam\"(^s.(subst p n))",true),
   ("alpha",exampleText (nestedExample "^x.p") "\"Lam\"(^y.(subst p n))",true),
   ("implicit",exampleText (nestedExample "p") "\"Lam\"(^y.(subst p n))",true),
   ("two slots",exampleText (nestedExample "^x.p") "(subst (subst p \"A\") n)",false),
   ("mixed slots",exampleText (nestedExample "p") "(subst (subst p \"A\") n)",false)]

def nested (name : String) (keep : Bool) (tree : Atom) : Except String Nat := do
  let some e := Reader.ordinary .nominal ⟨[],tree⟩ | throw s!"{name} missing entry"
  issued e
  for j in [0,1] do
    let body := varName (.bvar j)
    let argument := atom "B"
    let source := Pattern.apply "Test" [lam (lam body),argument]
    let args := [("n",argument),("p",body)]
    let value := fun index =>
      if keep then
        Pattern.apply "Lam" [.lambda (some (if name = "retained" then "s" else "y"))
          (varName (if index = 0 then argument else .bvar 0))]
      else varName (if index = 0 then argument else atom "A")
    let s : Sample := ⟨[],.base "Term",source,.rule 0 args [],value j,[0],true⟩
    unless AuthoredSteps.check e s && !AuthoredSteps.check e {s with expected := value (1-j)} do
      throw s!"{name} changed the selected binder {j}"
  return 4

def wrongArgument := exampleText (closedExample "x") "(subst p \"Var\"(n))"

def wrongSort (tree : Atom) : Except String Unit := do
  let some e := Reader.ordinary .nominal ⟨[],tree⟩ | throw "the signature projection must be readable"
  let .ok _ := elaborateValue e.name e.value | throw "the projection did not see the substitution"
  if (AuthoredCompilation.resolve e).isOk then throw "source checked a Term in a Name slot"
  let proposal := AuthoredCompilation.Selection.tryAt e none (.application .inferred)
  if (proposal.bind AuthoredFormation.Submission.issue).isOk then
    throw "application checked a Term in a Name slot"

def unboundForms : List String :=
  [exampleText "p" "(subst p n)",
   exampleText (closedExample "x") "?p[n]",
   exampleText (nestedExample "^x.p") "\"Lam\"(^y.\"Lam\"(^z.(subst p n)))"]

#print axioms literal_distinct
#print axioms printed

end Mettapedia.Validation.GSLT.ApplicationRoles

open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

/-- error: p requires an arrow sort for explicit application -/
#guard_msgs in
#check languageDef! {
  name: "BareFormal"
  types { Name Term }
  terms { Lam . ^x.p:[Name -> Term] |- "lam" p : Term; }
  equations { }
  rewrites { Bad . p:Term, n:Name |- "Lam"(p) ~> ?p[n]; }
}
