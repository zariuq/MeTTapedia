module
public import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarations
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarations
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# Choosing declarations before interpreting a rule

One client uses only the Base theory of its library. The local proof
uses a variable and a hypothesis, both confined to the premise. Another
client instantiates the identity rule of a library of sort schemes.
The checks inspect actual emitted Transform instructions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Examples

open Notation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def judgmentLibrary := include_str "../../../../../../metta/gslt/examples/imported-families/base.module"

def judgmentClient := r#"
import "base.module" as M
Module UserProof {
  Theory Link(x : M.Base) {
    x
    Judgments { seen(T); }
    Inferences {
      Use . y:T | can(y) |- seen(y);
      Under . | fresh x:T in {with can(x) in {seen(x)}} |- seen("Seed");
    }
  }
  theory Link(M.Base())
}
"#

def parametricLibrary := r#"
Module Generic {
  Theory Poly() {
    Types { Item; Box(A); }
    Terms {
      One . |- "one" : Item;
      Wrap[A]. v:A |- "wrap" v : Box(A);
      Id[A]. v:A |- "id" v : A;
    }
    Rewrites {
      Return[A]. x:A |- (Id x) ~> x;
    }
  }
  theory Poly()
}
"#

def parametricClient := r#"
import "poly.module" as M
Module UserTypes {
  Theory Use() {
    M.Poly()
    Rewrites { Specific . |- (Id (One)) ~> (One); }
  }
  theory Use()
}
"#


open Mettapedia.GSLT.LanguageDef.Parametric
open FamilyFormation (validate)
open FamilyFormation.Sequents (program)

/-- Context size and number of local hypotheses at each read and write. -/
abbrev Shape := List (Nat × Nat) × List (Nat × Nat)

def issued {H : Sorts} (d : ParametricDecode.Declarations H) (i : FamilyFormation.Position d) :
    Option Shape := do
   let c ← (SortInference.constraints d (d.rules.get i).body).toOption
   let ts ← (ParametricSource.choices c).toOption
   match ok : validate d i ts with
   | .error _ => none
   | .ok b =>
     let k : FamilyFormation.Site d := ⟨i,ts,b,ok⟩
     let some k := FamilyFormation.Sequents.restrict d k | none
     let g := (program d).instances (FamilyFormation.Variables d k.position)
     let code := (g.ruleAt ⟨k,Ty.param⟩ []).compile.body
     return (code.read.map fun p => (p.context.length,p.head.1.length),
       code.produce.map fun p => (p.context.length,p.head.1.length))

def emit (ctx : ParametricDecode.Context) :=
  let d := ctx.signature
  d.rules.map (·.body.label) |>.zip ((List.finRange _).map (issued d))

def library (file lib text : String) : Option (Files Atom) := do
  let R ← moduleReader
  let [(_,atoms)] ← R.packed ⟨[(file,lib)],text⟩ 1024 some | none
  return atoms

def other (docs : Files Atom) (text : String) : Option (Files Atom) := do
  let R ← moduleReader
  let [(_,atoms)] ← R.packed ⟨[],text⟩ 1024 some | none
  return ⟨docs.library,atoms.main⟩

def proofBlocks : Option Bool := do
  let docs ← library "base.module" judgmentLibrary judgmentClient
  let valid ← Proofs.declarations docs
  let bad ← other docs (judgmentClient.replace "fresh x:T" "wrong x:T")
  let unknown ← other docs (judgmentClient.replace "seen(x)" "missing(x)")
  let candidate ← Proofs.declarations unknown
  return valid.signature.judgments.map (·.body.form.label) == ["can","seen"] &&
    emit valid == [("Start",some ([],[(0,0)])),
      ("Use",some ([(0,0)],[(0,0)])),("Under",some ([(1,1)],[(0,0)]))] &&
    (Proofs.declarations bad).isNone && (emit candidate).getLast? == some ("Under",none)

def typeParameters : Option Bool := do
  let docs ← library "poly.module" parametricLibrary parametricClient
  let yes := Polymorphic.declarations (fun _ => true)
  let valid ← yes docs
  let broken ← other docs (parametricClient.replace "(Id (One))" "(Id (One) (One))")
  let candidate ← yes broken
  return valid.signature.rules.map (·.names) == [["A"],[]] &&
    emit valid == [("Return",some ([],[(0,0)])),("Specific",some ([],[(0,0)]))] &&
    (Polymorphic.declarations (fun _ => false) docs).isNone &&
    (emit candidate).getLast? == some ("Specific",none)

#guard proofBlocks == some true
#guard typeParameters == some true

/-- Two parser productions have the same displayed name and body,
and different projection actions. Choosing the first action by name
would lose the ordinary module reading. -/
def distinctActions : Option Bool := do
  let fmt ← readFormat source
  let root ← fmt.rules.find? (fun p => p.name == "MFile")
  let shadow := {root with action := .constructor "Other" "Different"}
  let R ← reader? {fmt with rules := shadow :: fmt.rules}
  let sourceText := "Module U { Theory B() { Types { A; } } theory B() }"
  let trees ← R.packed ⟨[],sourceText⟩ 512 some
  let names ← trees.mapM fun pair => (LbnfDecode.node pair.2.main).toOption.map Prod.fst
  return names.length == 2 && names.contains "MFile" && names.contains "Different"

#guard distinctActions == some true

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Examples
