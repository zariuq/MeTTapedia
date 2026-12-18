module

public import Mettapedia.GSLT.Compilation.Correctness.ConstructorInterpretations
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementAdmission
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSubmission
public import Mettapedia.Validation.GSLT.InterpretedDiagram

/-!
# Literal operator names on both sides of a typed proof transfer

The middle constructor has the same spelling as the internal application
code. One quote too many selects its neighbour. The stages also carry a
formal application that has to survive the map unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ConstructorTransfers

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Control.OperatorTemplates (term rule)
open AuthoredStages
open AuthoredStages.RuleObservations (File)
open AuthoredStages.Roots (Record)
open AuthoredStages.Roots.Table (Object)
open DependentJudgments (report)

def document (name : String) : File Nat := {
  table := .positions [some 1,some 2]
  input := ⟨[],("Module Operators {
    Theory Rules() {
      Types { T; }
      Terms {
        \"$eval\" . f:T, n:T |- \"first\" f n : T;
        \"Label\" . f:T, n:T |- \"second\" f n : T;
        \"$$$eval\" . f:T, n:T |- \"third\" f n : T;
        Scope . ^v.b:[T -> T] |- \"scope\" b : T;
        Run . l:T, n:T |- \"run\" l n : T;
      }
      Rewrites {
        Top . x:T, y:T |- \"Label\"(x,y) ~> x;
        Body . f:T -> T, n:T |- \"Run\"(\"Scope\"(^a.?f[a]),n) ~> ?f[n];
      }
    }
    theory Rules()
  }").replace "Label" name⟩ }

def request (name : String) : Record.Request :=
  let ty := TypeExpr.base "T"
  let p := Pattern.fvar "parameter"
  let nest := Pattern.apply (Pattern.literalHead "$$$eval") [.bvar 0,p]
  let argument := Pattern.apply "Scope" [.lambda none nest]
  let other := Pattern.bvar 0
  let input := Pattern.apply (Pattern.literalHead name) [argument,other]
  Record.Request.mk [("parameter",ty)] [ty] ty ty input (.rule 0 [("y",other),("x",argument)] []) argument

def take (name : String) : Option Object := do
  let stage ← (document name).pick (File.direct 4096)
  let r ← ((request name).issue stage 0).head?
  return ⟨stage,1,fun _ => r⟩

def run : Decode Nat := do
  let some x := take "$$eval" | throw "the source operator and typed proof did not agree"
  let some y := take "$$map" | throw "the receiving operator and typed proof did not agree"
  let names : Structural.Table := {constructors := [("$$eval","$$map")]}
  let double : Structural.Table := {constructors := [("$$$eval","$$$map")]}
  let before := (request "$$eval").before
  let after := (request "$$map").before
  let images := (names.interpretation x.stage).images
  let tested := fun (d : Structural.Table) => (AuthoredStages.Roots.Table.read x y
    ⟨d.interpretation x.stage,[0]⟩ 0).isSome
  let intrinsic := Pattern.eval (.fvar "f") before
  let surround := Pattern.zip before (.map before ["u"] after)
  let some entry := rule "$$eval" 2 (.apply (Pattern.literalHead "$$map") [.bvar 0,.bvar 1])
    | throw "the open constructor expression was refused"
  report "written constructor actions" [
    ("structural check",names.verify x.stage.definition y.stage.definition),
    ("wrong literal",!double.verify x.stage.definition y.stage.definition),
    ("typed proof",tested names),
    ("shifted spelling",!tested double),
    ("nested operand",term images before == after),
    ("application under the formal",term images intrinsic == .eval (.fvar "f") after),
    ("zip and map",term images surround == .zip after (.map after ["u"] after)),
    ("label code",entry.symbol == Pattern.literalHead "$$eval"),
    ("expression action",term [entry] before == after),
    ("unsupported parameter",(rule "$$eval" 2 (.bvar 2)).isNone),
    ("declared replacement",names.replaces x.stage y.stage "$$eval" "$$map"),
    ("underquoted source",!names.replaces x.stage y.stage "$eval" "$$map"),
    ("overquoted source",!names.replaces x.stage y.stage "$$$eval" "$$map"),
    ("underquoted destination",!names.replaces x.stage y.stage "$$eval" "$map"),
    ("wrong arity",!names.replaces x.stage y.stage "Scope" "$$map")]

end Mettapedia.Validation.GSLT.ConstructorTransfers
