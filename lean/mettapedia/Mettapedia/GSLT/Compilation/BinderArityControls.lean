module

public import Mettapedia.GSLT.Compilation.ModuleProgram
import all Mettapedia.GSLT.Compilation.ModuleProgram
public meta import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
import all Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char

/-! # Named and anonymous binders in a variadic source slot

The textual simultaneous-binder notation counts its own names. A module
assembled as an AST can supply an independent count; the public reader
checks it before normalizing the rule or inferring its sorts.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.BinderArityControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource

def a : TypeExpr := .base "A"
def atom : Pattern := .apply "C" []
def multi (n : Nat) (bs : List String) : Pattern := .apply "Multi" [.multiLambda n bs (.bvar 0)]

def fromRows (rs : List RewriteRule) (es : List Equation := []) : ModuleData :=
  let m : GrammarRule := {
    label := "Multi"
    category := "A"
    params := [.multiAbstractionNamed [] "body" (.arrow (.multiBinder a) a)]
    syntaxPattern := [] }
  let c : GrammarRule := {label := "C", category := "A", params := [], syntaxPattern := [.terminal "c"]}
  { imports := [], name := "MultiSlot", theories := [⟨"T",[],.extend none
    [.types [⟨"A",.ast⟩],.terms [m,c],.rewrites rs,.equations es]⟩], entry := some (["T"],[]) }

def input (n : Nat) (bs : List String) : ModuleData := fromRows [⟨"R",[],[],multi n bs,atom,none⟩]

def sourceDiagnostic (m : ModuleData) : Option BinderArity.Fault :=
  match ModuleProgram.read [] m with
  | .error (.binderArity f) => some f
  | _ => none

private def accepted (m : ModuleData) : Bool := (ModuleProgram.compileAt [] m a []).toOption.isSome

#guard accepted (input 2 [])
#guard accepted (input 2 ["x","y"])
#guard accepted (input 3 ["x","y","z"])

theorem inconsistent_named_group :
    sourceDiagnostic (input 2 ["x"]) = some ⟨"R",2,1⟩ ∧
    sourceDiagnostic (input 2 ["x","y","z"]) = some ⟨"R",2,3⟩ := by decide +kernel

/-- On a right side and beneath a quantified relation, the diagnostic
still refers to the written place at which the arity was supplied. -/
theorem nested_and_right :
    sourceDiagnostic (fromRows [⟨"Right",[],[],atom,
      .apply "Multi" [.lambda none (.subst atom (.collection .vec [multi 3 ["a"]] none))],none⟩]) =
      some ⟨"Right",3,1⟩ ∧
    (sourceDiagnostic (fromRows [] [⟨"Eq",[],[.forAll "xs" "q" (.relationQuery "observe" [multi 1 ["a","b"]])],
      atom,atom,none⟩])).any (fun f => f.row.startsWith "Eq@" && f.expected == 1 && f.supplied == 2) = true := by
  decide_cbv

def losingTerm : Pattern := .apply Pattern.evalHead [.multiLambda 1 ["x","y"] (.bvar 0),atom]
def beforeApplication := fromRows [⟨"Applying",[],[],atom,losingTerm,none⟩]

/-- Beta elaboration of this application removes the malformed binder.
Checking the selected rows first is observable through the normal source
entry, even though its represented language has no remaining fault. -/
theorem before_normalization :
    sourceDiagnostic beforeApplication = some ⟨"Applying",1,2⟩ ∧
    (withEntry [] beforeApplication fun n v => pure (BinderArity.first? (represent n v))).toOption = some none := by
  decide_cbv

end Mettapedia.GSLT.Compilation.BinderArityControls
