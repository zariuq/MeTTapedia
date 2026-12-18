module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationBinding
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementOccurrences

/-!
# Repeated variables under a replaced constructor

The two occurrences of the same variable in a binder have different
substitutions. A permutation must exchange their positions. A
quantified premise and the argument of a substitution contain another
use of the replaced constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReplacementAddresses

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource

def point := TypeExpr.base "Point"

def pair : GrammarRule :=
  {label := "Pair",category := "Point",params := [.simple "l" point,.simple "r" point],
    syntaxPattern := []}

def swapped : GrammarRule :=
  {pair with label := "Link",params := [.simple "r" point,.simple "l" point]}

def forward (xs : List Pattern) : Pattern := .apply "Pair" xs

def image (xs : List Pattern) : Pattern := .apply "Link" xs

def input : RuleBindingSpec where
  dependencies := [("x",[]),("p",[point])]
  occurrences := [
    ⟨"p",.left,[0,0,0],[.bvar 0]⟩,
    ⟨"p",.left,[0,0,1],[forward [.fvar "x",.bvar 0]]⟩,
    ⟨"x",.premise 0 1 0,[0],[]⟩]

def expected : RuleBindingSpec where
  dependencies := input.dependencies
  occurrences := [
    ⟨"p",.left,[0,0,1],[.bvar 0]⟩,
    ⟨"p",.left,[0,0,0],[image [.bvar 0,.fvar "x"]]⟩,
    ⟨"x",.premise 0 1 0,[1],[]⟩]

def before : RewriteRule where
  name := "Move"
  typeContext := [("x",point),("p",point),("xs",.collection .hashBag point)]
  premises := [.forAll "xs" "u" (.relationQuery "mark" [forward [.fvar "x",.fvar "u"]])]
  left := .apply "Under" [.lambda (some "z") (forward [.fvar "p",.fvar "p"])]
  right := .fvar "x"
  bindings := some input

def after : RewriteRule :=
  {before with
    premises := [.forAll "xs" "u" (.relationQuery "mark" [image [.fvar "u",.fvar "x"]])]
    left := .apply "Under" [.lambda (some "z") (image [.fvar "p",.fvar "p"])]
    bindings := some expected}

def travel (r : RewriteRule) : Option RuleBindingSpec := do
  let plan ← SignatureInterpretation.buildReplacementPlan pair swapped
  let original ← r.bindings
  InterpretationAgreement.specBindingSpec plan r after original

theorem computed : travel before = some expected := by cbv

theorem wrong_path :
    travel {before with bindings := some {input with occurrences :=
      [⟨"p",.left,[0,0,2],[.bvar 0]⟩]}} = none := by decide +kernel

theorem missing_arguments :
    ConstructorOccurrences.mismatch "Pair" 2
      (ConstructorOccurrences.explicit (some {input with occurrences :=
        [⟨"p",.left,[0,0,0],[forward [.fvar "x"]]⟩]})) = some 1 := by decide +kernel

theorem lexical_binder :
    Lexical.term ["Unit"] [] (.lambda (some "Unit") (.fvar "Unit")) =
      .lambda (some "Unit") (.bvar 0) := Lexical.shadow ..

theorem lexical_hypothesis :
    Lexical.premise ["Unit"] [] (.fresh "Unit" point [
      .assuming ⟨"mark",[.fvar "Unit"]⟩ [.call ⟨"mark",[.fvar "Unit"]⟩]]) =
    .fresh "Unit" point [.assuming ⟨"mark",[.fvar "Unit"]⟩
      [.call ⟨"mark",[.fvar "Unit"]⟩]] := by simp [Lexical.premise,Lexical.call,Lexical.parameter]

def apply (d : Decl) : Except Error Value :=
  elaborateReplacement {entries := [newItem 0 .term pair.label (.term pair),
    newItem 0 .rewrite "Move" d]} ⟨pair.label,swapped⟩

def transformed (r : RewriteRule) : Option RewriteRule := do
  let value ← (apply (.rewrite r)).toOption
  let item ← value.entries[1]?
  let .rewrite row := item.body | none
  return row

theorem actual_positions : transformed before = some after := by decide +kernel

def withArguments (args : List Pattern) : RewriteRule :=
  {before with left := forward args,bindings := none}

theorem exact_arguments :
    ((transformed (withArguments [.fvar "x",.fvar "r"])).map RewriteRule.left) =
      some (image [.fvar "r",.fvar "x"]) := by decide +kernel

theorem too_few :
    apply (.rewrite (withArguments [.fvar "x"])) = .error (.arity "Pair" 2 1) := rfl

theorem too_many :
    apply (.rewrite (withArguments [.fvar "x",.fvar "r",.fvar "r"])) =
      .error (.arity "Pair" 2 3) := rfl

theorem no_lost_substitution :
    apply (.rewrite {before with bindings := some {input with occurrences :=
      [⟨"p",.left,[0,0,2],[.bvar 0]⟩]}}) =
      .error (.replaceShape "Pair" "Link") := rfl

theorem no_short_substitution :
    apply (.rewrite {before with bindings := some {input with occurrences :=
      [⟨"p",.left,[0,0,0],[forward [.fvar "x"]]⟩]}}) =
      .error (.arity "Pair" 2 1) := rfl

end Mettapedia.Validation.GSLT.ReplacementAddresses

#print axioms Mettapedia.Validation.GSLT.ReplacementAddresses.computed
