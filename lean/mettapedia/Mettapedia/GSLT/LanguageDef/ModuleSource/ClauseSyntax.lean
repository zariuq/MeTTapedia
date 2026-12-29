module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree

/-! # Source locations and fields shared by the module readers -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Notation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token packItems subterms elements)

def makeNode (sort tag : String) (span : Atom) (args : List Atom) : Atom :=
  .expression [.symbol "LbnfAstNodeV1", .grounded (.string sort), .grounded (.string tag),
    span, packItems args]

def makeList (sort : String) (span : Atom) (xs : List Atom) : Atom :=
  .expression [.symbol "LbnfAstListV1", .grounded (.string sort), span, packItems xs]

/-- Words between quotes use the lexer-decoded token. Common mathematical
signs have a bare spelling as well. -/
def sign (raw : Atom) : Decode String := do
  match ← node raw with
  | ("JEquivalent", []) => return "≡"
  | ("JApprox", []) => return "≈"
  | ("JMember", []) => return "∈"
  | ("JLiteral", [s]) => token s
  | _ => throw "expected a judgment infix sign"

namespace Short

def span : Atom → Atom
  | .expression [.symbol "LbnfAstNodeV1", _, _, site, _] => site
  | .expression [.symbol "LbnfAstListV1", _, site, _] => site
  | _ => .symbol "LNil"

def label (site : Atom) (name : String) : Atom :=
  .expression [.symbol "LbnfAstTokenV1",.grounded (.string "Ident"),site,LbnfDecode.packText name.toList,
    .symbol "LNil",.symbol "LNil",.symbol "LNil"]

theorem label_text (site : Atom) (name : String) : token (label site name) = .ok name := by
  simp [label,token,LbnfDecode.text_packText]

def declared (row : Atom) : Decode Atom := do
  let ("CDeclared",[x,ty]) ← node row | throw "expected a named operand"
  return makeNode "Binding" "CBinding" (span row) [x,ty]

def context (fields : Atom) : Decode Atom := do
  return makeList "[Binding]" (span fields) (← (← list fields).mapM declared)

end Short

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Notation
