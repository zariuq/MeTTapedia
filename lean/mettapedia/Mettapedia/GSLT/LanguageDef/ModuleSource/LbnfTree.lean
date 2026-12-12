module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifier
public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics

/-! # Reading the common labelled LBNF tree representation -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
abbrev Decode := Except String

/-- Scalar text: `(bnf-v1:text-cons codepoint rest)` ending in `(bnf-v1:text-nil)`. -/
partial def text : Atom → Decode String
  | .expression [.symbol "bnf-v1:text-cons", .grounded (.int point), rest] => do
      pure (String.singleton (Char.ofNat point.toNat) ++ (← text rest))
  | .expression [.symbol "bnf-v1:text-nil"] => pure ""
  | .symbol "bnf-v1:text-nil" => pure ""
  | other => throw s!"not scalar text: {repr other}"

/-- A finite list `(LCons item rest)` ending in `LNil`. -/
def items : (tree : Atom) → Decode (List Atom)
  | .expression [.symbol "LCons", item, rest] => do pure (item :: (← items rest))
  | .symbol "LNil" => pure []
  | other => throw s!"not a list: {repr other}"
termination_by structural tree => tree

/-- A node: its production label and children. -/
def node : Atom → Decode (String × List Atom)
  | .expression [.symbol "LbnfAstNodeV1", _, .grounded (.string label), _, children] => do
      pure (label, ← items children)
  | other => throw s!"not a node: {repr other}"

/-- A list node's items. -/
def list : Atom → Decode (List Atom)
  | .expression [.symbol "LbnfAstListV1", _, _, children] => items children
  | other => throw s!"not a list node: {repr other}"

/-- A token's decoded text. -/
def token : Atom → Decode String
  | .expression [.symbol "LbnfAstTokenV1", .grounded (.string "QuotedName"), _, value, _, _, _] => do
      let spelling ← text value
      match QuotedIdentifier.decode spelling with
      | some label => pure label
      | none => throw s!"invalid delimited identifier {spelling}"
  | .expression [.symbol "LbnfAstTokenV1", _, _, value, _, _, _] => text value
  | other => throw s!"not a token: {repr other}"

end Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
