module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.Parsing.ParserProfileSemantics
public meta import Mettapedia.GSLT.Parsing.ParserProfileSemantics
public meta import Lean

/-! Propose closed data views of computed module values. The elaborators
only quote data; they supply no equality theorem or admission authority.
Consumers must separately certify a view against its authored source or
encoded payload before using it as a source interpretation. -/

set_option autoImplicit false

public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

open Lean Elab Term
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Parsing.ParserProfileSemantics

scoped syntax (name := languageView) "module_language_view% " term:max : term
scoped syntax (name := profileView) "module_profile_view% " term:max : term
scoped syntax (name := closedDataView) "module_data_view% " term:max : term

public meta section

private def quotedContents : List Char → List Char × List Char
  | [] => ([], [])
  | '\\' :: escaped :: rest =>
      let (quoted, remaining) := quotedContents rest
      ('\\' :: escaped :: quoted, remaining)
  | '"' :: rest => (['"'], rest)
  | character :: rest =>
      let (quoted, remaining) := quotedContents rest
      (character :: quoted, remaining)

private def fieldCharacter (character : Char) : Bool :=
  character.isAlphanum || character == '_' || character == '?' || character == '!'

/-- Repr field names may have become keywords in the caller's parser scopes.
Quote record fields and flatten layout while copying string literals,
including escapes, intact. Changed field widths cannot change indentation.
This still proposes data only; consumers certify the quoted value separately. -/
private def protectFields : Nat → List Char → List Char
  | 0, input => input
  | _ + 1, [] => []
  | fuel + 1, '"' :: rest =>
      let (quoted, remaining) := quotedContents rest
      '"' :: (quoted ++ protectFields fuel remaining)
  | fuel + 1, input@(character :: rest) =>
      if character.isAlpha || character == '_' then
        let token := input.takeWhile fieldCharacter
        let remaining := input.dropWhile fieldCharacter
        let following := remaining.dropWhile Char.isWhitespace
        let field := if following.take 2 == [':', '='] then
            '«' :: (token ++ ['»']) else token
        field ++ protectFields fuel remaining
      else (if character.isWhitespace then ' ' else character) :: protectFields fuel rest

private def readDataTerm (text : String) : TermElabM Syntax := do
  let characters := text.toList
  let protectedText := String.ofList (protectFields characters.length characters)
  match Parser.runParserCategory (← getEnv) `term protectedText with
  | .ok parsed => pure parsed
  | .error message => throwError "computed module data could not be quoted: {message}"

/-- Elaborate a printed data proposal at its checked type.
The caller must separately justify that the proposal denotes its source. -/
def elabPrintedData (text : String) (expected : Option Lean.Expr) : TermElabM Lean.Expr := do
  elabTerm (← readDataTerm text) expected

/-- Quote a computed, closed value at the expected data type. The elaborator
 * proposes a literal; it cannot certify that this literal denotes its source. -/
@[term_elab closedDataView] unsafe def elabClosedDataView : TermElab := fun stx expected => do
  let `(module_data_view% $source:term) := stx | throwUnsupportedSyntax
  let some type := expected | throwError "a computed data view needs an expected type"
  let expression ← elabTermEnsuringType source type
  synthesizeSyntheticMVarsNoPostponing
  let printer ← Meta.mkAppM ``reprStr #[← instantiateMVars expression]
  let spelling ← Meta.evalExpr String (mkConst ``String) printer
  elabPrintedData spelling (some type)

@[term_elab languageView] unsafe def elabLanguageView : TermElab := fun stx expected => do
  let `(module_language_view% $source:term) := stx | throwUnsupportedSyntax
  let type := mkApp (mkConst ``Option [Level.zero]) (mkConst ``LanguageDef.Source)
  let expression ← elabTermEnsuringType source type
  synthesizeSyntheticMVarsNoPostponing
  let expression ← instantiateMVars expression
  let value ← Meta.evalExpr (Option LanguageDef.Source) type expression
  let some language := value | throwError "the requested module language did not elaborate"
  elabPrintedData (reprStr language) expected

@[term_elab profileView] unsafe def elabProfileView : TermElab := fun stx expected => do
  let `(module_profile_view% $source:term) := stx | throwUnsupportedSyntax
  let type := mkApp (mkConst ``Option [Level.zero]) (mkConst ``ParserProfileLayer)
  let expression ← elabTermEnsuringType source type
  synthesizeSyntheticMVarsNoPostponing
  let expression ← instantiateMVars expression
  let value ← Meta.evalExpr (Option ParserProfileLayer) type expression
  let some profile := value | throwError "the requested lexical-profile value did not decode"
  elabPrintedData (reprStr profile) expected

end

end Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
end
