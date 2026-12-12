module

public meta import Lean.Elab.Command

/-!
# Declarations for structural replay codes

A row records the code family, the scope, and the constructor expression.
Shared templates retain their root-code parameter. Local replay bundles
use the concrete code families for their own decoder and keep local names
private. Declaration order makes each earlier witness available to later rows.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId

open Lean Elab Command

declare_syntax_cat structuralReplayRow
syntax ident ":" ident num ":=" term : structuralReplayRow

/-- Declare shared replay templates at their scoped code types. -/
syntax (name := declareScopedReplay) "declare_scoped_replay " "(" term ")"
  "[" structuralReplayRow,* "]" : command

/-- Declare the private evidence nodes of one concrete replay bundle. -/
syntax (name := declarePrivateScopedReplay) "declare_private_scoped_replay "
  "[" structuralReplayRow,* "]" : command

private def elaborateRows (rows : Array (TSyntax `structuralReplayRow))
    (rootCode : Option Term) : CommandElabM Unit := do
  for row in rows do
    withRef row do
      match row with
      | `(structuralReplayRow| $name:ident : $kind:ident $scope:num := $body:term) =>
          let declaration ← match rootCode with
            | some code => `(command| def $name : $kind $code $scope := $body)
            | none => `(command| private def $name : $kind $scope := $body)
          elabCommand declaration
      | _ => throwUnsupportedSyntax

elab_rules : command
  | `(command| declare_scoped_replay ($rootCode:term) [$rows:structuralReplayRow,*]) =>
      elaborateRows rows.getElems (some rootCode)
  | `(command| declare_private_scoped_replay [$rows:structuralReplayRow,*]) =>
      elaborateRows rows.getElems none


private def wireNat (origin : Syntax) (text : String) : CommandElabM Nat := do
  let some number := text.toNat? | throwErrorAt origin "expected a decimal replay coordinate"
  unless toString number == text do
    throwErrorAt origin "expected a canonical replay coordinate"
  return number

private def wireHex (text : String) : Bool :=
  text.length == 20 && text.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def wireLabel (origin : Syntax) (token : String) : CommandElabM (TSyntax `ident) := do
  let tail := (token.drop 1).toString
  if token.startsWith "r" && wireHex tail then
    return mkIdentFrom origin (Name.mkSimple ("replay_" ++ tail))
  if token.startsWith "e" && !tail.isEmpty && tail.toList.all Char.isDigit then
    return mkIdentFrom origin (Name.mkSimple token)
  throwErrorAt origin "invalid replay label"

private def wireArgument (origin : Syntax) (syntaxModule : Name) (known : Array (TSyntax `ident))
    (token : String) : CommandElabM (TSyntax `term) := do
  let tail := (token.drop 1).toString
  let id ← if token.startsWith "i" then do
      let n ← wireNat origin tail
      let some id := known[n]? | throwErrorAt origin "packed replay reads a forward row"
      pure id
    else if token.startsWith "x" && wireHex tail then
      pure (mkIdentFrom origin (syntaxModule ++ Name.mkSimple ("syntax_" ++ tail)))
    else if token.startsWith "q" then do
      let pieces := tail.splitOn "."
      unless pieces.all (fun piece =>
          (piece.toList.head?).any (fun c => c.isAlpha || c == '_') &&
          piece.toList.all (fun c => c.isAlpha || c.isDigit || c == '_')) do
        throwErrorAt origin "invalid qualified replay argument"
      pure (mkIdentFrom origin tail.toName)
    else wireLabel origin token
  return ⟨id.raw⟩

private def replayFamily (origin : Syntax) (tag : Char) : CommandElabM (Name × Name) := do
  let base := `Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
  match tag with
  | 'S' => pure (`S, base ++ `StructuralConversionCode.StepCode)
  | 'C' => pure (`C, base ++ `StructuralConversionCode.Code)
  | 'T' => pure (`T, base ++ `StructuralTypingReplay.Code)
  | 'X' => pure (`X, base ++ `StructuralTypingReplay.ContextCode)
  | _ => throwErrorAt origin "invalid packed replay family"

private def wireRowLabel (row : TSyntax `structuralReplayRow) :
    CommandElabM (TSyntax `ident) :=
  match row with
  | `(structuralReplayRow| $label:ident : $_:ident $_:num := $_:term) => pure label
  | _ => throwUnsupportedSyntax

private def decodeReplayRows (syntaxModule : TSyntax `ident) (chunks : Array (TSyntax `str))
    (ordinary : Array (TSyntax `structuralReplayRow)) : CommandElabM (Array (TSyntax `structuralReplayRow)) := do
  let mut cursor := 0
  let mut names : Array (TSyntax `ident) := #[]
  let mut labels : Std.HashSet Name := {}
  let mut rows : Array (TSyntax `structuralReplayRow) := #[]
  for chunk in chunks do
    for cell in chunk.getString.splitOn ";" do
      let row ← if cell == "-" then do
          let some saved := ordinary[cursor]? | throwErrorAt chunk "missing ordinary replay row"
          cursor := cursor + 1
          pure saved
        else do
          let [label, kindScope, operation, edges] := cell.splitOn ":" |
            throwErrorAt chunk "invalid packed replay row"
          let id ← wireLabel chunk label
          let some tag := kindScope.toList.head? | throwErrorAt chunk "missing packed replay family"
          let (kind, family) ← replayFamily chunk tag
          let scope ← wireNat chunk (kindScope.drop 1).toString
          unless !operation.isEmpty && operation.toList.all Char.isAlpha do
            throwErrorAt chunk "invalid replay constructor name"
          let name := Name.str family operation
          let some (.ctorInfo constructor) := (← getEnv).find? name |
            throwErrorAt chunk "unknown packed replay constructor"
          unless constructor.induct == family do
            throwErrorAt chunk "packed replay constructor belongs to another family"
          let ctorId := mkIdentFrom chunk name
          let arguments ← (if edges.isEmpty then [] else edges.splitOn ",").toArray.mapM
            (wireArgument chunk syntaxModule.getId names)
          let num := Syntax.mkNumLit (toString scope)
          let familyId := mkIdentFrom chunk kind
          `(structuralReplayRow| $id:ident : $familyId:ident $num:num := $ctorId:ident $arguments*)
      let label ← wireRowLabel row
      if labels.contains label.getId then
        throwErrorAt label "duplicate packed replay label"
      labels := labels.insert label.getId
      names := names.push label
      rows := rows.push row
  unless cursor == ordinary.size do
    throwErrorAt syntaxModule "unused ordinary replay row"
  return rows

/-- Elaborate an ordered incidence table at its original replay types. -/
elab "declare_packed_scoped_replay " "(" rootCode:term ")" syntaxModule:ident
    " [" chunks:str,* "]" " [" ordinary:structuralReplayRow,* "]" : command => do
  let rows ← decodeReplayRows syntaxModule chunks.getElems ordinary.getElems
  elaborateRows rows (some rootCode)

/-- Elaborate the same wire format with a concrete local decoder. -/
elab "declare_packed_private_replay " syntaxModule:ident
    " [" chunks:str,* "]" " [" ordinary:structuralReplayRow,* "]" : command => do
  let rows ← decodeReplayRows syntaxModule chunks.getElems ordinary.getElems
  elaborateRows rows none

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
