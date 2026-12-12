module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerRawSyntax
public import Lean.Elab.Command
meta import Lean.Meta.Eqns

/-!
# Declarations for scoped tower syntax

Each row introduces a declaration in the current namespace. A numeric
annotation is the context length of a term. `Head` and `Level` declare the
other two sorts of syntax. A row with a parameter declares a private term
that works in any context extending its stated minimum length.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

open Lean Elab Command
open Lean.Parser.Term
open Mettapedia.TypeTheory.UniverseLevel

declare_syntax_cat towerSyntaxRow
syntax ident ":" num ":=" term : towerSyntaxRow
syntax ident ":" ident ":=" term : towerSyntaxRow
syntax ident "(" ident ")" ":" num ":=" term : towerSyntaxRow
syntax "public " ident "(" ident ")" ":" num ":=" term : towerSyntaxRow

/-- Elaborate an ordered table of scoped syntax. Each body is checked at its
declared scope against the preceding rows and the ambient environment. -/
syntax (name := declareTowerSyntax) "declare_tower_syntax " "[" towerSyntaxRow,* "]" : command

register_option mettapedia.towerClosedSyntaxFast : Bool := {
  defValue := false
  descr := "use the checked closed-row constructor for generated tower syntax"
}

private meta def addClosedTowerRow (row : Syntax) (id : TSyntax `ident) (scope : Nat)
    (body : TSyntax `term) : CommandElabM Unit := do
  let fullName := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    withRef row <| withExporting (isExporting := true) do
      let type := mkApp (mkConst ``Tower.Tm) (mkNatLit scope)
      let value ← Term.elabTermEnsuringType body type
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      unless !value.hasMVar && !value.hasFVar && !value.hasLooseBVars && !value.hasSorry do
        throwErrorAt body "expected a closed, kernel-checkable tower term"
      let environment ← getEnv
      let decl := Declaration.defnDecl {
        name := fullName, levelParams := [], type, value,
        hints := .regular (getMaxHeight environment value + 1), safety := .safe,
        all := [fullName] }
      addDeclarationRangesFromSyntax fullName row id
      withOptions (fun opts => opts.setBool `debug.skipKernelTC false) <| addAndCompile decl
      Lean.Meta.saveEqnAffectingOptions fullName
      enableRealizationsForConst fullName

elab_rules : command
  | `(command| declare_tower_syntax [$rows:towerSyntaxRow,*]) => do
      for row in rows.getElems do
        withRef row do
          let fast := (← getOptions).getBool `mettapedia.towerClosedSyntaxFast false
          let sc ← getScope
          let exposed := sc.attrs.length == 1 && sc.attrs.any (· matches `(attrInstance| expose))
          let handled ← if fast && sc.isPublic && exposed && !sc.isMeta && !sc.isNoncomputable
                            && sc.varDecls.isEmpty && sc.levelNames.isEmpty then
            match row with
            | `(towerSyntaxRow| $name:ident : $scope:num := $body:term) => do
              if let .str .anonymous _ := name.getId then
                addClosedTowerRow row name scope.getNat body
                pure true
              else pure false
            | _ => pure false
          else pure false
          unless handled do
            let declaration ← match row with
              | `(towerSyntaxRow| $name:ident : $scope:num := $body:term) =>
                  `(command| def $name : Tower.Tm $scope := $body)
              | `(towerSyntaxRow| public $name:ident ($extra:ident) : $scope:num := $body:term) =>
                  `(command| @[expose] public def $name ($extra : Nat) : Tower.Tm ($extra + $scope) := $body)
              | `(towerSyntaxRow| $name:ident ($extra:ident) : $scope:num := $body:term) =>
                  `(command| private def $name ($extra : Nat) : Tower.Tm ($extra + $scope) := $body)
              | `(towerSyntaxRow| $name:ident : $kind:ident := $body:term) =>
                  match kind.getId with
                  | `Head => `(command| def $name : Tower.Head := $body)
                  | `Level => `(command| def $name : LevelExpr Nat := $body)
                  | _ => throwErrorAt kind "expected the syntax sort Head or Level"
              | _ => throwUnsupportedSyntax
            elabCommand declaration

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
