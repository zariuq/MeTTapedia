module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerSyntaxRows
public meta import Lean.Elab.Command

/-! Order-preserving batches of scoped syntax aliases. -/

public meta section

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

open Lean Elab Command

declare_syntax_cat towerScheduledAlias
syntax num ":" ident "@" num : towerScheduledAlias
declare_syntax_cat towerAliasGroup
syntax ident ":" num "[" towerScheduledAlias,* "]" : towerAliasGroup

private meta initialize towerSyntaxSchedules :
    EnvExtension (NameMap (Nat × Std.HashMap Nat (TSyntax `towerSyntaxRow))) ←
  registerEnvExtension (pure {})

/-- Register syntax aliases for later row chunks in this module. -/
syntax "register_tower_syntax_schedule " ident ":" num " [" towerAliasGroup,* "]" : command
syntax "declare_tower_syntax_from " ident " at " num " take " num " [" towerSyntaxRow,* "]" : command


private structure TowerResidualRow where
  constructor : Name
  label : TSyntax `ident
  scope : Nat
  dependencies : List Nat

private meta initialize towerResidualSchedules :
    EnvExtension (NameMap (Std.HashMap Nat TowerResidualRow × Array (TSyntax `ident))) ←
  registerEnvExtension (pure {})

private def residualDecimal (origin : Syntax) (text : String) : CommandElabM Nat := do
  let some number := text.toNat? | throwErrorAt origin "expected a decimal row coordinate"
  unless toString number == text do
    throwErrorAt origin "expected a canonical row coordinate"
  return number

private def residualLabel (row : TSyntax `towerSyntaxRow) : CommandElabM (TSyntax `ident) :=
  match row with
  | `(towerSyntaxRow| $label:ident : $_:num := $_:term)
  | `(towerSyntaxRow| $label:ident : $_:ident := $_:term)
  | `(towerSyntaxRow| $label:ident ($_:ident) : $_:num := $_:term)
  | `(towerSyntaxRow| public $label:ident ($_:ident) : $_:num := $_:term) => pure label
  | _ => throwUnsupportedSyntax

declare_syntax_cat towerResidualGroup
syntax ident str : towerResidualGroup

/-- Register the residual constructor applications at their original positions.
The only arguments on this wire are earlier row positions. -/
elab "register_tower_residual_aliases " schedule:ident
    " [" groups:towerResidualGroup,* "]" : command => do
  let key := (← getCurrNamespace) ++ schedule.getId
  let base := towerSyntaxSchedules.getState (← getEnv)
  let some (total, old) := base.find? key | throwErrorAt schedule "unknown tower syntax schedule"
  let states := towerResidualSchedules.getState (← getEnv)
  if (states.find? key).isSome then
    throwErrorAt schedule "duplicate residual alias schedule"
  let mut records : Std.HashMap Nat TowerResidualRow := {}
  for group in groups.getElems do
    let `(towerResidualGroup| $op:ident $wire:str) := group | throwUnsupportedSyntax
    let arity ← match op.getId.toString with
      | "lam" | "fst" | "snd" | "refl" | "head" => pure 1
      | "pi" | "sigma" | "app" | "pair" => pure 2
      | "id" => pure 3
      | _ => throwErrorAt op "unknown residual Tower constructor"
    let constructor := `Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm ++ op.getId
    for record in wire.getString.splitOn ";" do
      let [position,payload] := record.splitOn ":" |
        throwErrorAt wire "malformed residual alias"
      let [label,placement] := payload.splitOn "@" |
        throwErrorAt wire "malformed residual alias label"
      let [scope,children] := placement.splitOn "=" |
        throwErrorAt wire "malformed residual alias placement"
      let index ← residualDecimal wire position
      let ambient ← residualDecimal wire scope
      unless index < total do
        throwErrorAt wire "residual alias outside the declaration schedule"
      if records.contains index || old.contains index then
        throwErrorAt wire "duplicate residual alias position"
      unless label.length == 20 &&
          label.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
        throwErrorAt wire "invalid residual alias suffix"
      let dependencies ← (children.splitOn ",").mapM (residualDecimal wire)
      unless dependencies.length == arity do
        throwErrorAt wire "wrong residual constructor arity"
      unless dependencies.all (· < index) do
        throwErrorAt wire "residual alias must read earlier declarations"
      let localName := mkIdentFrom wire (Name.mkSimple ("syntax_" ++ label))
      records := records.insert index ⟨constructor,localName,ambient,dependencies⟩
  modifyEnv fun env => towerResidualSchedules.setState env (states.insert key (records,#[]))

elab_rules : command
  | `(command| register_tower_syntax_schedule $name:ident : $total:num [$groups:towerAliasGroup,*]) => do
      let key := (← getCurrNamespace) ++ name.getId
      let registry := towerSyntaxSchedules.getState (← getEnv)
      if (registry.find? key).isSome then
        throwErrorAt name "duplicate tower syntax schedule"
      let mut slots : Std.HashMap Nat (TSyntax `towerSyntaxRow) := {}
      for group in groups.getElems do
        let `(towerAliasGroup| $template:ident : $base:num [$aliases:towerScheduledAlias,*]) := group |
          throwUnsupportedSyntax
        for item in aliases.getElems do
          let `(towerScheduledAlias| $position:num : $label:ident @ $extra:num) := item |
            throwUnsupportedSyntax
          let index := position.getNat
          if index ≥ total.getNat then
            throwErrorAt item "alias position is outside the declaration schedule"
          if slots.contains index then
            throwErrorAt item "duplicate alias position"
          let n : TSyntax `num := ⟨Syntax.mkNumLit (toString (extra.getNat + base.getNat))⟩
          let row ← `(towerSyntaxRow| $label:ident : $n:num := $template:ident $extra:num)
          slots := slots.insert index row
      modifyEnv fun env => towerSyntaxSchedules.setState env (registry.insert key (total.getNat, slots))
  | `(command| declare_tower_syntax_from $name:ident at $start:num take $length:num
        [$ordinary:towerSyntaxRow,*]) => do
      let key := (← getCurrNamespace) ++ name.getId
      let some (total, slots) := (towerSyntaxSchedules.getState (← getEnv)).find? key |
        throwErrorAt name "unknown tower syntax schedule"
      let last := start.getNat + length.getNat
      unless 0 < length.getNat && last ≤ total do
        throwErrorAt length "row chunk is outside the declaration schedule"
      let residualStates := towerResidualSchedules.getState (← getEnv)
      if let some (residuals, previous) := residualStates.find? key then
        unless previous.size == start.getNat do
          throwErrorAt start "residual chunks must follow the declaration order"
        let mut names := previous
        let mut rawPos := 0
        let mut pending : Array (TSyntax `towerSyntaxRow) := #[]
        for index in [start.getNat:last] do
          let row : TSyntax `towerSyntaxRow ← if let some residual := residuals[index]? then do
              let constructor := mkIdentFrom residual.label residual.constructor
              let mut arguments : Array (TSyntax `term) := #[]
              for dependency in residual.dependencies do
                let some name := names[dependency]? |
                  throwErrorAt residual.label "unavailable residual child"
                arguments := arguments.push ⟨name.raw⟩
              let argScope := Syntax.mkNumLit (toString residual.scope)
              `(towerSyntaxRow| $(residual.label):ident : $argScope:num :=
                $constructor:ident $arguments*)
            else if let some savedRow := slots[index]? then
              pure savedRow
            else do
              let some ordinaryRow := ordinary.getElems[rawPos]? |
                throwErrorAt name "not enough ordinary syntax rows"
              rawPos := rawPos + 1
              pure ordinaryRow
          names := names.push (← residualLabel row)
          pending := pending.push row
        unless rawPos == ordinary.getElems.size do
          throwErrorAt name "too many ordinary syntax rows"
        elabCommand (← `(command| declare_tower_syntax [$pending,*]))
        modifyEnv fun env =>
          towerResidualSchedules.setState env (residualStates.insert key (residuals,names))
        return
      let mut rows : Array (TSyntax `towerSyntaxRow) := #[]
      let mut next := 0
      for index in [start.getNat:last] do
        if let some row := slots[index]? then
          rows := rows.push row
        else
          let some row := ordinary.getElems[next]? | throwErrorAt name "not enough ordinary syntax rows"
          rows := rows.push row
          next := next + 1
      unless next == ordinary.getElems.size do
        throwErrorAt name "too many ordinary syntax rows"
      elabCommand (← `(command| declare_tower_syntax [$rows,*]))

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

