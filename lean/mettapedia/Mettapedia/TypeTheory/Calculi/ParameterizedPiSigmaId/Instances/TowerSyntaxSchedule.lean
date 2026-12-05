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

