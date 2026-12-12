module

public meta import Lean.Elab.Deriving.Repr

/-! Derive a `Repr` whose formatter is a reducible part of the public interface. -/

public meta section

namespace Mettapedia.Tools
open Lean Elab Command Deriving

/-- Use Lean's `Repr` derivation for a public inductive and expose its total formatter.
This also exposes the matchers that reduction of the formatter can require. -/
private def elabExposedRepr (id : TSyntax `ident) (partialFormat : Bool) (displayNamespace : Option String := none) : CommandElabM Unit := do
  let decl ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let cmds ← liftTermElabM do
    let ctx ← mkContext ``_root_.Repr "repr" decl
    if ctx.typeInfos.any (fun t => isPrivateName t.name || t.ctors.any isPrivateName) then
      throwErrorAt id "the representation requires public constructors"
    if ctx.usePartial != partialFormat then
      throwErrorAt id (if partialFormat then "expected a partial formatter"
        else "the derived formatter is partial and has no public reduction rule")
    let block ← Repr.mkMutualBlock ctx
    let labels : List (String × String) := match displayNamespace with
      | none => []
      | some labelStem => ctx.typeInfos.toList.flatMap fun (t : InductiveVal) =>
          t.ctors.map fun ctor => (ctor.toString, labelStem ++ "." ++ ctor.getString!)
    let exposed ← block.replaceM fun stx => do
      if let some label := stx.isStrLit? then
        if let some (_, replacement) := labels.find? (fun entry => entry.1 == label) then
          return some (Syntax.mkStrLit replacement)
      if stx matches `(Parser.Term.attrInstance| no_expose) then
        return some (← `(Parser.Term.attrInstance| expose)).raw
      return none
    if exposed == block then
      throwErrorAt id "unrecognized visibility of the derived formatter"
    return #[exposed] ++ (← mkInstanceCmds ctx ``_root_.Repr #[decl])
  withScope (fun sc => { sc with isPublic := true }) (cmds.forM elabCommand)

elab "derive_exposed_repr " id:ident : command => elabExposedRepr id false

/-- Publish the matchers of a partial formatter. Its formatter stays opaque to reduction. -/
elab "derive_partial_repr_matchers " id:ident : command => elabExposedRepr id true

/-- Expose a total derived formatter while keeping the diagnostic labels of
constructors whose defining namespace has moved. -/
elab "derive_exposed_repr_with_labels " id:ident " from " labels:str : command =>
  elabExposedRepr id false (some labels.getString)

end Mettapedia.Tools
