module

public meta import Lean.Elab.Deriving.Repr

/-! Derive a `Repr` whose formatter is a reducible part of the public interface. -/

public meta section

namespace MeTTailCore.Tools
open Lean Elab Command Deriving

/-- Use Lean's `Repr` derivation for a public inductive and expose its total formatter.
This also exposes the matchers that reduction of the formatter can require. -/
syntax (name := exposedRepr) "derive_exposed_repr " ident : command

/-- Export the formatter's generated matchers. A partial formatter remains opaque to the kernel. -/
syntax (name := publicReprMatchers) "derive_repr_matchers " ident : command

@[command_elab exposedRepr, command_elab publicReprMatchers]
meta def elabReprObserver : CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  let decl ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let cmds ← liftTermElabM do
    let ctx ← mkContext ``_root_.Repr "repr" decl
    if ctx.typeInfos.any (fun t => isPrivateName t.name || t.ctors.any isPrivateName) then
      throwErrorAt id "the representation requires public constructors"
    if ctx.usePartial && stx.getKind == ``exposedRepr then
      throwErrorAt id "the derived formatter is partial and has no public reduction rule"
    let block ← Repr.mkMutualBlock ctx
    let exposed ← block.replaceM fun stx => do
      if stx matches `(Parser.Term.attrInstance| no_expose) then
        return some (← `(Parser.Term.attrInstance| expose)).raw
      return none
    if exposed == block then
      throwErrorAt id "unrecognized visibility of the derived formatter"
    return #[exposed] ++ (← mkInstanceCmds ctx ``_root_.Repr #[decl])
  withScope (fun sc => { sc with isPublic := true }) (cmds.forM elabCommand)

end MeTTailCore.Tools
