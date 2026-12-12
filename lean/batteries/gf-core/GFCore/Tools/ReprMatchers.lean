module

public meta import Lean.Elab.Deriving.Repr

/-! Retain the matchers used by GF's derived public formatters. -/

public meta section

namespace GFCore.Tools

open Lean Elab Command Deriving

syntax (name := deriveGFRepr) "derive_gf_repr " ident : command

@[command_elab deriveGFRepr]
meta def elabGFRepr : CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  let decl ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let cmds ← liftTermElabM do
    let ctx ← mkContext ``_root_.Repr "repr" decl
    let block ← Repr.mkMutualBlock ctx
    let exposed ← block.replaceM fun stx => do
      if stx matches `(Parser.Term.attrInstance| no_expose) then
        return some (← `(Parser.Term.attrInstance| expose)).raw
      return none
    if exposed == block then
      throwErrorAt id "missing visibility attribute on the derived formatter"
    return #[exposed] ++ (← mkInstanceCmds ctx ``_root_.Repr #[decl])
  withScope (fun sc => { sc with isPublic := true }) (cmds.forM elabCommand)

end GFCore.Tools
