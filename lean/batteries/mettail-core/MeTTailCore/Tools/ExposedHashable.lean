module

public meta import Lean.Elab.Deriving.Hashable

/-! Expose hash functions when their exact reductions are part of a module interface. -/

public meta section

namespace MeTTailCore.Tools

open Lean Elab Command Deriving

/-- Derive the usual hash function, keeping its equations available to ordinary importers. -/
elab "derive_exposed_hashable " id:ident : command => do
  let decl <- liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let cmds <- liftTermElabM do
    let ctx <- mkContext ``_root_.Hashable "hash" decl
    if ctx.usePartial || ctx.typeInfos.any (fun t => isPrivateName t.name || t.ctors.any isPrivateName) then
      throwErrorAt id "expected a total hash on public constructors"
    let block <- Hashable.mkHashFuncs ctx
    let exposed <- block.replaceM fun stx => do
      if stx matches `(Parser.Term.attrInstance| no_expose) then
        return some (<- `(Parser.Term.attrInstance| expose)).raw
      return none
    if exposed == block then
      throwErrorAt id "unrecognized visibility of the derived hash function"
    return #[exposed] ++ (<- mkInstanceCmds ctx ``_root_.Hashable #[decl])
  withScope (fun sc => { sc with isPublic := true }) (cmds.forM elabCommand)

end MeTTailCore.Tools
