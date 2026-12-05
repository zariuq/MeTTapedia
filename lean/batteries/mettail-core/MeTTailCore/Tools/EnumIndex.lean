module

public meta import Lean.Elab.Deriving.Basic

/-! Public lookup tables for the constructors of finite enumerations. -/

public meta section

namespace MeTTailCore.Tools
open Lean Elab Command

/-- Derive the standard equality procedure and retain the generated `ofNat` table
for kernel reduction in importing modules. -/
elab "derive_enum_index " id:ident : command => do
  let decl ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let info ← getConstInfoInduct decl
  unless (← isEnumType decl) && !(isPrivateName decl || info.ctors.any isPrivateName) do
    throwErrorAt id "expected a public enumeration with public constructors"
  withExporting (applyDerivingHandlers ``DecidableEq #[decl] (setExpose := true))

end MeTTailCore.Tools
