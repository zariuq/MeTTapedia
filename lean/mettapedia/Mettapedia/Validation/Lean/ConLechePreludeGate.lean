module

public meta import Mettapedia.Validation.Lean.ConLechePreludeGateCore

/-!
# `Init.Prelude` through the core checker and con-leche's verified check, at build time

The gate of `ConLechePreludeGateCore` without the extensions, on the fuels 16, 32 and 64: the
setting of `Upstream.specModel_of_upstream`. Arithmetic on literals is on, as by default, and
admits no operation without the extensions. Building this module runs it, and fails when
con-leche refuses the admitted stream. The executable `conLechePreludeGate` runs the same gate
compiled, with or without the extensions, reporting every group's verdict and time.
-/

public meta section

#eval show IO Unit from do
  let code ← Mettapedia.Validation.Lean.ConLechePreludeGate.gate {} IO.println
  if code ≠ 0 then throw <| IO.userError "con-leche refuses the translated stream"
