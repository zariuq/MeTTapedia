module

public import Mathlib.Computability.TuringMachine.Config
public import Mathlib.Tactic.DeriveEncodable
import all Mathlib.Tactic.DeriveEncodable
meta import Mathlib.Tactic.DeriveEncodable

/-!
# Chapter 7: Encodable instance for `Turing.ToPartrec.Code`

We use `Encodable` so programs can be decoded from bitstrings via `Encodable.decode`.
This instance is shared by both the toy Chapter 7 development and the core-generic `CoreToPartrec`
bridge, so it lives in a small standalone module.
-/


@[expose] public section

end

local elab "derive_private_partrec_code_encodable" : command => do
  Lean.Elab.Command.withScope (fun scope => { scope with isPublic := false }) do
    unless ← Mathlib.Deriving.Encodable.mkEncodableInstance #[``_root_.Turing.ToPartrec.Code] do
      Lean.throwError "ToPartrec.Code Encodable derivation failed"

section
derive_private_partrec_code_encodable
private def privateCodeEncodable : Encodable _root_.Turing.ToPartrec.Code := inferInstance
end

@[expose] public section

@[no_expose] instance instEncodableCode : Encodable _root_.Turing.ToPartrec.Code :=
  privateCodeEncodable

