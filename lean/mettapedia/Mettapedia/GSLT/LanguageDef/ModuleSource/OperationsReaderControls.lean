module

public import Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarationsText
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Prelude

/-! # Module and standalone readings of contextual operation declarations

A theory named Operations supplies an argument to the entry theory.
The same unreserved word starts the block extending that argument.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.OperationsReaderControls
open ContextualOperationDeclarations
open scoped Commands ContextualOperationDeclarations.Text

Module Tabulating {
  Theory Operations() { Types { A; } }
  Theory Add(o : Operations) {
    o Operations { Tabulate (n : Nat, body : [i : Fin n] Nat) : Vec Nat n; }
  }
  theory Add(Operations())
}

def standaloneTabulate := contextual_operations% "Operations {
  Tabulate (n : Nat, body : [i : Fin n] Nat) : Vec Nat n;
}"

theorem module_rows : Tabulating.operations.toOption = some standaloneTabulate := by decide +kernel

/-- The selected theory's operations preserve the full dependent profile,
including its argument-local telescope. -/
theorem module_profiles {H : Type} (globals : DependentSignatures.Scope H 0)
    (projections : DependentSignatures.Projections H) (qualify : String → Lean.Name)
    (families : List InductiveSyntax.Family) :
    Tabulating.operations.toOption.bind (profiles globals projections qualify families) =
      profiles globals projections qualify families standaloneTabulate := by rw [module_rows]; rfl

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation in
/-- At the Nat/Fin/Vec interface the body binds its own index and the
length in the result still denotes the outer parameter. -/
theorem module_tabulate_type :
    let globals : DependentSignatures.Scope Unit 0 := fun name =>
      if name ∈ ["Nat", "Fin", "Vec"] then some (.const (.mkSimple name)) else none
    let c {k : Nat} (name : String) : Tm Unit k := .const (.mkSimple name)
    ((Tabulating.operations.toOption.bind
      (profiles globals (fun _ _ => none) Lean.Name.mkSimple [])).map fun rows =>
        rows.map (fun entry => (entry.1, entry.2.type))) =
      some [("Tabulate", .pi (c "Nat") (.pi (.pi (.app (c "Fin") (.var 0)) (c "Nat"))
        (.app (.app (c "Vec") (c "Nat")) (.var 1))))] := by
  decide +kernel

#module_roundtrip Tabulating

Module ScopedRows {
  Theory Empty() { Operations {} }
  Theory Read() {
    Empty() Operations {
      Choose (n : Nat, x : Fin n, body : [n : Nat, j : Fin n] Fin n) : Fin n;
      Run () : Nat;
    }
  }
  theory Read()
}

theorem nested_rows : ScopedRows.operations.toOption =
    some (contextual_operations% "Operations {
      Choose (n : Nat, x : Fin n, body : [n : Nat, j : Fin n] Fin n) : Fin n;
      Run () : Nat;
    }") := by decide +kernel

#module_roundtrip ScopedRows

Module WithoutSlots {
  Theory Operations() { Types { A; } }
  theory Operations()
}

theorem no_block : WithoutSlots.operations.toOption = some [] := by decide +kernel

/-- error: expected an Operations block -/
#guard_msgs in
example : List Operation := contextual_operations% "Types { A; }"

open Mettapedia.Languages.MeTTa.OSLFCore (Atom) in
/-- The LBNF production keeps the block head as an Ident token.
Its decoder checks the spelling before processing the list of rows. -/
private def emptyBlockTree (word : String) : Atom := Id.run do
  let nil := Atom.symbol "LNil"
  let cons := fun a b => Atom.expression [.symbol "LCons", a, b]
  let text : Atom := word.toList.foldr (fun c rest =>
    .expression [.symbol "bnf-v1:text-cons", .grounded (.int c.toNat), rest]) (.symbol "bnf-v1:text-nil")
  let token : Atom := .expression [.symbol "LbnfAstTokenV1", .grounded (.string "Ident"), nil, text, nil, nil, nil]
  let rows : Atom := .expression [.symbol "LbnfAstListV1", nil, nil, nil]
  return .expression [.symbol "LbnfAstNodeV1", nil, .grounded (.string "BOperations"), nil, cons token (cons rows nil)]

open Lean Elab Command in
run_cmd
  match (LbnfDecode.block (emptyBlockTree "Operations")).run ("Test", 0) with
  | .ok (.operations [], _) => pure ()
  | _ => throwError "expected an empty Operations block"
  match (LbnfDecode.block (emptyBlockTree "Operation")).run ("Test", 0) with
  | .error "expected Operations, found Operation" => pure ()
  | _ => throwError "expected the unrecognized block name to be refused"

open Lean Elab Command in
run_cmd
  activateScoped `Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
  activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
  let env ← getEnv
  for source in ["Operation { Run () : Nat; }", "Operations { Bad (x : [i : Nat]) : Nat; }"] do
    if (Commands.readFormat env `moduleFile ("Module Broken { Theory T() { " ++ source ++ " } theory T() }") "<module>").isOk then
      throwError "accepted malformed operation source: {source}"
    if (Commands.readFormat env `moduleBlock source "<block>").isOk then
      throwError "accepted malformed standalone block: {source}"

end Mettapedia.GSLT.LanguageDef.ModuleSource.OperationsReaderControls
