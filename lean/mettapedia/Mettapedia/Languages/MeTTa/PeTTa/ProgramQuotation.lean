module

public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics
public meta import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics
public import MeTTailCore.Crypto.SHA256
public meta import MeTTailCore.Crypto.SHA256
public meta import Lean.Elab.Term

/-!
# Literal source packages for PeTTa program proofs

A quotation reads literal source text or an existing program file and retains
its exact source text, digest and parsed program. The digest must match the
supplied pin. Expansion contains only ordinary data constructors; it introduces
no checking primitive and does not produce a MeTTa program.

The text reader remains a named boundary. Kernel checking establishes the
theorems about the retained constructor data, not byte-level parser adequacy.
File quotations must register their source files as Lake inputs so changed text
cannot silently reuse an earlier quoted program.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ProgramQuotation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open SpaceSemantics (Program Equation)

@[expose] section

structure QuotedProgram where
  text : String
  digest : String
  program : Program

end

public meta section

open Lean Elab Term

private def groundedExpr : GroundedValue → Expr
  | .int value => mkApp (mkConst ``GroundedValue.int) (toExpr value)
  | .string value => mkApp (mkConst ``GroundedValue.string) (toExpr value)
  | .bool value => mkApp (mkConst ``GroundedValue.bool) (toExpr value)
  | .custom name value => mkApp2 (mkConst ``GroundedValue.custom) (toExpr name) (toExpr value)

private partial def listExpr (elementType : Expr) (elements : List Expr) : Expr :=
  match elements with
  | [] => mkApp (mkConst ``List.nil [.zero]) elementType
  | [element] => mkApp3 (mkConst ``List.cons [.zero]) elementType element
      (mkApp (mkConst ``List.nil [.zero]) elementType)
  | _ =>
      let (first, rest) := elements.splitAt (elements.length / 2)
      mkApp3 (mkConst ``List.append [.zero]) elementType
        (listExpr elementType first) (listExpr elementType rest)

private partial def atomExpr : Atom → Expr
  | .symbol value => mkApp (mkConst ``Atom.symbol) (toExpr value)
  | .var value => mkApp (mkConst ``Atom.var) (toExpr value)
  | .grounded value => mkApp (mkConst ``Atom.grounded) (groundedExpr value)
  | .expression values => mkApp (mkConst ``Atom.expression)
      (listExpr (mkConst ``Atom) (values.map atomExpr))

private def atomsExpr (values : List Atom) : Expr :=
  listExpr (mkConst ``Atom) (values.map atomExpr)

private def equationExpr (equation : Equation) : Expr :=
  mkApp3 (mkConst ``Equation.mk) (toExpr equation.head)
    (atomsExpr equation.arguments) (atomExpr equation.body)

private partial def equationChunksExpr (equations : List Equation) : TermElabM Expr := do
  let listType := mkApp (mkConst ``List [.zero]) (mkConst ``Equation)
  if equations.length ≤ 8 then
    Lean.Meta.mkAuxDefinition (← mkAuxName `sourceEquations) listType
      (listExpr (mkConst ``Equation) (equations.map equationExpr))
  else
    let (first, rest) := equations.splitAt (equations.length / 2)
    return mkApp3 (mkConst ``List.append [.zero]) (mkConst ``Equation)
      (← equationChunksExpr first) (← equationChunksExpr rest)

private def formKindExpr : SpaceSemantics.FormKind → Expr
  | .equation => mkConst ``SpaceSemantics.FormKind.equation
  | .declaration => mkConst ``SpaceSemantics.FormKind.declaration
  | .fact => mkConst ``SpaceSemantics.FormKind.fact

private def programExpr (program : Program) : TermElabM Expr := do
  return mkApp5 (mkConst ``Program.mk)
    (← equationChunksExpr program.equations)
    (atomsExpr program.declarations) (atomsExpr program.initializers)
    (atomsExpr program.facts)
    (listExpr (mkConst ``SpaceSemantics.FormKind) (program.layout.map formKindExpr))

private def quotedProgramExpr (text expectedDigest : String) (source pin : Syntax) : TermElabM Expr := do
  let digest := MeTTailCore.Crypto.SHA256.sha256Hex text
  unless digest = expectedDigest do
    throwErrorAt pin "source digest differs from the pinned artifact"
  let .ok program := SpaceSemantics.readProgram text
    | throwErrorAt source "source program reading failed"
  return mkApp3 (mkConst ``QuotedProgram.mk) (toExpr text) (toExpr digest) (← programExpr program)

scoped syntax "petta_source% " str " sha256 " str : term
scoped syntax "petta_source_file% " str " sha256 " str : term

elab_rules : term
  | `(petta_source% $text:str sha256 $pin:str) =>
      quotedProgramExpr text.getString pin.getString text pin
  | `(petta_source_file% $path:str sha256 $pin:str) => do
      let context ← readThe Lean.Core.Context
      let some parent := (System.FilePath.mk context.fileName).parent
        | throwErrorAt path "cannot locate the quoting module"
      let text ← IO.FS.readFile (parent / path.getString)
      quotedProgramExpr text pin.getString path pin

end

end Mettapedia.Languages.MeTTa.PeTTa.ProgramQuotation
