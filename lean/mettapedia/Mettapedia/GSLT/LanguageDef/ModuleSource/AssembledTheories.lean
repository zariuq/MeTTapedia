module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading

/-!
# The declarations of a theory in one block

A theory stands on other theories, often in a long chain. Reading it means putting their declarations together, and for
a theory with hundreds of inferences this is most of the work. Theorems about such a page should not repeat it.

`assembledBlock` puts the declarations together, and the loader reads what is read from this block (`read_of_block`,
`language_of_block`).
`#assembled_block T` computes the block of a theory that `#joined_theory "F.module" T` has read, and defines `T.block`
as the result, written out. The command proves nothing. That the block is the right one is a statement for the kernel,

  `assembledBlock [] T.module = .ok T.block`,

proved once. The places of a judgment are named by numbers in the text, `argument:0` and so on, so the module that proves
the statement needs `import all Init.Data.Repr`, which lets the kernel compute decimal numerals.

Reading a page from its block takes the kernel some seconds, too. So what is read can be stored in the same way:
`read_page% T.block` stands for the sort formers of the page or for its declarations, written out. That they are the
right ones is again a statement for the kernel,

  `extendR ⟨[], {}⟩ T.block = .ok ⟨families, signature⟩`,

and all further theorems about the page start from `families` and `signature`.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

open ParametricAssembly (Entry Dependency provide assembleNamed)
open ParametricDecode (Context)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

/-- The declarations of a theory and of the theories that it stands on, in one block. -/
def assembledBlock (library : List (String × Decode Dependency)) (entry : Entry Batch) : Decode Block := do
  let parts ← entry.inputs.mapM (provide (fun file => library.lookup file) Except.ok)
  let result ← assembleNamed entry.checks [] entry.links parts
  return result.readingR

/-- **The loader reads what is read from the assembled block.** -/
theorem read_of_block {library : List (String × Decode Dependency)} {entry : Entry Batch} {b : Block} {c : Context}
    (assembled : assembledBlock library entry = .ok b) (checked : extendR ⟨[], {}⟩ b = .ok c) :
    readNamed library entry = .ok ⟨entry.target, c⟩ := by
  obtain ⟨parts, provided, h⟩ := bind_ok assembled
  obtain ⟨result, together, h⟩ := bind_ok h
  obtain rfl := Except.ok.inj h
  change (entry.inputs.mapM (provide (fun file => library.lookup file) Except.ok) >>= _) = _
  rw [provided]
  change (assembleNamed entry.checks [] entry.links parts >>= _) = _
  rw [together]
  change (extendR ⟨[], {}⟩ result.readingR >>= _) = _
  rw [checked]
  rfl

/-- **So the language of a theory is what is read from its assembled block.** The left side is how `#joined_theory`
defines `T.language`. -/
theorem language_of_block {library : List (String × Decode Dependency)} {entry : Entry Batch} {b : Block} {c : Context}
    (assembled : assembledBlock library entry = .ok b) (checked : extendR ⟨[], {}⟩ b = .ok c) :
    Except.map ParametricAssembly.Export.declarations (read library entry) = .ok c :=
  congrArg (Except.map ParametricAssembly.Export.declarations) (read_of_named (read_of_block assembled checked))

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

end

public meta section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories

open Lean Elab Command
open Mettapedia.OSLF.MeTTaIL Syntax
open ParametricDecode (Family Hypothesis Goal InstanceAt)
open ParametricDeclarations (Written)

/-! ## Declarations as terms of Lean -/

deriving instance ToExpr for CollType
deriving instance ToExpr for TypeExpr
deriving instance ToExpr for CarrierKind
deriving instance ToExpr for TypeDecl
deriving instance ToExpr for SyntaxPatternOp
deriving instance ToExpr for SyntaxItem
deriving instance ToExpr for RulePatternSite
deriving instance ToExpr for Pattern
deriving instance ToExpr for MetavariableOccurrence
deriving instance ToExpr for RuleBindingSpec
deriving instance ToExpr for Family
deriving instance ToExpr for Parametric.SortExpr
deriving instance ToExpr for Parametric.Field
deriving instance ToExpr for Parametric.Constructor
deriving instance ToExpr for Parametric.Relation
deriving instance ToExpr for Judgments.Observation
deriving instance ToExpr for Judgments.Relation
deriving instance ToExpr for Judgments.Claim
deriving instance ToExpr for Judgments.Call
deriving instance ToExpr for ParametricDecode.Judgment
deriving instance ToExpr for Hypothesis
deriving instance ToExpr for Goal
deriving instance ToExpr for InstanceAt
deriving instance ToExpr for ParametricDecode.Rule

/-- A proof that a name stands in a list, for one that does. -/
def membership (x : String) : List String → Lean.Expr
  | [] => mkApp2 (mkConst ``List.Mem.head [.zero]) (mkConst ``String) (toExpr x)
  | y :: ys =>
    if x == y then mkApp3 (mkConst ``List.Mem.head [.zero]) (mkConst ``String) (toExpr x) (toExpr ys)
    else mkApp5 (mkConst ``List.Mem.tail [.zero]) (mkConst ``String) (toExpr x) (toExpr y) (toExpr ys) (membership x ys)

instance (names : List String) : ToExpr (Parametric.Parameter names) where
  toExpr x := mkApp4 (mkConst ``Subtype.mk [.one]) (mkConst ``String)
    (.lam `x (mkConst ``String) (mkApp5 (mkConst ``Membership.mem [.zero, .zero]) (mkConst ``String)
      (mkApp (mkConst ``List [.zero]) (mkConst ``String))
      (mkApp (mkConst ``List.instMembership [.zero]) (mkConst ``String)) (toExpr names) (.bvar 0)) .default)
    (toExpr x.val) (membership x.val names)
  toTypeExpr := mkApp (mkConst ``Parametric.Parameter) (toExpr names)

/-- A proof that the names in a list are different, for a list where they are. -/
def differentNames (names : List String) : Lean.Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) (mkApp2 (mkConst ``List.Nodup [.zero]) (mkConst ``String) (toExpr names))
    (mkApp3 (mkConst ``List.nodupDecidable [.zero]) (mkConst ``String) (mkConst ``instDecidableEqString) (toExpr names))
    (mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- A declaration with its sort parameters. -/
def written {F : Type → Type} (family : Name)
    (quoted : ∀ names, ToExpr (F (Parametric.SortExpr (Parametric.Parameter names)))) (s : Written F) : Lean.Expr :=
  mkApp4 (mkConst ``Written.mk) (mkConst family) (toExpr s.names) (differentNames s.names)
    ((quoted s.names).toExpr s.body)

instance : ToExpr (Written Parametric.Constructor) where
  toExpr := written ``Parametric.Constructor fun _ => inferInstance
  toTypeExpr := mkApp (mkConst ``Written) (mkConst ``Parametric.Constructor)

instance : ToExpr (Written ParametricDecode.Judgment) where
  toExpr := written ``ParametricDecode.Judgment fun _ => inferInstance
  toTypeExpr := mkApp (mkConst ``Written) (mkConst ``ParametricDecode.Judgment)

instance : ToExpr (Written ParametricDecode.Rule) where
  toExpr := written ``ParametricDecode.Rule fun _ => inferInstance
  toTypeExpr := mkApp (mkConst ``Written) (mkConst ``ParametricDecode.Rule)

deriving instance ToExpr for ParametricDeclarations.Block

/-! ## A page as a term of Lean

A sort of a page contains a proof that it is formed over the sort formers of the page. So these terms stand over a term
`H` for the numbers of parameters of the sort formers. -/

/-- The sorts of a page. `K` is the value of `H`. -/
@[reducible] def sorts (H : Lean.Expr) (K : Parametric.Sorts) (V : Type) [ToExpr V] : ToExpr (Parametric.Ty K V) where
  toExpr t := mkApp4 (mkConst ``Parametric.Ty.mk) H (toTypeExpr V) (toExpr t.expr)
    (mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  toTypeExpr := mkApp2 (mkConst ``Parametric.Ty) H (toTypeExpr V)

/-- The declarations of one kind, each with its sort parameters. -/
@[reducible] def schemes (H : Lean.Expr) (K : Parametric.Sorts) {F : Type → Type} (family : Name)
    (quoted : ∀ T, ToExpr T → ToExpr (F T)) : ToExpr (Parametric.Scheme K F) where
  toExpr s := mkApp5 (mkConst ``Parametric.Scheme.mk) H (mkConst family) (toExpr s.names) (differentNames s.names)
    ((quoted _ (sorts H K _)).toExpr s.body)
  toTypeExpr := mkApp2 (mkConst ``Parametric.Scheme) H (mkConst family)

/-- The operations, judgments and inferences of a page. -/
def signature (H : Lean.Expr) {K : Parametric.Sorts} (d : ParametricDecode.Declarations K) : Lean.Expr :=
  mkApp4 (mkConst ``ParametricDecode.Declarations.mk) H
    (letI := schemes (F := Parametric.Constructor) H K ``Parametric.Constructor fun _ _ => inferInstance
     toExpr d.constructors)
    (letI := schemes (F := ParametricDecode.Judgment) H K ``ParametricDecode.Judgment fun _ _ => inferInstance
     toExpr d.judgments)
    (letI := schemes (F := ParametricDecode.Rule) H K ``ParametricDecode.Rule fun _ _ => inferInstance
     toExpr d.rules)

/-- `read_page% b` stands for what is read from the block `b`, written out: for the sort formers of the page where a
list of them is expected, and for its operations, judgments and inferences where `Declarations H` is expected. -/
elab "read_page% " b:term:max : term <= expected => do
  let type := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) (mkConst ``ParametricDecode.Context)
  let term ← Term.elabTermEnsuringType (← `(ParametricDeclarations.extendR ⟨[], {}⟩ $b)) (some type)
  Term.synthesizeSyntheticMVarsNoPostponing
  let result ← unsafe Meta.evalExpr (Except String ParametricDecode.Context) type (← instantiateMVars term)
    (checkMeta := false)
  match result with
  | .error e => throwErrorAt b "{e}"
  | .ok page =>
    let expected ← Meta.whnfR expected
    if expected.isAppOfArity ``ParametricDecode.Declarations 1 then return signature expected.appArg! page.signature
    else return toExpr page.families

/-! ## The command -/

/-- `#assembled_block T` defines `T.block`, the declarations of the theory `T.module` and of those that it stands on,
in one block. -/
elab "#assembled_block " chosen:ident : command => do
  let entry := mkIdent (chosen.getId ++ `module)
  let name := (← getCurrNamespace) ++ chosen.getId ++ `block
  liftTermElabM do
    let block := mkConst ``ParametricDeclarations.Block
    let type := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) block
    let term ← Term.elabTermEnsuringType (← `(ParametricDeclarations.assembledBlock [] $entry)) (some type)
    Term.synthesizeSyntheticMVarsNoPostponing
    let result ← unsafe Meta.evalExpr (Except String ParametricDeclarations.Block) type (← instantiateMVars term)
      (checkMeta := false)
    let value ← match result with
      | .ok b => pure (toExpr b)
      | .error e => throwErrorAt chosen "{chosen.getId}: {e}"
    let declaration := .defnDecl { name, levelParams := [], type := block, value, hints := .abbrev, safety := .safe }
    addDecl declaration (forceExpose := true)
    compileDecl declaration

end Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories

end
