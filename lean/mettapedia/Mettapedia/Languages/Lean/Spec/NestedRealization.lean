module

public import Mettapedia.Languages.Lean.Spec.NestedScan

/-!
# Realizing discovered applications as an ordinary mutual declaration
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

/-- Number of arguments of a Lean kernel type annotation (`src/kernel/expr.cpp`:
`consume_type_annotations`, invoked in `src/kernel/inductive.cpp`:
`add_inductive_fn::check_constructors` and `add_inductive_fn::mk_rec_infos`, mirrored in
`Lean4Lean/Inductive/Add.lean`: `consumeFieldAnnotations` and `deepWhnfField`). -/
def annotationArity (n : Name) : Nat :=
  if nameEqB n ``optParam || nameEqB n ``autoParam then 2
  else if nameEqB n ``outParam || nameEqB n ``semiOutParam then 1
  else 0

/-- Strip head kernel type annotations (`optParam`, `autoParam`, `outParam`, `semiOutParam`),
mirroring `consume_type_annotations` in `src/kernel/expr.cpp` / `src/kernel/inductive.cpp`. -/
def consumeTypeAnnotations : Expr → Expr
  | .app (.app (.const n ls) a) b =>
    if annotationArity n = 2 then consumeTypeAnnotations a else .app (.app (.const n ls) a) b
  | .app (.const n ls) a =>
    if annotationArity n = 1 then consumeTypeAnnotations a else .app (.const n ls) a
  | e => e

/-- All the products above a candidate recursive occurrence. -/
def products : Expr → List Expr × Expr
  | .forallE A b => (A :: (products b).1, (products b).2)
  | e => ([], e)

/-- Reduce a constructor field's `∀` spine to weak head normal form and strip head type
annotations on each domain binder, mirroring `add_inductive_fn::check_positivity`,
`add_inductive_fn::is_rec_argument`, and `add_inductive_fn::mk_rec_infos` in
`src/kernel/inductive.cpp` (`Lean4Lean/Inductive/Add.lean`: `deepWhnfField`). -/
def deepWhnfField (whnf : List Expr → Expr → Check.Res Expr) :
    Nat → List Expr → Expr → Check.Res (List Expr × Expr)
  | 0, _, _ => .out
  | n + 1, Γ, A =>
    (whnf Γ A).bind fun A' =>
      match A' with
      | .forallE D B =>
        let D' := consumeTypeAnnotations D
        (deepWhnfField whnf n (D' :: Γ) B).map fun (xs, body) => (D' :: xs, body)
      | body => .ok ([], body)

/-- Read a recursive field from its actual rewritten domain. A recursive occurrence has a
strictly positive telescope (after weak-head reduction via `whnf`, as in `src/kernel/inductive.cpp`:
`add_inductive_fn::check_positivity` / `add_inductive_fn::is_rec_argument`), the common parameters
at the correct depth, and indices free of occurrences of the mutual block. -/
def classify (src : InductDecl) (names : List Name)
    (whnf : List Expr → Expr → Check.Res Expr) (depth k : Nat) (Γ : List Expr) (A : Expr) :
    Except Error FieldKind :=
  if A.mentions names then
    match deepWhnfField whnf depth Γ (consumeTypeAnnotations A) with
    | .out => .error .inference
    | .no => .error .positivity
    | .ok (xs, result) =>
      match result.unApp.1 with
      | .const I _ =>
        let j := names.findIdx (nameEqB I)
        let is := result.unApp.2.drop src.nparams
        if j < names.length ∧ (∀ x ∈ xs, x.mentions names = false) ∧
            (∀ i ∈ is, i.mentions names = false) ∧
            result = appN (.const I (VLevel.params src.uvars))
              (bvarsFrom (k + xs.length) src.nparams ++ is) then
          .ok (.recursive xs j is)
        else .error .positivity
      | _ => .error .positivity
  else .ok .nonrecursive

/-- Field levels come from delta-aware sort inference (`Check.sortOf`, matching
`type_checker::ensure_type` = `infer` + `ensure_sort` with `whnf` in
`src/kernel/inductive.cpp`: `add_inductive_fn::check_constructors`) in the context of earlier
fields. `Field.dom` retains the declared domain while `Field.type` strips head kernel type
annotations (`consume_type_annotations`). No input `Field.kind`, `Field.type` or `Field.level`
is trusted. -/
def readFields (src : InductDecl) (names : List Name) (so : Block.SortOracle)
    (whnf : List Expr → Expr → Check.Res Expr) (depth : Nat) :
    Nat → List Expr → List Expr → Except Error (List Field)
  | _, _, [] => .ok []
  | k, Γ, A :: rest => do
    let ty := consumeTypeAnnotations A
    let kind ← classify src names whnf depth k Γ A
    match so src.uvars Γ ty with
    | .ok l => return ⟨A, ty, l, kind⟩ :: (← readFields src names so whnf depth (k+1) (ty :: Γ) rest)
    | _ => throw .inference

/-- Rebuild the constructor only if the result literally applies this
row to the proper variable prefix and the declared number of indices. -/
def readCtor (E : Env) (src : InductDecl) (rs : List Request)
    (names : List Name) (so : Block.SortOracle)
    (whnf : List Expr → Expr → Check.Res Expr) (depth : Nat) (row : Row) (t : Telescope) :
    Except Error Constructor := do
  let body ← walk E src (resolve rs) 0 t.body
  match peelForall t.nfields body with
  | some (ds, result) =>
    let is := result.unApp.2.drop src.nparams
    if is.length = row.indices.length ∧ (∀ i ∈ is, i.mentions names = false) ∧
        result = appN (.const row.name (VLevel.params src.uvars))
          (bvarsFrom ds.length src.nparams ++ is) then
      let fs ← readFields src names so whnf depth 0 src.params.reverse ds
      return ⟨t.name, t.params, fs, is⟩
    else throw .constructor
  | none => throw .constructor

def readRow (E : Env) (src : InductDecl) (rs : List Request) (names : List Name)
    (so : Block.SortOracle) (whnf : List Expr → Expr → Check.Res Expr) (depth : Nat) (row : Row) :
    Except Error InductiveType := do
  let ctors ← row.ctors.mapM (readCtor E src rs names so whnf depth row)
  return ⟨row.name, row.type, row.indices, row.level, ctors, none⟩

/-- Inference of field sorts needs just the type-former headers. The
ordinary block checker subsequently checks the reconstructed block with
the complete constructor and recursor metadata. -/
def withHeaders (E : Env) (src : InductDecl) (rows : List Row)
    (safety : Lean.DefinitionSafety) : Env :=
  let decl : InductDecl := ⟨src.uvars, src.params, rows.map fun row =>
    ⟨row.name, row.type, row.indices, row.level, [], none⟩⟩
  let headers := Env.ofInfos (Block.typeInfos decl (decide (safety = .unsafe)))
  ⟨fun n => (headers.lookup n).or (E.lookup n), E.quotInit⟩

/-- The actual expansion. Discovery and realization use the same
syntactic traversal. The first pass finds the least queue closed under
installed constructor telescopes. The second can resolve only those keys.
Field sorts use `Check.sortOf` (`ensure_type` in `src/kernel/inductive.cpp`) and
recursive classification uses `Check.run` `.whnfTy` (`check_positivity` / `mk_rec_infos`). -/
def expand (E : Env) (fuel : Nat) (src : InductDecl)
    (ext : Bool := false) (safety : Lean.DefinitionSafety := .safe)
    (eqL : List Equation := []) (pg : ProjGuardPolicy := .strictNeverZero) :
    Except Error Expansion :=
  if SourceOK src then do
    let rs ← gather E src fuel
    let ds ← rs.mapM (load E src)
    let rows := src.types.map (sourceRow src) ++ ds.map Loaded.row
    let ET := withHeaders E src rows safety
    let so := Check.sortOf ext pg ET eqL safety fuel
    let whnf : List Expr → Expr → Check.Res Expr :=
      fun Γ e => Check.run ext pg ET eqL [] src.uvars safety fuel (.whnfTy (Γ.map .cdecl) e)
    let ts ← rows.mapM (readRow E src rs (rows.map Row.name) so whnf fuel)
    return ⟨⟨src.uvars, src.params, ts⟩, ds.map Loaded.copy⟩
  else .error .source

theorem bad_source {src : InductDecl} (bad : ¬ SourceOK src)
    (E : Env) (fuel : Nat) (ext : Bool) (safety : Lean.DefinitionSafety)
    (eqL : List Equation := []) (pg : ProjGuardPolicy := .strictNeverZero) :
    expand E fuel src ext safety eqL pg = .error .source := by
  rw [expand, ite_eq_right bad]

/-- A nonuniform occurrence anywhere in a constructor is refused,
including occurrences beneath a nested family that would erase them. -/
theorem nonuniform {src : InductDecl} {p : Nat × Constructor} (member : p ∈ src.ctors)
    (bad : uniform src 0 (src.ctorType p.1 p.2) = false)
    (E : Env) (fuel : Nat) (ext : Bool) (safety : Lean.DefinitionSafety)
    (eqL : List Equation := []) (pg : ProjGuardPolicy := .strictNeverZero) :
    expand E fuel src ext safety eqL pg = .error .source := by
  apply bad_source
  intro valid
  exact Bool.false_ne_true (bad.symm.trans (valid.2.2.2 p member).2.2.2.2.2)

end Mettapedia.Languages.Lean.Spec.Nested
