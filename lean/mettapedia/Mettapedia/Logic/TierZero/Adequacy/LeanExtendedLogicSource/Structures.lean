module

public import Mettapedia.Languages.Lean.Spec.Metatheory
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Renaming
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.TelescopeWalk

/-!
# Structures and the types of their fields

A structure is an inductive type with one constructor (`StructureDecl`, `StructureDecl.DeclaredIn`). The constructor's
type `∀ telescope, result` lists the parameters and then the fields, and the type of an argument may mention the
arguments before it.

* `S.argType ls before` is the declared type of the constructor's next argument after the arguments `before`, with
  these put in for the variables of the telescope.
* `S.fieldType ls params e i` is therefore the type of field `i` of an element `e`: the declared type of the field with
  the parameters and the projections `e.0, …, e.(i-1)` put in.
* `S.mentionedBefore i` are the fields before field `i` that a later field, or the result, mentions.

These are the types and the fields that the specification reaches by its walk along the telescope (`argType_eq`,
`fieldType_eq`, `mem_mentionedBefore`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean (Name)
open Lean4Lean (VLevel)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr (forallTel)

/-- **A structure, as its declaration gives it**: the type `name : ∀ signature, Sort sort`, with parameters and then
indices, and its only constructor `ctor : ∀ telescope, result`, whose arguments are the parameters and then the
fields. The type may be declared at a definition that stands for `∀ signature, Sort sort` (`declared`). -/
structure StructureDecl where
  /-- The name of the type. -/
  name : Name
  /-- The number of universe parameters of the type. -/
  levels : ℕ
  /-- The number of parameters. -/
  params : ℕ
  /-- The number of indices. -/
  indices : ℕ
  /-- The types of the parameters and of the indices. -/
  signature : List Expr
  /-- The sort of the type. -/
  sort : VLevel
  /-- Whether a field mentions the type itself. -/
  recursive : Bool
  /-- The name of the constructor. -/
  ctor : Name
  /-- The number of universe parameters of the constructor. -/
  ctorLevels : ℕ
  /-- The number of fields. -/
  fields : ℕ
  /-- The types of the constructor's arguments: the parameters, then the fields. -/
  telescope : List Expr
  /-- The type that the constructor builds an element of. -/
  result : Expr
  /-- The declared type of `name`. Unless something else is said, it is written as `∀ signature, Sort sort`. -/
  declared : Expr := forallTel signature (.sort sort)

namespace StructureDecl

variable (S : StructureDecl)

/-- The type of the constructor. -/
def ctorType : Expr := forallTel S.telescope S.result

/-- The environment `E` declares the structure: its type, its only constructor, as many types as there are arguments,
and closed types for both. The remaining entries of the two declarations are arbitrary. -/
structure DeclaredIn (E : Env) : Prop where
  type : ∃ nested all reflexive isUnsafe, E.lookup S.name = some (.inductInfo S.name S.levels S.declared S.params
    S.indices nested all [S.ctor] S.recursive reflexive isUnsafe)
  ctor : ∃ isUnsafe, E.lookup S.ctor = some (.ctorInfo S.ctor S.ctorLevels S.ctorType S.name 0 S.params S.fields
    isUnsafe)
  telescope_length : S.telescope.length = S.params + S.fields
  type_closed : S.declared.ClosedN 0
  closed : S.ctorType.ClosedN 0

/-- **The declared type stands for `∀ signature, Sort sort`**, with one type for each parameter and index: it is written
like this, or it is not written as a product over a sort. In the second case the two have to be equal, which is a
premise where the type of a field is derived. -/
def Stands : Prop := S.declared.ArityForm S.levels (S.params + S.indices) S.signature S.sort

theorem stands_of_written (written : S.declared = forallTel S.signature (.sort S.sort))
    (length : S.signature.length = S.params + S.indices) : S.Stands := by
  rw [Stands, written]
  exact .literal length

/-- The type applied to arguments, at the levels `ls`. -/
def app (ls : List VLevel) (args : List Expr) : Expr := (Expr.const S.name ls).appN args

/-- The constructor applied to arguments, at the levels `ls`. -/
def make (ls : List VLevel) (args : List Expr) : Expr := (Expr.const S.ctor ls).appN args

/-- **The declared type of the constructor's next argument** after the arguments `before`, with these put in for the
variables of the telescope. -/
def argType (ls : List VLevel) (before : List Expr) : Expr :=
  ((S.telescope.getD before.length (.sort .zero)).instL ls).substArgs before

/-- The projections `e.0, …, e.(i-1)`. -/
def projections (e : Expr) (i : ℕ) : List Expr := (List.range i).map fun k => .proj S.name k e

/-- **The type of field `i` of `e`**: its declared type, with the parameters and the projections of `e` to the fields
before it put in. -/
def fieldType (ls : List VLevel) (params : List Expr) (e : Expr) (i : ℕ) : Expr :=
  S.argType ls (params ++ S.projections e i)

/-- The fields before field `i` that a later field, or the result, mentions. -/
def mentionedBefore (i : ℕ) : List ℕ :=
  (List.range i).filter fun k => (forallTel (S.telescope.drop (S.params + k + 1)) S.result).hasLooseBVar 0

/-! ## The walk of the specification reaches these types -/

variable {S} {ls : List VLevel} {params args : List Expr} {e : Expr} {i k : ℕ}

theorem length_projections : (S.projections e i).length = i := by
  rw [projections, List.length_map, List.length_range]

theorem argType_eq (small : k ≤ args.length) : S.argType ls (args.take k) = domainAt ls S.telescope args k := by
  rw [argType, domainAt, List.length_take, Nat.min_eq_left small]

theorem take_projections (small : k ≤ i) : (S.projections e i).take k = S.projections e k := by
  rw [projections, projections, ← List.map_take, List.take_range, Nat.min_eq_left small]

theorem fieldType_eq (length : params.length = S.params) (small : k ≤ i) :
    S.fieldType ls params e k = domainAt ls S.telescope (params ++ S.projections e i) (S.params + k) := by
  rw [← argType_eq (by rw [List.length_append, length_projections]; omega), fieldType, ← length, List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, take_projections small]

theorem mem_mentionedBefore : k ∈ S.mentionedBefore i ↔
    k < i ∧ (forallTel (S.telescope.drop (S.params + k + 1)) S.result).hasLooseBVar 0 = true := by
  rw [mentionedBefore, List.mem_filter, List.mem_range]

/-! ## Renaming -/

/-- In a closed product each type of the telescope is closed over the variables before it. -/
theorem closedN_getD : ∀ {Δ : List Expr} {B : Expr} {n : ℕ}, (forallTel Δ B).ClosedN n →
    ∀ k < Δ.length, (Δ.getD k (.sort .zero)).ClosedN (n + k)
  | [], _, _, _, _, inside => absurd inside (Nat.not_lt_zero _)
  | _ :: _, _, _, closed, 0, _ => closed.1
  | A :: Δ, B, n, closed, k + 1, inside => by
    rw [List.getD_cons_succ, show n + (k + 1) = n + 1 + k by omega]
    exact closedN_getD closed.2 k (by simpa using inside)

theorem rename_app (f : ℕ → ℕ) (ls : List VLevel) (args : List Expr) :
    renameExpr f (S.app ls args) = S.app ls (args.map (renameExpr f)) := renameExpr_appN f _ args

theorem rename_make (f : ℕ → ℕ) (ls : List VLevel) (args : List Expr) :
    renameExpr f (S.make ls args) = S.make ls (args.map (renameExpr f)) := renameExpr_appN f _ args

theorem rename_projections (f : ℕ → ℕ) (e : Expr) (i : ℕ) :
    (S.projections e i).map (renameExpr f) = S.projections (renameExpr f e) i := by
  rw [projections, projections, List.map_map]
  rfl

theorem rename_argType (f : ℕ → ℕ) (closed : S.ctorType.ClosedN 0) (inside : args.length < S.telescope.length) :
    renameExpr f (S.argType ls args) = S.argType ls (args.map (renameExpr f)) := by
  rw [argType, argType, List.length_map, renameExpr_substArgs_closed]
  exact (Nat.zero_add args.length ▸ closedN_getD closed _ inside).instL ls

theorem rename_fieldType (f : ℕ → ℕ) {E : Env} (declared : S.DeclaredIn E) (length : params.length = S.params)
    (small : k < S.fields) : renameExpr f (S.fieldType ls params e k) =
      S.fieldType ls (params.map (renameExpr f)) (renameExpr f e) k := by
  rw [fieldType, fieldType, rename_argType f declared.closed, List.map_append, rename_projections]
  rw [List.length_append, length_projections, declared.telescope_length]
  omega

end StructureDecl

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
