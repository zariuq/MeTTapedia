module

public import Mettapedia.GSLT.LanguageDef.ParametricSorts
public import Mettapedia.OSLF.Syntax.SignatureMorphism

/-!
# Binding signatures over families of sorts

A declaration binds its own sort parameters. Each occurrence of the declaration
chooses an assignment to them. Changing the ambient sort context acts on the
chosen arguments and on every binder in the signature. The resulting map of
binding signatures therefore carries terms, renamings, substitution and holes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Arity of a sort constructor, with `none` for undeclared heads. -/
abbrev Sorts := String → Option Nat

variable {H : Sorts} {U V W : Type}

/-- Well-formed sorts over a fixed set of declarations. -/
structure Ty (H : Sorts) (V : Type) where
  expr : SortExpr V
  valid : expr.formed H (fun _ => true)
  deriving DecidableEq

namespace Ty

/-- Construct an applied sort once the declaration has been checked at the head. -/
def con (name : String) (args : List (Ty H V)) (h : H name = some args.length) : Ty H V :=
  ⟨.con name (args.map Ty.expr), by
    simp [SortExpr.formed, h, List.all_eq_true, fun a : Ty H V => a.valid]⟩

def param (x : V) : Ty H V := ⟨.param x, by simp [SortExpr.formed]⟩

def arrow (a b : Ty H V) : Ty H V :=
  ⟨.arrow a.expr b.expr, by simp [SortExpr.formed, a.valid, b.valid]⟩

def multiBinder (a : Ty H V) : Ty H V := ⟨.multiBinder a.expr, by simpa only [SortExpr.formed] using a.valid⟩

def collection (k : CollType) (a : Ty H V) : Ty H V := ⟨.collection k a.expr, by simpa only [SortExpr.formed] using a.valid⟩

def subst (σ : V → Ty H W) (s : Ty H V) : Ty H W :=
  ⟨s.expr.subst (fun x => (σ x).expr),
    SortExpr.formed_subst _ (fun x _ => (σ x).valid) s.valid⟩

@[ext] theorem ext {s t : Ty H V} (h : s.expr = t.expr) : s = t := by
  cases s; cases t; congr

@[simp] theorem subst_id (s : Ty H V) : s.subst param = s :=
  ext (SortExpr.subst_param s.expr)

@[simp] theorem subst_param (σ : V → Ty H W) (x : V) :
    (param x).subst σ = σ x := by
  ext; simp [subst, param, SortExpr.subst]

@[simp] theorem subst_arrow (σ : V → Ty H W) (a b : Ty H V) :
    (arrow a b).subst σ = arrow (a.subst σ) (b.subst σ) := by
  ext; simp [subst, arrow, SortExpr.subst]

@[simp] theorem subst_multiBinder (σ : V → Ty H W) (a : Ty H V) :
    a.multiBinder.subst σ = (a.subst σ).multiBinder := by
  ext; simp [subst, multiBinder, SortExpr.subst]

@[simp] theorem subst_collection (σ : V → Ty H W) (k : CollType) (a : Ty H V) :
    (collection k a).subst σ = collection k (a.subst σ) := by
  ext; simp [subst, collection, SortExpr.subst]

theorem subst_comp (σ : V → Ty H W) (τ : W → Ty H U) (s : Ty H V) :
    (s.subst σ).subst τ = s.subst fun x => (σ x).subst τ :=
  ext (SortExpr.subst_comp _ _ _)

end Ty

/-- A telescope of binders at one field, from nearest to furthest. -/
structure Field (S : Type) where
  name : String
  binders : List (Option String × S)
  body : S
  deriving DecidableEq

namespace Field
variable {S T R : Type}

def map (f : S → T) (p : Field S) : Field T :=
  ⟨p.name, p.binders.map (Prod.map id f), f p.body⟩

def arity (p : Field S) : List S × S := (p.binders.map Prod.snd, p.body)

theorem arity_map (f : S → T) (p : Field S) :
    (p.map f).arity = mapArity f p.arity := by
  simp [map, arity, mapArity, Function.comp_def]

@[simp] theorem map_id (p : Field S) : p.map id = p := by
  cases p; simp [map]

theorem map_comp (f : S → T) (g : T → R) (p : Field S) :
    (p.map f).map g = p.map (g ∘ f) := by
  simp [map, Function.comp_def]

end Field

/-- A sort parameter is a member of its lexical scope. -/
abbrev Parameter (names : List String) := {x : String // x ∈ names}

/-- An operator or judgment binds fresh sort parameters at each use. -/
structure Scheme (H : Sorts) (F : Type → Type) where
  names : List String
  distinct : names.Nodup
  body : F (Ty H (Parameter names))

/-- Constructor and judgment families may be indexed by their source
positions, or by the admissible arities of a variadic declaration. -/
structure Schemes (H : Sorts) (F : Type → Type) where
  Site : Type
  entry : Site → Scheme H F

def Schemes.ofList {F : Type → Type} (decls : List (Scheme H F)) : Schemes H F :=
  ⟨Fin decls.length, decls.get⟩

/-- The choice of declaration and sort arguments at an occurrence. -/
structure Occurrence {H : Sorts} {F : Type → Type} (decls : Schemes H F) (V : Type) where
  index : decls.Site
  arguments : Parameter (decls.entry index).names → Ty H V

namespace Occurrence
variable {F : Type → Type} {ds : Schemes H F}

def subst (σ : V → Ty H W) (o : Occurrence ds V) : Occurrence ds W :=
  ⟨o.index, Ty.subst σ ∘ o.arguments⟩

@[simp] theorem subst_id (o : Occurrence ds V) : o.subst Ty.param = o := by
  cases o; simp [subst, Function.comp_def]

theorem subst_comp (σ : V → Ty H W) (τ : W → Ty H U) (o : Occurrence ds V) :
    (o.subst σ).subst τ = o.subst fun x => (σ x).subst τ := by
  simp [subst, Function.comp_def, Ty.subst_comp]

def fields (args : ∀ {S}, F S → List (Field S)) (o : Occurrence ds V) : List (Field (Ty H V)) :=
  (args (ds.entry o.index).body).map (Field.map (Ty.subst o.arguments))

theorem fields_subst (args : ∀ {S}, F S → List (Field S))
    (σ : V → Ty H W) (o : Occurrence ds V) :
    (o.subst σ).fields args = (o.fields args).map (Field.map (Ty.subst σ)) := by
  simp [fields, subst, Function.comp_def, Field.map_comp, List.map_map, Ty.subst_comp]

def arity (args : ∀ {S}, F S → List (Field S)) (o : Occurrence ds V) :
    List (List (Ty H V) × Ty H V) :=
  (o.fields args).map Field.arity

theorem arity_subst (args : ∀ {S}, F S → List (Field S))
    (σ : V → Ty H W) (o : Occurrence ds V) :
    (o.subst σ).arity args = mapArities (Ty.subst σ) (o.arity args) := by
  simp [arity, fields_subst, mapArities, Function.comp_def, Field.arity_map]

end Occurrence

/-- Authored constructors can return arbitrary sort instances. -/
structure Constructor (S : Type) where
  label : String
  fields : List (Field S)
  result : S
  syntaxPattern : List SyntaxItem := []
  deriving DecidableEq

namespace Constructor
variable {cs : Schemes H Constructor}

/-- In a context of `V` parameters each use has one chosen result sort. -/
def resultAt (o : Occurrence cs V) : Ty H V :=
  (cs.entry o.index).body.result.subst o.arguments

theorem result_subst (σ : V → Ty H W) (o : Occurrence cs V) :
    resultAt (o.subst σ) = (resultAt o).subst σ :=
  (Ty.subst_comp _ _ _).symm

/-- The structural operations and the occurrences of declared constructors.
The arity of a binder or of an explicit substitution is recorded directly
as a binding arity. -/
inductive Operator (cs : Schemes H Constructor) (V : Type) where
  | declared (o : Occurrence cs V)
  | lambda (a b : Ty H V)
  | multiLambda (a b : Ty H V) (count : Nat)
  | substitute (a b : Ty H V)
  | collection (k : CollType) (a : Ty H V) (count : Nat)

namespace Operator

def result : Operator cs V → Ty H V
  | .declared o => resultAt o
  | .lambda a b => .arrow a b
  | .multiLambda a b _ => .arrow a.multiBinder b
  | .substitute _ b => b
  | .collection k a _ => .collection k a

def arity : Operator cs V → List (List (Ty H V) × Ty H V)
  | .declared o => o.arity fields
  | .lambda a b => [([a], b)]
  | .multiLambda a b n => [(List.replicate n a, b)]
  | .substitute a b => [([a], b), ([], a)]
  | .collection _ a n => List.replicate n ([], a)

def change (σ : V → Ty H W) : Operator cs V → Operator cs W
  | .declared o => .declared (o.subst σ)
  | .lambda a b => .lambda (a.subst σ) (b.subst σ)
  | .multiLambda a b n => .multiLambda (a.subst σ) (b.subst σ) n
  | .substitute a b => .substitute (a.subst σ) (b.subst σ)
  | .collection k a n => .collection k (a.subst σ) n

theorem result_change (σ : V → Ty H W) (o : Operator cs V) :
    (o.change σ).result = o.result.subst σ := by
  cases o <;> simp [change, result, result_subst]

theorem arity_change (σ : V → Ty H W) (o : Operator cs V) :
    (o.change σ).arity = mapArities (Ty.subst σ) o.arity := by
  cases o with
  | declared o => exact Occurrence.arity_subst fields σ o
  | _ => simp [change, arity, mapArity, mapArities]

end Operator

/-- The object syntax of the authored constructors over `V` parameters. -/
abbrev signature (cs : Schemes H Constructor) (V : Type) : Signature where
  Srt := Ty H V
  Op t := {o : Operator cs V // o.result = t}
  arity op := op.val.arity

/-- Change of sort context as a strict morphism of binding signatures.
Every binder travels at its own position in its original field. -/
def change (cs : Schemes H Constructor) (σ : V → Ty H W) :
    SigMor (signature cs V) (signature cs W) where
  sortMap := Ty.subst σ
  opMap op := ⟨op.val.change σ, (op.val.result_change σ).trans (congrArg (Ty.subst σ) op.property)⟩
  carriesArity op := op.val.arity_change σ

end Constructor

/-- Inputs and outputs kept apart so a change of sort parameters preserves
the direction of every hypothesis. -/
structure Relation (S : Type) where
  label : String
  inputs : List (Field S)
  outputs : List (Field S)
  deriving DecidableEq

def Relation.fields {S} (r : Relation S) := r.inputs ++ r.outputs

end Mettapedia.GSLT.LanguageDef.Parametric
