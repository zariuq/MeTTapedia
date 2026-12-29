module

public import Mettapedia.Languages.Lean.Spec.ConstructorEvidence

/-!
# Forming constructors from the inferred field universes

A recursive field can be a function. Its bound variables have to
form a telescope in the context of earlier fields, even if a
conversion was the last step in the formation of its type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ConstructorFormation

open Lean4Lean (VLevel)
open Expr
open Revision hiding canonical
open ConstructorTelescopes
open FamilyAssignment (headers Source)
open ConstructorEvidence (Row Fields External Literal)

variable {t : Theory} {d : InductDecl} {k j : Nat} {Γ : List Expr}
    {fs : List Field} {us : List VLevel} {c : Constructor}

/-- Type formers introduce no new bodies and no new equations.
No assumption on visibility of projections in the new context is needed. -/
theorem products (src : Source t d) : RevisionProducts.Signature (headers t d) .safe := by
  constructor
  · intro name ci v seen allowed body U ls good size
    rw [FamilyAssignment.view] at seen
    rcases Env.lookup_foldl_extend seen with ⟨mem,_⟩ | prior
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      cases body
    · exact (src.current.products.definition prior allowed body good size).grow src.growth
  · rintro df ⟨o,h,_⟩ allowed U ls good size
    have old : t.equations df := ⟨o,h,src.current.active h⟩
    obtain ⟨lhs,rhs⟩ := src.current.products.equation old allowed good size
    exact ⟨lhs.grow src.growth,rhs.grow src.growth⟩

theorem diagonal {J : Block.Judgment} {U : Nat} {xs : List Expr}
    (h : J.TelWF U Γ xs) : J.TelDefEq U Γ xs xs := by
  induction xs generalizing Γ with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1, ih h.2⟩

/-- Both presentations of a field have the recursive presentation's
syntax. Its universe is supplied separately by the field derivation. -/
def Direct (d : InductDecl) (k : Nat) (fs : List Field) :=
  fs.map Field.type = domains d k fs ∧ fs.map Field.dom = domains d k fs

/-- The extra checking required for indexed recursive occurrences.
There is one obligation for each application to an index telescope. -/
def FieldArgs (t : Theory) (d : InductDecl) (k : Nat) (Γ : List Expr) (f : Field) :=
  match f.kind with
  | .nonrecursive => True
  | .recursive xs i is => (familyJ t .safe).ArgsWF d.uvars (xs.reverse ++ Γ) is
      (liftTel (k + xs.length) 0 (d.indicesOf i))

def Arguments (t : Theory) (d : InductDecl) : Nat → List Expr → List Field → Prop
  | _,_,[] => True
  | k,Γ,f::fs => FieldArgs t d k Γ f ∧ Arguments t d (k+1) (f.type :: Γ) fs

theorem field (src : Source t d) {f : Field}
    (pos : k = Γ.length - d.nparams)
    (level : f.level.WF d.uvars)
    (ty : (familyJ (headers t d) .safe).HasType d.uvars Γ (canonical d k f) (.sort f.level))
    (bounded : d.resultLevel ≈ VLevel.zero ∨ f.level ≤ d.resultLevel)
    (clear : External d f)
    (exactType : f.type = canonical d k f)
    (exactDomain : f.dom = canonical d k f)
    (indices : FieldArgs (headers t d) d k Γ f) :
    Block.FieldWF (familyJ (headers t d) .safe) d Γ f := by
  refine ⟨level,by rw [exactType,exactDomain]; exact ty,bounded,?_⟩
  unfold External at clear
  unfold FieldArgs at indices
  cases shape : f.kind with
  | nonrecursive =>
    rw [shape] at clear
    rw [canonical,shape] at ty
    exact ⟨f.type,ty,clear⟩
  | recursive xs i is =>
    rw [shape] at clear indices
    rw [canonical,shape] at ty
    have ps := (RevisionProducts.telescope src.closed (products src)
      (terms := Γ) (ds := xs) (B := d.typeApp i (k + xs.length) is) ty).1
    rw [← pos]
    refine ⟨clear.1,ps,indices,clear.2.1,clear.2.2,?_⟩
    rw [exactType,canonical,shape]
    exact ty


theorem fields (src : Source t d) (size : Γ.length = d.nparams + k)
    (formed : Fields (headers t d) d k Γ fs us)
    (spelled : Direct d k fs) (recorded : fs.map Field.level = us)
    (indices : Arguments (headers t d) d k Γ fs) :
    Block.FieldsWF (familyJ (headers t d) .safe) d Γ fs := by
  induction formed with
  | empty => trivial
  | @next k Γ f fs u us wf ty bound clear tail ih =>
    obtain ⟨thisType,tailType⟩ := List.cons.inj spelled.1
    obtain ⟨thisDomain,tailDomain⟩ := List.cons.inj spelled.2
    obtain ⟨rfl,same⟩ := List.cons.inj recorded
    rw [Arguments] at indices
    refine ⟨field src (by omega) wf ty bound clear thisType thisDomain indices.1,?_⟩
    rw [thisType] at indices ⊢
    exact ih (by simp only [List.length_cons]; omega) ⟨tailType,tailDomain⟩ same indices.2

structure Pattern (d : InductDecl) (c : Constructor) : Prop where
  parameters : c.params = d.params
  direct : Direct d 0 c.fields

structure Indices (t : Theory) (d : InductDecl) (j : Nat) (c : Constructor) : Prop where
  inside : Arguments t d 0 d.params.reverse c.fields
  result : (familyJ t .safe).ArgsWF d.uvars
    ((c.fields.map Field.type).reverse ++ d.params.reverse) c.ret
    (liftTel c.fields.length 0 (d.indicesOf j))

theorem constructorWF (src : Source t d)
    (row : Row (headers t d) d j c (c.fields.map Field.level))
    (shape : Pattern d c)
    (indices : Indices (headers t d) d j c) :
    Block.CtorWF (familyJ (headers t d) .safe) d j c := by
  refine ⟨fields src (by rw [List.length_reverse,Nat.add_zero]; rfl) row.fields shape.direct rfl
    indices.inside,indices.result,row.clean,?_⟩
  have inside := row.position
  rw [← src.ordinary] at inside
  rw [d.containerOf_of_lt_norig inside]
  refine ⟨?_,row.written src ⟨shape.parameters,shape.direct.2⟩⟩
  rw [shape.parameters]
  exact diagonal (ConstructorEvidence.transport (d := d) src.growth src.members.1)


/-- No family has indices and no recursive occurrence supplies any.
Parameter binders, field dependencies and higher-order arguments
to recursive fields are unrestricted. -/
structure Unindexed (d : InductDecl) : Prop where
  families : ∀ ty ∈ d.types, ty.indices = []
  constructors : ∀ p ∈ d.ctors, p.2.ret = []
  recursive : ∀ p ∈ d.ctors, ∀ f ∈ p.2.fields, ∀ xs i is, f.kind = .recursive xs i is → is = []

theorem Unindexed.indices (no : Unindexed d) (i : Nat) : d.indicesOf i = [] := by
  unfold InductDecl.indicesOf
  cases h : d.types[i]? with
  | none => rfl
  | some ty => exact no.families _ (List.mem_of_getElem? h)

theorem Unindexed.arguments (no : Unindexed d) (t : Theory) (k : Nat) (Γ : List Expr)
    (none : ∀ f ∈ fs, ∀ xs i is, f.kind = .recursive xs i is → is = []) :
    Arguments t d k Γ fs := by
  induction fs generalizing k Γ with
  | nil => trivial
  | cons f fs ih =>
    refine ⟨?_,ih _ _ (fun x mem => none x (List.mem_cons_of_mem _ mem))⟩
    unfold FieldArgs
    cases h : f.kind with
    | nonrecursive => trivial
    | recursive xs i is =>
      simp only [no.indices i,none _ List.mem_cons_self _ _ _ h,liftTel_nil]
      trivial

theorem Unindexed.row (no : Unindexed d) (t : Theory) (atCtor : (j,c) ∈ d.ctors) :
    Indices t d j c := by
  refine ⟨no.arguments t 0 _ (no.recursive _ atCtor),?_⟩
  have empty : c.ret = [] := no.constructors _ atCtor
  rw [empty,no.indices]
  trivial

theorem block (src : Source t d) (nonempty : 0 < d.norig)
    (rows : ∀ p ∈ d.ctors, Row (headers t d) d p.1 p.2 (p.2.fields.map Field.level))
    (shape : ∀ p ∈ d.ctors, Pattern d p.2)
    (indexed : ∀ p ∈ d.ctors, Indices (headers t d) d p.1 p.2) (old : InductDecl → Prop) :
    Block.WF (familyJ t .safe) old (familyJ (headers t d) .safe) d ∧ Block.LaidOut old d :=
  PublicFormation.ordinary src.ordinary nonempty src.transparent src.members old
    (fun p h => constructorWF src (rows p h) (shape p h) (indexed p h))

end Mettapedia.Languages.Lean.Spec.ConstructorFormation
