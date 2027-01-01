module

public import Mettapedia.Languages.Lean.Spec.Versions.FamilyTerms

/-!
# Comparing a constructor with its recursive presentation

The type in a field binder, the type used by a minor premise and the
index telescope of a recursive field can differ in syntax. Use the
common field context to compare their entire products, even when the
later domains and return indices depend on earlier fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
open Lean4Lean Expr
open _root_.Lean (DefinitionSafety)

namespace ConstructorTelescopes

def canonical (d : InductDecl) (k : Nat) (f : Spec.Field) : Spec.Expr :=
  match f.kind with
  | .nonrecursive => f.type
  | .recursive xs i is => forallTel xs (d.typeApp i (k + xs.length) is)

def domains (d : InductDecl) : Nat → List Spec.Field → List Spec.Expr
  | _,[] => []
  | k,f :: fs => canonical d k f :: domains d (k+1) fs

theorem length (d : InductDecl) (k : Nat) (fs : List Spec.Field) :
    (domains d k fs).length = fs.length := by
  induction fs generalizing k with
  | nil => rfl
  | cons _ _ ih => rw [domains,List.length_cons,ih,List.length_cons]

theorem declared {d : InductDecl} {i : Nat} (ordinary : d.containerOf i = none) (c : Spec.Constructor) :
    d.ctorType i c = forallTel c.params
      (forallTel (c.fields.map (·.dom)) (d.typeApp i c.fields.length c.ret)) := by
  rw [InductDecl.ctorType,forallTel_append,InductDecl.typeApp,ordinary]

section Judgment
variable {t : Revision.Theory} {s : Lean.DefinitionSafety} {d : InductDecl} {Δ : List Spec.Expr}

/-- The domain chosen for a recursive argument has the same type as
the domain declared by the user, by an actual equality at this level. -/
theorem type_eq {marked : Bool} {f : Spec.Field} (wf : Block.FieldWF (familyJ t s) d Δ f marked) :
    familyJ t s d.uvars Δ f.type (canonical d (Δ.length - d.nparams) f) (.sort f.level) := by
  obtain ⟨_,declared,_,shape⟩ := wf
  cases h : f.kind with
  | nonrecursive =>
    rw [canonical,h]
    exact Derives.trans declared (Derives.symm declared)
  | recursive xs j is =>
    rw [h] at shape
    rw [canonical,h]
    exact shape.2.2.2.2.2

theorem domain_eq {marked : Bool} {f : Spec.Field} (wf : Block.FieldWF (familyJ t s) d Δ f marked) :
    familyJ t s d.uvars Δ f.dom (canonical d (Δ.length - d.nparams) f) (.sort f.level) :=
  Derives.trans (Derives.symm wf.2.1) (type_eq wf)

/-- Use the type of the earlier fields in both comparisons. Replacing
the context by any of the other telescopes would require conversion
of the context itself. -/
theorem domains_eq {marked : Bool} {fs : List Spec.Field} (wf : Block.FieldsWF (familyJ t s) d Δ fs marked)
    (ahead : d.nparams ≤ Δ.length) :
    Block.Judgment.TelDefEq (familyJ t s) d.uvars Δ
      (fs.map (·.dom)) (fs.map (·.type)) ∧
    Block.Judgment.TelDefEq (familyJ t s) d.uvars Δ
      (domains d (Δ.length - d.nparams) fs) (fs.map (·.type)) ∧
    Block.Judgment.TelWF (familyJ t s) d.uvars Δ (fs.map (·.type)) := by
  induction fs generalizing Δ with
  | nil => exact ⟨trivial,trivial,trivial⟩
  | cons f fs ih =>
    rw [Block.FieldsWF] at wf
    have more := ih wf.2 (by simp; omega)
    rw [List.length_cons,show Δ.length + 1 - d.nparams = Δ.length - d.nparams + 1 by omega] at more
    have given := wf.1.2.1
    rw [List.map_cons,List.map_cons,domains,Block.Judgment.TelDefEq,
      Block.Judgment.TelDefEq,Block.Judgment.TelWF]
    exact ⟨⟨⟨_,Derives.symm given⟩,more.1⟩,⟨⟨_,Derives.symm (type_eq wf.1)⟩,more.2.1⟩,
      ⟨⟨_,Derives.trans given (Derives.symm given)⟩,more.2.2⟩⟩

theorem constructor_domains {marked : Bool} {k : Nat} {c : Spec.Constructor} (wf : Block.CtorWF (familyJ t s) d k c marked) :
    Block.Judgment.TelDefEq (familyJ t s) d.uvars d.params.reverse
      (c.fields.map (·.dom)) (c.fields.map (·.type)) ∧
    Block.Judgment.TelDefEq (familyJ t s) d.uvars d.params.reverse
      (domains d 0 c.fields) (c.fields.map (·.type)) ∧
    Block.Judgment.TelWF (familyJ t s) d.uvars d.params.reverse (c.fields.map (·.type)) := by
  simpa only [List.length_reverse,InductDecl.nparams,Nat.sub_self] using
    domains_eq wf.1 (by simp [InductDecl.nparams])

end Judgment

variable {t : Theory} {s : DefinitionSafety} {U : Nat}
    {d : InductDecl} {Δ xs ys : List Expr} {P Q : Expr} {u : VLevel}

/-- Work in the context of the right-hand domains. At each step
reverse both judgments to build the product in precisely this context. -/
theorem abstract_compatible
    (same : Block.Judgment.TelDefEq (familyJ t s) U Δ xs ys)
    (final : familyJ t s U (ys.reverse ++ Δ) P Q (.sort u)) :
    ∃ v, familyJ t s U Δ (forallTel xs P) (forallTel ys Q) (.sort v) := by
  induction xs generalizing ys Δ with
  | nil =>
    cases ys with
    | nil => exact ⟨_,final⟩
    | cons => exact False.elim same
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim same
    | cons y ys =>
      rw [Block.Judgment.TelDefEq] at same
      obtain ⟨⟨w,domain⟩,rest⟩ := same
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at final
      obtain ⟨v,bodies⟩ := ih rest final
      exact ⟨.imax w v,Derives.symm (Derives.forallEDF (Derives.symm domain)
        (Derives.symm bodies))⟩

/-- Left and right use the same universe expression by construction,
without invoking external uniqueness of typing. -/
def bound (u : VLevel) (fs : List Field) : VLevel :=
  fs.foldr (fun f v => .imax f.level v) u

theorem fields {marked : Bool} {fs : List Field} (wf : Block.FieldsWF (familyJ t s) d Δ fs marked)
    (ahead : d.nparams ≤ Δ.length)
    (result : familyJ t s d.uvars ((fs.map Field.type).reverse ++ Δ) P P (.sort u)) :
    let common := forallTel (fs.map Field.type) P
    familyJ t s d.uvars Δ common (forallTel (fs.map Field.dom) P) (.sort (bound u fs)) ∧
    familyJ t s d.uvars Δ common (forallTel (domains d (Δ.length - d.nparams) fs) P)
      (.sort (bound u fs)) := by
  induction fs generalizing Δ with
  | nil => exact ⟨result,result⟩
  | cons f fs ih =>
    rw [Block.FieldsWF] at wf
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at result
    obtain ⟨left,right⟩ := ih wf.2 (by simp; omega) result
    rw [List.length_cons,show Δ.length + 1 - d.nparams = Δ.length - d.nparams + 1 by omega] at right
    exact ⟨Derives.forallEDF wf.1.2.1 left,Derives.forallEDF (type_eq wf.1) right⟩

/-- The type shown below the parameters by the higher-order
presentation, after restoring every local family by its meaning. -/
def displayed (d : InductDecl) (i : Nat) (c : Constructor) :=
  forallTel (domains d 0 c.fields) (d.typeApp i c.fields.length c.ret)

variable {r : Layout.Request} {i : Nat} {ty : InductiveType} {c : Constructor}

theorem comparison (stage : HeaderStage t r)
    (member : r.d.types[i]? = some ty) (here : c ∈ ty.ctors) :
    let result := r.d.typeApp i c.fields.length c.ret
    let level := Expr.sort (bound ty.level c.fields)
    let J := familyJ t r.safety r.d.uvars r.d.params.reverse
    J (forallTel (c.fields.map Field.dom) result) (displayed r.d i c) level ∧
    J (forallTel (c.fields.map Field.type) result) (displayed r.d i c) level := by
  have wf := stage.constructor (InductDecl.mem_ctors.mpr ⟨ty,member,here⟩)
  obtain ⟨left,right⟩ := fields wf.1 (by simp [InductDecl.nparams]) (stage.at_result member here)
  rw [List.length_reverse,show r.d.params.length - r.d.nparams = 0 from Nat.sub_self _] at right
  exact ⟨Derives.trans (Derives.symm left) right,right⟩

/-- Public constructor signatures include their own parameter binders. -/
theorem public_type (stage : HeaderStage t r)
    (member : r.d.types[i]? = some ty) (here : c ∈ ty.ctors) (ordinary : r.d.containerOf i = none) :
    ∃ v, Derives t r.d.uvars r.safety [] (r.d.ctorType i c)
      (forallTel r.d.params (displayed r.d i c)) (.sort v) := by
  have wf := (stage.constructor (InductDecl.mem_ctors.mpr ⟨ty,member,here⟩)).2.2.2
  rw [ordinary] at wf
  rw [declared ordinary]
  have final := (comparison stage member here).1
  exact abstract_compatible wf.1 (by rw [List.append_nil]; exact final)

/-- Auxiliary constructors refer to an earlier container, never to
a new constant with the container's name. -/
theorem auxiliary_type (stage : HeaderStage t r)
    (member : r.d.types[i]? = some ty) (here : c ∈ ty.ctors)
    {C : Container} (auxiliary : r.d.containerOf i = some C) :
    familyJ t r.safety r.d.uvars r.d.params.reverse (r.d.ctorApp i c 0 [])
      (r.d.ctorApp i c 0 []) (displayed r.d i c) := by
  have wf := (stage.constructor (InductDecl.mem_ctors.mpr ⟨ty,member,here⟩)).2.2.2
  rw [auxiliary] at wf
  exact Derives.defeqDF (comparison stage member here).2 wf

end ConstructorTelescopes
end Mettapedia.Languages.Lean.Spec.Revision
