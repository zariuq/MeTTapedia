module

public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Set.Function

/-!
# Strict substitution and substitution followed by representative choice

Fix objectwise representatives for part of a presheaf image. Two
different wide subcategories are determined: arrows that already
preserve the chosen forms, and arrows that merely stay in the image.
On the latter the semantic action forces a unique repaired action on
the representatives. No decision procedure for finding one is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.RepresentativeSubstitution

open _root_.CategoryTheory Opposite

universe u v w

variable {C : Type u} [Category.{v} C] {X : Cᵒᵖ ⥤ Type w} {Y : Cᵒᵖ ⥤ Type w}

def preserves (X : Cᵒᵖ ⥤ Type w) (A : ∀ c : C, Set (X.obj (op c))) :
    MorphismProperty C :=
  fun i j f => Set.MapsTo (X.map f.op) (A j) (A i)

instance (A : ∀ c : C, Set (X.obj (op c))) : (preserves X A).IsMultiplicative where
  id_mem c := by
    intro x h
    simpa using h
  comp_mem f g hf hg := by
    intro x h
    simpa using hf (hg h)

structure Chart (q : X ⟶ Y) where
  chosen : ∀ c : C, Set (X.obj (op c))
  faithful : ∀ c, Set.InjOn (q.app (op c)) (chosen c)

namespace Chart

variable {q : X ⟶ Y} (a : Chart q) {i j k : C}

def image (j : C) : Set (Y.obj (op j)) := q.app (op j) '' a.chosen j

abbrev Strict := preserves X a.chosen
abbrev Allowed := preserves Y a.image

abbrev Raw (j : C) := {x // x ∈ a.chosen j}
abbrev Point (j : C) := {y // y ∈ a.image j}

def project (j : C) (x : a.Raw j) : a.Point j :=
  ⟨q.app (op j) x.val,x.val,x.property,rfl⟩

theorem faithful_on (j : C) : Function.Injective (a.project j) := by
  intro x y h
  exact Subtype.ext (a.faithful j x.property y.property (congrArg Subtype.val h))

theorem covered (j : C) : Function.Surjective (a.project j) := by
  rintro ⟨_,x,h,rfl⟩
  exact ⟨⟨x,h⟩,rfl⟩

noncomputable def equivalence (j : C) : a.Raw j ≃ a.Point j :=
  Equiv.ofBijective _ ⟨a.faithful_on j,a.covered j⟩

theorem strict_allowed {f : i ⟶ j} (h : a.Strict f) : a.Allowed f := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨X.map f.op x,h hx,NatTrans.naturality_apply q f.op x⟩

def move (f : i ⟶ j) (valid : a.Allowed f) (y : a.Point j) : a.Point i :=
  ⟨Y.map f.op y.val,valid y.property⟩

noncomputable def repair (f : i ⟶ j) (valid : a.Allowed f) (x : a.Raw j) : a.Raw i :=
  (a.equivalence i).symm (a.move f valid (a.project j x))

theorem project_repair (f : i ⟶ j) (valid : a.Allowed f) (x : a.Raw j) :
    a.project i (a.repair f valid x) = a.move f valid (a.project j x) :=
  (a.equivalence i).apply_symm_apply _

theorem correct (f : i ⟶ j) (valid : a.Allowed f) (x : a.Raw j) :
    q.app (op i) (a.repair f valid x).val = q.app (op i) (X.map f.op x.val) :=
  by
    rw [NatTrans.naturality_apply]
    exact congrArg Subtype.val (a.project_repair f valid x)

theorem allowed_iff (f : i ⟶ j) :
    a.Allowed f ↔ ∃! k : a.Raw j → a.Raw i,
      ∀ x, q.app (op i) (k x).val = q.app (op i) (X.map f.op x.val) := by
  constructor
  · intro h
    refine ⟨a.repair f h,a.correct f h,?_⟩
    intro k ok
    funext x
    exact Subtype.ext (a.faithful i (k x).property (a.repair f h x).property
      ((ok x).trans (a.correct f h x).symm))
  · rintro ⟨k,ok,_⟩ _ ⟨x,h,rfl⟩
    exact ⟨_,(k ⟨x,h⟩).property,(ok ⟨x,h⟩).trans (NatTrans.naturality_apply q f.op x)⟩

theorem strict_iff (f : i ⟶ j) (valid : a.Allowed f) :
    a.Strict f ↔ ∀ x : a.Raw j, (a.repair f valid x).val = X.map f.op x.val := by
  constructor
  · intro h x
    exact a.faithful i (a.repair f valid x).property (h x.property) (a.correct f valid x)
  · intro h x hx
    exact h ⟨x,hx⟩ ▸ (a.repair f valid ⟨x,hx⟩).property

theorem repair_id (x : a.Raw i) :
    a.repair (𝟙 i) (a.Allowed.id_mem _) x = x := by
  apply a.faithful_on i
  rw [project_repair]
  apply Subtype.ext
  exact Y.map_id_apply _ (a.project i x).val

theorem repair_comp (f : i ⟶ j) (g : j ⟶ k) (p : a.Allowed f) (r : a.Allowed g)
    (x : a.Raw k) :
    a.repair (f ≫ g) (a.Allowed.comp_mem _ _ p r) x =
      a.repair f p (a.repair g r x) := by
  apply a.faithful_on i
  rw [project_repair,project_repair,project_repair]
  apply Subtype.ext
  exact Y.map_comp_apply g.op f.op (a.project k x).val

noncomputable def repaired :
    (WideSubcategory a.Allowed)ᵒᵖ ⥤ Type w where
  obj c := a.Raw c.unop.obj
  map f := TypeCat.ofHom (a.repair f.unop.hom f.unop.property)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    exact fun x => a.repair_id x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact fun x => a.repair_comp g.unop.hom f.unop.hom _ _ x

def semantic :
    (WideSubcategory a.Allowed)ᵒᵖ ⥤ Type w where
  obj c := a.Point c.unop.obj
  map f := TypeCat.ofHom (a.move f.unop.hom f.unop.property)
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Y.map_id_apply (op c.unop.obj) x.val
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Y.map_comp_apply f.unop.hom.op g.unop.hom.op x.val

noncomputable def iso : a.repaired ≅ a.semantic :=
  NatIso.ofComponents (fun i => (a.equivalence i.unop.obj).toIso) (by
    intro x y f
    apply ConcreteCategory.hom_ext
    intro z
    exact a.project_repair f.unop.hom f.unop.property z)

end Chart

end Mettapedia.CategoryTheory.RepresentativeSubstitution
