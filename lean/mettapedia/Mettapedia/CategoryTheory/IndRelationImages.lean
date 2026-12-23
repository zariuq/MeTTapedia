module

public import Mettapedia.CategoryTheory.IndLaxRelComparisons

/-!
# Sets of alternatives along an ind-morphism

A relation on stage elements can transport a *set* without choosing
a preferred successor. Distinct elements can be different proofs of
one statement. The construction uses direct images of the entire
set, including the empty set. It need not preserve a count of the
routes by which one proof was reached.

Normalization and exact composition are necessary already on
singletons. Under these two laws the direct images form a functor.
Its filtered extension handles partial and branching transitions.
Equality asks for one later stage at which the whole sets agree.
No presentation of individual elements is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.LaxRelFunctor

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe u v

variable {C : Type u} [Category.{v} C]
variable (R : LaxRelFunctor.{v} C) {c d e : C}

/-- The two reverse inclusions needed for strict relational transport. -/
structure Strict : Prop where
  normal : ∀ c, R.Normal c
  factor : ∀ {c d e : C} (a : c ⟶ d) (b : d ⟶ e), R.Exact a b

def direct (a : c ⟶ d) (s : Set (R.obj c)) : Set (R.obj d) :=
  {y | ∃ x ∈ s, R.rel a x y}

@[simp] theorem mem_direct_singleton (a : c ⟶ d) (x : R.obj c) (y : R.obj d) :
    y ∈ R.direct a {x} ↔ R.rel a x y := by
  simp [direct]

@[simp] theorem direct_empty (a : c ⟶ d) : R.direct a ∅ = ∅ := by
  ext
  simp [direct]

theorem direct_union (a : c ⟶ d) (s t : Set (R.obj c)) :
    R.direct a (s ∪ t) = R.direct a s ∪ R.direct a t := by
  ext y
  constructor
  · rintro ⟨x,h|h,r⟩
    · exact Or.inl ⟨x,h,r⟩
    · exact Or.inr ⟨x,h,r⟩
  · rintro (⟨x,h,r⟩|⟨x,h,r⟩)
    · exact ⟨x,Or.inl h,r⟩
    · exact ⟨x,Or.inr h,r⟩

theorem normal_iff_direct (c : C) :
    R.Normal c ↔ ∀ x : R.obj c, R.direct (𝟙 c) {x} = {x} := by
  constructor
  · intro h x
    ext y
    rw [mem_direct_singleton, Set.mem_singleton_iff]
    exact ⟨fun r => (h x y r).symm, fun eq => eq ▸ R.rel_id c x⟩
  · intro h x y r
    have mem := (R.mem_direct_singleton _ x y).mpr r
    rw [h, Set.mem_singleton_iff] at mem
    exact mem.symm

theorem exact_iff_direct (a : c ⟶ d) (b : d ⟶ e) :
    R.Exact a b ↔ ∀ x : R.obj c, R.direct (a ≫ b) {x} = R.direct b (R.direct a {x}) := by
  constructor
  · intro h x
    ext z
    rw [mem_direct_singleton]
    constructor
    · intro r
      obtain ⟨y,l,m⟩ := h x z r
      exact ⟨y,(R.mem_direct_singleton _ _ _).mpr l,m⟩
    · rintro ⟨y,l,m⟩
      exact R.rel_comp a b ((R.mem_direct_singleton _ _ _).mp l) m
  · intro h x z r
    have mem := (R.mem_direct_singleton _ x z).mpr r
    rw [h] at mem
    obtain ⟨y,l,m⟩ := mem
    exact ⟨y,(R.mem_direct_singleton _ _ _).mp l,m⟩

namespace Strict

variable {R : LaxRelFunctor.{v} C} (H : R.Strict)

include H in
theorem direct_id (s : Set (R.obj c)) : R.direct (𝟙 c) s = s := by
  ext y
  constructor
  · rintro ⟨x,h,r⟩
    exact H.normal c x y r ▸ h
  · exact fun h => ⟨y,h,R.rel_id c y⟩

include H in
theorem direct_comp (a : c ⟶ d) (b : d ⟶ e) (s : Set (R.obj c)) :
    R.direct (a ≫ b) s = R.direct b (R.direct a s) := by
  ext z
  constructor
  · rintro ⟨x,h,r⟩
    obtain ⟨y,l,m⟩ := H.factor a b x z r
    exact ⟨y,⟨x,h,l⟩,m⟩
  · rintro ⟨_,⟨x,h,l⟩,m⟩
    exact ⟨x,h,R.rel_comp _ _ l m⟩

def sets : C ⥤ Type v where
  obj c := Set (R.obj c)
  map a := TypeCat.ofHom (R.direct a)
  map_id _ := ConcreteCategory.hom_ext _ _ fun s => H.direct_id s
  map_comp a b := ConcreteCategory.hom_ext _ _ fun s => H.direct_comp a b s

variable {X Y Z : IndDiagram C}

noncomputable section

/-- Alternatives supported at a stage, up to simultaneous later comparison. -/
abbrev Outcomes (X : IndDiagram C) := colimit (X.F ⋙ H.sets)

def pack (X : IndDiagram C) (i : X.I) (s : Set (R.obj (X.F.obj i))) : H.Outcomes X :=
  colimit.ι (X.F ⋙ H.sets) i s

theorem pack_step {i j : X.I} (a : i ⟶ j) (s : Set (R.obj (X.F.obj i))) :
    H.pack X j (R.direct (X.F.map a) s) = H.pack X i s :=
  ConcreteCategory.congr_hom (colimit.w (X.F ⋙ H.sets) a) s

theorem exists_pack (p : H.Outcomes X) : ∃ i s, H.pack X i s = p :=
  Types.jointly_surjective' p

theorem pack_eq {i j : X.I} (s : Set (R.obj (X.F.obj i))) (t : Set (R.obj (X.F.obj j))) :
    H.pack X i s = H.pack X j t ↔
      ∃ (k : X.I) (a : i ⟶ k) (b : j ⟶ k), R.direct (X.F.map a) s = R.direct (X.F.map b) t :=
  Types.FilteredColimit.colimit_eq_iff (X.F ⋙ H.sets)

theorem pack_eq_at {i : X.I} (s t : Set (R.obj (X.F.obj i))) :
    H.pack X i s = H.pack X i t ↔
      ∃ (k : X.I) (a : i ⟶ k), R.direct (X.F.map a) s = R.direct (X.F.map a) t :=
  Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit (X.F ⋙ H.sets)) s t

/-- An empty class means simultaneous disappearance, even for an infinite set. -/
theorem pack_empty {i : X.I} (s : Set (R.obj (X.F.obj i))) :
    H.pack X i s = H.pack X i ∅ ↔
      ∃ (k : X.I) (a : i ⟶ k), ∀ x ∈ s, ∀ y, ¬ R.rel (X.F.map a) x y := by
  rw [H.pack_eq_at]
  constructor
  · rintro ⟨k,a,eq⟩
    rw [direct_empty] at eq
    refine ⟨k,a,fun x hx y hit => ?_⟩
    have h : y ∈ R.direct (X.F.map a) s := ⟨x,hx,hit⟩
    rw [eq] at h
    exact h
  · rintro ⟨k,a,h⟩
    refine ⟨k,a,?_⟩
    rw [direct_empty, Set.eq_empty_iff_forall_notMem]
    rintro y ⟨x,hx,hit⟩
    exact h x hx y hit

def send (f : X.value ⟶ Y.value) : H.Outcomes X → H.Outcomes Y :=
  IndDiagram.descend H.sets (IndDiagram.canonical _ X) (IndDiagram.canonical _ Y) f

theorem send_pack {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (s : Set (R.obj (X.F.obj i))) :
    H.send f (H.pack X i s) = H.pack Y j (R.direct a s) :=
  ConcreteCategory.congr_hom (IndDiagram.ι_descend H.sets
    (IndDiagram.canonical _ X) (IndDiagram.canonical _ Y) ha) s

theorem send_id (p : H.Outcomes X) : H.send (𝟙 X.value) p = p :=
  ConcreteCategory.congr_hom (IndDiagram.descend_id H.sets (IndDiagram.canonical _ X)) p

theorem send_comp (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) (p : H.Outcomes X) :
    H.send (f ≫ g) p = H.send g (H.send f p) :=
  ConcreteCategory.congr_hom (IndDiagram.descend_comp H.sets (IndDiagram.canonical _ X)
    (IndDiagram.canonical _ Y) (IndDiagram.canonical _ Z) f g) p

theorem cofinal {J : Type v} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] (j : J) (s : Set (R.obj (X.F.obj (p.obj j)))) :
    H.send (X.reindexIso p).hom (H.pack (X.reindex p) j s) = H.pack X (p.obj j) s := by
  rw [H.send_pack (X.reindex_rep p j), H.direct_id]

end

end Strict
end Mettapedia.CategoryTheory.LaxRelFunctor
