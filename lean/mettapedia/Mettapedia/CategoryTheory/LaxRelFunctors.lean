module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Logic.Relation

/-!
# Lax functors into relations

A lax functor from a category into relations gives a type of elements for
each object and a relation for each arrow. Identities relate every element
to itself. Two related steps give a related pair along the composite arrow.
An identity may relate an element to other elements, and the composite arrow
may relate a pair that no intermediate element connects.

The category of elements has at most one arrow over each arrow of the base,
so its projection is faithful. An element related along `a` is cocartesian
exactly when its arrow in the category of elements is strongly cocartesian
for this projection.

The composite arrow relates exactly the relational composite when every
pair related along `a ≫ b` passes through an intermediate element. Two
sufficient conditions concern the elements themselves. Either every element
has a cocartesian related element along `a`, or the relations are total and
the composite relation is univalent. When all relations are total and
univalent, the lax functor is a functor into types.

When elements have endpoints that move along related pairs, a total relation
preserves the transitions that some element witnesses. Preserving transitions
is weaker than relating each particular element.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory

open _root_.CategoryTheory

universe w v u

/-- A lax functor into relations. -/
structure LaxRelFunctor (C : Type u) [Category.{v} C] where
  obj : C → Type w
  rel : ∀ {c d : C}, (c ⟶ d) → obj c → obj d → Prop
  rel_id : ∀ (c : C) (x : obj c), rel (𝟙 c) x x
  rel_comp : ∀ {c d e : C} (a : c ⟶ d) (b : d ⟶ e) {x : obj c} {y : obj d} {z : obj e},
    rel a x y → rel b y z → rel (a ≫ b) x z

namespace LaxRelFunctor

variable {C : Type u} [Category.{v} C] (R : LaxRelFunctor.{w} C)

/-- The relational composite is always contained in the relation of the composite. -/
theorem comp_le {c d e : C} (a : c ⟶ d) (b : d ⟶ e) (x : R.obj c) (z : R.obj e)
    (h : Relation.Comp (R.rel a) (R.rel b) x z) : R.rel (a ≫ b) x z := by
  obtain ⟨y, l, r⟩ := h
  exact R.rel_comp a b l r

/-- Every pair related along the composite passes through an intermediate element. -/
def Exact {c d e : C} (a : c ⟶ d) (b : d ⟶ e) : Prop :=
  ∀ (x : R.obj c) (z : R.obj e), R.rel (a ≫ b) x z → ∃ y, R.rel a x y ∧ R.rel b y z

theorem exact_iff {c d e : C} (a : c ⟶ d) (b : d ⟶ e) :
    R.Exact a b ↔ R.rel (a ≫ b) = Relation.Comp (R.rel a) (R.rel b) := by
  constructor
  · intro h
    funext x z
    exact propext ⟨h x z, R.comp_le a b x z⟩
  · intro h x z r
    rw [h] at r
    exact r

/-- Everything related to `x` along a composite `a ≫ b` is related to `y` along `b`. -/
def Cocartesian {c d : C} (a : c ⟶ d) (x : R.obj c) (y : R.obj d) : Prop :=
  ∀ {e : C} (b : d ⟶ e) (z : R.obj e), R.rel (a ≫ b) x z → R.rel b y z

/-- A related cocartesian element determines all relations along composites. -/
theorem Cocartesian.rel_iff {c d e : C} {a : c ⟶ d} {x : R.obj c} {y : R.obj d}
    (hy : R.rel a x y) (cart : R.Cocartesian a x y) (b : d ⟶ e) (z : R.obj e) :
    R.rel (a ≫ b) x z ↔ R.rel b y z :=
  ⟨cart b z, R.rel_comp a b hy⟩

theorem exact_of_cocartesian {c d e : C} (a : c ⟶ d) (b : d ⟶ e)
    (h : ∀ x : R.obj c, ∃ y, R.rel a x y ∧ R.Cocartesian a x y) : R.Exact a b := by
  intro x z r
  obtain ⟨y, hy, cart⟩ := h x
  exact ⟨y, hy, cart b z r⟩

theorem cocartesian_id (c : C) (x : R.obj c) : R.Cocartesian (𝟙 c) x x := by
  intro e b z r
  rwa [Category.id_comp] at r

theorem Cocartesian.comp {c d e : C} {a : c ⟶ d} {b : d ⟶ e} {x : R.obj c} {y : R.obj d}
    {z : R.obj e} (first : R.Cocartesian a x y) (second : R.Cocartesian b y z) :
    R.Cocartesian (a ≫ b) x z := by
  intro e' t w r
  rw [Category.assoc] at r
  exact second t w (first (b ≫ t) w r)

/-- Every element has a related element. -/
def Total {c d : C} (a : c ⟶ d) : Prop := ∀ x : R.obj c, ∃ y, R.rel a x y

/-- Each element has at most one related element. -/
def Univalent {c d : C} (a : c ⟶ d) : Prop :=
  ∀ (x : R.obj c) (y y' : R.obj d), R.rel a x y → R.rel a x y' → y = y'

/-- A total relation contained in a univalent relation equals it. -/
theorem exact_of_total {c d e : C} {a : c ⟶ d} {b : d ⟶ e} (ha : R.Total a) (hb : R.Total b)
    (hab : R.Univalent (a ≫ b)) : R.Exact a b := by
  intro x z r
  obtain ⟨y, hy⟩ := ha x
  obtain ⟨z', hz⟩ := hb y
  obtain rfl := hab x z z' r (R.rel_comp a b hy hz)
  exact ⟨y, hy, hz⟩

/-- The identity relates only equal elements. -/
def Normal (c : C) : Prop := ∀ x y : R.obj c, R.rel (𝟙 c) x y → x = y

/-! ## Total univalent relations form a functor into types -/

section Functional

variable (h : ∀ {c d : C} (a : c ⟶ d) (x : R.obj c), ∃! y, R.rel a x y)

/-- The function determined by total univalent relations. -/
noncomputable def image {c d : C} (a : c ⟶ d) (x : R.obj c) : R.obj d :=
  (h a x).exists.choose

include h in
theorem rel_image {c d : C} (a : c ⟶ d) (x : R.obj c) : R.rel a x (R.image h a x) :=
  (h a x).exists.choose_spec

include h in
theorem rel_iff_image {c d : C} (a : c ⟶ d) (x : R.obj c) (y : R.obj d) :
    R.rel a x y ↔ R.image h a x = y :=
  ⟨fun r => (h a x).unique (R.rel_image h a x) r, fun e => e ▸ R.rel_image h a x⟩

/-- Total univalent relations are the graphs of a functor into types. -/
noncomputable def toFunctor : C ⥤ Type w where
  obj := R.obj
  map a := TypeCat.ofHom (R.image h a)
  map_id c := by
    ext x
    exact (R.rel_iff_image h (𝟙 c) x x).mp (R.rel_id c x)
  map_comp a b := by
    ext x
    exact (R.rel_iff_image h (a ≫ b) x _).mp
      (R.rel_comp a b (R.rel_image h a x) (R.rel_image h b _))

include h in
theorem rel_iff_toFunctor {c d : C} (a : c ⟶ d) (x : R.obj c) (y : R.obj d) :
    R.rel a x y ↔ (R.toFunctor h).map a x = y :=
  R.rel_iff_image h a x y

include h in
/-- Total univalent relations compose exactly. -/
theorem exact_of_functional {c d e : C} (a : c ⟶ d) (b : d ⟶ e) : R.Exact a b :=
  R.exact_of_total (fun x => (h a x).exists) (fun y => (h b y).exists)
    (fun x _ _ l r => (h (a ≫ b) x).unique l r)

end Functional

/-! ## Graphs and products -/

/-- The graph of a functor into types. -/
abbrev graph (E : C ⥤ Type w) : LaxRelFunctor.{w} C where
  obj := E.obj
  rel a x y := E.map a x = y
  rel_id c x := by simp
  rel_comp := by
    intro c d e a b x y z l r
    rw [Functor.map_comp, types_comp_apply, l, r]

theorem graph_rel (E : C ⥤ Type w) {c d : C} (a : c ⟶ d) (x : E.obj c) (y : E.obj d) :
    (graph E).rel a x y ↔ E.map a x = y := Iff.rfl

theorem graph_functional (E : C ⥤ Type w) {c d : C} (a : c ⟶ d) (x : (graph E).obj c) :
    ∃! y, (graph E).rel a x y :=
  ⟨E.map a x, rfl, fun _ e => e.symm⟩

theorem graph_normal (E : C ⥤ Type w) (c : C) : (graph E).Normal c := by
  intro x y e
  have e' : E.map (𝟙 c) x = y := e
  rw [E.map_id] at e'
  exact e'

/-- Two lax functors side by side. Relations are taken componentwise. -/
def prod (S : LaxRelFunctor.{w} C) : LaxRelFunctor.{w} C where
  obj c := R.obj c × S.obj c
  rel a x y := R.rel a x.1 y.1 ∧ S.rel a x.2 y.2
  rel_id c x := ⟨R.rel_id c x.1, S.rel_id c x.2⟩
  rel_comp := by
    intro c d e a b x y z l r
    exact ⟨R.rel_comp a b l.1 r.1, S.rel_comp a b l.2 r.2⟩

theorem prod_exact (S : LaxRelFunctor.{w} C) {c d e : C} {a : c ⟶ d} {b : d ⟶ e}
    (hR : R.Exact a b) (hS : S.Exact a b) : (R.prod S).Exact a b := by
  intro x z r
  obtain ⟨y, l, l'⟩ := hR x.1 z.1 r.1
  obtain ⟨y', s, s'⟩ := hS x.2 z.2 r.2
  exact ⟨(y, y'), ⟨l, s⟩, ⟨l', s'⟩⟩

/-- A product is exact on pairs exactly when both components factor. -/
theorem prod_exact_iff (S : LaxRelFunctor.{w} C) {c d e : C} (a : c ⟶ d) (b : d ⟶ e)
    (x : (R.prod S).obj c) (z : (R.prod S).obj e) :
    (∃ y, (R.prod S).rel a x y ∧ (R.prod S).rel b y z) ↔
      (∃ y, R.rel a x.1 y ∧ R.rel b y z.1) ∧ (∃ y, S.rel a x.2 y ∧ S.rel b y z.2) := by
  constructor
  · rintro ⟨y, l, r⟩
    exact ⟨⟨y.1, l.1, r.1⟩, ⟨y.2, l.2, r.2⟩⟩
  · rintro ⟨⟨y, l, r⟩, ⟨y', l', r'⟩⟩
    exact ⟨(y, y'), ⟨l, l'⟩, ⟨r, r'⟩⟩

/-- Restriction along a functor. -/
def comap {D : Type*} [Category D] (F : D ⥤ C) : LaxRelFunctor.{w} D where
  obj d := R.obj (F.obj d)
  rel a := R.rel (F.map a)
  rel_id d x := by simpa using R.rel_id (F.obj d) x
  rel_comp := by
    intro c d e a b x y z l r
    simpa using R.rel_comp (F.map a) (F.map b) l r

/-! ## Transitions against particular proofs -/

section Endpoints

variable {B : C ⥤ Type w} (boundary : ∀ c, R.obj c → B.obj c)

/-- The endpoints of an element move along the arrow that relates it. -/
def Natural : Prop :=
  ∀ {c d : C} (a : c ⟶ d) (x : R.obj c) (y : R.obj d), R.rel a x y →
    boundary d y = B.map a (boundary c x)

/-- Some element has the given endpoints: the transition holds, whichever proof witnesses it. -/
def Witnessed (c : C) (b : B.obj c) : Prop := ∃ x, boundary c x = b

/-- **A lift of every particular proof preserves transitions.** -/
theorem witnessed_map (hn : R.Natural boundary) {c d : C} (a : c ⟶ d) (total : R.Total a)
    {b : B.obj c} (h : R.Witnessed boundary c b) : R.Witnessed boundary d (B.map a b) := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, hy⟩ := total x
  exact ⟨y, hn a x y hy⟩

end Endpoints

/-! ## The category of elements -/

/-- An element at an object. -/
@[ext] structure Elem where
  base : C
  elem : R.obj base

instance elemCategory : Category.{v} (Elem R) where
  Hom x y := {a : x.base ⟶ y.base // R.rel a x.elem y.elem}
  id x := ⟨𝟙 x.base, R.rel_id x.base x.elem⟩
  comp f g := ⟨f.1 ≫ g.1, R.rel_comp f.1 g.1 f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The projection of an element to its object. -/
@[simps]
def proj : Elem R ⥤ C where
  obj x := x.base
  map f := f.1

theorem proj_faithful : (proj R).Faithful :=
  ⟨fun {_ _} _ _ h => Subtype.ext h⟩

/-- The arrow of the category of elements over a related pair. -/
def arrow {c d : C} (a : c ⟶ d) {x : R.obj c} {y : R.obj d} (h : R.rel a x y) :
    (⟨c, x⟩ : Elem R) ⟶ ⟨d, y⟩ := ⟨a, h⟩

theorem isHomLift_iff {X Y : Elem R} (a : X.base ⟶ Y.base) (φ : X ⟶ Y) :
    (proj R).IsHomLift a φ ↔ φ.1 = a := by
  constructor
  · intro h
    exact (@_root_.CategoryTheory.IsHomLift.eq_of_isHomLift C (Elem R) _ _ (proj R) X Y a φ h).symm
  · intro h
    have e : (proj R).map φ = a := h
    subst e
    exact _root_.CategoryTheory.Functor.IsHomLift.map φ

/-- A related element is cocartesian exactly when its arrow is strongly cocartesian for the
projection of the category of elements. -/
theorem cocartesian_iff_isStronglyCocartesian {c d : C} (a : c ⟶ d) {x : R.obj c} {y : R.obj d}
    (h : R.rel a x y) :
    R.Cocartesian a x y ↔ (proj R).IsStronglyCocartesian a (R.arrow a h) := by
  constructor
  · intro cart
    exact
      { toIsHomLift := (R.isHomLift_iff a (R.arrow a h)).mpr rfl
        universal_property' := by
          intro b' g φ' lift
          have shape : φ'.1 = a ≫ g := (R.isHomLift_iff (a ≫ g) φ').mp lift
          have r : R.rel (a ≫ g) x b'.elem := shape ▸ φ'.2
          let χ : (⟨d, y⟩ : Elem R) ⟶ b' := ⟨g, cart g b'.elem r⟩
          refine ⟨χ, ⟨(R.isHomLift_iff (X := ⟨d, y⟩) (Y := b') g χ).mpr rfl,
            Subtype.ext shape.symm⟩, ?_⟩
          rintro χ' ⟨liftχ, -⟩
          exact Subtype.ext ((R.isHomLift_iff (X := ⟨d, y⟩) (Y := b') g χ').mp liftχ) }
  · intro strong e b z r
    let φ' : (⟨c, x⟩ : Elem R) ⟶ ⟨e, z⟩ := ⟨a ≫ b, r⟩
    have lift : (proj R).IsHomLift (a ≫ b) φ' :=
      (R.isHomLift_iff (X := ⟨c, x⟩) (Y := ⟨e, z⟩) (a ≫ b) φ').mpr rfl
    obtain ⟨χ, ⟨liftχ, -⟩, -⟩ :=
      _root_.CategoryTheory.Functor.IsStronglyCocartesian.universal_property (proj R) a
        (R.arrow a h) (b' := ⟨e, z⟩) b (a ≫ b) rfl φ'
    have : χ.1 = b := (R.isHomLift_iff (X := ⟨d, y⟩) (Y := ⟨e, z⟩) b χ).mp liftχ
    exact this ▸ χ.2

end LaxRelFunctor

end Mettapedia.CategoryTheory
