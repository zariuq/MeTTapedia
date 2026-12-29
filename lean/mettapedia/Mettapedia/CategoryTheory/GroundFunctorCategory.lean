module

public import Mathlib.CategoryTheory.Elements

/-!
# Adjoining values to a category acting on them

For a functor F to types, adjoin an origin with one arrow to each
interface X for each value of F at X. Composition with interface arrows
is exactly the action of F. The original interface category embeds fully
faithfully. A natural transformation transports values while retaining
the interface arrows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.GroundFunctor

open _root_.CategoryTheory

universe u v w

variable {C : Type u} [Category.{v} C]

inductive Object (F : C ⥤ Type w) where
  | origin
  | interface (x : C)

inductive Arrow (F : C ⥤ Type w) : Object F → Object F → Type (max u v w) where
  | identity : Arrow F .origin .origin
  | value {x : C} (a : F.obj x) : Arrow F .origin (.interface x)
  | context {x y : C} (f : x ⟶ y) : Arrow F (.interface x) (.interface y)

variable {F G : C ⥤ Type w}

namespace Arrow

def id : (x : Object F) → Arrow F x x
  | .origin => .identity
  | .interface x => .context (𝟙 x)

def comp : {x y z : Object F} → Arrow F x y → Arrow F y z → Arrow F x z
  | _, _, _, .identity, f => f
  | _, _, _, .value a, .context f => .value (F.map f a)
  | _, _, _, .context f, .context g => .context (f ≫ g)

theorem id_comp {x y : Object F} (f : Arrow F x y) : comp (id x) f = f := by
  cases f with
  | identity | value => rfl
  | context f => exact congrArg context (Category.id_comp f)

theorem comp_id {x y : Object F} (f : Arrow F x y) : comp f (id y) = f := by
  cases f with
  | identity => rfl
  | value a =>
    change value (F.map (𝟙 _) a) = _
    rw [F.map_id]
    rfl
  | context f => exact congrArg context (Category.comp_id f)

theorem assoc {x y z t : Object F} (f : Arrow F x y) (g : Arrow F y z)
    (h : Arrow F z t) : comp (comp f g) h = comp f (comp g h) := by
  cases f with
  | identity => rfl
  | value a =>
    cases g with
    | context g =>
      cases h with
      | context h =>
        change value (F.map h (F.map g a)) = value (F.map (g ≫ h) a)
        rw [F.map_comp]
        rfl
  | context f =>
    cases g with
    | context g =>
      cases h with
      | context h => exact congrArg context (Category.assoc f g h)

end Arrow

instance : Category.{max u v w} (Object F) where
  Hom := Arrow F
  id := Arrow.id
  comp := Arrow.comp
  id_comp := Arrow.id_comp
  comp_id := Arrow.comp_id
  assoc := Arrow.assoc

def embed (F : C ⥤ Type w) : C ⥤ Object F where
  obj := .interface
  map := .context
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (embed F).Faithful where
  map_injective h := Arrow.context.inj h

instance : (embed F).Full where
  map_surjective f := by
    change Arrow F (.interface _) (.interface _) at f
    cases f with
    | context g => exact ⟨g, rfl⟩

abbrev value {x : C} (a : F.obj x) : (Object.origin : Object F) ⟶ .interface x :=
  .value a

abbrev context (F : C ⥤ Type w) {x y : C} (f : x ⟶ y) :
    (Object.interface x : Object F) ⟶ .interface y := .context f

/-- An arrow starting at an interface necessarily ends at an interface. -/
theorem end_interface {x : C} {Y : Object F}
    (f : (Object.interface x : Object F) ⟶ Y) : ∃ y, Y = .interface y := by
  cases f with
  | context _ => exact ⟨_,rfl⟩

/-- If the interface has no proper retraction, the added origin
cannot introduce one. -/
theorem reflect_retraction {x : C}
    (rigid : ∀ {y : C} (f : x ⟶ y) (g : y ⟶ x), f ≫ g = 𝟙 x → g ≫ f = 𝟙 y)
    {Y : Object F} (f : Object.interface x ⟶ Y) (g : Y ⟶ Object.interface x)
    (h : f ≫ g = 𝟙 _) : g ≫ f = 𝟙 Y := by
  cases f with
  | context f =>
    cases g with
    | context g => exact congrArg Arrow.context (rigid f g (Arrow.context.inj h))

/-- The extension is functorial in the choice of values at each interface. -/
def map (α : F ⟶ G) : Object F ⥤ Object G where
  obj
    | .origin => .origin
    | .interface x => .interface x
  map
    | .identity => .identity
    | .value a => .value (α.app _ a)
    | .context f => .context f
  map_id x := by cases x <;> rfl
  map_comp f g := by
    cases f with
    | identity => rfl
    | context f => cases g; rfl
    | value a =>
      cases g with
      | context f => exact congrArg Arrow.value (α.naturality_apply f a)

end Mettapedia.CategoryTheory.GroundFunctor
