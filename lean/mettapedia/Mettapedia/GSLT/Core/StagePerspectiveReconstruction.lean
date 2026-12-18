module

public import Mettapedia.GSLT.Core.StagePerspectiveProfunctor

/-!
# Reconstructing transformations from stages and perspectives

A compatible rectangle of observations is more than one selected
family. It determines exactly one transformation between the two
ambient objects when stages generate the input and perspectives
reconstruct the output. The two diagrams need not index the same
objects. Observation faithfulness alone need not give existence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Ultrainfinite

open CategoryTheory CategoryTheory.Limits

universe u v s i

variable {C : Type u} [Category.{v} C]
  {J : Type s} [SmallCategory J]
  {I : Type i} [SmallCategory I]
  {F : J ⥤ C} {G : I ⥤ C}

/-- Compatibility under extending a source and restricting an observer. -/
@[ext] structure Observations (F : J ⥤ C) (G : I ⥤ C) where
  cell : ∀ j k, F.obj j ⟶ G.obj k
  extend : ∀ {j l} (f : j ⟶ l) (k), F.map f ≫ cell l k = cell j k
  restrict : ∀ j {k m} (g : k ⟶ m), cell j k ≫ G.map g = cell j m

namespace Observations

variable (src : Cocone F) (gen : IsColimit src) (view : PerspectiveCone G)

def read (f : src.pt ⟶ view.ambient) : Observations F G where
  cell j k := src.ι.app j ≫ f ≫ view.project k
  extend f k := by rw [← Category.assoc, src.w f]
  restrict j {_ _} g := by
    simp only [Category.assoc, PerspectiveCone.project, view.cone.w]

def column (o : Observations F G) (k : I) : Cocone F where
  pt := G.obj k
  ι := { app := fun j => o.cell j k
         naturality := fun _ _ f => by simpa using o.extend f k }

noncomputable def assembled (o : Observations F G) : Cone G where
  pt := src.pt
  π := {
    app := fun k => gen.desc (o.column k)
    naturality := by
      intro k m g
      apply gen.hom_ext
      intro j
      erw [Functor.const_obj_map, Category.id_comp, ← Category.assoc]
      exact (gen.fac (o.column m) j).trans
        ((o.restrict j g).symm.trans
          (congrArg (fun t : F.obj j ⟶ G.obj k => t ≫ G.map g)
            (gen.fac (o.column k) j)).symm) }

theorem entries (o : Observations F G) (j : J) (k : I) :
    src.ι.app j ≫ (assembled src gen o).π.app k = o.cell j k :=
  gen.fac (o.column k) j

noncomputable def realize (lim : IsLimit view.cone) (o : Observations F G) :
    src.pt ⟶ view.ambient :=
  lim.lift (assembled src gen o)

theorem read_realize (lim : IsLimit view.cone) (o : Observations F G) :
    read src view (realize src gen view lim o) = o := by
  ext j k
  change src.ι.app j ≫ lim.lift (assembled src gen o) ≫ view.cone.π.app k = o.cell j k
  exact (congrArg (fun t : src.pt ⟶ G.obj k => src.ι.app j ≫ t)
    (lim.fac (assembled src gen o) k)).trans (entries src gen o j k)

include gen in
theorem determines (lim : IsLimit view.cone) : Function.Injective (read src view) := by
  intro f g e
  apply gen.hom_ext
  intro j
  apply lim.hom_ext
  intro k
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun o => o.cell j k) e

noncomputable def equivalence (lim : IsLimit view.cone) :
    (src.pt ⟶ view.ambient) ≃ Observations F G where
  toFun := read src view
  invFun := realize src gen view lim
  left_inv f := determines src gen view lim (read_realize src gen view lim (read src view f))
  right_inv := read_realize src gen view lim

include gen in
/-- No stronger reconstruction principle is needed for uniqueness:
joint separation is enough on the generating stages. -/
theorem faithful (joint : ∀ j (f g : F.obj j ⟶ view.ambient),
    (∀ k, f ≫ view.project k = g ≫ view.project k) → f = g) :
    Function.Injective (read src view) := by
  intro f g e
  apply gen.hom_ext
  intro j
  apply joint
  intro k
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun o => o.cell j k) e

/-- Natural observations from the original stage-perspective
profunctor recover the chosen identification of the apex. -/
theorem unique_identification [IsFiltered J] [IsCofiltered I] (p : FilteredPresentationWithCone F G)
    (lim : p.perspectives.toPerspectiveCone.Reconstructs)
    (f : p.growth.cocone.pt ⟶ p.perspectives.toPerspectiveCone.ambient)
    (observed : ∀ j k, p.growth.cocone.ι.app j ≫ f ≫
      p.perspectives.toPerspectiveCone.project k = p.stageToShadow j k) :
    f = p.identifyApex.hom := by
  obtain ⟨lim⟩ := lim
  apply determines p.growth.cocone p.growth.isColimit p.perspectives.toPerspectiveCone lim
  exact Observations.ext (funext fun j => funext (observed j))

end Observations
end Mettapedia.GSLT.Ultrainfinite
