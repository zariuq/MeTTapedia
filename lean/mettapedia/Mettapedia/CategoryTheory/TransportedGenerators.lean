module

public import Mettapedia.CategoryTheory.FiniteGenerators

/-!
# Finite generators after transport

The values separating maps out of a stage may live at a later stage.
They only have to separate the composites with the chosen route.
In particular a faithful functor with finite image on that route
suffices. Neither all objects nor all stages must be finite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.IndDiagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] (F : C ⥤ Type v) (X : IndDiagram C)

def TransportedGenerators :=
  ∀ i : X.I, ∃ (j : X.I) (a : i ⟶ j) (probes : Finset (F.obj (X.F.obj j))),
    ∀ (T : C) (f g : X.F.obj j ⟶ T),
      (∀ x ∈ probes, F.map f x = F.map g x) → X.F.map a ≫ f = X.F.map a ≫ g

theorem FiniteGenerators.transported (h : FiniteGenerators F) : TransportedGenerators F X := by
  classical
  intro i
  refine ⟨i,𝟙 _,(List.ofFn (h.element (X.F.obj i))).toFinset,fun _ f g same => ?_⟩
  have eq := h.separate f g fun p =>
    same _ (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨p,rfl⟩))
  exact congrArg (X.F.map (𝟙 i) ≫ ·) eq

theorem transported_of_finite_images [F.Faithful]
    (small : ∀ i, ∃ j, ∃ r : i ⟶ j, (Set.range (F.map (X.F.map r))).Finite) :
    TransportedGenerators F X := by
  intro i
  obtain ⟨j,r,finite⟩ := small i
  refine ⟨j,r,finite.toFinset,fun T f g same => F.map_injective ?_⟩
  rw [F.map_comp,F.map_comp]
  exact ConcreteCategory.hom_ext _ _
    (fun p => same _ (finite.mem_toFinset.mpr ⟨p,rfl⟩))

variable {F X} {Y : IndDiagram C}

theorem TransportedGenerators.detects (h : TransportedGenerators F X) :
    Function.Injective (descend F (canonical F X) (canonical F Y)) := by
  intro f g same
  apply hom_ext
  intro i
  obtain ⟨j,r,probes,separate⟩ := h i
  obtain ⟨k,a,first⟩ := exists_rep f j
  obtain ⟨l,b,last⟩ := exists_rep g j
  obtain ⟨t,u,v,agree⟩ := joinEqualities (Y.F ⋙ F) (j := k) (k := l)
    (fun x : probes => F.map a x.val) (fun x => F.map b x.val) (fun x => by
      have left := ConcreteCategory.congr_hom (ι_descend F (canonical F X) (canonical F Y) first)
        x.val
      have right := ConcreteCategory.congr_hom (ι_descend F (canonical F X) (canonical F Y) last)
        x.val
      rw [same] at left
      exact left.symm.trans right)
  have joined := separate (Y.F.obj t) (a ≫ Y.F.map u) (b ≫ Y.F.map v) (fun x m => by
    rw [F.map_comp,F.map_comp]
    exact agree ⟨x,m⟩)
  rw [← X.ι_naturality r,Category.assoc,Category.assoc (f := Ind.yoneda.map (X.F.map r)),
    ← first,← last,← Category.assoc,← Category.assoc (f := Ind.yoneda.map (X.F.map r)),
    ← Ind.yoneda.map_comp,← Ind.yoneda.map_comp,Y.eq_iff]
  exact ⟨t,u,v,by rw [Category.assoc,Category.assoc];exact joined⟩

#print axioms FiniteGenerators.transported
#print axioms transported_of_finite_images
#print axioms TransportedGenerators.detects

end Mettapedia.CategoryTheory.IndDiagram
