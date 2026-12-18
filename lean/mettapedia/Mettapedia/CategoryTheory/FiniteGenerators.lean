module

public import Mettapedia.CategoryTheory.IndExtension
public import Mettapedia.CategoryTheory.FilteredDetection

/-!
# Detecting maps of ind-objects on finite generating sets

Suppose a functor to sets has finitely many elements at each object
that distinguish all arrows out of that object. The set itself need
not be finite. Extending the functor to filtered colimits yields a
faithful functor on the ind-category.

Given two candidate arrows, the comparisons for the generators can
hold at different target objects. Filteredness supplies a single pair
of arrows along which they all hold.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.IndDiagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v w

variable {C : Type u} [Category.{v} C] {X Y : IndDiagram C}

/-- Two fixed routes suffice for every comparison in a finite family. -/
theorem joinEqualities {J : Type v} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ Type v) {j k : J} {P : Type w} [Finite P] (x : P → D.obj j) (y : P → D.obj k)
    (same : ∀ i, colimit.ι D j (x i) = colimit.ι D k (y i)) :
    ∃ l, ∃ p : j ⟶ l, ∃ q : k ⟶ l, ∀ i, D.map p (x i) = D.map q (y i) := by
  let stages : Bool → J := fun left => if left then j else k
  obtain ⟨l,u,_,holds⟩ := detects (fun _ : P => D) stages []
    (fun _ => true) (fun _ => false) x y
  refine ⟨l,u true,u false,fun i => ?_⟩
  have eq := (holds i l (𝟙 l)).mp (same i)
  simp only [Category.comp_id] at eq
  exact eq

structure FiniteGenerators (F : C ⥤ Type v) where
  size : C → ℕ
  element : ∀ A, Fin (size A) → F.obj A
  separate : ∀ {A B} (f g : A ⟶ B),
    (∀ i, F.map f (element A i) = F.map g (element A i)) → f = g

namespace FiniteGenerators

variable {F : C ⥤ Type v} (G : FiniteGenerators F)

theorem recognizes {A : C} {j k : Y.I} (a : A ⟶ Y.F.obj j) (b : A ⟶ Y.F.obj k) :
    Y.EventuallyEqual a b ↔
      ∀ i, colimit.ι (Y.F ⋙ F) j (F.map a (G.element A i)) =
        colimit.ι (Y.F ⋙ F) k (F.map b (G.element A i)) := by
  constructor
  · intro same i
    exact ConcreteCategory.congr_hom (same.map F (colimit.cocone _)) (G.element A i)
  · intro same
    obtain ⟨l,p,q,agree⟩ := joinEqualities (Y.F ⋙ F)
      (j := j) (k := k) (fun i => F.map a (G.element A i)) (fun i => F.map b (G.element A i)) same
    refine ⟨l,p,q,G.separate _ _ (fun i => ?_)⟩
    rw [Functor.map_comp,Functor.map_comp]
    exact agree i

theorem maps_iff (f g : X.value ⟶ Y.value) :
    f = g ↔ ∀ i p,
      descend F (canonical F X) (canonical F Y) f (colimit.ι (X.F ⋙ F) i (G.element _ p)) =
      descend F (canonical F X) (canonical F Y) g (colimit.ι (X.F ⋙ F) i (G.element _ p)) := by
  refine ⟨by rintro rfl;intros;rfl,fun equal => hom_ext fun i => ?_⟩
  obtain ⟨j,a,first⟩ := exists_rep f i
  obtain ⟨k,b,last⟩ := exists_rep g i
  rw [← first,← last,Y.eq_iff]
  apply (G.recognizes a b).mpr
  intro p
  have left := ConcreteCategory.congr_hom (ι_descend F (canonical F X) (canonical F Y) first)
    (G.element _ p)
  have right := ConcreteCategory.congr_hom (ι_descend F (canonical F X) (canonical F Y) last)
    (G.element _ p)
  exact left.symm.trans ((equal i p).trans right)

include G in
theorem faithful : (extend F (canonical F)).Faithful where
  map_injective {A B} f g eq := by
    have same := (G.maps_iff (X := ofInd A) (Y := ofInd B)
      ((presentationIso A).hom ≫ f ≫ (presentationIso B).inv)
      ((presentationIso A).hom ≫ g ≫ (presentationIso B).inv)).mpr
      (fun i p => ConcreteCategory.congr_hom eq (colimit.ι ((ofInd A).F ⋙ F) i (G.element _ p)))
    exact (cancel_mono (presentationIso B).inv).mp
      ((cancel_epi (presentationIso A).hom).mp (by simpa only [Category.assoc] using same))

#print axioms recognizes
#print axioms maps_iff
#print axioms faithful

end FiniteGenerators
end Mettapedia.CategoryTheory.IndDiagram
