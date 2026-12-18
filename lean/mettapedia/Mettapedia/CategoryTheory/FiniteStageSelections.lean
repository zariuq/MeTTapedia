module

public import Mettapedia.CategoryTheory.FinitePowerset
public import Mathlib.CategoryTheory.Filtered.Grothendieck

/-!
# Finite selections in a filtered diagram

A selection consists of a stage and a finite set of its elements.
It can be transported along a stage map and enlarged afterwards.
The category of these pairs is filtered even when a stage map
identifies two elements. Each common pair of arrows downstairs
lifts to a common pair for any given selections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.FinitePowerset

open _root_.CategoryTheory

noncomputable section

universe u v

def directImage {A B : Type u} (f : A → B) : Finset A ⥤ Finset B where
  obj := map f
  map h := homOfLE (by
    intro x member
    obtain ⟨y,inside,rfl⟩ := (mem_map ..).mp member
    exact (mem_map ..).mpr ⟨y,leOfHom h inside,rfl⟩)

theorem image_ext {A B : Type u} {F G : Finset A ⥤ Finset B}
    (h : ∀ s, F.obj s = G.obj s) : F = G :=
  _root_.CategoryTheory.Functor.ext h (by intros;apply Subsingleton.elim)

def ordered : Type u ⥤ Cat.{u,u} where
  obj A := Cat.of (Finset A)
  map f := (directImage f.hom).toCatHom
  map_id A := Cat.Hom.ext
    (image_ext (F := directImage (id : A → A)) (G := 𝟭 _) map_identity)
  map_comp f g := Cat.Hom.ext
    (image_ext (F := directImage (g.hom ∘ f.hom)) (G := directImage f.hom ⋙ directImage g.hom)
      (fun s => (map_compose f.hom g.hom s).symm))

variable {J : Type v} [Category.{v} J] (P : J ⥤ Type u)

abbrev Selection := Grothendieck (P ⋙ ordered)

namespace Selection

instance filtered [IsFiltered J] : IsFiltered (Selection P) := by
  classical
  let _ : ∀ j, IsFiltered ((P ⋙ ordered).obj j) :=
    fun j => inferInstanceAs (IsFiltered (Finset (P.obj j)))
  exact inferInstanceAs (IsFiltered (Grothendieck (P ⋙ ordered)))

abbrev part (s : Selection P) : Finset (P.obj s.base) := s.fiber

variable {P}

theorem along {s t : Selection P} (r : s ⟶ t) :
    ∀ x ∈ part P s, P.map r.base x ∈ part P t := by
  have yes : map (P.map r.base) (part P s) ≤ part P t := leOfHom r.fiber
  exact fun x h => yes ((mem_map ..).mpr ⟨x,h,rfl⟩)

def route {s t : Selection P} (a : s.base ⟶ t.base)
    (moves : ∀ x ∈ part P s, P.map a x ∈ part P t) : s ⟶ t := by
  have le : map (P.map a) (part P s) ≤ part P t := by
    intro y member
    obtain ⟨x,inside,rfl⟩ := (mem_map ..).mp member
    exact moves x inside
  have arrow : map (P.map a) (part P s) ⟶ part P t := homOfLE le
  exact ⟨a,arrow⟩

theorem lift_pair {s t : Selection P} {k : J} (a : s.base ⟶ k) (b : t.base ⟶ k) :
    ∃ (xs : Finset (P.obj k))
      (u : s ⟶ (⟨k,xs⟩ : Selection P)) (v : t ⟶ (⟨k,xs⟩ : Selection P)),
        u.base = a ∧ v.base = b := by
  classical
  let xs := map (P.map a) (part P s) ∪ map (P.map b) (part P t)
  exact ⟨xs,route a (fun x mem => Finset.mem_union.mpr
      (.inl ((mem_map ..).mpr ⟨x,mem,rfl⟩))),
    route b (fun x mem => Finset.mem_union.mpr
      (.inr ((mem_map ..).mpr ⟨x,mem,rfl⟩))),rfl,rfl⟩

#print axioms ordered
#print axioms filtered
#print axioms lift_pair

end Selection
end
end Mettapedia.CategoryTheory.FinitePowerset
