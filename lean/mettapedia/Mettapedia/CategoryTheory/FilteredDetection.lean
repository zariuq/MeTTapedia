module

public import Mettapedia.CategoryTheory.CoconeInDiagram

/-!
# Detecting finitely many equalities at one stage

Each comparison can take place in a different functor of sets. The
given routes compare all chosen observations at one object exactly as
in their colimits, and continue to do so after any further arrow.
Existence of such a stage does not give a procedure deciding inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.IndDiagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v w

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {E : Type v} [Finite E] (D : E → J ⥤ Type u)

theorem detects_at (i : J) (x y : ∀ e, (D e).obj i) :
    ∃ k, ∃ p : i ⟶ k, ∀ e, ∀ l, ∀ g : k ⟶ l,
      colimit.ι (D e) i (x e) = colimit.ι (D e) i (y e) ↔
        (D e).map (p ≫ g) (x e) = (D e).map (p ≫ g) (y e) := by
  classical
  let Equal := {e // colimit.ι (D e) i (x e) = colimit.ι (D e) i (y e)}
  have seen (e : Equal) : ∃ k, ∃ a : i ⟶ k,
      (D e.val).map a (x e.val) = (D e.val).map a (y e.val) :=
    (Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit (D e.val)) _ _).mp e.property
  choose stage arrow agrees using seen
  obtain ⟨k,p,h,eq⟩ := IsFiltered.wideSpan arrow
  refine ⟨k,p,fun e l g => ⟨fun same => ?_,fun hit => ?_⟩⟩
  · rw [← eq ⟨e,same⟩,Functor.map_comp,Functor.map_comp]
    exact congrArg ((D e).map g) (congrArg ((D e).map (h ⟨e,same⟩)) (agrees ⟨e,same⟩))
  · exact (Types.FilteredColimit.colimit_eq_iff (D e)).mpr ⟨l,p ≫ g,p ≫ g,hit⟩

/-- Different witnesses at the same origin use the same leg.
The finite list of prescribed arrows can include parallel pairs. -/
theorem detects {S : Type w} [Fintype S] (s : S → J)
    (links : List (Σ i j : S, s i ⟶ s j)) (a b : E → S)
    (x : ∀ e, (D e).obj (s (a e))) (y : ∀ e, (D e).obj (s (b e))) :
    ∃ k, ∃ u : ∀ i, s i ⟶ k, (∀ d ∈ links, d.2.2 ≫ u d.2.1 = u d.1) ∧
      ∀ e, ∀ l, ∀ g : k ⟶ l,
        colimit.ι (D e) _ (x e) = colimit.ι (D e) _ (y e) ↔
          (D e).map (u (a e) ≫ g) (x e) = (D e).map (u (b e) ≫ g) (y e) := by
  obtain ⟨i,f,commute⟩ := routes_for_fragment s links
  obtain ⟨k,p,ok⟩ := detects_at D i (fun e => (D e).map (f (a e)) (x e))
    (fun e => (D e).map (f (b e)) (y e))
  refine ⟨k,fun j => f j ≫ p,?_,?_⟩
  · intro d inside
    exact (Category.assoc ..).symm.trans (congrArg (· ≫ p) (commute d inside))
  · intro e l g
    have left := ConcreteCategory.congr_hom (colimit.w (D e) (f (a e))) (x e)
    have right := ConcreteCategory.congr_hom (colimit.w (D e) (f (b e))) (y e)
    dsimp only
    rw [← left,← right,Category.assoc,Category.assoc,Functor.map_comp,Functor.map_comp (D e) (f (b e))]
    exact ok e l g

#print axioms detects

end Mettapedia.CategoryTheory.IndDiagram
