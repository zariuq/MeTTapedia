module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedComparisons

/-!
# Effective comparisons for ind-morphisms

The input lists a finite number of pairs of maps into receiving
stages. Equality may require further interpretation. At a finite rank
we check a cone, the requested paths between parallel arrows and
equality of the resulting maps in the base category.

On an infinite source the identity test for ind-morphisms has the
quantifiers “for every source stage, some trial succeeds”. The bound
can depend on the stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Presentation

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe u v

variable {J : Type u} [SmallCategory J] [DecidableEq J] (P : Presentation J)
  {C : Type v} [Category.{u} C] (F : J ⥤ C)
  (free : P.Free) (certs : P.Supported) (h : P.Respects F)

section Finite

variable (origins : List J) (ne : origins ≠ []) (edges : List Nat)
  (good : P.Inside origins.toFinset edges)
  {m : Nat} (requests : Fin m → Pair F origins.toFinset)
  (equality : ∀ i k, DecidableEq ((requests i).domain ⟶ F.obj k))

/-- The receiving category only needs decidable equality on the hom sets
actually used. No decision procedure on the colimit is required. -/
def compare : Nat → Bool :=
  P.search origins ne edges fun k r _ =>
    (List.finRange m).all fun i =>
      letI := equality i k
      let p := requests i
      decide (p.first ≫ F.map (r _ p.left.property) = p.second ≫ F.map (r _ p.right.property))

include good in
theorem compare_iff :
    (∃ n, P.compare F origins ne edges requests equality n = true) ↔
      ∀ i, (requests i).agrees free certs h := by
  unfold compare
  rw [P.search_iff, and_iff_right good, P.comparisons free certs good F h requests]
  refine exists_congr fun k => exists_congr fun _ => exists_congr fun r =>
    and_congr_right (fun _ => ?_)
  simp [Pair.matchesAt]

end Finite

section Pairwise

variable {a : C} {i j : J} (f : a ⟶ F.obj i) (g : a ⟶ F.obj j)
  (equal : ∀ k, DecidableEq (a ⟶ F.obj k))

def request : Pair F [i,j].toFinset :=
  ⟨a,⟨i,by simp⟩,⟨j,by simp⟩,f,g⟩

def same : Nat → Bool :=
  P.compare F [i,j] (by simp) [] (fun _ : Fin 1 => request F f g) (fun _ => equal)

theorem same_iff :
    let Y := P.diagram free certs F h
    (∃ n, P.same F f g equal n = true) ↔
      Ind.yoneda.map f ≫ Y.ι (P.project.obj i) = Ind.yoneda.map g ≫ Y.ι (P.project.obj j) := by
  intro Y
  unfold same
  have good : P.Inside [i,j].toFinset [] := by intro n hn; contradiction
  refine (P.compare_iff F free certs h [i,j] (by simp) [] good
    (fun _ : Fin 1 => request F f g) (fun _ => equal)).trans ?_
  exact ⟨fun h => h 0,fun h _ => h⟩

end Pairwise

section Morphisms

variable (X : IndDiagram C)
  (left right : X.I → J)
  (a : ∀ i, X.F.obj i ⟶ F.obj (left i)) (b : ∀ i, X.F.obj i ⟶ F.obj (right i))
  (check : ∀ i k, DecidableEq (X.F.obj i ⟶ F.obj k))

/-- Eventual agreement of the chosen representatives tests equality of
the actual ind-morphisms, with their own indexing categories. -/
theorem equal_maps {f g : X.value ⟶ (P.diagram free certs F h).value}
    (first : ∀ i, Represents f i (P.project.obj (left i)) (a i))
    (second : ∀ i, Represents g i (P.project.obj (right i)) (b i)) :
    f = g ↔ ∀ i, ∃ n, P.same F (a i) (b i) (check i) n = true := by
  suffices (∀ i, X.ι i ≫ f = X.ι i ≫ g) ↔ ∀ i, ∃ n, P.same F (a i) (b i) (check i) n = true from
    Iff.trans ⟨fun eq i => congrArg (X.ι i ≫ ·) eq,IndDiagram.hom_ext⟩ this
  refine forall_congr' fun i => ?_
  exact (iff_of_eq (congrArg₂ Eq (first i).symm (second i).symm)).trans
    (P.same_iff F free certs h (a i) (b i) (check i)).symm

/-- A family determines an ind-morphism exactly when all its squares
eventually commute. This statement does not require the two index shapes
to be the same, nor an object assignment functor between them. -/
theorem unique_map :
    (∃! f : X.value ⟶ (P.diagram free certs F h).value,
      ∀ i, Represents f i (P.project.obj (left i)) (a i)) ↔
    ∀ i j (e : i ⟶ j), ∃ n, P.same F (X.F.map e ≫ a j) (a i) (check i) n = true := by
  let Y := P.diagram free certs F h
  constructor
  · rintro ⟨f,rep,_⟩ i j e
    apply (P.same_iff F free certs h _ _ _).mpr
    exact ((rep j).pre e).trans (rep i).symm
  · intro test
    let family : IndDiagram.Family X Y :=
      { stage := fun i => P.project.obj (left i)
        leg := a
        commutes := by
          intro i j e
          exact (Y.eq_iff _ _).mp ((P.same_iff F free certs h _ _ _).mp (test i j e)) }
    exact ⟨family.hom,family.rep,fun _ rep => ((family.hom_eq_iff _).mpr rep).symm⟩

end Morphisms

#print axioms compare_iff
#print axioms equal_maps
#print axioms unique_map

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Presentation
