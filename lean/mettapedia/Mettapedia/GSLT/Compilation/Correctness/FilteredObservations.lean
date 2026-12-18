module

public import Mettapedia.CategoryTheory.CoconeInDiagram
public import Mettapedia.GSLT.Core.IndOperational
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# A finite operational observation on named origins

An observation can be checked after moving every named origin to
one stage, including the origins that this observation does not
mention. Repeated occurrences of an origin share a single arrow.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FilteredObservations

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

open IndexedOperational (OperationalTheory)
open IndexedOperational.OperationalColimits (inject Test inject_along stage_relation_same_route_iff)

universe u v

variable {J : Type u} [SmallCategory J] (D : J ⥤ OperationalTheory.{u})
  {A : Type v} (origin : A → J)
  {a b : A} (x : (D.obj (origin a)).theory.Term)
  (y : (D.obj (origin b)).theory.Term) (t : Test)

def observed (j : J) (u : ∀ i, origin i ⟶ j) :=
  t.holds (D.obj j).theory ((D.map (u a)).mapTerm x) ((D.map (u b)).mapTerm y)

theorem later {j l : J} (u : ∀ i, origin i ⟶ j) (v : j ⟶ l)
    (yes : observed D origin x y t j u) :
    observed D origin x y t l (fun i => u i ≫ v) := by
  unfold observed
  rw [D.map_comp,D.map_comp]
  exact t.carry (D.map v) yes

theorem limit [IsFiltered J] [Finite A] :
    t.holds (IndexedOperational.OperationalColimits.theory D) (inject D _ x) (inject D _ y) ↔
      ∃ j u, observed D origin x y t j u := by
  let _ := Fintype.ofFinite A
  constructor
  · intro step
    obtain ⟨j,u,_⟩ := IndDiagram.routes_for_fragment origin []
    rw [inject_along D (u a),inject_along D (u b)] at step
    obtain ⟨l,r,yes⟩ := (stage_relation_same_route_iff D
      (fun i s t' => t.holds (D.obj i).theory s t')
      (fun {_ _} f {_ _} => t.carry (D.map f)) _ _).mp ((t.local_iff D).mp step)
    refine ⟨l,fun i => u i ≫ r,?_⟩
    unfold observed
    rw [D.map_comp,D.map_comp]
    exact yes
  · rintro ⟨j,u,yes⟩
    exact (t.local_iff D).mpr ⟨j,_,_,(inject_along D (u a) x).symm,
      (inject_along D (u b) y).symm,yes⟩


end Mettapedia.GSLT.Compilation.Correctness.FilteredObservations
