module

public import Mettapedia.GSLT.Compilation.Correctness.FilteredObservations
public import Mettapedia.GSLT.Compilation.Correctness.FilteredSequents

/-!
# Common support for comparisons, sequents and observations

An element of a finite support denotes a stage. It can supply many
terms, assumptions, conclusions and interpretations. In a witness
they all have to travel along the same arrow. Extra arrows of the
indexing diagram, including parallel pairs, can be required to commute
with the selected routes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational (OperationalTheory)
open IndexedOperational.OperationalColimits (Test)

universe u v w z

namespace Mixed

variable {C : Type v} [Category.{u} C] {S : Type w} (F : S → C)

abbrev Fact (D : C ⥤ InferenceTheory.{u}) := Σ i : S, (D.obj (F i)).Judgment
abbrev State (O : C ⥤ OperationalTheory.{u}) := Σ i : S, (O.obj (F i)).theory.Term

inductive Query (D : C ⥤ InferenceTheory.{u}) (O : C ⥤ OperationalTheory.{u}) where
  | compare (Z : C) (i j : S) (f : Z ⟶ F i) (g : Z ⟶ F j)
  | prove (hs : List (Fact F D)) (x : Fact F D)
  | observe (t : Test) (x y : State F O)

variable {F} {D : C ⥤ InferenceTheory.{u}} {O : C ⥤ OperationalTheory.{u}}

def moveFact {Z : C} (u : ∀ i, F i ⟶ Z) (j : Fact F D) := (D.map (u j.1)).map j.2

def moveState {Z : C} (u : ∀ i, F i ⟶ Z) (x : State F O) := (O.map (u x.1)).mapTerm x.2

def localAt {Z : C} (u : ∀ i, F i ⟶ Z) : Query F D O → Prop
  | .compare _ i j f g => f ≫ u i = g ≫ u j
  | .prove hs x => (D.obj Z).Derives (· ∈ hs.map (moveFact (D := D) u)) (moveFact u x)
  | .observe t x y => t.holds (O.obj Z).theory (moveState u x) (moveState u y)

variable (X : IndDiagram C) (s : S → X.I)

abbrev origin := X.F.obj ∘ s

noncomputable def fact (j : Fact (origin X s) D) :=
  InferenceTheory.inject (X.F ⋙ D) (s j.1) j.2

abbrev state (x : State (origin X s) O) :=
  IndexedOperational.OperationalColimits.inject (X.F ⋙ O) (s x.1) x.2

def holds : Query (origin X s) D O → Prop
  | .compare _ i j f g => Ind.yoneda.map f ≫ X.ι (s i) = Ind.yoneda.map g ≫ X.ι (s j)
  | .prove hs x => (InferenceTheory.ambient (X.F ⋙ D)).Derives
      (· ∈ hs.map (fact (D := D) X s)) (fact X s x)
  | .observe t x y =>
    t.holds (IndexedOperational.OperationalColimits.theory (X.F ⋙ O)) (state X s x) (state X s y)

def checked (q : Query (origin X s) D O) (k : X.I) (u : ∀ i, s i ⟶ k) :=
  localAt (fun i => X.F.map (u i)) q

theorem later (q : Query (origin X s) D O) {k l} (u : ∀ i, s i ⟶ k) (v : k ⟶ l) :
    checked X s q k u → checked X s q l (fun i => u i ≫ v) := by
  cases q with
  | compare Z i j f g =>
    intro h
    change f ≫ X.F.map (u i ≫ v) = g ≫ X.F.map (u j ≫ v)
    simpa only [Functor.map_comp,Category.assoc] using
      congrArg (· ≫ X.F.map v) (show f ≫ X.F.map (u i) = g ≫ X.F.map (u j) from h)
  | prove hs x =>
    exact FilteredSequents.continueStage (X.F ⋙ D) s Sigma.fst
      (fun a : Fact (origin X s) D => a.2) hs x u v
  | observe t x y =>
    exact FilteredObservations.later (X.F ⋙ O) s (a := x.1) (b := y.1) x.2 y.2 t u v

variable [Fintype S]

theorem holds_iff (q : Query (origin X s) D O) :
    holds X s q ↔ ∃ k u, checked X s q k u := by
  cases q with
  | compare Z i j f g =>
    constructor
    · exact PresentedRoutes.Presentation.Pair.extend X s i j f g
    · rintro ⟨k,u,ok⟩
      exact (X.eq_iff (j := s i) (k := s j) f g).mpr ⟨k,u i,u j,ok⟩
  | prove hs x =>
    exact FilteredSequents.atLimit_iff (X.F ⋙ D) s Sigma.fst
      (fun a : Fact (origin X s) D => a.2) hs x
  | observe t x y =>
    exact FilteredObservations.limit (X.F ⋙ O) s (a := x.1) (b := y.1) x.2 y.2 t

/-- All the answers use the same legs. The list of indexing arrows can
be empty, may overlap the observations, or may prescribe extra routes. -/
theorem simultaneous {E : Type z} [Finite E] (qs : E → Query (origin X s) D O)
    (edges : List (Σ i j : S, s i ⟶ s j)) :
    (∀ e, holds X s (qs e)) ↔ ∃ k, ∃ u : ∀ i, s i ⟶ k,
      (∀ a ∈ edges, a.2.2 ≫ u a.2.1 = u a.1) ∧ ∀ e, checked X s (qs e) k u := by
  constructor
  · intro each
    obtain ⟨k,u,ok⟩ := ListedRepresentatives.together s (fun e => checked X s (qs e))
      (fun e => later X s (qs e)) (fun e => (holds_iff X s (qs e)).mp (each e))
    obtain ⟨j,r,compat⟩ := IndDiagram.routes_for_fragment s edges
    obtain ⟨l,a,b,same⟩ := ListedRepresentatives.align s u r
    refine ⟨l,fun i => u i ≫ a,?_,fun e => later X s (qs e) u a (ok e)⟩
    intro edge mem
    dsimp only
    rw [same,same,← Category.assoc,compat edge mem]
  · rintro ⟨k,u,_,all⟩ e
    exact (holds_iff X s (qs e)).mpr ⟨k,u,all e⟩

#print axioms simultaneous

end Mixed
end Mettapedia.GSLT.Compilation.Correctness
