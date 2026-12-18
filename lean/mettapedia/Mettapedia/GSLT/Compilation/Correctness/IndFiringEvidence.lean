module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredLayerTransport
public import Mettapedia.GSLT.Core.FilteredEventHistories
public import Mettapedia.CategoryTheory.IndExtensionColimits

/-!
# Firing evidence for a filtered family of authored languages

A movement records the actual firing between two conversions. This
gives an event span over the operational diagram, so histories and
their observations use the same colimit as the reductions.

At any presentation an event has a finite representative. Equality
of two events means equality of the transported endpoints, witnesses,
selected visits and supplied entries at a common stage. Conversion
of the endpoints alone does not establish equality of events.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram
open Mettapedia.GSLT.IndexedOperational
open OperationalColimits (inject)

variable {n : Nat} {A B C : SharedStage n}

/-- The outer endpoints are representatives of the classes of the
actual arguments. The firing itself retains its data before conversion. -/
@[ext] structure Movement (A : SharedStage n) where
  source : A.State
  target : A.State
  firing : Firing A
  before : A.Equiv source firing.source
  after : A.Equiv firing.target target

namespace Movement

def direct (d : Firing A) : Movement A :=
  ⟨d.source,d.target,d,A.equiv_iseqv.refl _,A.equiv_iseqv.refl _⟩

def map (f : A ⟶ B) (d : Movement A) : Movement B :=
  ⟨f.mapState d.source,f.mapState d.target,d.firing.map f,f.mapEquiv d.before,f.mapEquiv d.after⟩

theorem covers (x y : A.State) :
    (∃ d : Movement A, (d.source,d.target) = (x,y)) ↔ A.Step x y := by
  constructor
  · rintro ⟨d,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨_,_,d.before,d.firing.step,d.after⟩
  · rintro ⟨s,t,before,⟨w,data,ran⟩,after⟩
    obtain ⟨d,rfl,rfl,_,_⟩ := Firing.source_iff.mp ran
    exact ⟨⟨x,y,d,before,after⟩,rfl⟩

theorem map_id (d : Movement A) : map (𝟙 A) d = d :=
  Movement.ext (Hom.mapState_id _ _) (Hom.mapState_id _ _) d.firing.map_id

theorem map_comp (f : A ⟶ B) (g : B ⟶ C) (d : Movement A) :
    map (f ≫ g) d = map g (map f d) :=
  Movement.ext (Hom.mapState_comp _ _ _) (Hom.mapState_comp _ _ _) (d.firing.map_comp f g)

def span (n : Nat) : EventSpan (sharedOperational n) where
  events :=
    { obj := Movement
      map f := TypeCat.ofHom (map f)
      map_id _ := ConcreteCategory.hom_ext _ _ fun d => map_id d
      map_comp f g := ConcreteCategory.hom_ext _ _ fun d => map_comp f g d }
  endpoints _ d := (d.source,d.target)
  natural _ _ := rfl
  covers _ := Movement.covers

noncomputable section

variable {X Y : IndDiagram (SharedStage n)}

abbrev extension (n : Nat) : Ind (SharedStage n) ⥤ Type :=
  IndDiagram.extend (span n).events (canonical _)

def original (n : Nat) : (span n).events ≅ Ind.yoneda ⋙ extension n :=
  yonedaExtend (span n).events (canonical _)

def identify (X : IndDiagram (SharedStage n)) : (extension n).obj X.value ≅ (span n).Event X :=
  extendIso (span n).events (canonical _) X

theorem natural (f : X.value ⟶ Y.value) :
    (extension n).map f ≫ (identify Y).hom =
      (identify X).hom ≫ TypeCat.ofHom ((span n).carry f) :=
  extendIso_naturality (span n).events (canonical _) f

theorem cofinal {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] (j : J) (d : Movement (X.F.obj (p.obj j))) :
    (span n).carry (X.reindexIso p).hom ((span n).atStage (X.reindex p) j d) =
      (span n).atStage X (p.obj j) d := by
  erw [(span n).carry_at (X.reindex_rep p j) d]
  exact congrArg ((span n).atStage X (p.obj j)) (map_id d)

/-- Quotienting the presentations does not quotient by their equations.
Two direct firings become the same event precisely when all their
recorded data become equal along some pair of routes. -/
theorem equal_iff {i j : X.I} (x : Firing (X.F.obj i)) (y : Firing (X.F.obj j)) :
    (span n).atStage X i (direct x) = (span n).atStage X j (direct y) ↔
      ∃ (k : X.I) (f : i ⟶ k) (g : j ⟶ k), x.map (X.F.map f) = y.map (X.F.map g) := by
  erw [(span n).equal_iff X (i := i) (j := j) (direct x) (direct y)]
  constructor
  · rintro ⟨k,f,g,h⟩
    exact ⟨k,f,g,congrArg Movement.firing h⟩
  · rintro ⟨k,f,g,h⟩
    exact ⟨k,f,g,congrArg direct h⟩

/-- Conversion at both ends is exactly the additional freedom when
asking only for a reduction. This statement exhibits a selected firing
and its support even if the endpoints were presented elsewhere. -/
theorem reduction (x y : (indAmbient X).Term) :
    (indAmbient X).Step x y ↔
      ∃ (i : X.I) (d : Firing (X.F.obj i)),
        (indAmbient X).Equiv x (inject (X.F ⋙ sharedOperational n) i d.source) ∧
        (indAmbient X).Equiv (inject (X.F ⋙ sharedOperational n) i d.target) y := by
  change OperationalColimits.Reduction (X.F ⋙ sharedOperational n) x y ↔ _
  constructor
  · rintro ⟨_,_,before,step,after⟩
    cases step with
    | stage i edge =>
      obtain ⟨s,t,left,⟨w,data,ran⟩,right⟩ := edge
      obtain ⟨d,rfl,rfl,_,_⟩ := Firing.source_iff.mp ran
      exact ⟨i,d,.trans _ _ _ before (.rel _ _ (.stage i left)),
        .trans _ _ _ (.rel _ _ (.stage i right)) after⟩
  · rintro ⟨i,d,left,right⟩
    exact ⟨_,_,left,.stage i ((X.F.obj i).step_of_direct d.step),right⟩

#print axioms covers
#print axioms original
#print axioms natural
#print axioms cofinal
#print axioms equal_iff
#print axioms reduction

end

end Movement

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage
