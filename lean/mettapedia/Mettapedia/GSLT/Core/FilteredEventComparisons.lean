module

public import Mettapedia.GSLT.Core.FilteredEventSpan
public import Mettapedia.CategoryTheory.FilteredDetection

/-!
# Comparing overlapping events at one common stage

A comparison of two events may ask for the same occurrence or for
coincidence of two of their endpoints. In particular a finite path
requires the target of one event to be the source of the next.
Even in a non-injective diagram all finitely many such comparisons
are realized simultaneously on one cone. This is an existence
theorem and gives no decision procedure for inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.EventSpan

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open OperationalColimits (inject carrierDiagram inject_eq_iff_eventually_equal)

noncomputable section

universe u v w z

variable {C : Type u} [Category.{0} C] {D : C ⥤ OperationalTheory.{0}}
    (S : EventSpan D) {X Y : IndDiagram C}

inductive Side where
  | source
  | target

def Side.select {T : Type*} : Side → T × T → T
  | .source => Prod.fst
  | .target => Prod.snd

theorem Side.mapped {T U : Type*} (q : Side) (f : T → U) (x : T × T) :
    q.select (Prod.map f f x) = f (q.select x) := by cases q <;> rfl

inductive Test where
  | same
  | meet (a b : Side)

namespace Test

def holds (q : Test) (p r : S.Event X) :=
  match q with
  | .same => p = r
  | .meet a b => a.select (S.boundary X p) = b.select (S.boundary X r)

def here (q : Test) {A : C} (p r : S.events.obj A) :=
  match q with
  | .same => p = r
  | .meet a b => a.select (S.endpoints A p) = b.select (S.endpoints A r)

theorem sent (q : Test) (f : X.value ⟶ Y.value) {p r : S.Event X} (h : q.holds S p r) :
    q.holds S (S.carry f p) (S.carry f r) := by
  cases q with
  | same => exact congrArg (S.carry f) h
  | meet a b =>
    simp only [holds,S.boundary_carry]
    erw [Side.mapped,Side.mapped]
    exact congrArg (OperationalColimits.transport D f).mapTerm h

theorem reflects (q : Test) (f : X.value ≅ Y.value) (p r : S.Event X) :
    q.holds S (S.carry f.hom p) (S.carry f.hom r) ↔ q.holds S p r := by
  refine ⟨fun h => ?_,q.sent S f.hom⟩
  have back := q.sent S f.inv h
  rwa [← S.carry_comp,← S.carry_comp,f.hom_inv_id,S.carry_id,S.carry_id] at back

variable (X)

def seen : Test → X.I ⥤ Type
  | .same => X.F ⋙ S.events
  | .meet .. => carrierDiagram (X.F ⋙ D)

def field {i : X.I} (p : S.events.obj (X.F.obj i)) (first : Bool) :
    (q : Test) → (seen S X q).obj i
  | .same => p
  | .meet a b => (if first then a else b).select (S.endpoints (X.F.obj i) p)

variable {X}

theorem projected (q : Test) {i j : X.I} (p : S.events.obj (X.F.obj i))
    (r : S.events.obj (X.F.obj j)) :
    q.holds S (S.atStage X i p) (S.atStage X j r) ↔
      colimit.ι (seen S X q) i (field S X p true q) =
      colimit.ι (seen S X q) j (field S X r false q) := by
  cases q with
  | same => rfl
  | meet a b =>
    simp only [holds,boundary_at,Side.mapped]
    rw [inject_eq_iff_eventually_equal,Types.FilteredColimit.colimit_eq_iff]
    rfl

theorem carried (q : Test) {i j k : X.I} (u : i ⟶ k) (v : j ⟶ k)
    (p : S.events.obj (X.F.obj i)) (r : S.events.obj (X.F.obj j)) :
    (seen S X q).map u (field S X p true q) = (seen S X q).map v (field S X r false q) ↔
      q.here S (S.events.map (X.F.map u) p) (S.events.map (X.F.map v) r) := by
  cases q with
  | same => rfl
  | meet a b =>
    simp only [here,S.natural,Side.mapped]
    rfl

end Test

variable {I : Type v} [Fintype I] {P : Type w} {L : Type z} [Finite L]
    (X : IndDiagram C) (atSite : I → X.I) (origin : P → I)
    (events : ∀ i, S.events.obj (X.F.obj (atSite (origin i))))

def later (k : X.I) (leg : ∀ i, atSite i ⟶ k) (x : P) :=
  S.events.map (X.F.map (leg (origin x))) (events x)

theorem together (links : List (Σ i j : I, atSite i ⟶ atSite j))
    (p r : L → P) (query : L → Test) :
    ∃ k, ∃ legs : ∀ i, atSite i ⟶ k, (∀ d ∈ links, d.2.2 ≫ legs d.2.1 = legs d.1) ∧
      ∀ l, ∀ h : k ⟶ l, ∀ i,
        (query i).holds S (S.atStage X _ (events (p i))) (S.atStage X _ (events (r i))) ↔
          (query i).here S (S.later X atSite origin events l (fun j => legs j ≫ h) (p i))
            (S.later X atSite origin events l (fun j => legs j ≫ h) (r i)) := by
  obtain ⟨k,legs,comm,all⟩ := IndDiagram.detects (fun i => (query i).seen S X) atSite links
    (origin ∘ p) (origin ∘ r) (fun i => Test.field S X (events (p i)) true (query i))
    (fun i => Test.field S X (events (r i)) false (query i))
  refine ⟨k,legs,comm,fun l h i => ?_⟩
  exact ((query i).projected S (X := X) _ _).trans ((all i l h).trans
    ((query i).carried S (X := X) _ _ _ _))

#print axioms Test.reflects
#print axioms together

section Maps

variable {X} {H : Type*} [Fintype H] (target : H → Y.I) (whereAt : I → H)
    (action : ∀ i, X.F.obj (atSite i) ⟶ Y.F.obj (target (whereAt i)))

def delivered (k : Y.I) (leg : ∀ i, target i ⟶ k) (v : P) :=
  S.events.map (action (origin v) ≫ Y.F.map (leg (whereAt (origin v)))) (events v)

omit [Fintype I] in
theorem receive (f : X.value ⟶ Y.value)
    (rep : ∀ i, IndDiagram.Represents f (atSite i) (target (whereAt i)) (action i))
    (links : List (Σ i j : I, atSite i ⟶ atSite j))
    (others : List (Σ i j : H, target i ⟶ target j))
    (p r : L → P) (query : L → Test) :
    ∃ k, ∃ legs : ∀ i, target i ⟶ k, (∀ d ∈ others, d.2.2 ≫ legs d.2.1 = legs d.1) ∧
      (∀ d ∈ links, X.F.map d.2.2 ≫ action d.2.1 ≫ Y.F.map (legs (whereAt d.2.1)) =
        action d.1 ≫ Y.F.map (legs (whereAt d.1))) ∧
      ∀ l, ∀ h : k ⟶ l,
        let reached := S.delivered atSite origin events target whereAt action l (fun i => legs i ≫ h)
        let actual := fun v => S.carry f (S.atStage X _ (events v))
        (∀ v, S.atStage Y l (reached v) = actual v) ∧
          ∀ i, (query i).holds S (actual (p i)) (actual (r i)) ↔
            (query i).here S (reached (p i)) (reached (r i)) := by
  obtain ⟨k,u,aligned,squares⟩ := IndDiagram.common_stage atSite target links others whereAt action rep
  let first := S.delivered atSite origin events target whereAt action k u
  obtain ⟨j,extend,_,all⟩ :=
    S.together Y (fun _ : Unit => k) (fun _ : P => ()) first [] p r query
  refine ⟨j,fun i => u i ≫ extend (),?_,?_,fun l h => ⟨fun v => ?_,fun i => ?_⟩⟩
  · intro d hd
    exact (Category.assoc ..).symm.trans (congrArg (· ≫ extend ()) (aligned d hd))
  · intro d hd
    simpa only [Functor.map_comp,Category.assoc] using
      congrArg (· ≫ Y.F.map (extend ())) (squares d hd)
  · exact (S.carry_at ((rep (origin v)).post _) (events v)).symm
  · have same (v : P) :
        S.carry f (S.atStage X _ (events v)) = S.atStage Y k (first v) :=
      S.carry_at ((rep (origin v)).post _) _
    have final (v : P) :
        S.delivered atSite origin events target whereAt action l (fun i => (u i ≫ extend ()) ≫ h) v =
          S.events.map (Y.F.map (extend () ≫ h)) (first v) := by
      dsimp only [first,delivered]
      rw [Category.assoc,Y.F.map_comp,← Category.assoc,S.events.map_comp]
      rfl
    simp only [same,final]
    exact all l h i

end Maps

#print axioms receive

end
end Mettapedia.GSLT.IndexedOperational.EventSpan
