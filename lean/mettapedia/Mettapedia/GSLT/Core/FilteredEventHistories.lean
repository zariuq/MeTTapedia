module

public import Mettapedia.GSLT.Core.FilteredEventSpan
public import Mettapedia.GSLT.Core.InteractionComposition

/-!
# Histories and observations of filtered event spans

After realization a step has one particular occurrence class as
evidence. Every actual step has such a witness. Chronological paths
of these events transport along arbitrary ind-morphisms.

An observable descends to realized events exactly when its values
agree along the generating diagram. Coherence does not require the
observable to be determined by the two endpoint terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.EventSpan

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.GSLT.Core.InteractionEvent (InteractionPresentation)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open OperationalColimits (transport)

noncomputable section

universe u

variable {C : Type u} [Category.{0} C] {D : C ⥤ OperationalTheory.{0}}
  (S : EventSpan D) (X : IndDiagram C)

def occurrences : InteractionPresentation (S.realized X).theory where
  Site := S.Event X
  Event e x y := PLift (S.boundary X e = (x,y))
  sound h := (S.realized X).steps.erase ⟨_,h.down⟩

theorem complete : (S.occurrences X).Complete := by
  intro x y step
  obtain ⟨⟨e,ok⟩⟩ := (S.realized X).steps.witness step
  exact ⟨⟨e,⟨ok⟩⟩⟩

abbrev History := EventPath (S.occurrences X)

theorem history_iff (x y : (S.realized X).theory.Term) :
    Nonempty (S.History X x y) ↔ (S.realized X).theory.MultiStep x y := by
  constructor
  · rintro ⟨history⟩
    induction history with
    | nil => exact .refl _
    | cons h _ ih => exact .step ((S.occurrences X).sound h) ih
  · intro run
    induction run with
    | refl => exact ⟨.nil _⟩
    | step h _ ih =>
      obtain ⟨⟨site,used⟩⟩ := S.complete X h
      obtain ⟨rest⟩ := ih
      exact ⟨.cons used rest⟩

variable {X} {Y : IndDiagram C}

def carryPath (f : X.value ⟶ Y.value) {x y : (S.realized X).theory.Term} (p : S.History X x y) :
    S.History Y ((transport D f).mapTerm x) ((transport D f).mapTerm y) :=
  EventPath.map (S.occurrences X) (S.occurrences Y) (transport D f).mapTerm (S.carry f)
    (fun h => ⟨by erw [S.boundary_carry,h.down];rfl⟩) p

theorem sites_carryPath (f : X.value ⟶ Y.value) {x y : (S.realized X).theory.Term}
    (p : S.History X x y) :
    EventPath.sites _ (S.carryPath f p) = (EventPath.sites _ p).map (S.carry f) :=
  EventPath.sites_map ..

variable (X) {V : Type}

def reads (d : ∀ i, S.events.obj (X.F.obj i) → V) :=
  ∀ {i j : X.I} (a : i ⟶ j) p, d j (S.events.map (X.F.map a) p) = d i p

theorem descends_iff (d : ∀ i, S.events.obj (X.F.obj i) → V) :
    (∃! observe : S.Event X → V, ∀ i p, observe (S.atStage X i p) = d i p) ↔ S.reads X d := by
  constructor
  · rintro ⟨observe,atSite,_⟩ i j a p
    have same : S.atStage X j (S.events.map (X.F.map a) p) = S.atStage X i p :=
      ConcreteCategory.congr_hom (colimit.w (X.F ⋙ S.events) a) p
    rw [← atSite,← atSite,same]
  · intro aligned
    let cone : Cocone (X.F ⋙ S.events) :=
      { pt := V
        ι :=
          { app := fun i => TypeCat.ofHom (d i)
            naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ (aligned f) } }
    have known (i : X.I) (p : S.events.obj (X.F.obj i)) :
        colimit.desc (X.F ⋙ S.events) cone (S.atStage X i p) = d i p :=
      ConcreteCategory.congr_hom (colimit.ι_desc cone i) p
    refine ⟨_,known,?_⟩
    intro g same
    funext x
    obtain ⟨i,p,rfl⟩ := S.representative X x
    exact (same i p).trans (known i p).symm

structure Observation (S : EventSpan D) (V : Type) where
  measure : ∀ A, S.events.obj A → V
  carries : ∀ {A B} (f : A ⟶ B) p, measure B (S.events.map f p) = measure A p

namespace Observation

variable {S} (v : Observation S V)

def read : S.Event X → V :=
  ((S.descends_iff X (fun i => v.measure (X.F.obj i))).mpr
    (fun a => v.carries (X.F.map a))).choose

theorem read_at (i : X.I) (p : S.events.obj (X.F.obj i)) :
    v.read X (S.atStage X i p) = v.measure (X.F.obj i) p :=
  ((S.descends_iff X (fun i => v.measure (X.F.obj i))).mpr
    (fun a => v.carries (X.F.map a))).choose_spec.1 i p

def sequence {x y} (p : S.History X x y) : List V :=
  (EventPath.sites _ p).map (v.read X)

variable {X}

theorem preserved (f : X.value ⟶ Y.value) (e : S.Event X) :
    v.read Y (S.carry f e) = v.read X e := by
  obtain ⟨i,p,rfl⟩ := S.representative X e
  obtain ⟨j,a,h⟩ := IndDiagram.exists_rep f i
  rw [S.carry_at h,v.read_at,v.read_at,v.carries]

theorem chronological (f : X.value ⟶ Y.value) {x y} (p : S.History X x y) :
    v.sequence Y (S.carryPath f p) = v.sequence X p := by
  unfold sequence
  erw [sites_carryPath,List.map_map]
  exact List.map_congr_left (fun e _ => v.preserved f e)

end Observation

#print axioms history_iff
#print axioms descends_iff
#print axioms Observation.chronological

end
end Mettapedia.GSLT.IndexedOperational.EventSpan
