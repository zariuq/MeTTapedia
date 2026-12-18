module

public import Mettapedia.GSLT.Core.FilteredEventHistories
public import Mettapedia.GSLT.Core.OperationalColimitStageEquality

/-!
# A common stage for an ordered history

Finite histories in a realized event span come from histories at one
stage, with the same event at every position. One can choose the stage
downstream of a prescribed representative of the initial state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.EventSpan

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.GSLT.Core.InteractionEvent (InteractionPresentation)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open OperationalColimits (inject inject_along term_from_stage inject_eq_iff_eventually_equal)

noncomputable section

universe u

variable {C : Type u} [Category.{0} C] {D : C ⥤ OperationalTheory.{0}}
  (S : EventSpan D) (X : IndDiagram C)

def site (i : C) : InteractionPresentation (D.obj i).theory where
  Site := S.events.obj i
  Event e x y := PLift (S.endpoints i e = (x,y))
  sound h := (S.covers ..).mp ⟨_,h.down⟩

abbrev Local (i : C) := EventPath (S.site i)

def changeStage {i j : C} (u : i ⟶ j) {x y : (D.obj i).theory.Term}
    (p : S.Local i x y) :
    S.Local j ((D.map u).mapTerm x) ((D.map u).mapTerm y) :=
  EventPath.map (S.site i) (S.site j) (D.map u).mapTerm (S.events.map u)
    (fun {e _ _} h => ⟨(S.natural u e).trans
      (congrArg (Prod.map (D.map u).mapTerm (D.map u).mapTerm) h.down)⟩) p

theorem changeStage_sites {i j : C} (u : i ⟶ j) {x y : (D.obj i).theory.Term}
    (p : S.Local i x y) :
    (S.changeStage u p).sites _ = (p.sites _).map (S.events.map u) :=
  EventPath.sites_map ..

theorem along {i j : X.I} (u : i ⟶ j) (e : S.events.obj (X.F.obj i)) :
    S.atStage X j (S.events.map (X.F.map u) e) = S.atStage X i e :=
  ConcreteCategory.congr_hom (colimit.w (X.F ⋙ S.events) u) e

theorem chronological {i j : X.I} (u : i ⟶ j) {x y}
    (p : S.Local (X.F.obj i) x y) :
    ((S.changeStage (X.F.map u) p).sites _).map (S.atStage X j) =
      (p.sites _).map (S.atStage X i) := by
  erw [changeStage_sites,List.map_map]
  exact List.map_congr_left (fun e _ => S.along X u e)

def includePath (i : X.I) {x y}
    (p : S.Local (X.F.obj i) x y) :
    S.History X (inject (X.F ⋙ D) i x) (inject (X.F ⋙ D) i y) :=
  EventPath.map (S.site (X.F.obj i)) (S.occurrences X)
    (inject (X.F ⋙ D) i) (S.atStage X i)
    (fun {e _ _} h => ⟨(S.boundary_at X i e).trans
      (congrArg (Prod.map (inject (X.F ⋙ D) i) (inject (X.F ⋙ D) i)) h.down)⟩) p

theorem includePath_sites (i : X.I) {x y}
    (p : S.Local (X.F.obj i) x y) :
    (S.includePath X i p).sites _ = (p.sites _).map (S.atStage X i) :=
  EventPath.sites_map ..

theorem localize {x y} (p : S.History X x y) :
    ∃ (i : X.I) (a b : (D.obj (X.F.obj i)).theory.Term) (q : S.Local (X.F.obj i) a b),
      inject (X.F ⋙ D) i a = x ∧ inject (X.F ⋙ D) i b = y ∧
      (q.sites _).map (S.atStage X i) = p.sites _ := by
  induction p with
  | nil x =>
    obtain ⟨i,t,rfl⟩ := term_from_stage (X.F ⋙ D) x
    exact ⟨i,t,t,.nil _,rfl,rfl,rfl⟩
  | @cons x y z e h p ih =>
    obtain ⟨j,s,t,q,first,last,same⟩ := ih
    obtain ⟨i,r,rfl⟩ := S.representative X e
    have bounds := (S.boundary_at X i r).symm.trans h.down
    have mid := (congrArg Prod.snd bounds).trans first.symm
    obtain ⟨k,u,v,meet⟩ := (inject_eq_iff_eventually_equal (X.F ⋙ D)
      (S.endpoints _ r).2 s).mp mid
    refine ⟨k,(D.map (X.F.map u)).mapTerm (S.endpoints _ r).1,(D.map (X.F.map v)).mapTerm t,
      .cons (site := S.events.map (X.F.map u) r) (middle := (D.map (X.F.map v)).mapTerm s)
        ⟨(S.natural _ r).trans (Prod.ext rfl meet)⟩ (S.changeStage (X.F.map v) q),
      (inject_along (X.F ⋙ D) u (S.endpoints _ r).1).symm.trans (congrArg Prod.fst bounds),
      (inject_along (X.F ⋙ D) v t).symm.trans last,?_⟩
    exact congrArg₂ List.cons (S.along X u r) ((S.chronological X v q).trans same)

/-- An arbitrary presentation of the source may be fixed first. -/
theorem localize_from {i : X.I} (x : (D.obj (X.F.obj i)).theory.Term) {y}
    (p : S.History X (inject (X.F ⋙ D) i x) y) :
    ∃ (j : X.I) (u : i ⟶ j) (b : (D.obj (X.F.obj j)).theory.Term)
      (q : S.Local (X.F.obj j) ((D.map (X.F.map u)).mapTerm x) b),
      inject (X.F ⋙ D) j b = y ∧ (q.sites _).map (S.atStage X j) = p.sites _ := by
  obtain ⟨k,s,t,q,first,last,same⟩ := S.localize X p
  obtain ⟨j,u,v,meet⟩ := (inject_eq_iff_eventually_equal (X.F ⋙ D) x s).mp first.symm
  refine ⟨j,u,(D.map (X.F.map v)).mapTerm t,?_⟩
  change (D.map (X.F.map u)).mapTerm x = (D.map (X.F.map v)).mapTerm s at meet
  rw [meet]
  exact ⟨S.changeStage (X.F.map v) q,(inject_along (X.F ⋙ D) v t).symm.trans last,
    (S.chronological X v q).trans same⟩

#print axioms localize
#print axioms localize_from

end

end Mettapedia.GSLT.IndexedOperational.EventSpan
