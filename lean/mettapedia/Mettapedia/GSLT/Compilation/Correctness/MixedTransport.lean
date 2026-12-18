module

public import Mettapedia.GSLT.Compilation.Correctness.MixedSupport

/-!
# Transporting mixed observations

One representative of an ind-morphism is chosen per origin. Neither
the object assignment nor the maps at those representatives need be
injective. Forward transport preserves each positive observation.
An isomorphism of ind-objects also reflects it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Mixed

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapHom mapHomIso Represents)
open IndexedOperational (OperationalTheory)
open IndexedOperational.OperationalColimits (transport transport_inject inverse_term)

universe u v w z

variable {C : Type v} [Category.{u} C] {S : Type w} {T : Type z}
  {D : C ⥤ InferenceTheory.{u}} {O : C ⥤ OperationalTheory.{u}}

section Image

variable {F : S → C} {G : T → C} (dst : S → T) (a : ∀ i, F i ⟶ G (dst i))

def pushFact (j : Fact F D) : Fact G D :=
  ⟨dst j.1,(D.map (a j.1)).map j.2⟩

def pushState (x : State F O) : State G O :=
  ⟨dst x.1,(O.map (a x.1)).mapTerm x.2⟩

def image : Query F D O → Query G D O
  | .compare Z i j f g => .compare Z (dst i) (dst j) (f ≫ a i) (g ≫ a j)
  | .prove hs x => .prove (hs.map (pushFact dst a)) (pushFact dst a x)
  | .observe t x y => .observe t (pushState dst a x) (pushState dst a y)

end Image

variable {X Y : IndDiagram C} (s : S → X.I) (t : T → Y.I)
  (dst : S → T) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (dst i)))

/-- The receiving observation includes all local hypotheses, with
positions retained even when several of them now agree. -/
theorem carries (f : X.value ⟶ Y.value)
    (rep : ∀ i, Represents f (s i) (t (dst i)) (a i))
    (q : Query (origin X s) D O) :
    holds X s q → holds Y t (image dst a q) := by
  intro valid
  cases q with
  | compare Z i j p r =>
    unfold Represents at rep
    simp only [image,holds,Functor.map_comp,Category.assoc,rep] at *
    simpa only [Category.assoc] using congrArg (· ≫ f) valid
  | prove hs x =>
    let g := InferenceTheory.transport (mapHom D f)
    let before := fact (D := D) X s
    let after := fact (D := D) Y t ∘ pushFact (G := origin Y t) dst a
    have act (p : Fact (origin X s) D) : g.map (before p) = after p :=
      InferenceTheory.transport_inject ((rep p.1).map D) p.2
    have yes := FilteredSequents.map_hypotheses g (hs.map before) valid
    simp only [image,holds,List.map_map]
    erw [List.map_map,show g.map ∘ before = after from funext act,act x] at yes
    exact yes
  | observe u x y =>
    have yes := u.carry (transport O f) valid
    exact Eq.mp (congrArg₂ (u.holds (IndexedOperational.OperationalColimits.theory (Y.F ⋙ O)))
      (transport_inject O (rep x.1) x.2) (transport_inject O (rep y.1) y.2)) yes

theorem iso_iff (e : X.value ≅ Y.value)
    (rep : ∀ i, Represents e.hom (s i) (t (dst i)) (a i))
    (q : Query (origin X s) D O) :
    holds X s q ↔ holds Y t (image dst a q) := by
  refine ⟨carries s t dst a e.hom rep q,fun valid => ?_⟩
  cases q with
  | compare Z i j p r =>
    apply (cancel_mono e.hom).mp
    unfold Represents at rep
    simp only [image,holds,Functor.map_comp,Category.assoc,rep] at valid
    rw [Category.assoc,Category.assoc]
    exact valid
  | prove hs x =>
    let d := mapHomIso D e
    let g := InferenceTheory.transport d.inv
    let before := fact (D := D) X s
    let after := fact (D := D) Y t ∘ pushFact (G := origin Y t) dst a
    have undo (p : Fact (origin X s) D) : g.map (after p) = before p := by
      have act : (InferenceTheory.transport d.hom).map (before p) = after p :=
        InferenceTheory.transport_inject ((rep p.1).map D) p.2
      rw [← act]
      exact congrArg (fun h : InferenceTheory.ambient (X.F ⋙ D) ⟶
          InferenceTheory.ambient (X.F ⋙ D) => h.map (before p))
        (IndDiagram.descendIso (𝟭 _) (InferenceTheory.realization (mapDiagram D X))
          (InferenceTheory.realization (mapDiagram D Y)) d).hom_inv_id
    simp only [image,holds,List.map_map] at valid
    have yes := FilteredSequents.map_hypotheses g (hs.map after)
      (x := after x) valid
    erw [List.map_map,show g.map ∘ after = before from funext undo,undo x] at yes
    exact yes
  | observe u x y =>
    have yes := u.carry (transport O e.inv) valid
    have undo (p : State (origin X s) O) :
        (transport O e.inv).mapTerm
          (state Y t (pushState (G := origin Y t) dst a p)) = state X s p :=
      (congrArg (transport O e.inv).mapTerm
        (transport_inject O (rep p.1) p.2).symm).trans (inverse_term O e _)
    exact Eq.mp (congrArg₂ (u.holds (IndexedOperational.OperationalColimits.theory (X.F ⋙ O)))
      (undo x) (undo y)) yes

/-- All source compatibility squares and all target index equations
can be enforced at the same stage as every receiving proof. -/
theorem receive [Fintype T] {E : Type*} [Finite E]
    (f : X.value ⟶ Y.value)
    (rep : ∀ i, Represents f (s i) (t (dst i)) (a i))
    (qs : E → Query (origin X s) D O) (valid : ∀ e, holds X s (qs e))
    (edges : List (Σ i j : S, s i ⟶ s j)) (links : List (Σ i j : T, t i ⟶ t j)) :
    ∃ k, ∃ r : ∀ i, t i ⟶ k,
      (∀ h ∈ links, h.2.2 ≫ r h.2.1 = r h.1) ∧
      (∀ h ∈ edges, X.F.map h.2.2 ≫ a h.2.1 ≫ Y.F.map (r (dst h.2.1)) =
        a h.1 ≫ Y.F.map (r (dst h.1))) ∧
      ∀ e, checked Y t (image dst a (qs e)) k r := by
  obtain ⟨j,u,_,all⟩ := (simultaneous Y t (fun e => image dst a (qs e)) []).mp
    (fun e => carries s t dst a f rep (qs e) (valid e))
  obtain ⟨l,v,aligned,squares⟩ := IndDiagram.common_stage s t edges links dst a rep
  obtain ⟨k,p,b,same⟩ := ListedRepresentatives.align t u v
  refine ⟨k,fun i => u i ≫ p,?_,?_,fun e => later Y t _ u p (all e)⟩
  · intro h mem
    dsimp only
    rw [same,same,← Category.assoc,aligned h mem]
  · intro h mem
    dsimp only
    rw [same,same]
    simpa only [Functor.map_comp,Category.assoc] using
      congrArg (· ≫ Y.F.map b) (squares h mem)

#print axioms carries
#print axioms iso_iff
#print axioms receive

end Mettapedia.GSLT.Compilation.Correctness.Mixed
