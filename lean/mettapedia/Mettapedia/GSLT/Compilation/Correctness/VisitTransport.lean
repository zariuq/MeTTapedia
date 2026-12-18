module

public import Mettapedia.GSLT.Compilation.Correctness.VisitSupport
public import Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives

/-!
# Receiving overlapping typed computations along ind-morphisms

The source and target need not have the same indices. The receiving
comparison uses the actual map on event records. Thus two events may
merge at the destination, even if their images are still distinct at
their first receiving stages. Isomorphisms reflect every comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Event

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (canonical realize ι_realize realize_natural Represents)

noncomputable section

variable {X Y : IndDiagram System}

namespace Comparison

variable (q : Comparison)

def holds (p r : Checked X) :=
  realize (canonical _) (canonical _) q.left X p = realize (canonical _) (canonical _) q.right X r

theorem on_representatives {i j}
    (p : emitted.obj (X.F.obj i)) (r : emitted.obj (X.F.obj j)) :
    q.holds (submitted X i p) (submitted X j r) ↔ q.atLimit X p r := by
  have moveL : realize (canonical _) (canonical _) q.left X (submitted X i p) =
      colimit.ι (X.F ⋙ q.target) i (q.left.app _ p) :=
    ConcreteCategory.congr_hom (ι_realize (canonical _) (canonical _) q.left X i) p
  have moveR : realize (canonical _) (canonical _) q.right X (submitted X j r) =
      colimit.ι (X.F ⋙ q.target) j (q.right.app _ r) :=
    ConcreteCategory.congr_hom (ι_realize (canonical _) (canonical _) q.right X j) r
  exact iff_of_eq (congrArg₂ Eq moveL moveR)

theorem carries (f : X.value ⟶ Y.value) (p r : Checked X) (h : q.holds p r) :
    q.holds (move f p) (move f r) := by
  let act := IndDiagram.descend q.target (canonical _ X) (canonical _ Y) f
  have id (a : emitted ⟶ q.target) (z : Checked X) :
      realize (canonical _) (canonical _) a Y (move f z) =
        act (realize (canonical _) (canonical _) a X z) :=
    ConcreteCategory.congr_hom (realize_natural (canonical _) (canonical _) a f) z
  unfold holds at *
  rw [id,id,h]

theorem iso_iff (e : X.value ≅ Y.value) (p r : Checked X) :
    q.holds (move e.hom p) (move e.hom r) ↔ q.holds p r := by
  have back (x : Checked X) : move e.inv (move e.hom x) = x :=
    ConcreteCategory.congr_hom
      (IndDiagram.descendIso emitted (canonical _ X) (canonical _ Y) e).hom_inv_id x
  refine ⟨fun h => ?_,q.carries e.hom p r⟩
  have mapped := q.carries e.inv _ _ h
  rwa [back,back] at mapped

end Comparison

universe u v w z

variable {S : Type u} {T : Type v} [Fintype T] {V : Type w} [Finite V] {E : Type z} [Finite E]
  (s : S → X.I) (t : T → Y.I) (dst : S → T)
  (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (dst i)))
  (atSite : V → S) (events : ∀ v, emitted.obj (X.F.obj (s (atSite v))))

def receiveAt (k : Y.I) (u : ∀ i, t i ⟶ k) (v : V) :=
  emitted.map (a (atSite v) ≫ Y.F.map (u (dst (atSite v)))) (events v)

theorem receive (f : X.value ⟶ Y.value)
    (rep : ∀ i, Represents f (s i) (t (dst i)) (a i))
    (edges : List (Σ i j : S, s i ⟶ s j)) (links : List (Σ i j : T, t i ⟶ t j))
    (x y : E → V) (q : E → Comparison) :
    ∃ k, ∃ u : ∀ i, t i ⟶ k,
      (∀ h ∈ links, h.2.2 ≫ u h.2.1 = u h.1) ∧
      (∀ h ∈ edges, X.F.map h.2.2 ≫ a h.2.1 ≫ Y.F.map (u (dst h.2.1)) =
        a h.1 ≫ Y.F.map (u (dst h.1))) ∧
      let delivered := receiveAt s t dst a atSite events k u
      let image := fun v => move f (submitted X _ (events v))
      let A := (Y.F.obj k).stage
      (∀ v, submitted Y k (delivered v) = image v) ∧
      (∀ e, (q e).holds (image (x e)) (image (y e)) ↔
        (q e).agrees (delivered (x e)) (delivered (y e))) ∧
      ∃ n, ∀ m ≥ n, A.Offered m A.result ∧ ∀ v, (active (delivered v)).verify m := by
  let first := fun v => emitted.map (a (atSite v)) (events v)
  obtain ⟨j,u,_,all⟩ := together Y t (dst ∘ atSite) first [] x y q
  obtain ⟨l,r,aligned,squares⟩ := IndDiagram.common_stage s t edges links dst a rep
  obtain ⟨k,p,b,same⟩ := ListedRepresentatives.align t u r
  let legs := fun i => u i ≫ p
  refine ⟨k,legs,?_,?_,?_⟩
  · intro h mem
    unfold legs
    rw [same,same,← Category.assoc,aligned h mem]
  · intro h mem
    unfold legs
    rw [same,same]
    simpa only [Functor.map_comp,Category.assoc] using
      congrArg (· ≫ Y.F.map b) (squares h mem)
  · have comm : receiveAt s t dst a atSite events k legs =
        later Y t (dst ∘ atSite) first k legs := by
      funext v
      unfold receiveAt
      rw [emitted.map_comp]
      rfl
    have result := all k p
    refine ⟨fun v => (move_at ((rep (atSite v)).post (legs (dst (atSite v)))) (events v)).symm,
      fun e => ?_,?_⟩
    · dsimp only
      rw [comm,move_at (rep (atSite _)),move_at (rep (atSite _)),Comparison.on_representatives]
      exact result.1 e
    · rw [comm]
      exact result.2

#print axioms Comparison.iso_iff
#print axioms receive

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Event
