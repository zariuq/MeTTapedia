module

public import Mettapedia.GSLT.Compilation.Correctness.FormationIndWitnesses

/-!
# Simultaneous detection for finite fragments of a proof map
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram

noncomputable section

variable {X Y : IndDiagram Stage} {E : Type*} [Finite E]

private theorem at_stage {i : Y.I} (x : E → Option (Certified (Y.F.obj i))) :
    ∃ (j : Y.I) (p : i ⟶ j), ∀ k (u : j ⟶ k) (s t : E),
      present Y i (x s) = present Y i (x t) ↔
        proofs.map (Y.F.map (p ≫ u)) (x s) = proofs.map (Y.F.map (p ≫ u)) (x t) := by
  obtain ⟨j,p,detected⟩ := detects_at (fun _ : E × E => Y.F ⋙ proofs) i
    (fun e => x e.1) (fun e => x e.2)
  refine ⟨j,p,fun k u s t => ?_⟩
  rw [present_eq,present_eq]
  exact (identify Y).toEquiv.symm.injective.eq_iff.trans (detected (s,t) k u)

variable (f : X.value ⟶ Y.value) (s : E → X.I)
  (x : ∀ i, Certified (X.F.obj (s i)))

/-- Once a finite family has arrived, one further arrow suffices to
detect every equality and every loss, even after any continuation. -/
theorem stabilize {j : Y.I} (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj j)
    (rep : ∀ i, Represents f (s i) j (a i)) :
    ∃ (k : Y.I) (p : j ⟶ k), ∀ l (u : k ⟶ l),
      (∀ i, action.map f (present X (s i) (some (x i))) = loss Y.value ↔
        (x i).move (a i ≫ Y.F.map (p ≫ u)) = none) ∧
      (∀ i h, action.map f (present X (s i) (some (x i))) =
        action.map f (present X (s h) (some (x h))) ↔
        (x i).move (a i ≫ Y.F.map (p ≫ u)) = (x h).move (a h ≫ Y.F.map (p ≫ u))) := by
  let ys : Option E → Option (Certified (Y.F.obj j)) := fun i =>
    i.bind fun b => (x b).move (a b)
  obtain ⟨k,p,seen⟩ := at_stage (Y := Y) (i := j) ys
  refine ⟨k,p,fun l u => ⟨fun i => ?_,fun i h => ?_⟩⟩
  · rw [maps (rep i),← submit_none (Y.ι j)]
    erw [(x i).move_comp (a i) (Y.F.map (p ≫ u))]
    exact seen l u (some i) none
  · rw [maps (rep i),maps (rep h)]
    erw [(x i).move_comp (a i) (Y.F.map (p ≫ u)),(x h).move_comp (a h) (Y.F.map (p ≫ u))]
    exact seen l u (some i) (some h)

/-- The input edges and the selected target links can include
parallel arrows. Every source leg through a fixed target vertex
uses the same continuation. -/
theorem simultaneous {T : Type*} [Fintype T] (t : T → Y.I)
    (edges : List (Σ i j : E, s i ⟶ s j)) (links : List (Σ i j : T, t i ⟶ t j))
    (target : E → T) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (target i)))
    (rep : ∀ i, Represents f (s i) (t (target i)) (a i)) :
    ∃ (k : Y.I) (p : ∀ j, t j ⟶ k),
      (∀ d ∈ links, d.2.2 ≫ p d.2.1 = p d.1) ∧
      (∀ e ∈ edges, X.F.map e.2.2 ≫ a e.2.1 ≫ Y.F.map (p (target e.2.1)) =
        a e.1 ≫ Y.F.map (p (target e.1))) ∧
      ∀ l (u : k ⟶ l),
        let route := fun i => a i ≫ Y.F.map (p (target i) ≫ u)
        (∀ i, Represents f (s i) l (route i)) ∧
        (∀ i, action.map f (present X (s i) (some (x i))) ≠ loss Y.value ↔
          ∃ n, (Y.F.obj l).replay ((route i).forward n (x i).proof) ((route i).goal (x i).goal)) ∧
        (∀ i h, action.map f (present X (s i) (some (x i))) =
          action.map f (present X (s h) (some (x h))) ↔
          (x i).move (route i) = (x h).move (route h)) := by
  obtain ⟨j,p,join,agree⟩ := common_stage s t edges links target a rep
  obtain ⟨k,w,stable⟩ := stabilize f s x (fun i => a i ≫ Y.F.map (p (target i)))
    (fun i => (rep i).post _)
  refine ⟨k,fun i => p i ≫ w,?_,?_,?_⟩
  · intro d mem
    rw [← Category.assoc,join d mem]
  · intro e mem
    simpa only [Functor.map_comp,Category.assoc] using
      congrArg (· ≫ Y.F.map w) (agree e mem)
  · intro l u
    refine ⟨fun i => (rep i).post _,fun i => ?_,fun i h => ?_⟩
    · have detects := (stable l u).1 i
      rw [Ne,detects]
      simp only [Functor.map_comp,Category.assoc]
      exact Option.isSome_iff_ne_none.symm.trans ((x i).move_iff _)
    · simpa only [Functor.map_comp,Category.assoc] using (stable l u).2 i h

#print axioms stabilize
#print axioms simultaneous

end

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit
