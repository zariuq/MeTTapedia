module

public import Mettapedia.GSLT.Compilation.Correctness.FormationIndDetection

/-!
# Representable proofs and cofinal tests of eventual loss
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

variable {X Y : IndDiagram Stage} {i j : X.I} {P Q : Stage}

theorem advance (u : i ⟶ j) (x : Option (Certified (X.F.obj i))) :
    present X i x = present X j (proofs.map (X.F.map u) x) := by
  unfold present
  rw [← submit_map,X.ι_naturality]

theorem terminal_injective (t : IsTerminal i) : Function.Injective (present X i) := by
  intro x y same
  obtain ⟨k,a,b,agree⟩ := (equal_iff X x y).mp same
  have observed := congrArg (proofs.map (X.F.map (t.from k))) agree
  have cancels (r : i ⟶ k) (v : Option (Certified (X.F.obj i))) :
      proofs.map (X.F.map (t.from k)) (proofs.map (X.F.map r) v) = v := by
    exact ConcreteCategory.congr_hom (show proofs.map (X.F.map r) ≫ proofs.map (X.F.map (t.from k)) =
        𝟙 _ by rw [← Functor.map_comp,← Functor.map_comp,t.hom_ext (r ≫ t.from k) (𝟙 i),
          X.F.map_id,proofs.map_id]) v
  exact (cancels a x).symm.trans (observed.trans (cancels b y))

theorem terminal_iff (t : IsTerminal j) (u : i ⟶ j) (x : Certified (X.F.obj i)) :
    present X i (some x) = loss X.value ↔ x.move (X.F.map u) = none := by
  rw [advance u,← submit_none (X.ι j)]
  exact (terminal_injective (X := X) t).eq_iff

/-- On representables the abstract action is just the certified
receipt action. A failed representative has no second proof image. -/
theorem on_generators (a : P ⟶ Q) (x : Certified P) :
    action.map (Ind.yoneda.map a) (submit (𝟙 _) (some x)) =
      submit (𝟙 _) (x.move a) := by
  rw [submit_comp,Category.id_comp,← Category.comp_id (Ind.yoneda.map a),submit_map]
  rfl

theorem on_generators_iff (a : P ⟶ Q) (x : Certified P) :
    action.map (Ind.yoneda.map a) (submit (𝟙 _) (some x)) = loss (Ind.yoneda.obj Q) ↔
      x.move a = none := by
  rw [on_generators,← submit_none (𝟙 (Ind.yoneda.obj Q))]
  exact (original.app Q).toEquiv.injective.eq_iff

theorem cofinal_criterion {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] (j : J) (x : Certified (X.F.obj (p.obj j))) :
    (∃ (k : X.I) (a : p.obj j ⟶ k), x.move (X.F.map a) = none) ↔
      ∃ (l : J) (b : j ⟶ l), x.move (X.F.map (p.map b)) = none := by
  have eq := reindexed p j x
  rw [loss_iff,loss_iff] at eq
  exact eq.symm

#print axioms terminal_iff
#print axioms on_generators_iff
#print axioms cofinal_criterion

end

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit
