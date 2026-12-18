module

public import Mettapedia.GSLT.Compilation.Correctness.FormationIndSurvival

/-!
# Receipt survival is separation in the term colimit
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram

open Mettapedia.GSLT.LanguageDef (mapPattern_id mapPattern_comp)

/-- The terms occurring in a negative test travel by the same
structural map as the values in the receipt. -/
def terms : Stage ⥤ Type where
  obj _ := Pattern
  map f := TypeCat.ofHom f.term
  map_id _ := ConcreteCategory.hom_ext _ _ mapPattern_id
  map_comp f g := ConcreteCategory.hom_ext _ _ (mapPattern_comp f.symbols g.symbols)

noncomputable section

abbrev values : Ind Stage ⥤ Type := IndDiagram.extend terms (canonical terms)

variable {A B : Ind Stage} {P Q : Stage}

def operand (t : Ind.yoneda.obj P ⟶ A) (x : Pattern) : values.obj A :=
  point terms (canonical terms) t x

theorem operand_map (a : P ⟶ Q) (t : Ind.yoneda.obj Q ⟶ A) (x : Pattern) :
    operand (Ind.yoneda.map a ≫ t) x = operand t (a.term x) :=
  ConcreteCategory.congr_hom (map_point terms (canonical terms) a t).symm x

theorem operand_comp (t : Ind.yoneda.obj P ⟶ A) (x : Pattern) (f : A ⟶ B) :
    values.map f (operand t x) = operand (t ≫ f) x :=
  ConcreteCategory.congr_hom (point_map terms (canonical terms) t f) x

private theorem lost_at (A : Ind Stage) (i : (ofInd A).I)
    (a : P ⟶ (ofInd A).F.obj i) (x : Certified P) :
    submit (Ind.yoneda.map a ≫ leg A i) (some x) = loss A ↔
      ∃ (j : (ofInd A).I) (u : i ⟶ j), x.move (a ≫ (ofInd A).F.map u) = none := by
  rw [submit_map,← submit_none (leg A i)]
  unfold submit
  rw [point_leg]
  refine (Types.FilteredColimit.isColimit_eq_iff' (canonical proofs (ofInd A)).isColimit _ _).trans ?_
  exact exists_congr fun j => exists_congr fun u =>
    (congrArg (· = none) (x.move_comp a ((ofInd A).F.map u))).symm.to_iff

private theorem merged_at (A : Ind Stage) (i : (ofInd A).I)
    (a : P ⟶ (ofInd A).F.obj i) (x y : Pattern) :
    operand (Ind.yoneda.map a ≫ leg A i) x = operand (Ind.yoneda.map a ≫ leg A i) y ↔
      ∃ (j : (ofInd A).I) (u : i ⟶ j),
        (a ≫ (ofInd A).F.map u).term x = (a ≫ (ofInd A).F.map u).term y := by
  rw [operand_map,operand_map]
  unfold operand
  rw [point_leg]
  refine (Types.FilteredColimit.isColimit_eq_iff' (canonical terms (ofInd A)).isColimit _ _).trans ?_
  refine exists_congr fun j => exists_congr fun u => ?_
  change ((ofInd A).F.map u).term (a.term x) = ((ofInd A).F.map u).term (a.term y) ↔ _
  exact (congrArg₂ Eq (mapPattern_comp a.symbols ((ofInd A).F.map u).symbols x)
    (mapPattern_comp a.symbols ((ofInd A).F.map u).symbols y)).symm.to_iff

/-- Only the finitely many inequalities checked in the submitted proof
matter. No injectivity of the term maps or the judgment maps is required. -/
theorem collision (t : Ind.yoneda.obj P ⟶ A) (x : Certified P) :
    submit t (some x) = loss A ↔
      ∃ d ∈ comparisons P x.proof, operand t d.1 = operand t d.2 := by
  obtain ⟨i,a,rfl⟩ := factor_leg t
  rw [lost_at]
  constructor
  · rintro ⟨j,u,failed⟩
    obtain ⟨d,mem,equal⟩ := (failed_iff _ _).mp failed
    exact ⟨d,mem,(merged_at ..).mpr ⟨j,u,equal⟩⟩
  · rintro ⟨d,mem,equal⟩
    obtain ⟨j,u,failed⟩ := (merged_at ..).mp equal
    exact ⟨j,u,(failed_iff _ _).mpr ⟨d,mem,failed⟩⟩

theorem survives (t : Ind.yoneda.obj P ⟶ A) (f : A ⟶ B) (x : Certified P) :
    action.map f (submit t (some x)) ≠ loss B ↔
      ∀ d ∈ comparisons P x.proof,
        values.map f (operand t d.1) ≠ values.map f (operand t d.2) := by
  simp only [submit_comp,Ne,collision,not_exists,not_and,operand_comp]

theorem survives_injective (t : Ind.yoneda.obj P ⟶ A)
    (inj : Function.Injective (operand t)) (x : Certified P) :
    submit t (some x) ≠ loss A := by
  rw [Ne,collision]
  rintro ⟨d,mem,same⟩
  exact distinct x d mem (inj same)

theorem no_comparisons (t : Ind.yoneda.obj P ⟶ A) (x : Certified P)
    (empty : comparisons P x.proof = []) : submit t (some x) ≠ loss A := by
  simp [Ne,collision,empty]

/-- At a surviving representative, the entire ordered list of pairs
is the one read back from the receiving receipt. -/
theorem operands_preserved (a : P ⟶ Q) (t : Ind.yoneda.obj Q ⟶ A)
    {x : Certified P} {y : Certified Q} (moved : x.move a = some y) :
    (comparisons Q y.proof).map (Prod.map (operand t) (operand t)) =
      (comparisons P x.proof).map
        (Prod.map (operand (Ind.yoneda.map a ≫ t)) (operand (Ind.yoneda.map a ≫ t))) := by
  unfold Certified.move at moved
  split at moved <;> try contradiction
  cases moved
  change (comparisons Q (a.forward 0 x.proof)).map _ = _
  rw [comparisons_map a 0 x.present,List.map_map]
  apply List.map_congr_left
  rintro ⟨p,q⟩ _
  simp [Prod.map,operand_map]

#print axioms collision
#print axioms survives
#print axioms operands_preserved

end

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit
