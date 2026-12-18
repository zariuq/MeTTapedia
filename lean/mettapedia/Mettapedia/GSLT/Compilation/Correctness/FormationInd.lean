module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionFunctor
public import Mettapedia.CategoryTheory.IndExtensionColimits
public import Mettapedia.CategoryTheory.FilteredDetection

/-!
# The Ind-extension of scoped proof transport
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

/-- The extension is taken in sets, keeping one common failure point. -/
abbrev action : Ind Stage ⥤ Type := IndDiagram.extend proofs (canonical proofs)

def original : proofs ≅ Ind.yoneda ⋙ action := yonedaExtend proofs (canonical proofs)

variable {A B C : Ind Stage} {P Q : Stage}

def submit (t : Ind.yoneda.obj P ⟶ A) (x : Option (Certified P)) : action.obj A :=
  point proofs (canonical proofs) t x

theorem submit_comp (t : Ind.yoneda.obj P ⟶ A) (x : Option (Certified P)) (f : A ⟶ B) :
    action.map f (submit t x) = submit (t ≫ f) x :=
  ConcreteCategory.congr_hom (point_map proofs (canonical proofs) t f) x

theorem submit_map (a : P ⟶ Q) (t : Ind.yoneda.obj Q ⟶ A) (x : Option (Certified P)) :
    submit (Ind.yoneda.map a ≫ t) x = submit t (proofs.map a x) :=
  ConcreteCategory.congr_hom (map_point proofs (canonical proofs) a t).symm x

def loss (A : Ind Stage) := submit (leg A (Classical.choice IsFiltered.nonempty)) none

theorem submit_none (t : Ind.yoneda.obj P ⟶ A) : submit t none = loss A := by
  obtain ⟨i,a,rfl⟩ := factor_leg t
  rw [submit_map]
  change submit (leg A i) none = loss A
  unfold loss submit
  rw [point_leg,point_leg]
  let j : (ofInd A).I := Classical.choice IsFiltered.nonempty
  exact (Types.FilteredColimit.colimit_eq_iff ((ofInd A).F ⋙ proofs)).mpr
    ⟨_,IsFiltered.leftToMax i j,IsFiltered.rightToMax i j,rfl⟩

theorem loss_map (f : A ⟶ B) : action.map f (loss A) = loss B :=
  (submit_comp _ _ _).trans (submit_none _)

theorem identity (x : action.obj A) : action.map (𝟙 A) x = x :=
  ConcreteCategory.congr_hom (action.map_id A) x

theorem compose (f : A ⟶ B) (g : B ⟶ C) (x : action.obj A) :
    action.map (f ≫ g) x = action.map g (action.map f x) :=
  ConcreteCategory.congr_hom (action.map_comp f g) x

theorem iso (e : A ≅ B) (x : action.obj A) :
    action.map e.hom x = loss B ↔ x = loss A := by
  constructor
  · intro h
    have result := congrArg (action.map e.inv) h
    rw [← compose,e.hom_inv_id,identity,loss_map] at result
    exact result
  · rintro rfl
    exact loss_map _

variable (X : IndDiagram Stage)

abbrev carrier (X : IndDiagram Stage) := colimit (X.F ⋙ proofs)

def identify : action.obj X.value ≅ carrier X := extendIso proofs (canonical proofs) X

def present (i : X.I) (x : Option (Certified (X.F.obj i))) := submit (X.ι i) x

theorem present_eq (i : X.I) (x : Option (Certified (X.F.obj i))) :
    present X i x = (identify X).inv (colimit.ι (X.F ⋙ proofs) i x) := by
  obtain ⟨j,a,known⟩ := factor_leg (X.ι i)
  have rep : Represents (presentationIso X.value).inv i j a := by
    unfold Represents
    rw [← known,leg,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  unfold present submit
  rw [point_eq proofs (canonical proofs) known]
  exact ConcreteCategory.congr_hom (ι_descend proofs (canonical proofs X)
    (canonical proofs (ofInd X.value)) rep).symm x

theorem presents (x : action.obj X.value) :
    ∃ i c, present X i c = x := by
  obtain ⟨i,c,ok⟩ := Types.jointly_surjective (X.F ⋙ proofs)
    (colimit.isColimit _) ((identify X).hom x)
  refine ⟨i,c,?_⟩
  erw [present_eq]
  exact (congrArg (identify X).inv ok).trans ((identify X).toEquiv.left_inv x)

theorem equal_iff {i j : X.I} (x : Option (Certified (X.F.obj i)))
    (y : Option (Certified (X.F.obj j))) :
    present X i x = present X j y ↔
      ∃ (k : X.I) (a : i ⟶ k) (b : j ⟶ k),
        proofs.map (X.F.map a) x = proofs.map (X.F.map b) y := by
  rw [present_eq,present_eq]
  exact (identify X).toEquiv.symm.injective.eq_iff.trans
    (Types.FilteredColimit.colimit_eq_iff (X.F ⋙ proofs))

variable {X} {Y : IndDiagram Stage}

theorem maps {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (rep : Represents f i j a) (x : Certified (X.F.obj i)) :
    action.map f (present X i (some x)) = present Y j (x.move a) := by
  rw [present,submit_comp,← rep,submit_map]
  rfl

theorem cofinal {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] (j : J) (x : Certified (X.F.obj (p.obj j))) :
    action.map (X.reindexIso p).hom (present (X.reindex p) j (some x)) =
      present X (p.obj j) (some x) := by
  rw [maps (X.reindex_rep p j)]
  exact congrArg (present X (p.obj j)) x.move_id

#print axioms action
#print axioms submit_none
#print axioms equal_iff
#print axioms maps
#print axioms cofinal

end

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit
