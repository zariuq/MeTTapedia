module

public import Mettapedia.CategoryTheory.IndLaxRelComparisons
public import Mettapedia.GSLT.Compilation.Correctness.FamilyMapReplayInd

/-!
# Classes of checked records and the boundary of their observation

Every receiving pair of checked declaration-family records is cocartesian (`Checked.carries`).
The classes of `FamilyMapReplayInd` are therefore the components of its receiving relation, and
do not depend on the routes chosen to present a diagram (`classes_free`).

At one stage, two readings with the same view are in one class. No function of the classes can
separate them, whatever their offers (`separates_only_views`). Conversely, two readings lie in
one component exactly when their views agree after transport to a common later stage
(`same_component_iff`). A use that distinguishes offers for one instruction must therefore be
read from the raw relation, before classes are taken.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingRecordClasses

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation
  (Components classesEquiv toComponents_eq_iff)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay
open Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.MapReplay.Checked

theorem all_cocartesian {A B} (x : relation.obj A) (y : relation.obj B) (f : A ⟶ B)
    (h : relation.rel f x y) : relation.Cocartesian f x y :=
  carries h

/-- **The classes of checked records are the components of the receiving relation.** They do not
depend on the routes presenting the diagram. -/
noncomputable def classes_free {X} (P : Routes X) : Class P ≃ Components relation X :=
  (Quotient.congr (Equiv.refl _) fun _ _ => Iff.rfl).trans
    (classesEquiv (fun f x y h => all_cocartesian x y f h) P)

/-- **The boundary of the instruction observation.** A function of the classes takes the same
value on two readings with the same view, however their offers differ. -/
theorem separates_only_views {V : Type*} {X} (P : Routes X) (g : Class P → V) (i : X.I)
    (d e : Reading (X.F.obj i)) (same : d.view = e.view) :
    g (Quotient.mk _ (P.ι i d)) = g (Quotient.mk _ (P.ι i e)) := by
  congr 1
  apply Quotient.sound
  refine (P.act_id_iff (cocartesian P) i d (P.ι i e)).mpr ⟨i, 𝟙 i, e, ?_, rfl⟩
  change Related (X.F.map (𝟙 i)) d e
  rw [X.F.map_id]
  exact (identity_iff d e).mpr same

/-- **The boundary of the observation, both ways.** Two readings lie in one component exactly
when their views agree after transport to some common later stage. -/
theorem same_component_iff {X} (P : Routes X) {i j : X.I} (x : Reading (X.F.obj i))
    (y : Reading (X.F.obj j)) :
    (Quot.mk _ ⟨i, x⟩ : Components relation X) = Quot.mk _ ⟨j, y⟩ ↔
      ∃ (k : X.I) (a : i ⟶ k) (b : j ⟶ k),
        Reading.view (P.step a x) = Reading.view (P.step b y) := by
  have h := toComponents_eq_iff (fun f x y h => all_cocartesian x y f h) P (P.ι i x) (P.ι j y)
  have left : P.toComponents (P.ι i x) = Quot.mk _ ⟨i, x⟩ := P.toComponents_ι i x
  have right : P.toComponents (P.ι j y) = Quot.mk _ ⟨j, y⟩ := P.toComponents_ι j y
  rw [left, right] at h
  exact h.trans ((Quotient.eq (r := interchangeable P)).symm.trans (equal_iff P x y))

end Mettapedia.GSLT.Compilation.Correctness.ReceivingRecordClasses
