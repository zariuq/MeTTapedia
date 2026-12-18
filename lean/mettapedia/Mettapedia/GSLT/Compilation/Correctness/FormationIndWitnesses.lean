module

public import Mettapedia.GSLT.Compilation.Correctness.FormationIndClasses

/-!
# Common-stage witnesses for equality of transported receipts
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

variable {X Y Z : IndDiagram Stage} {i : X.I} {j : Y.I}
  (f : X.value ⟶ Z.value) (g : Y.value ⟶ Z.value)
  (x : Certified (X.F.obj i)) (y : Certified (Y.F.obj j))

/-- The two sources need not have the same shape. Equality can be
witnessed after transporting both supplied receipts to one stage. -/
theorem equal_images :
    action.map f (present X i (some x)) = action.map g (present Y j (some y)) ↔
      ∃ (k : Z.I) (a : X.F.obj i ⟶ Z.F.obj k) (b : Y.F.obj j ⟶ Z.F.obj k),
        Represents f i k a ∧ Represents g j k b ∧ x.move a = y.move b := by
  constructor
  · intro eq
    obtain ⟨k,a,ha⟩ := exists_rep f i
    obtain ⟨l,b,hb⟩ := exists_rep g j
    rw [maps ha,maps hb,equal_iff] at eq
    obtain ⟨n,u,v,hit⟩ := eq
    refine ⟨n,_,_,ha.post u,hb.post v,?_⟩
    erw [x.move_comp a (Z.F.map u),y.move_comp b (Z.F.map v)]
    exact hit
  · rintro ⟨k,a,b,ha,hb,same⟩
    rw [maps ha,maps hb,same]

/-- At the failure point even unrelated proofs can agree. Off it
the common witness must itself be a certificate that survives every
future transition. -/
theorem live_equal :
    (action.map f (present X i (some x)) = action.map g (present Y j (some y)) ∧
      action.map f (present X i (some x)) ≠ loss Z.value) ↔
      ∃ (k : Z.I) (a : X.F.obj i ⟶ Z.F.obj k) (b : Y.F.obj j ⟶ Z.F.obj k)
          (z : Certified (Z.F.obj k)),
        Represents f i k a ∧ Represents g j k b ∧
        x.move a = some z ∧ y.move b = some z ∧
        ∀ l (w : k ⟶ l), (z.move (Z.F.map w)).isSome := by
  constructor
  · rintro ⟨eq,live⟩
    obtain ⟨k,a,b,ha,hb,moved⟩ := (equal_images f g x y).mp eq
    rw [maps ha] at live
    cases actual : x.move a with
    | none => rw [actual] at live; exact (live (submit_none _)).elim
    | some z =>
      rw [actual] at live
      refine ⟨k,a,b,z,ha,hb,actual,moved.symm.trans actual,?_⟩
      intro l w
      exact Option.isSome_iff_ne_none.mpr fun no => live ((loss_iff _).mpr ⟨l,w,no⟩)
  · rintro ⟨k,a,b,z,ha,hb,left,right,later⟩
    rw [maps ha,maps hb,left,right]
    refine ⟨rfl,?_⟩
    intro failed
    obtain ⟨l,w,hit⟩ := (loss_iff _).mp failed
    exact (Option.isSome_iff_ne_none.mp (later l w)) hit

/-- All surviving representatives have the same ordered list of
scoped comparisons in the target term colimit. -/
theorem same_comparisons
    (eq : action.map f (present X i (some x)) = action.map g (present Y j (some y)))
    (live : action.map f (present X i (some x)) ≠ loss Z.value) :
    (comparisons _ x.proof).map (Prod.map (operand (X.ι i ≫ f)) (operand (X.ι i ≫ f))) =
    (comparisons _ y.proof).map (Prod.map (operand (Y.ι j ≫ g)) (operand (Y.ι j ≫ g))) := by
  obtain ⟨k,a,b,z,ha,hb,left,right,_⟩ := (live_equal f g x y).mp ⟨eq,live⟩
  rw [← ha,← hb,← operands_preserved a (Z.ι k) left,
    ← operands_preserved b (Z.ι k) right]

theorem continuation {k : Z.I} {a b : X.F.obj i ⟶ Z.F.obj k}
    (first : Represents f i k a) (second : Represents f i k b) :
    ∃ (l : Z.I) (w : k ⟶ l), ∀ (m : Z.I) (h : l ⟶ m),
      (x.move a).bind (Certified.move (Z.F.map (w ≫ h))) =
        (x.move b).bind (Certified.move (Z.F.map (w ≫ h))) := by
  obtain ⟨l,w,agreed⟩ := first.equalize second
  refine ⟨l,w,fun m h => ?_⟩
  rw [← x.move_comp,← x.move_comp]
  change x.move (a ≫ Z.F.map (w ≫ h)) = x.move (b ≫ Z.F.map (w ≫ h))
  rw [Functor.map_comp,← Category.assoc,agreed,Category.assoc]

#print axioms equal_images
#print axioms live_equal
#print axioms same_comparisons
#print axioms continuation

end

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit
