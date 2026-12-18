module

public import Mettapedia.GSLT.Compilation.Correctness.FormationIndTests

/-!
# Survival and loss along arbitrary ind-morphisms
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram

variable {P Q : Stage}

theorem failed_iff (a : Arrow P Q) (x : Certified P) :
    x.move a = none ↔ ∃ d ∈ comparisons P x.proof, a.term d.1 = a.term d.2 := by
  rw [← Option.not_isSome_iff_eq_none,moved_iff]
  push Not
  rfl

noncomputable section

variable {X Y Z : IndDiagram Stage}

theorem loss_iff {i : X.I} (x : Option (Certified (X.F.obj i))) :
    present X i x = loss X.value ↔ ∃ (k : X.I) (a : i ⟶ k), proofs.map (X.F.map a) x = none := by
  rw [← submit_none (X.ι i)]
  change present X i x = present X i none ↔ _
  rw [equal_iff]
  constructor
  · rintro ⟨k,a,_,same⟩
    exact ⟨k,a,same⟩
  · rintro ⟨k,a,none⟩
    exact ⟨k,a,a,none⟩

theorem gone_iff {i : X.I} (x : Certified (X.F.obj i)) :
    present X i (some x) = loss X.value ↔
      ∃ (k : X.I) (a : i ⟶ k), ∃ d ∈ comparisons _ x.proof,
        (X.F.map a).term d.1 = (X.F.map a).term d.2 := by
  rw [loss_iff]
  exact exists_congr fun _ => exists_congr fun a => failed_iff (X.F.map a) x

variable {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
  {a : X.F.obj i ⟶ Y.F.obj j}

/-- A morphism may have many representatives. From *each* chosen
one, the loss of this certificate occurs along a single later arrow. -/
theorem later_iff (rep : Represents f i j a) (x : Certified (X.F.obj i)) :
    action.map f (present X i (some x)) = loss Y.value ↔
      ∃ (k : Y.I) (b : j ⟶ k), x.move (a ≫ Y.F.map b) = none := by
  rw [maps rep,loss_iff]
  exact exists_congr fun _ => exists_congr fun b =>
    (congrArg (· = none) (x.move_comp a (Y.F.map b))).symm.to_iff

theorem erased_iff (rep : Represents f i j a) (x : Certified (X.F.obj i)) :
    action.map f (present X i (some x)) = loss Y.value ↔
      ∃ (k : Y.I) (b : j ⟶ k), ∃ d ∈ comparisons _ x.proof,
        (a ≫ Y.F.map b).term d.1 = (a ≫ Y.F.map b).term d.2 := by
  rw [later_iff rep]
  exact exists_congr fun _ => exists_congr fun b => failed_iff (a ≫ Y.F.map b) x

/-- At every continuation the receiving checker must replay precisely
this supplied proof. Different continuations may need different bounds. -/
theorem survives_iff (rep : Represents f i j a) (x : Certified (X.F.obj i)) :
    action.map f (present X i (some x)) ≠ loss Y.value ↔
      ∀ k (b : j ⟶ k), ∃ n, (Y.F.obj k).replay
        ((a ≫ Y.F.map b).forward n x.proof) ((a ≫ Y.F.map b).goal x.goal) := by
  rw [Ne,later_iff rep]
  simp only [not_exists]
  exact forall_congr' fun k => forall_congr' fun b =>
    Option.isSome_iff_ne_none.symm.trans (x.move_iff (a ≫ Y.F.map b))

theorem any_leg (f : X.value ⟶ Y.value) (x : Certified (X.F.obj i)) :
    action.map f (present X i (some x)) = loss Y.value ↔
      ∃ (k : Y.I) (b : X.F.obj i ⟶ Y.F.obj k), Represents f i k b ∧ x.move b = none := by
  constructor
  · intro h
    obtain ⟨j,a,known⟩ := exists_rep f i
    obtain ⟨k,b,failed⟩ := (later_iff known x).mp h
    exact ⟨k,_,known.post b,failed⟩
  · rintro ⟨k,b,known,failed⟩
    rw [maps known,failed]
    exact submit_none _

/-- A proof that disappears stays absent under every subsequent
ind-morphism, even if its conclusion has another derivation. -/
theorem permanent {x : action.obj X.value} (gone : action.map f x = loss Y.value)
    (g : Y.value ⟶ Z.value) : action.map (f ≫ g) x = loss Z.value := by
  rw [compose,gone,loss_map]

theorem reindexed {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] (j : J) (x : Certified (X.F.obj (p.obj j))) :
    present (X.reindex p) j (some x) = loss (X.reindex p).value ↔
      present X (p.obj j) (some x) = loss X.value := by
  rw [← iso (X.reindexIso p),cofinal p j x]

#print axioms gone_iff
#print axioms erased_iff
#print axioms survives_iff
#print axioms any_leg
#print axioms reindexed

end

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit
