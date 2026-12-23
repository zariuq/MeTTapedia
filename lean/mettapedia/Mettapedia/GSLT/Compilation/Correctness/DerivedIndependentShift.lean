module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentSeries

/-!
# The two directions of a shift are inverse

One route executes extra steps and holds the index fixed. Its inverse
moves the index without executing those steps. The composites are the
usual tower transitions, which represent the identity in the limit.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
namespace Series
variable {L : Language} (r : Program L L)

noncomputable section

def forward (n : ℕ) :=
  ((expand r n).assemble (local_growth r) (local_growth r) (expansion r n)).hom

def backward (n : ℕ) :=
  ((offset r n).assemble (local_growth r) (local_growth r) (advance r n)).hom

theorem at_forward (i n : ℕ) : Represents (forward r n) i i (atDepth r n) :=
  ((expand r n).assemble (local_growth r) (local_growth r) (expansion r n)).rep i

theorem at_backward (i n : ℕ) : Represents (backward r n) i (i+n) (𝟙 L) := by
  have rep := ((offset r n).assemble (local_growth r) (local_growth r) (advance r n)).rep i
  change Represents (backward r n) i (i+n) (Program.identity L).view at rep
  rw [Program.view_identity] at rep
  exact rep

theorem carried_id (i n : ℕ) :
    Represents (𝟙 (tower r).value) i (i+n) (atDepth r n) := by
  let u : i ⟶ i+n := homOfLE (Nat.le_add_right _ _)
  have step := Online.later (IndDiagram.represents_id (tower r) i) u
  rw [Category.id_comp] at step
  change Represents (𝟙 (tower r).value) i (i+n) (atDepth r ((i+n)-i)) at step
  rwa [Nat.add_sub_cancel_left] at step

/-- Invertibility is on the filtered object. An individual leg may
have many outcomes and need not be reversible on proof histories. -/
def shift (n : ℕ) : (tower r).value ≅ (tower r).value where
  hom := forward r n
  inv := backward r n
  hom_inv_id := by
    refine IndDiagram.hom_ext (fun i => ?_)
    have rep := (at_forward r i n).comp (at_backward r i n)
    rw [Category.comp_id] at rep
    exact rep.symm.trans (carried_id r i n)
  inv_hom_id := by
    refine IndDiagram.hom_ext (fun i => ?_)
    have rep := (at_backward r i n).comp (at_forward r (i+n) n)
    rw [Category.id_comp] at rep
    exact rep.symm.trans (carried_id r i n)

theorem shift_zero : shift r 0 = Iso.refl _ := by
  apply Iso.ext
  refine IndDiagram.hom_ext (fun i => ?_)
  have rep := at_forward r i 0
  rw [zero] at rep
  exact rep.symm.trans (IndDiagram.represents_id (tower r) i)

theorem shift_add (m n : ℕ) : shift r (m+n) = shift r m ≪≫ shift r n := by
  apply Iso.ext
  refine IndDiagram.hom_ext (fun i => ?_)
  have rep := at_forward r i (m+n)
  rw [add] at rep
  exact rep.symm.trans ((at_forward r i m).comp (at_forward r i n))

end

end Series

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
