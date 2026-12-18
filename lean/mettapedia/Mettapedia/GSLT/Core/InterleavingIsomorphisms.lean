module

public import Mettapedia.GSLT.Core.GSLTConstructions
public import Mettapedia.GSLT.Core.StructuralIsomorphism

/-!
# Changes of coordinates for interleaving

A step changes one coordinate while the others stay equivalent.
Reordering coordinates or changing the bracketing preserves and
reflects both equations and individual steps.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Mettapedia.GSLT.GSLT

variable (A B C : GSLT)

def interleavingSwap : StructuralIsomorphism (interleavingProduct A B)
    (interleavingProduct B A) where
  termEquiv := Equiv.prodComm _ _
  equiv_iff _ _ := and_comm
  step_iff := by
    intro x y
    rw [interleavingProduct_step_iff, interleavingProduct_step_iff]
    exact or_comm.trans (or_congr and_comm and_comm)

def interleavingAssoc : StructuralIsomorphism (interleavingProduct (interleavingProduct A B) C)
    (interleavingProduct A (interleavingProduct B C)) where
  termEquiv := Equiv.prodAssoc _ _ _
  equiv_iff _ _ := and_assoc.symm
  step_iff := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
    change (A.Step a x ∧ B.Equiv b y ∧ C.Equiv c z ∨
            A.Equiv a x ∧ (B.Step b y ∧ C.Equiv c z ∨ B.Equiv b y ∧ C.Step c z)) ↔
      ((A.Step a x ∧ B.Equiv b y ∨ A.Equiv a x ∧ B.Step b y) ∧ C.Equiv c z ∨
        (A.Equiv a x ∧ B.Equiv b y) ∧ C.Step c z)
    simp only [and_or_left, or_and_right, and_assoc, or_assoc]

namespace StructuralIsomorphism

variable {A B C} {D : GSLT}

def interleaving (f : StructuralIsomorphism A B) (g : StructuralIsomorphism C D) :
    StructuralIsomorphism (interleavingProduct A C) (interleavingProduct B D) where
  termEquiv := Equiv.prodCongr f.termEquiv g.termEquiv
  equiv_iff x y := and_congr (f.equiv_iff x.1 y.1) (g.equiv_iff x.2 y.2)
  step_iff x y := or_congr
    (and_congr (f.step_iff x.1 y.1) (g.equiv_iff x.2 y.2))
    (and_congr (f.equiv_iff x.1 y.1) (g.step_iff x.2 y.2))

variable (A B C D)

theorem swap_twice :
    (interleavingSwap A B).trans (interleavingSwap B A) =
      refl (interleavingProduct A B) :=
  ext (Equiv.ext fun _ => rfl)

theorem interleaving_pentagon :
    (interleavingAssoc (interleavingProduct A B) C D).trans
        (interleavingAssoc A B (interleavingProduct C D)) =
      ((interleaving (interleavingAssoc A B C) (refl D)).trans
        (interleavingAssoc A (interleavingProduct B C) D)).trans
        (interleaving (refl A) (interleavingAssoc B C D)) :=
  ext (Equiv.ext fun _ => rfl)

theorem interleaving_hexagon :
    ((interleavingAssoc A B C).trans (interleavingSwap A (interleavingProduct B C))).trans
      (interleavingAssoc B C A) =
    ((interleaving (interleavingSwap A B) (refl C)).trans (interleavingAssoc B A C)).trans
      (interleaving (refl B) (interleavingSwap A C)) :=
  ext (Equiv.ext fun _ => rfl)

end StructuralIsomorphism

end Mettapedia.GSLT.GSLT
