module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Classification

/-!
# The comb laws of the Equational Theories Project (generated)

Generated from the list of equations of the project. For each law `x = x·w(ȳ)` or `x = w(ȳ)·x` of the list (numbered as in
the ETP), a finite magma satisfying the law separates `s` and `t` iff the law does not derive
`s = t`: finite and general implication coincide for these laws, for every consequence.
Variables: `x, y, z, w, u, v` are `.var 0, …, .var 5`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.EquationalTheoriesProject

open Magma Magma.MirrorAndRotation CombLaws.Quadratic

/-- Equation 4: `x = x ◇ y`. -/
theorem eq4 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 0) (.var 1)))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 0) (.var 1)))] s t := by
  have h : ([((.var 0), (.ap (.var 0) (.var 1)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0] : List (Fin 1))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 5: `x = y ◇ x`. -/
theorem eq5 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.var 0)))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.var 0)))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.var 0)))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([0] : List (Fin 1))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 16: `x = y ◇ (y ◇ x)`. -/
theorem eq16 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.var 0))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 1) (.var 0))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 1) (.var 0))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([0, 0] : List (Fin 1))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 19: `x = y ◇ (z ◇ x)`. -/
theorem eq19 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.var 0))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.var 0))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.var 0))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 26: `x = (x ◇ y) ◇ y`. -/
theorem eq26 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.var 0) (.var 1)) (.var 1)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.var 0) (.var 1)) (.var 1)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.var 0) (.var 1)) (.var 1)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 0] : List (Fin 1))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 27: `x = (x ◇ y) ◇ z`. -/
theorem eq27 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.var 0) (.var 1)) (.var 2)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.var 0) (.var 1)) (.var 2)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.var 0) (.var 1)) (.var 2)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 75: `x = y ◇ (y ◇ (y ◇ x))`. -/
theorem eq75 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0)))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([0, 0, 0] : List (Fin 1))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 78: `x = y ◇ (y ◇ (z ◇ x))`. -/
theorem eq78 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.var 0)))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.var 0)))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.var 0)))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([1, 0, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 86: `x = y ◇ (z ◇ (y ◇ x))`. -/
theorem eq86 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.var 0)))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.var 0)))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.var 0)))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([0, 1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 90: `x = y ◇ (z ◇ (z ◇ x))`. -/
theorem eq90 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.var 0)))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.var 0)))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.var 0)))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([1, 1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 94: `x = y ◇ (z ◇ (w ◇ x))`. -/
theorem eq94 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.var 0)))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.var 0)))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.var 0)))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([2, 1, 0] : List (Fin 3))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 264: `x = ((x ◇ y) ◇ y) ◇ y`. -/
theorem eq264 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 0, 0] : List (Fin 1))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 265: `x = ((x ◇ y) ◇ y) ◇ z`. -/
theorem eq265 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 0, 1] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 267: `x = ((x ◇ y) ◇ z) ◇ y`. -/
theorem eq267 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 268: `x = ((x ◇ y) ◇ z) ◇ z`. -/
theorem eq268 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 1] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 269: `x = ((x ◇ y) ◇ z) ◇ w`. -/
theorem eq269 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 2] : List (Fin 3))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 513: `x = y ◇ (y ◇ (y ◇ (y ◇ x)))`. -/
theorem eq513 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([0, 0, 0, 0] : List (Fin 1))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 516: `x = y ◇ (y ◇ (y ◇ (z ◇ x)))`. -/
theorem eq516 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([1, 0, 0, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 524: `x = y ◇ (y ◇ (z ◇ (y ◇ x)))`. -/
theorem eq524 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([0, 1, 0, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 528: `x = y ◇ (y ◇ (z ◇ (z ◇ x)))`. -/
theorem eq528 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([1, 1, 0, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 532: `x = y ◇ (y ◇ (z ◇ (w ◇ x)))`. -/
theorem eq532 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([2, 1, 0, 0] : List (Fin 3))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 558: `x = y ◇ (z ◇ (y ◇ (y ◇ x)))`. -/
theorem eq558 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.ap (.var 1) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.ap (.var 1) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.ap (.var 1) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([0, 0, 1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 562: `x = y ◇ (z ◇ (y ◇ (z ◇ x)))`. -/
theorem eq562 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.ap (.var 2) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.ap (.var 2) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.ap (.var 2) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([1, 0, 1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 566: `x = y ◇ (z ◇ (y ◇ (w ◇ x)))`. -/
theorem eq566 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.ap (.var 3) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.ap (.var 3) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 1) (.ap (.var 3) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([2, 0, 1, 0] : List (Fin 3))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 575: `x = y ◇ (z ◇ (z ◇ (y ◇ x)))`. -/
theorem eq575 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.ap (.var 1) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.ap (.var 1) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.ap (.var 1) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([0, 1, 1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 579: `x = y ◇ (z ◇ (z ◇ (z ◇ x)))`. -/
theorem eq579 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.ap (.var 2) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.ap (.var 2) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.ap (.var 2) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([1, 1, 1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 583: `x = y ◇ (z ◇ (z ◇ (w ◇ x)))`. -/
theorem eq583 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.ap (.var 3) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.ap (.var 3) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 2) (.ap (.var 3) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([2, 1, 1, 0] : List (Fin 3))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 593: `x = y ◇ (z ◇ (w ◇ (y ◇ x)))`. -/
theorem eq593 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 1) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 1) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 1) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([0, 2, 1, 0] : List (Fin 3))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 598: `x = y ◇ (z ◇ (w ◇ (z ◇ x)))`. -/
theorem eq598 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 2) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 2) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 2) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([1, 2, 1, 0] : List (Fin 3))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 603: `x = y ◇ (z ◇ (w ◇ (w ◇ x)))`. -/
theorem eq603 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 3) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 3) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 3) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([2, 2, 1, 0] : List (Fin 3))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 608: `x = y ◇ (z ◇ (w ◇ (u ◇ x)))`. -/
theorem eq608 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 4) (.var 0))))))] s t ↔ ¬ Derives [((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 4) (.var 0))))))] s t := by
  have h : ([((.var 0), (.ap (.var 1) (.ap (.var 2) (.ap (.var 3) (.ap (.var 4) (.var 0))))))] : List (MagmaTerm × MagmaTerm)) = mirrorLaws [lawW ([3, 2, 1, 0] : List (Fin 4))] := rfl
  rw [h]
  exact mirrorComb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3079: `x = (((x ◇ y) ◇ y) ◇ y) ◇ y`. -/
theorem eq3079 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 1)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 1)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 1)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 0, 0, 0] : List (Fin 1))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3080: `x = (((x ◇ y) ◇ y) ◇ y) ◇ z`. -/
theorem eq3080 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 2)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 2)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 2)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 0, 0, 1] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3082: `x = (((x ◇ y) ◇ y) ◇ z) ◇ y`. -/
theorem eq3082 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 1)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 1)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 1)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 0, 1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3083: `x = (((x ◇ y) ◇ y) ◇ z) ◇ z`. -/
theorem eq3083 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 2)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 2)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 2)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 0, 1, 1] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3084: `x = (((x ◇ y) ◇ y) ◇ z) ◇ w`. -/
theorem eq3084 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 3)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 3)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.var 3)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 0, 1, 2] : List (Fin 3))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3090: `x = (((x ◇ y) ◇ z) ◇ y) ◇ y`. -/
theorem eq3090 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 1)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 1)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 1)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 0, 0] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3091: `x = (((x ◇ y) ◇ z) ◇ y) ◇ z`. -/
theorem eq3091 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 2)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 2)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 2)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 0, 1] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3092: `x = (((x ◇ y) ◇ z) ◇ y) ◇ w`. -/
theorem eq3092 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 3)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 3)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 3)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 0, 2] : List (Fin 3))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3094: `x = (((x ◇ y) ◇ z) ◇ z) ◇ y`. -/
theorem eq3094 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 1)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 1)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 1)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 1, 0] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3095: `x = (((x ◇ y) ◇ z) ◇ z) ◇ z`. -/
theorem eq3095 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 2)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 2)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 2)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 1, 1] : List (Fin 2))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3096: `x = (((x ◇ y) ◇ z) ◇ z) ◇ w`. -/
theorem eq3096 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 3)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 3)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.var 3)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 1, 2] : List (Fin 3))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3098: `x = (((x ◇ y) ◇ z) ◇ w) ◇ y`. -/
theorem eq3098 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 1)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 1)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 1)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 2, 0] : List (Fin 3))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3099: `x = (((x ◇ y) ◇ z) ◇ w) ◇ z`. -/
theorem eq3099 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 2)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 2)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 2)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 2, 1] : List (Fin 3))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3100: `x = (((x ◇ y) ◇ z) ◇ w) ◇ w`. -/
theorem eq3100 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 3)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 3)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 3)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 2, 2] : List (Fin 3))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

/-- Equation 3101: `x = (((x ◇ y) ◇ z) ◇ w) ◇ u`. -/
theorem eq3101 (s t : MagmaTerm) :
    FinSepM [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)))] s t ↔ ¬ Derives [((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)))] s t := by
  have h : ([((.var 0), (.ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)))] : List (MagmaTerm × MagmaTerm)) = [lawW ([0, 1, 2, 3] : List (Fin 4))] := rfl
  rw [h]
  exact comb_finSep_iff _ (by decide) (by decide) s t

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.EquationalTheoriesProject
