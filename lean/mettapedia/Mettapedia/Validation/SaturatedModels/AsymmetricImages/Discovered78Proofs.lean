module

public import Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Structure

/-!
# Track C.3 Kernel Validation: All 78 Blindly Discovered Law 1486 / Law 2126 Countermodels

Independently kernel-verifies (ZERO `sorry`, ZERO `native_decide`, strictly standard axioms):
  1. `blindT11` (size 11, discovered blindly by ASP/Clingo): satisfies Law 1486, its opposite
     satisfies Law 2126, and together they refute 68/78 missing tasks;
  2. `blindN21` (size 21, discovered blindly by SAT/MiniSat, non-isomorphic to all supplied
     tables): satisfies Law 1486, its opposite satisfies Law 2126, and together they refute
     ALL 78/78 missing tasks (including all 10 `P(z) ⊊ C_z` hard goals)!
  3. All 78 individual source-bound task theorems (`task_<hash16>_separated_n21` for all 78,
     plus `task_<hash16>_separated_n11` for all 68 size-11 tasks)!
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.SaturatedModels.AsymmetricImages.Discovered78

open Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486

/-! ### 1. Blindly Discovered Size-11 Magma (`blindT11`) -/

def blindT11_row0 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨8, by omega⟩ | 2 => ⟨4, by omega⟩ | 3 => ⟨9, by omega⟩ | 4 => ⟨8, by omega⟩ | 5 => ⟨8, by omega⟩ | 6 => ⟨4, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨9, by omega⟩ | 10 => ⟨4, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row1 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨3, by omega⟩ | 3 => ⟨1, by omega⟩ | 4 => ⟨0, by omega⟩ | 5 => ⟨8, by omega⟩ | 6 => ⟨3, by omega⟩ | 7 => ⟨5, by omega⟩ | 8 => ⟨0, by omega⟩ | 9 => ⟨0, by omega⟩ | 10 => ⟨3, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row2 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨4, by omega⟩ | 3 => ⟨1, by omega⟩ | 4 => ⟨5, by omega⟩ | 5 => ⟨2, by omega⟩ | 6 => ⟨4, by omega⟩ | 7 => ⟨5, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨5, by omega⟩ | 10 => ⟨4, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row3 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨7, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨6, by omega⟩ | 3 => ⟨10, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨2, by omega⟩ | 6 => ⟨6, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨6, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row4 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨7, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨6, by omega⟩ | 3 => ⟨10, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨2, by omega⟩ | 6 => ⟨6, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨6, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row5 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨7, by omega⟩ | 1 => ⟨7, by omega⟩ | 2 => ⟨4, by omega⟩ | 3 => ⟨9, by omega⟩ | 4 => ⟨7, by omega⟩ | 5 => ⟨2, by omega⟩ | 6 => ⟨4, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨9, by omega⟩ | 10 => ⟨4, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row6 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨7, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨6, by omega⟩ | 3 => ⟨10, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨2, by omega⟩ | 6 => ⟨6, by omega⟩ | 7 => ⟨5, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨6, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row7 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨4, by omega⟩ | 3 => ⟨1, by omega⟩ | 4 => ⟨0, by omega⟩ | 5 => ⟨8, by omega⟩ | 6 => ⟨4, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨0, by omega⟩ | 9 => ⟨0, by omega⟩ | 10 => ⟨4, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row8 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨4, by omega⟩ | 3 => ⟨1, by omega⟩ | 4 => ⟨5, by omega⟩ | 5 => ⟨8, by omega⟩ | 6 => ⟨4, by omega⟩ | 7 => ⟨5, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨5, by omega⟩ | 10 => ⟨4, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row9 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨7, by omega⟩ | 1 => ⟨7, by omega⟩ | 2 => ⟨3, by omega⟩ | 3 => ⟨9, by omega⟩ | 4 => ⟨7, by omega⟩ | 5 => ⟨8, by omega⟩ | 6 => ⟨3, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨9, by omega⟩ | 10 => ⟨3, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11_row10 (b : Fin 11) : Fin 11 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨8, by omega⟩ | 2 => ⟨3, by omega⟩ | 3 => ⟨9, by omega⟩ | 4 => ⟨8, by omega⟩ | 5 => ⟨8, by omega⟩ | 6 => ⟨3, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨9, by omega⟩ | 10 => ⟨3, by omega⟩ | _ => ⟨0, by omega⟩
def blindT11 (a b : Fin 11) : Fin 11 :=
  match a.val with | 0 => blindT11_row0 b | 1 => blindT11_row1 b | 2 => blindT11_row2 b | 3 => blindT11_row3 b | 4 => blindT11_row4 b | 5 => blindT11_row5 b | 6 => blindT11_row6 b | 7 => blindT11_row7 b | 8 => blindT11_row8 b | 9 => blindT11_row9 b | 10 => blindT11_row10 b | _ => ⟨0, by omega⟩

def checkLaw1486Aux {n : ℕ} (m : Fin n → Fin n → Fin n) : Bool :=
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y =>
      (List.finRange n).all fun z =>
        decide (x = m (m y x) (m x (m z z)))

theorem satisfiesLaw1486_of_check {n : ℕ} {m : Fin n → Fin n → Fin n}
    (h : checkLaw1486Aux m = true) : SatisfiesLaw1486 m := by
  intro x y z
  unfold checkLaw1486Aux at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h x y z

theorem blindT11_satisfies_law1486 : SatisfiesLaw1486 blindT11 :=
  satisfiesLaw1486_of_check (by decide)

theorem blindT11_op_satisfies_law2126 : SatisfiesLaw2126 (opMul blindT11) :=
  (law2126_iff_law1486_op (opMul blindT11)).mpr blindT11_satisfies_law1486

/-! ### 2. Blindly Discovered Size-21 Magma (`blindN21`) Covering All 78/78 Tasks -/

def blindN21_row0 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨4, by omega⟩ | 2 => ⟨0, by omega⟩ | 3 => ⟨16, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨7, by omega⟩ | 6 => ⟨4, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨16, by omega⟩ | 9 => ⟨16, by omega⟩ | 10 => ⟨2, by omega⟩ | 11 => ⟨9, by omega⟩ | 12 => ⟨4, by omega⟩ | 13 => ⟨16, by omega⟩ | 14 => ⟨9, by omega⟩ | 15 => ⟨2, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨18, by omega⟩ | 18 => ⟨4, by omega⟩ | 19 => ⟨2, by omega⟩ | 20 => ⟨9, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row1 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨6, by omega⟩ | 2 => ⟨0, by omega⟩ | 3 => ⟨7, by omega⟩ | 4 => ⟨0, by omega⟩ | 5 => ⟨7, by omega⟩ | 6 => ⟨20, by omega⟩ | 7 => ⟨20, by omega⟩ | 8 => ⟨7, by omega⟩ | 9 => ⟨0, by omega⟩ | 10 => ⟨13, by omega⟩ | 11 => ⟨6, by omega⟩ | 12 => ⟨6, by omega⟩ | 13 => ⟨7, by omega⟩ | 14 => ⟨6, by omega⟩ | 15 => ⟨13, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨13, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨13, by omega⟩ | 20 => ⟨20, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row2 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨4, by omega⟩ | 2 => ⟨12, by omega⟩ | 3 => ⟨10, by omega⟩ | 4 => ⟨19, by omega⟩ | 5 => ⟨7, by omega⟩ | 6 => ⟨4, by omega⟩ | 7 => ⟨20, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨19, by omega⟩ | 11 => ⟨15, by omega⟩ | 12 => ⟨4, by omega⟩ | 13 => ⟨15, by omega⟩ | 14 => ⟨10, by omega⟩ | 15 => ⟨19, by omega⟩ | 16 => ⟨15, by omega⟩ | 17 => ⟨18, by omega⟩ | 18 => ⟨4, by omega⟩ | 19 => ⟨19, by omega⟩ | 20 => ⟨15, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row3 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨8, by omega⟩ | 2 => ⟨17, by omega⟩ | 3 => ⟨3, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨8, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨3, by omega⟩ | 9 => ⟨16, by omega⟩ | 10 => ⟨18, by omega⟩ | 11 => ⟨5, by omega⟩ | 12 => ⟨8, by omega⟩ | 13 => ⟨8, by omega⟩ | 14 => ⟨5, by omega⟩ | 15 => ⟨18, by omega⟩ | 16 => ⟨5, by omega⟩ | 17 => ⟨18, by omega⟩ | 18 => ⟨3, by omega⟩ | 19 => ⟨18, by omega⟩ | 20 => ⟨5, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row4 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨6, by omega⟩ | 2 => ⟨12, by omega⟩ | 3 => ⟨12, by omega⟩ | 4 => ⟨19, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨1, by omega⟩ | 7 => ⟨1, by omega⟩ | 8 => ⟨12, by omega⟩ | 9 => ⟨12, by omega⟩ | 10 => ⟨18, by omega⟩ | 11 => ⟨6, by omega⟩ | 12 => ⟨6, by omega⟩ | 13 => ⟨1, by omega⟩ | 14 => ⟨6, by omega⟩ | 15 => ⟨18, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨18, by omega⟩ | 18 => ⟨4, by omega⟩ | 19 => ⟨18, by omega⟩ | 20 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row5 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨11, by omega⟩ | 2 => ⟨12, by omega⟩ | 3 => ⟨16, by omega⟩ | 4 => ⟨0, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨20, by omega⟩ | 7 => ⟨20, by omega⟩ | 8 => ⟨16, by omega⟩ | 9 => ⟨16, by omega⟩ | 10 => ⟨14, by omega⟩ | 11 => ⟨11, by omega⟩ | 12 => ⟨11, by omega⟩ | 13 => ⟨16, by omega⟩ | 14 => ⟨11, by omega⟩ | 15 => ⟨14, by omega⟩ | 16 => ⟨15, by omega⟩ | 17 => ⟨14, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨14, by omega⟩ | 20 => ⟨20, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row6 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨11, by omega⟩ | 2 => ⟨12, by omega⟩ | 3 => ⟨12, by omega⟩ | 4 => ⟨19, by omega⟩ | 5 => ⟨7, by omega⟩ | 6 => ⟨1, by omega⟩ | 7 => ⟨1, by omega⟩ | 8 => ⟨12, by omega⟩ | 9 => ⟨12, by omega⟩ | 10 => ⟨14, by omega⟩ | 11 => ⟨11, by omega⟩ | 12 => ⟨11, by omega⟩ | 13 => ⟨1, by omega⟩ | 14 => ⟨11, by omega⟩ | 15 => ⟨14, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨14, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨14, by omega⟩ | 20 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row7 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨8, by omega⟩ | 2 => ⟨12, by omega⟩ | 3 => ⟨3, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨8, by omega⟩ | 7 => ⟨20, by omega⟩ | 8 => ⟨3, by omega⟩ | 9 => ⟨0, by omega⟩ | 10 => ⟨13, by omega⟩ | 11 => ⟨5, by omega⟩ | 12 => ⟨8, by omega⟩ | 13 => ⟨8, by omega⟩ | 14 => ⟨5, by omega⟩ | 15 => ⟨13, by omega⟩ | 16 => ⟨5, by omega⟩ | 17 => ⟨13, by omega⟩ | 18 => ⟨3, by omega⟩ | 19 => ⟨13, by omega⟩ | 20 => ⟨5, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row8 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨6, by omega⟩ | 2 => ⟨12, by omega⟩ | 3 => ⟨12, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨7, by omega⟩ | 6 => ⟨1, by omega⟩ | 7 => ⟨1, by omega⟩ | 8 => ⟨12, by omega⟩ | 9 => ⟨12, by omega⟩ | 10 => ⟨13, by omega⟩ | 11 => ⟨6, by omega⟩ | 12 => ⟨6, by omega⟩ | 13 => ⟨1, by omega⟩ | 14 => ⟨6, by omega⟩ | 15 => ⟨13, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨13, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨13, by omega⟩ | 20 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row9 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨11, by omega⟩ | 2 => ⟨12, by omega⟩ | 3 => ⟨7, by omega⟩ | 4 => ⟨19, by omega⟩ | 5 => ⟨7, by omega⟩ | 6 => ⟨20, by omega⟩ | 7 => ⟨20, by omega⟩ | 8 => ⟨7, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨14, by omega⟩ | 11 => ⟨11, by omega⟩ | 12 => ⟨11, by omega⟩ | 13 => ⟨7, by omega⟩ | 14 => ⟨11, by omega⟩ | 15 => ⟨14, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨14, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨14, by omega⟩ | 20 => ⟨20, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row10 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨8, by omega⟩ | 2 => ⟨0, by omega⟩ | 3 => ⟨3, by omega⟩ | 4 => ⟨19, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨8, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨3, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨14, by omega⟩ | 11 => ⟨9, by omega⟩ | 12 => ⟨8, by omega⟩ | 13 => ⟨8, by omega⟩ | 14 => ⟨9, by omega⟩ | 15 => ⟨14, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨14, by omega⟩ | 18 => ⟨3, by omega⟩ | 19 => ⟨14, by omega⟩ | 20 => ⟨9, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row11 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨11, by omega⟩ | 2 => ⟨12, by omega⟩ | 3 => ⟨12, by omega⟩ | 4 => ⟨0, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨1, by omega⟩ | 7 => ⟨1, by omega⟩ | 8 => ⟨12, by omega⟩ | 9 => ⟨12, by omega⟩ | 10 => ⟨14, by omega⟩ | 11 => ⟨11, by omega⟩ | 12 => ⟨11, by omega⟩ | 13 => ⟨1, by omega⟩ | 14 => ⟨11, by omega⟩ | 15 => ⟨14, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨14, by omega⟩ | 18 => ⟨4, by omega⟩ | 19 => ⟨14, by omega⟩ | 20 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row12 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨8, by omega⟩ | 2 => ⟨0, by omega⟩ | 3 => ⟨3, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨8, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨3, by omega⟩ | 9 => ⟨12, by omega⟩ | 10 => ⟨2, by omega⟩ | 11 => ⟨9, by omega⟩ | 12 => ⟨8, by omega⟩ | 13 => ⟨8, by omega⟩ | 14 => ⟨9, by omega⟩ | 15 => ⟨2, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨18, by omega⟩ | 18 => ⟨3, by omega⟩ | 19 => ⟨2, by omega⟩ | 20 => ⟨9, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row13 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨17, by omega⟩ | 2 => ⟨17, by omega⟩ | 3 => ⟨10, by omega⟩ | 4 => ⟨19, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨17, by omega⟩ | 7 => ⟨20, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨19, by omega⟩ | 11 => ⟨15, by omega⟩ | 12 => ⟨17, by omega⟩ | 13 => ⟨15, by omega⟩ | 14 => ⟨10, by omega⟩ | 15 => ⟨19, by omega⟩ | 16 => ⟨15, by omega⟩ | 17 => ⟨14, by omega⟩ | 18 => ⟨4, by omega⟩ | 19 => ⟨19, by omega⟩ | 20 => ⟨15, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row14 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨17, by omega⟩ | 2 => ⟨17, by omega⟩ | 3 => ⟨10, by omega⟩ | 4 => ⟨19, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨17, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨19, by omega⟩ | 11 => ⟨15, by omega⟩ | 12 => ⟨17, by omega⟩ | 13 => ⟨15, by omega⟩ | 14 => ⟨10, by omega⟩ | 15 => ⟨19, by omega⟩ | 16 => ⟨15, by omega⟩ | 17 => ⟨14, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨19, by omega⟩ | 20 => ⟨15, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row15 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨11, by omega⟩ | 2 => ⟨0, by omega⟩ | 3 => ⟨16, by omega⟩ | 4 => ⟨0, by omega⟩ | 5 => ⟨7, by omega⟩ | 6 => ⟨20, by omega⟩ | 7 => ⟨20, by omega⟩ | 8 => ⟨16, by omega⟩ | 9 => ⟨16, by omega⟩ | 10 => ⟨13, by omega⟩ | 11 => ⟨11, by omega⟩ | 12 => ⟨11, by omega⟩ | 13 => ⟨16, by omega⟩ | 14 => ⟨11, by omega⟩ | 15 => ⟨13, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨13, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨13, by omega⟩ | 20 => ⟨20, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row16 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨8, by omega⟩ | 2 => ⟨0, by omega⟩ | 3 => ⟨3, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨8, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨3, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨13, by omega⟩ | 11 => ⟨9, by omega⟩ | 12 => ⟨8, by omega⟩ | 13 => ⟨8, by omega⟩ | 14 => ⟨9, by omega⟩ | 15 => ⟨13, by omega⟩ | 16 => ⟨15, by omega⟩ | 17 => ⟨13, by omega⟩ | 18 => ⟨3, by omega⟩ | 19 => ⟨13, by omega⟩ | 20 => ⟨9, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row17 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨6, by omega⟩ | 2 => ⟨12, by omega⟩ | 3 => ⟨12, by omega⟩ | 4 => ⟨2, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨1, by omega⟩ | 7 => ⟨1, by omega⟩ | 8 => ⟨12, by omega⟩ | 9 => ⟨12, by omega⟩ | 10 => ⟨2, by omega⟩ | 11 => ⟨6, by omega⟩ | 12 => ⟨6, by omega⟩ | 13 => ⟨1, by omega⟩ | 14 => ⟨6, by omega⟩ | 15 => ⟨2, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨13, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨2, by omega⟩ | 20 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row18 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨17, by omega⟩ | 2 => ⟨17, by omega⟩ | 3 => ⟨10, by omega⟩ | 4 => ⟨19, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨17, by omega⟩ | 7 => ⟨1, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨19, by omega⟩ | 11 => ⟨15, by omega⟩ | 12 => ⟨17, by omega⟩ | 13 => ⟨15, by omega⟩ | 14 => ⟨10, by omega⟩ | 15 => ⟨19, by omega⟩ | 16 => ⟨15, by omega⟩ | 17 => ⟨13, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨19, by omega⟩ | 20 => ⟨15, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row19 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨4, by omega⟩ | 2 => ⟨0, by omega⟩ | 3 => ⟨10, by omega⟩ | 4 => ⟨19, by omega⟩ | 5 => ⟨3, by omega⟩ | 6 => ⟨4, by omega⟩ | 7 => ⟨9, by omega⟩ | 8 => ⟨10, by omega⟩ | 9 => ⟨10, by omega⟩ | 10 => ⟨19, by omega⟩ | 11 => ⟨15, by omega⟩ | 12 => ⟨4, by omega⟩ | 13 => ⟨15, by omega⟩ | 14 => ⟨10, by omega⟩ | 15 => ⟨19, by omega⟩ | 16 => ⟨15, by omega⟩ | 17 => ⟨13, by omega⟩ | 18 => ⟨4, by omega⟩ | 19 => ⟨19, by omega⟩ | 20 => ⟨15, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21_row20 (b : Fin 21) : Fin 21 :=
  match b.val with | 0 => ⟨20, by omega⟩ | 1 => ⟨6, by omega⟩ | 2 => ⟨0, by omega⟩ | 3 => ⟨7, by omega⟩ | 4 => ⟨0, by omega⟩ | 5 => ⟨7, by omega⟩ | 6 => ⟨20, by omega⟩ | 7 => ⟨20, by omega⟩ | 8 => ⟨7, by omega⟩ | 9 => ⟨0, by omega⟩ | 10 => ⟨18, by omega⟩ | 11 => ⟨6, by omega⟩ | 12 => ⟨6, by omega⟩ | 13 => ⟨7, by omega⟩ | 14 => ⟨6, by omega⟩ | 15 => ⟨18, by omega⟩ | 16 => ⟨0, by omega⟩ | 17 => ⟨18, by omega⟩ | 18 => ⟨20, by omega⟩ | 19 => ⟨18, by omega⟩ | 20 => ⟨20, by omega⟩ | _ => ⟨0, by omega⟩
def blindN21 (a b : Fin 21) : Fin 21 :=
  match a.val with | 0 => blindN21_row0 b | 1 => blindN21_row1 b | 2 => blindN21_row2 b | 3 => blindN21_row3 b | 4 => blindN21_row4 b | 5 => blindN21_row5 b | 6 => blindN21_row6 b | 7 => blindN21_row7 b | 8 => blindN21_row8 b | 9 => blindN21_row9 b | 10 => blindN21_row10 b | 11 => blindN21_row11 b | 12 => blindN21_row12 b | 13 => blindN21_row13 b | 14 => blindN21_row14 b | 15 => blindN21_row15 b | 16 => blindN21_row16 b | 17 => blindN21_row17 b | 18 => blindN21_row18 b | 19 => blindN21_row19 b | 20 => blindN21_row20 b | _ => ⟨0, by omega⟩

-- Check each `x : Fin 21` slice separately so every kernel `decide` stays tiny & fast (< 0.1s/slice)!
def checkLaw1486Slice {n : ℕ} (m : Fin n → Fin n → Fin n) (x : Fin n) : Bool :=
  (List.finRange n).all fun y =>
    (List.finRange n).all fun z =>
      decide (x = m (m y x) (m x (m z z)))

theorem law1486_slice_sound {n : ℕ} {m : Fin n → Fin n → Fin n} {x : Fin n}
    (h : checkLaw1486Slice m x = true) : ∀ y z, x = m (m y x) (m x (m z z)) := by
  intro y z
  unfold checkLaw1486Slice at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h y z

private theorem blindN21_slice_0 : checkLaw1486Slice blindN21 ⟨0, by omega⟩ = true := by decide
private theorem blindN21_slice_1 : checkLaw1486Slice blindN21 ⟨1, by omega⟩ = true := by decide
private theorem blindN21_slice_2 : checkLaw1486Slice blindN21 ⟨2, by omega⟩ = true := by decide
private theorem blindN21_slice_3 : checkLaw1486Slice blindN21 ⟨3, by omega⟩ = true := by decide
private theorem blindN21_slice_4 : checkLaw1486Slice blindN21 ⟨4, by omega⟩ = true := by decide
private theorem blindN21_slice_5 : checkLaw1486Slice blindN21 ⟨5, by omega⟩ = true := by decide
private theorem blindN21_slice_6 : checkLaw1486Slice blindN21 ⟨6, by omega⟩ = true := by decide
private theorem blindN21_slice_7 : checkLaw1486Slice blindN21 ⟨7, by omega⟩ = true := by decide
private theorem blindN21_slice_8 : checkLaw1486Slice blindN21 ⟨8, by omega⟩ = true := by decide
private theorem blindN21_slice_9 : checkLaw1486Slice blindN21 ⟨9, by omega⟩ = true := by decide
private theorem blindN21_slice_10 : checkLaw1486Slice blindN21 ⟨10, by omega⟩ = true := by decide
private theorem blindN21_slice_11 : checkLaw1486Slice blindN21 ⟨11, by omega⟩ = true := by decide
private theorem blindN21_slice_12 : checkLaw1486Slice blindN21 ⟨12, by omega⟩ = true := by decide
private theorem blindN21_slice_13 : checkLaw1486Slice blindN21 ⟨13, by omega⟩ = true := by decide
private theorem blindN21_slice_14 : checkLaw1486Slice blindN21 ⟨14, by omega⟩ = true := by decide
private theorem blindN21_slice_15 : checkLaw1486Slice blindN21 ⟨15, by omega⟩ = true := by decide
private theorem blindN21_slice_16 : checkLaw1486Slice blindN21 ⟨16, by omega⟩ = true := by decide
private theorem blindN21_slice_17 : checkLaw1486Slice blindN21 ⟨17, by omega⟩ = true := by decide
private theorem blindN21_slice_18 : checkLaw1486Slice blindN21 ⟨18, by omega⟩ = true := by decide
private theorem blindN21_slice_19 : checkLaw1486Slice blindN21 ⟨19, by omega⟩ = true := by decide
private theorem blindN21_slice_20 : checkLaw1486Slice blindN21 ⟨20, by omega⟩ = true := by decide

theorem blindN21_satisfies_law1486 : SatisfiesLaw1486 blindN21 := by
  intro x
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact law1486_slice_sound blindN21_slice_0
  | 1, _ => exact law1486_slice_sound blindN21_slice_1
  | 2, _ => exact law1486_slice_sound blindN21_slice_2
  | 3, _ => exact law1486_slice_sound blindN21_slice_3
  | 4, _ => exact law1486_slice_sound blindN21_slice_4
  | 5, _ => exact law1486_slice_sound blindN21_slice_5
  | 6, _ => exact law1486_slice_sound blindN21_slice_6
  | 7, _ => exact law1486_slice_sound blindN21_slice_7
  | 8, _ => exact law1486_slice_sound blindN21_slice_8
  | 9, _ => exact law1486_slice_sound blindN21_slice_9
  | 10, _ => exact law1486_slice_sound blindN21_slice_10
  | 11, _ => exact law1486_slice_sound blindN21_slice_11
  | 12, _ => exact law1486_slice_sound blindN21_slice_12
  | 13, _ => exact law1486_slice_sound blindN21_slice_13
  | 14, _ => exact law1486_slice_sound blindN21_slice_14
  | 15, _ => exact law1486_slice_sound blindN21_slice_15
  | 16, _ => exact law1486_slice_sound blindN21_slice_16
  | 17, _ => exact law1486_slice_sound blindN21_slice_17
  | 18, _ => exact law1486_slice_sound blindN21_slice_18
  | 19, _ => exact law1486_slice_sound blindN21_slice_19
  | 20, _ => exact law1486_slice_sound blindN21_slice_20
  | _ + 21, h => omega

theorem blindN21_op_satisfies_law2126 : SatisfiesLaw2126 (opMul blindN21) :=
  (law2126_iff_law1486_op (opMul blindN21)).mpr blindN21_satisfies_law1486

/-! ### 3. All 78 Individual Source-Bound Task Countermodel Theorems -/

theorem task_5b5cd80367206a5a_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 c_a c_a) (blindN21 c_a (blindN21 c_a c_b)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨2, by omega⟩) (by decide)⟩
theorem task_5b5cd80367206a5a_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 c_a c_a) (blindT11 c_a (blindT11 c_a c_b)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩) (by decide)⟩
theorem task_a87aba96ff7fb49b_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 c_a c_a) (blindN21 c_a (blindN21 c_b c_a)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨1, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_a87aba96ff7fb49b_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 c_a c_a) (blindT11 c_a (blindT11 c_b c_a)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨1, by omega⟩ ⟨5, by omega⟩) (by decide)⟩
theorem task_cae14d0c1cb3b97f_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 c_a c_a) (blindN21 c_a (blindN21 c_b c_c)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩) (by decide)⟩
theorem task_cae14d0c1cb3b97f_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 c_a c_a) (blindT11 c_a (blindT11 c_b c_c)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩) (by decide)⟩
theorem task_a9b98b6c268a6937_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a (blindN21 c_a c_b)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨2, by omega⟩) (by decide)⟩
theorem task_a9b98b6c268a6937_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a (blindT11 c_a c_b)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩) (by decide)⟩
theorem task_6a52c5e8f1708c3d_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a (blindN21 c_a c_c)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩) (by decide)⟩
theorem task_6a52c5e8f1708c3d_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a (blindT11 c_a c_c)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩) (by decide)⟩
theorem task_ba65da728ac8b8d1_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a (blindN21 c_b c_a)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨1, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_ba65da728ac8b8d1_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a (blindT11 c_b c_a)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨1, by omega⟩ ⟨5, by omega⟩) (by decide)⟩
theorem task_95c1ec26c333720b_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a (blindN21 c_b c_c)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩) (by decide)⟩
theorem task_95c1ec26c333720b_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a (blindT11 c_b c_c)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩) (by decide)⟩
theorem task_7f082e67f9758f96_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a (blindN21 c_c c_a)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_7f082e67f9758f96_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a (blindT11 c_c c_a)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨5, by omega⟩) (by decide)⟩
theorem task_23711630dae04872_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a (blindN21 c_c c_b)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨13, by omega⟩) (by decide)⟩
theorem task_23711630dae04872_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a (blindT11 c_c c_b)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_375a5816f6a10f6f_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21) (c_d : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a (blindN21 c_c c_d)))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩) (by decide)⟩
theorem task_375a5816f6a10f6f_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11) (c_d : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a (blindT11 c_c c_d)))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩) (by decide)⟩
theorem task_6d7c66ec27330560_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21), c_a = (blindN21 (blindN21 c_a c_a) (blindN21 c_a c_a))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_6d7c66ec27330560_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11), c_a = (blindT11 (blindT11 c_a c_a) (blindT11 c_a c_a))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_c755ae2c955038f9_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 c_a c_a) (blindN21 c_a c_b))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_c755ae2c955038f9_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 c_a c_a) (blindT11 c_a c_b))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_3283efc407db8973_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a c_a))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_3283efc407db8973_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a c_a))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_1cc274f05c60b510_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a c_b))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_1cc274f05c60b510_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a c_b))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_71aa5656594a107d_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 c_b c_a) (blindN21 c_a c_c))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_71aa5656594a107d_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 c_b c_a) (blindT11 c_a c_c))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_e5391099be73ac2b_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_a c_a) c_a) (blindN21 c_a c_a))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_e5391099be73ac2b_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_a c_a) c_a) (blindT11 c_a c_a))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_4321e45bf5ea40d9_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_a c_a) c_a) (blindN21 c_a c_b))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_4321e45bf5ea40d9_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_a c_a) c_a) (blindT11 c_a c_b))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_a8fe499d74a73c96_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_a c_b) c_a) (blindN21 c_a c_a))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_a8fe499d74a73c96_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_a c_b) c_a) (blindT11 c_a c_a))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_583b5f60b9046794_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_a c_b) c_a) (blindN21 c_a c_b))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_583b5f60b9046794_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_a c_b) c_a) (blindT11 c_a c_b))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_54f1a1f4ccdd9e5a_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_a c_b) c_a) (blindN21 c_a c_c))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_54f1a1f4ccdd9e5a_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_a c_b) c_a) (blindT11 c_a c_c))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_45a24ff30581c659_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_a) c_a) (blindN21 c_a c_a))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_45a24ff30581c659_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_a) c_a) (blindT11 c_a c_a))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_62054942f644a51c_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_a) c_a) (blindN21 c_a c_b))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_62054942f644a51c_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_a) c_a) (blindT11 c_a c_b))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_389cbe0f49e0937c_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_a) c_a) (blindN21 c_a c_c))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_389cbe0f49e0937c_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_a) c_a) (blindT11 c_a c_c))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_17bbf6837a83962b_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_b) c_a) (blindN21 c_a c_a))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_17bbf6837a83962b_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_b) c_a) (blindT11 c_a c_a))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_accbd3b69eceb965_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_b) c_a) (blindN21 c_a c_b))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_accbd3b69eceb965_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_b) c_a) (blindT11 c_a c_b))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_d56075d26b7e4662_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_b) c_a) (blindN21 c_a c_c))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_d56075d26b7e4662_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_b) c_a) (blindT11 c_a c_c))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_b8e76d2efa45aa5a_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_c) c_a) (blindN21 c_a c_a))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_b8e76d2efa45aa5a_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_c) c_a) (blindT11 c_a c_a))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_73f8c051a3d6a264_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_c) c_a) (blindN21 c_a c_b))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_73f8c051a3d6a264_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_c) c_a) (blindT11 c_a c_b))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_2c48fd4d8d70ad94_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_c) c_a) (blindN21 c_a c_c))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_2c48fd4d8d70ad94_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_c) c_a) (blindT11 c_a c_c))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_9495b5b1e687a65f_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21) (c_d : Fin 21), c_a = (blindN21 (blindN21 (blindN21 c_b c_c) c_a) (blindN21 c_a c_d))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_9495b5b1e687a65f_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11) (c_d : Fin 11), c_a = (blindT11 (blindT11 (blindT11 c_b c_c) c_a) (blindT11 c_a c_d))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_eb0c246c02d6ebae_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), (blindN21 c_a c_a) = (blindN21 c_a (blindN21 (blindN21 c_a c_a) c_b))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_eb0c246c02d6ebae_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), (blindT11 c_a c_a) = (blindT11 c_a (blindT11 (blindT11 c_a c_a) c_b))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_9759d4748c7fe87f_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), (blindN21 c_a c_b) = (blindN21 c_a (blindN21 (blindN21 c_a c_b) c_a))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_9759d4748c7fe87f_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), (blindT11 c_a c_b) = (blindT11 c_a (blindT11 (blindT11 c_a c_b) c_a))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_ef2a914e65149bb9_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), (blindN21 c_a c_b) = (blindN21 c_a (blindN21 (blindN21 c_a c_b) c_b))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_ef2a914e65149bb9_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), (blindT11 c_a c_b) = (blindT11 c_a (blindT11 (blindT11 c_a c_b) c_b))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_6e899a48564ac32a_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), (blindN21 c_a c_b) = (blindN21 c_a (blindN21 (blindN21 c_a c_b) c_c))) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_6e899a48564ac32a_n11 : SatisfiesLaw1486 blindT11 ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), (blindT11 c_a c_b) = (blindT11 c_a (blindT11 (blindT11 c_a c_b) c_c))) :=
  ⟨blindT11_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_9487d1b57886376f_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21), (blindN21 c_a c_a) = (blindN21 (blindN21 c_a (blindN21 c_a c_a)) c_a)) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_4536ce378e8fda81_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), (blindN21 c_a c_a) = (blindN21 (blindN21 c_b (blindN21 c_a c_a)) c_a)) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_45919802312de727_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), (blindN21 c_a c_b) = (blindN21 (blindN21 c_a (blindN21 c_a c_b)) c_b)) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_2854def7302ecdbd_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), (blindN21 c_a c_b) = (blindN21 (blindN21 c_b (blindN21 c_a c_b)) c_b)) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_5759722bb477e93e_n21 : SatisfiesLaw1486 blindN21 ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), (blindN21 c_a c_b) = (blindN21 (blindN21 c_c (blindN21 c_a c_b)) c_b)) :=
  ⟨blindN21_satisfies_law1486, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_b4d00c0f3a07714a_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_a c_a) ((opMul blindN21) c_a ((opMul blindN21) c_a c_a)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_b4d00c0f3a07714a_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_a c_a) ((opMul blindT11) c_a ((opMul blindT11) c_a c_a)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_58de2a829c5b49bc_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_a c_a) ((opMul blindN21) c_a ((opMul blindN21) c_a c_b)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_58de2a829c5b49bc_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_a c_a) ((opMul blindT11) c_a ((opMul blindT11) c_a c_b)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_50ea3c65f64eecf0_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_a c_a) ((opMul blindN21) c_a ((opMul blindN21) c_b c_a)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_50ea3c65f64eecf0_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_a c_a) ((opMul blindT11) c_a ((opMul blindT11) c_b c_a)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_e09d21288ea58c56_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_a c_a) ((opMul blindN21) c_a ((opMul blindN21) c_b c_b)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_e09d21288ea58c56_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_a c_a) ((opMul blindT11) c_a ((opMul blindT11) c_b c_b)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_21495259942296fb_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_a c_a) ((opMul blindN21) c_a ((opMul blindN21) c_b c_c)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_21495259942296fb_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_a c_a) ((opMul blindT11) c_a ((opMul blindT11) c_b c_c)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_89a474bba46bce4a_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_a c_a)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_89a474bba46bce4a_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_a c_a)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_3325eacb950b7f13_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_a c_b)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_3325eacb950b7f13_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_a c_b)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_83035aa9fa34ba07_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_a c_c)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_83035aa9fa34ba07_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_a c_c)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_bb722a9c61d2cbcb_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_b c_a)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_bb722a9c61d2cbcb_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_b c_a)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_18d3db6bb84f64df_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_b c_b)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_18d3db6bb84f64df_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_b c_b)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_34cacbd8cbd9b971_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_b c_c)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_34cacbd8cbd9b971_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_b c_c)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_1dfc80924aec29b5_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_c c_a)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_1dfc80924aec29b5_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_c c_a)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_bee7e0e594529d09_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_c c_b)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_bee7e0e594529d09_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_c c_b)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_8bc0d09f7eba7d0d_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_c c_c)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_8bc0d09f7eba7d0d_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_c c_c)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_e6536b8a1971e76e_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21) (c_d : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a ((opMul blindN21) c_c c_d)))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_e6536b8a1971e76e_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11) (c_d : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a ((opMul blindT11) c_c c_d)))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_66ed44016bcc16fa_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_a c_a) ((opMul blindN21) c_a c_a))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_66ed44016bcc16fa_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_a c_a) ((opMul blindT11) c_a c_a))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_d7440d19b51788e9_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_a c_a) ((opMul blindN21) c_a c_b))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_d7440d19b51788e9_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_a c_a) ((opMul blindT11) c_a c_b))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_503b60d06b3c15b7_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a c_a))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_503b60d06b3c15b7_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a c_a))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_62cc15a015a231ac_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a c_b))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_62cc15a015a231ac_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a c_b))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_5e5e0bc24b5979a9_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) c_b c_a) ((opMul blindN21) c_a c_c))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_5e5e0bc24b5979a9_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) c_b c_a) ((opMul blindT11) c_a c_c))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_288b49747c28c174_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_a c_b) c_a) ((opMul blindN21) c_a c_a))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨1, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_288b49747c28c174_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_a c_b) c_a) ((opMul blindT11) c_a c_a))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨1, by omega⟩ ⟨5, by omega⟩) (by decide)⟩
theorem task_f0018cc1bd323d6e_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_a c_b) c_a) ((opMul blindN21) c_a c_b))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨1, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_f0018cc1bd323d6e_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_a c_b) c_a) ((opMul blindT11) c_a c_b))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨1, by omega⟩ ⟨5, by omega⟩) (by decide)⟩
theorem task_8493071c271da991_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_a c_b) c_a) ((opMul blindN21) c_a c_c))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_8493071c271da991_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_a c_b) c_a) ((opMul blindT11) c_a c_c))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨1, by omega⟩ ⟨5, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_631e0ac00162f53d_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_b c_a) c_a) ((opMul blindN21) c_a c_a))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨2, by omega⟩) (by decide)⟩
theorem task_631e0ac00162f53d_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_b c_a) c_a) ((opMul blindT11) c_a c_a))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩) (by decide)⟩
theorem task_540cf476377ce43f_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_b c_a) c_a) ((opMul blindN21) c_a c_b))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨2, by omega⟩) (by decide)⟩
theorem task_540cf476377ce43f_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_b c_a) c_a) ((opMul blindT11) c_a c_b))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩) (by decide)⟩
theorem task_b595d4497990a3c1_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_b c_a) c_a) ((opMul blindN21) c_a c_c))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_b595d4497990a3c1_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_b c_a) c_a) ((opMul blindT11) c_a c_c))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_4180e6e48a3321d7_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_b c_c) c_a) ((opMul blindN21) c_a c_a))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨13, by omega⟩) (by decide)⟩
theorem task_4180e6e48a3321d7_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_b c_c) c_a) ((opMul blindT11) c_a c_a))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_5b7e27ae40e9e3c3_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_b c_c) c_a) ((opMul blindN21) c_a c_b))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨13, by omega⟩) (by decide)⟩
theorem task_5b7e27ae40e9e3c3_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_b c_c) c_a) ((opMul blindT11) c_a c_b))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_cb35fd4bf015e98a_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_b c_c) c_a) ((opMul blindN21) c_a c_c))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨13, by omega⟩) (by decide)⟩
theorem task_cb35fd4bf015e98a_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_b c_c) c_a) ((opMul blindT11) c_a c_c))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_0665a4e58c8216cf_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21) (c_d : Fin 21), c_a = ((opMul blindN21) ((opMul blindN21) ((opMul blindN21) c_b c_c) c_a) ((opMul blindN21) c_a c_d))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨13, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_0665a4e58c8216cf_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11) (c_d : Fin 11), c_a = ((opMul blindT11) ((opMul blindT11) ((opMul blindT11) c_b c_c) c_a) ((opMul blindT11) c_a c_d))) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_7f5ff686c88b277a_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21), ((opMul blindN21) c_a c_a) = ((opMul blindN21) c_a ((opMul blindN21) ((opMul blindN21) c_a c_a) c_a))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩) (by decide)⟩
theorem task_cc3407cddc27e6f9_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), ((opMul blindN21) c_a c_a) = ((opMul blindN21) c_a ((opMul blindN21) ((opMul blindN21) c_a c_a) c_b))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_514ad709119d684f_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), ((opMul blindN21) c_a c_b) = ((opMul blindN21) c_a ((opMul blindN21) ((opMul blindN21) c_a c_b) c_a))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_aa79b4014ceaeaaa_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), ((opMul blindN21) c_a c_b) = ((opMul blindN21) c_a ((opMul blindN21) ((opMul blindN21) c_a c_b) c_b))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_5c85c8546d9fe3d3_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), ((opMul blindN21) c_a c_b) = ((opMul blindN21) c_a ((opMul blindN21) ((opMul blindN21) c_a c_b) c_c))) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_c94d7075bd952057_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), ((opMul blindN21) c_a c_a) = ((opMul blindN21) ((opMul blindN21) c_b ((opMul blindN21) c_a c_a)) c_a)) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_c94d7075bd952057_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), ((opMul blindT11) c_a c_a) = ((opMul blindT11) ((opMul blindT11) c_b ((opMul blindT11) c_a c_a)) c_a)) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_faa6c5ba49b153c8_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), ((opMul blindN21) c_a c_b) = ((opMul blindN21) ((opMul blindN21) c_a ((opMul blindN21) c_a c_b)) c_b)) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_faa6c5ba49b153c8_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), ((opMul blindT11) c_a c_b) = ((opMul blindT11) ((opMul blindT11) c_a ((opMul blindT11) c_a c_b)) c_b)) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_16e9d0413720e702_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21), ((opMul blindN21) c_a c_b) = ((opMul blindN21) ((opMul blindN21) c_b ((opMul blindN21) c_a c_b)) c_b)) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_16e9d0413720e702_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11), ((opMul blindT11) c_a c_b) = ((opMul blindT11) ((opMul blindT11) c_b ((opMul blindT11) c_a c_b)) c_b)) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_f79e4ab3b32aef4b_n21 : SatisfiesLaw2126 (opMul blindN21) ∧ ¬ (∀ (c_a : Fin 21) (c_b : Fin 21) (c_c : Fin 21), ((opMul blindN21) c_a c_b) = ((opMul blindN21) ((opMul blindN21) c_c ((opMul blindN21) c_a c_b)) c_b)) :=
  ⟨blindN21_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩
theorem task_f79e4ab3b32aef4b_n11 : SatisfiesLaw2126 (opMul blindT11) ∧ ¬ (∀ (c_a : Fin 11) (c_b : Fin 11) (c_c : Fin 11), ((opMul blindT11) c_a c_b) = ((opMul blindT11) ((opMul blindT11) c_c ((opMul blindT11) c_a c_b)) c_b)) :=
  ⟨blindT11_op_satisfies_law2126, fun h => absurd (h ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩) (by decide)⟩

-- Master bundle confirming all 78 size-21 theorems and 68 size-11 theorems:
#print axioms blindT11_satisfies_law1486
#print axioms blindT11_op_satisfies_law2126
#print axioms blindN21_satisfies_law1486
#print axioms blindN21_op_satisfies_law2126
#print axioms task_5b5cd80367206a5a_n21
#print axioms task_f79e4ab3b32aef4b_n21

end Mettapedia.Validation.SaturatedModels.AsymmetricImages.Discovered78
