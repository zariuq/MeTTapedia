module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedTerms

/-!
# Clocked ground terms numbered

A bijection between the ground terms of the clocked signature and the natural numbers: the five
constants are `0, …, 4`; a term `f(a)` or `f(a, b)` is `5 + 5·k + i`, where `i` numbers the function
symbol and `k` is the number of `a`, or the pairing of the numbers of `a` and `b`. It makes the terms
`Primcodable`, and the constructors primitive recursive on numbers (`code_P`, `code_Sp`, …).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (GroundTerm)

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

def conIndex : Con → ℕ
  | .tt => 0 | .l => 1 | .h0 => 2 | .h1 => 3 | .z => 4

def conOf : ℕ → Con
  | 0 => .tt | 1 => .l | 2 => .h0 | 3 => .h1 | _ => .z

def fnIndex : Fn → ℕ
  | .p => 0 | .step => 1 | .run => 2 | .s => 3 | .sep => 4

def fnOf : ℕ → Fn
  | 0 => .p | 1 => .step | 2 => .run | 3 => .s | _ => .sep

theorem conOf_index (c : Con) : conOf (conIndex c) = c := by cases c <;> rfl
theorem fnOf_index (f : Fn) : fnOf (fnIndex f) = f := by cases f <;> rfl
theorem conIndex_lt (c : Con) : conIndex c < 5 := by cases c <;> decide
theorem fnIndex_lt (f : Fn) : fnIndex f < 5 := by cases f <;> decide

theorem conIndex_of {n : ℕ} (h : n < 5) : conIndex (conOf n) = n := by
  rcases n with _ | _ | _ | _ | _ | n <;> first | rfl | omega

theorem fnIndex_of {n : ℕ} (h : n < 5) : fnIndex (fnOf n) = n := by
  rcases n with _ | _ | _ | _ | _ | n <;> first | rfl | omega

/-- The number of a term. -/
def code : T → ℕ
  | .const c => conIndex c
  | .app f args =>
      match f, args with
      | .p, args => 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0
      | .step, args => 5 + 5 * code (args 0) + 1
      | .run, args => 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2
      | .s, args => 5 + 5 * code (args 0) + 3
      | .sep, args => 5 + 5 * code (args 0) + 4

theorem code_P (a b : T) : code (P a b) = 5 + 5 * Nat.pair (code a) (code b) + 0 := rfl
theorem code_St (a : T) : code (St a) = 5 + 5 * code a + 1 := rfl
theorem code_Rn (a b : T) : code (Rn a b) = 5 + 5 * Nat.pair (code a) (code b) + 2 := rfl
theorem code_Sc (a : T) : code (Sc a) = 5 + 5 * code a + 3 := rfl
theorem code_Sp (a : T) : code (Sp a) = 5 + 5 * code a + 4 := rfl

/-- The term with function symbol number `k`: binary symbols take `a` and `b`, unary ones `c`. -/
def build (k : ℕ) (a b c : T) : T :=
  match k with
  | 0 => P a b
  | 1 => St c
  | 2 => Rn a b
  | 3 => Sc c
  | _ => Sp c

/-- The term of a number. -/
def decode (n : ℕ) : T :=
  if h : n < 5 then .const (conOf n)
  else
    have hk : (n - 5) / 5 < n := by omega
    have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
    have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
    build ((n - 5) % 5) (decode (Nat.unpair ((n - 5) / 5)).1) (decode (Nat.unpair ((n - 5) / 5)).2)
      (decode ((n - 5) / 5))
termination_by n

theorem decode_small {n : ℕ} (h : n < 5) : decode n = .const (conOf n) := by
  rw [decode]; simp [h]

theorem decode_big {n : ℕ} (h : ¬ n < 5) : decode n =
    build ((n - 5) % 5) (decode (Nat.unpair ((n - 5) / 5)).1) (decode (Nat.unpair ((n - 5) / 5)).2)
      (decode ((n - 5) / 5)) := by
  rw [decode]; simp [h]

theorem decode_code (t : T) : decode (code t) = t := by
  induction t with
  | const c => rw [code, decode_small (conIndex_lt c), conOf_index]
  | app f args ih =>
      cases f with
      | p =>
        have e0 := ih 0
        have e1 := ih 1
        show decode (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0) = _
        rw [decode_big (by omega), show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) % 5 = 0 by omega,
          show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) / 5 =
            Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair]
        show P (decode (code (args 0))) (decode (code (args 1))) = _
        rw [e0, e1]
        unfold P
        congr 1
        funext i
        fin_cases i <;> rfl
      | step =>
        have e0 := ih 0
        show decode (5 + 5 * code (args 0) + 1) = _
        rw [decode_big (by omega), show (5 + 5 * code (args 0) + 1 - 5) % 5 = 1 by omega,
          show (5 + 5 * code (args 0) + 1 - 5) / 5 = code (args 0) by omega]
        show St (decode (code (args 0))) = _
        rw [e0]
        unfold St
        congr 1
        funext i
        fin_cases i; rfl
      | run =>
        have e0 := ih 0
        have e1 := ih 1
        show decode (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2) = _
        rw [decode_big (by omega), show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) % 5 = 2 by omega,
          show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) / 5 =
            Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair]
        show Rn (decode (code (args 0))) (decode (code (args 1))) = _
        rw [e0, e1]
        unfold Rn
        congr 1
        funext i
        fin_cases i <;> rfl
      | s =>
        have e0 := ih 0
        show decode (5 + 5 * code (args 0) + 3) = _
        rw [decode_big (by omega), show (5 + 5 * code (args 0) + 3 - 5) % 5 = 3 by omega,
          show (5 + 5 * code (args 0) + 3 - 5) / 5 = code (args 0) by omega]
        show Sc (decode (code (args 0))) = _
        rw [e0]
        unfold Sc
        congr 1
        funext i
        fin_cases i; rfl
      | sep =>
        have e0 := ih 0
        show decode (5 + 5 * code (args 0) + 4) = _
        rw [decode_big (by omega), show (5 + 5 * code (args 0) + 4 - 5) % 5 = 4 by omega,
          show (5 + 5 * code (args 0) + 4 - 5) / 5 = code (args 0) by omega]
        show Sp (decode (code (args 0))) = _
        rw [e0]
        unfold Sp
        congr 1
        funext i
        fin_cases i; rfl

theorem code_decode (n : ℕ) : code (decode n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 5
    · rw [decode_small h]; exact conIndex_of h
    · rw [decode_big h]
      have hk : (n - 5) / 5 < n := by omega
      have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
      have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
      have pair : Nat.pair (Nat.unpair ((n - 5) / 5)).1 (Nat.unpair ((n - 5) / 5)).2 = (n - 5) / 5 :=
        Nat.pair_unpair _
      rcases (show (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 1 ∨ (n - 5) % 5 = 2 ∨ (n - 5) % 5 = 3 ∨
          (n - 5) % 5 = 4 by omega) with hm | hm | hm | hm | hm <;> rw [hm]
      · show code (P _ _) = n
        rw [code_P, ih _ h1, ih _ h2, pair]; omega
      · show code (St _) = n
        rw [code_St, ih _ hk]; omega
      · show code (Rn _ _) = n
        rw [code_Rn, ih _ h1, ih _ h2, pair]; omega
      · show code (Sc _) = n
        rw [code_Sc, ih _ hk]; omega
      · show code (Sp _) = n
        rw [code_Sp, ih _ hk]; omega

/-- Terms and numbers. -/
def termEquiv : T ≃ ℕ where
  toFun := code
  invFun := decode
  left_inv := decode_code
  right_inv := code_decode

instance : Primcodable T := Primcodable.ofEquiv ℕ termEquiv

/-! ## Primitive recursive constructors and destructors -/

theorem primrec_code : Primrec code := Primrec.of_equiv (e := termEquiv)

theorem primrec_decode : Primrec decode := Primrec.of_equiv_symm (e := termEquiv)


theorem eq_decode_of_code {t : T} {n : ℕ} (h : code t = n) : t = decode n := by
  rw [← h, decode_code]

theorem primrec_P : Primrec₂ P := by
  have : Primrec₂ fun a b : T => decode (5 + 5 * Nat.pair (code a) (code b) + 0) :=
    primrec_decode.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂ (Primrec₂.const 5)
      (Primrec.nat_mul.comp₂ (Primrec₂.const 5) (Primrec₂.natPair.comp₂ (primrec_code.comp₂ Primrec₂.left)
        (primrec_code.comp₂ Primrec₂.right)))) (Primrec₂.const 0))
  exact this.of_eq fun a b => (eq_decode_of_code (code_P a b)).symm

theorem primrec_Rn : Primrec₂ Rn := by
  have : Primrec₂ fun a b : T => decode (5 + 5 * Nat.pair (code a) (code b) + 2) :=
    primrec_decode.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_add.comp₂ (Primrec₂.const 5)
      (Primrec.nat_mul.comp₂ (Primrec₂.const 5) (Primrec₂.natPair.comp₂ (primrec_code.comp₂ Primrec₂.left)
        (primrec_code.comp₂ Primrec₂.right)))) (Primrec₂.const 2))
  exact this.of_eq fun a b => (eq_decode_of_code (code_Rn a b)).symm

theorem primrec_unary {k : ℕ} {F : T → T} (hF : ∀ a, code (F a) = 5 + 5 * code a + k) : Primrec F := by
  have : Primrec fun a : T => decode (5 + 5 * code a + k) :=
    primrec_decode.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 5)
      (Primrec.nat_mul.comp (Primrec.const 5) primrec_code)) (Primrec.const k))
  exact this.of_eq fun a => (eq_decode_of_code (hF a)).symm

theorem primrec_St : Primrec St := primrec_unary code_St
theorem primrec_Sc : Primrec Sc := primrec_unary code_Sc
theorem primrec_Sp : Primrec Sp := primrec_unary code_Sp

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses
