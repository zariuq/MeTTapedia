module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Terms
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List

/-!
# Coding magma terms by numbers

`encodeTerm` sends variable `n` to `2 n` and the product of `a` and `b` to `2 p + 1`, where `p` is
the `Nat.pair` of their codes. It is a bijection between magma terms and natural numbers with
inverse `decodeTerm`. So `MagmaTerm` is a `Primcodable` type, and its two constructors are primitive
recursive (`primrec_term_var`, `primrec_term_ap`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Coding

/-! ## The coding -/

/-- Explicit Gödel numbering of magma terms into `ℕ`. -/
def encodeTerm : MagmaTerm → ℕ
  | .var n => 2 * n
  | .ap a b => 2 * Nat.pair (encodeTerm a) (encodeTerm b) + 1

/-- Explicit structural decoder `ℕ → Option MagmaTerm` (total; returns `some` on every `ℕ`). -/
def decodeTerm : ℕ → Option MagmaTerm :=
  Nat.strongRec fun k ih =>
    if h : k % 2 = 0 then
      some (.var (k / 2))
    else
      have h1 : (Nat.unpair (k / 2)).1 < k := by
        have hle := Nat.unpair_left_le (k / 2)
        omega
      have h2 : (Nat.unpair (k / 2)).2 < k := by
        have hle := Nat.unpair_right_le (k / 2)
        omega
      match ih (Nat.unpair (k / 2)).1 h1, ih (Nat.unpair (k / 2)).2 h2 with
      | some a, some b => some (.ap a b)
      | _, _ => none

theorem decodeTerm_even (n : ℕ) : decodeTerm (2 * n) = some (.var n) := by
  rw [decodeTerm, Nat.strongRec]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [hmod, hdiv]

theorem decodeTerm_odd (m : ℕ) :
    decodeTerm (2 * m + 1) =
      match decodeTerm (Nat.unpair m).1, decodeTerm (Nat.unpair m).2 with
      | some a, some b => some (.ap a b)
      | _, _ => none := by
  rw [decodeTerm, Nat.strongRec]
  have hmod : ¬ (2 * m + 1) % 2 = 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [dite_eq_right hmod, hdiv]
  rfl

theorem decodeTerm_encodeTerm : ∀ t : MagmaTerm, decodeTerm (encodeTerm t) = some t
  | .var n => by simp [encodeTerm, decodeTerm_even]
  | .ap a b => by
      simp only [encodeTerm, decodeTerm_odd, Nat.unpair_pair,
        decodeTerm_encodeTerm a, decodeTerm_encodeTerm b]

theorem decodeTerm_isSome : ∀ k : ℕ, ∃ t : MagmaTerm, decodeTerm k = some t := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      by_cases hmod : k % 2 = 0
      · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
        exact ⟨.var n, decodeTerm_even n⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        have h1 : (Nat.unpair m).1 < 2 * m + 1 := by
          have := Nat.unpair_left_le m; omega
        have h2 : (Nat.unpair m).2 < 2 * m + 1 := by
          have := Nat.unpair_right_le m; omega
        obtain ⟨a, ha⟩ := ih _ h1
        obtain ⟨b, hb⟩ := ih _ h2
        exact ⟨.ap a b, by rw [decodeTerm_odd, ha, hb]⟩

theorem encodeTerm_of_decodeTerm : ∀ k : ℕ, ∀ t : MagmaTerm, decodeTerm k = some t → encodeTerm t = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro t ht
      by_cases hmod : k % 2 = 0
      · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
        rw [decodeTerm_even] at ht
        cases Option.some.inj ht
        rfl
      · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        rw [decodeTerm_odd] at ht
        have h1 : (Nat.unpair m).1 < 2 * m + 1 := by have := Nat.unpair_left_le m; omega
        have h2 : (Nat.unpair m).2 < 2 * m + 1 := by have := Nat.unpair_right_le m; omega
        obtain ⟨a, ha⟩ := decodeTerm_isSome (Nat.unpair m).1
        obtain ⟨b, hb⟩ := decodeTerm_isSome (Nat.unpair m).2
        rw [ha, hb] at ht
        cases Option.some.inj ht
        simp only [encodeTerm, ih _ h1 a ha, ih _ h2 b hb, Nat.pair_unpair]

/-- Explicit `Encodable MagmaTerm` instance via `encodeTerm` / `decodeTerm`. -/
instance instEncodableMT : Encodable MagmaTerm where
  encode := encodeTerm
  decode := decodeTerm
  encodek := decodeTerm_encodeTerm

/-- Explicit `Primcodable MagmaTerm` instance whose coding is literally `encodeTerm` / `decodeTerm`. -/
instance instPrimcodableMT : Primcodable MagmaTerm where
  prim := by
    have hfun : (fun k : ℕ => Encodable.encode (decodeTerm k)) = fun k => k + 1 := by
      funext k
      obtain ⟨t, ht⟩ := decodeTerm_isSome k
      rw [ht]
      show encodeTerm t + 1 = k + 1
      rw [encodeTerm_of_decodeTerm k t ht]
    change Nat.Primrec (fun k : ℕ => Encodable.encode (decodeTerm k))
    rw [hfun]
    exact Nat.Primrec.succ

theorem primrec_term_var : Primrec MagmaTerm.var := by
  rw [← Primrec.encode_iff]
  show Primrec (fun n : ℕ => encodeTerm (.var n))
  simpa [encodeTerm] using Primrec.nat_mul.comp (Primrec.const 2) Primrec.id

theorem primrec_term_ap : Primrec₂ MagmaTerm.ap := by
  rw [Primrec₂, ← Primrec.encode_iff]
  show Primrec (fun p : MagmaTerm × MagmaTerm => encodeTerm (.ap p.1 p.2))
  have h1 : Primrec (fun p : MagmaTerm × MagmaTerm => encodeTerm p.1) :=
    Primrec.encode.comp Primrec.fst
  have h2 : Primrec (fun p : MagmaTerm × MagmaTerm => encodeTerm p.2) :=
    Primrec.encode.comp Primrec.snd
  have hpair : Primrec (fun p : MagmaTerm × MagmaTerm => Nat.pair (encodeTerm p.1) (encodeTerm p.2)) :=
    Primrec.encode.comp (h1.pair h2)
  simpa [encodeTerm] using
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hpair)

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Coding
