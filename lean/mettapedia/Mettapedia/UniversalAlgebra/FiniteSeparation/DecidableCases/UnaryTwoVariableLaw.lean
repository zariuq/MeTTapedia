module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.DecidableCases.UnaryLaw

/-!
# One unary function with a two-variable law `f^m(x) = f^n(y)`

Together with `UnaryLaw` (`f^m(x) = f^n(x)`) and `GroundPresentations` (no law), this decides finite
separation for one unary function with constants and any single universally quantified law:
up to renaming, a mono-unary law is `f^m(x) = f^n(x)` or `f^m(x) = f^n(y)`.

**Theorem** (`monoUnary2_finSep_iff`). `FinSepU2 m n G s t ↔ ¬ DerU2 m n G s t`, for all `m, n`.

Every term `f^j(c i)` with `j ≥ m` is derivably equal to `f^n(c i)` (take `x = f^(j-m)(c i)`,
`y = c i`), so representatives have depth at most `max m n`. The separator is the set of classes
of terms over the occurring constants of depth at most `max m n`: at most `|K| · (max m n + 1)`
elements.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.DecidableCases.UnaryTwoVariableLaw

open DecidableCases.UnaryLaw

def UModels2 {M : Type} (A : UAlg M) (m n : ℕ) (G : List (UT × UT)) : Prop :=
  (∀ x y, A.fn^[m] x = A.fn^[n] y) ∧ ∀ r ∈ G, A.ev r.1 = A.ev r.2

def FinSepU2 (m n : ℕ) (G : List (UT × UT)) (s t : UT) : Prop :=
  ∃ (M : Type) (_ : Finite M) (A : UAlg M), UModels2 A m n G ∧ A.ev s ≠ A.ev t

inductive DerU2 (m n : ℕ) (G : List (UT × UT)) : UT → UT → Prop
  | law (i i' a b : ℕ) : DerU2 m n G (i, a + m) (i', b + n)
  | ax {r : UT × UT} : r ∈ G → DerU2 m n G r.1 r.2
  | refl (t : UT) : DerU2 m n G t t
  | symm {s t : UT} : DerU2 m n G s t → DerU2 m n G t s
  | trans {s t u : UT} : DerU2 m n G s t → DerU2 m n G t u → DerU2 m n G s u
  | congF {s t : UT} : DerU2 m n G s t → DerU2 m n G (s.1, s.2 + 1) (t.1, t.2 + 1)

variable {m n : ℕ} {G : List (UT × UT)}

theorem soundU2 {M : Type} (A : UAlg M) (hA : UModels2 A m n G) {s t : UT}
    (h : DerU2 m n G s t) : A.ev s = A.ev t := by
  induction h with
  | law i i' a b =>
      simp only [UAlg.ev]
      rw [add_comm a m, add_comm b n, Function.iterate_add_apply, Function.iterate_add_apply,
        hA.1]
  | ax hr => exact hA.2 _ hr
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congF _ ih =>
      simp only [UAlg.ev] at ih ⊢
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]

/-- Every term is derivably equal to one of depth at most `max m n`. -/
theorem reduce2 (i j : ℕ) : ∃ j' ≤ max m n, DerU2 m n G (i, j) (i, j') := by
  by_cases hj : j < m
  · exact ⟨j, by omega, DerU2.refl _⟩
  · refine ⟨n, le_max_right _ _, ?_⟩
    have h := DerU2.law (m := m) (n := n) (G := G) i i (j - m) 0
    rw [Nat.sub_add_cancel (by omega), zero_add] at h
    exact h

def setoidU2 (m n : ℕ) (G : List (UT × UT)) : Setoid UT :=
  ⟨DerU2 m n G, ⟨DerU2.refl, DerU2.symm, DerU2.trans⟩⟩

abbrev QU2 (m n : ℕ) (G : List (UT × UT)) := Quotient (setoidU2 m n G)

def clU2 (m n : ℕ) (G : List (UT × UT)) (t : UT) : QU2 m n G := Quotient.mk (setoidU2 m n G) t

def shiftQ2 : QU2 m n G → QU2 m n G :=
  Quotient.map (fun t => (t.1, t.2 + 1)) (fun _ _ h => DerU2.congF h)

theorem shiftQ2_iter (i j : ℕ) : ∀ k, (shiftQ2 (m := m) (n := n) (G := G))^[k] (clU2 m n G (i, j)) =
    clU2 m n G (i, j + k)
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', shiftQ2_iter i j k]
      rfl

section Sep

variable (m n G) (K : Finset ℕ)

abbrev CarU2 := {x : QU2 m n G // ∃ i ∈ K, ∃ j, clU2 m n G (i, j) = x}

theorem carU2_finite : Finite (CarU2 m n G K) := by
  have hfin : (((K : Set ℕ) ×ˢ (Set.Iic (max m n))).image (clU2 m n G)).Finite :=
    ((K.finite_toSet).prod (Set.finite_Iic _)).image _
  have hsub : {x : QU2 m n G | ∃ i ∈ K, ∃ j, clU2 m n G (i, j) = x} ⊆
      ((K : Set ℕ) ×ˢ (Set.Iic (max m n))).image (clU2 m n G) := by
    rintro x ⟨i, hi, j, rfl⟩
    obtain ⟨j', hj', hd⟩ := reduce2 (m := m) (n := n) (G := G) i j
    exact ⟨(i, j'), ⟨hi, hj'⟩, Quotient.sound (s := setoidU2 m n G) (DerU2.symm hd)⟩
  exact (hfin.subset hsub).to_subtype

noncomputable def sepU2 (i0 : ℕ) (hi0 : i0 ∈ K) : UAlg (CarU2 m n G K) where
  cst i := if h : i ∈ K then ⟨clU2 m n G (i, 0), i, h, 0, rfl⟩
    else ⟨clU2 m n G (i0, 0), i0, hi0, 0, rfl⟩
  fn x := ⟨shiftQ2 x.1, by
    obtain ⟨i, hi, j, hj⟩ := x.2
    exact ⟨i, hi, j + 1, by rw [← hj]; rfl⟩⟩

theorem sepU2_iter (i0 : ℕ) (hi0 : i0 ∈ K) (x : CarU2 m n G K) :
    ∀ k, ((sepU2 m n G K i0 hi0).fn^[k] x).1 = shiftQ2^[k] x.1
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← sepU2_iter i0 hi0 x k]
      rfl

theorem sepU2_ev (i0 : ℕ) (hi0 : i0 ∈ K) (t : UT) (ht : t.1 ∈ K) :
    ((sepU2 m n G K i0 hi0).ev t).1 = clU2 m n G t := by
  simp only [UAlg.ev]
  rw [sepU2_iter]
  simp only [sepU2, ht, dite_true]
  rw [shiftQ2_iter, zero_add]

end Sep

/-- The same for the law `f^m(x) = f^n(y)`. -/
theorem monoUnary2_finSep_iff (s t : UT) : FinSepU2 m n G s t ↔ ¬ DerU2 m n G s t := by
  constructor
  · rintro ⟨M, hM, A, hA, hne⟩ hd
    exact hne (soundU2 A hA hd)
  · intro hnd
    let K : Finset ℕ := (s.1 :: t.1 :: G.flatMap fun r => [r.1.1, r.2.1]).toFinset
    have hs : s.1 ∈ K := by simp [K]
    have ht : t.1 ∈ K := by simp [K]
    have hG1 : ∀ r ∈ G, r.1.1 ∈ K := fun r hr => List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)))
    have hG2 : ∀ r ∈ G, r.2.1 ∈ K := fun r hr => List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)))
    have := carU2_finite m n G K
    refine ⟨CarU2 m n G K, inferInstance, sepU2 m n G K s.1 hs, ⟨?_, ?_⟩, ?_⟩
    · intro x y
      apply Subtype.ext
      rw [sepU2_iter, sepU2_iter]
      obtain ⟨i, -, a, ha⟩ := x.2
      obtain ⟨i', -, b, hb⟩ := y.2
      rw [← ha, ← hb, shiftQ2_iter, shiftQ2_iter]
      exact Quotient.sound (s := setoidU2 m n G) (DerU2.law i i' a b)
    · intro r hr
      apply Subtype.ext
      rw [sepU2_ev m n G K s.1 hs _ (hG1 r hr), sepU2_ev m n G K s.1 hs _ (hG2 r hr)]
      exact Quotient.sound (s := setoidU2 m n G) (DerU2.ax hr)
    · intro h
      have h1 := congrArg Subtype.val h
      rw [sepU2_ev m n G K s.1 hs _ hs, sepU2_ev m n G K s.1 hs _ ht] at h1
      exact hnd (Quotient.exact h1)

end Mettapedia.UniversalAlgebra.FiniteSeparation.DecidableCases.UnaryTwoVariableLaw
