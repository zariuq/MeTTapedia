module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics
public import Mathlib.Order.Interval.Finset.Nat

/-!
# One unary function with constants and a law in one variable

Terms `f^j (c i)`, written as pairs `(i, j)`. Laws: the universally quantified identity
`f^m(x) = f^n(x)` with `n < m`, and finitely many ground equations `G`. Query: `s ≠ t`.

**Theorem** (`monoUnary_finSep_iff`). `FinSepU m n G s t ↔ ¬ DerU m n G s t`.

Every term `f^j(c i)` is derivably equal to one with `j < m` (`reduce`). The separator is the
set of derivability classes of terms over the constants `K` that occur in `G`, `s`, `t`; it has
at most `|K| · m` elements, `f` shifts classes, and constants outside `K` are sent to the class
of `s`'s constant. The law holds on every element because every element is a class.

With no nontrivial law (`m = n`), the absolutely free case is the ground theorem
(`DecidableCases.GroundPresentations.ground_finSep_iff`, which has a unary operation). Laws in two variables
(`f^m(x) = f^n(y)`) are in `DecidableCases.UnaryTwoVariableLaw`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.DecidableCases.UnaryLaw

/-- `f^j (c i)` as the pair `(i, j)`. -/
abbrev UT := ℕ × ℕ

structure UAlg (M : Type) where
  cst : ℕ → M
  fn : M → M

def UAlg.ev {M : Type} (A : UAlg M) (t : UT) : M := A.fn^[t.2] (A.cst t.1)

def UModels {M : Type} (A : UAlg M) (m n : ℕ) (G : List (UT × UT)) : Prop :=
  (∀ x, A.fn^[m] x = A.fn^[n] x) ∧ ∀ r ∈ G, A.ev r.1 = A.ev r.2

def FinSepU (m n : ℕ) (G : List (UT × UT)) (s t : UT) : Prop :=
  ∃ (M : Type) (_ : Finite M) (A : UAlg M), UModels A m n G ∧ A.ev s ≠ A.ev t

inductive DerU (m n : ℕ) (G : List (UT × UT)) : UT → UT → Prop
  | law (i k : ℕ) : DerU m n G (i, k + m) (i, k + n)
  | ax {r : UT × UT} : r ∈ G → DerU m n G r.1 r.2
  | refl (t : UT) : DerU m n G t t
  | symm {s t : UT} : DerU m n G s t → DerU m n G t s
  | trans {s t u : UT} : DerU m n G s t → DerU m n G t u → DerU m n G s u
  | congF {s t : UT} : DerU m n G s t → DerU m n G (s.1, s.2 + 1) (t.1, t.2 + 1)

variable {m n : ℕ} {G : List (UT × UT)}

theorem soundU {M : Type} (A : UAlg M) (hA : UModels A m n G) {s t : UT}
    (h : DerU m n G s t) : A.ev s = A.ev t := by
  induction h with
  | law i k =>
      simp only [UAlg.ev]
      rw [add_comm k m, add_comm k n, Function.iterate_add_apply, Function.iterate_add_apply,
        hA.1]
  | ax hr => exact hA.2 _ hr
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congF _ ih =>
      simp only [UAlg.ev] at ih ⊢
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]

/-- Every term is derivably equal to one of depth below `m`. -/
theorem reduce (hnm : n < m) (i : ℕ) : ∀ j, ∃ j' < m, DerU m n G (i, j) (i, j') := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < m
    · exact ⟨j, hj, DerU.refl _⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + m := ⟨j - m, by omega⟩
      obtain ⟨j', hj', hd⟩ := ih (k + n) (by omega)
      exact ⟨j', hj', DerU.trans (DerU.law i k) hd⟩

def setoidU (m n : ℕ) (G : List (UT × UT)) : Setoid UT :=
  ⟨DerU m n G, ⟨DerU.refl, DerU.symm, DerU.trans⟩⟩

abbrev QU (m n : ℕ) (G : List (UT × UT)) := Quotient (setoidU m n G)

def clU (m n : ℕ) (G : List (UT × UT)) (t : UT) : QU m n G := Quotient.mk (setoidU m n G) t

def shiftQ : QU m n G → QU m n G :=
  Quotient.map (fun t => (t.1, t.2 + 1)) (fun _ _ h => DerU.congF h)

theorem shiftQ_iter (i j : ℕ) : ∀ k, (shiftQ (m := m) (n := n) (G := G))^[k] (clU m n G (i, j)) =
    clU m n G (i, j + k)
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', shiftQ_iter i j k]
      rfl

section Sep

variable (m n G) (K : Finset ℕ)

/-- Classes of terms over the constants in `K`. -/
abbrev CarU := {x : QU m n G // ∃ i ∈ K, ∃ j, clU m n G (i, j) = x}

theorem carU_finite (hnm : n < m) : Finite (CarU m n G K) := by
  have hfin : (((K : Set ℕ) ×ˢ (Set.Iio m)).image (clU m n G)).Finite :=
    ((K.finite_toSet).prod (Set.finite_Iio m)).image _
  have hsub : {x : QU m n G | ∃ i ∈ K, ∃ j, clU m n G (i, j) = x} ⊆
      ((K : Set ℕ) ×ˢ (Set.Iio m)).image (clU m n G) := by
    rintro x ⟨i, hi, j, rfl⟩
    obtain ⟨j', hj', hd⟩ := reduce (G := G) hnm i j
    exact ⟨(i, j'), ⟨hi, hj'⟩, Quotient.sound (s := setoidU m n G) (DerU.symm hd)⟩
  exact (hfin.subset hsub).to_subtype

noncomputable def sepU (i0 : ℕ) (hi0 : i0 ∈ K) : UAlg (CarU m n G K) where
  cst i := if h : i ∈ K then ⟨clU m n G (i, 0), i, h, 0, rfl⟩ else ⟨clU m n G (i0, 0), i0, hi0, 0, rfl⟩
  fn x := ⟨shiftQ x.1, by
    obtain ⟨i, hi, j, hj⟩ := x.2
    exact ⟨i, hi, j + 1, by rw [← hj]; rfl⟩⟩

theorem sepU_iter (i0 : ℕ) (hi0 : i0 ∈ K) (x : CarU m n G K) :
    ∀ k, ((sepU m n G K i0 hi0).fn^[k] x).1 = shiftQ^[k] x.1
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← sepU_iter i0 hi0 x k]
      rfl

theorem sepU_ev (i0 : ℕ) (hi0 : i0 ∈ K) (t : UT) (ht : t.1 ∈ K) :
    ((sepU m n G K i0 hi0).ev t).1 = clU m n G t := by
  simp only [UAlg.ev]
  rw [sepU_iter]
  simp only [sepU, ht, dite_true]
  rw [shiftQ_iter, zero_add]

end Sep

/-- For the law `f^m x = f^n x` with `n < m` and finitely many ground equations, a finite model
separates `s` and `t` exactly if they are not derivably equal. -/
theorem monoUnary_finSep_iff (hnm : n < m) (s t : UT) :
    FinSepU m n G s t ↔ ¬ DerU m n G s t := by
  constructor
  · rintro ⟨M, hM, A, hA, hne⟩ hd
    exact hne (soundU A hA hd)
  · intro hnd
    let K : Finset ℕ := (s.1 :: t.1 :: G.flatMap fun r => [r.1.1, r.2.1]).toFinset
    have hs : s.1 ∈ K := by simp [K]
    have ht : t.1 ∈ K := by simp [K]
    have hG1 : ∀ r ∈ G, r.1.1 ∈ K := fun r hr => List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)))
    have hG2 : ∀ r ∈ G, r.2.1 ∈ K := fun r hr => List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)))
    have := carU_finite m n G K hnm
    refine ⟨CarU m n G K, inferInstance, sepU m n G K s.1 hs, ⟨?_, ?_⟩, ?_⟩
    · intro x
      apply Subtype.ext
      rw [sepU_iter, sepU_iter]
      obtain ⟨i, -, j, hj⟩ := x.2
      rw [← hj, shiftQ_iter, shiftQ_iter]
      exact Quotient.sound (s := setoidU m n G) (DerU.law i j)
    · intro r hr
      apply Subtype.ext
      rw [sepU_ev m n G K s.1 hs _ (hG1 r hr), sepU_ev m n G K s.1 hs _ (hG2 r hr)]
      exact Quotient.sound (s := setoidU m n G) (DerU.ax hr)
    · intro h
      have h1 := congrArg Subtype.val h
      rw [sepU_ev m n G K s.1 hs _ hs, sepU_ev m n G K s.1 hs _ ht] at h1
      exact hnd (Quotient.exact h1)

end Mettapedia.UniversalAlgebra.FiniteSeparation.DecidableCases.UnaryLaw
