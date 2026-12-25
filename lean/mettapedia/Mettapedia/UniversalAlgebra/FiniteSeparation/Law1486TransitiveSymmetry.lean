module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# No finite model of law 1486 has a transitive group of automorphisms

Law 1486 of the Equational Theories Project is `x = (y ◇ x) ◇ (x ◇ (z ◇ z))`, and law 2126 is its
mirror image.

* `no_exact_square`: in a finite group with more than one element no set `F` has a unique product
  decomposition `g = f f'` of every element with both factors in `F`. Such a set gives a directed
  graph with exactly one walk of length two between any two points. Its adjacency matrix has
  constant diagonal, and its square is the all-ones matrix; a trace argument excludes this
  (`diagonal_obstruction`).
* `no_invariant_1486`: so no operation on such a group that is invariant under left translations
  satisfies law 1486.
* `no_transitive_1486`, `no_transitive_2126`: the same for every finite magma with more than one
  element whose automorphisms act transitively.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Law1486TransitiveSymmetry

open Matrix

/-- A square root of the all-ones matrix cannot have constant Boolean
diagonal in dimension greater than one. -/
theorem diagonal_obstruction {ι : Type*} [Fintype ι] [Nontrivial ι]
    (A : Matrix ι ι ℤ) (hs : A * A = Matrix.of (fun _ _ => (1 : ℤ)))
    (hd : (∀ x, A x x = 0) ∨ (∀ x, A x x = 1)) : False := by
  classical
  let J : Matrix ι ι ℤ := Matrix.of (fun _ _ => 1)
  have hc : A * J = J * A := by
    change A * A = J at hs
    rw [← hs, Matrix.mul_assoc]
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let k := (J * A) i i
  have ha : A * J = k • J := by
    ext x y
    have hh := congrArg (fun M : Matrix ι ι ℤ => M x i) hc
    simpa [k, J, Matrix.mul_apply] using hh
  have hj : J * A = k • J := hc.symm.trans ha
  have hsq : J * J = k • k • J := by
    calc
      J * J = (A * A) * J := by rw [hs]
      _ = _ := by rw [Matrix.mul_assoc, ha, Matrix.mul_smul, ha]
  have hnil : IsNilpotent (k • A - J) := by
    refine ⟨2, ?_⟩
    change A * A = J at hs
    rw [pow_two, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, hs, ha, hj, hsq, sub_self]
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have nj : J.trace = (Fintype.card ι : ℤ) := by simp [Matrix.trace, J]
  rw [trace_sub, trace_smul, smul_eq_mul, nj] at ht
  have hn : (1 : ℤ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
  rcases hd with hd | hd
  · have h : A.trace = 0 := by simp [Matrix.trace, hd]
    rw [h, mul_zero] at ht
    omega
  · have h : A.trace = (Fintype.card ι : ℤ) := by simp [Matrix.trace, hd]
    rw [h, ← sub_one_mul] at ht
    have hk : k = 1 := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (by omega))
    have hh := congrArg (fun M : Matrix ι ι ℤ => M i i) hsq
    simp [J, Matrix.mul_apply, hk] at hh
    omega

variable {G : Type*} [Group G]

/-- Every element has exactly one decomposition as a product of two
members of the same subset. -/
def ExactSquare (F : Set G) : Prop :=
  Function.Bijective (fun p : F × F => p.1.val * p.2.val)

theorem no_exact_square [Finite G] [Nontrivial G] (F : Set G) : ¬ ExactSquare F := by
  classical
  let _ := Fintype.ofFinite G
  intro h
  let A : Matrix G G ℤ := Matrix.of (fun x y => if x⁻¹ * y ∈ F then 1 else 0)
  apply diagonal_obstruction A
  · ext x y
    obtain ⟨⟨a,b⟩, hab⟩ := h.2 (x⁻¹ * y)
    change a.val * b.val = x⁻¹ * y at hab
    rw [Matrix.mul_apply, Finset.sum_eq_single (x * a.val)]
    · have h2 : (x * a.val)⁻¹ * y = b.val := by
        rw [_root_.mul_inv_rev, mul_assoc, ← hab, inv_mul_cancel_left]
      simp only [A, Matrix.of_apply, inv_mul_cancel_left, h2, ite_eq_left a.property, ite_eq_left b.property, one_mul]
    · intro z _ hne
      by_cases hl : x⁻¹ * z ∈ F
      · by_cases hr : z⁻¹ * y ∈ F
        · have e : ((⟨x⁻¹ * z, hl⟩, ⟨z⁻¹ * y, hr⟩) : F × F) = (a,b) := by
            apply h.1
            change (x⁻¹ * z) * (z⁻¹ * y) = a.val * b.val
            rw [hab, mul_assoc, mul_inv_cancel_left]
          have he : x⁻¹ * z = a.val := congrArg (fun p : F × F => p.1.val) e
          exact (hne (by rw [← he, mul_inv_cancel_left])).elim
        · simp [A, hr]
      · simp [A, hl]
    · simp
  · by_cases hi : (1 : G) ∈ F
    · right; simp [A, hi]
    · left; simp [A, hi]

def LeftInvariant (m : G → G → G) : Prop :=
  ∀ a x y, m (a * x) (a * y) = a * m x y

def Law1486 {A : Type*} (m : A → A → A) : Prop :=
  ∀ x y z, m (m y x) (m x (m z z)) = x

/-- Left equivariance turns the law into a factorization identity.
No finiteness assumption enters here. -/
theorem square_of_invariant (m : G → G → G) (inv : LeftInvariant m)
    (law : Law1486 m) : ExactSquare (Set.range (m 1)) := by
  let f := m 1
  let g := fun u => (f u)⁻¹ * u
  have formula (x y : G) : m x y = x * f (x⁻¹ * y) := by
    simpa [f] using inv x 1 (x⁻¹ * y)
  have project (u w : G) : f (g u * f w) = g u := by
    let z := w * (f 1)⁻¹
    have hz : m z z = w := by rw [formula]; simp [z]
    have hu : m u⁻¹ 1 = (g u)⁻¹ := by rw [formula]; simp [g]
    have h := law 1 u⁻¹ z
    rw [hu, hz, formula (g u)⁻¹, inv_inv] at h
    exact inv_mul_eq_one.mp h |>.symm
  have fst (v w : G) : f (f v * f w) = f v := by
    have r : g (g 1 * f v) = f v := by
      change (f (g 1 * f v))⁻¹ * (g 1 * f v) = f v
      rw [project, inv_mul_cancel_left]
    simpa only [r] using project (g 1 * f v) w
  have take (a b : Set.range f) : f (a.val * b.val) = a.val := by
    obtain ⟨_, v, rfl⟩ := a
    obtain ⟨_, w, rfl⟩ := b
    exact fst v w
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    change a.val * b.val = c.val * d.val at he
    have h : a = c := Subtype.ext ((take a b).symm.trans ((congrArg f he).trans (take c d)))
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  · intro u
    exact ⟨(⟨f u, u, rfl⟩, ⟨g u, g u * f 1, project u 1⟩), mul_inv_cancel_left (f u) u⟩

theorem no_invariant_1486 [Finite G] [Nontrivial G] (m : G → G → G)
    (inv : LeftInvariant m) : ¬ Law1486 m :=
  fun law => no_exact_square _ (square_of_invariant m inv law)

section General
variable {A : Type*}

/-- On a nontrivial finite carrier a symmetry of a law-1486 magma
cannot move an arbitrary point to an arbitrary other point. Even allowing
all endomorphisms instead of just automorphisms does not help. -/
theorem no_transitive_1486 [Finite A] [Nontrivial A] (m : A → A → A)
    (law : Law1486 m) :
    ¬ ∀ a b, ∃ f : A → A, f a = b ∧ ∀ x y, f (m x y) = m (f x) (f y) := by
  classical
  let _ := Fintype.ofFinite A
  intro move
  have central (x y z : A) : m (m y x) (m x z) = x := by
    obtain ⟨f, hf, hp⟩ := move (m x x) z
    rw [← hf, hp]
    exact law x y (f x)
  let R (x y : A) := ∃ z, m x z = y
  let B : Matrix A A ℤ := Matrix.of (fun x y => if R x y then 1 else 0)
  apply diagonal_obstruction B
  · ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (m x y)]
    · have h₁ : R x (m x y) := ⟨y, rfl⟩
      have h₂ : R (m x y) y := ⟨m y y, central y x y⟩
      simp [B, h₁, h₂]
    · intro z _ hne
      by_cases hl : R x z
      · have hr : ¬ R z y := by
          obtain ⟨u, hu⟩ := hl
          rintro ⟨v, hv⟩
          have hx : m (m x x) z = x := by rw [← hu, central]
          exact hne (by simpa only [hx, hv] using (central z (m x x) v).symm)
        simp [B, hr]
      · simp [B, hl]
    · simp
  · by_cases h : ∃ x, R x x
    · obtain ⟨x, y, hxy⟩ := h
      right
      intro z
      obtain ⟨f, hf, hp⟩ := move x z
      have hz : R z z := ⟨f y, by rw [← hf, ← hp, hxy]⟩
      simp [B, hz]
    · left
      intro z
      have hz : ¬ R z z := fun hz => h ⟨z, hz⟩
      simp [B, hz]

end General

/-- Reversing the arguments transports the obstruction to the dual law. -/
theorem no_transitive_2126 {A : Type*} [Finite A] [Nontrivial A]
    (m : A → A → A) (law : ∀ x y z, m (m (m z z) x) (m x y) = x) :
    ¬ ∀ a b, ∃ f : A → A, f a = b ∧ ∀ x y, f (m x y) = m (f x) (f y) := by
  intro act
  apply no_transitive_1486 (fun x y => m y x) law
  intro a b
  obtain ⟨f, hf, hm⟩ := act a b
  exact ⟨f, hf, fun x y => hm y x⟩

/-- Nontriviality cannot be dropped. -/
theorem singleton_square [Subsingleton G] : ExactSquare (Set.univ : Set G) := by
  constructor
  · intro a b _; exact Subsingleton.elim _ _
  · intro u; exact ⟨(⟨1, Set.mem_univ _⟩, ⟨u, Set.mem_univ _⟩), one_mul u⟩

/-- Conversely an exact square produces a left-equivariant operation:
take the first factor of the displacement from x to y. -/
theorem invariant_of_square (F : Set G) (h : ExactSquare F) :
    ∃ m : G → G → G, LeftInvariant m ∧ Law1486 m := by
  let e : (F × F) ≃ G := Equiv.ofBijective _ h
  let first (u : G) := (e.symm u).1.val
  let m (x y : G) := x * first (x⁻¹ * y)
  have pick (a b : F) : first (a.val * b.val) = a.val := by
    change (e.symm (e (a, b))).1.val = a.val
    rw [e.symm_apply_apply]
  have follow (x y z : G) : m (m y x) (m x z) = x := by
    let a := (e.symm (y⁻¹ * x)).1
    let b := (e.symm (y⁻¹ * x)).2
    let c := (e.symm (x⁻¹ * z)).1
    have hab : a.val * b.val = y⁻¹ * x := e.apply_symm_apply _
    have hb : (m y x) * b.val = x := by
      change y * a.val * b.val = x
      rw [mul_assoc, hab, mul_inv_cancel_left]
    have hx : (m y x)⁻¹ * x = b.val := by
      exact (inv_mul_eq_iff_eq_mul.mpr hb.symm)
    change m y x * first ((m y x)⁻¹ * (x * c.val)) = x
    rw [← mul_assoc, hx, pick, hb]
  refine ⟨m, ?_, fun x y z => follow x y (m z z)⟩
  intro a x y
  simp [m, _root_.mul_inv_rev, mul_assoc]

end Mettapedia.UniversalAlgebra.FiniteSeparation.Law1486TransitiveSymmetry
