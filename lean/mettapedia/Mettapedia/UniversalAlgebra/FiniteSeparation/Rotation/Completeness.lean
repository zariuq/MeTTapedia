module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Basics
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryConstantFree
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.MirrorAndRotation
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Substitution

/-!
# Equational deduction with rotation

`Rotates E` adds one rule to Birkhoff's rules for the laws `E`: from `F[x₀ := G] ≈ x₀` conclude
`G[x₀ := F] ≈ x₀`. The other variables of `F` and `G` are parameters. The rule holds in every finite
magma, because there a left inverse is an inverse, and fails in some infinite ones.

* `rotates_iff`: the calculus derives exactly what holds in every magma that satisfies `E` and in
  which a unary polynomial function with a left inverse among these functions has it as an inverse
  (`DedekindFinite`).
* `not_finSepM_of_rotates`: what it derives holds in all finite models of `E`.

`Rotation.Incompleteness` shows that it does not derive all of that, and that this cannot be
repaired.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Rotation

open Magma Encodings.BinaryConstantFree

/-! ## 1. The calculus and its models -/

/-- The substitution of `s` for the variable `x`. -/
def one (x : ℕ) (s : MagmaTerm) : ℕ → MagmaTerm := Function.update MagmaTerm.var x s

/-- Birkhoff's rules and rotation at the variable `0`. -/
inductive Rotates (E : List (MagmaTerm × MagmaTerm)) : MagmaTerm → MagmaTerm → Prop
  | ax {r : MagmaTerm × MagmaTerm} : r ∈ E → Rotates E r.1 r.2
  | refl (t : MagmaTerm) : Rotates E t t
  | symm {s t : MagmaTerm} : Rotates E s t → Rotates E t s
  | trans {s t u : MagmaTerm} : Rotates E s t → Rotates E t u → Rotates E s u
  | cong {a a' b b' : MagmaTerm} : Rotates E a a' → Rotates E b b' → Rotates E (.ap a b) (.ap a' b')
  | subst (σ : ℕ → MagmaTerm) {s t : MagmaTerm} : Rotates E s t → Rotates E (s.subst σ) (t.subst σ)
  | rotate (F G : MagmaTerm) :
      Rotates E (F.subst (one 0 G)) (.var 0) → Rotates E (G.subst (one 0 F)) (.var 0)

theorem Rotates.of_derives {E : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : Derives E s t) : Rotates E s t := by
  induction h with
  | ax hr σ => exact .subst σ (.ax hr)
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | cong _ _ ih ih' => exact .cong ih ih'

/-- The value of `t` at `a` for variable `0`; the other variables are parameters. -/
def poly {M : Type} (op : M → M → M) (γ : ℕ → M) (t : MagmaTerm) (a : M) : M :=
  t.eval op (Function.update γ 0 a)

/-- No unary polynomial function has a left inverse of this kind without being invertible. -/
def DedekindFinite {M : Type} (op : M → M → M) : Prop :=
  ∀ (γ : ℕ → M) (F G : MagmaTerm), (∀ a, poly op γ F (poly op γ G a) = a) →
    ∀ a, poly op γ G (poly op γ F a) = a

theorem dedekindFinite_of_finite {M : Type} [Finite M] (op : M → M → M) : DedekindFinite op := by
  intro γ F G h a
  have injective : Function.Injective (poly op γ G) := Function.LeftInverse.injective h
  obtain ⟨b, rfl⟩ := Finite.surjective_of_injective injective a
  rw [h]

theorem eval_subst_one {M : Type} (op : M → M → M) (γ : ℕ → M) (s t : MagmaTerm) :
    (t.subst (one 0 s)).eval op γ = poly op γ t (s.eval op γ) := by
  rw [eval_subst, poly]
  congr 1
  funext n
  by_cases h : n = 0
  · subst h; simp [one]
  · simp [one, h, MagmaTerm.eval]

theorem Rotates.sound {E : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : Rotates E s t) {M : Type}
    (op : M → M → M) (models : MModels op E) (finite : DedekindFinite op) :
    ∀ γ : ℕ → M, s.eval op γ = t.eval op γ := by
  induction h with
  | ax hr => exact fun γ => models _ hr γ
  | refl => exact fun _ => rfl
  | symm _ ih => exact fun γ => (ih γ).symm
  | trans _ _ ih ih' => exact fun γ => (ih γ).trans (ih' γ)
  | cong _ _ ih ih' => intro γ; simp only [MagmaTerm.eval, ih, ih']
  | subst σ _ ih => intro γ; rw [eval_subst, eval_subst, ih]
  | rotate F G _ ih =>
    intro γ
    have key := finite γ F G (fun a => by
      have := ih (Function.update γ 0 a)
      rw [eval_subst_one] at this
      simpa [poly, MagmaTerm.eval, Function.update_idem] using this) (γ 0)
    rw [eval_subst_one]
    simpa [poly, MagmaTerm.eval, Function.update_eq_self] using key

theorem not_finSepM_of_rotates {E : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : Rotates E s t) :
    ¬ FinSepM E s t := by
  rintro ⟨M, finite, op, models, γ, ne⟩
  exact ne (h.sound op models (dedekindFinite_of_finite op) γ)

/-! ## 2. Completeness -/

theorem subst_subst (σ τ : ℕ → MagmaTerm) (t : MagmaTerm) :
    (t.subst σ).subst τ = t.subst fun n => (σ n).subst τ := by
  induction t with
  | var n => rfl
  | ap a b iha ihb => simp only [MagmaTerm.subst, iha, ihb]

theorem exists_bound (t : MagmaTerm) :
    ∃ N, ∀ σ τ : ℕ → MagmaTerm, (∀ n < N, σ n = τ n) → t.subst σ = t.subst τ := by
  induction t with
  | var n => exact ⟨n + 1, fun _ _ h => h n (Nat.lt_succ_self n)⟩
  | ap a b iha ihb =>
    obtain ⟨N, hN⟩ := iha
    obtain ⟨N', hN'⟩ := ihb
    refine ⟨max N N', fun σ τ h => ?_⟩
    simp only [MagmaTerm.subst]
    rw [hN σ τ fun n hn => h n (lt_of_lt_of_le hn (le_max_left _ _)),
      hN' σ τ fun n hn => h n (lt_of_lt_of_le hn (le_max_right _ _))]

/-- Rotation at any variable. -/
theorem Rotates.rotateAt {E : List (MagmaTerm × MagmaTerm)} (x : ℕ) (F G : MagmaTerm)
    (h : Rotates E (F.subst (one x G)) (.var x)) : Rotates E (G.subst (one x F)) (.var x) := by
  let π : ℕ → MagmaTerm := fun n => .var (Equiv.swap 0 x n)
  have moved : ∀ A B : MagmaTerm, (A.subst π).subst (one 0 (B.subst π)) = (A.subst (one x B)).subst π := by
    intro A B
    rw [subst_subst, subst_subst]
    congr 1
    funext n
    by_cases hx : n = x
    · subst hx; simp [π, one, MagmaTerm.subst]
    · have : Equiv.swap 0 x n ≠ 0 := fun h0 =>
        hx ((Equiv.swap_apply_eq_iff.mp h0).trans (Equiv.swap_apply_left 0 x))
      simp [π, one, MagmaTerm.subst, hx, this]
  have twice : ∀ A : MagmaTerm, (A.subst π).subst π = A := by
    intro A
    rw [subst_subst]
    exact (congrArg A.subst (funext fun n => by simp [π, MagmaTerm.subst])).trans (subst_var A)
  have first := h.subst π
  rw [← moved] at first
  have turned := (Rotates.rotate (F.subst π) (G.subst π)
    (by simpa [π, MagmaTerm.subst] using first)).subst π
  rw [moved, twice] at turned
  simpa [π, MagmaTerm.subst] using turned

def rotatesSetoid (E : List (MagmaTerm × MagmaTerm)) : Setoid MagmaTerm :=
  ⟨Rotates E, Rotates.refl, Rotates.symm, Rotates.trans⟩

/-- The terms modulo the equations of the calculus. -/
def TermModel (E : List (MagmaTerm × MagmaTerm)) : Type := Quotient (rotatesSetoid E)

namespace TermModel

variable (E : List (MagmaTerm × MagmaTerm))

def op : TermModel E → TermModel E → TermModel E :=
  Quotient.map₂ MagmaTerm.ap fun _ _ ha _ _ hb => Rotates.cong ha hb

def cls (t : MagmaTerm) : TermModel E := Quotient.mk (rotatesSetoid E) t

theorem eval (σ : ℕ → MagmaTerm) (t : MagmaTerm) :
    t.eval (op E) (fun n => cls E (σ n)) = cls E (t.subst σ) := by
  induction t with
  | var n => rfl
  | ap a b iha ihb => simp only [MagmaTerm.eval, iha, ihb, MagmaTerm.subst]; rfl

theorem exists_terms (γ : ℕ → TermModel E) : ∃ r : ℕ → MagmaTerm, (fun n => cls E (r n)) = γ :=
  ⟨fun n => (γ n).out, funext fun _ => Quotient.out_eq _⟩

theorem models : MModels (op E) E := by
  intro e he γ
  obtain ⟨r, rfl⟩ := exists_terms E γ
  rw [eval, eval]
  exact Quotient.sound (Rotates.subst r (Rotates.ax he))

theorem poly_cls (r : ℕ → MagmaTerm) (F a : MagmaTerm) :
    poly (op E) (fun n => cls E (r n)) F (cls E a) = cls E (F.subst (Function.update r 0 a)) := by
  rw [← eval, poly]
  congr 1
  funext n
  by_cases h : n = 0
  · subst h; simp
  · simp [h]

theorem dedekindFinite : DedekindFinite (op E) := by
  intro γ F G h a
  obtain ⟨r, rfl⟩ := exists_terms E γ
  induction a using Quotient.ind with
  | _ a =>
  obtain ⟨NF, hNF⟩ := exists_bound F
  obtain ⟨NG, hNG⟩ := exists_bound G
  choose B hB using fun n => exists_bound (r n)
  -- a variable that no parameter contains
  let z := (Finset.range (max NF NG)).sup B
  have fresh : ∀ n < max NF NG, ∀ s : MagmaTerm, (r n).subst (one z s) = r n := by
    intro n hn s
    have low : B n ≤ z := Finset.le_sup (f := B) (Finset.mem_range.mpr hn)
    calc (r n).subst (one z s) = (r n).subst .var := hB n _ _ fun m hm => by
          simp [one, (lt_of_lt_of_le hm low).ne]
      _ = r n := subst_var _
  let F' := F.subst (Function.update r 0 (.var z))
  let G' := G.subst (Function.update r 0 (.var z))
  have plugged : ∀ (A : MagmaTerm) (N : ℕ), N ≤ max NF NG →
      (∀ σ τ : ℕ → MagmaTerm, (∀ n < N, σ n = τ n) → A.subst σ = A.subst τ) → ∀ s,
      (A.subst (Function.update r 0 (.var z))).subst (one z s) = A.subst (Function.update r 0 s) := by
    intro A N hN hA s
    rw [subst_subst]
    refine hA _ _ fun n hn => ?_
    by_cases h0 : n = 0
    · subst h0; simp [MagmaTerm.subst, one]
    · simpa [h0] using fresh n (lt_of_lt_of_le hn hN) s
  have plugF := plugged F NF (le_max_left _ _) hNF
  have plugG := plugged G NG (le_max_right _ _) hNG
  have back : Rotates E (F'.subst (one z G')) (.var z) := by
    have := h (cls E (.var z))
    rw [poly_cls, poly_cls] at this
    rw [plugF]
    exact Quotient.exact this
  have turned := (Rotates.rotateAt z F' G' back).subst (one z a)
  rw [subst_subst] at turned
  have shape : (G'.subst fun n => (one z F' n).subst (one z a)) =
      G.subst (Function.update r 0 (F.subst (Function.update r 0 a))) := by
    rw [← plugG, ← plugF]
    congr 1
    funext n
    by_cases hz : n = z
    · subst hz; simp only [one, Function.update_self]; rfl
    · simp [one, hz, MagmaTerm.subst]
  rw [shape] at turned
  change poly (op E) _ G (poly (op E) _ F (cls E a)) = cls E a
  rw [poly_cls, poly_cls]
  have done : Rotates E (G.subst (Function.update r 0 (F.subst (Function.update r 0 a)))) a := by
    simpa [MagmaTerm.subst, one] using turned
  exact Quotient.sound done

end TermModel

/-- Completeness. Rotation derives exactly what holds in the `DedekindFinite` models. -/
theorem rotates_iff (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    Rotates E s t ↔ ∀ (M : Type) (op : M → M → M), MModels op E → DedekindFinite op →
      ∀ γ : ℕ → M, s.eval op γ = t.eval op γ := by
  refine ⟨fun h M op models finite γ => h.sound op models finite γ, fun h => ?_⟩
  have := h _ (TermModel.op E) (TermModel.models E) (TermModel.dedekindFinite E)
    (fun n => TermModel.cls E (.var n))
  rw [TermModel.eval, TermModel.eval, subst_var, subst_var] at this
  exact Quotient.exact this

end Mettapedia.UniversalAlgebra.FiniteSeparation.Rotation
