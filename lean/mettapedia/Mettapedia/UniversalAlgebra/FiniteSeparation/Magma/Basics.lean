module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Terms
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Derivability, the free algebra and finite separation

Setting: one binary operation, constant-free laws `E` (a finite list), and a query `s ≠ t` whose variables are the *parameters*. A parameter names an
arbitrary element (parameters may coincide); there is no pairing, order, projection, guard
predicate, sort or unique-name principle; models are nonempty because an assignment exists.

    FinSepM E s t  :=  some finite magma satisfying E has an assignment with s ≠ t.

A list of laws has the *finite separation property* if `FinSepM E s t` holds for all `s` and `t` for which `s ≈ t` is not derivable from `E`; that
is, if the free algebras of `E` on finitely many generators are residually finite.

This file proves:

* `derives_iff_valid` (Birkhoff completeness): `s ≈ t` is derivable from `E` iff every model
  of `E` identifies `s` and `t` under every assignment. So `s ≈ t` is not derivable iff some model, possibly infinite, separates `s` and `t`.
* `finSepM_iff_finite_image`: `FinSepM E s t` iff the free `E`-algebra has a finite
  homomorphic image, itself a model of `E`, that distinguishes the classes of `s` and `t`.
* `finSepM_iff_finite_surjective_image`: the same with a surjective homomorphism.

Both directions are effective: a finite separator and an assignment give the image by
evaluation; an image gives the assignment `n ↦ h [x n]`. A first-order version of
the correspondence is in `Logic.SaturatedModels.FiniteImages`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma

def MagmaTerm.subst (σ : ℕ → MagmaTerm) : MagmaTerm → MagmaTerm
  | .var n => σ n
  | .ap a b => .ap (a.subst σ) (b.subst σ)

theorem eval_subst {M : Type} (op : M → M → M) (γ : ℕ → M) (σ : ℕ → MagmaTerm) :
    ∀ t : MagmaTerm, (t.subst σ).eval op γ = t.eval op (fun n => (σ n).eval op γ)
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.subst, MagmaTerm.eval, eval_subst op γ σ a, eval_subst op γ σ b]

theorem subst_var : ∀ t : MagmaTerm, t.subst MagmaTerm.var = t
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.subst, subst_var a, subst_var b]

/-- Equational consequence (Birkhoff's rules, replacement form). -/
inductive Derives (E : List (MagmaTerm × MagmaTerm)) : MagmaTerm → MagmaTerm → Prop
  | ax {r : MagmaTerm × MagmaTerm} : r ∈ E → ∀ σ : ℕ → MagmaTerm, Derives E (r.1.subst σ) (r.2.subst σ)
  | refl (t : MagmaTerm) : Derives E t t
  | symm {s t : MagmaTerm} : Derives E s t → Derives E t s
  | trans {s t u : MagmaTerm} : Derives E s t → Derives E t u → Derives E s u
  | cong {a a' b b' : MagmaTerm} : Derives E a a' → Derives E b b' → Derives E (.ap a b) (.ap a' b')

theorem sound {E : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : Derives E s t) {M : Type} (op : M → M → M)
    (hM : MModels op E) (γ : ℕ → M) : s.eval op γ = t.eval op γ := by
  induction h with
  | ax hr σ => rw [eval_subst, eval_subst]; exact hM _ hr _
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong _ _ ih1 ih2 => simp only [MagmaTerm.eval, ih1, ih2]

/-- Substituting derivably equal terms gives derivably equal results. -/
theorem derives_subst {E : List (MagmaTerm × MagmaTerm)} {σ τ : ℕ → MagmaTerm} (h : ∀ n, Derives E (σ n) (τ n)) :
    ∀ t : MagmaTerm, Derives E (t.subst σ) (t.subst τ)
  | .var n => h n
  | .ap a b => Derives.cong (derives_subst h a) (derives_subst h b)

def setoidE (E : List (MagmaTerm × MagmaTerm)) : Setoid MagmaTerm :=
  ⟨Derives E, ⟨Derives.refl, Derives.symm, Derives.trans⟩⟩

/-- The free `E`-algebra on countably many generators. -/
def FreeE (E : List (MagmaTerm × MagmaTerm)) : Type := Quotient (setoidE E)

def freeOp (E : List (MagmaTerm × MagmaTerm)) : FreeE E → FreeE E → FreeE E :=
  Quotient.map₂ MagmaTerm.ap (fun _ _ ha _ _ hb => Derives.cong ha hb)

/-- The class of a term. -/
def cls (E : List (MagmaTerm × MagmaTerm)) (t : MagmaTerm) : FreeE E := Quotient.mk (setoidE E) t

theorem eval_free (E : List (MagmaTerm × MagmaTerm)) (σ : ℕ → MagmaTerm) :
    ∀ t : MagmaTerm, t.eval (freeOp E) (fun n => cls E (σ n)) = cls E (t.subst σ)
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.eval, eval_free E σ a, eval_free E σ b, MagmaTerm.subst]; rfl

theorem free_models (E : List (MagmaTerm × MagmaTerm)) : MModels (freeOp E) E := by
  intro r hr γ
  have hγ : γ = fun n => cls E (γ n).out := funext fun n => (Quotient.out_eq _).symm
  rw [hγ, eval_free, eval_free]
  exact Quotient.sound (Derives.ax hr _)

theorem eval_free_var (E : List (MagmaTerm × MagmaTerm)) (t : MagmaTerm) :
    t.eval (freeOp E) (fun n => cls E (.var n)) = cls E t := by
  have := eval_free E MagmaTerm.var t
  rwa [subst_var] at this

/-- Birkhoff completeness. -/
theorem derives_iff_valid (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    Derives E s t ↔ ∀ (M : Type) (op : M → M → M), MModels op E → ∀ γ : ℕ → M,
      s.eval op γ = t.eval op γ := by
  constructor
  · intro h M op hM γ
    exact sound h op hM γ
  · intro h
    have := h (FreeE E) (freeOp E) (free_models E) (fun n => cls E (.var n))
    rw [eval_free_var, eval_free_var] at this
    exact Quotient.exact this

/-- Finite separation is a finite homomorphic image of the free algebra. -/
theorem finSepM_iff_finite_image (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    FinSepM E s t ↔ ∃ (Q : Type) (_ : Finite Q) (op : Q → Q → Q) (h : FreeE E → Q),
      MModels op E ∧ (∀ x y, h (freeOp E x y) = op (h x) (h y)) ∧ h (cls E s) ≠ h (cls E t) := by
  constructor
  · rintro ⟨M, hM, op, hE, γ, hne⟩
    refine ⟨M, hM, op, Quotient.lift (fun u => u.eval op γ) (fun a b hab => sound hab op hE γ),
      hE, ?_, hne⟩
    rintro ⟨x⟩ ⟨y⟩
    rfl
  · rintro ⟨Q, hQ, op, h, hE, hhom, hne⟩
    refine ⟨Q, hQ, op, hE, fun n => h (cls E (.var n)), ?_⟩
    have key : ∀ u : MagmaTerm, u.eval op (fun n => h (cls E (.var n))) = h (cls E u) := by
      intro u
      induction u with
      | var n => rfl
      | ap a b iha ihb =>
          simp only [MagmaTerm.eval, iha, ihb]
          rw [← hhom]
          rfl
    rwa [key, key]

/-- The image can be taken surjective: the values of all terms under the assignment form a submagma,
which is again a model. -/
theorem finSepM_iff_finite_surjective_image (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    FinSepM E s t ↔ ∃ (Q : Type) (_ : Finite Q) (op : Q → Q → Q) (h : FreeE E → Q),
      Function.Surjective h ∧ MModels op E ∧ (∀ x y, h (freeOp E x y) = op (h x) (h y)) ∧
        h (cls E s) ≠ h (cls E t) := by
  constructor
  · rintro ⟨M, hM, op, hE, γ, hne⟩
    let S : Set M := Set.range fun u : MagmaTerm => u.eval op γ
    let opS : S → S → S := fun x y => ⟨op x.1 y.1, by
      obtain ⟨a, ha⟩ := x.2
      obtain ⟨b, hb⟩ := y.2
      exact ⟨.ap a b, by simp only [MagmaTerm.eval, ha, hb]⟩⟩
    have hev : ∀ (δ : ℕ → S) (u : MagmaTerm), (u.eval opS δ).1 = u.eval op (fun n => (δ n).1) := by
      intro δ u
      induction u with
      | var n => rfl
      | ap a b iha ihb => simp only [MagmaTerm.eval, opS, iha, ihb]
    have hES : MModels opS E := by
      intro r hr δ
      apply Subtype.ext
      rw [hev, hev]
      exact hE r hr _
    let h : FreeE E → S := Quotient.lift (fun u => (⟨u.eval op γ, u, rfl⟩ : S))
      (fun a b hab => Subtype.ext (sound hab op hE γ))
    refine ⟨S, Finite.Set.subset Set.univ (fun _ _ => trivial), opS, h, ?_, hES, ?_, ?_⟩
    · rintro ⟨_, u, rfl⟩
      exact ⟨cls E u, rfl⟩
    · rintro ⟨x⟩ ⟨y⟩
      rfl
    · intro heq
      exact hne (congrArg Subtype.val heq)
  · rintro ⟨Q, hQ, op, h, -, hE, hhom, hne⟩
    exact (finSepM_iff_finite_image E s t).mpr ⟨Q, hQ, op, h, hE, hhom, hne⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma
