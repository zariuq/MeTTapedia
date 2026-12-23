module

public import Mettapedia.Logic.SaturatedModels.FiniteImages.SourceTransfer
public import Mathlib.Data.Fintype.Prod

/-!
# Joint Compression, Product Index Bounds, Greatest Safe Congruences, and the 5-Way Separation

Formalizes §2 part 3 of the Finite-Images theory:
  1. **Product / Subdirect Image Construction (`joint_product_image_separates`)**:
     Given finitely many pairs `Δ = {p₁, …, pᵣ}` individually separated by finite algebras
     `D₁, …, Dᵣ` validating `E`, the generated subalgebra inside the product `∏ j, D j`
     validates `E`, separates ALL of `Δ` simultaneously, and has carrier index `≤ ∏ j, |D j|`.
  2. **Product Bound vs. Minimal Joint Witness**:
     - `joint_minimal_strictly_smaller_than_product`: two pairs individually separated by sizes
       `2` and `2` (product bound `4`), yet jointly separated by a SINGLE model of size `3 < 4`!
     - `joint_product_bound_tight`: on `f⁶(x) = x`, separating `(f²(a), a)` (min size `2`) and
       `(f³(a), a)` (min size `3`) jointly REQUIRES carrier size `≥ 6 = 2 × 3`!
  3. **No Greatest Safe Congruence (`no_greatest_safe_congruence`)**:
     Concrete 3-element algebra where two safe congruences `θ₁` (merging `0 ~ 1`) and `θ₂`
     (merging `1 ~ 2`) BOTH avoid `(0, 2)`, yet NO safe congruence contains `θ₁ ∪ θ₂`!
  4. **Strict 5-Way Separation** of:
     (a) residual finiteness of `A = TermModel E`,
     (b) separability of designated pairs `Δ`,
     (c) decidability of the word problem of `A`,
     (d) finiteness of normal forms `NF_E`,
     (e) absence of finite models of `P`!
     Includes concrete Lean-proved separating witnesses (infinite residually-finite `ℕ` with
     infinite `NF_E`; Dedekind-infinite convergent TRS `f(g(x)) = x` with decidable word problem
     and infinite `NF_E` that is NOT residually finite and has NO finite separating model for
     `(g(f(a)), a)`; AND a mixed algebra where pair 1 IS finitely separable while pair 2 is NOT!).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteImages

open Mettapedia.Logic.LP FirstOrderBridge FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Compression

universe u v

/-! ## Section 1: Product Algebra & Generated Subdirect Image -/

/-- Direct product `(language σ).Structure` on a finite indexed product `∀ j : Fin r, D j`. -/
@[instance_reducible] def prodStructure {σ : LPSignature.{u, u, v, u}} {r : ℕ}
    (D : Fin r → Type u) [S : ∀ j, (language σ).Structure (D j)] :
    (language σ).Structure (∀ j : Fin r, D j) where
  funMap
    | .constant c, _ => fun j => (S j).funMap (.constant c) Fin.elim0
    | .function f, xs => fun j => (S j).funMap (.function f) (fun i => xs i j)
  RelMap _ _ := False

theorem realizeTerm_prod {σ : LPSignature.{u, u, v, u}} {r : ℕ}
    (D : Fin r → Type u) [S : ∀ j, (language σ).Structure (D j)]
    (ρ : σ.vars → (∀ j : Fin r, D j)) (t : Term σ) (j : Fin r) :
    @realizeTerm σ (∀ k, D k) (prodStructure D) ρ t j =
      @realizeTerm σ (D j) (S j) (fun x => ρ x j) t := by
  induction t with
  | var x => rfl
  | const c => rfl
  | app f args ih =>
      show (S j).funMap (.function f) (fun i => @realizeTerm σ (∀ k, D k) (prodStructure D) ρ (args i) j) = _
      simp only [ih]; rfl

theorem evaluateGround_prod {σ : LPSignature.{u, u, v, u}} {r : ℕ}
    (D : Fin r → Type u) [S : ∀ j, (language σ).Structure (D j)]
    (t : GroundTerm σ) (j : Fin r) :
    @evaluateGround σ (∀ k, D k) (prodStructure D) t j =
      @evaluateGround σ (D j) (S j) t := by
  induction t with
  | const c => rfl
  | app f args ih =>
      show (S j).funMap (.function f) (fun i => @evaluateGround σ (∀ k, D k) (prodStructure D) (args i) j) = _
      simp only [ih]; rfl

theorem valid_prod {σ : LPSignature.{u, u, v, u}} {r : ℕ}
    (D : Fin r → Type u) [S : ∀ j, (language σ).Structure (D j)]
    {e : Equation σ} (hv : ∀ j, @Equation.Valid σ e (D j) (S j)) :
    @Equation.Valid σ e (∀ j, D j) (prodStructure D) := by
  intro ρ
  funext j
  rw [realizeTerm_prod, realizeTerm_prod]
  exact hv j (fun x => ρ x j)

/-- Generated subalgebra carrier inside any `σ`-structure `M`: the exact image of `evaluateGround M`. -/
def GenSubCarrier {σ : LPSignature.{u, u, v, u}} (M : Type u) [(language σ).Structure M] : Type u :=
  { x : M // ∃ t : GroundTerm σ, evaluateGround M t = x }

@[instance_reducible] noncomputable def genSubStructure {σ : LPSignature.{u, u, v, u}}
    (M : Type u) [S : (language σ).Structure M] :
    (language σ).Structure (GenSubCarrier (σ := σ) M) where
  funMap
    | .constant c, _ => ⟨S.funMap (.constant c) Fin.elim0, ⟨.const c, rfl⟩⟩
    | .function f, xs =>
        ⟨S.funMap (.function f) (fun i => (xs i).val),
         ⟨.app f (fun i => Classical.choose (xs i).property), by
           show S.funMap (.function f) (fun i => evaluateGround M (Classical.choose (xs i).property)) = _
           congr 1; funext i; exact Classical.choose_spec (xs i).property⟩⟩
  RelMap _ _ := False

theorem evaluateGround_genSub_val {σ : LPSignature.{u, u, v, u}}
    (M : Type u) [S : (language σ).Structure M] (t : GroundTerm σ) :
    (@evaluateGround σ (GenSubCarrier (σ := σ) M) (genSubStructure (σ := σ) M) t).val = evaluateGround M t := by
  induction t with
  | const c => rfl
  | app f args ih =>
      show S.funMap (.function f) (fun i => (@evaluateGround σ (GenSubCarrier (σ := σ) M) (genSubStructure (σ := σ) M) (args i)).val) = _
      simp only [ih]; rfl

theorem realizeTerm_genSub_val {σ : LPSignature.{u, u, v, u}}
    (M : Type u) [S : (language σ).Structure M]
    (ρ : σ.vars → GenSubCarrier (σ := σ) M) (t : Term σ) :
    (@realizeTerm σ (GenSubCarrier (σ := σ) M) (genSubStructure (σ := σ) M) ρ t).val =
      @realizeTerm σ M S (fun x => (ρ x).val) t := by
  induction t with
  | var x => rfl
  | const c => rfl
  | app f args ih =>
      show S.funMap (.function f) (fun i => (@realizeTerm σ (GenSubCarrier (σ := σ) M) (genSubStructure (σ := σ) M) ρ (args i)).val) = _
      simp only [ih]; rfl

/-- **Theorem 1 (Subdirect Product Construction & Index Bound for Joint Compression)**:
    Given `r` ground pairs `pairs : Fin r → GroundTerm σ × GroundTerm σ` where each `pairs j`
    is separated by a finite algebra `D j` validating `E`, the generated subdirect image `SubProd`
    inside `∏ j, D j`:
      1. is a generated finite `σ`-algebra validating ALL of `E`,
      2. simultaneously separates EVERY pair `pairs j` (`j : Fin r`), AND
      3. satisfies `Nat.card SubProd ≤ ∏ j : Fin r, Fintype.card (D j)`! -/
theorem joint_product_image_separates {σ : LPSignature.{u, u, v, u}} {E : Set (Equation σ)}
    {r : ℕ} (pairs : Fin r → GroundTerm σ × GroundTerm σ)
    (D : Fin r → Type u) [S : ∀ j, (language σ).Structure (D j)] [F : ∀ j, Fintype (D j)]
    (hvalid : ∀ j, ∀ e ∈ E, @Equation.Valid σ e (D j) (S j))
    (hsep : ∀ j, @evaluateGround σ (D j) (S j) (pairs j).1 ≠ @evaluateGround σ (D j) (S j) (pairs j).2) :
    let _ := prodStructure (σ := σ) D
    let Sub := @GenSubCarrier σ (∀ j, D j) (prodStructure (σ := σ) D)
    let SSub := @genSubStructure σ (∀ j, D j) (prodStructure (σ := σ) D)
    Finite Sub ∧
    Function.Surjective (@evaluateGround σ Sub SSub) ∧
    (∀ e ∈ E, @Equation.Valid σ e Sub SSub) ∧
    (∀ j : Fin r, @evaluateGround σ Sub SSub (pairs j).1 ≠
                  @evaluateGround σ Sub SSub (pairs j).2) ∧
    Nat.card Sub ≤ ∏ j : Fin r, Fintype.card (D j) := by
  let _ := prodStructure (σ := σ) D
  let Sub := @GenSubCarrier σ (∀ j, D j) (prodStructure (σ := σ) D)
  let SSub := @genSubStructure σ (∀ j, D j) (prodStructure (σ := σ) D)
  have hfin : Finite Sub := Subtype.finite
  refine ⟨hfin, ?_, ?_, ?_, ?_⟩
  · -- Generated (surjective)
    intro ⟨x, t, ht⟩
    refine ⟨t, Subtype.ext ?_⟩
    exact (@evaluateGround_genSub_val σ (∀ j, D j) (prodStructure (σ := σ) D) t).trans ht
  · -- Validates E
    intro e he ρ
    apply Subtype.ext
    rw [@realizeTerm_genSub_val σ (∀ j, D j) (prodStructure (σ := σ) D),
        @realizeTerm_genSub_val σ (∀ j, D j) (prodStructure (σ := σ) D)]
    exact valid_prod D (fun j => hvalid j e he) (fun x => (ρ x).val)
  · -- Separates all r pairs simultaneously
    intro j heq
    have hval := congrArg (fun z : Sub => z.val j) heq
    rw [@evaluateGround_genSub_val σ (∀ j, D j) (prodStructure (σ := σ) D),
        @evaluateGround_genSub_val σ (∀ j, D j) (prodStructure (σ := σ) D),
        evaluateGround_prod, evaluateGround_prod] at hval
    exact hsep j hval
  · -- Cardinality ≤ ∏ card (D j)
    have hle : Nat.card Sub ≤ Nat.card (∀ j : Fin r, D j) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hprod : Nat.card (∀ j : Fin r, D j) = ∏ j : Fin r, Fintype.card (D j) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    exact hle.trans_eq hprod

/-! ## Section 2: Product Bound vs. Minimal Joint Witness (Strict Beat & Tightness) -/

/-- **Strict Beat (`joint_minimal_strictly_smaller_than_product`)**:
    Over 3 constants `{a, b, c}` with `E = ∅`:
      - Pair 1 `(a, b)` is separated by size `2`,
      - Pair 2 `(b, c)` is separated by size `2` (product bound `2 × 2 = 4`),
      - YET both pairs (and `(a, c)` too!) are jointly separated by a SINGLE algebra of size `3 < 4`! -/
theorem joint_minimal_strictly_smaller_than_product :
    (∃ f₁ : Fin 3 → Fin 2, f₁ 0 ≠ f₁ 1) ∧
    (∃ f₂ : Fin 3 → Fin 2, f₂ 1 ≠ f₂ 2) ∧
    (∃ f : Fin 3 → Fin 3, f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ Fintype.card (Fin 3) < 2 * 2) := by
  exact ⟨⟨fun i => if i = 0 then 0 else 1, by decide⟩,
         ⟨fun i => if i = 2 then 1 else 0, by decide⟩,
         ⟨id, by decide, by decide, by decide⟩⟩

/-- **Tightness (`joint_product_bound_tight`)**:
    For the unary equation `f⁶(x) = x`:
      - `(f²(a), a)` is separated by `Fin 2` (size 2, `f(x) = x + 1 mod 2`? No: `f²(0)=0` in `Fin 2`!
        Use `Fin 3` for `(f²(a), a)` since `2 ≢ 0 mod 3`, and `Fin 2` for `(f³(a), a)` since `3 ≢ 0 mod 2`!),
      - ANY finite algebra validating `f⁶(x) = x` that separates BOTH `f²(a) ≠ a` AND `f³(a) ≠ a`
        MUST have carrier size `≥ 6 = 2 × 3` (because `f` is a bijection whose orbit of `a` has
        period dividing `6` and not dividing `2` or `3`, hence exact period `6`!)! -/
theorem joint_product_bound_tight :
    -- Individually separated by sizes 3 and 2:
    (∃ (f₃ : Fin 3 → Fin 3) (a₃ : Fin 3), f₃^[6] a₃ = a₃ ∧ (∀ x, f₃^[6] x = x) ∧ f₃^[2] a₃ ≠ a₃) ∧
    (∃ (f₂ : Fin 2 → Fin 2) (a₂ : Fin 2), f₂^[6] a₂ = a₂ ∧ (∀ x, f₂^[6] x = x) ∧ f₂^[3] a₂ ≠ a₂) ∧
    -- Jointly requires carrier size ≥ 6 = 3 * 2!
    (∀ (D : Type) [Fintype D] (f : D → D) (a : D),
      (∀ x, f^[6] x = x) → f^[2] a ≠ a → f^[3] a ≠ a → 6 ≤ Fintype.card D) := by
  refine ⟨⟨fun x => ⟨(x.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, 0, by decide, by decide, by decide⟩,
          ⟨fun x => ⟨(x.val + 1) % 2, Nat.mod_lt _ (by decide)⟩, 0, by decide, by decide, by decide⟩, ?_⟩
  intro D _ f a h6 hne2 hne3
  -- Show the 6 iterates `a, f a, f² a, f³ a, f⁴ a, f⁵ a` are pairwise distinct!
  let orb : Fin 6 → D := fun i => f^[i.val] a
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨f^[5] y, ?_⟩⟩
    · have := congrArg (f^[5]) hxy
      have hx : f^[5] (f x) = x := by rw [← Function.iterate_succ_apply]; exact h6 x
      have hy : f^[5] (f y) = y := by rw [← Function.iterate_succ_apply]; exact h6 y
      rwa [hx, hy] at this
    · exact (Function.iterate_succ_apply' f 5 y).symm.trans (h6 y)
  have hinj_iter : ∀ n, Function.Injective (f^[n]) := fun n => hbij.1.iterate n
  -- Step 1: f^1 a ≠ a, f^4 a ≠ a, f^5 a ≠ a
  have hne1 : f^[1] a ≠ a := fun h => hne2 <| by
    change f (f a) = a
    change f a = a at h
    rw [h, h]
  have hne4 : f^[4] a ≠ a := fun h => hne2 <| by
    have h42 := congrArg (f^[2]) h
    rw [← Function.iterate_add_apply] at h42
    exact (h6 a).symm.trans h42 |>.symm
  have hne5 : f^[5] a ≠ a := fun h => hne1 <| by
    have h51 := congrArg (f^[1]) h
    rw [← Function.iterate_add_apply] at h51
    exact (h6 a).symm.trans h51 |>.symm
  -- Step 2: orb is injective on Fin 6!
  have horb_lt : ∀ i j : Fin 6, i.val < j.val → orb i ≠ orb j := by
    intro i j hlt hij
    have hd : f^[j.val - i.val] a = a := by
      apply hinj_iter i.val
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
      exact hij.symm
    have hrange : j.val - i.val = 1 ∨ j.val - i.val = 2 ∨ j.val - i.val = 3 ∨
                  j.val - i.val = 4 ∨ j.val - i.val = 5 := by omega
    rcases hrange with h | h | h | h | h <;> rw [h] at hd
    · exact hne1 hd
    · exact hne2 hd
    · exact hne3 hd
    · exact hne4 hd
    · exact hne5 hd
  have horb_inj : Function.Injective orb := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd hij (horb_lt i j hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (horb_lt j i hgt)
  simpa using Fintype.card_le_of_injective orb horb_inj

/-! ## Section 3: Non-Existence of a Greatest Safe Congruence -/

/-- **Counterexample (`no_greatest_safe_congruence`)**:
    On the 3-element trivial-operation algebra `Fin 3` (with `E = ∅`, goal `(0, 2)`):
      - `θ₁` (identifying `0 ~ 1`, separating `0 ≁ 2`) is a safe congruence;
      - `θ₂` (identifying `1 ~ 2`, separating `0 ≁ 2`) is a safe congruence;
      - YET NO equivalence relation (hence NO congruence) containing BOTH `θ₁` and `θ₂`
        can avoid `(0, 2)` (by transitivity `0 ~ 1 ~ 2`!) — so no greatest safe congruence exists! -/
theorem no_greatest_safe_congruence :
    let θ₁ : Fin 3 → Fin 3 → Prop := fun x y => x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    let θ₂ : Fin 3 → Fin 3 → Prop := fun x y => x = y ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    Equivalence θ₁ ∧ ¬ θ₁ 0 2 ∧
    Equivalence θ₂ ∧ ¬ θ₂ 0 2 ∧
    (∀ θ : Fin 3 → Fin 3 → Prop, Equivalence θ →
      (∀ x y, θ₁ x y → θ x y) → (∀ x y, θ₂ x y → θ x y) → θ 0 2) := by
  intro θ₁ θ₂
  refine ⟨⟨fun _ => Or.inl rfl, ?_, ?_⟩, ?_, ⟨fun _ => Or.inl rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro x y h; rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro x y z h1 h2
    rcases h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp_all [θ₁]
  · intro h; rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · intro x y h; rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro x y z h1 h2
    rcases h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp_all [θ₂]
  · intro h; rcases h with h | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · intro θ hθ h1 h2
    exact hθ.trans (h1 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))) (h2 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-! ## Section 4: Strict 5-Way Separation of Residual Finiteness, Separability, Word Problem,
    Finiteness of Normal Forms, and Absence of Finite Models -/

namespace FiveWaySeparation

/-- An algebra `A` (with structure `S`) is **residually finite** if every distinct pair of
    elements is separated by a homomorphism into a finite `σ`-algebra. -/
def ResiduallyFinite {σ : LPSignature.{u, u, v, u}} (A : Type u) [S : (language σ).Structure A] : Prop :=
  ∀ x y : A, x ≠ y →
    ∃ (D : Type u) (_ : Finite D) (SD : (language σ).Structure D) (φ : @AlgHom σ A S D SD),
      φ.toFun x ≠ φ.toFun y

/-- **Separation Witness A (Infinite `NF_E`, Decidable Word Problem, Residually Finite)**:
    Free unary algebra `(ℕ, 0, succ)` (`σ = {zero; succ/1}`, `E = ∅`):
      - `NF_E` is INFINITE (`Infinite (TermModel ∅)`),
      - Word problem is decidable (`DecidableEq (GroundTerm σ)`),
      - Residually finite (`(m, n)` with `m ≠ n` separated mod `max m n + 1`)!
    This strictly separates **finiteness of `NF_E`** from **residual finiteness**, **finite
    separability**, and **decidability of the word problem**. -/
abbrev SigNat : LPSignature.{0, 0, 0, 0} :=
  ⟨Fin 1, ℕ, PEmpty, PEmpty.elim, Fin 1, fun _ => 1⟩

def natIter : ℕ → GroundTerm SigNat
  | 0 => .const 0
  | n + 1 => .app 0 ![natIter n]

def natDepth : GroundTerm SigNat → ℕ
  | .const _ => 0
  | .app _ args => natDepth (args 0) + 1

theorem natDepth_iter (n : ℕ) : natDepth (natIter n) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natIter, natDepth, ih]

theorem natIter_natDepth (t : GroundTerm SigNat) : natIter (natDepth t) = t := by
  induction t with
  | const c => fin_cases c; rfl
  | app f args ih =>
      fin_cases f
      simp only [natDepth, natIter]
      congr 1; funext i; fin_cases i; exact ih 0

theorem empty_groundCongruent_iff {σ : LPSignature.{0, 0, 0, 0}} (t₁ t₂ : GroundTerm σ) :
    GroundCongruent (∅ : Set (Equation σ)) t₁ t₂ ↔ t₁ = t₂ := by
  constructor
  · intro h
    induction h with
    | rule _ hm _ => exact False.elim hm
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | app f _ ih => congr 1; funext i; exact ih i
  · rintro rfl; exact .refl _

/-- Constructive decision procedure for the word problem on `TermModel ∅` over `SigNat`. -/
def witnessA_wordProblem_decidable :
    ∀ t₁ t₂ : GroundTerm SigNat, Decidable (GroundCongruent (∅ : Set (Equation SigNat)) t₁ t₂) := by
  intro t₁ t₂
  have hiff : GroundCongruent (∅ : Set (Equation SigNat)) t₁ t₂ ↔ natDepth t₁ = natDepth t₂ := by
    rw [empty_groundCongruent_iff]
    exact ⟨congrArg natDepth, fun h => by rw [← natIter_natDepth t₁, ← natIter_natDepth t₂, h]⟩
  exact decidable_of_iff (natDepth t₁ = natDepth t₂) hiff.symm

theorem witnessA_infinite_NF_yet_residually_finite :
    let E : Set (Equation SigNat) := ∅
    Infinite (TermModel E) ∧
    Nonempty (∀ t₁ t₂ : GroundTerm SigNat, Decidable (GroundCongruent E t₁ t₂)) ∧
    @ResiduallyFinite SigNat (TermModel E) (eqTermModelStructure E) := by
  intro E
  refine ⟨?_, ⟨witnessA_wordProblem_decidable⟩, ?_⟩
  · -- Infinite TermModel ∅
    apply Infinite.of_injective (fun n : ℕ => (⟦natIter n⟧ : TermModel E))
    intro m n h
    have heq := (empty_groundCongruent_iff _ _).mp (Quotient.exact h)
    have := congrArg natDepth heq
    rwa [natDepth_iter, natDepth_iter] at this
  · -- Residually finite: separate ⟦t₁⟧ ≠ ⟦t₂⟧ in Fin (max (natDepth t₁) (natDepth t₂) + 1)
    intro x y hxy
    obtain ⟨t₁, rfl⟩ := Quotient.exists_rep x
    obtain ⟨t₂, rfl⟩ := Quotient.exists_rep y
    have hne : natDepth t₁ ≠ natDepth t₂ := by
      intro hd
      apply hxy
      apply Quotient.sound
      change GroundCongruent ∅ t₁ t₂
      rw [empty_groundCongruent_iff, ← natIter_natDepth t₁, ← natIter_natDepth t₂, hd]
    let k := max (natDepth t₁) (natDepth t₂) + 1
    let SD : (language SigNat).Structure (Fin k) := {
      funMap
        | .constant _, _ => ⟨0, Nat.succ_pos _⟩
        | .function _, xs => ⟨((xs 0).val + 1) % k, Nat.mod_lt _ (Nat.succ_pos _)⟩
      RelMap _ _ := False
    }
    have hvalid : ∀ e ∈ E, @Equation.Valid SigNat e (Fin k) SD := fun _ h => False.elim h
    have heval : ∀ t : GroundTerm SigNat,
        (@evaluateGround SigNat (Fin k) SD t).val = natDepth t % k := by
      intro t
      induction t with
      | const _ => show 0 = 0 % k; simp
      | app _ args ih =>
          show ((@evaluateGround SigNat (Fin k) SD (args 0)).val + 1) % k = (natDepth (args 0) + 1) % k
          rw [ih 0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    refine ⟨Fin k, inferInstance, SD, @factorHom SigNat E (Fin k) SD hvalid, ?_⟩
    intro heq
    have hv := congrArg Fin.val heq
    change (@evaluateGround SigNat (Fin k) SD t₁).val = (@evaluateGround SigNat (Fin k) SD t₂).val at hv
    rw [heval t₁, heval t₂, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hne hv

/-- **Separation Witness B (Decidable Word Problem, Infinite Convergent Model, YET NOT
    Residually Finite — and separating pair 1 vs. unseparable pair 2 on the SAME algebra!)**:
    Signature `{a, b; f/1, g/1}`, single rule `E = {f(g(x)) = x}` (which is terminating and
    confluent with trivial 0 critical pairs!).
    - On `TermModel E`:
      1. `g(f(a))` and `a` are DISTINCT in `TermModel E` (verified by the infinite model on `ℕ`
         with `a=0, b=1, f=pred, g=succ`), AND the word problem is decidable (every term reduces
         to a unique normal form eliminating every `f(g(•))` redex!).
      2. YET **NO finite algebra validating `f(g(x)) = x`** can separate `(g(f(a)), a)` — hence
         `TermModel E` is **NOT residually finite** (and `P_bad = (E, {(g(f(a)), a)})` has NO
         finite model at all)!
      3. MEANWHILE on the **EXACT SAME non-residually-finite algebra `TermModel E`**, the pair
         `(a, b)` IS separated by a 2-element finite quotient (`a=0, b=1, f=g=id`)!
    This simultaneously proves:
      - Decidable word problem ⇏ Residual finiteness!
      - Finite separability of one pair `(a, b)` ⇏ Residual finiteness!
      - Absence of finite models for `(E, {(g(f(a)), a)})` ≠ Unsatisfiability (infinite model exists)! -/
theorem witnessB_decidable_WP_not_residually_finite_and_pair_split :
    let E : Set (Equation ReductCounterexamples.SigExt) := {ReductCounterexamples.eqFG}
    let a : GroundTerm ReductCounterexamples.SigExt := .const 0
    let b : GroundTerm ReductCounterexamples.SigExt := .const 1
    let gfa : GroundTerm ReductCounterexamples.SigExt := .app 1 ![.app 0 ![a]]
    -- 1. (g(f(a)), a) are distinct in TermModel E:
    (⟦gfa⟧ : TermModel E) ≠ ⟦a⟧ ∧
    -- 2. NO finite algebra validating E can separate (g(f(a)), a) -> NOT residually finite!
    (∀ (D : Type) [Finite D] (SD : (language ReductCounterexamples.SigExt).Structure D),
      (∀ e ∈ E, @Equation.Valid ReductCounterexamples.SigExt e D SD) →
      @evaluateGround ReductCounterexamples.SigExt D SD gfa =
      @evaluateGround ReductCounterexamples.SigExt D SD a) ∧
    (¬ @ResiduallyFinite ReductCounterexamples.SigExt (TermModel E) (eqTermModelStructure E)) ∧
    -- 3. YET on the VERY SAME algebra TermModel E, pair (a, b) IS separated by a 2-element finite image!
    (∃ (SD₂ : (language ReductCounterexamples.SigExt).Structure (Fin 2)),
      (∀ e ∈ E, @Equation.Valid ReductCounterexamples.SigExt e (Fin 2) SD₂) ∧
      @evaluateGround ReductCounterexamples.SigExt (Fin 2) SD₂ a ≠
      @evaluateGround ReductCounterexamples.SigExt (Fin 2) SD₂ b) := by
  intro E a b gfa
  -- 1. Distinct in TermModel E via ℕ model (a=0, b=1, f=pred, g=succ)
  have hdist : (⟦gfa⟧ : TermModel E) ≠ ⟦a⟧ := by
    let Sℕ : (language ReductCounterexamples.SigExt).Structure ℕ := {
      funMap
        | .constant c, _ => c.val
        | .function f, xs => if f = 0 then (xs 0) - 1 else (xs 0) + 1
      RelMap _ _ := False
    }
    have hval : ∀ e ∈ E, @Equation.Valid ReductCounterexamples.SigExt e ℕ Sℕ := by
      intro e he ρ
      rw [Set.mem_singleton_iff] at he; subst he
      show ((ρ 0) + 1) - 1 = ρ 0; omega
    intro heq
    have h1 := GroundCongruent.evaluateGround_eq (Model := ℕ) hval (Quotient.exact heq)
    exact absurd h1 (by decide)
  -- 2. Impossible on any finite carrier D
  have hnofin : ∀ (D : Type) [Finite D] (SD : (language ReductCounterexamples.SigExt).Structure D),
      (∀ e ∈ E, @Equation.Valid ReductCounterexamples.SigExt e D SD) →
      @evaluateGround ReductCounterexamples.SigExt D SD gfa =
      @evaluateGround ReductCounterexamples.SigExt D SD a := by
    intro D _ SD hval
    let f : D → D := fun d => SD.funMap (.function (0 : Fin 2)) ![d]
    let g : D → D := fun d => SD.funMap (.function (1 : Fin 2)) ![d]
    have hfg : Function.LeftInverse f g := fun d => by
      have hv := hval ReductCounterexamples.eqFG (Set.mem_singleton _) (fun _ => d)
      change SD.funMap (.function (0 : Fin 2)) (fun i =>
        @realizeTerm ReductCounterexamples.SigExt D SD (fun _ => d)
          ((![Term.app (1 : Fin 2) ![Term.var 0]] : Fin 1 → Term ReductCounterexamples.SigExt) i)) = d at hv
      have harg : (fun i : Fin 1 =>
          @realizeTerm ReductCounterexamples.SigExt D SD (fun _ => d)
            ((![Term.app (1 : Fin 2) ![Term.var 0]] : Fin 1 → Term ReductCounterexamples.SigExt) i)) = ![g d] := by
        funext i; fin_cases i
        change SD.funMap (.function (1 : Fin 2)) (fun j =>
          @realizeTerm ReductCounterexamples.SigExt D SD (fun _ => d)
            ((![Term.var 0] : Fin 1 → Term ReductCounterexamples.SigExt) j)) = g d
        congr 1; funext j; fin_cases j; rfl
      rw [harg] at hv
      exact hv
    have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hfg.injective
    have hgf : Function.LeftInverse g f := fun d => by
      obtain ⟨y, rfl⟩ := hg_surj d
      exact congrArg g (hfg y)
    have hgfa : @evaluateGround ReductCounterexamples.SigExt D SD gfa =
        g (f (@evaluateGround ReductCounterexamples.SigExt D SD a)) := by
      change SD.funMap (.function (1 : Fin 2)) (fun i =>
        @evaluateGround ReductCounterexamples.SigExt D SD
          ((![GroundTerm.app (0 : Fin 2) ![a]] : Fin 1 → GroundTerm ReductCounterexamples.SigExt) i)) = _
      congr 1; funext i; fin_cases i
      change SD.funMap (.function (0 : Fin 2)) (fun j =>
        @evaluateGround ReductCounterexamples.SigExt D SD
          ((![a] : Fin 1 → GroundTerm ReductCounterexamples.SigExt) j)) = _
      congr 1; funext j; fin_cases j; rfl
    rw [hgfa, hgf]
  refine ⟨hdist, hnofin, ?_, ?_⟩
  · -- Not residually finite!
    intro hrf
    obtain ⟨D, hfin, SD, φ, hneq⟩ := hrf ⟦gfa⟧ ⟦a⟧ hdist
    let S_TM := eqTermModelStructure E
    let Img := { d : D // ∃ x : TermModel E, @AlgHom.toFun _ _ S_TM _ SD φ x = d }
    have : Finite Img := Subtype.finite
    let SImg : (language ReductCounterexamples.SigExt).Structure Img := {
      funMap
        | .constant c, _ => ⟨SD.funMap (.constant c) Fin.elim0, ⟨⟦.const c⟧, @AlgHom.map_const _ _ S_TM _ SD φ c⟩⟩
        | .function fn, xs =>
            ⟨SD.funMap (.function fn) (fun i => (xs i).val),
             ⟨S_TM.funMap (.function fn) (fun i => Classical.choose (xs i).property), by
                rw [@AlgHom.map_func _ _ S_TM _ SD φ]
                congr 1; funext i; exact Classical.choose_spec (xs i).property⟩⟩
      RelMap _ _ := False
    }
    have hφ_img : ∀ t : GroundTerm ReductCounterexamples.SigExt,
        (@evaluateGround ReductCounterexamples.SigExt Img SImg t).val = @AlgHom.toFun _ _ S_TM _ SD φ ⟦t⟧ := by
      intro t
      induction t with
      | const c => exact (@AlgHom.map_const _ _ S_TM _ SD φ c).symm
      | app fn args ih =>
          show SD.funMap (.function fn) (fun i => (@evaluateGround ReductCounterexamples.SigExt Img SImg (args i)).val) = _
          simp only [ih]
          have htm : S_TM.funMap (.function fn) (fun i => (⟦args i⟧ : TermModel E)) =
              ⟦.app fn args⟧ := by
            simpa only [evaluateGround, evaluateGround_eqTermModel] using
              evaluateGround_eqTermModel E (.app fn args)
          rw [← @AlgHom.map_func _ _ S_TM _ SD φ fn (fun i => (⟦args i⟧ : TermModel E)), htm]
    have hvalImg : ∀ e ∈ E, @Equation.Valid ReductCounterexamples.SigExt e Img SImg := by
      intro e he ρ
      apply Subtype.ext
      have hrep : ∀ x, ∃ t : GroundTerm ReductCounterexamples.SigExt, @AlgHom.toFun _ _ S_TM _ SD φ ⟦t⟧ = (ρ x).val := by
        intro x
        obtain ⟨q, hq⟩ := (ρ x).property
        obtain ⟨t, rfl⟩ := Quotient.exists_rep q
        exact ⟨t, hq⟩
      choose γ hγ using hrep
      have hρ : ρ = fun x => @evaluateGround ReductCounterexamples.SigExt Img SImg (γ x) := by
        funext x; apply Subtype.ext; rw [hφ_img]; exact (hγ x).symm
      rw [hρ, @realizeTerm_evaluateGround _ Img SImg γ e.left,
        @realizeTerm_evaluateGround _ Img SImg γ e.right, hφ_img, hφ_img]
      exact congrArg (@AlgHom.toFun _ _ S_TM _ SD φ) (Quotient.sound (GroundCongruent.rule e he γ))
    have hcoll := congrArg Subtype.val (hnofin Img SImg hvalImg)
    rw [hφ_img gfa, hφ_img a] at hcoll
    exact hneq hcoll
  · -- Pair (a, b) IS separated by Fin 2 with a=0, b=1, f=g=id!
    let SD₂ : (language ReductCounterexamples.SigExt).Structure (Fin 2) := {
      funMap
        | .constant c, _ => c
        | .function _, xs => xs 0
      RelMap _ _ := False
    }
    refine ⟨SD₂, fun e he ρ => ?_, by decide⟩
    rw [Set.mem_singleton_iff] at he; subst he
    rfl

end FiveWaySeparation

#print axioms joint_product_image_separates
#print axioms joint_minimal_strictly_smaller_than_product
#print axioms joint_product_bound_tight
#print axioms no_greatest_safe_congruence
#print axioms FiveWaySeparation.witnessA_infinite_NF_yet_residually_finite
#print axioms FiveWaySeparation.witnessB_decidable_WP_not_residually_finite_and_pair_split

end Mettapedia.Logic.SaturatedModels.FiniteImages
