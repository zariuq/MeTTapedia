module

public import Mettapedia.Logic.LP.FiniteClauseModels
public import Mettapedia.Logic.LP.SuccessorModels
public import Mettapedia.Logic.SaturatedModels.InfinityObstruction
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Multi-Variable Affine First-Order Infinite Models with Farkas Certificates

Generalizes 1D integer-ray models to arbitrary first-order signatures (`LPSignature`) over
the infinite carrier `ℕ`:
- Constants denote natural numbers;
- `k`-ary function symbols denote nonnegative affine combinations `bias + ∑ i, coeff i * xᵢ`;
- `k`-ary relation symbols denote linear half-spaces `relBias + ∑ i, relCoeff i * xᵢ ≤ 0` over `ℤ`.

Every first-order clause is certified universally valid over `ℕ` by one of two finite,
independently checkable algebraic certificates (zero trust in any search engine):
1. **Farkas contradiction (`FarkasCert`)**: nonnegative integer multipliers combining the
   negated inequality constraints of a clause yield `K + ∑ vₓ x ≤ 0` with `K > 0` and every
   `vₓ ≥ 0`, which is impossible for `ρ : σ.vars → ℕ`.
2. **Linear equality entailment (`EqEntailCert`)**: integer multipliers combining the negated
   disequalities (`uⱼ = vⱼ`) in a clause yield `k * (s - t) = 0` with `k ≠ 0` for a positive
   equality literal `s = t` in the clause.

Instantiated with zero `sorry` on:
- `StrictSerialOrder.clauses` (where standard superposition diverges!)
- `Successor.clauses` (both `s(x) = x + 1` and `s(x) = 2x + 1`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.Affine

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.ClauseModels

universe u v

/-- An affine first-order interpretation over the infinite carrier `ℕ`. -/
structure AffineModel (σ : LPSignature.{u, u, v, u}) where
  constVal : σ.constants → ℕ
  funBias : σ.functionSymbols → ℕ
  funCoeff : (f : σ.functionSymbols) → Fin (σ.functionArity f) → ℕ
  relBias : σ.relationSymbols → ℤ
  relCoeff : (r : σ.relationSymbols) → Fin (σ.relationArity r) → ℤ

variable {σ : LPSignature.{u, u, v, u}}

/-- The first-order structure on `ℕ` induced by an `AffineModel`. -/
@[instance_reducible] def AffineModel.structureOf (M : AffineModel σ) :
    (language σ).Structure ℕ where
  funMap
    | .constant c, _ => M.constVal c
    | .function f, args => M.funBias f + ∑ i, M.funCoeff f i * args i
  RelMap
    | .relation r, args => M.relBias r + ∑ i, M.relCoeff r i * (args i : ℤ) ≤ 0

/-- Exact affine form `const + ∑ x, coeff x * x` over `ℤ`. -/
structure AffineForm (V : Type u) where
  const : ℤ
  coeff : V → ℤ

def AffineForm.eval [Fintype σ.vars] (F : AffineForm σ.vars) (ρ : σ.vars → ℕ) : ℤ :=
  F.const + ∑ x : σ.vars, F.coeff x * (ρ x : ℤ)

def AffineForm.zero {V : Type u} : AffineForm V := ⟨0, fun _ => 0⟩

def AffineForm.add {V : Type u} (F G : AffineForm V) : AffineForm V :=
  ⟨F.const + G.const, fun x => F.coeff x + G.coeff x⟩

def AffineForm.sub {V : Type u} (F G : AffineForm V) : AffineForm V :=
  ⟨F.const - G.const, fun x => F.coeff x - G.coeff x⟩

def AffineForm.scale {V : Type u} (k : ℤ) (F : AffineForm V) : AffineForm V :=
  ⟨k * F.const, fun x => k * F.coeff x⟩

theorem AffineForm.eval_zero [Fintype σ.vars] (ρ : σ.vars → ℕ) :
    (AffineForm.zero (V := σ.vars)).eval ρ = 0 := by
  simp [AffineForm.eval, AffineForm.zero]

theorem AffineForm.eval_add [Fintype σ.vars] (F G : AffineForm σ.vars) (ρ : σ.vars → ℕ) :
    (F.add G).eval ρ = F.eval ρ + G.eval ρ := by
  simp only [AffineForm.eval, AffineForm.add]
  have hsum :
      ∑ x : σ.vars, (F.coeff x + G.coeff x) * (ρ x : ℤ) =
      (∑ x : σ.vars, F.coeff x * (ρ x : ℤ)) + ∑ x : σ.vars, G.coeff x * (ρ x : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  omega

theorem AffineForm.eval_sub [Fintype σ.vars] (F G : AffineForm σ.vars) (ρ : σ.vars → ℕ) :
    (F.sub G).eval ρ = F.eval ρ - G.eval ρ := by
  simp only [AffineForm.eval, AffineForm.sub]
  have hsum :
      ∑ x : σ.vars, (F.coeff x - G.coeff x) * (ρ x : ℤ) =
      (∑ x : σ.vars, F.coeff x * (ρ x : ℤ)) - ∑ x : σ.vars, G.coeff x * (ρ x : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  omega

theorem AffineForm.eval_scale [Fintype σ.vars] (k : ℤ) (F : AffineForm σ.vars) (ρ : σ.vars → ℕ) :
    (F.scale k).eval ρ = k * F.eval ρ := by
  simp only [AffineForm.eval, AffineForm.scale, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Compile a term to its exact affine form over `ℤ`. -/
def AffineModel.termForm [DecidableEq σ.vars] (M : AffineModel σ) : Term σ → AffineForm σ.vars
  | .var y => ⟨0, fun x => if x = y then 1 else 0⟩
  | .const c => ⟨(M.constVal c : ℤ), fun _ => 0⟩
  | .app f ts =>
      ⟨(M.funBias f : ℤ) + ∑ i, (M.funCoeff f i : ℤ) * (M.termForm (ts i)).const,
       fun x => ∑ i, (M.funCoeff f i : ℤ) * (M.termForm (ts i)).coeff x⟩

theorem AffineModel.termForm_eval [Fintype σ.vars] [DecidableEq σ.vars] (M : AffineModel σ)
    (ρ : σ.vars → ℕ) (t : Term σ) :
    (M.termForm t).eval ρ = (@realizeTerm σ ℕ M.structureOf ρ t : ℤ) := by
  induction t with
  | var y =>
      simp only [AffineModel.termForm, AffineForm.eval, realizeTerm, zero_add]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [hxy]
      · intro hy; exact absurd (Finset.mem_univ y) hy
  | const c =>
      change (M.constVal c : ℤ) + ∑ _x : σ.vars, (0 : ℤ) * _ = (M.constVal c : ℤ)
      simp
  | app f ts ih =>
      change ((M.funBias f : ℤ) + ∑ i, (M.funCoeff f i : ℤ) * (M.termForm (ts i)).const) +
          ∑ x : σ.vars, (∑ i, (M.funCoeff f i : ℤ) * (M.termForm (ts i)).coeff x) * (ρ x : ℤ) =
        ((M.funBias f + ∑ i, M.funCoeff f i * @realizeTerm σ ℕ M.structureOf ρ (ts i) : ℕ) : ℤ)
      rw [Nat.cast_add, Nat.cast_sum]
      simp only [Nat.cast_mul]
      have hsub :
          ∑ i, (M.funCoeff f i : ℤ) * (@realizeTerm σ ℕ M.structureOf ρ (ts i) : ℤ) =
          ∑ i, ((M.funCoeff f i : ℤ) * (M.termForm (ts i)).const +
            ∑ x : σ.vars, (M.funCoeff f i : ℤ) * ((M.termForm (ts i)).coeff x * (ρ x : ℤ))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ih i, AffineForm.eval, mul_add, Finset.mul_sum]
      rw [hsub, Finset.sum_add_distrib, Finset.sum_comm]
      have hvars :
          ∑ x : σ.vars, (∑ i, (M.funCoeff f i : ℤ) * (M.termForm (ts i)).coeff x) * (ρ x : ℤ) =
          ∑ x : σ.vars, ∑ i, (M.funCoeff f i : ℤ) * ((M.termForm (ts i)).coeff x * (ρ x : ℤ)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hvars, add_assoc]

/-- Compile a relational atom `r(t₁, ..., tₖ)` to its linear form `F` such that
    `realizeAtom ρ a ↔ F.eval ρ ≤ 0`. -/
def AffineModel.atomForm [DecidableEq σ.vars] (M : AffineModel σ) (a : Atom σ) :
    AffineForm σ.vars :=
  ⟨M.relBias a.symbol + ∑ i, M.relCoeff a.symbol i * (M.termForm (a.args i)).const,
   fun x => ∑ i, M.relCoeff a.symbol i * (M.termForm (a.args i)).coeff x⟩

theorem AffineModel.atomForm_eval [Fintype σ.vars] [DecidableEq σ.vars] (M : AffineModel σ)
    (ρ : σ.vars → ℕ) (a : Atom σ) :
    (M.atomForm a).eval ρ =
      M.relBias a.symbol +
        ∑ i, M.relCoeff a.symbol i * (@realizeTerm σ ℕ M.structureOf ρ (a.args i) : ℤ) := by
  simp only [AffineModel.atomForm, AffineForm.eval]
  have hsub :
      ∑ i, M.relCoeff a.symbol i * (@realizeTerm σ ℕ M.structureOf ρ (a.args i) : ℤ) =
      ∑ i, (M.relCoeff a.symbol i * (M.termForm (a.args i)).const +
        ∑ x : σ.vars, M.relCoeff a.symbol i * ((M.termForm (a.args i)).coeff x * (ρ x : ℤ))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← M.termForm_eval ρ (a.args i), AffineForm.eval, mul_add, Finset.mul_sum]
  rw [hsub, Finset.sum_add_distrib, Finset.sum_comm]
  have hvars :
      ∑ x : σ.vars, (∑ i, M.relCoeff a.symbol i * (M.termForm (a.args i)).coeff x) * (ρ x : ℤ) =
      ∑ x : σ.vars, ∑ i, M.relCoeff a.symbol i * ((M.termForm (a.args i)).coeff x * (ρ x : ℤ)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hvars, add_assoc]

theorem AffineModel.realizeAtom_iff [Fintype σ.vars] [DecidableEq σ.vars] (M : AffineModel σ)
    (ρ : σ.vars → ℕ) (a : Atom σ) :
    @realizeAtom σ ℕ M.structureOf ρ a ↔ (M.atomForm a).eval ρ ≤ 0 := by
  rw [M.atomForm_eval]
  rfl

/-! ## Certificate 1: Farkas inequality contradiction for universal clauses -/

/-- The affine constraints `F ≤ 0` entailed by *falsifying* a literal `l` in `M`. -/
def AffineModel.negConstraints [DecidableEq σ.vars] (M : AffineModel σ) :
    Lit (Test σ) → List (AffineForm σ.vars)
  | .pos (.inl a) =>
      -- Falsifying `F ≤ 0` means `F ≥ 1`, i.e., `1 - F ≤ 0`
      [⟨1 - (M.atomForm a).const, fun x => -(M.atomForm a).coeff x⟩]
  | .neg (.inl a) =>
      -- Falsifying `¬(F ≤ 0)` means `F ≤ 0`
      [M.atomForm a]
  | .neg (.inr (s, t)) =>
      -- Falsifying `s ≠ t` means `s = t`, giving both `s - t ≤ 0` and `t - s ≤ 0`
      [(M.termForm s).sub (M.termForm t), (M.termForm t).sub (M.termForm s)]
  | .pos (.inr _) => []

theorem AffineModel.negConstraints_sound [Fintype σ.vars] [DecidableEq σ.vars]
    (M : AffineModel σ) (ρ : σ.vars → ℕ) (l : Lit (Test σ))
    (hfalse : ¬ @TrueAt σ ℕ M.structureOf ρ l) :
    ∀ F ∈ M.negConstraints l, F.eval ρ ≤ 0 := by
  let _ := M.structureOf
  rcases l with (a | ⟨s, t⟩) | (a | ⟨s, t⟩)
  · intro F hF
    simp only [negConstraints, List.mem_singleton] at hF
    subst hF
    have hgt : ¬ (M.atomForm a).eval ρ ≤ 0 := fun h =>
      hfalse ((M.realizeAtom_iff ρ a).mpr h)
    have hev : (⟨1 - (M.atomForm a).const, fun x => -(M.atomForm a).coeff x⟩ :
        AffineForm σ.vars).eval ρ = 1 - (M.atomForm a).eval ρ := by
      simp only [AffineForm.eval]
      have hneg : ∑ x : σ.vars, -(M.atomForm a).coeff x * (ρ x : ℤ) =
          -∑ x : σ.vars, (M.atomForm a).coeff x * (ρ x : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      omega
    omega
  · intro F hF; simp [negConstraints] at hF
  · intro F hF
    simp only [negConstraints, List.mem_singleton] at hF
    subst hF
    have htrue : @realizeAtom σ ℕ M.structureOf ρ a := Classical.byContradiction hfalse
    exact (M.realizeAtom_iff ρ a).mp htrue
  · intro F hF
    have heq : @realizeTerm σ ℕ M.structureOf ρ s = @realizeTerm σ ℕ M.structureOf ρ t :=
      Classical.byContradiction hfalse
    have hz : ((M.termForm s).eval ρ) = ((M.termForm t).eval ρ) := by
      rw [M.termForm_eval, M.termForm_eval, heq]
    simp only [negConstraints, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · rw [AffineForm.eval_sub]; omega
    · rw [AffineForm.eval_sub]; omega

/-- Weighted combination of affine forms with nonnegative integer weights. -/
def combineForms {V : Type u} : List (ℕ × AffineForm V) → AffineForm V
  | [] => AffineForm.zero
  | (w, F) :: rest => (F.scale (w : ℤ)).add (combineForms rest)

theorem combineForms_eval_le_zero [Fintype σ.vars] (ρ : σ.vars → ℕ)
    (items : List (ℕ × AffineForm σ.vars))
    (hle : ∀ p ∈ items, p.2.eval ρ ≤ 0) :
    (combineForms items).eval ρ ≤ 0 := by
  induction items with
  | nil => simp [combineForms, AffineForm.eval_zero]
  | cons p rest ih =>
      rcases p with ⟨w, F⟩
      rw [combineForms, AffineForm.eval_add, AffineForm.eval_scale]
      have hF : F.eval ρ ≤ 0 := hle (w, F) List.mem_cons_self
      have hrest : (combineForms rest).eval ρ ≤ 0 :=
        ih fun q hq => hle q (List.mem_cons_of_mem _ hq)
      have hw : (0 : ℤ) ≤ (w : ℤ) := Int.natCast_nonneg w
      have hmul : (w : ℤ) * F.eval ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw hF
      omega

/-- A Farkas certificate proves a clause universally true over `ℕ` by combining negated
    literal constraints with nonnegative integer weights into `K + ∑ vₓ x ≤ 0` where
    `K > 0` and every `vₓ ≥ 0`. -/
theorem clause_valid_of_farkas [Fintype σ.vars] [DecidableEq σ.vars]
    (M : AffineModel σ) (c : List (Lit (Test σ)))
    (items : List (ℕ × AffineForm σ.vars))
    (hsrc : ∀ p ∈ items, ∃ l ∈ c, p.2 ∈ M.negConstraints l)
    (hconst : 0 < (combineForms items).const)
    (hvars : ∀ x : σ.vars, 0 ≤ (combineForms items).coeff x) :
    ∀ ρ : σ.vars → ℕ, ∃ l ∈ c, @TrueAt σ ℕ M.structureOf ρ l := by
  intro ρ
  by_contra hnone
  push Not at hnone
  have hle : (combineForms items).eval ρ ≤ 0 := by
    refine combineForms_eval_le_zero ρ items fun p hp => ?_
    obtain ⟨l, hl, hmem⟩ := hsrc p hp
    exact M.negConstraints_sound ρ l (hnone l hl) p.2 hmem
  have hge : 0 < (combineForms items).eval ρ := by
    rw [AffineForm.eval]
    have hsum : 0 ≤ ∑ x : σ.vars, (combineForms items).coeff x * (ρ x : ℤ) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hvars x) (Int.natCast_nonneg (ρ x))
    omega
  omega

/-! ## Certificate 2: Linear equality entailment for positive equality literals -/

/-- Weighted signed combination of equality differences `u - v`. -/
def combineSigned {V : Type u} : List (ℤ × AffineForm V) → AffineForm V
  | [] => AffineForm.zero
  | (w, F) :: rest => (F.scale w).add (combineSigned rest)

theorem combineSigned_eval_zero [Fintype σ.vars] (ρ : σ.vars → ℕ)
    (items : List (ℤ × AffineForm σ.vars))
    (hzero : ∀ p ∈ items, p.2.eval ρ = 0) :
    (combineSigned items).eval ρ = 0 := by
  induction items with
  | nil => simp [combineSigned, AffineForm.eval_zero]
  | cons p rest ih =>
      rcases p with ⟨w, F⟩
      rw [combineSigned, AffineForm.eval_add, AffineForm.eval_scale,
          hzero (w, F) List.mem_cons_self, ih fun q hq => hzero q (List.mem_cons_of_mem _ hq)]
      ring

/-- An equality-entailment certificate proves a clause containing `.pos (.inr (s, t))`
    by combining negated disequalities (`u = v`) into `k * (s - t)` with `k ≠ 0`. -/
theorem clause_valid_of_eq_entail [Fintype σ.vars] [DecidableEq σ.vars]
    (M : AffineModel σ) (c : List (Lit (Test σ)))
    (s t : Term σ) (hpos : Lit.pos (.inr (s, t)) ∈ c)
    (k : ℤ) (hk : k ≠ 0)
    (items : List (ℤ × AffineForm σ.vars))
    (hsrc : ∀ p ∈ items, ∃ u v, Lit.neg (.inr (u, v)) ∈ c ∧
      p.2 = (M.termForm u).sub (M.termForm v))
    (hconst : (combineSigned items).const = k * ((M.termForm s).sub (M.termForm t)).const)
    (hvars : ∀ x : σ.vars,
      (combineSigned items).coeff x = k * ((M.termForm s).sub (M.termForm t)).coeff x) :
    ∀ ρ : σ.vars → ℕ, ∃ l ∈ c, @TrueAt σ ℕ M.structureOf ρ l := by
  intro ρ
  by_contra hnone
  push Not at hnone
  have hzero : (combineSigned items).eval ρ = 0 := by
    refine combineSigned_eval_zero ρ items fun p hp => ?_
    obtain ⟨u, v, hneg, hpEq⟩ := hsrc p hp
    have huv : @realizeTerm σ ℕ M.structureOf ρ u = @realizeTerm σ ℕ M.structureOf ρ v :=
      Classical.byContradiction (hnone _ hneg)
    rw [hpEq, AffineForm.eval_sub, M.termForm_eval, M.termForm_eval, huv, sub_self]
  have heqForm : (combineSigned items).eval ρ = k * ((M.termForm s).sub (M.termForm t)).eval ρ := by
    rw [AffineForm.eval, hconst, AffineForm.eval, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hvars x]; ring
  rw [hzero] at heqForm
  have hdiff : ((M.termForm s).sub (M.termForm t)).eval ρ = 0 :=
    (mul_eq_zero.mp heqForm.symm).resolve_left hk
  rw [AffineForm.eval_sub, M.termForm_eval, M.termForm_eval] at hdiff
  have hst : @realizeTerm σ ℕ M.structureOf ρ s = @realizeTerm σ ℕ M.structureOf ρ t := by
    omega
  exact hnone _ hpos hst

/-! ## Certificate 3: Modular congruence contradiction (e.g. disjoint constructor images `2x+1 ≠ 2y`) -/

/-- A modular contradiction certificate proves a clause universally true over `ℕ` when an
    integer linear combination of negated disequalities (`uⱼ = vⱼ`) has every variable
    coefficient divisible by `m` while its constant term is *not* divisible by `m`. -/
theorem clause_valid_of_mod_contradiction [Fintype σ.vars] [DecidableEq σ.vars]
    (M : AffineModel σ) (c : List (Lit (Test σ)))
    (m : ℤ)
    (items : List (ℤ × AffineForm σ.vars))
    (hsrc : ∀ p ∈ items, ∃ u v, Lit.neg (.inr (u, v)) ∈ c ∧
      p.2 = (M.termForm u).sub (M.termForm v))
    (hvars : ∀ x : σ.vars, m ∣ (combineSigned items).coeff x)
    (hconst : ¬ m ∣ (combineSigned items).const) :
    ∀ ρ : σ.vars → ℕ, ∃ l ∈ c, @TrueAt σ ℕ M.structureOf ρ l := by
  intro ρ
  by_contra hnone
  push Not at hnone
  have hzero : (combineSigned items).eval ρ = 0 := by
    refine combineSigned_eval_zero ρ items fun p hp => ?_
    obtain ⟨u, v, hneg, hpEq⟩ := hsrc p hp
    have huv : @realizeTerm σ ℕ M.structureOf ρ u = @realizeTerm σ ℕ M.structureOf ρ v :=
      Classical.byContradiction (hnone _ hneg)
    rw [hpEq, AffineForm.eval_sub, M.termForm_eval, M.termForm_eval, huv, sub_self]
  have hsumDvd : m ∣ ∑ x : σ.vars, (combineSigned items).coeff x * (ρ x : ℤ) :=
    Finset.dvd_sum fun x _ => dvd_mul_of_dvd_left (hvars x) _
  have hconstEq : (combineSigned items).const =
      -(∑ x : σ.vars, (combineSigned items).coeff x * (ρ x : ℤ)) := by
    rw [AffineForm.eval] at hzero
    omega
  exact hconst (hconstEq ▸ dvd_neg.mpr hsumDvd)

/-! ## Concrete instantiations: `StrictSerialOrder` and `Successor` -/

namespace Examples

open Mettapedia.Logic.SaturatedModels.Obstruction

instance : Fintype StrictSerialOrder.Var where
  elems := {.x, .y, .z}
  complete := fun | .x => by simp | .y => by simp | .z => by simp

/-- Infinite affine model of `StrictSerialOrder.clauses`: `s(x) = x + 1`, `lt(x, y) ⇔ x - y + 1 ≤ 0`. -/
def strictOrderModel : AffineModel StrictSerialOrder.sig where
  constVal _ := 0
  funBias _ := 1
  funCoeff _ _ := 1
  relBias _ := 1
  relCoeff _ := ![1, -1]

theorem strictOrder_infinite_model :
    @Models StrictSerialOrder.sig StrictSerialOrder.clauses ℕ strictOrderModel.structureOf := by
  intro c hc
  simp only [StrictSerialOrder.clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · -- Clause 1: `¬lt(x, x)`. Negating gives `1 + x - x ≤ 0`, i.e., `1 ≤ 0`.
    refine clause_valid_of_farkas strictOrderModel _
      [(1, strictOrderModel.atomForm (StrictSerialOrder.ltA (.var .x) (.var .x)))]
      (by intro p hp; simp at hp; subst hp; exact ⟨_, List.mem_cons_self, by simp [AffineModel.negConstraints]⟩)
      (by decide) (by intro v; cases v <;> decide)
  · -- Clause 2: `¬lt(x, y) ∨ ¬lt(y, z) ∨ lt(x, z)`.
    -- Negating gives `(1 + x - y) + (1 + y - z) + (1 - (1 + x - z)) = 2 ≤ 0`.
    refine clause_valid_of_farkas strictOrderModel _
      [(1, strictOrderModel.atomForm (StrictSerialOrder.ltA (.var .x) (.var .y))),
       (1, strictOrderModel.atomForm (StrictSerialOrder.ltA (.var .y) (.var .z))),
       (1, ⟨1 - (strictOrderModel.atomForm (StrictSerialOrder.ltA (.var .x) (.var .z))).const,
            fun v => -(strictOrderModel.atomForm (StrictSerialOrder.ltA (.var .x) (.var .z))).coeff v⟩)]
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self, by simp [AffineModel.negConstraints]⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [AffineModel.negConstraints]⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            by simp [AffineModel.negConstraints]⟩)
      (by decide) (by intro v; cases v <;> decide)
  · -- Clause 3: `lt(x, s(x))`. Negating gives `1 - (1 + x - (x + 1)) = 1 ≤ 0`.
    refine clause_valid_of_farkas strictOrderModel _
      [(1, ⟨1 - (strictOrderModel.atomForm (StrictSerialOrder.ltA (.var .x) (StrictSerialOrder.succT (.var .x)))).const,
            fun v => -(strictOrderModel.atomForm (StrictSerialOrder.ltA (.var .x) (StrictSerialOrder.succT (.var .x)))).coeff v⟩)]
      (by intro p hp; simp at hp; subst hp; exact ⟨_, List.mem_cons_self, by simp [AffineModel.negConstraints]⟩)
      (by decide) (by intro v; cases v <;> decide)

/-- Infinite affine model of `Successor.clauses` using `s(x) = 2x + 1`, `0 ↦ 0`
    (generalizing `DiscreteRay` inside the unified `AffineModel` framework). -/
def successorBranchModel : AffineModel Successor.signature where
  constVal _ := 0
  funBias _ := 1
  funCoeff _ _ := 2
  relBias r := r.elim
  relCoeff r := r.elim

theorem successor_infinite_model :
    @Models Successor.signature Successor.clauses ℕ successorBranchModel.structureOf := by
  intro c hc
  simp only [Successor.clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- Clause 1: `s(false) ≠ s(true) ∨ false = true` via equality entailment with `k = 2`.
    refine clause_valid_of_eq_entail successorBranchModel _ (.var false) (.var true)
      (List.mem_cons_of_mem _ List.mem_cons_self) 2 (by decide)
      [(1, (successorBranchModel.termForm (Successor.applyStep (.var false))).sub
           (successorBranchModel.termForm (Successor.applyStep (.var true))))]
      (by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨_, _, List.mem_cons_self, rfl⟩)
      (by decide) (by intro v; cases v <;> decide)
  · -- Clause 2: `s(false) ≠ 0` via Farkas contradiction `1 + 2*false ≤ 0`.
    refine clause_valid_of_farkas successorBranchModel _
      [(1, (successorBranchModel.termForm (Successor.applyStep (.var false))).sub
           (successorBranchModel.termForm (.const ())))]
      (by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨_, List.mem_cons_self, by simp [AffineModel.negConstraints]⟩)
      (by decide) (by intro v; cases v <;> decide)

/-- Two disjoint injections (`f(x) = 2x + 1`, `g(y) = 2y`): cannot be certified by
    inequalities alone because `2x + 1 - 2y` changes sign, but certified in 1 step by
    `clause_valid_of_mod_contradiction` with modulus `m = 2`. -/
inductive DisjFunc where | f | g deriving DecidableEq

abbrev disjSig : LPSignature where
  constants := Empty
  vars := Bool
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := DisjFunc
  functionArity := fun _ => 1

def disjClauses : Problem disjSig :=
  [ [.neg (.inr (.app DisjFunc.f ![.var false], .app DisjFunc.f ![.var true])),
     .pos (.inr (.var false, .var true))],
    [.neg (.inr (.app DisjFunc.g ![.var false], .app DisjFunc.g ![.var true])),
     .pos (.inr (.var false, .var true))],
    [.neg (.inr (.app DisjFunc.f ![.var false], .app DisjFunc.g ![.var true]))] ]

def disjParityModel : AffineModel disjSig where
  constVal c := c.elim
  funBias | .f => 1 | .g => 0
  funCoeff _ _ := 2
  relBias r := r.elim
  relCoeff r := r.elim

theorem disjParity_infinite_model :
    @Models disjSig disjClauses ℕ disjParityModel.structureOf := by
  intro c hc
  simp only [disjClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · refine clause_valid_of_eq_entail disjParityModel _ (.var false) (.var true)
      (List.mem_cons_of_mem _ List.mem_cons_self) 2 (by decide)
      [(1, (disjParityModel.termForm (.app DisjFunc.f ![.var false])).sub
           (disjParityModel.termForm (.app DisjFunc.f ![.var true])))]
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨_, _, List.mem_cons_self, rfl⟩)
      (by decide) (by intro v; cases v <;> decide)
  · refine clause_valid_of_eq_entail disjParityModel _ (.var false) (.var true)
      (List.mem_cons_of_mem _ List.mem_cons_self) 2 (by decide)
      [(1, (disjParityModel.termForm (.app DisjFunc.g ![.var false])).sub
           (disjParityModel.termForm (.app DisjFunc.g ![.var true])))]
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨_, _, List.mem_cons_self, rfl⟩)
      (by decide) (by intro v; cases v <;> decide)
  · refine clause_valid_of_mod_contradiction disjParityModel _ 2
      [(1, (disjParityModel.termForm (.app DisjFunc.f ![.var false])).sub
           (disjParityModel.termForm (.app DisjFunc.g ![.var true])))]
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨_, _, List.mem_cons_self, rfl⟩)
      (by intro v; cases v <;> decide)
      (by decide)

end Examples

/-! ## Axiom audit -/

#print axioms AffineModel.termForm_eval
#print axioms AffineModel.atomForm_eval
#print axioms clause_valid_of_farkas
#print axioms clause_valid_of_eq_entail
#print axioms clause_valid_of_mod_contradiction
#print axioms Examples.strictOrder_infinite_model
#print axioms Examples.successor_infinite_model
#print axioms Examples.disjParity_infinite_model

end Mettapedia.Logic.SaturatedModels.Affine
