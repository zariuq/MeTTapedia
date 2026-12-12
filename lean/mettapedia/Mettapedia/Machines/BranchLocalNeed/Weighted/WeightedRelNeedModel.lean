module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Multiset.Basic
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceSpec

/-!
# Weighted Relational Semantics of Call-Time Choice: Comonoids, Parameter Semirings, and Collapse

This module constructs the weighted relational model (`Rel_S`) over a semiring
`S` and develops the comonoid structures that distinguish:
1. **Eager evaluation (`seq`):** diagonal comonoid on ground value webs `A`, where
   copying is `a ↦ (a, a)` and discarding is `a ↦ 1`.
2. **Call-time choice (`need`):** the affine-sharing comonoid on the pointed web
   `NeedWeb A = Option A` (`none` = never forced, `some a` = forced at least once
   with memoized value `a`), where weakening is `none ↦ 1, some a ↦ 0` and
   contraction maps `some a` to `(some a, some a) + (some a, none) + (none, some a)`.
3. **Run-time choice (`delay`, `quote`):** finite sequence webs `List A` (developed
   with bounded fuel and adequacy in `StressAndCommitments.lean`).

We also establish:
* **Failure of the Seely isomorphism** for `NeedWeb`:
  `card (NeedWeb (A ⊕ B)) < card (NeedWeb A × NeedWeb B)` for nonempty `A, B`.
* **Recursive comonoid lifting** `liftNeedComonoid` for arbitrary value webs `V`
  that already carry a comonoid (supporting cells inside data values and nested cells).
* **The 3-state ordered comonoid** `OrderedNeedWeb A = unused | first a | cached a`
  for noncommutative weights and event traces (`emit`), where the producer's
  effect is paid chronologically at the *first* (leftmost) force site and
  subsequent forces read `cached a` with unit weight; its comonoid laws arise
  directly from convolution of its partial monoid `OrderedNeedWeb.mul?`.
* **Stratified `collapse`:** proof that `collapse` is not monotone in `Rel_ℕ`,
  that unstratified recursion through `collapse` has no fixed point, that
  stage-stratified `collapse` is compositional on need-closed computations, and
  that open `collapse` distinguishes pre-forced (`cached`) from inside-forced
  (`first`) cells.

## References

* J.-Y. Girard, "Linear Logic", *Theor. Comput. Sci.* 50(1):1–102, 1987; and
  R. A. G. Seely, "Linear Logic, *-Autonomous Categories and Cofree Coalgebras",
  *Contemp. Math.* 92:371–382, 1989 (exponential comonoids and the Seely
  isomorphism).
* J. Laird, G. Manzonetto, G. McCusker, and M. Pagani, "Weighted Relational
  Models of Typed Lambda-Calculi", *LICS 2013*, pp. 301–310; and T. Ehrhard,
  "An Introduction to Differential Linear Logic: Proof-Nets, Models and
  Antiderivatives", *Math. Struct. Comput. Sci.* 28(7):995–1060, 2018
  (weighted relational categories `Rel_S`).
* P.-A. Melliès, "Categorical Semantics of Linear Logic", *Panoramas et
  Synthèses* 27:1–196, 2009 (monoidal categories of comonoids).
* H. Hussmann, "Nondeterministic Algebraic Specifications and Nonconfluent Term
  Rewriting", *J. Logic Program.* 12(3):237–255, 1992; and
  J. C. González-Moreno, M. T. Hortalá-González, F. J. López-Fraguas, and
  M. Rodríguez-Artalejo, "An Approach to Declarative Programming Based on a
  Rewriting Logic", *J. Logic Program.* 40(1):47–87, 1999 (call-time choice).
* K. R. Apt, H. A. Blair, and A. Walker, "Towards a Theory of Declarative
  Knowledge", in *Foundations of Deductive Databases and Logic Programming*,
  pp. 89–148, 1988 (stratification of non-monotone operators).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BranchLocalNeed.Weighted

open scoped BigOperators

/-! ## 1. Weighted Relations over a Commutative Semiring -/

/-- A weighted relation between webs `A` and `B` over a semiring `S`. -/
abbrev WRel (S : Type*) (A B : Type*) := A → B → S

/-- A weighted state (or answer distribution/multiset) over web `A`. -/
abbrev WState (S : Type*) (A : Type*) := A → S

namespace WRel

variable {S : Type*} [CommSemiring S]

/-- Identity weighted relation on a web with decidable equality. -/
def id (A : Type*) [DecidableEq A] : WRel S A A :=
  fun a₁ a₂ => if a₁ = a₂ then 1 else 0

/-- Relational composition in `Rel_S` over a finite intermediate web `B`. -/
def comp {A B C : Type*} [Fintype B] (R : WRel S A B) (T : WRel S B C) : WRel S A C :=
  fun a c => ∑ b : B, R a b * T b c

/-- Action of a weighted relation on a weighted state. -/
def applyState {A B : Type*} [Fintype A] (w : WState S A) (R : WRel S A B) : WState S B :=
  fun b => ∑ a : A, w a * R a b

/-- Tensor product of weighted relations on product webs. -/
def tensor {A₁ B₁ A₂ B₂ : Type*} (R₁ : WRel S A₁ B₁) (R₂ : WRel S A₂ B₂) :
    WRel S (A₁ × A₂) (B₁ × B₂) :=
  fun p q => R₁ p.1 q.1 * R₂ p.2 q.2

/-- Pointwise sum of weighted relations (`choose`). -/
def add {A B : Type*} (R₁ R₂ : WRel S A B) : WRel S A B :=
  fun a b => R₁ a b + R₂ a b

/-- Zero weighted relation (`fail`). -/
def zero (A B : Type*) : WRel S A B :=
  fun _ _ => 0

@[simp]
theorem comp_id_right {A B : Type*} [Fintype B] [DecidableEq B] (R : WRel S A B) :
    comp R (id B) = R := by
  funext a b
  simp [comp, id]

@[simp]
theorem comp_id_left {A B : Type*} [Fintype A] [DecidableEq A] (R : WRel S A B) :
    comp (id A) R = R := by
  funext a b
  simp [comp, id]

theorem comp_assoc {A B C D : Type*} [Fintype B] [Fintype C]
    (R : WRel S A B) (T : WRel S B C) (U : WRel S C D) :
    comp (comp R T) U = comp R (comp T U) := by
  funext a d
  simp only [comp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_assoc]

end WRel

/-! ## 2. Comonoids in `Rel_S` -/

/-- A comonoid structure on a finite web `W` in `Rel_S`:
weakening `counit : W → S` and contraction `comult : W → W × W → S`
satisfying left counitality, right counitality, and coassociativity. -/
structure WebComonoid (S : Type*) [CommSemiring S] (W : Type*) [Fintype W] [DecidableEq W] where
  counit : W → S
  comult : W → (W × W) → S
  left_counit : ∀ w w₂ : W, (∑ w₁ : W, comult w (w₁, w₂) * counit w₁) =
    if w = w₂ then 1 else 0
  right_counit : ∀ w w₁ : W, (∑ w₂ : W, comult w (w₁, w₂) * counit w₂) =
    if w = w₁ then 1 else 0
  coassoc : ∀ w w₁ w₂ w₃ : W,
    (∑ u : W, comult w (u, w₃) * comult u (w₁, w₂)) =
      (∑ v : W, comult w (w₁, v) * comult v (w₂, w₃))

/-- A cocommutative comonoid on a finite web `W` in `Rel_S`. -/
structure SymWebComonoid (S : Type*) [CommSemiring S] (W : Type*) [Fintype W] [DecidableEq W]
    extends WebComonoid S W where
  cocomm : ∀ w w₁ w₂ : W, comult w (w₁, w₂) = comult w (w₂, w₁)

/-- Helper lemma decomposing a finite sum over `Option A` into `none` and `some a`. -/
@[simp]
theorem sum_option {S : Type*} [AddCommMonoid S] {A : Type*} [Fintype A]
    (f : Option A → S) :
    (∑ u : Option A, f u) = f none + ∑ a : A, f (some a) :=
  Fintype.sum_option f

/-- Helper lemma decomposing a finite sum over `W₁ × W₂` into nested sums. -/
theorem sum_prod {S : Type*} [AddCommMonoid S] {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f : W₁ × W₂ → S) :
    (∑ p : W₁ × W₂, f p) = ∑ x₁ : W₁, ∑ x₂ : W₂, f (x₁, x₂) :=
  Fintype.sum_prod_type f

/-! ### 2a. Ground (Eager Value) Diagonal Comonoid -/

section GroundComonoid

variable {S : Type*} [CommSemiring S] {A : Type*} [Fintype A] [DecidableEq A]

/-- Ground value weakening: every value can be discarded with weight `1`. -/
def groundCounit : A → S := fun _ => 1

/-- Ground value contraction: diagonal duplication `a ↦ (a, a)`. -/
def groundComult : A → (A × A) → S :=
  fun a p => if p.1 = a ∧ p.2 = a then 1 else 0

/-- Ground value types carry a symmetric comonoid structure via diagonal duplication. -/
def groundSymComonoid : SymWebComonoid S A where
  counit := groundCounit
  comult := groundComult
  left_counit a a₂ := by
    rw [Fintype.sum_eq_single a (fun w₁ h => by simp [groundComult, h])]
    simp [groundComult, groundCounit, eq_comm]
  right_counit a a₁ := by
    rw [Fintype.sum_eq_single a (fun w₂ h => by simp [groundComult, h])]
    simp [groundComult, groundCounit, eq_comm]
  coassoc a a₁ a₂ a₃ := by
    rw [Fintype.sum_eq_single a (fun u h => by simp [groundComult, h]),
      Fintype.sum_eq_single a (fun v h => by simp [groundComult, h])]
    by_cases h1 : a₁ = a <;> by_cases h2 : a₂ = a <;> by_cases h3 : a₃ = a <;>
      simp [groundComult, h1, h2, h3]
  cocomm a a₁ a₂ := by
    simp only [groundComult]
    by_cases h1 : a₁ = a <;> by_cases h2 : a₂ = a <;> simp [h1, h2]

end GroundComonoid

/-! ### 2b. The Affine-Sharing (`NeedWeb`) Comonoid -/

/-- The web of a memoized `need` cell over value web `A`:
`none` (`*`) means "never forced"; `some a` means "forced at least once, caching `a`". -/
abbrev NeedWeb (A : Type*) := Option A

section NeedComonoid

variable {S : Type*} [CommSemiring S] {A : Type*} [Fintype A] [DecidableEq A]

/-- Weakening on `NeedWeb A`: `none ↦ 1` (an unused cell is never forced) and `some a ↦ 0`. -/
def needCounit : NeedWeb A → S
  | none => 1
  | some _ => 0

/-- Contraction on `NeedWeb A`:
* `none` splits only as `(none, none)`.
* `some a` splits into the three nonempty usage patterns
  `(some a, some a)`, `(some a, none)`, and `(none, some a)`. -/
def needComult : NeedWeb A → (NeedWeb A × NeedWeb A) → S
  | none, (none, none) => 1
  | some a, (some a₁, some a₂) => if a₁ = a ∧ a₂ = a then 1 else 0
  | some a, (some a₁, none) => if a₁ = a then 1 else 0
  | some a, (none, some a₂) => if a₂ = a then 1 else 0
  | _, _ => 0

omit [Fintype A] in
theorem needComult_cocomm (u u₁ u₂ : NeedWeb A) :
    (needComult u (u₁, u₂) : S) = needComult u (u₂, u₁) := by
  cases u with
  | none => cases u₁ <;> cases u₂ <;> rfl
  | some a => cases u₁ <;> cases u₂ <;> simp [needComult, and_comm]

theorem needComult_left_counit (u u₂ : NeedWeb A) :
    (∑ u₁ : NeedWeb A, needComult u (u₁, u₂) * needCounit u₁ : S) =
      if u = u₂ then 1 else 0 := by
  rw [sum_option]
  simp only [needCounit, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
  cases u <;> cases u₂ <;> simp [needComult, eq_comm]

theorem needComult_right_counit (u u₁ : NeedWeb A) :
    (∑ u₂ : NeedWeb A, needComult u (u₁, u₂) * needCounit u₂ : S) =
      if u = u₁ then 1 else 0 := by
  simpa only [needComult_cocomm u u₁] using needComult_left_counit (S := S) u u₁

/-- Explicit characterization of the ternary contraction on `NeedWeb A`:
`some a` splits into `(u₁, u₂, u₃)` with weight `1` iff every `uᵢ ∈ {none, some a}`
and at least one `uᵢ = some a`. -/
def needTernary (u u₁ u₂ u₃ : NeedWeb A) : S :=
  match u with
  | none => if u₁ = none ∧ u₂ = none ∧ u₃ = none then 1 else 0
  | some a =>
      if (u₁ = none ∨ u₁ = some a) ∧
         (u₂ = none ∨ u₂ = some a) ∧
         (u₃ = none ∨ u₃ = some a) ∧
         (u₁ = some a ∨ u₂ = some a ∨ u₃ = some a)
      then 1 else 0

theorem needComult_coassoc_lhs (u u₁ u₂ u₃ : NeedWeb A) :
    (∑ w : NeedWeb A, needComult u (w, u₃) * needComult w (u₁, u₂) : S) =
      needTernary u u₁ u₂ u₃ := by
  rw [sum_option]
  cases u with
  | none =>
      rw [Finset.sum_eq_zero (fun a _ => by cases u₃ <;> simp [needComult]), add_zero]
      cases u₁ <;> cases u₂ <;> cases u₃ <;> simp [needComult, needTernary]
  | some a =>
      rw [Fintype.sum_eq_single a (fun x hx => by cases u₃ <;> simp [needComult, hx])]
      cases u₁ <;> cases u₂ <;> cases u₃ <;> simp only [needComult, needTernary] <;>
        split_ifs <;> simp_all

theorem needComult_coassoc (u u₁ u₂ u₃ : NeedWeb A) :
    (∑ w : NeedWeb A, needComult u (w, u₃) * needComult w (u₁, u₂) : S) =
      (∑ v : NeedWeb A, needComult u (u₁, v) * needComult v (u₂, u₃) : S) := by
  have rhs_swap :
      (∑ v : NeedWeb A, needComult u (u₁, v) * needComult v (u₂, u₃) : S) =
        ∑ v : NeedWeb A, needComult u (v, u₁) * needComult v (u₂, u₃) :=
    Finset.sum_congr rfl fun v _ => by rw [needComult_cocomm u u₁ v]
  rw [needComult_coassoc_lhs, rhs_swap, needComult_coassoc_lhs]
  cases u with
  | none => cases u₁ <;> cases u₂ <;> cases u₃ <;> simp [needTernary]
  | some a =>
      simp only [needTernary]
      by_cases h1n : u₁ = none <;> by_cases h2n : u₂ = none <;> by_cases h3n : u₃ = none <;>
        by_cases h1s : u₁ = some a <;> by_cases h2s : u₂ = some a <;> by_cases h3s : u₃ = some a <;>
        simp [h1n, h2n, h3n, h1s, h2s, h3s]

/-- The affine-sharing comonoid on `NeedWeb A = Option A`. -/
def needSymComonoid : SymWebComonoid S (NeedWeb A) where
  counit := needCounit
  comult := needComult
  left_counit := needComult_left_counit
  right_counit := needComult_right_counit
  coassoc := needComult_coassoc
  cocomm := needComult_cocomm

/-- Composition with a `need` binder in `Rel_S`:
given a producer state `w : WState S A` and a body relation `body : WRel S (NeedWeb A) B`,
`bindNeed w body b = (∑ a, w a * body (some a) b) + body none b`. -/
def bindNeed {B : Type*} (w : WState S A) (body : WRel S (NeedWeb A) B) : WState S B :=
  fun b => (∑ a : A, w a * body (some a) b) + body none b

/-- Forcing a `need` cell in `Rel_S` extracts `a` from `some a` and rejects `none`. -/
def forceNeedRel : WRel S (NeedWeb A) A
  | none, _ => 0
  | some a₁, a₂ => if a₁ = a₂ then 1 else 0

/-- Positive law: forcing a fresh `need` cell once reproduces the producer's exact weights. -/
theorem bindNeed_forceNeedRel (w : WState S A) :
    bindNeed w forceNeedRel = w := by
  funext a; simp [bindNeed, forceNeedRel]

omit [DecidableEq A] in
/-- Positive law: discarding a `need` cell (`needCounit`) ignores the producer's weights
and always yields weight `1`. -/
theorem bindNeed_discard (w : WState S A) :
    (∑ u : NeedWeb A, (match u with | none => 1 | some a => w a) * needCounit u : S) = 1 := by
  rw [sum_option]; simp [needCounit]

/-- Positive law: forcing a `need` cell twice and pairing the results yields the
diagonal distribution `(a, a)` with weight `w a` (call-time choice). -/
theorem bindNeed_double_diagonal (w : WState S A) (a₁ a₂ : A) :
    bindNeed w (fun u (p : A × A) =>
      ∑ u₁ : NeedWeb A, ∑ u₂ : NeedWeb A,
        needComult u (u₁, u₂) * forceNeedRel u₁ p.1 * forceNeedRel u₂ p.2) (a₁, a₂) =
      if a₁ = a₂ then w a₁ else 0 := by
  simp only [bindNeed]
  have hnone :
      (∑ u₁ : NeedWeb A, ∑ u₂ : NeedWeb A,
        needComult (none : NeedWeb A) (u₁, u₂) * forceNeedRel u₁ a₁ * forceNeedRel u₂ a₂ : S) = 0 := by
    rw [sum_option]; simp [needComult, forceNeedRel]
  have hbody : ∀ a : A,
      (∑ u₁ : NeedWeb A, ∑ u₂ : NeedWeb A,
        needComult (some a) (u₁, u₂) * forceNeedRel u₁ a₁ * forceNeedRel u₂ a₂ : S) =
        if a₁ = a ∧ a₂ = a then 1 else 0 := fun a => by
    rw [sum_option]
    simp only [forceNeedRel, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_eq_single a₁ (fun x hx => by simp [hx])]
    simp only [↓reduceIte, mul_one, sum_option]
    rw [Fintype.sum_eq_single a₂ (fun y hy => by simp [hy])]
    simp [needComult]
  rw [hnone, add_zero]
  simp only [hbody]
  rw [Fintype.sum_eq_single a₁ (fun a ha => by simp [Ne.symm ha])]
  by_cases h : a₁ = a₂ <;> simp [h, eq_comm]

end NeedComonoid

/-! ## 3. Failure of the Seely Isomorphism for `NeedWeb` -/

section NoSeely

/-- `NeedWeb (A ⊕ B)` has cardinality `1 + |A| + |B|`, whereas
`NeedWeb A × NeedWeb B` has cardinality `(1 + |A|) * (1 + |B|) = 1 + |A| + |B| + |A| * |B|`.
Whenever `A` and `B` are nonempty, the two webs do not even have the same cardinality. -/
theorem needWeb_no_seely_card (A B : Type*) [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] :
    Fintype.card (NeedWeb (A ⊕ B)) < Fintype.card (NeedWeb A × NeedWeb B) := by
  have hmul : 0 < Fintype.card A * Fintype.card B :=
    Nat.mul_pos Fintype.card_pos Fintype.card_pos
  simp only [NeedWeb, Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- Concrete witness: for `A = Unit` and `B = Unit`, `NeedWeb (Unit ⊕ Unit)` has 3 elements,
while `NeedWeb Unit × NeedWeb Unit` has 4 elements (the pair `(some (), some ())` simultaneously
forces both cells, which has no counterpart in `NeedWeb (Unit ⊕ Unit)`). -/
theorem needWeb_unit_cards :
    Fintype.card (NeedWeb (Unit ⊕ Unit)) = 3 ∧
      Fintype.card (NeedWeb Unit × NeedWeb Unit) = 4 := by
  decide

/-- Genuine Seely non-isomorphism theorem: for any nonempty finite webs `A` and `B`,
there is no equivalence (bijection) between `NeedWeb (A ⊕ B)` and `NeedWeb A × NeedWeb B`. -/
theorem needWeb_no_seely_equiv (A B : Type*) [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] :
    IsEmpty (NeedWeb (A ⊕ B) ≃ NeedWeb A × NeedWeb B) :=
  ⟨fun e => absurd (Fintype.card_congr e) (Nat.ne_of_lt (needWeb_no_seely_card A B))⟩

end NoSeely

/-! ## 4. Recursive Comonoid Lifting and Tensor Products (Cells in Data & Nested Cells) -/

section RecursiveComonoid

variable {S : Type*} [CommSemiring S]

private theorem sum_prod_mul_mul {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f₁ g₁ : W₁ → S) (f₂ g₂ : W₂ → S) :
    (∑ x : W₁ × W₂, (f₁ x.1 * f₂ x.2) * (g₁ x.1 * g₂ x.2)) =
      (∑ x₁ : W₁, f₁ x₁ * g₁ x₁) * (∑ x₂ : W₂, f₂ x₂ * g₂ x₂) := by
  rw [sum_prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x₂ _ => mul_mul_mul_comm _ _ _ _

/-- Tensor product of two web comonoids in `Rel_S`: models pairs and multi-field
constructors containing memoized cells or thunks, as well as multi-variable contexts. -/
def tensorWebComonoid {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    (C₁ : WebComonoid S W₁) (C₂ : WebComonoid S W₂) : WebComonoid S (W₁ × W₂) where
  counit p := C₁.counit p.1 * C₂.counit p.2
  comult p q := C₁.comult p.1 (q.1.1, q.2.1) * C₂.comult p.2 (q.1.2, q.2.2)
  left_counit := fun ⟨w₁, w₂⟩ ⟨u₁, u₂⟩ => by
    rw [sum_prod_mul_mul (fun x₁ => C₁.comult w₁ (x₁, u₁)) C₁.counit
      (fun x₂ => C₂.comult w₂ (x₂, u₂)) C₂.counit, C₁.left_counit, C₂.left_counit]
    by_cases h1 : w₁ = u₁ <;> by_cases h2 : w₂ = u₂ <;> simp [Prod.ext_iff, h1, h2]
  right_counit := fun ⟨w₁, w₂⟩ ⟨u₁, u₂⟩ => by
    rw [sum_prod_mul_mul (fun x₁ => C₁.comult w₁ (u₁, x₁)) C₁.counit
      (fun x₂ => C₂.comult w₂ (u₂, x₂)) C₂.counit, C₁.right_counit, C₂.right_counit]
    by_cases h1 : w₁ = u₁ <;> by_cases h2 : w₂ = u₂ <;> simp [Prod.ext_iff, h1, h2]
  coassoc := fun ⟨w₁, w₂⟩ ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ => by
    rw [sum_prod_mul_mul (fun u₁ => C₁.comult w₁ (u₁, c₁)) (fun u₁ => C₁.comult u₁ (a₁, b₁))
        (fun u₂ => C₂.comult w₂ (u₂, c₂)) (fun u₂ => C₂.comult u₂ (a₂, b₂)),
      sum_prod_mul_mul (fun v₁ => C₁.comult w₁ (a₁, v₁)) (fun v₁ => C₁.comult v₁ (b₁, c₁))
        (fun v₂ => C₂.comult w₂ (a₂, v₂)) (fun v₂ => C₂.comult v₂ (b₂, c₂)),
      C₁.coassoc, C₂.coassoc]

/-- Recursive lifting of ANY `WebComonoid S V` to `NeedWeb V = Option V`:
when a memoized cell caches a value of type `V` that itself contains cells
(e.g., `S (.need ℓ)` or `Pair (.need ℓ₁) (.need ℓ₂)`), two forces of the outer cell
share the inner cell(s) via `C.comult`. -/
def liftNeedComult {V : Type*} [DecidableEq V] (comultV : V → V × V → S) :
    NeedWeb V → NeedWeb V × NeedWeb V → S
  | none, (none, none) => 1
  | some v, (some v₁, some v₂) => comultV v (v₁, v₂)
  | some v, (some v₁, none) => if v = v₁ then 1 else 0
  | some v, (none, some v₂) => if v = v₂ then 1 else 0
  | _, _ => 0

def liftNeedComonoid {V : Type*} [Fintype V] [DecidableEq V]
    (C : WebComonoid S V) : WebComonoid S (NeedWeb V) where
  counit := needCounit
  comult := liftNeedComult C.comult
  left_counit u u₂ := by
    rw [sum_option]
    simp only [needCounit, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
    cases u <;> cases u₂ <;> simp [liftNeedComult]
  right_counit u u₁ := by
    rw [sum_option]
    simp only [needCounit, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
    cases u <;> cases u₁ <;> simp [liftNeedComult]
  coassoc u u₁ u₂ u₃ := by
    rw [sum_option, sum_option]
    cases u with
    | none =>
        rw [Finset.sum_eq_zero (fun _ _ => by cases u₃ <;> simp [liftNeedComult]),
          Finset.sum_eq_zero (fun _ _ => by cases u₁ <;> simp [liftNeedComult]), add_zero, add_zero]
        cases u₁ <;> cases u₂ <;> cases u₃ <;> simp [liftNeedComult]
    | some v =>
        cases u₁ <;> cases u₂ <;> cases u₃ <;> simp only [liftNeedComult, mul_zero, zero_add, mul_one] <;>
          first | exact C.coassoc v _ _ _ | simp

end RecursiveComonoid

/-! ## 5. The 3-State Ordered Comonoid for Event Traces and Noncommutative Weights -/

/-- When a semiring `S` is noncommutative, or when we observe `(value, event trace)`
pairs where `emit` order matters, a memoized cell's producer trace `τ` is emitted
at the **first** (leftmost) `force` in execution order, while all subsequent forces
read the cached value `a` with an empty trace.
`OrderedNeedWeb A` refines `NeedWeb A` into three states:
* `unused`: never forced in this subcomputation;
* `first a`: forced for the first time in this subcomputation (pays producer weight/trace);
* `cached a`: forced in this subcomputation after having already been forced earlier. -/
inductive OrderedNeedWeb (A : Type*) where
  | unused
  | first (value : A)
  | cached (value : A)
  deriving DecidableEq, Repr

namespace OrderedNeedWeb

variable {A : Type*}

/-- Collapse the chronological distinction between `first a` and `cached a` to `NeedWeb A`. -/
def toNeedWeb : OrderedNeedWeb A → NeedWeb A
  | .unused => none
  | .first a => some a
  | .cached a => some a

/-- Partial monoid multiplication combining the chronological cell-usage modes of
two sequential subcomputations: `unused` is the two-sided unit, `first a` followed
by `cached a` stays `first a`, `cached a` followed by `cached a` stays `cached a`,
and conflicting values or two `first` uses are incompatible (`none`). -/
def mul? [DecidableEq A] : OrderedNeedWeb A → OrderedNeedWeb A → Option (OrderedNeedWeb A)
  | .unused, u => some u
  | u, .unused => some u
  | .first a₁, .cached a₂ => if a₁ = a₂ then some (.first a₁) else none
  | .cached a₁, .cached a₂ => if a₁ = a₂ then some (.cached a₁) else none
  | _, _ => none

theorem mul?_assoc [DecidableEq A] (u₁ u₂ u₃ : OrderedNeedWeb A) :
    (u₁.mul? u₂).bind (·.mul? u₃) = (u₂.mul? u₃).bind (u₁.mul? ·) := by
  cases u₁ <;> cases u₂ <;> cases u₃ <;> simp only [mul?, Option.bind_some, Option.bind_none] <;>
    split_ifs <;> simp_all

end OrderedNeedWeb

section OrderedNeedComonoid

variable {S : Type*} [Semiring S] {A : Type*} [Fintype A] [DecidableEq A]

/-- Weakening on `OrderedNeedWeb A`: only `unused` can be discarded. -/
def orderedNeedCounit : OrderedNeedWeb A → S
  | .unused => 1
  | .first _ => 0
  | .cached _ => 0

/-- Chronological (non-cocommutative) contraction on `OrderedNeedWeb A`:
* `unused` splits only as `(unused, unused)`.
* `first a` splits as `(first a, cached a)` (forced in both: left is first, right reads cache),
  `(first a, unused)` (forced only on left), or `(unused, first a)` (forced only on right).
* `cached a` splits as `(cached a, cached a)`, `(cached a, unused)`, or `(unused, cached a)`. -/
def orderedNeedComult : OrderedNeedWeb A → (OrderedNeedWeb A × OrderedNeedWeb A) → S
  | .unused, (.unused, .unused) => 1
  | .first a, (.first a₁, .cached a₂) => if a₁ = a ∧ a₂ = a then 1 else 0
  | .first a, (.first a₁, .unused) => if a₁ = a then 1 else 0
  | .first a, (.unused, .first a₂) => if a₂ = a then 1 else 0
  | .cached a, (.cached a₁, .cached a₂) => if a₁ = a ∧ a₂ = a then 1 else 0
  | .cached a, (.cached a₁, .unused) => if a₁ = a then 1 else 0
  | .cached a, (.unused, .cached a₂) => if a₂ = a then 1 else 0
  | _, _ => 0

omit [Fintype A] in
/-- `orderedNeedComult` is the convolution comultiplication of the partial monoid
`OrderedNeedWeb.mul?`. -/
theorem orderedNeedComult_eq_mul? (u u₁ u₂ : OrderedNeedWeb A) :
    (orderedNeedComult u (u₁, u₂) : S) = if u₁.mul? u₂ = some u then 1 else 0 := by
  cases u <;> cases u₁ <;> cases u₂ <;> simp only [orderedNeedComult, OrderedNeedWeb.mul?] <;>
    split_ifs <;> simp_all

/-- Sum over `OrderedNeedWeb A` defined directly via `unused`, `first a`, and `cached a`. -/
def sumOrderedNeed (f : OrderedNeedWeb A → S) : S :=
  f .unused + (∑ a : A, f (.first a)) + (∑ a : A, f (.cached a))

private theorem sumOrderedNeed_ite_eq (target : OrderedNeedWeb A) (f : OrderedNeedWeb A → S) :
    sumOrderedNeed (fun w => if target = w then f w else 0) = f target := by
  unfold sumOrderedNeed
  cases target with
  | unused => simp
  | first a =>
      simp only [reduceCtorEq, ↓reduceIte, zero_add, OrderedNeedWeb.first.injEq, add_zero,
        Finset.sum_const_zero]
      rw [Fintype.sum_eq_single a (fun x hx => by simp [Ne.symm hx])]; simp
  | cached a =>
      simp only [reduceCtorEq, ↓reduceIte, zero_add, OrderedNeedWeb.cached.injEq,
        Finset.sum_const_zero]
      rw [Fintype.sum_eq_single a (fun x hx => by simp [Ne.symm hx])]; simp

private theorem sumOrderedNeed_mul_ite_opt (opt : Option (OrderedNeedWeb A))
    (g : OrderedNeedWeb A → S) :
    sumOrderedNeed (fun w => g w * (if opt = some w then (1 : S) else 0)) =
      match opt with | none => 0 | some w => g w := by
  cases opt with
  | none => simp [sumOrderedNeed]
  | some target =>
      have hfun : (fun w => g w * (if some target = some w then (1 : S) else 0)) =
          (fun w => if target = w then g w else 0) := by
        funext w; by_cases h : target = w <;> simp [h]
      rw [hfun, sumOrderedNeed_ite_eq]

theorem orderedNeed_left_counit (u u₂ : OrderedNeedWeb A) :
    sumOrderedNeed (fun u₁ => orderedNeedComult u (u₁, u₂) * orderedNeedCounit u₁ : OrderedNeedWeb A → S) =
      if u = u₂ then 1 else 0 := by
  unfold sumOrderedNeed
  simp only [orderedNeedCounit, mul_zero, Finset.sum_const_zero, add_zero, mul_one,
    orderedNeedComult_eq_mul?, OrderedNeedWeb.mul?, Option.some.injEq, eq_comm]

theorem orderedNeed_right_counit (u u₁ : OrderedNeedWeb A) :
    sumOrderedNeed (fun u₂ => orderedNeedComult u (u₁, u₂) * orderedNeedCounit u₂ : OrderedNeedWeb A → S) =
      if u = u₁ then 1 else 0 := by
  unfold sumOrderedNeed
  simp only [orderedNeedCounit, mul_zero, Finset.sum_const_zero, add_zero, mul_one,
    orderedNeedComult_eq_mul?]
  cases u₁ <;> simp [OrderedNeedWeb.mul?, eq_comm]

theorem orderedNeed_coassoc (u u₁ u₂ u₃ : OrderedNeedWeb A) :
    sumOrderedNeed (fun w => orderedNeedComult u (w, u₃) * orderedNeedComult w (u₁, u₂) : OrderedNeedWeb A → S) =
      sumOrderedNeed (fun v => orderedNeedComult u (u₁, v) * orderedNeedComult v (u₂, u₃) : OrderedNeedWeb A → S) := by
  simp only [orderedNeedComult_eq_mul?]
  rw [sumOrderedNeed_mul_ite_opt (u₁.mul? u₂), sumOrderedNeed_mul_ite_opt (u₂.mul? u₃)]
  have hassoc := OrderedNeedWeb.mul?_assoc u₁ u₂ u₃
  cases h12 : u₁.mul? u₂ <;> cases h23 : u₂.mul? u₃ <;>
    simp only [h12, h23, Option.bind_none, Option.bind_some] at hassoc
  · rfl
  · simp [← hassoc]
  · simp [hassoc]
  · simp [hassoc]

omit [Fintype A] in
/-- Negative control: `orderedNeedComult` is NOT cocommutative when `A` is nonempty,
because `(first a, cached a)` has weight `1` (first use on left, cached use on right),
whereas `(cached a, first a)` has weight `0`. -/
theorem orderedNeedComult_not_cocomm (a : A) :
    orderedNeedComult (.first a) (.first a, .cached a) = (1 : Nat) ∧
      orderedNeedComult (.first a) (.cached a, .first a) = (0 : Nat) := by
  simp [orderedNeedComult]

/-- Exact characterization of where multiplication commutativity in `S` is needed
when collapsing `OrderedNeedWeb A` to `NeedWeb A`:
if `m₁` (with weight `w₁ : S`) does NOT force cell `c` (`unused`) and `m₂`
(with weight `w₂ : S`) DOES force cell `c` (`first a`, with producer weight `w_c : S`),
chronological evaluation multiplies `w₁ * (w_c * w₂)` whereas lexical `need`-binding
at `NeedWeb A` multiplies `w_c * (w₁ * w₂)`. In any `Semiring R`, these agree for all
`w₂` (in particular `w₂ = 1`) iff `w_c` and `w₁` commute. -/
theorem lexical_need_agrees_with_chronological_iff {R : Type*} [Semiring R]
    (w_c w₁ : R) :
    (∀ w₂ : R, w_c * (w₁ * w₂) = w₁ * (w_c * w₂)) ↔ w_c * w₁ = w₁ * w_c :=
  ⟨fun h => by simpa [mul_one] using h 1, fun h w₂ => by rw [← mul_assoc, h, mul_assoc]⟩

end OrderedNeedComonoid

/-- Concrete non-commutative semiring of $2 \times 2$ upper-triangular matrices
$\begin{pmatrix} a & b \\ 0 & c \end{pmatrix}$ over `Nat`, witnessing that
`OrderedNeedComonoid` (`orderedNeed_left_counit`, `orderedNeed_right_counit`,
`orderedNeed_coassoc`) applies over genuinely non-commutative weight semirings. -/
structure UpperTri2Nat where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

namespace UpperTri2Nat

def zero : UpperTri2Nat := ⟨0, 0, 0⟩
def one : UpperTri2Nat := ⟨1, 0, 1⟩
def add (x y : UpperTri2Nat) : UpperTri2Nat := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def mul (x y : UpperTri2Nat) : UpperTri2Nat := ⟨x.a * y.a, x.a * y.b + x.b * y.c, x.c * y.c⟩
def nsmul (n : Nat) (x : UpperTri2Nat) : UpperTri2Nat := ⟨n * x.a, n * x.b, n * x.c⟩

instance : Semiring UpperTri2Nat where
  zero := zero
  one := one
  add := add
  mul := mul
  nsmul := nsmul
  add_assoc := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by
    change add (add _ _) _ = add _ (add _ _); simp [add, Nat.add_assoc]
  zero_add := fun ⟨_, _, _⟩ => by change add zero _ = _; simp [add, zero]
  add_zero := fun ⟨_, _, _⟩ => by change add _ zero = _; simp [add, zero]
  add_comm := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by change add _ _ = add _ _; simp [add, Nat.add_comm]
  nsmul_zero := fun ⟨_, _, _⟩ => by change nsmul 0 _ = zero; simp [nsmul, zero]
  nsmul_succ := fun n ⟨_, _, _⟩ => by
    change nsmul (n + 1) _ = add (nsmul n _) _; simp [nsmul, add, Nat.succ_mul]
  mul_assoc := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by
    change mul (mul _ _) _ = mul _ (mul _ _)
    simp only [mul, mk.injEq]
    exact ⟨Nat.mul_assoc _ _ _, by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.add_assoc],
      Nat.mul_assoc _ _ _⟩
  one_mul := fun ⟨_, _, _⟩ => by change mul one _ = _; simp [mul, one]
  mul_one := fun ⟨_, _, _⟩ => by change mul _ one = _; simp [mul, one]
  left_distrib := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by
    change mul _ (add _ _) = add (mul _ _) (mul _ _)
    simp only [mul, add, mk.injEq]
    exact ⟨Nat.left_distrib _ _ _, by rw [Nat.left_distrib, Nat.left_distrib]; omega,
      Nat.left_distrib _ _ _⟩
  right_distrib := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by
    change mul (add _ _) _ = add (mul _ _) (mul _ _)
    simp only [mul, add, mk.injEq]
    exact ⟨Nat.right_distrib _ _ _, by rw [Nat.right_distrib, Nat.right_distrib]; omega,
      Nat.right_distrib _ _ _⟩
  zero_mul := fun ⟨_, _, _⟩ => by change mul zero _ = zero; simp [mul, zero]
  mul_zero := fun ⟨_, _, _⟩ => by change mul _ zero = zero; simp [mul, zero]

/-- Explicit witness that multiplication in `UpperTri2Nat` is non-commutative, so
`lexical_need_agrees_with_chronological_iff` refutes collapsing `OrderedNeedWeb` to
`NeedWeb` over `UpperTri2Nat`. -/
theorem mul_not_comm :
    let m₁ : UpperTri2Nat := ⟨1, 1, 0⟩
    let m₂ : UpperTri2Nat := ⟨0, 1, 1⟩
    m₁ * m₂ ≠ m₂ * m₁ ∧
      ¬ (∀ w₂ : UpperTri2Nat, m₁ * (m₂ * w₂) = m₂ * (m₁ * w₂)) :=
  ⟨by decide, by rw [lexical_need_agrees_with_chronological_iff]; decide⟩

/-- `orderedNeed_coassoc` instantiated directly over the non-commutative semiring `UpperTri2Nat`. -/
theorem orderedNeed_coassoc_noncomm {A : Type*} [Fintype A] [DecidableEq A]
    (u u₁ u₂ u₃ : OrderedNeedWeb A) :
    sumOrderedNeed (S := UpperTri2Nat)
      (fun w => orderedNeedComult u (w, u₃) * orderedNeedComult w (u₁, u₂)) =
    sumOrderedNeed (S := UpperTri2Nat)
      (fun v => orderedNeedComult u (u₁, v) * orderedNeedComult v (u₂, u₃)) :=
  orderedNeed_coassoc u u₁ u₂ u₃

end UpperTri2Nat

/-! ## 6. Semiring Parameters and Stratification of `collapse` -/

section CollapseStratification

/-- `collapse` reifies a finite-support answer multiset `WState Nat A` into a
deterministic computation returning a single `Multiset A` value:
each `a : A` occurs in the resulting multiset with multiplicity `w a`. -/
def collapseState {A : Type*} [Fintype A] (w : WState Nat A) : Multiset A :=
  Finset.univ.val.bind fun a => Multiset.replicate (w a) a

@[simp]
theorem count_collapseState {A : Type*} [Fintype A] [DecidableEq A]
    (w : WState Nat A) (a : A) :
    (collapseState w).count a = w a := by
  unfold collapseState
  rw [Multiset.count_bind]
  have hmap :
      (Finset.univ.val.map fun x => (Multiset.replicate (w x) x).count a) =
        Finset.univ.val.map fun x => if x = a then w x else 0 :=
    Multiset.map_congr rfl fun x _ => Multiset.count_replicate _ _ _
  rw [hmap]
  change (∑ x : A, if x = a then w x else 0) = w a
  simp

/-- Support finset of a quantitative state `w : WState Nat A` (the qualitative Boolean
image under `n ↦ decide (0 < n)`). -/
def supportFinset {A : Type*} [Fintype A] (w : WState Nat A) : Finset A :=
  Finset.univ.filter fun a => 0 < w a

theorem mem_supportFinset_iff {A : Type*} [Fintype A] [DecidableEq A]
    (w : WState Nat A) (a : A) :
    a ∈ supportFinset w ↔ a ∈ collapseState w := by
  rw [← Multiset.count_pos, count_collapseState]; simp [supportFinset]

/-- The reified computation in `Rel_ℕ` on `Multiset A`: returns `collapseState w` once. -/
def collapseSem {A : Type*} [Fintype A] [DecidableEq A]
    (w : WState Nat A) : WState Nat (Multiset A) :=
  fun m => if m = collapseState w then 1 else 0

/-- Concrete states for `collapse` non-monotonicity:
`wSingleFalse = {false: 1, true: 0}` and `wCoin = {false: 1, true: 1}`. -/
def wSingleFalse : WState Nat Bool := fun b => if b = false then 1 else 0
def wCoin : WState Nat Bool := fun _ => 1

/-- Negative theorem: `collapseSem` is NOT monotone with respect to the
pointwise order `w₁ ≤ w₂` on `WState Nat Bool`.
Specifically, `wSingleFalse ≤ wCoin` pointwise, yet
`collapseSem wSingleFalse (collapseState wSingleFalse) = 1` while
`collapseSem wCoin (collapseState wSingleFalse) = 0`. -/
theorem collapseSem_not_monotone :
    (∀ b : Bool, wSingleFalse b ≤ wCoin b) ∧
      ¬ (∀ m : Multiset Bool, collapseSem wSingleFalse m ≤ collapseSem wCoin m) := by
  refine ⟨fun b => by cases b <;> decide, fun hle => ?_⟩
  have h := hle (collapseState wSingleFalse)
  have hneq : collapseState wSingleFalse ≠ collapseState wCoin := fun heq => by
    have hc := congrArg (fun m : Multiset Bool => m.count true) heq
    rw [count_collapseState, count_collapseState] at hc
    exact absurd hc (by decide)
  simp [collapseSem, hneq] at h

/-- Unstratified recursion through `collapse`: a fixed-point equation
`w = step (collapseState w)` where `step m` returns `false` if `m = 0` (empty bag)
and `fail` (`0`) otherwise has NO fixed point in `WState Nat Bool`. -/
def unstratifiedCollapseStep (w : WState Nat Bool) : WState Nat Bool :=
  if collapseState w = 0 then wSingleFalse else (fun _ => 0)

theorem unstratified_collapse_no_fixpoint :
    ¬ ∃ w : WState Nat Bool, unstratifiedCollapseStep w = w := by
  rintro ⟨w, hw⟩
  by_cases hempty : collapseState w = 0
  · have hwf : w false = 1 := by
      simpa [unstratifiedCollapseStep, wSingleFalse, hempty] using (congrFun hw false).symm
    have hcount : (collapseState w).count false = 1 := by rw [count_collapseState, hwf]
    simp [hempty] at hcount
  · apply hempty
    ext b
    have hw0 : w b = 0 := by simpa [unstratifiedCollapseStep, hempty] using (congrFun hw b).symm
    rw [count_collapseState, hw0, Multiset.count_zero]

/-- Store-definedness web for `n` memoized cells over `A`: each cell slot is either
`none` (unforced) or `some a` (forced and committed to `a`). -/
abbrev StoreWeb (n : Nat) (A : Type*) := Fin n → NeedWeb A

/-- The definedness stratum of an `n`-cell store state is the number of committed cells.
Every first-force transition `none ↦ some a` strictly advances this stratum, bounding
the number of first-force transitions along any execution branch by `n`. -/
def definedStratum {n : Nat} {A : Type*} (σ : StoreWeb n A) : Nat :=
  (Finset.univ.filter fun i : Fin n => (σ i).isSome).card

theorem definedStratum_le {n : Nat} {A : Type*} (σ : StoreWeb n A) :
    definedStratum σ ≤ n := by
  simpa [definedStratum] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => (σ i).isSome)

/-- Committing an unforced cell `σ i = none` to `some a` strictly increases
`definedStratum` by `1`. -/
theorem definedStratum_commit_succ {n : Nat} {A : Type*}
    (σ : StoreWeb n A) (i : Fin n) (a : A) (hUnforced : σ i = none) :
    definedStratum (Function.update σ i (some a)) = definedStratum σ + 1 := by
  unfold definedStratum
  have hmem : i ∉ Finset.univ.filter (fun j : Fin n => (σ j).isSome) := by simp [hUnforced]
  have hfilter :
      (Finset.univ.filter fun j : Fin n => (Function.update σ i (some a) j).isSome) =
        insert i (Finset.univ.filter fun j : Fin n => (σ j).isSome) := by
    ext j
    by_cases hj : j = i <;> simp [Function.update, hj]
  rw [hfilter, Finset.card_insert_of_notMem hmem]

/-- Why collapsing only the value projection (forgetting the `NeedWeb` cell state)
is not compositional under a subsequent force:
two open computations `r₁, r₂ : WRel Nat (NeedWeb Bool) Bool`
* `r₁`: forces the cell (`forceNeedRel`),
* `r₂`: ignores the cell and flips a fresh coin (`needCounit u * 1`),
produce the **exact same** collapsed value multiset `{false, true}` when closed with
`bindNeed wCoin`, yet when sequenced with a second `forceNeedRel` via `needComult`,
`r₁` produces `{false, true}` (diagonal) whereas `r₂` produces `{false, false, true, true}`! -/
def rForceOnce : WRel Nat (NeedWeb Bool) Bool := forceNeedRel

def rFreshCoin : WRel Nat (NeedWeb Bool) Bool := fun u _ => needCounit u

def seqWithForce (r : WRel Nat (NeedWeb Bool) Bool) :
    WRel Nat (NeedWeb Bool) (Bool × Bool) :=
  fun u p =>
    ∑ u₁ : NeedWeb Bool, ∑ u₂ : NeedWeb Bool,
      needComult u (u₁, u₂) * r u₁ p.1 * forceNeedRel u₂ p.2

theorem collapse_value_marginal_not_compositional :
    collapseState (bindNeed wCoin rForceOnce) =
      collapseState (bindNeed wCoin rFreshCoin) ∧
    collapseState (bindNeed wCoin (seqWithForce rForceOnce)) ≠
      collapseState (bindNeed wCoin (seqWithForce rFreshCoin)) := by
  refine ⟨by ext b; rw [count_collapseState, count_collapseState]; cases b <;> decide,
    fun heq => ?_⟩
  have hc := congrArg (fun m : Multiset (Bool × Bool) => m.count (false, true)) heq
  rw [count_collapseState, count_collapseState] at hc
  revert hc; decide

end CollapseStratification

end Mettapedia.Machines.BranchLocalNeed.Weighted
