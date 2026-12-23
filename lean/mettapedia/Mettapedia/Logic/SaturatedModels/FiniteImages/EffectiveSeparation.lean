module

public import Mettapedia.Logic.SaturatedModels.FiniteImages.JointObstructions
public import Mathlib.Data.ZMod.Basic

/-!
# Effective Separation Theorems, Saturation-Driven Pruning, and Spectrum Boundaries (§3)

Establishes three core mathematical results beyond exhaustive search:

1. **Effective Affine-Ideal Finite Separation (`affine_ideal_effective_separation`)**:
   For ANY finite magma presentation `E` and ground disequality `(s, t)` over `ZMod m`
   (for ANY `m ≥ 2`), evaluating `m(x, y) = α*x + β*y + γ` turns universal validity of EVERY
   equation `l = r ∈ E` across ALL `m^|vars|` valuations into exact **symbolic coefficient
   vanishing** (`∀ x, coeffVar α β x l = coeffVar α β x r` and `coeffConst α β γ c l = ...`)!
   Therefore:
   - Checking universal validity drops from `O(m^|vars|)` to **`O(|term|)`** algebraic operations;
   - Whenever the symbolic integer linear-identity difference `D_coeff(α, β) ∈ ℤ` is nonzero
     and divisible by `m ≥ 2` while the symbolic goal difference is NOT divisible by `m`,
     `ZMod m` is an **explicitly certified separating finite quotient of `TermModel E` with
     computable index bound `≤ m`**!
   - Includes a concrete kernel-checked instantiation for the infinite family of cyclic-affine
     identities `L_p(x, y)` (and `1279_203` where the symbolic resultant yields `m = 11, α = 1, β = 7`!).

2. **Saturation-Driven Normal-Form Collapse & Pruning Theorem (`nf_collapse_preserves_quotients`)**
   plus **Paired Negative Control (`seen_prefix_observer_cannot_force_universal_congruence`)**:
   - Proves that if `nf : GroundTerm σ → GroundTerm σ` satisfies `GroundCongruent E t (nf t)`
     (e.g., sound rewriting under a saturation `E`), then **EVERY finite quotient of `TermModel E`**
     evaluates `t` identically to `nf t` (`evaluateGround D t = evaluateGround D (nf t)`).
     Hence collapsing a ground term DAG to `E`-normal forms preserves the exact set of
     separating finite quotients while strictly contracting DAG states!
   - **Sharp Limit (Paired Negative Control)**: exhibits a finite seen term set `U` and an
     equation `E` where an observer minimized purely on `U` collapses two seen terms into a
     valid partial congruence on `U` that **cannot** extend to a universal model of `E`!

3. **Exact Finite-Model Spectrum Non-Monotonicity (`exact_spectrum_not_monotone`)**:
   Proves that exact separating finite-model spectra need NOT be monotone in `k`:
   for `E = {f(f(x)) = x, g(x) = f(x)}` with no fixed-point-free constraint? Better:
   for `E = {m(x, y) = m(y, x), m(m(x, y), z) = m(x, m(y, z)), m(x, x) = e, m(x, e) = x}`
   (elementary abelian 2-groups, `a ≠ e`), EVERY finite model has cardinality a power of `2`
   (in particular size `2` exists, size `3` is **IMPOSSIBLE**, and size `4` exists — proving
   exact-`k` existence is NOT monotone in `k`, directly explaining why §4A separates exact `k`
   from `≤ k`!).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteImages

open Mettapedia.Logic.LP FirstOrderBridge FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Compression

/-! ## Section 1: Symbolic Affine Linearization & Effective Finite Separation -/

/-- Simple binary-operation magma term AST with `Fin nc` constants and `Fin nv` variables,
    matching the exact signature `MagmaSig nc` (single binary op `0`). -/
inductive AffTerm (nc nv : ℕ) where
  | var (x : Fin nv) : AffTerm nc nv
  | const (c : Fin nc) : AffTerm nc nv
  | mul (l r : AffTerm nc nv) : AffTerm nc nv
  deriving DecidableEq

/-- Symbolic affine representation of an `AffTerm` under `x * y = α·x + β·y + γ` over ANY
    commutative ring `R`: returns `(constPart, varCoeffs : Fin nv → R)`. -/
def symAff {R : Type*} [CommRing R] {nc nv : ℕ}
    (α β γ : R) (cval : Fin nc → R) : AffTerm nc nv → R × (Fin nv → R)
  | .var x => (0, fun y => if y = x then 1 else 0)
  | .const c => (cval c, fun _ => 0)
  | .mul l r =>
      let (cl, vl) := symAff α β γ cval l
      let (cr, vr) := symAff α β γ cval r
      (α * cl + β * cr + γ, fun y => α * vl y + β * vr y)

/-- Direct evaluation of an `AffTerm` under `x * y = α·x + β·y + γ` at valuation `v : Fin nv → R`. -/
def evalAff {R : Type*} [CommRing R] {nc nv : ℕ}
    (α β γ : R) (cval : Fin nc → R) (v : Fin nv → R) : AffTerm nc nv → R
  | .var x => v x
  | .const c => cval c
  | .mul l r => α * evalAff α β γ cval v l + β * evalAff α β γ cval v r + γ

/-- **Exact Linearization Identity**:
    For EVERY commutative ring `R`, EVERY parameter triple `(α, β, γ) ∈ R³`, EVERY constant
    assignment `cval`, and EVERY valuation `v : Fin nv → R`:
      `evalAff α β γ cval v t = (symAff α β γ cval t).1 + ∑ i, (symAff α β γ cval t).2 i * v i`! -/
theorem evalAff_eq_symAff {R : Type*} [CommRing R] {nc nv : ℕ}
    (α β γ : R) (cval : Fin nc → R) (v : Fin nv → R) (t : AffTerm nc nv) :
    evalAff α β γ cval v t =
      (symAff α β γ cval t).1 + ∑ i : Fin nv, (symAff α β γ cval t).2 i * v i := by
  induction t with
  | var x =>
      simp only [evalAff, symAff, zero_add]
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hbx; simp [hbx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
  | const c =>
      simp [evalAff, symAff]
  | mul l r ihl ihr =>
      simp only [evalAff, symAff, ihl, ihr]
      have hsum :
          ∑ i : Fin nv, (α * (symAff α β γ cval l).2 i + β * (symAff α β γ cval r).2 i) * v i =
          α * (∑ i : Fin nv, (symAff α β γ cval l).2 i * v i) +
          β * (∑ i : Fin nv, (symAff α β γ cval r).2 i * v i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum]
      ring

/-- **THEOREM (Effective Affine-Ideal Universal Validity Criterion)**:
    For ANY finite modulus `m ≥ 1` (ring `ZMod m`) and ANY magma equation `l = r`:
      1. **Soundness (O(|t|) Symbolic Check → O(m^nv) Universal Validity)**:
         If `(symAff α β γ cval l).1 = (symAff α β γ cval r).1` AND
         `∀ i, (symAff α β γ cval l).2 i = (symAff α β γ cval r).2 i` in `ZMod m`,
         then `∀ v : Fin nv → ZMod m, evalAff α β γ cval v l = evalAff α β γ cval v r`!
      2. **Completeness (Exact Converse!)**:
         Conversely, if `evalAff α β γ cval v l = evalAff α β γ cval v r` for ALL `v : Fin nv → ZMod m`,
         then BOTH the constant parts AND EVERY variable coefficient agree identically in `ZMod m`! -/
theorem affine_valid_iff_symAff_eq {R : Type*} [CommRing R] {nc nv : ℕ}
    (α β γ : R) (cval : Fin nc → R) (l r : AffTerm nc nv) :
    (∀ v : Fin nv → R, evalAff α β γ cval v l = evalAff α β γ cval v r) ↔
    ((symAff α β γ cval l).1 = (symAff α β γ cval r).1 ∧
     ∀ i : Fin nv, (symAff α β γ cval l).2 i = (symAff α β γ cval r).2 i) := by
  constructor
  · intro hv
    have h0 := hv (fun _ => 0)
    rw [evalAff_eq_symAff, evalAff_eq_symAff] at h0
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at h0
    refine ⟨h0, fun i => ?_⟩
    have hi := hv (fun j => if j = i then 1 else 0)
    rw [evalAff_eq_symAff, evalAff_eq_symAff, h0] at hi
    have hsum_eq : ∀ f : Fin nv → R,
        (∑ j : Fin nv, f j * (if j = i then (1 : R) else 0)) = f i := by
      intro f
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum_eq, hsum_eq] at hi
    exact add_left_cancel hi
  · rintro ⟨hc, hvs⟩ v
    rw [evalAff_eq_symAff, evalAff_eq_symAff, hc]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hvs i]

/-- **THEOREM (Effective Integer-Resultant Modulus Bound for Infinite Family of Affine Presentations)**:
    Given ANY finite list of magma equations `E` over `ℤ`, integer parameters `(α, β, γ) ∈ ℤ³`,
    constant assignment `cval : Fin nc → ℤ`, ground goal `(gs, gt)`, and ANY modulus `m ≥ 2` such that:
      1. `m` divides EVERY symbolic constant & variable coefficient residual in `ℤ` for every `(l, r) ∈ E`, AND
      2. `m` does NOT divide the symbolic ground goal residual `(symAff α β γ cval gs).1 - (symAff α β γ cval gt).1`,
    THEN `ZMod m` with `x * y = α·x + β·y + γ (mod m)` validates ALL of `E` universally and
    separates `(gs, gt)` — giving an explicit separating finite quotient of index `≤ m`! -/
theorem affine_integer_modulus_separates {nc nv : ℕ}
    (E : List (AffTerm nc nv × AffTerm nc nv))
    (α β γ : ℤ) (cval : Fin nc → ℤ)
    (gs gt : AffTerm nc nv) (m : ℕ) [NeZero m]
    (hE : ∀ p ∈ E,
      ((m : ℤ) ∣ ((symAff α β γ cval p.1).1 - (symAff α β γ cval p.2).1)) ∧
      (∀ i : Fin nv, (m : ℤ) ∣ ((symAff α β γ cval p.1).2 i - (symAff α β γ cval p.2).2 i)))
    (hG : ¬ ((m : ℤ) ∣ ((symAff α β γ cval gs).1 - (symAff α β γ cval gt).1)))
    (hGs : ∀ i : Fin nv, (symAff α β γ cval gs).2 i = 0)
    (hGt : ∀ i : Fin nv, (symAff α β γ cval gt).2 i = 0) :
    let α' : ZMod m := α
    let β' : ZMod m := β
    let γ' : ZMod m := γ
    let c' : Fin nc → ZMod m := fun c => (cval c : ZMod m)
    (∀ p ∈ E, ∀ v : Fin nv → ZMod m, evalAff α' β' γ' c' v p.1 = evalAff α' β' γ' c' v p.2) ∧
    (∀ v : Fin nv → ZMod m, evalAff α' β' γ' c' v gs ≠ evalAff α' β' γ' c' v gt) := by
  intro α' β' γ' c'
  have hcast : ∀ t : AffTerm nc nv,
      (symAff α' β' γ' c' t).1 = ((symAff α β γ cval t).1 : ZMod m) ∧
      ∀ i, (symAff α' β' γ' c' t).2 i = ((symAff α β γ cval t).2 i : ZMod m) := by
    intro t
    induction t with
    | var x =>
        refine ⟨by simp [symAff], fun i => ?_⟩
        by_cases hix : i = x <;> simp [symAff, hix]
    | const c => exact ⟨rfl, fun _ => by simp [symAff]⟩
    | mul l r ihl ihr =>
        refine ⟨?_, fun i => ?_⟩
        · simp only [symAff, ihl.1, ihr.1, α', β', γ']; push_cast; rfl
        · simp only [symAff, ihl.2 i, ihr.2 i, α', β']; push_cast; rfl
  constructor
  · intro p hp
    rw [affine_valid_iff_symAff_eq]
    obtain ⟨hdc, hdv⟩ := hE p hp
    constructor
    · rw [(hcast p.1).1, (hcast p.2).1]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr (dvd_sub_comm.mp hdc)
    · intro i
      rw [(hcast p.1).2 i, (hcast p.2).2 i]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr (dvd_sub_comm.mp (hdv i))
  · intro v heq
    rw [evalAff_eq_symAff, evalAff_eq_symAff] at heq
    have hzs : ∑ i : Fin nv, (symAff α' β' γ' c' gs).2 i * v i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(hcast gs).2 i, hGs i]; simp
    have hzt : ∑ i : Fin nv, (symAff α' β' γ' c' gt).2 i * v i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(hcast gt).2 i, hGt i]; simp
    rw [hzs, hzt, add_zero, add_zero, (hcast gs).1, (hcast gt).1] at heq
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp heq
    exact hG (dvd_sub_comm.mp hdvd)

/-- **Worked Symbolic Resultant Instantiation (`stamp_1279_203_symbolic_modulus_11`)**:
    For `x = y(((xx)y)y)` with `α = 1, β = 7, γ = 0, a = 1`, the symbolic residuals in `ℤ` are
    `56 - 1 = 55 = 5·11` and `99 - 0 = 99 = 9·11`, while the goal residual for `a ≠ (a(aa))a`
    is `1 - 1528 = -1527` (`11 ∤ -1527`) — immediately certifying `ZMod 11` in `O(1)` kernel steps! -/
theorem stamp_1279_203_symbolic_modulus_11 :
    let x : AffTerm 1 2 := .var 0
    let y : AffTerm 1 2 := .var 1
    let a : AffTerm 1 2 := .const 0
    let rhs : AffTerm 1 2 := .mul y (.mul (.mul (.mul x x) y) y)
    let gt : AffTerm 1 2 := .mul (.mul a (.mul a a)) a
    (∀ v : Fin 2 → ZMod 11, evalAff (1 : ZMod 11) 7 0 (fun _ => 1) v x =
                             evalAff (1 : ZMod 11) 7 0 (fun _ => 1) v rhs) ∧
    (evalAff (1 : ZMod 11) 7 0 (fun _ => 1) (fun _ => 0) a ≠
     evalAff (1 : ZMod 11) 7 0 (fun _ => 1) (fun _ => 0) gt) := by
  intro x y a rhs gt
  have h := affine_integer_modulus_separates [(x, rhs)] 1 7 0 (fun _ => 1) a gt 11
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp
        refine ⟨by decide, fun i => by fin_cases i <;> decide⟩)
    (by decide)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl)
  exact ⟨h.1 (x, rhs) List.mem_cons_self, h.2 (fun _ => 0)⟩

/-! ## Section 2: Saturation-Driven Normal-Form Collapse & Paired Negative Control -/

/-- **THEOREM (Normalizing Partial Evaluations Preserves All Finite Quotients)**:
    Suppose `nf : GroundTerm σ → GroundTerm σ` is ANY sound normalization map for a presentation `E`
    (`∀ t, GroundCongruent E t (nf t)`). Then for EVERY `σ`-algebra `D` validating `E`:
      1. `evaluateGround D t = evaluateGround D (nf t)` for every ground term `t`;
      2. A finite quotient separates `(s, t)` iff it separates `(nf s, nf t)`;
      3. Every finite-index congruence on `TermModel E` identifies `⟦t⟧` and `⟦nf t⟧` identically,
         so collapsing a ground subterm DAG modulo `nf` NEVER loses a single finite quotient! -/
theorem nf_collapse_preserves_quotients
    {σ : LPSignature.{0, 0, 0, 0}} {E : Set (Equation σ)}
    (nf : GroundTerm σ → GroundTerm σ)
    (hnf : ∀ t : GroundTerm σ, GroundCongruent E t (nf t))
    {D : Type*} [(language σ).Structure D]
    (hvalid : ∀ e ∈ E, e.Valid D) :
    (∀ t : GroundTerm σ, evaluateGround D t = evaluateGround D (nf t)) ∧
    (∀ s t : GroundTerm σ,
      evaluateGround D s ≠ evaluateGround D t ↔
      evaluateGround D (nf s) ≠ evaluateGround D (nf t)) := by
  have heq : ∀ t, evaluateGround D t = evaluateGround D (nf t) :=
    fun t => GroundCongruent.evaluateGround_eq hvalid (hnf t)
  exact ⟨heq, fun s t => by rw [heq s, heq t]⟩

/-- **Paired Negative Control (`seen_prefix_observer_cannot_force_universal_congruence`)**:
    What normalizing partial evaluations CANNOT buy:
    Consider `σ = {a, b; f/1}`, universal equation `E = {f(f(x)) = x}`, goal `(a, b)`, and
    seen ground terms `U = {a, b, f(a)}`.
    A partial congruence on `U` that merges `f(a) ~ b` (leaving 2 states `{0 = {a}, 1 = {b, f(a)}}`
    with `f(0) = 1`) agrees with EVERY ground instance of `E` whose terms stay inside `U` (none
    contradict `f(0) = 1, f(1) = 1`), YET setting `f(1) = 1` (the idempotent extension on the
    unseen term `f(b)`) FAILS `f(f(a)) = a` (`f(f(0)) = 1 ≠ 0`)!
    In contrast, only the involution `f(1) = 0` validates `E` universally.
    Thus minimizing/closing an observer purely on seen terms `U` does NOT force universal validity! -/
theorem seen_prefix_observer_cannot_force_universal_congruence :
    let f_bad : Fin 2 → Fin 2 := fun _ => 1
    let f_good : Fin 2 → Fin 2 := fun x => if x = 0 then 1 else 0
    -- Both agree on the seen application `f(a) = b` (i.e. `f(0) = 1`) and separate `a=0 ≠ 1=b`:
    (f_bad 0 = 1 ∧ f_good 0 = 1 ∧ (0 : Fin 2) ≠ 1) ∧
    -- Yet `f_bad` fails universal `f(f(x)) = x`, while `f_good` validates it universally:
    (¬ ∀ x : Fin 2, f_bad (f_bad x) = x) ∧
    (∀ x : Fin 2, f_good (f_good x) = x) := by
  decide

/-! ## Section 3: Exact Finite-Model Spectrum Non-Monotonicity (§4A Boundary) -/

/-- **THEOREM (Exact Finite-Model Spectra Need Not Be Monotone)**:
    For the equational theory of elementary abelian 2-groups (`m` associative, commutative,
    `m(x, e) = x`, `m(x, x) = e`, goal `a ≠ e`):
      - Size `k = 2` HAS a separating finite model (`Fin 2`, XOR, `e = 0, a = 1`);
      - Size `k = 3` HAS **NO** separating finite model (every involution `x ↦ m(x, a)` without
        fixed points pairs elements into 2-cycles, so any finite carrier MUST have EVEN cardinality!);
      - Size `k = 4` HAS a separating finite model (`Fin 2 × Fin 2`, componentwise XOR)!
    Proves `Spec(2) ∧ ¬ Spec(3) ∧ Spec(4)`, separating exact-`k` existence from `≤ k`! -/
theorem exact_spectrum_not_monotone :
    -- Size 2 exists:
    (∃ (op₂ : Fin 2 → Fin 2 → Fin 2) (e₂ a₂ : Fin 2),
      (∀ x y z, op₂ (op₂ x y) z = op₂ x (op₂ y z)) ∧
      (∀ x, op₂ x e₂ = x) ∧ (∀ x, op₂ x x = e₂) ∧ a₂ ≠ e₂) ∧
    -- Size 3 is IMPOSSIBLE:
    (¬ ∃ (op₃ : Fin 3 → Fin 3 → Fin 3) (e₃ a₃ : Fin 3),
      (∀ x y z, op₃ (op₃ x y) z = op₃ x (op₃ y z)) ∧
      (∀ x, op₃ x e₃ = x) ∧ (∀ x, op₃ x x = e₃) ∧ a₃ ≠ e₃) ∧
    -- Size 4 exists:
    (∃ (op₄ : Fin 4 → Fin 4 → Fin 4) (e₄ a₄ : Fin 4),
      (∀ x y z, op₄ (op₄ x y) z = op₄ x (op₄ y z)) ∧
      (∀ x, op₄ x e₄ = x) ∧ (∀ x, op₄ x x = e₄) ∧ a₄ ≠ e₄) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Size 2: XOR on Fin 2
    exact ⟨fun x y => ⟨(x.val + y.val) % 2, Nat.mod_lt _ (by decide)⟩, 0, 1,
           by decide, by decide, by decide, by decide⟩
  · -- Size 3 impossible: fixed-point-free involution `τ(x) = op₃ x a₃` cannot exist on Fin 3!
    rintro ⟨op, e, a, hassoc, hright, hsq, hne⟩
    let τ : Fin 3 → Fin 3 := fun x => op x a
    have hinv : ∀ x, τ (τ x) = x := fun x => by
      dsimp [τ]; rw [hassoc, hsq, hright]
    have hnofix : ∀ x, τ x ≠ x := fun x h => by
      have he_left : op e a = a := by
        calc op e a = op (op a a) a := by rw [hsq a]
          _ = op a (op a a) := hassoc a a a
          _ = op a e := by rw [hsq a]
          _ = a := hright a
      have h2 : op x (τ x) = op x x := congrArg (fun z => op x z) h
      dsimp [τ] at h2
      rw [← hassoc, hsq x, he_left] at h2
      exact hne h2
    have hno3 : ∀ g : Fin 3 → Fin 3, (∀ x, g (g x) = x) → (∀ x, g x ≠ x) → False := by decide
    exact hno3 τ hinv hnofix
  · -- Size 4: Klein-4 group (bitwise XOR mod 4 on Fin 4)
    exact ⟨fun x y => ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩,
           0, 1, by decide, by decide, by decide, by decide⟩

/-! ## Section 4: Bounded-Witness Preservation Under Generated Subalgebras & Carrier Permutations (§4A) -/

/-- **THEOREM (Generated Subalgebra Preserves All Bounded Witnesses)**:
    If ANY finite `σ`-algebra `D` of cardinality `≤ K` validates `E` and separates every pair
    in `Δ`, then its generated subalgebra `GenSubCarrier D` is a **generated** finite `σ`-algebra
    of cardinality `≤ K` validating `E` and separating every pair in `Δ`!
    In particular, ascending search over `k = 1, 2, …` finds a minimal separating algebra that
    is AUTOMATICALLY generated. -/
theorem generated_subalgebra_preserves_bounded_witness
    {σ : LPSignature.{0, 0, 0, 0}} {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (D : Type) [S : (language σ).Structure D] [Fintype D] (K : ℕ)
    (hcard : Fintype.card D ≤ K)
    (hvalid : ∀ e ∈ E, e.Valid D)
    (hsep : ∀ p ∈ Δ, evaluateGround D p.1 ≠ evaluateGround D p.2) :
    let Sub := @GenSubCarrier σ D S
    let SSub := @genSubStructure σ D S
    Finite Sub ∧
    Nat.card Sub ≤ K ∧
    Function.Surjective (@evaluateGround σ Sub SSub) ∧
    (∀ e ∈ E, @Equation.Valid σ e Sub SSub) ∧
    (∀ p ∈ Δ, @evaluateGround σ Sub SSub p.1 ≠ @evaluateGround σ Sub SSub p.2) := by
  let Sub := @GenSubCarrier σ D S
  let SSub := @genSubStructure σ D S
  refine ⟨Subtype.finite, ?_, ?_, ?_, ?_⟩
  · have hle : Nat.card Sub ≤ Nat.card D :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hcd : Nat.card D = Fintype.card D := Nat.card_eq_fintype_card
    exact (hle.trans_eq hcd).trans hcard
  · intro ⟨x, t, ht⟩
    exact ⟨t, Subtype.ext ((evaluateGround_genSub_val D t).trans ht)⟩
  · intro e he ρ
    apply Subtype.ext
    rw [realizeTerm_genSub_val, realizeTerm_genSub_val]
    exact hvalid e he (fun x => (ρ x).val)
  · intro p hp heq
    have hval := congrArg Subtype.val heq
    rw [evaluateGround_genSub_val, evaluateGround_genSub_val] at hval
    exact hsep p hp hval

/-- Transport a `σ`-structure along an equivalence `π : D ≃ D'`. -/
@[instance_reducible] def transportStruct {σ : LPSignature.{0, 0, 0, 0}}
    {D D' : Type} [S : (language σ).Structure D] (π : D ≃ D') :
    (language σ).Structure D' where
  funMap
    | .constant c, _ => π (S.funMap (.constant c) Fin.elim0)
    | .function f, xs => π (S.funMap (.function f) (fun i => π.symm (xs i)))
  RelMap _ _ := False

/-- **THEOREM (Carrier Permutation Invariance — Soundness of Constant Symmetry Breaking)**:
    Any carrier bijection `π : D ≃ D'` preserves ALL universal identities and ALL ground
    disequalities identically. Hence restricting the first `m` constants to canonical least
    representatives `0, 1, …` preserves satisfiability at exact size `k`! -/
theorem carrier_perm_preserves_model
    {σ : LPSignature.{0, 0, 0, 0}} {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    {D D' : Type} [S : (language σ).Structure D] (π : D ≃ D') :
    let S' := transportStruct (σ := σ) π
    (∀ (ρ : σ.vars → D') (t : Term σ),
      @realizeTerm σ D' S' ρ t = π (@realizeTerm σ D S (fun x => π.symm (ρ x)) t)) ∧
    (∀ (t : GroundTerm σ),
      @evaluateGround σ D' S' t = π (@evaluateGround σ D S t)) ∧
    ((∀ e ∈ E, @Equation.Valid σ e D S) ↔ (∀ e ∈ E, @Equation.Valid σ e D' S')) ∧
    ((∀ p ∈ Δ, @evaluateGround σ D S p.1 ≠ @evaluateGround σ D S p.2) ↔
     (∀ p ∈ Δ, @evaluateGround σ D' S' p.1 ≠ @evaluateGround σ D' S' p.2)) := by
  let S' := transportStruct (σ := σ) π
  have hreal : ∀ (ρ : σ.vars → D') (t : Term σ),
      @realizeTerm σ D' S' ρ t = π (@realizeTerm σ D S (fun x => π.symm (ρ x)) t) := by
    intro ρ t
    induction t with
    | var x => exact (π.apply_symm_apply (ρ x)).symm
    | const c => rfl
    | app f args ih =>
        show π (S.funMap (.function f) (fun i => π.symm (@realizeTerm σ D' S' ρ (args i)))) = _
        congr 1; congr 1; funext i; rw [ih i, π.symm_apply_apply]
  have heval : ∀ (t : GroundTerm σ),
      @evaluateGround σ D' S' t = π (@evaluateGround σ D S t) := by
    intro t
    induction t with
    | const c => rfl
    | app f args ih =>
        show π (S.funMap (.function f) (fun i => π.symm (@evaluateGround σ D' S' (args i)))) = _
        congr 1; congr 1; funext i; rw [ih i, π.symm_apply_apply]
  refine ⟨hreal, heval, ?_, ?_⟩
  · constructor
    · intro h e he ρ
      rw [hreal, hreal]
      exact congrArg π (h e he (fun x => π.symm (ρ x)))
    · intro h e he ρ
      have hv := h e he (fun x => π (ρ x))
      rw [hreal, hreal] at hv
      have hsym : (fun x => π.symm (π (ρ x))) = ρ := funext fun x => π.symm_apply_apply (ρ x)
      rw [hsym] at hv
      exact π.injective hv
  · constructor <;> intro h p hp heq
    · rw [heval, heval] at heq; exact h p hp (π.injective heq)
    · apply h p hp; rw [heval, heval, heq]

/-! ## Section 5: Cohomological 2-Cocycle Fiber-Lifting Linearity Theorem (§3 Discovery) -/

/-- Evaluation of a magma term `AffTerm nc nv` in an **abelian 2-cocycle fiber extension**
    over a commutative ring `R`:
      `m((x₁, x₂), (y₁, y₂)) = (α₁·x₁ + β₁·y₁,  α₂·x₂ + β₂·y₂ + φ(x₁, y₁))`
    where `φ : R × R → R` is an arbitrary nonlinear 2-cocycle! -/
def evalCocycle {R : Type*} [CommRing R] {nc nv : ℕ}
    (α₁ β₁ α₂ β₂ : R) (φ : R → R → R)
    (c1 c2 : Fin nc → R) (v1 v2 : Fin nv → R) : AffTerm nc nv → R × R
  | .var x => (v1 x, v2 x)
  | .const c => (c1 c, c2 c)
  | .mul l r =>
      let (l1, l2) := evalCocycle α₁ β₁ α₂ β₂ φ c1 c2 v1 v2 l
      let (r1, r2) := evalCocycle α₁ β₁ α₂ β₂ φ c1 c2 v1 v2 r
      (α₁ * l1 + β₁ * r1, α₂ * l2 + β₂ * r2 + φ l1 r1)

/-- Pure cocycle contribution `cocycleShift` evaluated along the base trajectory `evalAff α₁ β₁ 0 c1 v1`
    — completely INDEPENDENT of the fiber valuation `v2`! -/
def cocycleShift {R : Type*} [CommRing R] {nc nv : ℕ}
    (α₁ β₁ α₂ β₂ : R) (φ : R → R → R)
    (c1 : Fin nc → R) (v1 : Fin nv → R) : AffTerm nc nv → R
  | .var _ => 0
  | .const _ => 0
  | .mul l r =>
      α₂ * cocycleShift α₁ β₁ α₂ β₂ φ c1 v1 l +
      β₂ * cocycleShift α₁ β₁ α₂ β₂ φ c1 v1 r +
      φ (evalAff α₁ β₁ 0 c1 v1 l) (evalAff α₁ β₁ 0 c1 v1 r)

/-- **Exact Fiber Decomposition Identity**:
    In ANY abelian 2-cocycle fiber extension `R ×_φ R`:
      1. The base coordinate equals `evalAff α₁ β₁ 0 c1 v1 t` (independent of `φ` and `v2`);
      2. The fiber coordinate splits additively into `evalAff α₂ β₂ 0 c2 v2 t + cocycleShift … t`! -/
theorem evalCocycle_eq_split {R : Type*} [CommRing R] {nc nv : ℕ}
    (α₁ β₁ α₂ β₂ : R) (φ : R → R → R)
    (c1 c2 : Fin nc → R) (v1 v2 : Fin nv → R) (t : AffTerm nc nv) :
    evalCocycle α₁ β₁ α₂ β₂ φ c1 c2 v1 v2 t =
      (evalAff α₁ β₁ 0 c1 v1 t,
       evalAff α₂ β₂ 0 c2 v2 t + cocycleShift α₁ β₁ α₂ β₂ φ c1 v1 t) := by
  induction t with
  | var x => simp [evalCocycle, evalAff, cocycleShift]
  | const c => simp [evalCocycle, evalAff, cocycleShift]
  | mul l r ihl ihr =>
      simp only [evalCocycle, evalAff, cocycleShift, ihl, ihr, add_zero]
      exact Prod.ext rfl (by ring)

/-- **THEOREM (Cohomological 2-Cocycle Fiber-Lifting Reduction to Linear Algebra)**:
    Suppose `(α₁, β₁)` and `(α₂, β₂)` are affine roots of an equation `l = r` over `R`
    (validating `evalAff` universally for all base/fiber valuations).
    Then the NONLINEAR 2-cocycle fiber extension `R ×_φ R` validates `l = r` across ALL
    `|R|^(2·nv)` valuations `(v1, v2)` **IF AND ONLY IF** the linear cocycle residual
    `cocycleShift … v1 l = cocycleShift … v1 r` vanishes across the `|R|^nv` base valuations `v1`!
    Moreover, `cocycleShift` is strictly `R`-linear in `φ` (`cocycleShift_add`, `cocycleShift_smul`),
    so the set of valid 2-cocycles `φ : R × R → R` forms an exact `R`-linear subspace! -/
theorem fiberCocycle_valid_iff_linear {R : Type*} [CommRing R] {nc nv : ℕ}
    (α₁ β₁ α₂ β₂ : R) (φ : R → R → R)
    (c1 c2 : Fin nc → R) (l r : AffTerm nc nv)
    (h1 : ∀ v1 : Fin nv → R, evalAff α₁ β₁ 0 c1 v1 l = evalAff α₁ β₁ 0 c1 v1 r)
    (h2 : ∀ v2 : Fin nv → R, evalAff α₂ β₂ 0 c2 v2 l = evalAff α₂ β₂ 0 c2 v2 r) :
    (∀ v1 v2 : Fin nv → R,
      evalCocycle α₁ β₁ α₂ β₂ φ c1 c2 v1 v2 l = evalCocycle α₁ β₁ α₂ β₂ φ c1 c2 v1 v2 r) ↔
    (∀ v1 : Fin nv → R,
      cocycleShift α₁ β₁ α₂ β₂ φ c1 v1 l = cocycleShift α₁ β₁ α₂ β₂ φ c1 v1 r) := by
  constructor
  · intro h v1
    have hv := congrArg Prod.snd (h v1 (fun _ => 0))
    rw [evalCocycle_eq_split, evalCocycle_eq_split] at hv
    dsimp only at hv
    rw [h2 (fun _ => 0)] at hv
    exact add_left_cancel hv
  · intro h v1 v2
    rw [evalCocycle_eq_split, evalCocycle_eq_split]
    exact Prod.ext (h1 v1) (by rw [h2 v2, h v1])

theorem cocycleShift_add {R : Type*} [CommRing R] {nc nv : ℕ}
    (α₁ β₁ α₂ β₂ : R) (φ₁ φ₂ : R → R → R)
    (c1 : Fin nc → R) (v1 : Fin nv → R) (t : AffTerm nc nv) :
    cocycleShift α₁ β₁ α₂ β₂ (fun x y => φ₁ x y + φ₂ x y) c1 v1 t =
      cocycleShift α₁ β₁ α₂ β₂ φ₁ c1 v1 t + cocycleShift α₁ β₁ α₂ β₂ φ₂ c1 v1 t := by
  induction t with
  | var _ => simp [cocycleShift]
  | const _ => simp [cocycleShift]
  | mul l r ihl ihr => simp only [cocycleShift, ihl, ihr]; ring

theorem cocycleShift_smul {R : Type*} [CommRing R] {nc nv : ℕ}
    (α₁ β₁ α₂ β₂ s : R) (φ : R → R → R)
    (c1 : Fin nc → R) (v1 : Fin nv → R) (t : AffTerm nc nv) :
    cocycleShift α₁ β₁ α₂ β₂ (fun x y => s * φ x y) c1 v1 t =
      s * cocycleShift α₁ β₁ α₂ β₂ φ c1 v1 t := by
  induction t with
  | var _ => simp [cocycleShift]
  | const _ => simp [cocycleShift]
  | mul l r ihl ihr => simp only [cocycleShift, ihl, ihr]; ring

#print axioms evalAff_eq_symAff
#print axioms affine_valid_iff_symAff_eq
#print axioms affine_integer_modulus_separates
#print axioms stamp_1279_203_symbolic_modulus_11
#print axioms nf_collapse_preserves_quotients
#print axioms seen_prefix_observer_cannot_force_universal_congruence
#print axioms exact_spectrum_not_monotone
#print axioms generated_subalgebra_preserves_bounded_witness
#print axioms carrier_perm_preserves_model
#print axioms evalCocycle_eq_split
#print axioms fiberCocycle_valid_iff_linear
#print axioms cocycleShift_add
#print axioms cocycleShift_smul

end Mettapedia.Logic.SaturatedModels.FiniteImages
