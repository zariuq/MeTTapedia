module

public import Mettapedia.Logic.LP.EquationalInterpretations
public import Mettapedia.Logic.LP.FiniteClauseModels
public import Mettapedia.Logic.Relation.Normalization

/-!
# Convergent Term-Rewriting Models from Saturated Equational Theories

When a saturation-based theorem prover saturates a unit equational theory without deriving
the empty clause and its positive unit equations orient into a terminating, confluent
(convergent) term rewriting system `R`, the congruence quotient `TermModel R` is an
explicit, queryable model whose distinct `R`-normal forms denote distinct elements.

This module formalizes the zero-trust certification boundary:
- Ground single-step rewriting `GroundStep R` and exact coincidence of its equivalence
  closure with `GroundCongruent R` (`groundCongruent_iff_eqvGen_groundStep`).
- Monotone linear weight interpretations (`LinearInterp`) with a finite algebraic
  descent check (`LinearInterp.descent_of_coeffs`) proving termination
  (`groundStep_accessible_of_linearInterp`).
- The full ground overlap decomposition (`localConfluent_of_nonVarOverlaps`), handling
  disjoint positions and both left-linear and non-left-linear variable overlaps
  automatically, combined with Newman's lemma (`confluent_of_linearInterp_and_overlaps`).
- Model satisfaction (`termModel_models_clauses`, `diseq_of_distinct_normalForms`,
  `termModel_models_unitEquational`).
- Explicit cardinality certificates:
  * `finite_termModel_of_closed_cover` and `termModel_equiv_closed_normal_cover`:
    a finite closed cover certifies a finite model; when its elements are normal and `R`
    is confluent, `TermModel R` is in explicit bijection with the cover.
  * `infinite_termModel_of_pumping_ray`: a nontrivial ground context whose iterates on a
    base term stay normal certifies `Infinite (TermModel R)`.

`Infinite (TermModel R)` certifies that *this extracted quotient model* is infinite;
proving that a theory admits *no* finite model at all is a separate judgment formalized in
`InfinityObstruction.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open _root_.Relation (ReflTransGen EqvGen Join)

universe u v

variable {σ : LPSignature.{u, u, v, u}}

/-! ## Ground contexts, sizes, and iteration -/

/-- Structural size of a ground term (number of symbol occurrences). -/
def groundTermSize : GroundTerm σ → ℕ
  | .const _ => 1
  | .app _ args => 1 + ∑ i, groundTermSize (args i)

theorem groundTermSize_pos (t : GroundTerm σ) : 0 < groundTermSize t := by
  cases t <;> simp [groundTermSize]

/-- A single-hole ground term context. -/
inductive GroundCtx (σ : LPSignature.{u, u, v, u}) : Type u where
  | hole : GroundCtx σ
  | app (symbol : σ.functionSymbols)
      (arguments : Fin (σ.functionArity symbol) → GroundTerm σ)
      (position : Fin (σ.functionArity symbol))
      (inner : GroundCtx σ) : GroundCtx σ

/-- Place a ground term into the hole of a ground context. -/
def GroundCtx.fill : GroundCtx σ → GroundTerm σ → GroundTerm σ
  | .hole, term => term
  | .app symbol arguments position inner, term =>
      .app symbol (Function.update arguments position (inner.fill term))

/-- Compose two ground contexts (placing `inner` into the hole of `outer`). -/
def GroundCtx.comp : GroundCtx σ → GroundCtx σ → GroundCtx σ
  | .hole, inner => inner
  | .app symbol arguments position outer, inner =>
      .app symbol arguments position (outer.comp inner)

@[simp] theorem GroundCtx.fill_hole (term : GroundTerm σ) :
    GroundCtx.hole.fill term = term := rfl

@[simp] theorem GroundCtx.fill_comp (outer inner : GroundCtx σ) (term : GroundTerm σ) :
    (outer.comp inner).fill term = outer.fill (inner.fill term) := by
  induction outer with
  | hole => rfl
  | app symbol arguments position outer ih =>
      simp only [GroundCtx.comp, GroundCtx.fill, ih]

/-- Ground a term-level context by grounding its sibling arguments. -/
def groundContext (γ : Grounding σ) : FirstOrderRewriting.Context σ → GroundCtx σ
  | .hole => .hole
  | .app symbol arguments position inner =>
      .app symbol (fun i => γ.groundTerm (arguments i)) position (groundContext γ inner)

@[simp] theorem groundContext_fill (γ : Grounding σ) (tc : FirstOrderRewriting.Context σ)
    (t : Term σ) :
    (groundContext γ tc).fill (γ.groundTerm t) = γ.groundTerm (tc.fill t) := by
  induction tc with
  | hole => rfl
  | app symbol arguments position inner ih =>
      simp only [groundContext, GroundCtx.fill, FirstOrderRewriting.Context.fill,
        Grounding.groundTerm]
      congr 1
      funext i
      by_cases hi : i = position
      · subst hi; simp [Function.update_self, ih]
      · simp [Function.update_of_ne hi]

/-- Iterate a ground context `k` times around a base term: `C^k[t₀]`. -/
def GroundCtx.iter (c : GroundCtx σ) : ℕ → GroundTerm σ → GroundTerm σ
  | 0, base => base
  | k + 1, base => c.fill (c.iter k base)

theorem groundTermSize_le_fill (c : GroundCtx σ) (t : GroundTerm σ) :
    groundTermSize t ≤ groundTermSize (c.fill t) := by
  induction c with
  | hole => exact le_rfl
  | app symbol arguments position inner ih =>
      simp only [GroundCtx.fill, groundTermSize]
      have hsingle :
          groundTermSize (inner.fill t) ≤
            ∑ i, groundTermSize (Function.update arguments position (inner.fill t) i) := by
        simpa [Function.update_self] using
          Finset.single_le_sum
            (f := fun i => groundTermSize (Function.update arguments position (inner.fill t) i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ position)
      omega

theorem groundTermSize_lt_fill {c : GroundCtx σ} (h : c ≠ .hole) (t : GroundTerm σ) :
    groundTermSize t < groundTermSize (c.fill t) := by
  cases c with
  | hole => exact absurd rfl h
  | app symbol arguments position inner =>
      simp only [GroundCtx.fill, groundTermSize]
      have hle := groundTermSize_le_fill inner t
      have hsingle :
          groundTermSize (inner.fill t) ≤
            ∑ i, groundTermSize (Function.update arguments position (inner.fill t) i) := by
        simpa [Function.update_self] using
          Finset.single_le_sum
            (f := fun i => groundTermSize (Function.update arguments position (inner.fill t) i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ position)
      omega

theorem groundTermSize_iter_strictMono {c : GroundCtx σ} (h : c ≠ .hole) (base : GroundTerm σ) :
    StrictMono (fun k => groundTermSize (c.iter k base)) :=
  strictMono_nat_of_lt_succ fun k => groundTermSize_lt_fill h (c.iter k base)

theorem GroundCtx.iter_injective {c : GroundCtx σ} (h : c ≠ .hole) (base : GroundTerm σ) :
    Function.Injective (fun k => c.iter k base) := by
  intro i j hij
  exact (groundTermSize_iter_strictMono h base).injective (congrArg groundTermSize hij)

/-! ## Ground rewriting and equivalence with `GroundCongruent` -/

/-- One ground rewrite step of an oriented rule set `rules` inside a ground context. -/
def GroundStep (rules : Set (Equation σ)) (u v : GroundTerm σ) : Prop :=
  ∃ eq ∈ rules, ∃ (γ : Grounding σ) (c : GroundCtx σ),
    u = c.fill (γ.groundTerm eq.left) ∧ v = c.fill (γ.groundTerm eq.right)

/-- Multi-step ground reduction. -/
abbrev GroundSteps (rules : Set (Equation σ)) : GroundTerm σ → GroundTerm σ → Prop :=
  ReflTransGen (GroundStep rules)

/-- Joinability of two ground terms under `rules`. -/
abbrev GroundJoin (rules : Set (Equation σ)) : GroundTerm σ → GroundTerm σ → Prop :=
  Join (GroundSteps rules)

theorem GroundStep.root {rules : Set (Equation σ)} {eq : Equation σ} (heq : eq ∈ rules)
    (γ : Grounding σ) :
    GroundStep rules (γ.groundTerm eq.left) (γ.groundTerm eq.right) :=
  ⟨eq, heq, γ, .hole, rfl, rfl⟩

theorem GroundStep.ctx {rules : Set (Equation σ)} {u v : GroundTerm σ}
    (step : GroundStep rules u v) (c : GroundCtx σ) :
    GroundStep rules (c.fill u) (c.fill v) := by
  obtain ⟨eq, heq, γ, d, rfl, rfl⟩ := step
  exact ⟨eq, heq, γ, c.comp d, (GroundCtx.fill_comp c d _).symm, (GroundCtx.fill_comp c d _).symm⟩

theorem GroundSteps.ctx {rules : Set (Equation σ)} {u v : GroundTerm σ}
    (steps : GroundSteps rules u v) (c : GroundCtx σ) :
    GroundSteps rules (c.fill u) (c.fill v) :=
  steps.lift c.fill fun _ _ step => step.ctx c

theorem GroundJoin.ctx {rules : Set (Equation σ)} {u v : GroundTerm σ}
    (join : GroundJoin rules u v) (c : GroundCtx σ) :
    GroundJoin rules (c.fill u) (c.fill v) := by
  obtain ⟨w, hu, hv⟩ := join
  exact ⟨c.fill w, hu.ctx c, hv.ctx c⟩

theorem GroundJoin.symm {rules : Set (Equation σ)} {u v : GroundTerm σ}
    (join : GroundJoin rules u v) : GroundJoin rules v u := by
  obtain ⟨w, hu, hv⟩ := join
  exact ⟨w, hv, hu⟩

theorem GroundStep.app_update {rules : Set (Equation σ)} (f : σ.functionSymbols)
    (args : Fin (σ.functionArity f) → GroundTerm σ) (i : Fin (σ.functionArity f))
    {v : GroundTerm σ} (step : GroundStep rules (args i) v) :
    GroundStep rules (.app f args) (.app f (Function.update args i v)) := by
  have h := step.ctx (.app f args i .hole)
  simpa [GroundCtx.fill, Function.update_eq_self] using h

theorem GroundSteps.app_update {rules : Set (Equation σ)} (f : σ.functionSymbols)
    (args : Fin (σ.functionArity f) → GroundTerm σ) (i : Fin (σ.functionArity f))
    {v : GroundTerm σ} (steps : GroundSteps rules (args i) v) :
    GroundSteps rules (.app f args) (.app f (Function.update args i v)) := by
  have h := steps.ctx (.app f args i .hole)
  simpa [GroundCtx.fill, Function.update_eq_self] using h

theorem GroundSteps.app {rules : Set (Equation σ)} (f : σ.functionSymbols)
    {left right : Fin (σ.functionArity f) → GroundTerm σ}
    (pointwise : ∀ i, GroundSteps rules (left i) (right i)) :
    GroundSteps rules (.app f left) (.app f right) :=
  relates_of_coordinate_updates
    (step := GroundSteps rules)
    (related := fun a b => GroundSteps rules (.app f a) (.app f b))
    (fun _ => .refl)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun tuple i _ h => GroundSteps.app_update f tuple i h)
    left right pointwise

/-- Simultaneous rewriting inside every occurrence of a grounding substitution
    (handles both linear and non-linear terms). -/
theorem GroundSteps.groundTerm_subst {rules : Set (Equation σ)} {γ₁ γ₂ : Grounding σ}
    (hγ : ∀ x, GroundSteps rules (γ₁ x) (γ₂ x)) (t : Term σ) :
    GroundSteps rules (γ₁.groundTerm t) (γ₂.groundTerm t) := by
  induction t with
  | var x => exact hγ x
  | const _ => exact .refl
  | app f ts ih => exact GroundSteps.app f ih

theorem GroundStep.groundCongruent {rules : Set (Equation σ)} {u v : GroundTerm σ}
    (step : GroundStep rules u v) : GroundCongruent rules u v := by
  obtain ⟨eq, heq, γ, c, rfl, rfl⟩ := step
  induction c with
  | hole => exact .rule eq heq γ
  | app symbol args pos inner ih =>
      simp only [GroundCtx.fill]
      refine .app symbol fun i => ?_
      by_cases hi : i = pos
      · subst hi; simpa [Function.update_self] using ih
      · simp [Function.update_of_ne hi]; exact .refl _

theorem GroundSteps.groundCongruent {rules : Set (Equation σ)} {u v : GroundTerm σ}
    (steps : GroundSteps rules u v) : GroundCongruent rules u v := by
  induction steps with
  | refl => exact .refl _
  | tail _ step ih => exact .trans ih step.groundCongruent

/-- The equivalence closure of single ground rewrite steps coincides with `GroundCongruent`. -/
theorem groundCongruent_iff_eqvGen_groundStep {rules : Set (Equation σ)}
    {u v : GroundTerm σ} :
    GroundCongruent rules u v ↔ EqvGen (GroundStep rules) u v := by
  constructor
  · intro hc
    induction hc with
    | rule eq heq γ => exact .rel _ _ (.root heq γ)
    | refl t => exact .refl t
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    | app f _ ih =>
        refine relates_of_coordinate_updates
          (step := EqvGen (GroundStep rules))
          (related := fun a b => EqvGen (GroundStep rules) (.app f a) (.app f b))
          (fun _ => .refl _)
          (fun _ _ _ h₁ h₂ => .trans _ _ _ h₁ h₂)
          (fun tuple pos val hstep => ?_)
          _ _ ih
        have hlift : ∀ x y, EqvGen (GroundStep rules) x y →
            EqvGen (GroundStep rules)
              ((GroundCtx.app f tuple pos .hole).fill x)
              ((GroundCtx.app f tuple pos .hole).fill y) := by
          intro x y hxy
          induction hxy with
          | rel a b hab => exact .rel _ _ (hab.ctx (.app f tuple pos .hole))
          | refl a => exact .refl _
          | symm _ _ _ ih' => exact .symm _ _ ih'
          | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
        simpa [GroundCtx.fill, Function.update_eq_self] using hlift _ _ hstep
  · intro heqv
    induction heqv with
    | rel _ _ step => exact step.groundCongruent
    | refl t => exact .refl t
    | symm _ _ _ ih => exact .symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-! ## Linear weight interpretations and termination -/

/-- A strictly monotone linear weight interpretation on `σ`:
    every function symbol has strictly positive argument weights, so strict decrease
    at a redex lifts strictly through any enclosing context. -/
structure LinearInterp (σ : LPSignature.{u, u, v, u}) where
  constW : σ.constants → ℕ
  bias : σ.functionSymbols → ℕ
  coeff : (f : σ.functionSymbols) → Fin (σ.functionArity f) → ℕ
  coeff_pos : ∀ f i, 0 < coeff f i

/-- Weight of a ground term under a linear interpretation. -/
def LinearInterp.evalGround (I : LinearInterp σ) : GroundTerm σ → ℕ
  | .const c => I.constW c
  | .app f args => I.bias f + ∑ i, I.coeff f i * I.evalGround (args i)

theorem LinearInterp.evalGround_ctx_lt (I : LinearInterp σ) (c : GroundCtx σ)
    {u v : GroundTerm σ} (hlt : I.evalGround u < I.evalGround v) :
    I.evalGround (c.fill u) < I.evalGround (c.fill v) := by
  induction c with
  | hole => exact hlt
  | app f args pos inner ih =>
      simp only [GroundCtx.fill, LinearInterp.evalGround]
      have hsum :
          ∑ i, I.coeff f i * I.evalGround (Function.update args pos (inner.fill u) i) <
          ∑ i, I.coeff f i * I.evalGround (Function.update args pos (inner.fill v) i) := by
        apply Finset.sum_lt_sum
        · intro i _
          by_cases hi : i = pos
          · subst hi
            simp only [Function.update_self]
            exact Nat.mul_le_mul_left _ (le_of_lt ih)
          · simp [Function.update_of_ne hi]
        · refine ⟨pos, Finset.mem_univ pos, ?_⟩
          simp only [Function.update_self]
          exact Nat.mul_lt_mul_of_pos_left ih (I.coeff_pos f pos)
      omega

/-- Generic termination from any well-founded, context-compatible strict order on ground terms
    (subsuming linear/polynomial interpretations, KBO, and LPO). -/
theorem groundStep_accessible_of_strictOrder {rules : Set (Equation σ)}
    (lt : GroundTerm σ → GroundTerm σ → Prop)
    (hwf : WellFounded lt)
    (hctx : ∀ (c : GroundCtx σ) {u v : GroundTerm σ}, lt u v → lt (c.fill u) (c.fill v))
    (desc : ∀ eq ∈ rules, ∀ γ : Grounding σ,
      lt (γ.groundTerm eq.right) (γ.groundTerm eq.left)) :
    ∀ t : GroundTerm σ, Acc (fun v u => GroundStep rules u v) t := by
  intro t
  refine Subrelation.accessible (r := lt) ?_ (hwf.apply t)
  intro v u step
  obtain ⟨eq, heq, γ, c, rfl, rfl⟩ := step
  exact hctx c (desc eq heq γ)

/-- Every rule strictly decreases weight for all groundings implies termination (`Acc`). -/
theorem groundStep_accessible_of_linearInterp {rules : Set (Equation σ)}
    (I : LinearInterp σ)
    (desc : ∀ eq ∈ rules, ∀ γ : Grounding σ,
      I.evalGround (γ.groundTerm eq.right) < I.evalGround (γ.groundTerm eq.left)) :
    ∀ t : GroundTerm σ, Acc (fun v u => GroundStep rules u v) t :=
  groundStep_accessible_of_strictOrder
    (fun v u => I.evalGround v < I.evalGround u)
    (InvImage.wf I.evalGround wellFounded_lt)
    (fun c _ _ h => I.evalGround_ctx_lt c h)
    desc

/-- Constant term of the affine polynomial `I(t)` for a term with variables. -/
def LinearInterp.termConst (I : LinearInterp σ) : Term σ → ℕ
  | .var _ => 0
  | .const c => I.constW c
  | .app f ts => I.bias f + ∑ i, I.coeff f i * I.termConst (ts i)

/-- Coefficient of variable `x` in the affine polynomial `I(t)`. -/
def LinearInterp.termVarCoeff [DecidableEq σ.vars] (I : LinearInterp σ) (x : σ.vars) : Term σ → ℕ
  | .var y => if y = x then 1 else 0
  | .const _ => 0
  | .app f ts => ∑ i, I.coeff f i * I.termVarCoeff x (ts i)

/-- Exact affine expansion of `I(γ(t))` over a finite variable set containing `t.freeVars`. -/
theorem LinearInterp.evalGround_groundTerm [DecidableEq σ.vars] (I : LinearInterp σ)
    (γ : Grounding σ) (t : Term σ) (V : Finset σ.vars) (hV : t.freeVars ⊆ V) :
    I.evalGround (γ.groundTerm t) =
      I.termConst t + ∑ x ∈ V, I.termVarCoeff x t * I.evalGround (γ x) := by
  induction t with
  | var y =>
      have hy : y ∈ V := hV (by simp [Term.freeVars])
      simp only [Grounding.groundTerm, LinearInterp.termConst, LinearInterp.termVarCoeff, zero_add]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy
        simp [Ne.symm hxy]
      · intro hy'; exact absurd hy hy'
  | const c =>
      simp [Grounding.groundTerm, LinearInterp.evalGround, LinearInterp.termConst,
        LinearInterp.termVarCoeff]
  | app f ts ih =>
      simp only [Grounding.groundTerm, LinearInterp.evalGround, LinearInterp.termConst,
        LinearInterp.termVarCoeff]
      have hsub : ∀ i, (ts i).freeVars ⊆ V := fun i =>
        Finset.Subset.trans
          (Finset.subset_biUnion_of_mem (u := fun j => (ts j).freeVars) (Finset.mem_univ i)) hV
      have hstep :
          ∑ i, I.coeff f i * I.evalGround (γ.groundTerm (ts i)) =
          ∑ i, (I.coeff f i * I.termConst (ts i) +
            ∑ x ∈ V, I.coeff f i * (I.termVarCoeff x (ts i) * I.evalGround (γ x))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih i (hsub i), Nat.mul_add, Finset.mul_sum]
      rw [hstep, Finset.sum_add_distrib, Finset.sum_comm]
      have hvars :
          ∑ x ∈ V, ∑ i, I.coeff f i * (I.termVarCoeff x (ts i) * I.evalGround (γ x)) =
          ∑ x ∈ V, (∑ i, I.coeff f i * I.termVarCoeff x (ts i)) * I.evalGround (γ x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hvars, Nat.add_assoc]

/-- Finite syntactic linear-descent check: strictly smaller constant part and pointwise
    smaller-or-equal variable coefficients certify strict descent on *all* groundings. -/
theorem LinearInterp.descent_of_coeffs [DecidableEq σ.vars] (I : LinearInterp σ)
    (eq : Equation σ)
    (hconst : I.termConst eq.right < I.termConst eq.left)
    (hvars : ∀ x, I.termVarCoeff x eq.right ≤ I.termVarCoeff x eq.left)
    (γ : Grounding σ) :
    I.evalGround (γ.groundTerm eq.right) < I.evalGround (γ.groundTerm eq.left) := by
  let V := eq.left.freeVars ∪ eq.right.freeVars
  rw [I.evalGround_groundTerm γ eq.left V Finset.subset_union_left,
      I.evalGround_groundTerm γ eq.right V Finset.subset_union_right]
  have hsum :
      ∑ x ∈ V, I.termVarCoeff x eq.right * I.evalGround (γ x) ≤
      ∑ x ∈ V, I.termVarCoeff x eq.left * I.evalGround (γ x) :=
    Finset.sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hvars x)
  omega

/-! ## Ground overlap decomposition (critical pairs + variable overlaps) -/

/-- Non-variable overlaps of `rules` are joinable: whenever rule `eq₁`'s LHS splits as
    `tc.fill subpat` with non-variable `subpat` matching `γ₂.groundTerm eq₂.left`,
    the resulting fork joins under `GroundSteps rules`. -/
def NonVarOverlapsJoin (rules : Set (Equation σ)) : Prop :=
  ∀ eq₁ ∈ rules, ∀ eq₂ ∈ rules,
    ∀ (tc : FirstOrderRewriting.Context σ) (subpat : Term σ) (γ₁ γ₂ : Grounding σ),
      (∀ x, subpat ≠ .var x) →
      eq₁.left = tc.fill subpat →
      γ₁.groundTerm subpat = γ₂.groundTerm eq₂.left →
      GroundJoin rules (γ₁.groundTerm eq₁.right)
        ((groundContext γ₁ tc).fill (γ₂.groundTerm eq₂.right))

/-- Every ground position inside `γ.groundTerm t` either lands at a non-variable pattern
    position of `t` or strictly inside some substitution image `γ x` (handling non-linear
    occurrences of `x` cleanly). -/
theorem ctx_split_at_term [DecidableEq σ.vars] {rules : Set (Equation σ)}
    (γ : Grounding σ) (t : Term σ) (c : GroundCtx σ) (sub : GroundTerm σ)
    (heq : c.fill sub = γ.groundTerm t) :
    (∃ (tc : FirstOrderRewriting.Context σ) (subpat : Term σ),
        (∀ x, subpat ≠ .var x) ∧
        t = tc.fill subpat ∧
        γ.groundTerm subpat = sub ∧
        ∀ w, c.fill w = (groundContext γ tc).fill w) ∨
    (∃ (x : σ.vars) (varInner : GroundCtx σ),
        γ x = varInner.fill sub ∧
        ∀ w, GroundStep rules sub w →
          GroundSteps rules (c.fill w)
            (Grounding.groundTerm (Function.update γ x (varInner.fill w)) t)) := by
  induction c generalizing t with
  | hole =>
      cases t with
      | var x =>
          right
          refine ⟨x, .hole, heq.symm, fun w _ => ?_⟩
          simp only [GroundCtx.fill_hole, Grounding.groundTerm]
          rw [show Function.update γ x w x = w from Function.update_self x w γ]
      | const k =>
          simp only [GroundCtx.fill_hole, Grounding.groundTerm] at heq
          left
          exact ⟨.hole, .const k, (fun _ h => by cases h), rfl, heq.symm, fun _ => rfl⟩
      | app f ts =>
          simp only [GroundCtx.fill_hole, Grounding.groundTerm] at heq
          left
          exact ⟨.hole, .app f ts, (fun _ h => by cases h), rfl, heq.symm, fun _ => rfl⟩
  | app f args pos inner ih =>
      cases t with
      | var x =>
          right
          refine ⟨x, .app f args pos inner, heq.symm, fun w _ => ?_⟩
          simp only [Grounding.groundTerm]
          rw [show Function.update γ x ((GroundCtx.app f args pos inner).fill w) x =
                (GroundCtx.app f args pos inner).fill w from
              Function.update_self x _ γ]
      | const k =>
          simp [GroundCtx.fill, Grounding.groundTerm] at heq
      | app g ts =>
          simp only [GroundCtx.fill, Grounding.groundTerm, GroundTerm.app.injEq] at heq
          obtain ⟨rfl, hargs⟩ := heq
          have hargsEq : Function.update args pos (inner.fill sub) = fun i => γ.groundTerm (ts i) :=
            eq_of_heq hargs
          have hpos : inner.fill sub = γ.groundTerm (ts pos) := by
            have := congrFun hargsEq pos
            simpa [Function.update_self] using this
          have hother : ∀ i, i ≠ pos → args i = γ.groundTerm (ts i) := fun i hi => by
            have := congrFun hargsEq i
            simpa [Function.update_of_ne hi] using this
          rcases ih (ts pos) hpos with ⟨tc', subpat, hnv, hts, hsub, hfill⟩ | ⟨x, varInner, hx, hvar⟩
          · left
            refine ⟨.app f ts pos tc', subpat, hnv, ?_, hsub, fun w => ?_⟩
            · simp only [FirstOrderRewriting.Context.fill]
              congr 1
              funext i
              by_cases hi : i = pos
              · subst hi; simp [Function.update_self, hts]
              · simp [Function.update_of_ne hi]
            · simp only [GroundCtx.fill, groundContext]
              congr 1
              funext i
              by_cases hi : i = pos
              · subst hi; simp [Function.update_self, hfill w]
              · simp [Function.update_of_ne hi, hother i hi]
          · right
            refine ⟨x, varInner, hx, fun w hstep => ?_⟩
            let γ' : Grounding σ := Function.update γ x (varInner.fill w)
            have hγstep : ∀ y, GroundSteps rules (γ y) (γ' y) := fun y => by
              by_cases hy : y = x
              · subst hy
                rw [show γ' y = varInner.fill w from Function.update_self y (varInner.fill w) γ, hx]
                exact ReflTransGen.single (hstep.ctx varInner)
              · rw [show γ' y = γ y from Function.update_of_ne hy (varInner.fill w) γ]
            simp only [GroundCtx.fill, Grounding.groundTerm]
            refine GroundSteps.app f fun i => ?_
            by_cases hi : i = pos
            · subst hi
              simpa [Function.update_self, γ'] using hvar w hstep
            · simp only [Function.update_of_ne hi, hother i hi]
              exact GroundSteps.groundTerm_subst hγstep (ts i)

/-- Root-versus-context fork joinability from `NonVarOverlapsJoin`. -/
theorem root_vs_ctx_join [DecidableEq σ.vars] {rules : Set (Equation σ)}
    (hover : NonVarOverlapsJoin rules)
    {eq₁ eq₂ : Equation σ} (h₁ : eq₁ ∈ rules) (h₂ : eq₂ ∈ rules)
    (γ₁ γ₂ : Grounding σ) (c₂ : GroundCtx σ)
    (hsame : γ₁.groundTerm eq₁.left = c₂.fill (γ₂.groundTerm eq₂.left)) :
    GroundJoin rules (γ₁.groundTerm eq₁.right) (c₂.fill (γ₂.groundTerm eq₂.right)) := by
  rcases ctx_split_at_term (rules := rules) γ₁ eq₁.left c₂ (γ₂.groundTerm eq₂.left) hsame.symm with
    ⟨tc, subpat, hnv, hlhs, hsub, hfill⟩ | ⟨x, varInner, hx, hvar⟩
  · rw [hfill (γ₂.groundTerm eq₂.right)]
    exact hover eq₁ h₁ eq₂ h₂ tc subpat γ₁ γ₂ hnv hlhs hsub
  · let w := γ₂.groundTerm eq₂.right
    let γ₁' : Grounding σ := Function.update γ₁ x (varInner.fill w)
    have hstep₂ : GroundStep rules (γ₂.groundTerm eq₂.left) w := GroundStep.root h₂ γ₂
    have hγstep : ∀ y, GroundSteps rules (γ₁ y) (γ₁' y) := fun y => by
      by_cases hy : y = x
      · subst hy
        rw [show γ₁' y = varInner.fill w from Function.update_self y (varInner.fill w) γ₁, hx]
        exact ReflTransGen.single (hstep₂.ctx varInner)
      · rw [show γ₁' y = γ₁ y from Function.update_of_ne hy (varInner.fill w) γ₁]
    refine ⟨γ₁'.groundTerm eq₁.right,
      GroundSteps.groundTerm_subst hγstep eq₁.right,
      (hvar w hstep₂).tail (GroundStep.root h₁ γ₁')⟩

/-- General ground fork joinability: disjoint redexes join in 1+1 steps,
    nested redexes reduce structurally, and root-vs-subterm forks reduce to
    `NonVarOverlapsJoin` plus automatic variable-overlap closure. -/
theorem localConfluent_of_nonVarOverlaps [DecidableEq σ.vars] {rules : Set (Equation σ)}
    (hover : NonVarOverlapsJoin rules) :
    ∀ u v₁ v₂, GroundStep rules u v₁ → GroundStep rules u v₂ → GroundJoin rules v₁ v₂ := by
  intro u v₁ v₂ s₁ s₂
  obtain ⟨eq₁, h₁, γ₁, c₁, rfl, rfl⟩ := s₁
  obtain ⟨eq₂, h₂, γ₂, c₂, hsame, rfl⟩ := s₂
  induction c₁ generalizing c₂ with
  | hole =>
      simp only [GroundCtx.fill_hole] at hsame ⊢
      exact root_vs_ctx_join hover h₁ h₂ γ₁ γ₂ c₂ hsame
  | app f args₁ i inner₁ ih =>
      cases c₂ with
      | hole =>
          simp only [GroundCtx.fill_hole] at hsame ⊢
          exact (root_vs_ctx_join hover h₂ h₁ γ₂ γ₁ (.app f args₁ i inner₁) hsame.symm).symm
      | app g args₂ j inner₂ =>
          simp only [GroundCtx.fill, GroundTerm.app.injEq] at hsame
          obtain ⟨rfl, hargs⟩ := hsame
          have hargsEq :
              Function.update args₁ i (inner₁.fill (γ₁.groundTerm eq₁.left)) =
              Function.update args₂ j (inner₂.fill (γ₂.groundTerm eq₂.left)) :=
            eq_of_heq hargs
          by_cases hij : i = j
          · subst hij
            have hinner :
                inner₁.fill (γ₁.groundTerm eq₁.left) = inner₂.fill (γ₂.groundTerm eq₂.left) := by
              have := congrFun hargsEq i
              simpa [Function.update_self] using this
            have hjoin := ih inner₂ hinner
            have hother : ∀ k, k ≠ i → args₁ k = args₂ k := fun k hk => by
              have := congrFun hargsEq k
              simpa [Function.update_of_ne hk] using this
            have hlift := hjoin.ctx (.app f args₁ i .hole)
            have hrhs :
                (GroundCtx.app f args₁ i .hole).fill (inner₂.fill (γ₂.groundTerm eq₂.right)) =
                (GroundCtx.app f args₂ i inner₂).fill (γ₂.groundTerm eq₂.right) := by
              simp only [GroundCtx.fill]
              congr 1
              funext k
              by_cases hk : k = i
              · subst hk; simp [Function.update_self]
              · simp [Function.update_of_ne hk, hother k hk]
            rw [hrhs] at hlift
            exact hlift
          · -- Disjoint sibling positions `i ≠ j`: join in 1+1 steps!
            have hi_eq : inner₁.fill (γ₁.groundTerm eq₁.left) = args₂ i := by
              have := congrFun hargsEq i
              simpa [Function.update_self, Function.update_of_ne hij] using this
            have hj_eq : args₁ j = inner₂.fill (γ₂.groundTerm eq₂.left) := by
              have := congrFun hargsEq j
              simpa [Function.update_self, Function.update_of_ne (Ne.symm hij)] using this
            have hother : ∀ k, k ≠ i → k ≠ j → args₁ k = args₂ k := fun k hki hkj => by
              have := congrFun hargsEq k
              simpa [Function.update_of_ne hki, Function.update_of_ne hkj] using this
            let common : GroundTerm σ :=
              .app f (Function.update
                (Function.update args₁ i (inner₁.fill (γ₁.groundTerm eq₁.right)))
                j (inner₂.fill (γ₂.groundTerm eq₂.right)))
            refine ⟨common, ?_, ?_⟩
            · have step2 :
                  GroundStep rules
                    ((Function.update args₁ i (inner₁.fill (γ₁.groundTerm eq₁.right))) j)
                    (inner₂.fill (γ₂.groundTerm eq₂.right)) := by
                rw [Function.update_of_ne (Ne.symm hij), hj_eq]
                exact (GroundStep.root h₂ γ₂).ctx inner₂
              exact ReflTransGen.single (GroundStep.app_update f _ j step2)
            · have step1 :
                  GroundStep rules
                    ((Function.update args₂ j (inner₂.fill (γ₂.groundTerm eq₂.right))) i)
                    (inner₁.fill (γ₁.groundTerm eq₁.right)) := by
                rw [Function.update_of_ne hij, ← hi_eq]
                exact (GroundStep.root h₁ γ₁).ctx inner₁
              have hcommon :
                  GroundTerm.app f
                    (Function.update
                      (Function.update args₂ j (inner₂.fill (γ₂.groundTerm eq₂.right)))
                      i (inner₁.fill (γ₁.groundTerm eq₁.right))) = common := by
                simp only [common]
                congr 1
                funext k
                by_cases hki : k = i
                · subst hki; simp [Function.update_self, Function.update_of_ne hij]
                · by_cases hkj : k = j
                  · subst hkj; simp [Function.update_self, Function.update_of_ne hki]
                  · simp [Function.update_of_ne hki, Function.update_of_ne hkj, hother k hki hkj]
              rw [← hcommon]
              exact ReflTransGen.single (GroundStep.app_update f _ i step1)

/-- Main convergence theorem (Newman's lemma + linear termination + non-variable overlaps). -/
theorem confluent_of_linearInterp_and_overlaps [DecidableEq σ.vars] {rules : Set (Equation σ)}
    (I : LinearInterp σ)
    (desc : ∀ eq ∈ rules, ∀ γ : Grounding σ,
      I.evalGround (γ.groundTerm eq.right) < I.evalGround (γ.groundTerm eq.left))
    (hover : NonVarOverlapsJoin rules) :
    Confluent (GroundStep rules) :=
  confluent_of_accessible_forks
    (groundStep_accessible_of_linearInterp I desc)
    (localConfluent_of_nonVarOverlaps hover)

/-! ## Quotient model soundness and clause satisfaction -/

/-- The empty predicate interpretation respects any equational rule set. -/
theorem empty_respects (rules : Set (Equation σ)) : Respects rules (∅ : Interpretation σ) :=
  fun _ _ _ h => False.elim h

/-- Under confluence, congruence in `TermModel rules` is exact joinability under `GroundStep`. -/
theorem confluent_groundCongruent_iff_join {rules : Set (Equation σ)}
    (hconf : Confluent (GroundStep rules)) {u v : GroundTerm σ} :
    GroundCongruent rules u v ↔ GroundJoin rules u v :=
  groundCongruent_iff_eqvGen_groundStep.trans hconf.eqvGen_iff_join

/-- Distinct normal forms of a confluent TRS denote distinct elements of `TermModel rules`. -/
theorem normal_neq_of_confluent {rules : Set (Equation σ)}
    (hconf : Confluent (GroundStep rules)) {u v : GroundTerm σ}
    (hu : IsNormal (GroundStep rules) u) (hv : IsNormal (GroundStep rules) v)
    (hne : u ≠ v) :
    (⟦u⟧ : TermModel rules) ≠ ⟦v⟧ := by
  intro heq
  have hc : GroundCongruent rules u v := Quotient.exact heq
  obtain ⟨w, hwu, hwv⟩ := (confluent_groundCongruent_iff_join hconf).mp hc
  have h1 : w = u := hu.reflTransGen_eq hwu
  have h2 : w = v := hv.reflTransGen_eq hwv
  exact hne (h1.symm.trans h2)

/-- Two ground terms reducing to distinct normal forms denote distinct elements of `TermModel`. -/
theorem diseq_of_distinct_normalForms {rules : Set (Equation σ)}
    (hconf : Confluent (GroundStep rules)) {s t u v : GroundTerm σ}
    (hsu : GroundSteps rules s u) (htv : GroundSteps rules t v)
    (hu : IsNormal (GroundStep rules) u) (hv : IsNormal (GroundStep rules) v)
    (hne : u ≠ v) :
    (⟦s⟧ : TermModel rules) ≠ ⟦t⟧ := by
  have hs : (⟦s⟧ : TermModel rules) = ⟦u⟧ := Quotient.sound hsu.groundCongruent
  have ht : (⟦t⟧ : TermModel rules) = ⟦v⟧ := Quotient.sound htv.groundCongruent
  rw [hs, ht]
  exact normal_neq_of_confluent hconf hu hv hne

/-- Nonemptiness of the quotient carrier from any constant symbol (preventing vacuous models). -/
theorem nonempty_termModel (rules : Set (Equation σ)) (c₀ : σ.constants) :
    Nonempty (TermModel rules) :=
  ⟨⟦GroundTerm.const c₀⟧⟩

/-- Joinability directly implies congruence in `TermModel rules` (no confluence needed for positive laws). -/
theorem groundCongruent_of_join {rules : Set (Equation σ)} {u v : GroundTerm σ}
    (hjoin : GroundJoin rules u v) : GroundCongruent rules u v := by
  obtain ⟨w, hu, hv⟩ := hjoin
  exact hu.groundCongruent.trans hv.groundCongruent.symm

/-- Negative ground disequation soundness directly from distinct normal forms. -/
theorem not_groundCongruent_of_distinct_normalForms {rules : Set (Equation σ)}
    (hconf : Confluent (GroundStep rules)) {s t u v : GroundTerm σ}
    (hsu : GroundSteps rules s u) (htv : GroundSteps rules t v)
    (hu : IsNormal (GroundStep rules) u) (hv : IsNormal (GroundStep rules) v)
    (hne : u ≠ v) :
    ¬ GroundCongruent rules s t := by
  intro hcong
  exact diseq_of_distinct_normalForms hconf hsu htv hu hv hne (Quotient.sound hcong)

/-- Main convergence theorem for arbitrary well-founded context-compatible orders (KBO, LPO, poly). -/
theorem confluent_of_strictOrder_and_overlaps [DecidableEq σ.vars] {rules : Set (Equation σ)}
    (lt : GroundTerm σ → GroundTerm σ → Prop)
    (hwf : WellFounded lt)
    (hctx : ∀ (c : GroundCtx σ) {u v : GroundTerm σ}, lt u v → lt (c.fill u) (c.fill v))
    (desc : ∀ eq ∈ rules, ∀ γ : Grounding σ,
      lt (γ.groundTerm eq.right) (γ.groundTerm eq.left))
    (hover : NonVarOverlapsJoin rules) :
    Confluent (GroundStep rules) :=
  confluent_of_accessible_forks
    (groundStep_accessible_of_strictOrder lt hwf hctx desc)
    (localConfluent_of_nonVarOverlaps hover)

/-- General first-order clause satisfaction on `TermModel rules` (with any respecting predicate
    interpretation `I`, e.g. `∅` for pure equational theories). -/
theorem termModel_models_clauses {rules : Set (Equation σ)} {I : Interpretation σ}
    (respects : Respects rules I) {cs : Problem σ}
    (hsat : ∀ c ∈ cs, ∀ γ : Grounding σ, ∃ l ∈ c,
      match l with
      | .pos (.inl p) => γ.groundAtom p ∈ I
      | .neg (.inl p) => γ.groundAtom p ∉ I
      | .pos (.inr (s, t)) => GroundCongruent rules (γ.groundTerm s) (γ.groundTerm t)
      | .neg (.inr (s, t)) => ¬ GroundCongruent rules (γ.groundTerm s) (γ.groundTerm t)) :
    @Models σ cs (TermModel rules) (termModelStructure respects) := by
  let _ := termModelStructure respects
  intro c hc ρ
  obtain ⟨γ, rfl⟩ : ∃ γ : Grounding σ, ρ = fun x => (⟦γ x⟧ : TermModel rules) :=
    ⟨fun x => (ρ x).out, funext fun x => (Quotient.out_eq _).symm⟩
  obtain ⟨l, hl, hok⟩ := hsat c hc γ
  refine ⟨l, hl, ?_⟩
  rcases l with (p | ⟨s, t⟩) | (p | ⟨s, t⟩)
  · exact (realizeAtom_termModel respects γ p).mpr hok
  · simp only [TrueAt, Holds, realizeTerm_termModel respects]
    exact Quotient.sound hok
  · intro h
    exact hok ((realizeAtom_termModel respects γ p).mp h)
  · simp only [TrueAt, Holds, realizeTerm_termModel respects]
    intro heq
    exact hok (Quotient.exact heq)

/-! ## Separate cardinality certificates: finite closed covers vs. infinite pumping rays -/

/-- A finite set `S` closed under constants and function application modulo `GroundSteps`
    captures every ground term. -/
theorem exists_mem_of_closed_cover {rules : Set (Equation σ)} (S : Finset (GroundTerm σ))
    (hconst : ∀ c : σ.constants, ∃ s ∈ S, GroundSteps rules (.const c) s)
    (happ : ∀ (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ),
      (∀ i, args i ∈ S) → ∃ s ∈ S, GroundSteps rules (.app f args) s) :
    ∀ t : GroundTerm σ, ∃ s ∈ S, GroundSteps rules t s := by
  intro t
  induction t with
  | const c => exact hconst c
  | app f args ih =>
      choose rep hrep_mem hrep_steps using ih
      obtain ⟨s, hs_mem, hs_steps⟩ := happ f rep hrep_mem
      exact ⟨s, hs_mem, (GroundSteps.app f hrep_steps).trans hs_steps⟩

/-- A finite closed cover certifies that `TermModel rules` is finite. -/
theorem finite_termModel_of_closed_cover {rules : Set (Equation σ)} (S : Finset (GroundTerm σ))
    (hconst : ∀ c : σ.constants, ∃ s ∈ S, GroundSteps rules (.const c) s)
    (happ : ∀ (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ),
      (∀ i, args i ∈ S) → ∃ s ∈ S, GroundSteps rules (.app f args) s) :
    Finite (TermModel rules) := by
  have hsurj : Function.Surjective (fun s : {t // t ∈ S} => (⟦s.1⟧ : TermModel rules)) := by
    intro q
    induction q using Quotient.ind with
    | _ t =>
        obtain ⟨s, hs, hsteps⟩ := exists_mem_of_closed_cover S hconst happ t
        exact ⟨⟨s, hs⟩, (Quotient.sound hsteps.groundCongruent).symm⟩
  exact Finite.of_surjective _ hsurj

/-- When `R` is confluent and every element of the closed finite cover `S` is a normal form,
    `TermModel R` is in explicit bijection with `S` (certifying exact finite cardinality). -/
noncomputable def termModel_equiv_closed_normal_cover {rules : Set (Equation σ)}
    (hconf : Confluent (GroundStep rules)) (S : Finset (GroundTerm σ))
    (hconst : ∀ c : σ.constants, ∃ s ∈ S, GroundSteps rules (.const c) s)
    (happ : ∀ (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ),
      (∀ i, args i ∈ S) → ∃ s ∈ S, GroundSteps rules (.app f args) s)
    (hnorm : ∀ s ∈ S, IsNormal (GroundStep rules) s) :
    {t // t ∈ S} ≃ TermModel rules :=
  Equiv.ofBijective (fun s : {t // t ∈ S} => (⟦s.1⟧ : TermModel rules))
    ⟨by
        intro a b hab
        by_contra hne
        exact normal_neq_of_confluent hconf (hnorm a.1 a.2) (hnorm b.1 b.2)
          (fun h => hne (Subtype.ext h)) hab,
     by
        intro q
        induction q using Quotient.ind with
        | _ t =>
            obtain ⟨s, hs, hsteps⟩ := exists_mem_of_closed_cover S hconst happ t
            exact ⟨⟨s, hs⟩, (Quotient.sound hsteps.groundCongruent).symm⟩⟩

/-- A nontrivial ground context `C ≠ .hole` whose iterates `C^k[base]` are all `R`-normal
    certifies that `TermModel R` is infinite (for confluent `R`). -/
theorem infinite_termModel_of_pumping_ray {rules : Set (Equation σ)}
    (hconf : Confluent (GroundStep rules))
    (c : GroundCtx σ) (hc : c ≠ .hole) (base : GroundTerm σ)
    (hnorm : ∀ k : ℕ, IsNormal (GroundStep rules) (c.iter k base)) :
    Infinite (TermModel rules) := by
  have hinj : Function.Injective (fun k : ℕ => (⟦c.iter k base⟧ : TermModel rules)) := by
    intro i j hij
    by_contra hne
    exact normal_neq_of_confluent hconf (hnorm i) (hnorm j)
      (fun heq => hne (GroundCtx.iter_injective hc base heq)) hij
  exact Infinite.of_injective _ hinj

/-! ## Axiom audit -/

#print axioms groundCongruent_iff_eqvGen_groundStep
#print axioms groundStep_accessible_of_strictOrder
#print axioms groundStep_accessible_of_linearInterp
#print axioms LinearInterp.descent_of_coeffs
#print axioms localConfluent_of_nonVarOverlaps
#print axioms confluent_of_strictOrder_and_overlaps
#print axioms confluent_of_linearInterp_and_overlaps
#print axioms nonempty_termModel
#print axioms groundCongruent_of_join
#print axioms diseq_of_distinct_normalForms
#print axioms not_groundCongruent_of_distinct_normalForms
#print axioms termModel_models_clauses
#print axioms finite_termModel_of_closed_cover
#print axioms termModel_equiv_closed_normal_cover
#print axioms infinite_termModel_of_pumping_ray

end Mettapedia.Logic.SaturatedModels
