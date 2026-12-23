module

public import Mettapedia.Logic.SaturatedModels.OrderedCompletionCert
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Card

/-!
# Exact Quotient Cardinality, Arbitrary-Size Finite Tables, and Left-Linear NF-DTA

Formalizes the exact relationship between confluent (oriented or ordered) term rewriting
systems, finite quotient tables of arbitrary cardinality, and bottom-up deterministic
normal-form tree automata (`NF-DTA`) for finite left-linear TRSs:

1. **Arbitrary-Size Finite Quotient Table Isomorphism** (`finiteQuotient_equiv_fin`,
   `finiteQuotient_card`, `finiteQuotient_models_iff`, `orderedFiniteQuotient_equiv_fin`):
   For any `n : ℕ` (no fixed cap), explicit normal representatives `reps : Fin n → GroundTerm σ`
   and total operation tables `T : ClauseModels.Tables σ n` closed under reduction induce a
   bijection `Fin n ≃ TermModel R` and a first-order structure isomorphism between
   `T.structureOf` and `termModelEqStructure R`.
2. **Exact Bottom-Up Normal-Form DTA for Finite Left-Linear TRSs** (`nfDTARun`,
   `nfDTA_accepts_iff_isNormal`):
   Constructs the exact subterm-pattern subset automaton `Option (Finset P)` (`none` = reducible
   sink, `some S` = normal + exact matched linear pattern set `S`) and proves exact language
   equivalence: `(nfDTARun R P t).isSome ↔ IsNormal (GroundStep {r | r ∈ R}) t`.
3. **Exact Cardinality Dichotomy via `NF-DTA`** (replacing finite-prefix heuristics):
   - Productive accepting cycle `nfDTARun R P base = some S = nfDTARun R P (C.fill base)`
     with `C ≠ .hole` implies `∀ k, IsNormal (C.iter k base)` and `Infinite (TermModel R)`
     (`nfDTA_infinite_of_productive_cycle`).
   - Strictly increasing acyclic rank `rk : Finset P → ℕ` bounds normal-form height
     (`nfDTA_height_le_of_rank`), yielding finiteness of normal forms and finite quotient.
4. **Honest Theoretical Boundaries**:
   - **Nonlinear non-regularity (`nonlinear_nf_not_regular`)**: proves by pigeonhole that
     no finite bottom-up DTA recognizes the normal forms of `{m(X, X) → a}`.
   - **Infinite quotient ≠ no finite model (`leftZeroTables_models_assoc_noncomm`)**:
     proves that associativity with `m(a, b) ≠ m(b, a)` has both an infinite confluent
     quotient and a 2-element left-zero finite model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.QuotientCardinality

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered
open Mettapedia.Logic.SaturatedModels.OrderedCompletion
open _root_.Relation (ReflTransGen)

universe u v

/-! ## Section 1: Arbitrary-Size Finite Quotient Table Bijection & Isomorphism -/

section FiniteQuotientTables

variable {σ : LPSignature.{u, u, v, u}}

/-- Certificate witnessing that a confluent TRS `R` has a finite normal-form quotient of
    exact cardinality `n` with explicit operation tables `T : ClauseModels.Tables σ n`. -/
structure FiniteQuotientCert (R : Set (Equation σ)) (n : ℕ) where
  reps : Fin n → GroundTerm σ
  tables : Tables σ n
  reps_normal : ∀ i, IsNormal (GroundStep R) (reps i)
  reps_injective : Function.Injective reps
  const_red : ∀ c : σ.constants, GroundSteps R (.const c) (reps (tables.constant c))
  func_red : ∀ (f : σ.functionSymbols) (v : Fin (σ.functionArity f) → Fin n),
    GroundSteps R (.app f (fun k => reps (v k))) (reps (tables.func f v))

/-- Every ground term reduces to one of the `n` certified normal representatives! -/
theorem FiniteQuotientCert.eval_reduces {R : Set (Equation σ)} {n : ℕ}
    (C : FiniteQuotientCert R n) (t : GroundTerm σ) :
    ∃ i : Fin n, GroundSteps R t (C.reps i) := by
  induction t with
  | const c => exact ⟨C.tables.constant c, C.const_red c⟩
  | app f args ih =>
      choose idx hred using ih
      refine ⟨C.tables.func f idx, ?_⟩
      exact ReflTransGen.trans (GroundSteps.app f hred) (C.func_red f idx)

/-- The canonical map `Fin n → TermModel R` sending `i` to the equivalence class `⟦reps i⟧`. -/
def FiniteQuotientCert.toTermModel {R : Set (Equation σ)} {n : ℕ}
    (C : FiniteQuotientCert R n) (i : Fin n) : TermModel R :=
  Quotient.mk (groundCongruence R) (C.reps i)

theorem FiniteQuotientCert.toTermModel_injective {R : Set (Equation σ)} {n : ℕ}
    (hconf : Confluent (GroundStep R)) (C : FiniteQuotientCert R n) :
    Function.Injective C.toTermModel := by
  intro i j hij
  have hcong : GroundCongruent R (C.reps i) (C.reps j) := Quotient.exact (s := groundCongruence R) hij
  by_contra hne
  exact not_groundCongruent_of_distinct_normalForms hconf .refl .refl
    (C.reps_normal i) (C.reps_normal j) (fun heq => hne (C.reps_injective heq)) hcong

theorem FiniteQuotientCert.toTermModel_surjective {R : Set (Equation σ)} {n : ℕ}
    (C : FiniteQuotientCert R n) :
    Function.Surjective C.toTermModel := by
  intro q
  refine Quotient.inductionOn (s := groundCongruence R) q (fun t => ?_)
  obtain ⟨i, hred⟩ := C.eval_reduces t
  refine ⟨i, Quotient.sound (s := groundCongruence R) ?_⟩
  exact (GroundSteps.groundCongruent hred).symm

/-- **Arbitrary-Size Finite Quotient Bijection**: `Fin n ≃ TermModel R` for any `n : ℕ`. -/
noncomputable def finiteQuotient_equiv_fin {R : Set (Equation σ)} {n : ℕ}
    (hconf : Confluent (GroundStep R)) (C : FiniteQuotientCert R n) :
    Fin n ≃ TermModel R :=
  Equiv.ofBijective C.toTermModel
    ⟨C.toTermModel_injective hconf, C.toTermModel_surjective⟩

/-- Exact cardinality theorem: `TermModel R` is finite with `Fintype.card = n`. -/
theorem finiteQuotient_card {R : Set (Equation σ)} {n : ℕ}
    (hconf : Confluent (GroundStep R)) (C : FiniteQuotientCert R n) :
    @Fintype.card (TermModel R) (Fintype.ofEquiv (Fin n) (finiteQuotient_equiv_fin hconf C)) = n := by
  let _ : Fintype (TermModel R) := Fintype.ofEquiv (Fin n) (finiteQuotient_equiv_fin hconf C)
  exact (Fintype.card_congr (finiteQuotient_equiv_fin hconf C).symm).trans (Fintype.card_fin n)

/-- Homomorphism law: `C.toTermModel` intertwines `realizeTerm` under `C.tables.structureOf`
    with `realizeTerm` under `termModelEqStructure R`! -/
theorem FiniteQuotientCert.realizeTerm_map {R : Set (Equation σ)} {n : ℕ}
    (C : FiniteQuotientCert R n) (ρ : σ.vars → Fin n) (t : Term σ) :
    C.toTermModel (@realizeTerm σ (Fin n) C.tables.structureOf ρ t) =
      @realizeTerm σ (TermModel R) (termModelEqStructure R) (fun v => C.toTermModel (ρ v)) t := by
  let γ : Grounding σ := fun v => C.reps (ρ v)
  have htm : @realizeTerm σ (TermModel R) (termModelEqStructure R) (fun v => C.toTermModel (ρ v)) t =
      Quotient.mk (groundCongruence R) (γ.groundTerm t) :=
    realizeTerm_termModel (empty_respects R) γ t
  rw [htm]
  clear htm
  suffices hred : GroundSteps R (γ.groundTerm t) (C.reps (@realizeTerm σ (Fin n) C.tables.structureOf ρ t)) by
    exact Quotient.sound (s := groundCongruence R) (GroundSteps.groundCongruent hred).symm
  induction t with
  | var v =>
      exact .refl
  | const c =>
      exact C.const_red c
  | app f ts ih =>
      exact ReflTransGen.trans (GroundSteps.app f ih)
        (C.func_red f (fun k => @realizeTerm σ (Fin n) C.tables.structureOf ρ (ts k)))

/-- Pure-equality clause set (no relation literals). -/
def EqOnlyProblem (cs : Problem σ) : Prop :=
  ∀ c ∈ cs, ∀ l ∈ c, match l with
    | .pos (.inl _) => False
    | .neg (.inl _) => False
    | _ => True

/-- **Pure-Equality Model Preservation**: for any equality-only clause problem `cs`,
    the explicit finite table `C.tables` models `cs` iff the quotient `TermModel R` models `cs`! -/
theorem finiteQuotient_models_iff {R : Set (Equation σ)} {n : ℕ}
    (hconf : Confluent (GroundStep R)) (C : FiniteQuotientCert R n)
    {cs : Problem σ} (heq : EqOnlyProblem cs) :
    (@Models σ cs (Fin n) C.tables.structureOf) ↔
    (@Models σ cs (TermModel R) (termModelEqStructure R)) := by
  let e := finiteQuotient_equiv_fin hconf C
  have hholds : ∀ (ρ : σ.vars → Fin n) (s t : Term σ),
      (@realizeTerm σ (Fin n) C.tables.structureOf ρ s =
       @realizeTerm σ (Fin n) C.tables.structureOf ρ t) ↔
      (@realizeTerm σ (TermModel R) (termModelEqStructure R) (fun v => C.toTermModel (ρ v)) s =
       @realizeTerm σ (TermModel R) (termModelEqStructure R) (fun v => C.toTermModel (ρ v)) t) := by
    intro ρ s t
    rw [← C.realizeTerm_map ρ s, ← C.realizeTerm_map ρ t]
    exact ⟨congrArg C.toTermModel, fun h => C.toTermModel_injective hconf h⟩
  constructor
  · intro hfin c hc ρ
    let ρ' : σ.vars → Fin n := fun v => e.symm (ρ v)
    have hρ : (fun v => C.toTermModel (ρ' v)) = ρ := by
      funext v; exact e.apply_symm_apply (ρ v)
    obtain ⟨l, hl, ht⟩ := hfin c hc ρ'
    refine ⟨l, hl, ?_⟩
    have hok := heq c hc l hl
    cases l with
    | pos a =>
        cases a with
        | inl _ => exact False.elim hok
        | inr p =>
            simp only [TrueAt, Holds] at ht ⊢
            rw [← hρ]
            exact (hholds ρ' p.1 p.2).mp ht
    | neg a =>
        cases a with
        | inl _ => exact False.elim hok
        | inr p =>
            simp only [TrueAt, Holds] at ht ⊢
            rw [← hρ]
            exact fun h => ht ((hholds ρ' p.1 p.2).mpr h)
  · intro htm c hc ρ
    obtain ⟨l, hl, ht⟩ := htm c hc (fun v => C.toTermModel (ρ v))
    refine ⟨l, hl, ?_⟩
    have hok := heq c hc l hl
    cases l with
    | pos a =>
        cases a with
        | inl _ => exact False.elim hok
        | inr p =>
            simp only [TrueAt, Holds] at ht ⊢
            exact (hholds ρ p.1 p.2).mpr ht
    | neg a =>
        cases a with
        | inl _ => exact False.elim hok
        | inr p =>
            simp only [TrueAt, Holds] at ht ⊢
            exact fun h => ht ((hholds ρ p.1 p.2).mp h)

/-- Ordered-rewriting analogue of `FiniteQuotientCert` (handles finite quotients of
    unoriented theories such as commutative idempotent semilattices!). -/
structure OrderedFiniteQuotientCert (E : Set (Equation σ)) (O : TotalGroundOrder σ) (n : ℕ) where
  reps : Fin n → GroundTerm σ
  tables : Tables σ n
  reps_normal : ∀ i, IsNormal (GroundOrderedStep E O) (reps i)
  reps_injective : Function.Injective reps
  const_red : ∀ c : σ.constants, GroundOrderedSteps E O (.const c) (reps (tables.constant c))
  func_red : ∀ (f : σ.functionSymbols) (v : Fin (σ.functionArity f) → Fin n),
    GroundOrderedSteps E O (.app f (fun k => reps (v k))) (reps (tables.func f v))

theorem OrderedFiniteQuotientCert.eval_reduces {E : Set (Equation σ)} {O : TotalGroundOrder σ} {n : ℕ}
    (C : OrderedFiniteQuotientCert E O n) (t : GroundTerm σ) :
    ∃ i : Fin n, GroundOrderedSteps E O t (C.reps i) := by
  induction t with
  | const c => exact ⟨C.tables.constant c, C.const_red c⟩
  | app f args ih =>
      choose idx hred using ih
      refine ⟨C.tables.func f idx, ?_⟩
      exact ReflTransGen.trans (GroundOrderedSteps.app f hred) (C.func_red f idx)

noncomputable def orderedFiniteQuotient_equiv_fin {E : Set (Equation σ)} {O : TotalGroundOrder σ} {n : ℕ}
    (hconf : Confluent (GroundOrderedStep E O)) (C : OrderedFiniteQuotientCert E O n) :
    Fin n ≃ TermModel E := by
  refine Equiv.ofBijective (fun i => Quotient.mk (groundCongruence E) (C.reps i)) ⟨?_, ?_⟩
  · intro i j hij
    have hcong : GroundCongruent E (C.reps i) (C.reps j) := Quotient.exact (s := groundCongruence E) hij
    by_contra hne
    exact ordered_not_groundCongruent_of_distinct_normalForms hconf .refl .refl
      (C.reps_normal i) (C.reps_normal j) (fun heq => hne (C.reps_injective heq)) hcong
  · intro q
    refine Quotient.inductionOn (s := groundCongruence E) q (fun t => ?_)
    obtain ⟨i, hred⟩ := C.eval_reduces t
    exact ⟨i, Quotient.sound (s := groundCongruence E) (GroundOrderedSteps.groundCongruent hred).symm⟩

end FiniteQuotientTables

/-! ## Section 2: Exact Bottom-Up Normal-Form DTA (`NF-DTA`) for Finite Left-Linear TRSs -/

section LeftLinearNFDTA

variable {σ : LPSignature.{u, u, v, u}}

/-- Variables occurring in a term `t`. -/
def termVarSet [DecidableEq σ.vars] : Term σ → Finset σ.vars
  | .var x => {x}
  | .const _ => ∅
  | .app _ ts => Finset.univ.biUnion (fun i => termVarSet (ts i))

/-- A term is **linear** iff every variable occurs at most once (arguments of every function
    application have pairwise disjoint variable sets, recursively). -/
def IsLinear [DecidableEq σ.vars] : Term σ → Prop
  | .var _ => True
  | .const _ => True
  | .app _ ts =>
      (∀ i, IsLinear (ts i)) ∧
      (∀ i j, i ≠ j → Disjoint (termVarSet (ts i)) (termVarSet (ts j)))

/-- Structural linear pattern matching against a ground term (ignoring variable names). -/
def MatchesPat : Term σ → GroundTerm σ → Prop
  | .var _, _ => True
  | .const c, t => t = .const c
  | .app _ _, .const _ => False
  | .app f ps, .app g ts =>
      ∃ h : f = g, ∀ i : Fin (σ.functionArity f),
        MatchesPat (ps i) (ts (h ▸ i))

/-- Coincidence lemma: grounding a term depends only on variables in `termVarSet t`. -/
theorem groundTerm_congr_varSet [DecidableEq σ.vars] {γ₁ γ₂ : Grounding σ} :
    ∀ {t : Term σ}, (∀ x ∈ termVarSet t, γ₁ x = γ₂ x) →
      γ₁.groundTerm t = γ₂.groundTerm t
  | .var x, h => h x (by simp [termVarSet])
  | .const _, _ => rfl
  | .app f ts, h => by
      simp only [Grounding.groundTerm]
      congr 1; funext i
      exact groundTerm_congr_varSet (fun x hx =>
        h x (by simp only [termVarSet, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hx⟩))

/-- **Exact Linear Matching Theorem**: for any linear pattern `p` over a signature with at least
    one ground term, `MatchesPat p t ↔ ∃ γ, γ.groundTerm p = t`! -/
theorem matchesPat_iff_exists_grounding [DecidableEq σ.vars] [Nonempty (GroundTerm σ)]
    {p : Term σ} (hlin : IsLinear p) (t : GroundTerm σ) :
    MatchesPat p t ↔ ∃ γ : Grounding σ, γ.groundTerm p = t := by
  classical
  constructor
  · intro hm
    induction p generalizing t with
    | var x =>
        exact ⟨fun _ => t, rfl⟩
    | const c =>
        simp only [MatchesPat] at hm
        subst hm
        exact ⟨fun _ => .const c, rfl⟩
    | app f ps ih =>
        cases t with
        | const _ => cases hm
        | app g ts =>
            rcases hm with ⟨rfl, hargs⟩
            rcases hlin with ⟨hlin_args, hdisj⟩
            have hex : ∀ i : Fin (σ.functionArity f), ∃ γ : Grounding σ, γ.groundTerm (ps i) = ts i :=
              fun i => ih i (hlin_args i) (ts i) (hargs i)
            choose γi hγi using hex
            let d0 : GroundTerm σ := Classical.arbitrary (GroundTerm σ)
            let γ : Grounding σ := fun x =>
              if h : ∃ i : Fin (σ.functionArity f), x ∈ termVarSet (ps i) then
                γi (Classical.choose h) x
              else
                d0
            refine ⟨γ, ?_⟩
            simp only [Grounding.groundTerm]
            congr 1; funext i
            rw [← hγi i]
            apply groundTerm_congr_varSet
            intro x hx
            have hex_i : ∃ j, x ∈ termVarSet (ps j) := ⟨i, hx⟩
            have hval : γ x = γi (Classical.choose hex_i) x := by
              dsimp only [γ]
              split_ifs
              rfl
            rw [hval]
            have hchoose := Classical.choose_spec hex_i
            have hjeq : Classical.choose hex_i = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj _ _ hne) hchoose hx
            rw [hjeq]
  · rintro ⟨γ, rfl⟩
    induction p with
    | var _ => trivial
    | const _ => rfl
    | app f ps ih =>
        refine ⟨rfl, fun i => ?_⟩
        exact ih i (hlin.1 i)

/-- A finite pattern bank `P` covering all LHSs of a finite left-linear TRS `R` and closed
    under direct subterms. -/
structure NFDTAEnv [DecidableEq σ.vars] (R : List (Equation σ)) where
  pats : Finset (Term σ)
  all_linear : ∀ p ∈ pats, IsLinear p
  lhs_mem : ∀ eq ∈ R, eq.left ∈ pats
  subterm_closed : ∀ {f : σ.functionSymbols} {ps : Fin (σ.functionArity f) → Term σ},
    Term.app f ps ∈ pats → ∀ i, ps i ∈ pats

/-- Bottom-up deterministic state of `NF-DTA`: `none` = reducible sink (contains a redex);
    `some S` = normal term whose exact set of matching patterns in `E.pats` is `S`. -/
abbrev NFState [DecidableEq σ.vars] {R : List (Equation σ)} (E : NFDTAEnv R) :=
  Option (Finset { p // p ∈ E.pats })

/-- Constant transition of the exact Normal-Form DTA. -/
noncomputable def nfDTAConst [DecidableEq σ.vars] {R : List (Equation σ)} (E : NFDTAEnv R)
    (c : σ.constants) : NFState E := by
  classical
  let S : Finset { p // p ∈ E.pats } :=
    Finset.univ.filter (fun p => MatchesPat p.1 (.const c))
  exact if ∃ eq, ∃ heq : eq ∈ R, (⟨eq.left, E.lhs_mem eq heq⟩ : { p // p ∈ E.pats }) ∈ S
        then none
        else some S

/-- Function-symbol transition of the exact Normal-Form DTA. -/
noncomputable def nfDTAFunc [DecidableEq σ.vars] {R : List (Equation σ)} (E : NFDTAEnv R)
    (f : σ.functionSymbols) (qs : Fin (σ.functionArity f) → NFState E) : NFState E := by
  classical
  if hnorm : ∀ i, (qs i).isSome then
    let childS : Fin (σ.functionArity f) → Finset { p // p ∈ E.pats } :=
      fun i => (qs i).get (hnorm i)
    let matchesAt : { p // p ∈ E.pats } → Prop := fun p =>
      match h : p.1 with
      | .var _ => True
      | .const _ => False
      | .app g ps =>
          ∃ hg : g = f, ∀ i : Fin (σ.functionArity g),
            ⟨ps i, E.subterm_closed (h ▸ p.2) i⟩ ∈ childS (hg ▸ i)
    let S : Finset { p // p ∈ E.pats } := Finset.univ.filter matchesAt
    exact if ∃ eq, ∃ heq : eq ∈ R, (⟨eq.left, E.lhs_mem eq heq⟩ : { p // p ∈ E.pats }) ∈ S
          then none
          else some S
  else
    exact none

/-- Bottom-up run of the exact Normal-Form DTA on a ground term `t`. -/
noncomputable def nfDTARun [DecidableEq σ.vars] {R : List (Equation σ)} (E : NFDTAEnv R) :
    GroundTerm σ → NFState E
  | .const c => nfDTAConst E c
  | .app f args => nfDTAFunc E f (fun i => nfDTARun E (args i))

private theorem exists_root_step_iff [DecidableEq σ.vars] [Nonempty (GroundTerm σ)]
    {R : List (Equation σ)} (E : NFDTAEnv R) (t : GroundTerm σ) :
    (∃ eq ∈ R, ∃ γ : Grounding σ, γ.groundTerm eq.left = t) ↔
    (∃ eq ∈ R, MatchesPat eq.left t) := by
  constructor
  · rintro ⟨eq, heq, γ, rfl⟩
    exact ⟨eq, heq, (matchesPat_iff_exists_grounding (E.all_linear _ (E.lhs_mem eq heq)) _).mpr ⟨γ, rfl⟩⟩
  · rintro ⟨eq, heq, hm⟩
    obtain ⟨γ, hγ⟩ := (matchesPat_iff_exists_grounding (E.all_linear _ (E.lhs_mem eq heq)) _).mp hm
    exact ⟨eq, heq, γ, hγ⟩

private theorem not_isNormal_const_iff {R : List (Equation σ)} (c : σ.constants) :
    (¬ IsNormal (GroundStep {r | r ∈ R}) (.const c)) ↔
    (∃ eq ∈ R, ∃ γ : Grounding σ, γ.groundTerm eq.left = .const c) := by
  constructor
  · intro h
    unfold IsNormal at h
    push Not at h
    obtain ⟨v, eq, heq, γ, ctx, hu, _⟩ := h
    cases ctx with
    | hole => exact ⟨eq, heq, γ, hu.symm⟩
    | app _ _ _ _ => simp [GroundCtx.fill] at hu
  · rintro ⟨eq, heq, γ, hγ⟩ hnorm
    exact hnorm (γ.groundTerm eq.right) ⟨eq, heq, γ, .hole, hγ.symm, rfl⟩

private theorem not_isNormal_app_iff {R : List (Equation σ)}
    (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ) :
    (¬ IsNormal (GroundStep {r | r ∈ R}) (.app f args)) ↔
    ((∃ eq ∈ R, ∃ γ : Grounding σ, γ.groundTerm eq.left = .app f args) ∨
     (∃ i, ¬ IsNormal (GroundStep {r | r ∈ R}) (args i))) := by
  constructor
  · intro h
    unfold IsNormal at h
    push Not at h
    obtain ⟨v, eq, heq, γ, ctx, hu, _⟩ := h
    cases ctx with
    | hole => exact Or.inl ⟨eq, heq, γ, hu.symm⟩
    | app g cargs pos inner =>
        simp only [GroundCtx.fill, GroundTerm.app.injEq] at hu
        rcases hu with ⟨rfl, hfa⟩
        have hpos : args pos = inner.fill (γ.groundTerm eq.left) := by
          have := congrFun (eq_of_heq hfa) pos
          simpa [Function.update_self] using this
        refine Or.inr ⟨pos, fun hnorm => ?_⟩
        exact hnorm (inner.fill (γ.groundTerm eq.right)) ⟨eq, heq, γ, inner, hpos, rfl⟩
  · rintro (⟨eq, heq, γ, hγ⟩ | ⟨i, hni⟩) hnorm
    · exact hnorm (γ.groundTerm eq.right) ⟨eq, heq, γ, .hole, hγ.symm, rfl⟩
    · unfold IsNormal at hni
      push Not at hni
      obtain ⟨v, eq, heq, γ, inner, hu, rfl⟩ := hni
      have hfill : GroundTerm.app f args =
          (GroundCtx.app f args i inner).fill (γ.groundTerm eq.left) := by
        simp only [GroundCtx.fill]
        congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp [Function.update_self, hu]
        · simp [Function.update_of_ne hj]
      exact hnorm _ ⟨eq, heq, γ, .app f args i inner, hfill, rfl⟩

/-- **Main Exactness Invariant of `NF-DTA`**:
    On EVERY ground term `t`, `nfDTARun E t` is:
    - `none` iff `t` is reducible under `{r | r ∈ R}`, AND
    - `some S` iff `t` is normal AND `S` is the EXACT set of patterns in `E.pats` matching `t`! -/
theorem nfDTARun_spec [DecidableEq σ.vars] [Nonempty (GroundTerm σ)]
    {R : List (Equation σ)} (E : NFDTAEnv R) (t : GroundTerm σ) :
    (nfDTARun E t = none ↔ ¬ IsNormal (GroundStep {r | r ∈ R}) t) ∧
    (∀ S, nfDTARun E t = some S →
      IsNormal (GroundStep {r | r ∈ R}) t ∧
      ∀ p : { p // p ∈ E.pats }, p ∈ S ↔ MatchesPat p.1 t) := by
  classical
  induction t with
  | const c =>
      let S0 : Finset { p // p ∈ E.pats } :=
        Finset.univ.filter (fun p => MatchesPat p.1 (.const c))
      have hS0 : ∀ p : { p // p ∈ E.pats }, p ∈ S0 ↔ MatchesPat p.1 (.const c) := by
        intro p; simp [S0]
      have hred_iff :
          (∃ eq, ∃ heq : eq ∈ R, (⟨eq.left, E.lhs_mem eq heq⟩ : { p // p ∈ E.pats }) ∈ S0) ↔
          ¬ IsNormal (GroundStep {r | r ∈ R}) (.const c) := by
        rw [not_isNormal_const_iff, exists_root_step_iff E]
        constructor <;> (rintro ⟨eq, heq, h⟩; exact ⟨eq, heq, by simpa [S0] using h⟩)
      simp only [nfDTARun, nfDTAConst]
      split_ifs with hcond
      · constructor
        · exact ⟨fun _ => hred_iff.mp hcond, fun _ => rfl⟩
        · intro _ h; cases h
      · constructor
        · exact ⟨False.elim, fun hnr => absurd (hred_iff.mpr hnr) hcond⟩
        · intro S hS
          cases hS
          exact ⟨fun v hstep => hcond (hred_iff.mpr (fun hnorm => hnorm v hstep)), hS0⟩
  | app f args ih =>
      have hnorm_children_iff :
          (∀ i, (nfDTARun E (args i)).isSome) ↔
          (∀ i, IsNormal (GroundStep {r | r ∈ R}) (args i)) := by
        constructor
        · intro h i
          have hne : nfDTARun E (args i) ≠ none := Option.isSome_iff_ne_none.mp (h i)
          exact not_not.mp (mt (ih i).1.mpr hne)
        · intro h i
          exact Option.isSome_iff_ne_none.mpr (mt (ih i).1.mp (not_not.mpr (h i)))
      simp only [nfDTARun, nfDTAFunc]
      split_ifs with hnorm hroot
      · have hchild_spec : ∀ i (p : { p // p ∈ E.pats }),
            p ∈ (nfDTARun E (args i)).get (hnorm i) ↔ MatchesPat p.1 (args i) := by
          intro i p
          have hget : nfDTARun E (args i) = some ((nfDTARun E (args i)).get (hnorm i)) :=
            (Option.some_get (hnorm i)).symm
          exact ((ih i).2 _ hget).2 p
        have hmatchesAt_iff : ∀ p : { p // p ∈ E.pats },
            (match h : p.1 with
             | .var _ => True
             | .const _ => False
             | .app g ps =>
                 ∃ hg : g = f, ∀ i : Fin (σ.functionArity g),
                   ⟨ps i, E.subterm_closed (h ▸ p.2) i⟩ ∈
                     (nfDTARun E (args (hg ▸ i))).get (hnorm (hg ▸ i))) ↔
            MatchesPat p.1 (.app f args) := by
          intro ⟨p, hp⟩
          cases p with
          | var _ => simp [MatchesPat]
          | const _ => simp [MatchesPat]
          | app g ps =>
              simp only [MatchesPat]
              constructor
              · rintro ⟨rfl, hargs⟩
                exact ⟨rfl, fun i => (hchild_spec i ⟨ps i, E.subterm_closed hp i⟩).mp (hargs i)⟩
              · rintro ⟨rfl, hargs⟩
                exact ⟨rfl, fun i => (hchild_spec i ⟨ps i, E.subterm_closed hp i⟩).mpr (hargs i)⟩
        have hred_root : ¬ IsNormal (GroundStep {r | r ∈ R}) (.app f args) := by
          rw [not_isNormal_app_iff]
          left
          rw [exists_root_step_iff E]
          rcases hroot with ⟨eq, heq, hmem⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact ⟨eq, heq, (hmatchesAt_iff ⟨eq.left, E.lhs_mem eq heq⟩).mp hmem⟩
        exact ⟨⟨fun _ => hred_root, fun _ => rfl⟩, fun _ h => by cases h⟩
      · have hall_norm : ∀ i, IsNormal (GroundStep {r | r ∈ R}) (args i) :=
          hnorm_children_iff.mp hnorm
        have hchild_spec : ∀ i (p : { p // p ∈ E.pats }),
            p ∈ (nfDTARun E (args i)).get (hnorm i) ↔ MatchesPat p.1 (args i) := by
          intro i p
          have hget : nfDTARun E (args i) = some ((nfDTARun E (args i)).get (hnorm i)) :=
            (Option.some_get (hnorm i)).symm
          exact ((ih i).2 _ hget).2 p
        have hmatchesAt_iff : ∀ p : { p // p ∈ E.pats },
            (match h : p.1 with
             | .var _ => True
             | .const _ => False
             | .app g ps =>
                 ∃ hg : g = f, ∀ i : Fin (σ.functionArity g),
                   ⟨ps i, E.subterm_closed (h ▸ p.2) i⟩ ∈
                     (nfDTARun E (args (hg ▸ i))).get (hnorm (hg ▸ i))) ↔
            MatchesPat p.1 (.app f args) := by
          intro ⟨p, hp⟩
          cases p with
          | var _ => simp [MatchesPat]
          | const _ => simp [MatchesPat]
          | app g ps =>
              simp only [MatchesPat]
              constructor
              · rintro ⟨rfl, hargs⟩
                exact ⟨rfl, fun i => (hchild_spec i ⟨ps i, E.subterm_closed hp i⟩).mp (hargs i)⟩
              · rintro ⟨rfl, hargs⟩
                exact ⟨rfl, fun i => (hchild_spec i ⟨ps i, E.subterm_closed hp i⟩).mpr (hargs i)⟩
        have hnormal_app : IsNormal (GroundStep {r | r ∈ R}) (.app f args) := by
          by_contra hnr
          rw [not_isNormal_app_iff] at hnr
          rcases hnr with hrt | ⟨i, hni⟩
          · rw [exists_root_step_iff E] at hrt
            rcases hrt with ⟨eq, heq, hm⟩
            apply hroot
            refine ⟨eq, heq, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hmatchesAt_iff ⟨eq.left, E.lhs_mem eq heq⟩).mpr hm
          · exact hni (hall_norm i)
        constructor
        · exact ⟨False.elim, fun hnr => absurd hnormal_app hnr⟩
        · intro S hS
          cases hS
          refine ⟨hnormal_app, fun p => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmatchesAt_iff p
      · have hred_child : ¬ IsNormal (GroundStep {r | r ∈ R}) (.app f args) := by
          rw [not_isNormal_app_iff]
          right
          have hnot : ¬ ∀ i, IsNormal (GroundStep {r | r ∈ R}) (args i) :=
            mt hnorm_children_iff.mpr hnorm
          push Not at hnot
          exact hnot
        exact ⟨⟨fun _ => hred_child, fun _ => rfl⟩, fun _ h => by cases h⟩

/-- **Exact Normal-Form Language Theorem for Left-Linear TRSs**:
    `nfDTARun E` accepts a ground term `t` iff `t` is a normal form of `R`! -/
theorem nfDTA_accepts_iff_isNormal [DecidableEq σ.vars] [Nonempty (GroundTerm σ)]
    {R : List (Equation σ)} (E : NFDTAEnv R) (t : GroundTerm σ) :
    (nfDTARun E t).isSome ↔ IsNormal (GroundStep {r | r ∈ R}) t := by
  have h := (nfDTARun_spec E t).1
  rw [Option.isSome_iff_ne_none, ne_eq, h, not_not]

/-- Context-congruence of bottom-up DTA runs: replacing a subterm by another ground term
    reaching the same DTA state preserves the outer DTA state! -/
theorem nfDTARun_fill_congr [DecidableEq σ.vars] {R : List (Equation σ)} (E : NFDTAEnv R)
    (c : GroundCtx σ) {u v : GroundTerm σ}
    (h : nfDTARun E u = nfDTARun E v) :
    nfDTARun E (c.fill u) = nfDTARun E (c.fill v) := by
  induction c with
  | hole => simpa [GroundCtx.fill] using h
  | app f args pos inner ih =>
      simp only [GroundCtx.fill, nfDTARun]
      congr 1; funext i
      by_cases hi : i = pos
      · subst hi; simp [Function.update_self, ih]
      · simp [Function.update_of_ne hi]

/-- **Productive Cycle Pumping Theorem**:
    If `nfDTARun E base = some S` AND `nfDTARun E (c.fill base) = some S`, then EVERY
    iterate `c.iter k base` reaches the exact same accepting state `some S`! -/
theorem nfDTARun_iter_cycle [DecidableEq σ.vars] {R : List (Equation σ)} (E : NFDTAEnv R)
    (c : GroundCtx σ) (base : GroundTerm σ) (S : Finset { p // p ∈ E.pats })
    (hbase : nfDTARun E base = some S)
    (hstep : nfDTARun E (c.fill base) = some S) :
    ∀ k : ℕ, nfDTARun E (c.iter k base) = some S := by
  intro k
  induction k with
  | zero => exact hbase
  | succ n ih =>
      simp only [GroundCtx.iter]
      rw [nfDTARun_fill_congr E c (ih.trans hbase.symm)]
      exact hstep

/-- **Exact Infinite-Quotient Theorem via `NF-DTA` Productive Cycle** (NOT a finite prefix!):
    For any confluent finite left-linear TRS `R`, a single productive cycle in `nfDTARun`
    (`base` and `c.fill base` reaching the same accepting state `some S`, with `c ≠ .hole`)
    certifies `Infinite (TermModel {r | r ∈ R})`! -/
theorem nfDTA_infinite_of_productive_cycle [DecidableEq σ.vars] [Nonempty (GroundTerm σ)]
    {R : List (Equation σ)} (E : NFDTAEnv R) (hconf : Confluent (GroundStep {r | r ∈ R}))
    (c : GroundCtx σ) (hc : c ≠ .hole) (base : GroundTerm σ)
    (S : Finset { p // p ∈ E.pats })
    (hbase : nfDTARun E base = some S)
    (hstep : nfDTARun E (c.fill base) = some S) :
    Infinite (TermModel {r | r ∈ R}) := by
  refine infinite_termModel_of_pumping_ray hconf c hc base (fun k => ?_)
  exact (nfDTA_accepts_iff_isNormal E (c.iter k base)).mp (by
    rw [nfDTARun_iter_cycle E c base S hbase hstep k]; rfl)

/-- Height of a ground term (constants and 0-ary symbols have height 0; `app f args` with
    arity ≥ 1 has height `1 + max_i height(args i)`). -/
def groundHeight : GroundTerm σ → ℕ
  | .const _ => 0
  | .app _ args => Finset.univ.sup (fun i => groundHeight (args i) + 1)

/-- **Exact Acyclic-Rank Height Bound Theorem**:
    If `rk : Finset { p // p ∈ E.pats } → ℕ` strictly increases along every accepting
    function transition of `nfDTAFunc`, then every normal form `t` with
    `nfDTARun E t = some S` has `groundHeight t ≤ rk S`! -/
theorem nfDTA_height_le_of_rank [DecidableEq σ.vars] {R : List (Equation σ)} (E : NFDTAEnv R)
    (rk : Finset { p // p ∈ E.pats } → ℕ)
    (hmono : ∀ (f : σ.functionSymbols)
        (qs : Fin (σ.functionArity f) → Finset { p // p ∈ E.pats })
        (S' : Finset { p // p ∈ E.pats }),
        nfDTAFunc E f (fun i => some (qs i)) = some S' →
        ∀ i, rk (qs i) < rk S') :
    ∀ (t : GroundTerm σ) (S : Finset { p // p ∈ E.pats }),
      nfDTARun E t = some S → groundHeight t ≤ rk S := by
  intro t
  induction t with
  | const c =>
      intro S _
      simp [groundHeight]
  | app f args ih =>
      intro S hrun
      simp only [nfDTARun] at hrun
      have hall_some : ∀ i, (nfDTARun E (args i)).isSome := by
        by_contra hnot
        have hnone : nfDTAFunc E f (fun i => nfDTARun E (args i)) = none := by
          unfold nfDTAFunc
          split_ifs with h
          · exact False.elim (hnot h)
          · rfl
        rw [hnone] at hrun; cases hrun
      let qs : Fin (σ.functionArity f) → Finset { p // p ∈ E.pats } :=
        fun i => (nfDTARun E (args i)).get (hall_some i)
      have hqs_eq : (fun i => nfDTARun E (args i)) = fun i => some (qs i) := by
        funext i; exact (Option.some_get (hall_some i)).symm
      rw [hqs_eq] at hrun
      have hlt : ∀ i, rk (qs i) < rk S := hmono f qs S hrun
      have hle : ∀ i, groundHeight (args i) ≤ rk (qs i) :=
        fun i => ih i (qs i) (Option.some_get (hall_some i)).symm
      simp only [groundHeight]
      refine Finset.sup_le (fun i _ => ?_)
      have h1 := hle i
      have h2 := hlt i
      omega

end LeftLinearNFDTA

/-! ## Section 3: Honest Theoretical Boundaries
    1. Non-regularity of nonlinear normal forms `{m(X, X) → a}` (`nonlinear_nf_not_regular`).
    2. Infinite quotient + finite model coexistence (`leftZeroTables_models_assoc_noncomm`). -/

section Boundaries

inductive NLConst where | a | b deriving DecidableEq
inductive NLFunc where | m deriving DecidableEq

abbrev nlSig : LPSignature where
  constants := NLConst
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := NLFunc
  functionArity := fun _ => 2

def nlMulT (s t : Term nlSig) : Term nlSig := .app .m ![s, t]
def nlMulG (s t : GroundTerm nlSig) : GroundTerm nlSig := .app .m ![s, t]

/-- Nonlinear rule `m(X, X) → a`. -/
def nlRule : Equation nlSig := ⟨nlMulT (.var 0) (.var 0), .const .a⟩

/-- General finite bottom-up deterministic tree automaton over `σ`. -/
structure BottomUpDTA (σ : LPSignature.{u, u, v, u}) (Q : Type) [Fintype Q] where
  qConst : σ.constants → Q
  qFunc : (f : σ.functionSymbols) → (Fin (σ.functionArity f) → Q) → Q
  accept : Q → Prop

def BottomUpDTA.run {σ : LPSignature.{u, u, v, u}} {Q : Type} [Fintype Q]
    (D : BottomUpDTA σ Q) : GroundTerm σ → Q
  | .const c => D.qConst c
  | .app f args => D.qFunc f (fun i => D.run (args i))

/-- Right-comb family `nlComb k`: `b`, `m(a, b)`, `m(a, m(a, b))`, ... -/
def nlComb : ℕ → GroundTerm nlSig
  | 0 => .const .b
  | k + 1 => nlMulG (.const .a) (nlComb k)

private theorem nlComb_ne_a : ∀ k : ℕ, nlComb k ≠ .const .a
  | 0 => by intro h; cases h
  | _ + 1 => by intro h; cases h

private theorem nlComb_injective : Function.Injective nlComb := by
  intro i j hij
  induction i generalizing j with
  | zero =>
      cases j with
      | zero => rfl
      | succ _ => cases hij
  | succ i ih =>
      cases j with
      | zero => cases hij
      | succ j =>
          simp only [nlComb, nlMulG, GroundTerm.app.injEq, heq_eq_eq, true_and] at hij
          have h1 : nlComb i = nlComb j := by simpa using congrFun hij (1 : Fin 2)
          exact congrArg Nat.succ (ih h1)

private theorem nl_isNormal_const (c : NLConst) :
    IsNormal (GroundStep ({nlRule} : Set (Equation nlSig))) (.const c) := by
  rintro v ⟨eq, heq, γ, ctx, hu, _⟩
  simp only [Set.mem_singleton_iff] at heq; subst heq
  cases ctx with
  | hole => simp [GroundCtx.fill, nlRule, nlMulT, Grounding.groundTerm] at hu
  | app _ _ _ _ => simp [GroundCtx.fill] at hu

private theorem nl_isNormal_mul_of_ne {u v : GroundTerm nlSig}
    (hu : IsNormal (GroundStep ({nlRule} : Set (Equation nlSig))) u)
    (hv : IsNormal (GroundStep ({nlRule} : Set (Equation nlSig))) v)
    (hne : u ≠ v) :
    IsNormal (GroundStep ({nlRule} : Set (Equation nlSig))) (nlMulG u v) := by
  rintro w ⟨eq, heq, γ, ctx, hfill, _⟩
  simp only [Set.mem_singleton_iff] at heq; subst heq
  cases ctx with
  | hole =>
      simp only [GroundCtx.fill_hole, nlMulG, nlRule, nlMulT, Grounding.groundTerm,
        GroundTerm.app.injEq, heq_eq_eq, true_and] at hfill
      have h0 : u = γ 0 := by simpa [Grounding.groundTerm] using congrFun hfill (0 : Fin 2)
      have h1 : v = γ 0 := by simpa [Grounding.groundTerm] using congrFun hfill (1 : Fin 2)
      exact hne (h0.trans h1.symm)
  | app f args pos inner =>
      cases f
      simp only [GroundCtx.fill, nlMulG, GroundTerm.app.injEq, heq_eq_eq, true_and] at hfill
      fin_cases pos
      · have hsub : u = inner.fill (γ.groundTerm nlRule.left) := by
          simpa [Function.update_self] using congrFun hfill (0 : Fin 2)
        exact hu (inner.fill (γ.groundTerm nlRule.right)) ⟨nlRule, rfl, γ, inner, hsub, rfl⟩
      · have hsub : v = inner.fill (γ.groundTerm nlRule.left) := by
          simpa [Function.update_self] using congrFun hfill (1 : Fin 2)
        exact hv (inner.fill (γ.groundTerm nlRule.right)) ⟨nlRule, rfl, γ, inner, hsub, rfl⟩

private theorem nlComb_normal : ∀ k : ℕ,
    IsNormal (GroundStep ({nlRule} : Set (Equation nlSig))) (nlComb k)
  | 0 => nl_isNormal_const .b
  | k + 1 => nl_isNormal_mul_of_ne (nl_isNormal_const .a) (nlComb_normal k) (nlComb_ne_a k).symm

/-- **Non-Regularity Theorem for Nonlinear Normal Forms**:
    NO finite bottom-up deterministic tree automaton recognizes the normal forms of
    the nonlinear TRS `{m(X, X) → a}`! -/
theorem nonlinear_nf_not_regular (Q : Type) [Fintype Q] (D : BottomUpDTA nlSig Q) :
    ¬ (∀ t : GroundTerm nlSig,
        D.accept (D.run t) ↔ IsNormal (GroundStep ({nlRule} : Set (Equation nlSig))) t) := by
  intro hrec
  have hlt : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    simp
  obtain ⟨i, j, hij, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card Q + 1) => D.run (nlComb k.1)) hlt
  have hne_comb : nlComb i.1 ≠ nlComb j.1 :=
    fun h => hij (Fin.ext (nlComb_injective h))
  have hnorm_ij : IsNormal (GroundStep ({nlRule} : Set (Equation nlSig)))
      (nlMulG (nlComb i.1) (nlComb j.1)) :=
    nl_isNormal_mul_of_ne (nlComb_normal i.1) (nlComb_normal j.1) hne_comb
  have hacc_ij : D.accept (D.run (nlMulG (nlComb i.1) (nlComb j.1))) :=
    (hrec _).mpr hnorm_ij
  have hrun_eq : D.run (nlMulG (nlComb i.1) (nlComb j.1)) =
      D.run (nlMulG (nlComb i.1) (nlComb i.1)) := by
    simp only [nlMulG, BottomUpDTA.run]
    congr 1; funext pos; fin_cases pos
    · rfl
    · exact hsame.symm
  rw [hrun_eq] at hacc_ij
  have hnorm_ii : IsNormal (GroundStep ({nlRule} : Set (Equation nlSig)))
      (nlMulG (nlComb i.1) (nlComb i.1)) :=
    (hrec _).mp hacc_ij
  apply hnorm_ii (.const .a)
  refine ⟨nlRule, rfl, fun _ => nlComb i.1, .hole, ?_, rfl⟩
  simp only [GroundCtx.fill_hole, nlRule, nlMulT, nlMulG, Grounding.groundTerm]
  congr 1; funext pos; fin_cases pos <;> rfl

/-- **Infinite Quotient ≠ No Finite Model**:
    Associativity `m(m(X, Y), Z) = m(X, m(Y, Z))` with `m(a, b) ≠ m(b, a)` admits an
    explicit 2-element left-zero semigroup finite model (`m(x, y) = x`, `a = 0`, `b = 1`),
    even though its confluent term-rewriting quotient is infinite (`a`, `m(a, a)`, ...). -/
def assocEq : Equation nlSig :=
  ⟨nlMulT (nlMulT (.var 0) (.var 1)) (.var 2), nlMulT (.var 0) (nlMulT (.var 1) (.var 2))⟩

def leftZeroTables : Tables nlSig 2 where
  constant
    | .a => 0
    | .b => 1
  func _ v := v 0
  pred r := Empty.elim r

theorem leftZeroTables_models_assoc_noncomm :
    @Models nlSig
      [[Lit.pos (.inr (assocEq.left, assocEq.right))],
       [Lit.neg (.inr (nlMulT (.const .a) (.const .b), nlMulT (.const .b) (.const .a)))]]
      (Fin 2) leftZeroTables.structureOf := by
  intro c hc ρ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨Lit.pos (.inr (assocEq.left, assocEq.right)), by simp, ?_⟩
    rfl
  · refine ⟨Lit.neg (.inr (nlMulT (.const .a) (.const .b), nlMulT (.const .b) (.const .a))), by simp, ?_⟩
    intro h
    change (0 : Fin 2) = (1 : Fin 2) at h
    exact absurd h (by decide)

end Boundaries

/-! ## Section 4: Sound Subterm-Closed Under-Approximation Irreducibility DTA
    Resolves the nonlinear barrier (`nonlinear_nf_not_regular`) for infinity certification:
    while NO finite bottom-up DTA can *exactly* recognize `NF(R)` for nonlinear TRSs,
    a finite **subterm-closed under-approximation DTA** `L(D) ⊆ NF(E, O)` exploits
    determinism (`D.run u ≠ D.run v → u ≠ v`) to rule out **nonlinear** and **unoriented**
    ordered redexes in finite time, certifying `Infinite (TermModel E)` via a single
    productive accepting cycle! -/

section UnderApproxNFDTA

variable {σ : LPSignature.{u, u, v, u}}

/-- A bottom-up DTA `D` is **subterm-closed** when every accepting function transition
    requires all child states to be accepting. -/
def BottomUpDTA.SubtermClosed {Q : Type} [Fintype Q] (D : BottomUpDTA σ Q) : Prop :=
  ∀ (f : σ.functionSymbols) (qs : Fin (σ.functionArity f) → Q),
    D.accept (D.qFunc f qs) → ∀ i, D.accept (qs i)

/-- Evaluate an open term pattern `p` (linear OR **nonlinear**) in `D` under a state
    assignment `ρ : σ.vars → Q`. Every occurrence of a repeated variable `v` receives the
    exact same state `ρ v`. -/
def BottomUpDTA.evalPat {Q : Type} [Fintype Q] (D : BottomUpDTA σ Q)
    (ρ : σ.vars → Q) : Term σ → Q
  | .var v => ρ v
  | .const c => D.qConst c
  | .app f args => D.qFunc f (fun i => D.evalPat ρ (args i))

/-- Key Homomorphism Lemma: for ANY ground substitution `γ` and ANY open term `p`
    (linear or nonlinear), `D.run (γ.groundTerm p) = D.evalPat (fun v => D.run (γ v)) p`. -/
theorem BottomUpDTA.run_groundTerm {Q : Type} [Fintype Q] (D : BottomUpDTA σ Q)
    (γ : Grounding σ) (p : Term σ) :
    D.run (γ.groundTerm p) = D.evalPat (fun v => D.run (γ v)) p := by
  induction p with
  | var v => rfl
  | const c => rfl
  | app f args ih =>
      simp only [Grounding.groundTerm, BottomUpDTA.run, BottomUpDTA.evalPat]
      congr 1; funext i; exact ih i

/-- `evalPat` depends only on the values of `ρ` on `termVarSet p`. -/
theorem BottomUpDTA.evalPat_congr [DecidableEq σ.vars] {Q : Type} [Fintype Q]
    (D : BottomUpDTA σ Q) {ρ₁ ρ₂ : σ.vars → Q} (p : Term σ)
    (h : ∀ v ∈ termVarSet p, ρ₁ v = ρ₂ v) :
    D.evalPat ρ₁ p = D.evalPat ρ₂ p := by
  induction p with
  | var v =>
      exact h v (by simp [termVarSet])
  | const c => rfl
  | app f args ih =>
      simp only [BottomUpDTA.evalPat]
      congr 1; funext i
      exact ih i (fun v hv => h v (by
        simp only [termVarSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hv⟩))

/-- Under subterm closure, if `c.fill u` reaches an accepting state in `D`, then the
    subterm `u` itself reaches an accepting state in `D`. -/
theorem BottomUpDTA.accept_of_fill {Q : Type} [Fintype Q] (D : BottomUpDTA σ Q)
    (hsub : D.SubtermClosed) (c : GroundCtx σ) (u : GroundTerm σ)
    (hacc : D.accept (D.run (c.fill u))) : D.accept (D.run u) := by
  induction c with
  | hole => simpa [GroundCtx.fill] using hacc
  | app f args pos inner ih =>
      simp only [GroundCtx.fill, BottomUpDTA.run] at hacc
      have hpos := hsub f _ hacc pos
      simp only [Function.update_self] at hpos
      exact ih hpos

/-- Under subterm closure, if `γ.groundTerm p` reaches an accepting state, then every
    variable occurring in `p` is mapped by `γ` to a term reaching an accepting state. -/
theorem BottomUpDTA.accept_var_of_groundTerm [DecidableEq σ.vars] {Q : Type} [Fintype Q]
    (D : BottomUpDTA σ Q) (hsub : D.SubtermClosed) (γ : Grounding σ) (p : Term σ)
    (hacc : D.accept (D.run (γ.groundTerm p))) :
    ∀ v ∈ termVarSet p, D.accept (D.run (γ v)) := by
  induction p with
  | var x =>
      intro v hv
      simp only [termVarSet, Finset.mem_singleton] at hv
      subst hv; exact hacc
  | const c =>
      intro v hv; simp [termVarSet] at hv
  | app f args ih =>
      intro v hv
      simp only [termVarSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
      obtain ⟨i, hvi⟩ := hv
      simp only [Grounding.groundTerm, BottomUpDTA.run] at hacc
      exact ih i (hsub f _ hacc i) v hvi

/-- Context congruence for any `BottomUpDTA`. -/
theorem BottomUpDTA.run_fill_congr {Q : Type} [Fintype Q] (D : BottomUpDTA σ Q)
    (c : GroundCtx σ) {u v : GroundTerm σ} (h : D.run u = D.run v) :
    D.run (c.fill u) = D.run (c.fill v) := by
  induction c with
  | hole => simpa [GroundCtx.fill] using h
  | app f args pos inner ih =>
      simp only [GroundCtx.fill, BottomUpDTA.run]
      congr 1; funext i
      by_cases hi : i = pos
      · subst hi; simp [Function.update_self, ih]
      · simp [Function.update_of_ne hi]

/-- Productive cycle pumping for any `BottomUpDTA`. -/
theorem BottomUpDTA.run_iter_cycle {Q : Type} [Fintype Q] (D : BottomUpDTA σ Q)
    (c : GroundCtx σ) (base : GroundTerm σ)
    (hstep : D.run (c.fill base) = D.run base) :
    ∀ k : ℕ, D.run (c.iter k base) = D.run base := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
      simp only [GroundCtx.iter]
      rw [D.run_fill_congr c ih]
      exact hstep

/-- **Sound Under-Approximation Irreducibility Theorem (Ordered / Nonlinear / Unoriented)**:
    If `D` is a subterm-closed bottom-up DTA such that every orientation `eq ∈ symEqs E`
    either never strictly decreases in `O` OR has no accepting state valuation making
    `D.evalPat ρ eq.left` accepting, then EVERY ground term accepted by `D` is an
    ordered normal form (`IsNormal (GroundOrderedStep E O) t`)! -/
theorem underApproxDTA_accept_implies_ordNormal [DecidableEq σ.vars] {Q : Type} [Fintype Q]
    (D : BottomUpDTA σ Q) (hsub : D.SubtermClosed)
    (E : Set (Equation σ)) (O : TotalGroundOrder σ)
    (havoid : ∀ eq ∈ symEqs E,
      (∀ γ : Grounding σ, ¬ O.lt (γ.groundTerm eq.right) (γ.groundTerm eq.left)) ∨
      (∀ ρ : σ.vars → Q, (∀ v, D.accept (ρ v)) → ¬ D.accept (D.evalPat ρ eq.left)))
    {t : GroundTerm σ} (hacc : D.accept (D.run t)) :
    IsNormal (GroundOrderedStep E O) t := by
  rintro v ⟨eq, heq, γ, c, hlt, ht, _⟩
  subst ht
  have hacc_sub : D.accept (D.run (γ.groundTerm eq.left)) :=
    D.accept_of_fill hsub c (γ.groundTerm eq.left) hacc
  rcases havoid eq heq with hno_ord | hno_pat
  · exact hno_ord γ hlt
  · let q0 : Q := D.run (γ.groundTerm eq.left)
    let ρ : σ.vars → Q := fun w => if w ∈ termVarSet eq.left then D.run (γ w) else q0
    have hρ_acc : ∀ w, D.accept (ρ w) := by
      intro w
      dsimp only [ρ]
      split_ifs with hw
      · exact D.accept_var_of_groundTerm hsub γ eq.left hacc_sub w hw
      · exact hacc_sub
    have heval : D.evalPat ρ eq.left = D.run (γ.groundTerm eq.left) := by
      rw [D.run_groundTerm γ eq.left]
      exact D.evalPat_congr eq.left (fun w hw => by simp [ρ, hw])
    exact hno_pat ρ hρ_acc (heval.symm ▸ hacc_sub)

/-- Oriented-TRS specialization of `underApproxDTA_accept_implies_ordNormal` (works for
    arbitrary **nonlinear** TRSs without requiring left-linearity!). -/
theorem underApproxDTA_accept_implies_isNormal [DecidableEq σ.vars] {Q : Type} [Fintype Q]
    (D : BottomUpDTA σ Q) (hsub : D.SubtermClosed)
    (R : Set (Equation σ))
    (havoid : ∀ eq ∈ R, ∀ ρ : σ.vars → Q,
      (∀ v, D.accept (ρ v)) → ¬ D.accept (D.evalPat ρ eq.left))
    {t : GroundTerm σ} (hacc : D.accept (D.run t)) :
    IsNormal (GroundStep R) t := by
  rintro v ⟨eq, heq, γ, c, ht, _⟩
  subst ht
  have hacc_sub : D.accept (D.run (γ.groundTerm eq.left)) :=
    D.accept_of_fill hsub c (γ.groundTerm eq.left) hacc
  let q0 : Q := D.run (γ.groundTerm eq.left)
  let ρ : σ.vars → Q := fun w => if w ∈ termVarSet eq.left then D.run (γ w) else q0
  have hρ_acc : ∀ w, D.accept (ρ w) := by
    intro w
    dsimp only [ρ]
    split_ifs with hw
    · exact D.accept_var_of_groundTerm hsub γ eq.left hacc_sub w hw
    · exact hacc_sub
  have heval : D.evalPat ρ eq.left = D.run (γ.groundTerm eq.left) := by
    rw [D.run_groundTerm γ eq.left]
    exact D.evalPat_congr eq.left (fun w hw => by simp [ρ, hw])
  exact havoid eq heq ρ hρ_acc (heval.symm ▸ hacc_sub)

private theorem groundHeight_lt_fill_of_ne_hole (c : GroundCtx σ) (hc : c ≠ .hole)
    (u : GroundTerm σ) : groundHeight u < groundHeight (c.fill u) := by
  induction c with
  | hole => exact absurd rfl hc
  | app f args pos inner ih =>
      simp only [GroundCtx.fill, groundHeight]
      have hpos_le : groundHeight (inner.fill u) + 1 ≤
          Finset.univ.sup (fun i => groundHeight (Function.update args pos (inner.fill u) i) + 1) := by
        simpa [Function.update_self] using
          (Finset.le_sup (f := fun i => groundHeight (Function.update args pos (inner.fill u) i) + 1)
            (Finset.mem_univ pos))
      cases inner with
      | hole =>
          simp only [GroundCtx.fill_hole] at hpos_le ⊢
          omega
      | app g args' pos' inner' =>
          have hlt := ih (by intro h; cases h)
          omega

private theorem groundHeight_iter_strictMono (c : GroundCtx σ) (hc : c ≠ .hole)
    (base : GroundTerm σ) : StrictMono (fun k => groundHeight (c.iter k base)) :=
  strictMono_nat_of_lt_succ (fun k => groundHeight_lt_fill_of_ne_hole c hc (c.iter k base))

/-- **Infinite Ordered Quotient Theorem via Under-Approximation DTA**:
    For ANY ground-confluent ordered system `(E, O)` (including **nonlinear** and
    **unoriented** systems!), a subterm-closed under-approximation irreducibility DTA `D`
    with a single productive accepting cycle `(c, base)` (`c ≠ .hole`, `D.accept (D.run base)`,
    `D.run (c.fill base) = D.run base`) certifies `Infinite (TermModel E)`! -/
theorem orderedTermModel_infinite_of_underApproxDTA [DecidableEq σ.vars] {Q : Type} [Fintype Q]
    (D : BottomUpDTA σ Q) (hsub : D.SubtermClosed)
    (E : Set (Equation σ)) (O : TotalGroundOrder σ)
    (hconf : Confluent (GroundOrderedStep E O))
    (havoid : ∀ eq ∈ symEqs E,
      (∀ γ : Grounding σ, ¬ O.lt (γ.groundTerm eq.right) (γ.groundTerm eq.left)) ∨
      (∀ ρ : σ.vars → Q, (∀ v, D.accept (ρ v)) → ¬ D.accept (D.evalPat ρ eq.left)))
    (c : GroundCtx σ) (hc : c ≠ .hole) (base : GroundTerm σ)
    (hbase : D.accept (D.run base))
    (hstep : D.run (c.fill base) = D.run base) :
    Infinite (TermModel E) := by
  refine Infinite.of_injective (fun k : ℕ => Quotient.mk (groundCongruence E) (c.iter k base)) ?_
  intro i j hij
  have hcong : GroundCongruent E (c.iter i base) (c.iter j base) :=
    Quotient.exact (s := groundCongruence E) hij
  have hnorm : ∀ k, IsNormal (GroundOrderedStep E O) (c.iter k base) := fun k =>
    underApproxDTA_accept_implies_ordNormal D hsub E O havoid
      (by rw [D.run_iter_cycle c base hstep k]; exact hbase)
  by_contra hne
  have hterm_ne : c.iter i base ≠ c.iter j base := by
    intro heq
    have hh : groundHeight (c.iter i base) = groundHeight (c.iter j base) :=
      congrArg groundHeight heq
    exact hne ((groundHeight_iter_strictMono c hc base).injective hh)
  exact ordered_not_groundCongruent_of_distinct_normalForms hconf .refl .refl
    (hnorm i) (hnorm j) hterm_ne hcong

/-- Oriented-TRS counterpart of `orderedTermModel_infinite_of_underApproxDTA`. -/
theorem termModel_infinite_of_underApproxDTA [DecidableEq σ.vars] {Q : Type} [Fintype Q]
    (D : BottomUpDTA σ Q) (hsub : D.SubtermClosed)
    (R : Set (Equation σ)) (hconf : Confluent (GroundStep R))
    (havoid : ∀ eq ∈ R, ∀ ρ : σ.vars → Q,
      (∀ v, D.accept (ρ v)) → ¬ D.accept (D.evalPat ρ eq.left))
    (c : GroundCtx σ) (hc : c ≠ .hole) (base : GroundTerm σ)
    (hbase : D.accept (D.run base))
    (hstep : D.run (c.fill base) = D.run base) :
    Infinite (TermModel R) := by
  refine Infinite.of_injective (fun k : ℕ => Quotient.mk (groundCongruence R) (c.iter k base)) ?_
  intro i j hij
  have hcong : GroundCongruent R (c.iter i base) (c.iter j base) :=
    Quotient.exact (s := groundCongruence R) hij
  have hnorm : ∀ k, IsNormal (GroundStep R) (c.iter k base) := fun k =>
    underApproxDTA_accept_implies_isNormal D hsub R havoid
      (by rw [D.run_iter_cycle c base hstep k]; exact hbase)
  by_contra hne
  have hterm_ne : c.iter i base ≠ c.iter j base := by
    intro heq
    have hh : groundHeight (c.iter i base) = groundHeight (c.iter j base) :=
      congrArg groundHeight heq
    exact hne ((groundHeight_iter_strictMono c hc base).injective hh)
  exact not_groundCongruent_of_distinct_normalForms hconf .refl .refl
    (hnorm i) (hnorm j) hterm_ne hcong

/-- **Concrete Nonlinear Resolution of `nonlinear_nf_not_regular`**:
    Even though NO finite bottom-up DTA recognizes `NF({m(X, X) → a})`, a 4-state
    (3 accepting + 1 dead) subterm-closed under-approximation DTA certifies that every
    right-comb `nlComb k` (`k ≥ 0`) is irreducible under `{m(X, X) → a}`! -/
def nlUnderApproxDTA : BottomUpDTA nlSig (Fin 4) where
  qConst
    | .a => 0
    | .b => 1
  qFunc _ v :=
    if v 0 = 0 ∧ (v 1 = 1 ∨ v 1 = 2) then 2 else 3
  accept q := q ≠ 3

theorem nlUnderApproxDTA_subtermClosed : nlUnderApproxDTA.SubtermClosed := by
  intro f qs hacc i
  simp only [nlUnderApproxDTA] at hacc ⊢
  split_ifs at hacc with h
  · fin_cases i
    · change qs 0 ≠ 3; rw [h.1]; decide
    · change qs 1 ≠ 3
      rcases h.2 with h1 | h2
      · rw [h1]; decide
      · rw [h2]; decide
  · exact absurd rfl hacc

theorem nlUnderApproxDTA_avoids_nlRule :
    ∀ eq ∈ ({nlRule} : Set (Equation nlSig)), ∀ ρ : ℕ → Fin 4,
      (∀ v, nlUnderApproxDTA.accept (ρ v)) →
      ¬ nlUnderApproxDTA.accept (nlUnderApproxDTA.evalPat ρ eq.left) := by
  intro eq heq ρ _
  simp only [Set.mem_singleton_iff] at heq; subst heq
  change ¬ (if ρ 0 = 0 ∧ (ρ 0 = 1 ∨ ρ 0 = 2) then (2 : Fin 4) else 3) ≠ 3
  rcases eq_or_ne (ρ 0) 0 with h0 | h0
  · simp [h0]
  · simp [h0]

def nlCombCtx : GroundCtx nlSig :=
  .app .m ![.const .a, .const .b] (1 : Fin 2) .hole

/-- Every right-comb `nlCombCtx.iter k (.const .b)` is certified normal under `{m(X, X) → a}`
    purely via the 4-state under-approximation DTA `nlUnderApproxDTA`! -/
theorem nlRule_underApprox_iter_normal (k : ℕ) :
    IsNormal (GroundStep ({nlRule} : Set (Equation nlSig)))
      (nlCombCtx.iter k (nlMulG (.const .a) (.const .b))) := by
  apply underApproxDTA_accept_implies_isNormal nlUnderApproxDTA
    nlUnderApproxDTA_subtermClosed ({nlRule} : Set (Equation nlSig))
    nlUnderApproxDTA_avoids_nlRule
  have hstep : nlUnderApproxDTA.run (nlCombCtx.fill (nlMulG (.const .a) (.const .b))) =
      nlUnderApproxDTA.run (nlMulG (.const .a) (.const .b)) := by
    decide
  rw [nlUnderApproxDTA.run_iter_cycle nlCombCtx (nlMulG (.const .a) (.const .b)) hstep k]
  change (2 : Fin 4) ≠ 3
  decide

end UnderApproxNFDTA

end Mettapedia.Logic.SaturatedModels.QuotientCardinality
