module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.FiniteHOCompilation
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Order.Directed

/-!
# Outer `Ind(GSLT) → HO Transform` Lifting, Stage-Authority Sealing, and Stage Witness Factorisation

This module establishes three connected mathematical results for higher-order GSLT
compilation over directed systems of finite stages:

1. **Section 1 (`IndStageSystem`)**: Directed / filtered (`Ind`) systems of finite
   `FiniteHOTheory` stages over an arbitrary nonempty directed preorder `I`, their
   (potentially infinite) colimit theory `indColimit D`, rule and derivation monotonicity
   for `compileFiniteHO` (`compileFiniteHO_rules_mono`, `compileFiniteHO_mono`), finite-stage
   compactness (`ind_positive_compactness`), and exact outer lifting adequacy
   (`ind_compileFiniteHO_positive_adequate`), proving that pointwise finite-stage compilation
   suffices for the entire `Ind`-colimit without constructing an infinite compiled program.
2. **Section 2 (`IndNegationAuthority`)**: The exact non-monotonicity boundary of scoped
   negation (`absent`) across `Ind`-colimits (`ind_absent_breaks_colimit_monotonicity`),
   together with both predicate-cone sealing (`ConeSealedFrom`) and stratum-level sealing
   (`StratumSealedFrom`), exact lower-cone invariance (`coneSealed_exact_agreement`),
   sound and complete lifting of positive and negative verdicts across later stages and the
   colimit (`ind_cone_sealed_lifting`, `ind_stratified_sealed_lifting`), and the exact
   contrapositive witnessing failure of sealing from any refuted negative verdict
   (`unsealed_of_refuted_absent`).
3. **Section 3 (`StageWitnessQuotient`)**: The exact two-step quotient factorisation of
   occurrence-sensitive multiset stage firings through value-level proof trees to higher-order
   successor states (`two_step_factorisation`), governed by the label-preserving
   live-occurrence symmetry subgroup `LabelSym label ≤ Equiv.Perm O`, exact value-level
   equivalence characterization (`labelSymSetoid_iff`), orbit-stabilizer fiber cardinality
   (`fiber_card_eq_orbit_index`), and preservation across injective stage inclusions
   (`mapValidFiring_injective`, `mapProofTree_injective`, `fiberEquiv_mapValidFiring`).
4. **Section 4 (`Controls`)**: Kernel-verified positive and negative controls exercising an
   infinite `ℕ`-indexed chain of binder-bearing finite GSLT stages, sealed-cone lifting
   (both stratum-sealed and same-stratum cone-sealed), unsealed `absent` refutation, and the
   exact `12 → 6 → 3` multiset witness collapse with fiber size `2` verified via
   `fiber_card_eq_orbit_index`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.IndGSLTLifting

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Syntax.OrthogonalHOConfluence
open FiniteHOCompilation.MillerSpines
open FiniteHOCompilation.ChurchFrameFiniteHO

/-! ## Section 1: Directed Systems (`Ind`) of Finite GSLT Stages & Monotone Lifting -/

namespace IndStages

section PositiveFragment

variable {S : Signature} {Judg : Type}

/-- Syntactic positivity of a higher-order premise: no `.absent` sub-premise occurs
anywhere (including beneath arbitrary nested `freshWith` scopes). -/
def PremisePositive {M : List (MetaArity S)} :
    {Ξ : Ctx S} → HOPremise S Judg M Ξ → Prop
  | _, .eq _ _ _ => True
  | _, .step _ _ _ => True
  | _, .judg _ _ _ => True
  | _, .freshWith _ _ _ _ body => PremisePositive body
  | _, .absent _ _ _ => False

/-- A finite higher-order theory sits purely in the positive fragment (stratum `0`) when
every judgment has rank `0`, which forces all premises to be free of `absent`. -/
def IsPositiveTheory (T : FiniteHOTheory S Judg) : Prop :=
  T.rank = fun _ => 0

theorem premisePositive_of_stratified_zero {M : List (MetaArity S)} (rank : Judg → ℕ) :
    ∀ {Ξ : Ctx S} {p : HOPremise S Judg M Ξ},
      PremiseStratified rank 0 p → PremisePositive p
  | _, .eq _ _ _, _ => trivial
  | _, .step _ _ _, _ => trivial
  | _, .judg _ _ _, _ => trivial
  | _, .freshWith _ _ _ _ body, h => premisePositive_of_stratified_zero rank (p := body) h
  | _, .absent _ _ _, h => (Nat.not_lt_zero _ h).elim

theorem isPositiveTheory_all_premises_positive {T : FiniteHOTheory S Judg}
    (hPos : IsPositiveTheory T) :
    (∀ e ∈ T.equations, ∀ p ∈ e.premises, PremisePositive p) ∧
    (∀ r ∈ T.rewrites, ∀ p ∈ r.premises, PremisePositive p) ∧
    (∀ inf ∈ T.inferences, ∀ p ∈ inf.premises, PremisePositive p) := by
  refine ⟨fun e he p hp => premisePositive_of_stratified_zero T.rank (T.eqStratified e he p hp),
          fun r hr p hp => premisePositive_of_stratified_zero T.rank (T.rwStratified r hr p hp),
          fun inf hinf p hp => ?_⟩
  have hS := T.infStratified inf hinf p hp
  rw [hPos] at hS
  exact premisePositive_of_stratified_zero (fun _ => 0) hS

end PositiveFragment

section StageInclusions

variable {S : Signature} {Judg : Type}

/-- Monotone stage inclusion between two finite higher-order theories over a fixed signature
`(S, Judg)` and shared stratification ranking: every equation, rewrite, and inference rule
of `T₁` is retained in `T₂`. -/
structure StageIncludes (T₁ T₂ : FiniteHOTheory S Judg) : Prop where
  rank_eq : T₁.rank = T₂.rank
  eq_sub : ∀ e ∈ T₁.equations, e ∈ T₂.equations
  rw_sub : ∀ r ∈ T₁.rewrites, r ∈ T₂.rewrites
  inf_sub : ∀ inf ∈ T₁.inferences, inf ∈ T₂.inferences

theorem StageIncludes.refl (T : FiniteHOTheory S Judg) : StageIncludes T T where
  rank_eq := rfl
  eq_sub := fun _ h => h
  rw_sub := fun _ h => h
  inf_sub := fun _ h => h

theorem StageIncludes.trans {T₁ T₂ T₃ : FiniteHOTheory S Judg}
    (h₁₂ : StageIncludes T₁ T₂) (h₂₃ : StageIncludes T₂ T₃) : StageIncludes T₁ T₃ where
  rank_eq := h₁₂.rank_eq.trans h₂₃.rank_eq
  eq_sub := fun e he => h₂₃.eq_sub e (h₁₂.eq_sub e he)
  rw_sub := fun r hr => h₂₃.rw_sub r (h₁₂.rw_sub r hr)
  inf_sub := fun inf hinf => h₂₃.inf_sub inf (h₁₂.inf_sub inf hinf)

/-- A directed (`Ind`) diagram of finite higher-order GSLT stages over a nonempty directed
preorder `I`. Every individual stage `stage i` is strictly finite, while the directed union
`indColimit D` may contain infinitely many equations, rewrites, and inferences. -/
structure IndStageSystem (I : Type) [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (S : Signature) (Judg : Type) where
  rank : Judg → ℕ
  stage : I → FiniteHOTheory S Judg
  stage_rank : ∀ i : I, (stage i).rank = rank
  mono : ∀ {i j : I}, i ≤ j → StageIncludes (stage i) (stage j)

/-- A possibly infinite colimit higher-order theory whose rule collections are sets rather
than finite lists. -/
structure ColimitHOTheory (S : Signature) (Judg : Type) where
  rank : Judg → ℕ
  equations : Set (HOEquation S Judg)
  rewrites : Set (HORewriteRule S Judg)
  inferences : Set (HOInferenceRule S Judg)
  eqStratified : ∀ e ∈ equations, ∀ p ∈ e.premises, PremiseStratified rank 0 p
  rwStratified : ∀ r ∈ rewrites, ∀ p ∈ r.premises, PremiseStratified rank 0 p
  infStratified : ∀ inf ∈ inferences, ∀ p ∈ inf.premises, PremiseStratified rank (rank inf.head) p

/-- The `Ind`-colimit theory of a directed stage system `D`: the directed union of all
finite stages' equations, rewrites, and inferences. -/
def indColimit {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) : ColimitHOTheory S Judg where
  rank := D.rank
  equations := { e | ∃ i : I, e ∈ (D.stage i).equations }
  rewrites := { r | ∃ i : I, r ∈ (D.stage i).rewrites }
  inferences := { inf | ∃ i : I, inf ∈ (D.stage i).inferences }
  eqStratified := by
    rintro e ⟨i, he⟩ p hp
    have hS := (D.stage i).eqStratified e he p hp
    rwa [D.stage_rank i] at hS
  rwStratified := by
    rintro r ⟨i, hr⟩ p hp
    have hS := (D.stage i).rwStratified r hr p hp
    rwa [D.stage_rank i] at hS
  infStratified := by
    rintro inf ⟨i, hinf⟩ p hp
    have hS := (D.stage i).infStratified inf hinf p hp
    rwa [D.stage_rank i] at hS

/-- One-step derivation operator for a (possibly infinite) `ColimitHOTheory`, mirroring
`TheoryStep` identically with set membership in place of list membership. -/
inductive ColimitTheoryStep (C : ColimitHOTheory S Judg) (k : ℕ)
    (prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (D : ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop) :
    ∀ {Γ : Ctx S}, TheoryHyps S Judg Γ → TheoryGoal S Judg Γ → Prop where
  | hypStart {Γ : Ctx S} {j : Judg} {s : S.Srt} {t : Term S Γ s} {H : TheoryHyps S Judg Γ} :
      D H (.hypLookup j s t) →
      ColimitTheoryStep C k prevD D H (.judg j s t)
  | hypHit {Γ : Ctx S} {j : Judg} {s : S.Srt} {t : Term S Γ s} {H : TheoryHyps S Judg Γ} :
      ColimitTheoryStep C k prevD D (⟨j, s, t⟩ :: H) (.hypLookup j s t)
  | hypSkip {Γ : Ctx S} {h : Σ _ : Judg, Σ s : S.Srt, Term S Γ s}
      {H : TheoryHyps S Judg Γ} {j : Judg} {s : S.Srt} {t : Term S Γ s} :
      D H (.hypLookup j s t) →
      ColimitTheoryStep C k prevD D (h :: H) (.hypLookup j s t)
  | eqRefl {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} (t : Term S Γ s) :
      ColimitTheoryStep C k prevD D H (.eq s t t)
  | eqTrans {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} {t₁ t₂ t₃ : Term S Γ s} :
      D H (.eqStep s t₁ t₂) → D H (.eq s t₂ t₃) →
      ColimitTheoryStep C k prevD D H (.eq s t₁ t₃)
  | stepMod {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} {t₁ u₁ u₂ t₂ : Term S Γ s} :
      D H (.eq s t₁ u₁) → D H (.rwStep s u₁ u₂) → D H (.eq s u₂ t₂) →
      ColimitTheoryStep C k prevD D H (.step s t₁ t₂)
  | congEq {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} (o : S.Op s)
      (idx : Fin (S.arity o).length) {args args' : Args S (S.arity o) Γ} :
      ArgsStepAt (fun bs r u u' => D (weakenHyps bs H) (.eqStep r u u'))
        (S.arity o) idx args args' →
      ColimitTheoryStep C k prevD D H (.eqStep s (.op o args) (.op o args'))
  | congRw {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} (o : S.Op s)
      (idx : Fin (S.arity o).length) {args args' : Args S (S.arity o) Γ} :
      ArgsStepAt (fun bs r u u' => D (weakenHyps bs H) (.rwStep r u u'))
        (S.arity o) idx args args' →
      ColimitTheoryStep C k prevD D H (.rwStep s (.op o args) (.op o args'))
  | eqFwd {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {e : HOEquation S Judg}
      (he : e ∈ C.equations) (body : ContextualAssignment S e.metas Γ) :
      (∀ p ∈ e.premises, PremiseEval D body (Ξ := []) H p) →
      ColimitTheoryStep C k prevD D H (.eqStep e.sort (instClosed body e.lhs) (instClosed body e.rhs))
  | eqRev {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {e : HOEquation S Judg}
      (he : e ∈ C.equations) (body : ContextualAssignment S e.metas Γ) :
      (∀ p ∈ e.premises, PremiseEval D body (Ξ := []) H p) →
      ColimitTheoryStep C k prevD D H (.eqStep e.sort (instClosed body e.rhs) (instClosed body e.lhs))
  | rwRule {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {r : HORewriteRule S Judg}
      (hr : r ∈ C.rewrites) (body : ContextualAssignment S r.metas Γ) :
      (∀ p ∈ r.premises, PremiseEval D body (Ξ := []) H p) →
      ColimitTheoryStep C k prevD D H (.rwStep r.sort (instClosed body r.lhs) (instClosed body r.rhs))
  | infRule {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {inf : HOInferenceRule S Judg}
      (hinf : inf ∈ C.inferences) (hRank : C.rank inf.head ≤ k)
      (body : ContextualAssignment S inf.metas Γ) :
      (∀ p ∈ inf.premises, PremiseEval D body (Ξ := []) H p) →
      ColimitTheoryStep C k prevD D H (.judg inf.head inf.sort (instClosed body inf.lhs))
  | absentRule {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {j : Judg} {s : S.Srt} {t : Term S Γ s}
      {D0 : ∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop} :
      prevD = some D0 → C.rank j < k → ¬ D0 Γ H (.judg j s t) →
      ColimitTheoryStep C k prevD D H (.absent j s t)

/-- Height-indexed single-stratum derivations in a `ColimitHOTheory`. -/
def ColimitTheoryDerivesAtN (C : ColimitHOTheory S Judg) (k : ℕ)
    (prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop)) :
    ℕ → ∀ {Γ : Ctx S}, TheoryHyps S Judg Γ → TheoryGoal S Judg Γ → Prop
  | 0, _, _, _ => False
  | n + 1, _, H, g => ColimitTheoryStep C k prevD (ColimitTheoryDerivesAtN C k prevD n) H g

/-- Least fixed point of `ColimitTheoryStep C k prevD`. -/
def ColimitTheoryDerivesAt (C : ColimitHOTheory S Judg) (k : ℕ)
    (prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ) : Prop :=
  ∃ n : ℕ, ColimitTheoryDerivesAtN C k prevD n H g

/-- Stratified semantics of a `ColimitHOTheory` at stratum `k : ℕ` and arbitrary ambient
binder depth `Γ.length`. -/
def ColimitTheoryDerives (C : ColimitHOTheory S Judg) :
    ℕ → ∀ {Γ : Ctx S}, TheoryHyps S Judg Γ → TheoryGoal S Judg Γ → Prop
  | 0 => ColimitTheoryDerivesAt C 0 none
  | k + 1 => ColimitTheoryDerivesAt C (k + 1)
      (some (fun Δ H g => ColimitTheoryDerives C k (Γ := Δ) H g))

/-- Stratified derivability in the `Ind`-colimit of a directed stage system `D`. -/
abbrev IndColimitDerives {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) (k : ℕ) {Γ : Ctx S}
    (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ) : Prop :=
  ColimitTheoryDerives (indColimit D) k H g

/-- Positive (stratum-`0`) derivability in the `Ind`-colimit of a directed stage system `D`. -/
abbrev IndColimitPosDerives {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) {Γ : Ctx S}
    (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ) : Prop :=
  IndColimitDerives D 0 H g

end StageInclusions

/-! ### Compiled Program Monotonicity (`compileFiniteHO_rules_mono`, `compileFiniteHO_mono`) -/

section CompiledMonotonicity

variable {S : Signature} [DecidableEq S.Srt] {Judg : Type}

omit [DecidableEq S.Srt] in
/-- **Rule-List Monotonicity (`compileFiniteHO_rules_mono`)**:
If `StageIncludes T₁ T₂`, every compiled rule of `compileFiniteHO T₁` belongs to
`compileFiniteHO T₂`. -/
theorem compileFiniteHO_rules_mono [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    {T₁ T₂ : FiniteHOTheory S Judg} (hInc : StageIncludes T₁ T₂) :
    ∀ r ∈ (compileFiniteHO T₁).rules, r ∈ (compileFiniteHO T₂).rules := by
  intro r hr
  simp only [compileFiniteHO, List.mem_append, List.mem_flatMap, List.mem_map] at hr ⊢
  rcases hr with ((((hCore | hAbs) | hCong) | hEq) | hRw) | hInf
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hCore))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hAbs))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hCong)))
  · rcases hEq with ⟨e, he, hmem⟩
    exact Or.inl (Or.inl (Or.inr ⟨e, hInc.eq_sub e he, hmem⟩))
  · rcases hRw with ⟨rw, hrw, rfl⟩
    exact Or.inl (Or.inr ⟨rw, hInc.rw_sub rw hrw, rfl⟩)
  · rcases hInf with ⟨inf, hinf, rfl⟩
    exact Or.inr ⟨inf, hInc.inf_sub inf hinf, by rw [hInc.rank_eq]⟩

private theorem envArgsStepAt_mono
    {R₁ R₂ : ∀ (_bs : Ctx S) (r : S.Srt), EnvTerm S r → EnvTerm S r → Prop}
    (hImp : ∀ bs r u u', R₁ bs r u u' → R₂ bs r u u') :
    ∀ {as : List (List S.Srt × S.Srt)} {idx : Fin as.length}
      {a b : Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) [none]},
      EnvArgsStepAt R₁ as idx a b → EnvArgsStepAt R₂ as idx a b
  | _, _, _, _, .zero tl hMid hEq => .zero tl (hImp _ _ _ _ hMid) hEq
  | _, _, _, _, .succ hd hTl => .succ hd (envArgsStepAt_mono hImp hTl)

omit [DecidableEq S.Srt] in
private theorem envPremiseEval_mono {P₁ P₂ : FiniteHOProgram S Judg}
    (hRules : ∀ r ∈ P₁.rules, r ∈ P₂.rules)
    {D₁ D₂ : EnvHyps S Judg → EnvGoal S Judg → Prop}
    (hImp : ∀ H g, D₁ H g → D₂ H g)
    {M : List (MetaArity S)} (σ : EnvAssign S M) :
    ∀ {Ξ : Ctx S} (H : EnvHyps S Judg) (p : HOPremise S Judg M Ξ),
      EnvPremiseEval P₁ D₁ σ H p → EnvPremiseEval P₂ D₂ σ H p
  | _, H, .eq _ _ _, h => hImp H _ h
  | _, H, .step _ _ _, h => hImp H _ h
  | _, H, .judg _ _ _, h => hImp H _ h
  | _, H, .absent _ _ _, h => hImp H _ h
  | _, _H, .freshWith _ _ _ _ pBody, h =>
      ⟨hRules _ h.1, hRules _ h.2.1,
       envPremiseEval_mono hRules hImp σ _ pBody h.2.2⟩

/-- Direct height-preserving monotonicity of stratum-`0` (positive) compiled program execution
under any rule-set inclusion `P₁.rules ⊆ P₂.rules`. -/
theorem fhoProgramDerivesAtN_zero_mono {P₁ P₂ : FiniteHOProgram S Judg}
    (hRules : ∀ r ∈ P₁.rules, r ∈ P₂.rules) (rank : Judg → ℕ) :
    ∀ {n : ℕ} {H : EnvHyps S Judg} {g : EnvGoal S Judg},
      FHOProgramDerivesAtN P₁ 0 rank none n H g →
      FHOProgramDerivesAtN P₂ 0 rank none n H g
  | 0, _, _, h => False.elim h
  | n + 1, _, _, h => by
      have ih : ∀ H' g', FHOProgramDerivesAtN P₁ 0 rank none n H' g' →
          FHOProgramDerivesAtN P₂ 0 rank none n H' g' :=
        fun _ _ h' => fhoProgramDerivesAtN_zero_mono hRules rank h'
      cases h with
      | hypStart hR h1 => exact .hypStart (hRules _ hR) (ih _ _ h1)
      | hypHit hR => exact .hypHit (hRules _ hR)
      | hypSkip hR h1 => exact .hypSkip (hRules _ hR) (ih _ _ h1)
      | exchangeStay u hR => exact .exchangeStay u (hRules _ hR)
      | exchangeStep hR h1 h2 => exact .exchangeStep (hRules _ hR) (ih _ _ h1) (ih _ _ h2)
      | stepMod hR h1 h2 h3 => exact .stepMod (hRules _ hR) (ih _ _ h1) (ih _ _ h2) (ih _ _ h3)
      | congEq o idx hEnt hExt hA =>
          exact .congEq o idx (hRules _ hEnt) (hRules _ hExt)
            (envArgsStepAt_mono (fun _ _ _ _ h1 => ih _ _ h1) hA)
      | congRw o idx hEnt hExt hA =>
          exact .congRw o idx (hRules _ hEnt) (hRules _ hExt)
            (envArgsStepAt_mono (fun _ _ _ _ h1 => ih _ _ h1) hA)
      | eqFwd hR σ hP =>
          exact .eqFwd (hRules _ hR) σ (fun p hp => envPremiseEval_mono hRules ih σ _ p (hP p hp))
      | eqRev hR σ hP =>
          exact .eqRev (hRules _ hR) σ (fun p hp => envPremiseEval_mono hRules ih σ _ p (hP p hp))
      | rwRule hR σ hP =>
          exact .rwRule (hRules _ hR) σ (fun p hp => envPremiseEval_mono hRules ih σ _ p (hP p hp))
      | infRule hR hRk σ hP =>
          exact .infRule (hRules _ hR) hRk σ (fun p hp => envPremiseEval_mono hRules ih σ _ p (hP p hp))
      | absentH _ hPEq _ _ => cases hPEq

theorem fhoProgramDerives_zero_mono {P₁ P₂ : FiniteHOProgram S Judg}
    (hRules : ∀ r ∈ P₁.rules, r ∈ P₂.rules) (rank : Judg → ℕ)
    {H : EnvHyps S Judg} {g : EnvGoal S Judg}
    (h : FHOProgramDerives P₁ rank 0 H g) :
    FHOProgramDerives P₂ rank 0 H g := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fhoProgramDerivesAtN_zero_mono hRules rank hn⟩

/-- **Compiled Program Monotonicity (`compileFiniteHO_mono`)**:
On the positive (stratum-`0`) fragment, stage inclusion `StageIncludes T₁ T₂` lifts to
exact monotonicity of compiled closed-context `FHOProgramDerives` execution! -/
theorem compileFiniteHO_mono [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    {T₁ T₂ : FiniteHOTheory S Judg} (hInc : StageIncludes T₁ T₂)
    {H : EnvHyps S Judg} {g : EnvGoal S Judg}
    (h : FHOProgramDerives (compileFiniteHO T₁) T₁.rank 0 H g) :
    FHOProgramDerives (compileFiniteHO T₂) T₂.rank 0 H g := by
  rw [← hInc.rank_eq]
  exact fhoProgramDerives_zero_mono (compileFiniteHO_rules_mono hInc) T₁.rank h

end CompiledMonotonicity

/-! ### General Stage Monotonicity & Finite-Stage Compactness Engine -/

section MonotonicityAndCompactness

variable {S : Signature} {Judg : Type}

/-- Predicate constraining only `.absent` goals to query judgments in `A`. -/
def GoalAbsentIn (A : Judg → Prop) {Γ : Ctx S} : TheoryGoal S Judg Γ → Prop
  | .absent j _ _ => A j
  | _ => True

/-- Predicate constraining every `.absent` sub-premise to query judgments in `A`. -/
def PremiseAbsentIn (A : Judg → Prop) {M : List (MetaArity S)} :
    {Ξ : Ctx S} → HOPremise S Judg M Ξ → Prop
  | _, .eq _ _ _ => True
  | _, .step _ _ _ => True
  | _, .judg _ _ _ => True
  | _, .freshWith _ _ _ _ body => PremiseAbsentIn A body
  | _, .absent j _ _ => A j

theorem premiseAbsentIn_true {M : List (MetaArity S)} :
    ∀ {Ξ : Ctx S} (p : HOPremise S Judg M Ξ), PremiseAbsentIn (fun _ => True) p
  | _, .eq _ _ _ => trivial
  | _, .step _ _ _ => trivial
  | _, .judg _ _ _ => trivial
  | _, .absent _ _ _ => trivial
  | _, .freshWith _ _ _ _ body => premiseAbsentIn_true body

theorem goalAbsentIn_true {Γ : Ctx S} (g : TheoryGoal S Judg Γ) :
    GoalAbsentIn (fun _ => True) g := by
  cases g <;> trivial

theorem argsStepAt_imp {Γ : Ctx S}
    {R₁ R₂ : ∀ (bs : Ctx S) (r : S.Srt), Term S (bs ++ Γ) r → Term S (bs ++ Γ) r → Prop} :
    ∀ {as : List (List S.Srt × S.Srt)} {idx : Fin as.length} {a b : Args S as Γ},
      ArgsStepAt R₁ as idx a b →
      (∀ bs r u u', R₁ bs r u u' → R₂ bs r u u') →
      ArgsStepAt R₂ as idx a b
  | _, _, _, _, .zero tl h, hImp => .zero tl (hImp _ _ _ _ h)
  | _, _, _, _, .succ hd h, hImp => .succ hd (argsStepAt_imp h hImp)

theorem premiseEval_imp_absentIn {A : Judg → Prop} {M : List (MetaArity S)}
    {D₁ D₂ : ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop}
    (hImp : ∀ {Δ : Ctx S} (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ),
      GoalAbsentIn A g → D₁ H g → D₂ H g)
    {Γ : Ctx S} (body : ContextualAssignment S M Γ) :
    ∀ {Ξ : Ctx S} (H : TheoryHyps S Judg (Ξ ++ Γ)) (p : HOPremise S Judg M Ξ),
      PremiseAbsentIn A p → PremiseEval D₁ body H p → PremiseEval D₂ body H p
  | _, H, .eq _ _ _, _, h => hImp H _ trivial h
  | _, H, .step _ _ _, _, h => hImp H _ trivial h
  | _, H, .judg _ _ _, _, h => hImp H _ trivial h
  | _, H, .absent _ _ _, hA, h => hImp H _ hA h
  | _, H, .freshWith b jh sh hyp pBody, hA, h =>
      premiseEval_imp_absentIn hImp body (⟨jh, sh, instAt body hyp⟩ :: weakenHyps [b] H) pBody hA h

/-- General monotonicity of `TheoryDerivesAtN` under stage inclusion `StageIncludes T₁ T₂`
and anti-monotonicity of the lower-stratum oracle `prevD` on the queried `absent` set `A`. -/
theorem theoryDerivesAtN_mono_stage_antiPrev {T₁ T₂ : FiniteHOTheory S Judg}
    (hInc : StageIncludes T₁ T₂) (k : ℕ) (A : Judg → Prop)
    (prev₁ prev₂ : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (hPrev : match prev₁, prev₂ with
      | none, none => True
      | some D₁, some D₂ => ∀ (Δ : Ctx S) (H : TheoryHyps S Judg Δ) (q : Judg) (s : S.Srt)
          (t : Term S Δ s), A q → D₂ Δ H (.judg q s t) → D₁ Δ H (.judg q s t)
      | _, _ => False)
    (hEqA : ∀ e ∈ T₁.equations, ∀ p ∈ e.premises, PremiseAbsentIn A p)
    (hRwA : ∀ r ∈ T₁.rewrites, ∀ p ∈ r.premises, PremiseAbsentIn A p)
    (hInfA : ∀ inf ∈ T₁.inferences, T₁.rank inf.head ≤ k → ∀ p ∈ inf.premises, PremiseAbsentIn A p) :
    ∀ {n : ℕ} {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ},
      GoalAbsentIn A g →
      TheoryDerivesAtN T₁ k prev₁ n H g →
      TheoryDerivesAtN T₂ k prev₂ n H g
  | 0, _, _, _, _, h => False.elim h
  | n + 1, _, _, _, hG, h => by
      have ih : ∀ {Δ : Ctx S} {H' : TheoryHyps S Judg Δ} {g' : TheoryGoal S Judg Δ},
          TheoryDerivesAtN T₁ k prev₁ n H' g' →
          GoalAbsentIn A g' →
          TheoryDerivesAtN T₂ k prev₂ n H' g' :=
        fun h' hG' =>
          theoryDerivesAtN_mono_stage_antiPrev hInc k A prev₁ prev₂ hPrev hEqA hRwA hInfA hG' h'
      cases h with
      | hypStart h1 => exact .hypStart (ih h1 trivial)
      | hypHit => exact .hypHit
      | hypSkip h1 => exact .hypSkip (ih h1 trivial)
      | eqRefl t => exact .eqRefl t
      | eqTrans h1 h2 => exact .eqTrans (ih h1 trivial) (ih h2 trivial)
      | stepMod h1 h2 h3 => exact .stepMod (ih h1 trivial) (ih h2 trivial) (ih h3 trivial)
      | congEq o idx hA =>
          exact .congEq o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ih h1 trivial))
      | congRw o idx hA =>
          exact .congRw o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ih h1 trivial))
      | eqFwd he body hP =>
          exact .eqFwd (hInc.eq_sub _ he) body
            (fun p hp => premiseEval_imp_absentIn (fun _ _ hG' h1 => ih h1 hG') body _ p (hEqA _ he p hp) (hP p hp))
      | eqRev he body hP =>
          exact .eqRev (hInc.eq_sub _ he) body
            (fun p hp => premiseEval_imp_absentIn (fun _ _ hG' h1 => ih h1 hG') body _ p (hEqA _ he p hp) (hP p hp))
      | rwRule hr body hP =>
          exact .rwRule (hInc.rw_sub _ hr) body
            (fun p hp => premiseEval_imp_absentIn (fun _ _ hG' h1 => ih h1 hG') body _ p (hRwA _ hr p hp) (hP p hp))
      | infRule hinf hRk body hP =>
          exact .infRule (hInc.inf_sub _ hinf) (by rw [← hInc.rank_eq]; exact hRk) body
            (fun p hp => premiseEval_imp_absentIn (fun _ _ hG' h1 => ih h1 hG') body _ p (hInfA _ hinf hRk p hp) (hP p hp))
      | absentRule hP1 hRk hNot =>
          cases prev₂ with
          | none => rw [hP1] at hPrev; exact False.elim hPrev
          | some D₂ =>
              rw [hP1] at hPrev
              exact .absentRule rfl (by rw [← hInc.rank_eq]; exact hRk)
                (fun h2 => hNot (hPrev _ _ _ _ _ hG h2))

/-- Embedding of a single finite stage into `indColimit D` under anti-monotonicity of the
lower-stratum oracle on `A`. -/
theorem stage_to_colimitAtN_antiPrev {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) (i : I) (k : ℕ) (A : Judg → Prop)
    (prevStg prevCol : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (hPrev : match prevStg, prevCol with
      | none, none => True
      | some DS, some DC => ∀ (Δ : Ctx S) (H : TheoryHyps S Judg Δ) (q : Judg) (s : S.Srt)
          (t : Term S Δ s), A q → DC Δ H (.judg q s t) → DS Δ H (.judg q s t)
      | _, _ => False)
    (hEqA : ∀ e ∈ (D.stage i).equations, ∀ p ∈ e.premises, PremiseAbsentIn A p)
    (hRwA : ∀ r ∈ (D.stage i).rewrites, ∀ p ∈ r.premises, PremiseAbsentIn A p)
    (hInfA : ∀ inf ∈ (D.stage i).inferences, D.rank inf.head ≤ k → ∀ p ∈ inf.premises, PremiseAbsentIn A p) :
    ∀ {n : ℕ} {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ},
      GoalAbsentIn A g →
      TheoryDerivesAtN (D.stage i) k prevStg n H g →
      ColimitTheoryDerivesAtN (indColimit D) k prevCol n H g
  | 0, _, _, _, _, h => False.elim h
  | n + 1, _, _, _, hG, h => by
      have ih : ∀ {Δ : Ctx S} {H' : TheoryHyps S Judg Δ} {g' : TheoryGoal S Judg Δ},
          TheoryDerivesAtN (D.stage i) k prevStg n H' g' →
          GoalAbsentIn A g' →
          ColimitTheoryDerivesAtN (indColimit D) k prevCol n H' g' :=
        fun h' hG' =>
          stage_to_colimitAtN_antiPrev D i k A prevStg prevCol hPrev hEqA hRwA hInfA hG' h'
      cases h with
      | hypStart h1 => exact .hypStart (ih h1 trivial)
      | hypHit => exact .hypHit
      | hypSkip h1 => exact .hypSkip (ih h1 trivial)
      | eqRefl t => exact .eqRefl t
      | eqTrans h1 h2 => exact .eqTrans (ih h1 trivial) (ih h2 trivial)
      | stepMod h1 h2 h3 => exact .stepMod (ih h1 trivial) (ih h2 trivial) (ih h3 trivial)
      | congEq o idx hA =>
          exact .congEq o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ih h1 trivial))
      | congRw o idx hA =>
          exact .congRw o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ih h1 trivial))
      | eqFwd he body hP =>
          exact ColimitTheoryStep.eqFwd (C := indColimit D) ⟨i, he⟩ body
            (fun p hp => premiseEval_imp_absentIn (fun _ _ hG' h1 => ih h1 hG') body _ p (hEqA _ he p hp) (hP p hp))
      | eqRev he body hP =>
          exact ColimitTheoryStep.eqRev (C := indColimit D) ⟨i, he⟩ body
            (fun p hp => premiseEval_imp_absentIn (fun _ _ hG' h1 => ih h1 hG') body _ p (hEqA _ he p hp) (hP p hp))
      | rwRule hr body hP =>
          exact ColimitTheoryStep.rwRule (C := indColimit D) ⟨i, hr⟩ body
            (fun p hp => premiseEval_imp_absentIn (fun _ _ hG' h1 => ih h1 hG') body _ p (hRwA _ hr p hp) (hP p hp))
      | infRule hinf hRk body hP =>
          rename_i inf
          have hRk' : D.rank inf.head ≤ k := by rwa [D.stage_rank i] at hRk
          exact ColimitTheoryStep.infRule (C := indColimit D) ⟨i, hinf⟩ hRk' body
            (fun p hp => premiseEval_imp_absentIn (fun _ _ hG' h1 => ih h1 hG') body _ p (hInfA _ hinf hRk' p hp) (hP p hp))
      | absentRule hP1 hRk hNot =>
          rename_i j _ _ _
          cases prevCol with
          | none => rw [hP1] at hPrev; exact False.elim hPrev
          | some DC =>
              rw [hP1] at hPrev
              have hRk' : D.rank j < k := by rwa [D.stage_rank i] at hRk
              exact .absentRule rfl hRk' (fun hC => hNot (hPrev _ _ _ _ _ hG hC))

/-- Helper: lift a single premise evaluation witnessing a stage `j ≥ i₀` out of `PremiseEval`. -/
private theorem premiseEval_exists_stage {I : Type} [Preorder I]
    {A : Judg → Prop} {M : List (MetaArity S)}
    {DS : I → ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop}
    {i₀ : I} {Γ : Ctx S} (body : ContextualAssignment S M Γ) :
    ∀ {Ξ : Ctx S} (H : TheoryHyps S Judg (Ξ ++ Γ)) (p : HOPremise S Judg M Ξ),
      PremiseAbsentIn A p →
      PremiseEval (fun H' g' => GoalAbsentIn A g' → ∃ j : I, i₀ ≤ j ∧ DS j H' g') body H p →
      ∃ j : I, i₀ ≤ j ∧ PremiseEval (DS j) body H p
  | _, _, .eq _ _ _, _, h => h trivial
  | _, _, .step _ _ _, _, h => h trivial
  | _, _, .judg _ _ _, _, h => h trivial
  | _, _, .absent _ _ _, hA, h => h hA
  | _, H, .freshWith b jh sh hyp pBody, hA, h =>
      premiseEval_exists_stage body (⟨jh, sh, instAt body hyp⟩ :: weakenHyps [b] H) pBody hA h

/-- Helper: combine finitely many stage witnesses across a finite premise list `ps` using
directedness of `I`. -/
private theorem list_premiseEval_uniform_stage {I : Type} [Preorder I] [IsDirected I (· ≤ ·)]
    {A : Judg → Prop} {M : List (MetaArity S)}
    {DS : I → ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop}
    {i₀ : I}
    (hMono : ∀ {j₁ j₂ : I}, i₀ ≤ j₁ → j₁ ≤ j₂ →
      ∀ {Δ : Ctx S} (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ),
        GoalAbsentIn A g → DS j₁ H g → DS j₂ H g)
    {Γ : Ctx S} (body : ContextualAssignment S M Γ) (H : TheoryHyps S Judg Γ) :
    ∀ (ps : List (HOPremise S Judg M [])),
      (∀ p ∈ ps, PremiseAbsentIn A p) →
      (∀ p ∈ ps, PremiseEval (fun H' g' => GoalAbsentIn A g' → ∃ j : I, i₀ ≤ j ∧ DS j H' g')
        body (Ξ := []) H p) →
      ∃ j : I, i₀ ≤ j ∧ ∀ p ∈ ps, PremiseEval (DS j) body (Ξ := []) H p
  | [], _, _ => ⟨i₀, le_refl i₀, fun _ h => nomatch h⟩
  | p :: rest, hA, hAll => by
      obtain ⟨j₁, hj₁, hp₁⟩ := premiseEval_exists_stage body (Ξ := []) H p
        (hA p List.mem_cons_self) (hAll p List.mem_cons_self)
      obtain ⟨j₂, hj₂, hRest⟩ := list_premiseEval_uniform_stage hMono body H rest
        (fun q hq => hA q (List.mem_cons_of_mem p hq))
        (fun q hq => hAll q (List.mem_cons_of_mem p hq))
      obtain ⟨j, h₁j, h₂j⟩ := IsDirected.directed (r := (· ≤ ·)) j₁ j₂
      refine ⟨j, le_trans hj₁ h₁j, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hIn
      · exact premiseEval_imp_absentIn (fun _ _ hG h => hMono hj₁ h₁j _ _ hG h)
          body (Ξ := []) H q (hA q List.mem_cons_self) hp₁
      · exact premiseEval_imp_absentIn (fun _ _ hG h => hMono hj₂ h₂j _ _ hG h)
          body (Ξ := []) H q (hA q (List.mem_cons_of_mem p hIn)) (hRest q hIn)

/-- Helper: lift an `ArgsStepAt` witnessing a stage `j ≥ i₀` out of the single changed
argument slot. -/
private theorem argsStepAt_exists_stage {I : Type} [Preorder I] {Γ : Ctx S}
    {i₀ : I} {R : I → ∀ (bs : Ctx S) (r : S.Srt), Term S (bs ++ Γ) r → Term S (bs ++ Γ) r → Prop} :
    ∀ {as : List (List S.Srt × S.Srt)} {idx : Fin as.length} {a b : Args S as Γ},
      ArgsStepAt (fun bs r u u' => ∃ j : I, i₀ ≤ j ∧ R j bs r u u') as idx a b →
      ∃ j : I, i₀ ≤ j ∧ ArgsStepAt (R j) as idx a b
  | _, _, _, _, .zero tl ⟨j, hj, h1⟩ => ⟨j, hj, .zero tl h1⟩
  | _, _, _, _, .succ hd hTl => by
      obtain ⟨j, hj, h2⟩ := argsStepAt_exists_stage hTl
      exact ⟨j, hj, .succ hd h2⟩

/-- **General Finite-Stage Compactness Above a Threshold `i₀` (`ind_compactness_above`)**:
Whenever the lower-stratum oracle `prevCol` agrees with `prevStg j` on all queried `absent`
predicates `A` for every `j ≥ i₀`, every height-`n` colimit derivation of a goal `g` with
`GoalAbsentIn A g` already occurs at some SINGLE finite stage `j ≥ i₀`. -/
theorem ind_compactness_above {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) (i₀ : I) (k : ℕ) (A : Judg → Prop)
    (prevCol : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (prevStg : I → Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (hPrevMatch : ∀ j : I, i₀ ≤ j →
      match prevCol, prevStg j with
      | none, none => True
      | some DC, some DJ => ∀ (Δ : Ctx S) (H : TheoryHyps S Judg Δ) (q : Judg) (s : S.Srt)
          (t : Term S Δ s), A q → (DC Δ H (.judg q s t) ↔ DJ Δ H (.judg q s t))
      | _, _ => False)
    (hEqA : ∀ e ∈ (indColimit D).equations, ∀ p ∈ e.premises, PremiseAbsentIn A p)
    (hRwA : ∀ r ∈ (indColimit D).rewrites, ∀ p ∈ r.premises, PremiseAbsentIn A p)
    (hInfA : ∀ inf ∈ (indColimit D).inferences, D.rank inf.head ≤ k → ∀ p ∈ inf.premises, PremiseAbsentIn A p) :
    ∀ {n : ℕ} {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ},
      GoalAbsentIn A g →
      ColimitTheoryDerivesAtN (indColimit D) k prevCol n H g →
      ∃ j : I, i₀ ≤ j ∧ TheoryDerivesAtN (D.stage j) k (prevStg j) n H g := by
  have hStageMono : ∀ {j₁ j₂ : I}, i₀ ≤ j₁ → j₁ ≤ j₂ →
      ∀ {m : ℕ} {Δ : Ctx S} (H' : TheoryHyps S Judg Δ) (g' : TheoryGoal S Judg Δ),
        GoalAbsentIn A g' →
        TheoryDerivesAtN (D.stage j₁) k (prevStg j₁) m H' g' →
        TheoryDerivesAtN (D.stage j₂) k (prevStg j₂) m H' g' := by
    intro j₁ j₂ hj₁ h₁₂ m Δ H' g' hG' h1
    have hj₂ : i₀ ≤ j₂ := le_trans hj₁ h₁₂
    have hPM₁ := hPrevMatch j₁ hj₁
    have hPM₂ := hPrevMatch j₂ hj₂
    refine theoryDerivesAtN_mono_stage_antiPrev (D.mono h₁₂) k A (prevStg j₁) (prevStg j₂) ?_
      (fun e he p hp => hEqA e ⟨j₁, he⟩ p hp)
      (fun r hr p hp => hRwA r ⟨j₁, hr⟩ p hp)
      (fun inf hinf hRk p hp => hInfA inf ⟨j₁, hinf⟩ (by rwa [D.stage_rank j₁] at hRk) p hp)
      hG' h1
    cases prevCol with
    | none =>
        cases hS1 : prevStg j₁ <;> cases hS2 : prevStg j₂
        · trivial
        · rw [hS2] at hPM₂; exact False.elim hPM₂
        · rw [hS1] at hPM₁; exact False.elim hPM₁
        · rw [hS1] at hPM₁; exact False.elim hPM₁
    | some DC =>
        cases hS1 : prevStg j₁ <;> cases hS2 : prevStg j₂
        · rw [hS1] at hPM₁; exact False.elim hPM₁
        · rw [hS1] at hPM₁; exact False.elim hPM₁
        · rw [hS2] at hPM₂; exact False.elim hPM₂
        · rw [hS1] at hPM₁; rw [hS2] at hPM₂
          intro Δ₀ H₀ q s t hAq h2
          exact (hPM₁ Δ₀ H₀ q s t hAq).mp ((hPM₂ Δ₀ H₀ q s t hAq).mpr h2)
  intro n
  induction n with
  | zero => intro _ _ _ _ h; exact False.elim h
  | succ m ih =>
      intro Γ H g hG hStep
      have ih' : ∀ {Δ : Ctx S} {H' : TheoryHyps S Judg Δ} {g' : TheoryGoal S Judg Δ},
          ColimitTheoryDerivesAtN (indColimit D) k prevCol m H' g' →
          GoalAbsentIn A g' →
          ∃ j : I, i₀ ≤ j ∧ TheoryDerivesAtN (D.stage j) k (prevStg j) m H' g' :=
        fun h' hG' => ih hG' h'
      cases hStep with
      | hypStart h1 =>
          obtain ⟨j, hj, h1'⟩ := ih' h1 trivial
          exact ⟨j, hj, .hypStart h1'⟩
      | hypHit => exact ⟨i₀, le_refl i₀, .hypHit⟩
      | hypSkip h1 =>
          obtain ⟨j, hj, h1'⟩ := ih' h1 trivial
          exact ⟨j, hj, .hypSkip h1'⟩
      | eqRefl t => exact ⟨i₀, le_refl i₀, .eqRefl t⟩
      | eqTrans h1 h2 =>
          obtain ⟨j₁, hj₁, h1'⟩ := ih' h1 trivial
          obtain ⟨j₂, hj₂, h2'⟩ := ih' h2 trivial
          obtain ⟨j, h₁j, h₂j⟩ := IsDirected.directed (r := (· ≤ ·)) j₁ j₂
          exact ⟨j, le_trans hj₁ h₁j, .eqTrans
            (hStageMono hj₁ h₁j _ _ trivial h1')
            (hStageMono hj₂ h₂j _ _ trivial h2')⟩
      | stepMod h1 h2 h3 =>
          obtain ⟨j₁, hj₁, h1'⟩ := ih' h1 trivial
          obtain ⟨j₂, hj₂, h2'⟩ := ih' h2 trivial
          obtain ⟨j₃, hj₃, h3'⟩ := ih' h3 trivial
          obtain ⟨j₁₂, h₁, h₂⟩ := IsDirected.directed (r := (· ≤ ·)) j₁ j₂
          obtain ⟨j, h₁₂, h₃⟩ := IsDirected.directed (r := (· ≤ ·)) j₁₂ j₃
          exact ⟨j, le_trans hj₁ (le_trans h₁ h₁₂), .stepMod
            (hStageMono hj₁ (le_trans h₁ h₁₂) _ _ trivial h1')
            (hStageMono hj₂ (le_trans h₂ h₁₂) _ _ trivial h2')
            (hStageMono hj₃ h₃ _ _ trivial h3')⟩
      | congEq o idx hA =>
          have hLift : ArgsStepAt
              (fun bs r u u' => ∃ j : I, i₀ ≤ j ∧
                TheoryDerivesAtN (D.stage j) k (prevStg j) m (weakenHyps bs H) (.eqStep r u u'))
              (S.arity o) idx _ _ :=
            argsStepAt_imp hA (fun _ _ _ _ h1 => ih' h1 trivial)
          obtain ⟨j, hj, hA'⟩ := argsStepAt_exists_stage hLift
          exact ⟨j, hj, .congEq o idx hA'⟩
      | congRw o idx hA =>
          have hLift : ArgsStepAt
              (fun bs r u u' => ∃ j : I, i₀ ≤ j ∧
                TheoryDerivesAtN (D.stage j) k (prevStg j) m (weakenHyps bs H) (.rwStep r u u'))
              (S.arity o) idx _ _ :=
            argsStepAt_imp hA (fun _ _ _ _ h1 => ih' h1 trivial)
          obtain ⟨j, hj, hA'⟩ := argsStepAt_exists_stage hLift
          exact ⟨j, hj, .congRw o idx hA'⟩
      | eqFwd he body hP =>
          rcases he with ⟨iR, heR⟩
          have hPA := hEqA _ ⟨iR, heR⟩
          have hP' : ∀ p ∈ _, PremiseEval
              (fun H' g' => GoalAbsentIn A g' → ∃ j : I, i₀ ≤ j ∧ TheoryDerivesAtN (D.stage j) k (prevStg j) m H' g')
              body (Ξ := []) H p :=
            fun p hp => premiseEval_imp_absentIn (fun _ _ _ h hG' => ih' h hG') body (Ξ := []) H p
              (hPA p hp) (hP p hp)
          obtain ⟨jP, hjP, hPStage⟩ := list_premiseEval_uniform_stage
            (DS := fun j => TheoryDerivesAtN (D.stage j) k (prevStg j) m)
            (fun hj₁ h₁₂ _ H' g' hG' h1 => hStageMono hj₁ h₁₂ H' g' hG' h1)
            body H _ hPA hP'
          obtain ⟨j, hjPj, hiRj⟩ := IsDirected.directed (r := (· ≤ ·)) jP iR
          exact ⟨j, le_trans hjP hjPj, .eqFwd ((D.mono hiRj).eq_sub _ heR) body
            (fun p hp => premiseEval_imp_absentIn
              (fun H' g' hG' h1 => hStageMono hjP hjPj H' g' hG' h1)
              body (Ξ := []) H p (hPA p hp) (hPStage p hp))⟩
      | eqRev he body hP =>
          rcases he with ⟨iR, heR⟩
          have hPA := hEqA _ ⟨iR, heR⟩
          have hP' : ∀ p ∈ _, PremiseEval
              (fun H' g' => GoalAbsentIn A g' → ∃ j : I, i₀ ≤ j ∧ TheoryDerivesAtN (D.stage j) k (prevStg j) m H' g')
              body (Ξ := []) H p :=
            fun p hp => premiseEval_imp_absentIn (fun _ _ _ h hG' => ih' h hG') body (Ξ := []) H p
              (hPA p hp) (hP p hp)
          obtain ⟨jP, hjP, hPStage⟩ := list_premiseEval_uniform_stage
            (DS := fun j => TheoryDerivesAtN (D.stage j) k (prevStg j) m)
            (fun hj₁ h₁₂ _ H' g' hG' h1 => hStageMono hj₁ h₁₂ H' g' hG' h1)
            body H _ hPA hP'
          obtain ⟨j, hjPj, hiRj⟩ := IsDirected.directed (r := (· ≤ ·)) jP iR
          exact ⟨j, le_trans hjP hjPj, .eqRev ((D.mono hiRj).eq_sub _ heR) body
            (fun p hp => premiseEval_imp_absentIn
              (fun H' g' hG' h1 => hStageMono hjP hjPj H' g' hG' h1)
              body (Ξ := []) H p (hPA p hp) (hPStage p hp))⟩
      | rwRule hr body hP =>
          rcases hr with ⟨iR, hrR⟩
          have hPA := hRwA _ ⟨iR, hrR⟩
          have hP' : ∀ p ∈ _, PremiseEval
              (fun H' g' => GoalAbsentIn A g' → ∃ j : I, i₀ ≤ j ∧ TheoryDerivesAtN (D.stage j) k (prevStg j) m H' g')
              body (Ξ := []) H p :=
            fun p hp => premiseEval_imp_absentIn (fun _ _ _ h hG' => ih' h hG') body (Ξ := []) H p
              (hPA p hp) (hP p hp)
          obtain ⟨jP, hjP, hPStage⟩ := list_premiseEval_uniform_stage
            (DS := fun j => TheoryDerivesAtN (D.stage j) k (prevStg j) m)
            (fun hj₁ h₁₂ _ H' g' hG' h1 => hStageMono hj₁ h₁₂ H' g' hG' h1)
            body H _ hPA hP'
          obtain ⟨j, hjPj, hiRj⟩ := IsDirected.directed (r := (· ≤ ·)) jP iR
          exact ⟨j, le_trans hjP hjPj, .rwRule ((D.mono hiRj).rw_sub _ hrR) body
            (fun p hp => premiseEval_imp_absentIn
              (fun H' g' hG' h1 => hStageMono hjP hjPj H' g' hG' h1)
              body (Ξ := []) H p (hPA p hp) (hPStage p hp))⟩
      | infRule hinf hRk body hP =>
          rcases hinf with ⟨iR, hinfR⟩
          have hPA := hInfA _ ⟨iR, hinfR⟩ hRk
          have hP' : ∀ p ∈ _, PremiseEval
              (fun H' g' => GoalAbsentIn A g' → ∃ j : I, i₀ ≤ j ∧ TheoryDerivesAtN (D.stage j) k (prevStg j) m H' g')
              body (Ξ := []) H p :=
            fun p hp => premiseEval_imp_absentIn (fun _ _ _ h hG' => ih' h hG') body (Ξ := []) H p
              (hPA p hp) (hP p hp)
          obtain ⟨jP, hjP, hPStage⟩ := list_premiseEval_uniform_stage
            (DS := fun j => TheoryDerivesAtN (D.stage j) k (prevStg j) m)
            (fun hj₁ h₁₂ _ H' g' hG' h1 => hStageMono hj₁ h₁₂ H' g' hG' h1)
            body H _ hPA hP'
          obtain ⟨j, hjPj, hiRj⟩ := IsDirected.directed (r := (· ≤ ·)) jP iR
          exact ⟨j, le_trans hjP hjPj, .infRule ((D.mono hiRj).inf_sub _ hinfR)
            (by rw [D.stage_rank j]; exact hRk) body
            (fun p hp => premiseEval_imp_absentIn
              (fun H' g' hG' h1 => hStageMono hjP hjPj H' g' hG' h1)
              body (Ξ := []) H p (hPA p hp) (hPStage p hp))⟩
      | absentRule hPEq hRk hNot =>
          have hPM₀ := hPrevMatch i₀ (le_refl i₀)
          cases hS0 : prevStg i₀ with
          | none => rw [hPEq, hS0] at hPM₀; exact False.elim hPM₀
          | some DJ =>
              rw [hPEq, hS0] at hPM₀
              refine ⟨i₀, le_refl i₀, .absentRule hS0 (by rw [D.stage_rank i₀]; exact hRk) ?_⟩
              intro hJ
              exact hNot ((hPM₀ Γ H _ _ _ hG).mpr hJ)

end MonotonicityAndCompactness

/-! ### Positive Compactness & Outer `Ind(GSLT) → HO Transform` Lifting Adequacy -/

section PositiveLifting

variable {S : Signature} {Judg : Type}

/-- Stratum-`0` source derivations are monotone under `StageIncludes`. -/
theorem theoryDerives_zero_mono {T₁ T₂ : FiniteHOTheory S Judg}
    (hInc : StageIncludes T₁ T₂) {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ}
    (h : TheoryDerives T₁ 0 H g) :
    TheoryDerives T₂ 0 H g := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, theoryDerivesAtN_mono_stage_antiPrev hInc 0 (fun _ => True) none none trivial
    (fun _ _ p _ => premiseAbsentIn_true p)
    (fun _ _ p _ => premiseAbsentIn_true p)
    (fun _ _ _ p _ => premiseAbsentIn_true p)
    (goalAbsentIn_true g) hn⟩

/-- Every stratum-`0` derivation at a finite stage `D.stage i` embeds into `indColimit D`. -/
theorem stage_to_indColimit_zero {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) (i : I) {Γ : Ctx S}
    {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ}
    (h : TheoryDerives (D.stage i) 0 H g) :
    IndColimitPosDerives D H g := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, stage_to_colimitAtN_antiPrev D i 0 (fun _ => True) none none trivial
    (fun _ _ p _ => premiseAbsentIn_true p)
    (fun _ _ p _ => premiseAbsentIn_true p)
    (fun _ _ _ p _ => premiseAbsentIn_true p)
    (goalAbsentIn_true g) hn⟩

/-- **Positive Compactness / Finite-Stage Witness (`ind_positive_compactness`)**:
Every derivation in the (possibly infinite!) colimit `indColimit D` at stratum `0` already
occurs at some SINGLE finite stage `i : I` and persists at every later stage `j ≥ i`! -/
theorem ind_positive_compactness {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) {Γ : Ctx S}
    {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ}
    (h : IndColimitPosDerives D H g) :
    ∃ i : I, TheoryDerives (D.stage i) 0 H g ∧
      ∀ j : I, i ≤ j → TheoryDerives (D.stage j) 0 H g := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨i, _, hi⟩ := ind_compactness_above D i₀ 0 (fun _ => True) none (fun _ => none)
    (fun _ _ => trivial)
    (fun _ _ p _ => premiseAbsentIn_true p)
    (fun _ _ p _ => premiseAbsentIn_true p)
    (fun _ _ _ p _ => premiseAbsentIn_true p)
    (goalAbsentIn_true g) hn
  exact ⟨i, ⟨n, hi⟩, fun j hij => theoryDerives_zero_mono (D.mono hij) ⟨n, hi⟩⟩

/-- **Outer `Ind(GSLT) → HO Transform` Stratum-0 Adequacy (`ind_compileFiniteHO_zero_adequate`)**:
For any directed stage system `D` over a finite many-sorted binding signature `(S, Judg)`,
colimit derivability at stratum `0` holds iff some finite stage's strictly finite compiled
program `compileFiniteHO (D.stage i)` derives the packaged goal (and persists at every
later stage `j ≥ i`). -/
theorem ind_compileFiniteHO_zero_adequate {I : Type} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] [DecidableEq S.Srt] [Fintype S.Srt] [∀ s, Fintype (S.Op s)]
    [Fintype Judg]
    (D : IndStageSystem I S Judg) {Γ : Ctx S}
    (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ) :
    IndColimitPosDerives D H g ↔
      ∃ i : I, FHOProgramDerives (compileFiniteHO (D.stage i)) D.rank 0 (packHyps H) (packGoal g) := by
  constructor
  · intro hCol
    obtain ⟨i, hi, _⟩ := ind_positive_compactness D hCol
    refine ⟨i, ?_⟩
    rw [← D.stage_rank i]
    exact (compileFiniteHO_adequate (D.stage i) 0 H g).mpr hi
  · rintro ⟨i, hi⟩
    rw [← D.stage_rank i] at hi
    exact stage_to_indColimit_zero D i ((compileFiniteHO_adequate (D.stage i) 0 H g).mp hi)

/-- **Outer `Ind(GSLT) → HO Transform` Lifting Adequacy (`ind_compileFiniteHO_positive_adequate`)**:
For EVERY directed system `D` of positive (`D.rank = fun _ => 0`) finite higher-order GSLT
stages — even with infinitely many stages and an infinite colimit `indColimit D` —
pointwise finite-stage compilation `compileFiniteHO (D.stage i)` lifts to an exact adequacy
theorem for the outer `Ind`-colimit WITHOUT ever constructing an infinite compiled program:
1. `IndColimitPosDerives D H g ↔ ∃ i : I, FHOProgramDerives (compileFiniteHO (D.stage i)) (fun _ => 0) 0 (packHyps H) (packGoal g)`
2. Every witness stage `i` persists across ALL later stages `j ≥ i`.

**Explicit Scope Note**: This theorem covers directed stage inclusions over a fixed finite
binding signature `(S, Judg)` with shared ranking. Signature-extending directed diagrams
(where later stages introduce fresh sorts, constructors, or judgment symbols) reduce to the
fixed-signature theorem on every individual derivation via conservative signature embedding,
because each finite derivation tree mentions only finitely many sorts, constructors, and
judgments and therefore factors through a single finite signature stage. -/
theorem ind_compileFiniteHO_positive_adequate {I : Type} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] [DecidableEq S.Srt] [Fintype S.Srt] [∀ s, Fintype (S.Op s)]
    [Fintype Judg]
    (D : IndStageSystem I S Judg) (hPos : D.rank = fun _ => 0) {Γ : Ctx S}
    (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ) :
    (IndColimitPosDerives D H g ↔
      ∃ i : I, FHOProgramDerives (compileFiniteHO (D.stage i)) (fun _ => 0) 0 (packHyps H) (packGoal g)) ∧
    (IndColimitPosDerives D H g ↔
      ∃ i : I, ∀ j : I, i ≤ j →
        FHOProgramDerives (compileFiniteHO (D.stage j)) (fun _ => 0) 0 (packHyps H) (packGoal g)) := by
  have h1 := ind_compileFiniteHO_zero_adequate D H g
  rw [hPos] at h1
  refine ⟨h1, ?_⟩
  constructor
  · intro hCol
    obtain ⟨i, hi⟩ := h1.mp hCol
    refine ⟨i, fun j hij => ?_⟩
    have hM := compileFiniteHO_mono (D.mono hij) (H := packHyps H) (g := packGoal g)
    rw [D.stage_rank i, D.stage_rank j, hPos] at hM
    exact hM hi
  · rintro ⟨i, hall⟩
    exact h1.mpr ⟨i, hall i (le_refl i)⟩

end PositiveLifting

end IndStages

/-! ## Section 2: Non-Monotonicity of `absent` Across `Ind` & Stage-Authority Sealing -/

namespace IndNegationAuthority

open IndStages

section ConeAndStratumSealing

variable {S : Signature} {Judg : Type}

/-- Membership of a source goal in a judgment dependency cone `P` (optionally including the
equational / rewrite sub-layer when `includeEqRw = true`). -/
def GoalInCone (P : Judg → Prop) (includeEqRw : Bool) {Γ : Ctx S} : TheoryGoal S Judg Γ → Prop
  | .eqStep _ _ _ => includeEqRw = true
  | .eq _ _ _ => includeEqRw = true
  | .rwStep _ _ _ => includeEqRw = true
  | .step _ _ _ => includeEqRw = true
  | .judg j _ _ => P j
  | .hypLookup _ _ _ => True
  | .absent j _ _ => P j

/-- Closure of a premise inside the dependency cone `(P, includeEqRw)`. -/
def PremiseInCone (P : Judg → Prop) (includeEqRw : Bool) {M : List (MetaArity S)} :
    {Ξ : Ctx S} → HOPremise S Judg M Ξ → Prop
  | _, .eq _ _ _ => includeEqRw = true
  | _, .step _ _ _ => includeEqRw = true
  | _, .judg j _ _ => P j
  | _, .absent j _ _ => P j
  | _, .freshWith _ _ _ _ body => PremiseInCone P includeEqRw body

/-- **Stage-Scoped Open-Judgment Authority (`ConeSealedFrom D i P includeEqRw`)**:
From stage `i` onward, stage `i` holds closed-world authority over the dependency cone
`(P, includeEqRw)`:
1. No later stage `j ≥ i` adds any inference rule whose head lies in `P`, and every rule
   for a head in `P` depends only on premises inside `(P, includeEqRw)`;
2. When `includeEqRw = true`, no later stage `j ≥ i` adds any equation or rewrite, and every
   equation/rewrite depends only on premises inside `(P, true)`. -/
structure ConeSealedFrom {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) (i : I) (P : Judg → Prop) (includeEqRw : Bool) : Prop where
  inf_sealed : ∀ j : I, i ≤ j → ∀ inf ∈ (D.stage j).inferences, P inf.head →
    inf ∈ (D.stage i).inferences ∧ ∀ p ∈ inf.premises, PremiseInCone P includeEqRw p
  eq_sealed : includeEqRw = true → ∀ j : I, i ≤ j → ∀ e ∈ (D.stage j).equations,
    e ∈ (D.stage i).equations ∧ ∀ p ∈ e.premises, PremiseInCone P true p
  rw_sealed : includeEqRw = true → ∀ j : I, i ≤ j → ∀ r ∈ (D.stage j).rewrites,
    r ∈ (D.stage i).rewrites ∧ ∀ p ∈ r.premises, PremiseInCone P true p

/-- **Stratum-Level Sealing (`StratumSealedFrom D i k`)**:
From stage `i` onward, no later stage `j ≥ i` adds any equation, rewrite, or inference rule
at rank `≤ k`. -/
structure StratumSealedFrom {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) (i : I) (k : ℕ) : Prop where
  eq_sealed : ∀ j : I, i ≤ j → ∀ e ∈ (D.stage j).equations, e ∈ (D.stage i).equations
  rw_sealed : ∀ j : I, i ≤ j → ∀ r ∈ (D.stage j).rewrites, r ∈ (D.stage i).rewrites
  inf_sealed : ∀ j : I, i ≤ j → ∀ inf ∈ (D.stage j).inferences, D.rank inf.head ≤ k →
    inf ∈ (D.stage i).inferences

/-- All `absent` queries performed by rules active up to stratum `k` lie inside predicate
cone `P`. -/
structure AbsentQueriesInCone {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : IndStageSystem I S Judg) (k : ℕ) (P : Judg → Prop) : Prop where
  eq_absent : ∀ e ∈ (indColimit D).equations, ∀ p ∈ e.premises, PremiseAbsentIn P p
  rw_absent : ∀ r ∈ (indColimit D).rewrites, ∀ p ∈ r.premises, PremiseAbsentIn P p
  inf_absent : ∀ inf ∈ (indColimit D).inferences, D.rank inf.head ≤ k →
    ∀ p ∈ inf.premises, PremiseAbsentIn P p

private theorem premiseInCone_of_stratified {M : List (MetaArity S)} (rank : Judg → ℕ)
    {k maxR : ℕ} (hLe : maxR ≤ k) :
    ∀ {Ξ : Ctx S} {p : HOPremise S Judg M Ξ},
      PremiseStratified rank maxR p → PremiseInCone (fun q => rank q ≤ k) true p
  | _, .eq _ _ _, _ => rfl
  | _, .step _ _ _, _ => rfl
  | _, .judg _ _ _, h => le_trans h hLe
  | _, .absent _ _ _, h => le_trans (Nat.le_of_lt h) hLe
  | _, .freshWith _ _ _ _ body, h => premiseInCone_of_stratified rank hLe (p := body) h

private theorem premiseAbsentIn_of_stratified {M : List (MetaArity S)} (rank : Judg → ℕ)
    {k maxR : ℕ} (hLe : maxR ≤ k + 1) :
    ∀ {Ξ : Ctx S} {p : HOPremise S Judg M Ξ},
      PremiseStratified rank maxR p → PremiseAbsentIn (fun q => rank q ≤ k) p
  | _, .eq _ _ _, _ => trivial
  | _, .step _ _ _, _ => trivial
  | _, .judg _ _ _, _ => trivial
  | _, .absent _ _ _, h => Nat.lt_succ_iff.mp (lt_of_lt_of_le h hLe)
  | _, .freshWith _ _ _ _ body, h => premiseAbsentIn_of_stratified rank hLe (p := body) h

/-- Stratum-level sealing is an exact instance of predicate-cone sealing for the downward
rank cone `fun q => D.rank q ≤ k` with `includeEqRw = true`. -/
theorem stratumSealed_to_coneSealed {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D : IndStageSystem I S Judg} {i : I} {k : ℕ} (hSeal : StratumSealedFrom D i k) :
    ConeSealedFrom D i (fun q => D.rank q ≤ k) true where
  inf_sealed j hij inf hinf hRk := by
    refine ⟨hSeal.inf_sealed j hij inf hinf hRk, fun p hp => ?_⟩
    have hS := (D.stage j).infStratified inf hinf p hp
    rw [D.stage_rank j] at hS
    exact premiseInCone_of_stratified D.rank hRk hS
  eq_sealed _ j hij e he := by
    refine ⟨hSeal.eq_sealed j hij e he, fun p hp => ?_⟩
    have hS := (D.stage j).eqStratified e he p hp
    rw [D.stage_rank j] at hS
    exact premiseInCone_of_stratified D.rank (Nat.zero_le k) hS
  rw_sealed _ j hij r hr := by
    refine ⟨hSeal.rw_sealed j hij r hr, fun p hp => ?_⟩
    have hS := (D.stage j).rwStratified r hr p hp
    rw [D.stage_rank j] at hS
    exact premiseInCone_of_stratified D.rank (Nat.zero_le k) hS

/-- By stratification of every finite stage, every `absent` query at stratum `≤ k + 1`
automatically targets a judgment of rank `≤ k`. -/
theorem absentQueriesInCone_of_stratified {I : Type} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (D : IndStageSystem I S Judg) (k : ℕ) :
    AbsentQueriesInCone D (k + 1) (fun q => D.rank q ≤ k) where
  eq_absent e he p hp :=
    premiseAbsentIn_of_stratified D.rank (Nat.zero_le (k + 1)) ((indColimit D).eqStratified e he p hp)
  rw_absent r hr p hp :=
    premiseAbsentIn_of_stratified D.rank (Nat.zero_le (k + 1)) ((indColimit D).rwStratified r hr p hp)
  inf_absent inf hinf hRk p hp :=
    premiseAbsentIn_of_stratified D.rank hRk ((indColimit D).infStratified inf hinf p hp)

private theorem premiseEval_imp_inCone {P : Judg → Prop} {includeEqRw : Bool}
    {M : List (MetaArity S)}
    {D₁ D₂ : ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop}
    (hImp : ∀ {Δ : Ctx S} (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ),
      GoalInCone P includeEqRw g → D₁ H g → D₂ H g)
    {Γ : Ctx S} (body : ContextualAssignment S M Γ) :
    ∀ {Ξ : Ctx S} (H : TheoryHyps S Judg (Ξ ++ Γ)) (p : HOPremise S Judg M Ξ),
      PremiseInCone P includeEqRw p → PremiseEval D₁ body H p → PremiseEval D₂ body H p
  | _, H, .eq _ _ _, hC, h => hImp H _ hC h
  | _, H, .step _ _ _, hC, h => hImp H _ hC h
  | _, H, .judg _ _ _, hC, h => hImp H _ hC h
  | _, H, .absent _ _ _, hC, h => hImp H _ hC h
  | _, H, .freshWith b jh sh hyp pBody, hC, h =>
      premiseEval_imp_inCone hImp body (⟨jh, sh, instAt body hyp⟩ :: weakenHyps [b] H) pBody hC h

/-- In a directed system, `ConeSealedFrom D i P includeEqRw` seals the cone not only across
all `j ≥ i` but across the entire `indColimit D`. -/
theorem coneSealed_colimit_rules {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D : IndStageSystem I S Judg} {i : I} {P : Judg → Prop} {includeEqRw : Bool}
    (hSeal : ConeSealedFrom D i P includeEqRw) :
    (∀ inf ∈ (indColimit D).inferences, P inf.head →
      inf ∈ (D.stage i).inferences ∧ ∀ p ∈ inf.premises, PremiseInCone P includeEqRw p) ∧
    (includeEqRw = true → ∀ e ∈ (indColimit D).equations,
      e ∈ (D.stage i).equations ∧ ∀ p ∈ e.premises, PremiseInCone P true p) ∧
    (includeEqRw = true → ∀ r ∈ (indColimit D).rewrites,
      r ∈ (D.stage i).rewrites ∧ ∀ p ∈ r.premises, PremiseInCone P true p) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro inf ⟨l, hl⟩ hP
    obtain ⟨j, hij, hlj⟩ := IsDirected.directed (r := (· ≤ ·)) i l
    exact hSeal.inf_sealed j hij inf ((D.mono hlj).inf_sub _ hl) hP
  · rintro hEq e ⟨l, hl⟩
    obtain ⟨j, hij, hlj⟩ := IsDirected.directed (r := (· ≤ ·)) i l
    exact hSeal.eq_sealed hEq j hij e ((D.mono hlj).eq_sub _ hl)
  · rintro hEq r ⟨l, hl⟩
    obtain ⟨j, hij, hlj⟩ := IsDirected.directed (r := (· ≤ ·)) i l
    exact hSeal.rw_sealed hEq j hij r ((D.mono hlj).rw_sub _ hl)

private theorem cone_stage_iff_stage_atN {T₁ T₂ : FiniteHOTheory S Judg}
    (hRank : T₁.rank = T₂.rank) (k : ℕ) (P : Judg → Prop) (includeEqRw : Bool)
    (prev₁ prev₂ : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (hPrev : match prev₁, prev₂ with
      | none, none => True
      | some D₁, some D₂ => ∀ (Δ : Ctx S) (H : TheoryHyps S Judg Δ) (q : Judg) (s : S.Srt)
          (t : Term S Δ s), P q → (D₁ Δ H (.judg q s t) ↔ D₂ Δ H (.judg q s t))
      | _, _ => False)
    (hInf : ∀ inf, P inf.head →
      ((inf ∈ T₁.inferences ↔ inf ∈ T₂.inferences) ∧
       (inf ∈ T₁.inferences → ∀ p ∈ inf.premises, PremiseInCone P includeEqRw p)))
    (hEq : includeEqRw = true → ∀ e,
      ((e ∈ T₁.equations ↔ e ∈ T₂.equations) ∧
       (e ∈ T₁.equations → ∀ p ∈ e.premises, PremiseInCone P true p)))
    (hRw : includeEqRw = true → ∀ r,
      ((r ∈ T₁.rewrites ↔ r ∈ T₂.rewrites) ∧
       (r ∈ T₁.rewrites → ∀ p ∈ r.premises, PremiseInCone P true p))) :
    ∀ (n : ℕ) {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ),
      GoalInCone P includeEqRw g →
      (TheoryDerivesAtN T₁ k prev₁ n H g ↔ TheoryDerivesAtN T₂ k prev₂ n H g) := by
  have hDir : ∀ (T_a T_b : FiniteHOTheory S Judg)
      (hRk : T_a.rank = T_b.rank)
      (pA pB : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
      (_hP : match pA, pB with
        | none, none => True
        | some DA, some DB => ∀ Δ H q s t, P q → (DB Δ H (.judg q s t) → DA Δ H (.judg q s t))
        | _, _ => False)
      (_hI : ∀ inf ∈ T_a.inferences, P inf.head →
        inf ∈ T_b.inferences ∧ ∀ p ∈ inf.premises, PremiseInCone P includeEqRw p)
      (_hE : includeEqRw = true → ∀ e ∈ T_a.equations,
        e ∈ T_b.equations ∧ ∀ p ∈ e.premises, PremiseInCone P true p)
      (_hR : includeEqRw = true → ∀ r ∈ T_a.rewrites,
        r ∈ T_b.rewrites ∧ ∀ p ∈ r.premises, PremiseInCone P true p)
      (n : ℕ) {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ),
      GoalInCone P includeEqRw g →
      TheoryDerivesAtN T_a k pA n H g → TheoryDerivesAtN T_b k pB n H g := by
    intro T_a T_b hRk pA pB hP hI hE hR n
    induction n with
    | zero => intro _ _ _ _ h; exact False.elim h
    | succ m ih =>
        intro Γ H g hG hStep
        have ih' : ∀ {Δ : Ctx S} {H' : TheoryHyps S Judg Δ} {g' : TheoryGoal S Judg Δ},
            TheoryDerivesAtN T_a k pA m H' g' →
            GoalInCone P includeEqRw g' →
            TheoryDerivesAtN T_b k pB m H' g' :=
          fun h' hG' => ih _ _ hG' h'
        cases hStep with
        | hypStart h1 => exact .hypStart (ih' h1 trivial)
        | hypHit => exact .hypHit
        | hypSkip h1 => exact .hypSkip (ih' h1 trivial)
        | eqRefl t => exact .eqRefl t
        | eqTrans h1 h2 => exact .eqTrans (ih' h1 hG) (ih' h2 hG)
        | stepMod h1 h2 h3 => exact .stepMod (ih' h1 hG) (ih' h2 hG) (ih' h3 hG)
        | congEq o idx hA =>
            exact .congEq o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ih' h1 hG))
        | congRw o idx hA =>
            exact .congRw o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ih' h1 hG))
        | eqFwd he body hPm =>
            obtain ⟨he', hPC⟩ := hE hG _ he
            refine .eqFwd he' body (fun p hp => ?_)
            have hPC' : PremiseInCone P includeEqRw p := by rw [hG]; exact hPC p hp
            exact premiseEval_imp_inCone (fun _ _ hG' h => ih' h hG') body _ p hPC' (hPm p hp)
        | eqRev he body hPm =>
            obtain ⟨he', hPC⟩ := hE hG _ he
            refine .eqRev he' body (fun p hp => ?_)
            have hPC' : PremiseInCone P includeEqRw p := by rw [hG]; exact hPC p hp
            exact premiseEval_imp_inCone (fun _ _ hG' h => ih' h hG') body _ p hPC' (hPm p hp)
        | rwRule hr body hPm =>
            obtain ⟨hr', hPC⟩ := hR hG _ hr
            refine .rwRule hr' body (fun p hp => ?_)
            have hPC' : PremiseInCone P includeEqRw p := by rw [hG]; exact hPC p hp
            exact premiseEval_imp_inCone (fun _ _ hG' h => ih' h hG') body _ p hPC' (hPm p hp)
        | infRule hinf hRkl body hPm =>
            obtain ⟨hinf', hPC⟩ := hI _ hinf hG
            exact .infRule hinf' (by rw [← hRk]; exact hRkl) body
              (fun p hp => premiseEval_imp_inCone (fun _ _ hG' h => ih' h hG')
                body _ p (hPC p hp) (hPm p hp))
        | absentRule hPA hRkl hNot =>
            cases pB with
            | none => rw [hPA] at hP; exact False.elim hP
            | some DB =>
                rw [hPA] at hP
                exact .absentRule rfl (by rw [← hRk]; exact hRkl)
                  (fun hB => hNot (hP _ _ _ _ _ hG hB))
  intro n Γ H g hG
  constructor
  · refine hDir T₁ T₂ hRank prev₁ prev₂ ?_
      (fun inf hinf hP => ⟨(hInf inf hP).1.mp hinf, (hInf inf hP).2 hinf⟩)
      (fun hB e he => ⟨(hEq hB e).1.mp he, (hEq hB e).2 he⟩)
      (fun hB r hr => ⟨(hRw hB r).1.mp hr, (hRw hB r).2 hr⟩)
      n H g hG
    cases prev₁ <;> cases prev₂
    · trivial
    · exact False.elim hPrev
    · exact False.elim hPrev
    · intro Δ H₀ q s t hPq h2; exact (hPrev Δ H₀ q s t hPq).mpr h2
  · refine hDir T₂ T₁ hRank.symm prev₂ prev₁ ?_
      (fun inf hinf hP => by
        have h1 := (hInf inf hP).1.mpr hinf
        exact ⟨h1, (hInf inf hP).2 h1⟩)
      (fun hB e he => by
        have h1 := (hEq hB e).1.mpr he
        exact ⟨h1, (hEq hB e).2 h1⟩)
      (fun hB r hr => by
        have h1 := (hRw hB r).1.mpr hr
        exact ⟨h1, (hRw hB r).2 h1⟩)
      n H g hG
    cases prev₁ <;> cases prev₂
    · trivial
    · exact False.elim hPrev
    · exact False.elim hPrev
    · intro Δ H₀ q s t hPq h1; exact (hPrev Δ H₀ q s t hPq).mp h1

private theorem cone_stage_iff_colimit_atN {I : Type} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (D : IndStageSystem I S Judg) (i : I) (k : ℕ)
    (P : Judg → Prop) (includeEqRw : Bool)
    (hSeal : ConeSealedFrom D i P includeEqRw)
    (prevStg prevCol : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (hPrev : match prevStg, prevCol with
      | none, none => True
      | some DS, some DC => ∀ (Δ : Ctx S) (H : TheoryHyps S Judg Δ) (q : Judg) (s : S.Srt)
          (t : Term S Δ s), P q → (DS Δ H (.judg q s t) ↔ DC Δ H (.judg q s t))
      | _, _ => False) :
    ∀ (n : ℕ) {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ),
      GoalInCone P includeEqRw g →
      (TheoryDerivesAtN (D.stage i) k prevStg n H g ↔
       ColimitTheoryDerivesAtN (indColimit D) k prevCol n H g) := by
  have hColR := coneSealed_colimit_rules hSeal
  intro n
  induction n with
  | zero => intro _ _ _ _; exact Iff.rfl
  | succ m ih =>
      intro Γ H g hG
      have ihFwd : ∀ {Δ : Ctx S} {H' : TheoryHyps S Judg Δ} {g' : TheoryGoal S Judg Δ},
          TheoryDerivesAtN (D.stage i) k prevStg m H' g' →
          GoalInCone P includeEqRw g' →
          ColimitTheoryDerivesAtN (indColimit D) k prevCol m H' g' :=
        fun h' hG' => (ih _ _ hG').mp h'
      have ihBwd : ∀ {Δ : Ctx S} {H' : TheoryHyps S Judg Δ} {g' : TheoryGoal S Judg Δ},
          ColimitTheoryDerivesAtN (indColimit D) k prevCol m H' g' →
          GoalInCone P includeEqRw g' →
          TheoryDerivesAtN (D.stage i) k prevStg m H' g' :=
        fun h' hG' => (ih _ _ hG').mpr h'
      constructor
      · intro hStep
        cases hStep with
        | hypStart h1 => exact .hypStart (ihFwd h1 trivial)
        | hypHit => exact .hypHit
        | hypSkip h1 => exact .hypSkip (ihFwd h1 trivial)
        | eqRefl t => exact .eqRefl t
        | eqTrans h1 h2 => exact .eqTrans (ihFwd h1 hG) (ihFwd h2 hG)
        | stepMod h1 h2 h3 =>
            exact .stepMod (ihFwd h1 hG) (ihFwd h2 hG) (ihFwd h3 hG)
        | congEq o idx hA =>
            exact .congEq o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ihFwd h1 hG))
        | congRw o idx hA =>
            exact .congRw o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ihFwd h1 hG))
        | eqFwd he body hPm =>
            have hPC := (hColR.2.1 hG _ ⟨i, he⟩).2
            refine ColimitTheoryStep.eqFwd (C := indColimit D) ⟨i, he⟩ body (fun p hp => ?_)
            have hPC' : PremiseInCone P includeEqRw p := by rw [hG]; exact hPC p hp
            exact premiseEval_imp_inCone (fun _ _ hG' h => ihFwd h hG')
              body _ p hPC' (hPm p hp)
        | eqRev he body hPm =>
            have hPC := (hColR.2.1 hG _ ⟨i, he⟩).2
            refine ColimitTheoryStep.eqRev (C := indColimit D) ⟨i, he⟩ body (fun p hp => ?_)
            have hPC' : PremiseInCone P includeEqRw p := by rw [hG]; exact hPC p hp
            exact premiseEval_imp_inCone (fun _ _ hG' h => ihFwd h hG')
              body _ p hPC' (hPm p hp)
        | rwRule hr body hPm =>
            have hPC := (hColR.2.2 hG _ ⟨i, hr⟩).2
            refine ColimitTheoryStep.rwRule (C := indColimit D) ⟨i, hr⟩ body (fun p hp => ?_)
            have hPC' : PremiseInCone P includeEqRw p := by rw [hG]; exact hPC p hp
            exact premiseEval_imp_inCone (fun _ _ hG' h => ihFwd h hG')
              body _ p hPC' (hPm p hp)
        | infRule hinf hRk body hPm =>
            have hPC := (hColR.1 _ ⟨i, hinf⟩ hG).2
            exact ColimitTheoryStep.infRule (C := indColimit D) ⟨i, hinf⟩ (by rwa [D.stage_rank i] at hRk) body
              (fun p hp => premiseEval_imp_inCone (fun _ _ hG' h => ihFwd h hG')
                body _ p (hPC p hp) (hPm p hp))
        | absentRule hPS hRk hNot =>
            cases prevCol with
            | none => rw [hPS] at hPrev; exact False.elim hPrev
            | some DC =>
                rw [hPS] at hPrev
                exact .absentRule rfl (by rwa [D.stage_rank i] at hRk)
                  (fun hC => hNot ((hPrev _ _ _ _ _ hG).mpr hC))
      · intro hStep
        cases hStep with
        | hypStart h1 => exact .hypStart (ihBwd h1 trivial)
        | hypHit => exact .hypHit
        | hypSkip h1 => exact .hypSkip (ihBwd h1 trivial)
        | eqRefl t => exact .eqRefl t
        | eqTrans h1 h2 => exact .eqTrans (ihBwd h1 hG) (ihBwd h2 hG)
        | stepMod h1 h2 h3 =>
            exact .stepMod (ihBwd h1 hG) (ihBwd h2 hG) (ihBwd h3 hG)
        | congEq o idx hA =>
            exact .congEq o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ihBwd h1 hG))
        | congRw o idx hA =>
            exact .congRw o idx (argsStepAt_imp hA (fun _ _ _ _ h1 => ihBwd h1 hG))
        | eqFwd he body hPm =>
            obtain ⟨he', hPC⟩ := hColR.2.1 hG _ he
            refine .eqFwd he' body (fun p hp => ?_)
            have hPC' : PremiseInCone P includeEqRw p := by rw [hG]; exact hPC p hp
            exact premiseEval_imp_inCone (fun _ _ hG' h => ihBwd h hG')
              body _ p hPC' (hPm p hp)
        | eqRev he body hPm =>
            obtain ⟨he', hPC⟩ := hColR.2.1 hG _ he
            refine .eqRev he' body (fun p hp => ?_)
            have hPC' : PremiseInCone P includeEqRw p := by rw [hG]; exact hPC p hp
            exact premiseEval_imp_inCone (fun _ _ hG' h => ihBwd h hG')
              body _ p hPC' (hPm p hp)
        | rwRule hr body hPm =>
            obtain ⟨hr', hPC⟩ := hColR.2.2 hG _ hr
            refine .rwRule hr' body (fun p hp => ?_)
            have hPC' : PremiseInCone P includeEqRw p := by rw [hG]; exact hPC p hp
            exact premiseEval_imp_inCone (fun _ _ hG' h => ihBwd h hG')
              body _ p hPC' (hPm p hp)
        | infRule hinf hRk body hPm =>
            obtain ⟨hinf', hPC⟩ := hColR.1 _ hinf hG
            exact .infRule hinf' (by rw [D.stage_rank i]; exact hRk) body
              (fun p hp => premiseEval_imp_inCone (fun _ _ hG' h => ihBwd h hG')
                body _ p (hPC p hp) (hPm p hp))
        | absentRule hPC hRk hNot =>
            cases prevStg with
            | none => rw [hPC] at hPrev; exact False.elim hPrev
            | some DS =>
                rw [hPC] at hPrev
                exact .absentRule rfl (by rw [D.stage_rank i]; exact hRk)
                  (fun hS => hNot ((hPrev _ _ _ _ _ hG).mp hS))

/-- **Exact Cone Invariance Across All Later Stages and the Colimit (`coneSealed_exact_agreement`)**:
If stage `i` seals the dependency cone `(P, includeEqRw)`, then at EVERY stratum `m : ℕ`,
EVERY later stage `j ≥ i`, and EVERY goal `g` inside the cone:
1. `TheoryDerives (D.stage j) m H g ↔ TheoryDerives (D.stage i) m H g`, and
2. `IndColimitDerives D m H g ↔ TheoryDerives (D.stage i) m H g`! -/
theorem coneSealed_exact_agreement {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D : IndStageSystem I S Judg} {i : I} {P : Judg → Prop} {includeEqRw : Bool}
    (hSeal : ConeSealedFrom D i P includeEqRw) :
    ∀ (m : ℕ) {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ),
      GoalInCone P includeEqRw g →
      (∀ j : I, i ≤ j → (TheoryDerives (D.stage j) m H g ↔ TheoryDerives (D.stage i) m H g)) ∧
      (IndColimitDerives D m H g ↔ TheoryDerives (D.stage i) m H g) := by
  intro m
  induction m with
  | zero =>
      intro Γ H g hG
      refine ⟨fun j hij => ?_, ?_⟩
      · have hAtN := cone_stage_iff_stage_atN (D.mono hij).rank_eq 0 P includeEqRw none none trivial
          (fun inf hP => ⟨⟨(D.mono hij).inf_sub inf, fun h => (hSeal.inf_sealed j hij inf h hP).1⟩,
            fun h => (hSeal.inf_sealed j hij inf ((D.mono hij).inf_sub inf h) hP).2⟩)
          (fun hB e => ⟨⟨(D.mono hij).eq_sub e, fun h => (hSeal.eq_sealed hB j hij e h).1⟩,
            fun h => (hSeal.eq_sealed hB j hij e ((D.mono hij).eq_sub e h)).2⟩)
          (fun hB r => ⟨⟨(D.mono hij).rw_sub r, fun h => (hSeal.rw_sealed hB j hij r h).1⟩,
            fun h => (hSeal.rw_sealed hB j hij r ((D.mono hij).rw_sub r h)).2⟩)
        exact ⟨fun ⟨n, hn⟩ => ⟨n, (hAtN n H g hG).mpr hn⟩,
               fun ⟨n, hn⟩ => ⟨n, (hAtN n H g hG).mp hn⟩⟩
      · have hAtN := cone_stage_iff_colimit_atN D i 0 P includeEqRw hSeal none none trivial
        exact ⟨fun ⟨n, hn⟩ => ⟨n, (hAtN n H g hG).mpr hn⟩,
               fun ⟨n, hn⟩ => ⟨n, (hAtN n H g hG).mp hn⟩⟩
  | succ m ih =>
      intro Γ H g hG
      refine ⟨fun j hij => ?_, ?_⟩
      · have hAtN := cone_stage_iff_stage_atN (D.mono hij).rank_eq (m + 1) P includeEqRw
          (some (fun Δ H' g' => TheoryDerives (D.stage i) m (Γ := Δ) H' g'))
          (some (fun Δ H' g' => TheoryDerives (D.stage j) m (Γ := Δ) H' g'))
          (fun Δ H' q s t hPq => ((ih H' (.judg q s t) hPq).1 j hij).symm)
          (fun inf hP => ⟨⟨(D.mono hij).inf_sub inf, fun h => (hSeal.inf_sealed j hij inf h hP).1⟩,
            fun h => (hSeal.inf_sealed j hij inf ((D.mono hij).inf_sub inf h) hP).2⟩)
          (fun hB e => ⟨⟨(D.mono hij).eq_sub e, fun h => (hSeal.eq_sealed hB j hij e h).1⟩,
            fun h => (hSeal.eq_sealed hB j hij e ((D.mono hij).eq_sub e h)).2⟩)
          (fun hB r => ⟨⟨(D.mono hij).rw_sub r, fun h => (hSeal.rw_sealed hB j hij r h).1⟩,
            fun h => (hSeal.rw_sealed hB j hij r ((D.mono hij).rw_sub r h)).2⟩)
        exact ⟨fun ⟨n, hn⟩ => ⟨n, (hAtN n H g hG).mpr hn⟩,
               fun ⟨n, hn⟩ => ⟨n, (hAtN n H g hG).mp hn⟩⟩
      · have hAtN := cone_stage_iff_colimit_atN D i (m + 1) P includeEqRw hSeal
          (some (fun Δ H' g' => TheoryDerives (D.stage i) m (Γ := Δ) H' g'))
          (some (fun Δ H' g' => IndColimitDerives D m (Γ := Δ) H' g'))
          (fun Δ H' q s t hPq => ((ih H' (.judg q s t) hPq).2).symm)
        exact ⟨fun ⟨n, hn⟩ => ⟨n, (hAtN n H g hG).mpr hn⟩,
               fun ⟨n, hn⟩ => ⟨n, (hAtN n H g hG).mp hn⟩⟩

/-- **Cone-Scoped Stratified Lifting Theorem (`ind_cone_sealed_lifting`)**:
Suppose stage `i` seals a predicate cone `(P, includeEqRw)` and all `absent` queries active
up to stratum `k + 1` target predicates inside `P`. Then for EVERY goal `g` with
`GoalAbsentIn P g` (including BOTH positive judgments derived via `absent` AND direct
`.absent q s t` goals with `P q`), even if later stages `j ≥ i` continue adding new rules
at stratum `k + 1` AND even new rules for unrelated predicates outside `P` at stratum `≤ k`:
1. **Stage-`i` Soundness & Stability**: Every verdict in `compileFiniteHO (D.stage i)` at
   stratum `k + 1` persists at EVERY later stage `j ≥ i` AND in `indColimit D`;
2. **Exact Colimit Lifting**: `IndColimitDerives D (k + 1) H g` holds iff some finite stage
   `j ≥ i` derives `packGoal g` in `compileFiniteHO (D.stage j)` at stratum `k + 1`! -/
theorem ind_cone_sealed_lifting {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    [DecidableEq S.Srt] [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    {D : IndStageSystem I S Judg} {i : I} {k : ℕ} {P : Judg → Prop} {includeEqRw : Bool}
    (hSeal : ConeSealedFrom D i P includeEqRw)
    (hAbs : AbsentQueriesInCone D (k + 1) P)
    {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ)
    (hG : GoalAbsentIn P g) :
    (∀ j₁ j₂ : I, i ≤ j₁ → j₁ ≤ j₂ →
      FHOProgramDerives (compileFiniteHO (D.stage j₁)) D.rank (k + 1) (packHyps H) (packGoal g) →
      FHOProgramDerives (compileFiniteHO (D.stage j₂)) D.rank (k + 1) (packHyps H) (packGoal g)) ∧
    (FHOProgramDerives (compileFiniteHO (D.stage i)) D.rank (k + 1) (packHyps H) (packGoal g) →
      IndColimitDerives D (k + 1) H g ∧
      ∀ j : I, i ≤ j →
        FHOProgramDerives (compileFiniteHO (D.stage j)) D.rank (k + 1) (packHyps H) (packGoal g)) ∧
    (IndColimitDerives D (k + 1) H g ↔
      ∃ j : I, i ≤ j ∧
        FHOProgramDerives (compileFiniteHO (D.stage j)) D.rank (k + 1) (packHyps H) (packGoal g)) := by
  have hAgree : ∀ {Δ : Ctx S} (H' : TheoryHyps S Judg Δ) (q : Judg) (s : S.Srt) (t : Term S Δ s),
      P q →
      (∀ j : I, i ≤ j → (TheoryDerives (D.stage j) k H' (.judg q s t) ↔ TheoryDerives (D.stage i) k H' (.judg q s t))) ∧
      (IndColimitDerives D k H' (.judg q s t) ↔ TheoryDerives (D.stage i) k H' (.judg q s t)) :=
    fun H' q s t hPq => coneSealed_exact_agreement hSeal k H' (.judg q s t) hPq
  have hMonoSrc : ∀ j₁ j₂ : I, i ≤ j₁ → j₁ ≤ j₂ →
      TheoryDerives (D.stage j₁) (k + 1) H g → TheoryDerives (D.stage j₂) (k + 1) H g := by
    intro j₁ j₂ hj₁ h₁₂ ⟨n, hn⟩
    have hj₂ : i ≤ j₂ := le_trans hj₁ h₁₂
    refine ⟨n, theoryDerivesAtN_mono_stage_antiPrev (D.mono h₁₂) (k + 1) P
      (some (fun Δ H' g' => TheoryDerives (D.stage j₁) k (Γ := Δ) H' g'))
      (some (fun Δ H' g' => TheoryDerives (D.stage j₂) k (Γ := Δ) H' g'))
      (fun Δ H' q s t hPq h2 =>
        ((hAgree H' q s t hPq).1 j₁ hj₁).mpr (((hAgree H' q s t hPq).1 j₂ hj₂).mp h2))
      (fun e he p hp => hAbs.eq_absent e ⟨j₁, he⟩ p hp)
      (fun r hr p hp => hAbs.rw_absent r ⟨j₁, hr⟩ p hp)
      (fun inf hinf hRk p hp =>
        hAbs.inf_absent inf ⟨j₁, hinf⟩ (by rwa [D.stage_rank j₁] at hRk) p hp)
      hG hn⟩
  have hToCol : ∀ j : I, i ≤ j →
      TheoryDerives (D.stage j) (k + 1) H g → IndColimitDerives D (k + 1) H g := by
    intro j hij ⟨n, hn⟩
    refine ⟨n, stage_to_colimitAtN_antiPrev D j (k + 1) P
      (some (fun Δ H' g' => TheoryDerives (D.stage j) k (Γ := Δ) H' g'))
      (some (fun Δ H' g' => IndColimitDerives D k (Γ := Δ) H' g'))
      (fun Δ H' q s t hPq hC =>
        ((hAgree H' q s t hPq).1 j hij).mpr ((hAgree H' q s t hPq).2.mp hC))
      (fun e he p hp => hAbs.eq_absent e ⟨j, he⟩ p hp)
      (fun r hr p hp => hAbs.rw_absent r ⟨j, hr⟩ p hp)
      (fun inf hinf hRk p hp => hAbs.inf_absent inf ⟨j, hinf⟩ hRk p hp)
      hG hn⟩
  have hFromCol : IndColimitDerives D (k + 1) H g →
      ∃ j : I, i ≤ j ∧ TheoryDerives (D.stage j) (k + 1) H g := by
    rintro ⟨n, hn⟩
    obtain ⟨j, hij, hj⟩ := ind_compactness_above D i (k + 1) P
      (some (fun Δ H' g' => IndColimitDerives D k (Γ := Δ) H' g'))
      (fun l => some (fun Δ H' g' => TheoryDerives (D.stage l) k (Γ := Δ) H' g'))
      (fun l hil Δ H' q s t hPq =>
        (hAgree H' q s t hPq).2.trans ((hAgree H' q s t hPq).1 l hil).symm)
      hAbs.eq_absent hAbs.rw_absent hAbs.inf_absent hG hn
    exact ⟨j, hij, ⟨n, hj⟩⟩
  have hMonoFHO : ∀ j₁ j₂ : I, i ≤ j₁ → j₁ ≤ j₂ →
      FHOProgramDerives (compileFiniteHO (D.stage j₁)) D.rank (k + 1) (packHyps H) (packGoal g) →
      FHOProgramDerives (compileFiniteHO (D.stage j₂)) D.rank (k + 1) (packHyps H) (packGoal g) := by
    intro j₁ j₂ hj₁ h₁₂ h1
    rw [← D.stage_rank j₁] at h1
    rw [← D.stage_rank j₂]
    exact (compileFiniteHO_adequate (D.stage j₂) (k + 1) H g).mpr
      (hMonoSrc j₁ j₂ hj₁ h₁₂ ((compileFiniteHO_adequate (D.stage j₁) (k + 1) H g).mp h1))
  refine ⟨hMonoFHO, ?_, ?_⟩
  · intro hi
    refine ⟨?_, fun j hij => hMonoFHO i j (le_refl i) hij hi⟩
    rw [← D.stage_rank i] at hi
    exact hToCol i (le_refl i) ((compileFiniteHO_adequate (D.stage i) (k + 1) H g).mp hi)
  · constructor
    · intro hCol
      obtain ⟨j, hij, hj⟩ := hFromCol hCol
      refine ⟨j, hij, ?_⟩
      rw [← D.stage_rank j]
      exact (compileFiniteHO_adequate (D.stage j) (k + 1) H g).mpr hj
    · rintro ⟨j, hij, hj⟩
      rw [← D.stage_rank j] at hj
      exact hToCol j hij ((compileFiniteHO_adequate (D.stage j) (k + 1) H g).mp hj)

/-- **Exact Sealed-Stage Lifting Theorem (`ind_stratified_sealed_lifting`)**:
If lower stratum `k` is sealed from stage `i` onward (`StratumSealedFrom D i k`), then
for EVERY goal `g` at stratum `k + 1` (positive judgments, equations, rewrites, AND
negative `absent q` verdicts with `D.rank q ≤ k`):
1. Compiled verdicts in `compileFiniteHO (D.stage i)` are 100% sound and stable across ALL
   later stages `j ≥ i` and in `indColimit D`;
2. Every colimit derivation at stratum `k + 1` factors through a finite stage `j ≥ i` via
   `compileFiniteHO (D.stage j)`. -/
theorem ind_stratified_sealed_lifting {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    [DecidableEq S.Srt] [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    {D : IndStageSystem I S Judg} {i : I} {k : ℕ}
    (hSeal : StratumSealedFrom D i k)
    {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ)
    (hG : GoalAbsentIn (fun q => D.rank q ≤ k) g) :
    (∀ j₁ j₂ : I, i ≤ j₁ → j₁ ≤ j₂ →
      FHOProgramDerives (compileFiniteHO (D.stage j₁)) D.rank (k + 1) (packHyps H) (packGoal g) →
      FHOProgramDerives (compileFiniteHO (D.stage j₂)) D.rank (k + 1) (packHyps H) (packGoal g)) ∧
    (FHOProgramDerives (compileFiniteHO (D.stage i)) D.rank (k + 1) (packHyps H) (packGoal g) →
      IndColimitDerives D (k + 1) H g ∧
      ∀ j : I, i ≤ j →
        FHOProgramDerives (compileFiniteHO (D.stage j)) D.rank (k + 1) (packHyps H) (packGoal g)) ∧
    (IndColimitDerives D (k + 1) H g ↔
      ∃ j : I, i ≤ j ∧
        FHOProgramDerives (compileFiniteHO (D.stage j)) D.rank (k + 1) (packHyps H) (packGoal g)) :=
  ind_cone_sealed_lifting (stratumSealed_to_coneSealed hSeal)
    (absentQueriesInCone_of_stratified D k) H g hG

/-- Exact contrapositive for cone sealing: if a stage-`i` negative verdict `absent q s t`
breaks at some later stage `j ≥ i` (or in the colimit), then NO dependency cone containing
`q` is sealed from stage `i` onward! -/
theorem cone_unsealed_of_refuted_absent {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D : IndStageSystem I S Judg} {i : I} {k : ℕ} {Γ : Ctx S}
    {H : TheoryHyps S Judg Γ} {q : Judg} {s : S.Srt} {t : Term S Γ s}
    (hAbsI : TheoryDerives (D.stage i) (k + 1) H (.absent q s t))
    (hRefuted : (∃ j : I, i ≤ j ∧ ¬ TheoryDerives (D.stage j) (k + 1) H (.absent q s t)) ∨
                ¬ IndColimitDerives D (k + 1) H (.absent q s t)) :
    ∀ (P : Judg → Prop) (includeEqRw : Bool), P q → ¬ ConeSealedFrom D i P includeEqRw := by
  intro P includeEqRw hPq hSeal
  have hAgree := coneSealed_exact_agreement hSeal (k + 1) H (.absent q s t) hPq
  rcases hRefuted with ⟨j, hij, hNotJ⟩ | hNotCol
  · exact hNotJ ((hAgree.1 j hij).mpr hAbsI)
  · exact hNotCol (hAgree.2.mpr hAbsI)

/-- **Exact Failure of Sealing Witness (`unsealed_of_refuted_absent`)**:
If a stage-`i` negative verdict `absent q s t` at stratum `k + 1` is refuted at some later
stage `j ≥ i` or in `indColimit D`, then stratum `k` is NOT sealed from stage `i` onward! -/
theorem unsealed_of_refuted_absent {I : Type} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D : IndStageSystem I S Judg} {i : I} {k : ℕ} {Γ : Ctx S}
    {H : TheoryHyps S Judg Γ} {q : Judg} {s : S.Srt} {t : Term S Γ s}
    (hAbsI : TheoryDerives (D.stage i) (k + 1) H (.absent q s t))
    (hRefuted : (∃ j : I, i ≤ j ∧ ¬ TheoryDerives (D.stage j) (k + 1) H (.absent q s t)) ∨
                ¬ IndColimitDerives D (k + 1) H (.absent q s t)) :
    ¬ StratumSealedFrom D i k := by
  intro hSeal
  have hRk : D.rank q ≤ k := by
    obtain ⟨n, hn⟩ := hAbsI
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hG : TheoryGoal.absent (S := S) q s t = g at hn
        cases hn with
        | absentRule _ hLt _ =>
            cases hG
            rw [D.stage_rank i] at hLt
            exact Nat.lt_succ_iff.mp hLt
        | _ => cases hG
  exact cone_unsealed_of_refuted_absent hAbsI hRefuted (fun r => D.rank r ≤ k) true hRk
    (stratumSealed_to_coneSealed hSeal)

end ConeAndStratumSealing

/-! ### Negative Separating Theorem: `absent` Breaks Unfiltered `Ind`-Colimit Monotonicity -/

section UnsealedCounterexample

/-- Single-constant signature `atomSig` with unit sort `()` and one constant `c`. -/
inductive AtomOp : Type where
  | c
  deriving DecidableEq

instance : Fintype AtomOp where
  elems := {.c}
  complete x := by cases x; simp

def atomSig : Signature where
  Srt := Unit
  Op _ := AtomOp
  arity _ := []

instance : DecidableEq atomSig.Srt := inferInstanceAs (DecidableEq Unit)
instance : Fintype atomSig.Srt := inferInstanceAs (Fintype Unit)
instance (s : atomSig.Srt) : Fintype (atomSig.Op s) := inferInstanceAs (Fintype AtomOp)

/-- The constant `c` at arbitrary ambient context `Γ`. -/
def atomC {Γ : Ctx atomSig} : Term atomSig Γ () :=
  .op .c .nil

/-- Two-judgment signature `p` (stratum `0`) and `q` (stratum `1`). -/
inductive NegJudg : Type where
  | p | q
  deriving DecidableEq

instance : Fintype NegJudg where
  elems := {.p, .q}
  complete x := by cases x <;> simp

/-- Unary slot pattern `X` for `atomSig`. -/
def atomSlotMeta : Term (withMetas atomSig [([], ())]) [] () :=
  .op (.inr (.mk ⟨0, by decide⟩)) .nil

theorem atomSlotMeta_miller : IsMillerPattern atomSlotMeta :=
  ⟨RenInj.empty [], fun _ v => nomatch v⟩

theorem atomSlotMeta_linear : IsLinearTerm atomSlotMeta := fun i => by
  fin_cases i; decide

theorem atomSlotMeta_allMetas : ∀ i : Fin ([([], ())] : List (MetaArity atomSig)).length,
    0 < metaCount i atomSlotMeta := fun i => by
  fin_cases i; decide

/-- Inference rule `q(X) ← absent p(X)` (`rank p = 0 < 1 = rank q`). -/
def negQRule : HOInferenceRule atomSig NegJudg where
  head := .q
  metas := [([], ())]
  sort := ()
  lhs := atomSlotMeta
  premises := [.absent .p () atomSlotMeta]
  lhsMiller := atomSlotMeta_miller
  lhsLinear := atomSlotMeta_linear
  lhsAllMetas := atomSlotMeta_allMetas

/-- Ground fact rule `p(X) ←` at stratum `0`. -/
def negPFactRule : HOInferenceRule atomSig NegJudg where
  head := .p
  metas := [([], ())]
  sort := ()
  lhs := atomSlotMeta
  premises := []
  lhsMiller := atomSlotMeta_miller
  lhsLinear := atomSlotMeta_linear
  lhsAllMetas := atomSlotMeta_allMetas

def negRank : NegJudg → ℕ
  | .p => 0
  | .q => 1

/-- Stage 0: has `q(X) ← absent p(X)` and NO clause for `p`. -/
def unsealedStage0 : FiniteHOTheory atomSig NegJudg where
  rank := negRank
  equations := []
  rewrites := []
  inferences := [negQRule]
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    simp only [List.mem_singleton] at hinf; subst hinf
    cases hp with
    | head => simp [PremiseStratified, negQRule, negRank]
    | tail _ h => cases h

/-- Stage 1: keeps `q(X) ← absent p(X)` and adds `p(X) ←`. -/
def unsealedStage1 : FiniteHOTheory atomSig NegJudg where
  rank := negRank
  equations := []
  rewrites := []
  inferences := [negQRule, negPFactRule]
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hinf
    rcases hinf with rfl | rfl
    · cases hp with
      | head => simp [PremiseStratified, negQRule, negRank]
      | tail _ h => cases h
    · cases hp

/-- Directed 2-stage system over `Fin 2` (`0 ≤ 1`) demonstrating non-monotonicity of
unsealed `absent`. -/
def unsealedIndSystem : IndStageSystem (Fin 2) atomSig NegJudg where
  rank := negRank
  stage i := match i.1 with | 0 => unsealedStage0 | _ => unsealedStage1
  stage_rank i := by fin_cases i <;> rfl
  mono {i j} hij := by
    fin_cases i <;> fin_cases j
    · exact StageIncludes.refl unsealedStage0
    · exact
        { rank_eq := rfl
          eq_sub := fun _ h => nomatch h
          rw_sub := fun _ h => nomatch h
          inf_sub := fun inf hinf => by
            simp only [unsealedStage0, unsealedStage1, List.mem_singleton] at hinf ⊢
            subst hinf; simp }
    · exact absurd hij (by decide)
    · exact StageIncludes.refl unsealedStage1

/-- Closed assignment sending metavariable `0` to `atomC`. -/
def bodyAtomC : ContextualAssignment atomSig [([], ())] [] :=
  fun i => Fin.cases (motive := fun j => Term atomSig (([([], ())].get j).1 ++ []) (([([], ())].get j).2))
    atomC (fun j => Fin.elim0 j) i

theorem no_hypLookup_empty {S : Signature} {Judg : Type}
    (T : FiniteHOTheory S Judg) (k : ℕ)
    (prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (n : ℕ) {Γ : Ctx S} (j : Judg) (s : S.Srt) (t : Term S Γ s) :
    ¬ TheoryDerivesAtN T k prevD n [] (.hypLookup j s t) := by
  intro h
  cases n with
  | zero => exact False.elim h
  | succ m =>
      generalize hH : ([] : TheoryHyps S Judg Γ) = H0 at h
      generalize hG : TheoryGoal.hypLookup (S := S) j s t = G at h
      cases h with
      | hypHit => cases hH
      | hypSkip _ => cases hH
      | _ => cases hG

theorem no_colimit_hypLookup_empty {S : Signature} {Judg : Type}
    (C : ColimitHOTheory S Judg) (k : ℕ)
    (prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (n : ℕ) {Γ : Ctx S} (j : Judg) (s : S.Srt) (t : Term S Γ s) :
    ¬ ColimitTheoryDerivesAtN C k prevD n [] (.hypLookup j s t) := by
  intro h
  cases n with
  | zero => exact False.elim h
  | succ m =>
      generalize hH : ([] : TheoryHyps S Judg Γ) = H0 at h
      generalize hG : TheoryGoal.hypLookup (S := S) j s t = G at h
      cases h with
      | hypHit => cases hH
      | hypSkip _ => cases hH
      | _ => cases hG

/-- **Negative Separating Theorem (`ind_absent_breaks_colimit_monotonicity`)**:
In the 2-stage directed system `unsealedIndSystem` (`Stage0 ≤ Stage1`):
1. At `Stage0`, `compileFiniteHO (stage 0)` derives BOTH `absent p(c)` and `q(c)`;
2. At `Stage1`, `compileFiniteHO (stage 1)` derives `p(c)` at stratum `0`, REFUTING BOTH
   `absent p(c)` and `q(c)` at stratum `1`;
3. In `indColimit unsealedIndSystem`, `p(c)` holds at stratum `0` while BOTH `absent p(c)`
   and `q(c)` are REFUTED at stratum `1`;
4. Consequently `¬ StratumSealedFrom unsealedIndSystem 0 0` (witnessed directly via
   `unsealed_of_refuted_absent`) and `absent` verdicts do NOT commute with unfiltered `Ind`
   colimits! -/
theorem ind_absent_breaks_colimit_monotonicity :
    FHOProgramDerives (compileFiniteHO (unsealedIndSystem.stage 0)) unsealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.absent .p () atomC)) ∧
    FHOProgramDerives (compileFiniteHO (unsealedIndSystem.stage 0)) unsealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC)) ∧
    FHOProgramDerives (compileFiniteHO (unsealedIndSystem.stage 1)) unsealedIndSystem.rank 0
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .p () atomC)) ∧
    (¬ FHOProgramDerives (compileFiniteHO (unsealedIndSystem.stage 1)) unsealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.absent .p () atomC))) ∧
    (¬ FHOProgramDerives (compileFiniteHO (unsealedIndSystem.stage 1)) unsealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC))) ∧
    IndColimitDerives unsealedIndSystem 0 (Γ := []) [] (.judg .p () atomC) ∧
    (¬ IndColimitDerives unsealedIndSystem 1 (Γ := []) [] (.absent .p () atomC)) ∧
    (¬ IndColimitDerives unsealedIndSystem 1 (Γ := []) [] (.judg .q () atomC)) ∧
    ¬ StratumSealedFrom unsealedIndSystem 0 0 := by
  have hNoP0 : ¬ TheoryDerives (unsealedIndSystem.stage 0) 0 (Γ := []) [] (.judg .p () atomC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps atomSig NegJudg []) = H0 at hn
        generalize hG : TheoryGoal.judg (S := atomSig) NegJudg.p () (atomC (Γ := [])) = G at hn
        cases hn with
        | hypStart hLk =>
            cases hG; subst hH
            exact no_hypLookup_empty (unsealedIndSystem.stage 0) 0 none m NegJudg.p () atomC hLk
        | infRule hinf _ _ _ =>
            change _ ∈ unsealedStage0.inferences at hinf
            simp only [unsealedStage0, List.mem_singleton] at hinf
            subst hinf
            simp only [negQRule] at hG; cases hG
        | _ => cases hG
  have hAbs0Src : TheoryDerives (unsealedIndSystem.stage 0) 1 (Γ := []) [] (.absent .p () atomC) :=
    ⟨1, TheoryStep.absentRule rfl (by decide) hNoP0⟩
  have hQ0Src : TheoryDerives (unsealedIndSystem.stage 0) 1 (Γ := []) [] (.judg .q () atomC) := by
    refine ⟨2, TheoryStep.infRule (T := unsealedIndSystem.stage 0) (k := 1)
      (prevD := some (fun Δ H' g' => TheoryDerives (unsealedIndSystem.stage 0) 0 (Γ := Δ) H' g'))
      (D := TheoryDerivesAtN (unsealedIndSystem.stage 0) 1
        (some (fun Δ H' g' => TheoryDerives (unsealedIndSystem.stage 0) 0 (Γ := Δ) H' g')) 1)
      (H := []) (inf := negQRule) (by simp [unsealedIndSystem, unsealedStage0])
      (by decide) bodyAtomC (fun p hp => ?_)⟩
    cases hp with
    | head => exact TheoryStep.absentRule rfl (by decide) hNoP0
    | tail _ h => cases h
  have hP1Src : TheoryDerives (unsealedIndSystem.stage 1) 0 (Γ := []) [] (.judg .p () atomC) :=
    ⟨1, TheoryStep.infRule (T := unsealedIndSystem.stage 1) (k := 0) (prevD := none)
      (D := TheoryDerivesAtN (unsealedIndSystem.stage 1) 0 none 0)
      (H := []) (inf := negPFactRule) (by simp [unsealedIndSystem, unsealedStage1])
      (by decide) bodyAtomC (fun _ h => nomatch h)⟩
  have hNoAbs1Src : ¬ TheoryDerives (unsealedIndSystem.stage 1) 1 (Γ := []) [] (.absent .p () atomC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps atomSig NegJudg []) = H0 at hn
        generalize hG : TheoryGoal.absent (S := atomSig) NegJudg.p () (atomC (Γ := [])) = G at hn
        cases hn with
        | absentRule hPEq _ hNot =>
            cases hG; subst hH; cases hPEq
            exact hNot hP1Src
        | _ => cases hG
  have hNoQ1Src : ¬ TheoryDerives (unsealedIndSystem.stage 1) 1 (Γ := []) [] (.judg .q () atomC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps atomSig NegJudg []) = H0 at hn
        generalize hT : (atomC (Γ := [])) = t0 at hn
        generalize hG : TheoryGoal.judg (S := atomSig) NegJudg.q () t0 = G at hn
        cases hn with
        | hypStart hLk =>
            cases hG; subst hH
            exact no_hypLookup_empty (unsealedIndSystem.stage 1) 1 _ m NegJudg.q () _ hLk
        | infRule hinf _ body hPrems =>
            change _ ∈ unsealedStage1.inferences at hinf
            simp only [unsealedStage1, List.mem_cons, List.not_mem_nil, or_false] at hinf
            rcases hinf with rfl | rfl
            · cases hG; subst hH
              have hPrem := hPrems (.absent .p () atomSlotMeta) List.mem_cons_self
              simp only [PremiseEval] at hPrem
              have hEqT : instAt body (Ξ := []) atomSlotMeta = atomC := hT.symm
              rw [hEqT] at hPrem
              exact hNoAbs1Src ⟨m, hPrem⟩
            · simp only [negPFactRule] at hG; cases hG
        | _ => cases hG
  have hPCol : IndColimitDerives unsealedIndSystem 0 (Γ := []) [] (.judg .p () atomC) :=
    stage_to_indColimit_zero unsealedIndSystem 1 hP1Src
  have hNoAbsCol : ¬ IndColimitDerives unsealedIndSystem 1 (Γ := []) [] (.absent .p () atomC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps atomSig NegJudg []) = H0 at hn
        generalize hG : TheoryGoal.absent (S := atomSig) NegJudg.p () (atomC (Γ := [])) = G at hn
        cases hn with
        | absentRule hPEq _ hNot =>
            cases hG; subst hH; cases hPEq
            exact hNot hPCol
        | _ => cases hG
  have hNoQCol : ¬ IndColimitDerives unsealedIndSystem 1 (Γ := []) [] (.judg .q () atomC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps atomSig NegJudg []) = H0 at hn
        generalize hT : (atomC (Γ := [])) = t0 at hn
        generalize hG : TheoryGoal.judg (S := atomSig) NegJudg.q () t0 = G at hn
        cases hn with
        | hypStart hLk =>
            cases hG; subst hH
            exact no_colimit_hypLookup_empty (indColimit unsealedIndSystem) 1 _ m NegJudg.q () _ hLk
        | infRule hinf _ body hPrems =>
            rename_i inf _
            rcases hinf with ⟨i, hi⟩
            have hOr : inf = negQRule ∨ inf = negPFactRule := by
              fin_cases i
              · change _ ∈ unsealedStage0.inferences at hi
                simp only [unsealedStage0, List.mem_singleton] at hi
                exact Or.inl hi
              · change _ ∈ unsealedStage1.inferences at hi
                simp only [unsealedStage1, List.mem_cons, List.not_mem_nil, or_false] at hi
                exact hi
            rcases hOr with hEq | hEq
            · subst hEq; cases hG; subst hH
              have hPrem := hPrems (.absent .p () atomSlotMeta) List.mem_cons_self
              simp only [PremiseEval] at hPrem
              have hEqT : instAt body (Ξ := []) atomSlotMeta = atomC := hT.symm
              rw [hEqT] at hPrem
              exact hNoAbsCol ⟨m, hPrem⟩
            · subst hEq; simp only [negPFactRule] at hG; cases hG
        | _ => cases hG
  have hUnsealed : ¬ StratumSealedFrom unsealedIndSystem 0 0 :=
    unsealed_of_refuted_absent hAbs0Src (Or.inr hNoAbsCol)
  exact ⟨(compileFiniteHO_adequate (unsealedIndSystem.stage 0) 1 [] _).mpr hAbs0Src,
         (compileFiniteHO_adequate (unsealedIndSystem.stage 0) 1 [] _).mpr hQ0Src,
         (compileFiniteHO_adequate (unsealedIndSystem.stage 1) 0 [] _).mpr hP1Src,
         fun h => hNoAbs1Src ((compileFiniteHO_adequate (unsealedIndSystem.stage 1) 1 [] _).mp h),
         fun h => hNoQ1Src ((compileFiniteHO_adequate (unsealedIndSystem.stage 1) 1 [] _).mp h),
         hPCol, hNoAbsCol, hNoQCol, hUnsealed⟩

end UnsealedCounterexample

end IndNegationAuthority

/-! ## Section 3: Two-Step Factorisation of Stage Witnesses (`StageWitnessQuotient`) -/

namespace StageWitnessQuotient

section LabelSymmetryGroup

variable {O V : Type}

/-- The **label-preserving live-occurrence symmetry subgroup** of `Equiv.Perm O`:
all bijections of occurrence identifiers preserving every row's value label. -/
def labelSymSubgroup (label : O → V) : Subgroup (Equiv.Perm O) where
  carrier := { π : Equiv.Perm O | ∀ o : O, label (π o) = label o }
  mul_mem' {π σ} hπ hσ o := by
    change label (π (σ o)) = label o
    rw [hπ, hσ]
  one_mem' _ := rfl
  inv_mem' {π} hπ o := by
    have h := hπ (π⁻¹ o)
    simpa using h.symm

/-- Type of label-preserving live-occurrence symmetries, automatically inheriting `Group`,
`Fintype`, and `DecidableEq` instances as a subgroup of `Equiv.Perm O`. -/
abbrev LabelSym (label : O → V) : Type :=
  labelSymSubgroup label

theorem labelSym_apply (label : O → V) (π : LabelSym label) (o : O) :
    label (π.1 o) = label o :=
  π.2 o

/-- Any two `Nodup` occurrence lists with identical row-value images are related by some
label-preserving live-occurrence symmetry `π : LabelSym label`. -/
theorem exists_labelSym_map_eq [DecidableEq O] (label : O → V) :
    ∀ (xs ys : List O), xs.Nodup → ys.Nodup → xs.map label = ys.map label →
      ∃ π : LabelSym label, xs.map π.1 = ys
  | [], [], _, _, _ => ⟨1, rfl⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, hdx, hdy, hMap => by
      obtain ⟨hHead, hTail⟩ := List.cons.inj hMap
      obtain ⟨π, hMapped⟩ := exists_labelSym_map_eq label xs ys
        (List.nodup_cons.mp hdx).2 (List.nodup_cons.mp hdy).2 hTail
      let τ : Equiv.Perm O := Equiv.swap (π.1 x) y
      have hτLabel : ∀ o : O, label (τ o) = label o := by
        intro o
        by_cases h1 : o = π.1 x
        · subst h1
          simp only [τ, Equiv.swap_apply_left]
          rw [π.2 x, hHead]
        · by_cases h2 : o = y
          · subst h2
            simp only [τ, Equiv.swap_apply_right]
            rw [π.2 x, hHead]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      let σ : LabelSym label :=
        ⟨π.1.trans τ, fun o => by
          change label (τ (π.1 o)) = label o
          rw [hτLabel, π.2 o]⟩
      refine ⟨σ, ?_⟩
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · change τ (π.1 x) = y
        exact Equiv.swap_apply_left (π.1 x) y
      · rw [← hMapped]
        change xs.map (fun o => τ (π.1 o)) = xs.map π.1
        apply List.map_congr_left
        intro o ho
        apply Equiv.swap_apply_of_ne_of_ne
        · intro hEq
          exact (List.nodup_cons.mp hdx).1 (π.1.injective hEq ▸ ho)
        · intro hEq
          have hyIn : y ∈ ys := hMapped ▸ List.mem_map.mpr ⟨o, ho, hEq⟩
          exact (List.nodup_cons.mp hdy).1 hyIn

end LabelSymmetryGroup

section TwoStepFactorisation

variable {O V R S : Type}

/-- An occurrence-sensitive stage firing selecting a rule/branch `rule : R`, an ordered list
of distinct live occurrence IDs `taken : List O`, and producing a higher-order successor
state `target : S`. -/
@[ext]
structure OccFiring (O R S : Type) where
  rule : R
  taken : List O
  taken_nodup : taken.Nodup
  target : S

/-- The multiset of row values remaining live after consuming `taken`. -/
def remainingBag [Fintype O] [DecidableEq O] (label : O → V) (taken : List O) : Multiset V :=
  (Finset.univ \ taken.toFinset).val.map label

/-- Label-preserving occurrence permutations preserve the remaining live value multiset
identically! Thus any multiset-level successor function is automatically `LabelSym`-invariant. -/
theorem remainingBag_map_labelSym [Fintype O] [DecidableEq O] (label : O → V)
    (π : LabelSym label) (taken : List O) :
    remainingBag label (taken.map π.1) = remainingBag label taken := by
  unfold remainingBag
  have hFinset : Finset.univ \ (taken.map π.1).toFinset =
      (Finset.univ \ taken.toFinset).map π.1.toEmbedding := by
    ext o
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map,
      Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hNot
      refine ⟨π.1⁻¹ o, ?_, π.1.apply_symm_apply o⟩
      intro hIn
      exact hNot ⟨π.1⁻¹ o, hIn, π.1.apply_symm_apply o⟩
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
      exact hx (π.1.injective hEq ▸ hy)
  rw [hFinset, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun o _ => π.2 o

/-- Action of `LabelSym label` on `OccFiring O R S`: permutes taken occurrence IDs while
preserving `rule`, matched value list `taken.map label`, and `target`. -/
def actOccFiring {label : O → V} (π : LabelSym label) (f : OccFiring O R S) : OccFiring O R S where
  rule := f.rule
  taken := f.taken.map π.1
  taken_nodup := f.taken_nodup.map π.1.injective
  target := f.target

instance instMulActionOccFiring (label : O → V) :
    MulAction (LabelSym label) (OccFiring O R S) where
  smul := actOccFiring
  one_smul f := OccFiring.ext rfl (List.map_id f.taken) rfl
  mul_smul π σ f := OccFiring.ext rfl
    (by
      change f.taken.map (fun o => π.1 (σ.1 o)) = (f.taken.map σ.1).map π.1
      rw [List.map_map]; rfl) rfl

theorem actOccFiring_map_label {label : O → V} (π : LabelSym label) (f : OccFiring O R S) :
    (π • f).taken.map label = f.taken.map label := by
  change (f.taken.map π.1).map label = f.taken.map label
  rw [List.map_map]
  exact List.map_congr_left fun o _ => π.2 o

/-- A stage firing configuration: a row-value labelling `label : O → V` together with a
`LabelSym`-invariant enabledness predicate `Valid` on `OccFiring O R S`. -/
structure StageFiringSystem (O V R S : Type) where
  label : O → V
  Valid : OccFiring O R S → Prop
  valid_smul : ∀ (π : LabelSym label) (f : OccFiring O R S), Valid f → Valid (π • f)

/-- Enabled occurrence-sensitive firings of stage `M`. -/
abbrev ValidFiring (M : StageFiringSystem O V R S) : Type :=
  { f : OccFiring O R S // M.Valid f }

instance instMulActionValidFiring (M : StageFiringSystem O V R S) :
    MulAction (LabelSym M.label) (ValidFiring M) where
  smul π f := ⟨π • f.1, M.valid_smul π f.1 f.2⟩
  one_smul f := Subtype.ext (one_smul (LabelSym M.label) f.1)
  mul_smul π σ f := Subtype.ext (mul_smul π σ f.1)

/-- The orbit setoid on enabled stage firings induced by `LabelSym M.label`. -/
def labelSymSetoid (M : StageFiringSystem O V R S) : Setoid (ValidFiring M) :=
  MulAction.orbitRel (LabelSym M.label) (ValidFiring M)

/-- Value-level proof trees: enabled occurrence-sensitive firings modulo identical-value
live-occurrence permutations (`LabelSym M.label`). -/
abbrev ProofTree (M : StageFiringSystem O V R S) : Type :=
  Quotient (labelSymSetoid M)

/-- Step 1 of the factorisation: project an occurrence-sensitive firing to its value-level
proof tree (forgetting identical-value occurrence IDs while keeping rule, matched value
sequence, and target identity). -/
def toProofTree (M : StageFiringSystem O V R S) : ValidFiring M → ProofTree M :=
  Quotient.mk (labelSymSetoid M)

/-- Direct HO successor state of an occurrence-sensitive firing. -/
def firingTarget (M : StageFiringSystem O V R S) (f : ValidFiring M) : S :=
  f.1.target

/-- Step 2 of the factorisation: extract the HO successor state from a value-level proof
tree (well-defined because `LabelSym` fixes `target`). -/
def proofTreeTarget (M : StageFiringSystem O V R S) : ProofTree M → S :=
  Quotient.lift (firingTarget M) (by
    intro f g h
    rcases h with ⟨π, hEq⟩
    change f.1.target = g.1.target
    rw [← hEq]
    rfl)

/-- Value-level signature `(rule, taken.map label)` extracted cleanly from a proof tree. -/
def proofTreeSignature (M : StageFiringSystem O V R S) : ProofTree M → R × List V :=
  Quotient.lift (fun f => (f.1.rule, f.1.taken.map M.label)) (by
    intro f g h
    rcases h with ⟨π, hEq⟩
    rw [← hEq]
    exact Prod.ext rfl (actOccFiring_map_label π g.1))

/-- **Two-Step Factorisation Theorem (`two_step_factorisation`)**:
The map from occurrence-sensitive firings to HO successor states factors strictly through
value-level proof trees: `firingTarget M = proofTreeTarget M ∘ toProofTree M`. -/
theorem two_step_factorisation (M : StageFiringSystem O V R S) :
    firingTarget M = proofTreeTarget M ∘ toProofTree M :=
  rfl

theorem proofTreeTarget_toProofTree (M : StageFiringSystem O V R S) (f : ValidFiring M) :
    proofTreeTarget M (toProofTree M f) = firingTarget M f :=
  rfl

/-- **Exact Characterization of Value-Level Proof Trees (`labelSymSetoid_iff`)**:
Two enabled occurrence-sensitive firings represent the same value-level proof tree iff they
select the same rule, match the same ordered list of row values, and produce the same target
successor state. -/
theorem labelSymSetoid_iff [DecidableEq O] (M : StageFiringSystem O V R S)
    (f g : ValidFiring M) :
    toProofTree M f = toProofTree M g ↔
      f.1.rule = g.1.rule ∧ f.1.taken.map M.label = g.1.taken.map M.label ∧
      f.1.target = g.1.target := by
  constructor
  · intro hQ
    obtain ⟨π, hEq⟩ := Quotient.exact hQ
    rw [← hEq]
    exact ⟨rfl, actOccFiring_map_label π g.1, rfl⟩
  · rintro ⟨hRule, hVals, hTgt⟩
    obtain ⟨π, hMap⟩ := exists_labelSym_map_eq M.label g.1.taken f.1.taken
      g.1.taken_nodup f.1.taken_nodup hVals.symm
    apply Quotient.sound
    refine ⟨π, Subtype.ext ?_⟩
    exact OccFiring.ext hRule.symm hMap hTgt.symm

/-! ### Orbit-Stabilizer Fiber Cardinality (`fiber_card_eq_orbit_index`) -/

/-- The fiber of `toProofTree M` over the proof tree of `f`. -/
abbrev Fiber (M : StageFiringSystem O V R S) (f : ValidFiring M) : Type :=
  { g : ValidFiring M // toProofTree M g = toProofTree M f }

/-- The stabilizer subgroup of `f` under `LabelSym M.label`. -/
abbrev Stab (M : StageFiringSystem O V R S) (f : ValidFiring M) : Subgroup (LabelSym M.label) :=
  MulAction.stabilizer (LabelSym M.label) f

/-- Canonical bijection between the proof-tree fiber of `f` and its `LabelSym`-orbit. -/
def fiberEquivOrbit (M : StageFiringSystem O V R S) (f : ValidFiring M) :
    Fiber M f ≃ MulAction.orbit (LabelSym M.label) f where
  toFun x := ⟨x.1, Quotient.exact x.2⟩
  invFun y := ⟨y.1, Quotient.sound y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Orbit-Stabilizer Fiber Cardinality Theorem (`fiber_card_eq_orbit_index`)**:
For any enabled firing `f` of a finite stage configuration `M`:
1. The cardinality of the fiber `{ g | toProofTree g = toProofTree f }` equals the
   `LabelSym`-orbit cardinality `Fintype.card (MulAction.orbit (LabelSym M.label) f)`;
2. The exact orbit-stabilizer equation holds:
   `Fintype.card (Fiber M f) * Fintype.card (Stab M f) = Fintype.card (LabelSym M.label)`. -/
theorem fiber_card_eq_orbit_index (M : StageFiringSystem O V R S) (f : ValidFiring M)
    [Fintype (LabelSym M.label)] [Fintype (Fiber M f)]
    [Fintype (MulAction.orbit (LabelSym M.label) f)] [Fintype (Stab M f)] :
    Fintype.card (Fiber M f) = Fintype.card (MulAction.orbit (LabelSym M.label) f) ∧
    Fintype.card (Fiber M f) * Fintype.card (Stab M f) = Fintype.card (LabelSym M.label) := by
  have hEq : Fintype.card (Fiber M f) = Fintype.card (MulAction.orbit (LabelSym M.label) f) :=
    Fintype.card_congr (fiberEquivOrbit M f)
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group (LabelSym M.label) f

end TwoStepFactorisation

/-! ### Stage Inclusion Preservation -/

section StageInclusionPreservation

variable {O₁ O₂ V R S : Type}

/-- Transport an occurrence-sensitive firing along an injective stage inclusion `ι : O₁ ↪ O₂`. -/
def mapOccFiring (ι : O₁ ↪ O₂) (f : OccFiring O₁ R S) : OccFiring O₂ R S where
  rule := f.rule
  taken := f.taken.map ι
  taken_nodup := f.taken_nodup.map ι.injective
  target := f.target

/-- A value-preserving, validity-preserving injective stage map `M₁ ↪ M₂`. -/
structure StageMap (M₁ : StageFiringSystem O₁ V R S) (M₂ : StageFiringSystem O₂ V R S) where
  emb : O₁ ↪ O₂
  label_eq : ∀ o : O₁, M₂.label (emb o) = M₁.label o
  valid_map : ∀ f : OccFiring O₁ R S, M₁.Valid f → M₂.Valid (mapOccFiring emb f)

/-- Induced map on enabled occurrence-sensitive firings. -/
def mapValidFiring {M₁ : StageFiringSystem O₁ V R S} {M₂ : StageFiringSystem O₂ V R S}
    (φ : StageMap M₁ M₂) (f : ValidFiring M₁) : ValidFiring M₂ :=
  ⟨mapOccFiring φ.emb f.1, φ.valid_map f.1 f.2⟩

/-- Injective stage maps preserve distinctness of occurrence-sensitive firings (distinct
occurrence-sensitive ordinals stay distinct). -/
theorem mapValidFiring_injective {M₁ : StageFiringSystem O₁ V R S}
    {M₂ : StageFiringSystem O₂ V R S} (φ : StageMap M₁ M₂) :
    Function.Injective (mapValidFiring φ) := by
  intro f g hEq
  have hVal : mapOccFiring φ.emb f.1 = mapOccFiring φ.emb g.1 := congrArg Subtype.val hEq
  have hRule : f.1.rule = g.1.rule := congrArg (OccFiring.rule (O := O₂)) hVal
  have hTgt : f.1.target = g.1.target := congrArg (OccFiring.target (O := O₂)) hVal
  have hTaken : f.1.taken.map φ.emb = g.1.taken.map φ.emb := congrArg (OccFiring.taken (O := O₂)) hVal
  exact Subtype.ext (OccFiring.ext hRule (List.map_injective_iff.mpr φ.emb.injective hTaken) hTgt)

theorem mapValidFiring_map_label {M₁ : StageFiringSystem O₁ V R S}
    {M₂ : StageFiringSystem O₂ V R S} (φ : StageMap M₁ M₂) (f : ValidFiring M₁) :
    (mapValidFiring φ f).1.taken.map M₂.label = f.1.taken.map M₁.label := by
  change (f.1.taken.map φ.emb).map M₂.label = f.1.taken.map M₁.label
  rw [List.map_map]
  exact List.map_congr_left fun o _ => φ.label_eq o

/-- Induced well-defined map on value-level proof trees `ProofTree M₁ → ProofTree M₂`. -/
def mapProofTree [DecidableEq O₁] [DecidableEq O₂]
    {M₁ : StageFiringSystem O₁ V R S} {M₂ : StageFiringSystem O₂ V R S}
    (φ : StageMap M₁ M₂) : ProofTree M₁ → ProofTree M₂ :=
  Quotient.lift (fun f => toProofTree M₂ (mapValidFiring φ f)) (by
    intro f g h
    have hEq := (labelSymSetoid_iff M₁ f g).mp (Quotient.sound h)
    refine (labelSymSetoid_iff M₂ (mapValidFiring φ f) (mapValidFiring φ g)).mpr ?_
    refine ⟨hEq.1, ?_, hEq.2.2⟩
    rw [mapValidFiring_map_label, mapValidFiring_map_label, hEq.2.1])

theorem mapProofTree_toProofTree [DecidableEq O₁] [DecidableEq O₂]
    {M₁ : StageFiringSystem O₁ V R S} {M₂ : StageFiringSystem O₂ V R S}
    (φ : StageMap M₁ M₂) (f : ValidFiring M₁) :
    mapProofTree φ (toProofTree M₁ f) = toProofTree M₂ (mapValidFiring φ f) :=
  rfl

theorem mapProofTree_injective [DecidableEq O₁] [DecidableEq O₂]
    {M₁ : StageFiringSystem O₁ V R S} {M₂ : StageFiringSystem O₂ V R S}
    (φ : StageMap M₁ M₂) :
    Function.Injective (mapProofTree φ) := by
  intro q₁ q₂ hEq
  induction q₁ using Quotient.inductionOn with
  | _ f =>
      induction q₂ using Quotient.inductionOn with
      | _ g =>
          have h2 := (labelSymSetoid_iff M₂ (mapValidFiring φ f) (mapValidFiring φ g)).mp hEq
          refine (labelSymSetoid_iff M₁ f g).mpr ⟨h2.1, ?_, h2.2.2⟩
          rw [← mapValidFiring_map_label φ f, ← mapValidFiring_map_label φ g, h2.2.1]

theorem proofTreeTarget_mapProofTree [DecidableEq O₁] [DecidableEq O₂]
    {M₁ : StageFiringSystem O₁ V R S} {M₂ : StageFiringSystem O₂ V R S}
    (φ : StageMap M₁ M₂) (q : ProofTree M₁) :
    proofTreeTarget M₂ (mapProofTree φ q) = proofTreeTarget M₁ q := by
  induction q using Quotient.inductionOn with
  | _ f => rfl

/-- When a stage map `φ` preserves the full identical-value fibers of all values consumed by
`f` (no new occurrences of already-consumed values are added in `O₂`, and validity reflects
back on the image), `mapValidFiring φ` induces an exact bijection on proof-tree fibers! -/
noncomputable def fiberEquiv_mapValidFiring [DecidableEq O₁] [DecidableEq O₂]
    {M₁ : StageFiringSystem O₁ V R S} {M₂ : StageFiringSystem O₂ V R S}
    (φ : StageMap M₁ M₂) (f : ValidFiring M₁)
    (hFibers : ∀ o₂ : O₂, M₂.label o₂ ∈ f.1.taken.map M₁.label → ∃ o₁ : O₁, φ.emb o₁ = o₂) :
    Fiber M₁ f ≃ Fiber M₂ (mapValidFiring φ f) :=
  Equiv.ofBijective
    (fun x => ⟨mapValidFiring φ x.1, by
      rw [← mapProofTree_toProofTree, x.2, mapProofTree_toProofTree]⟩)
    (by
      constructor
      · intro x y hEq
        exact Subtype.ext (mapValidFiring_injective φ (congrArg Subtype.val hEq))
      · rintro ⟨g₂, hg₂⟩
        have hChar := (labelSymSetoid_iff M₂ g₂ (mapValidFiring φ f)).mp hg₂
        rw [mapValidFiring_map_label] at hChar
        have hInRange : ∀ o₂ ∈ g₂.1.taken, ∃ o₁ : O₁, φ.emb o₁ = o₂ := by
          intro o₂ ho₂
          have hVal : M₂.label o₂ ∈ f.1.taken.map M₁.label :=
            hChar.2.1 ▸ List.mem_map.mpr ⟨o₂, ho₂, rfl⟩
          exact hFibers o₂ hVal
        have hPull : ∀ (xs : List O₂), (∀ o₂ ∈ xs, ∃ o₁ : O₁, φ.emb o₁ = o₂) →
            ∃ ys : List O₁, ys.map φ.emb = xs := by
          intro xs hAll
          induction xs with
          | nil => exact ⟨[], rfl⟩
          | cons a rest ih =>
              obtain ⟨a₁, ha₁⟩ := hAll a List.mem_cons_self
              obtain ⟨ys, hys⟩ := ih (fun o ho => hAll o (List.mem_cons_of_mem a ho))
              exact ⟨a₁ :: ys, by simp [ha₁, hys]⟩
        obtain ⟨taken₁, hTaken₁⟩ := hPull g₂.1.taken hInRange
        have hNodup₁ : taken₁.Nodup := List.Nodup.of_map φ.emb (hTaken₁.symm ▸ g₂.1.taken_nodup)
        have hVals₁ : taken₁.map M₁.label = f.1.taken.map M₁.label := by
          have hComp : taken₁.map M₁.label = (taken₁.map φ.emb).map M₂.label := by
            rw [List.map_map]
            exact List.map_congr_left fun o _ => (φ.label_eq o).symm
          rw [hComp, hTaken₁, hChar.2.1]
        obtain ⟨π, hπMap⟩ := exists_labelSym_map_eq M₁.label f.1.taken taken₁
          f.1.taken_nodup hNodup₁ hVals₁.symm
        let g₁ : ValidFiring M₁ := π • f
        have hG₁Taken : g₁.1.taken = taken₁ := hπMap
        have hG₁Eq : mapValidFiring φ g₁ = g₂ := by
          apply Subtype.ext
          exact OccFiring.ext hChar.1.symm (by change g₁.1.taken.map φ.emb = g₂.1.taken; rw [hG₁Taken, hTaken₁]) hChar.2.2.symm
        refine ⟨⟨g₁, Quotient.sound ⟨π, rfl⟩⟩, Subtype.ext hG₁Eq⟩)

end StageInclusionPreservation

end StageWitnessQuotient

/-! ## Section 4: Concrete Controls (All Kernel-Verified) -/

namespace Controls

open IndStages IndNegationAuthority StageWitnessQuotient

/-! ### Positive Control 1: Infinite `ℕ`-Chain of Binder-Bearing Finite GSLT Stages -/

section InfiniteChainControl

/-- Binder-bearing signature with constant `base`, unary `step`, and binder `lam`. -/
inductive ChainOp : Type where
  | base | step | lam
  deriving DecidableEq

instance : Fintype ChainOp where
  elems := {.base, .step, .lam}
  complete x := by cases x <;> simp

def chainSig : Signature where
  Srt := Unit
  Op _ := ChainOp
  arity
    | .base => []
    | .step => [([], ())]
    | .lam => [([()], ())]

instance : DecidableEq chainSig.Srt := inferInstanceAs (DecidableEq Unit)
instance : Fintype chainSig.Srt := inferInstanceAs (Fintype Unit)
instance (s : chainSig.Srt) : Fintype (chainSig.Op s) := inferInstanceAs (Fintype ChainOp)

inductive ChainJudg : Type where
  | ok
  deriving DecidableEq

instance : Fintype ChainJudg where
  elems := {.ok}
  complete x := by cases x; simp

/-- Schema constructors for `chainSig` with metavariable signature `M`. -/
def chainStepM {M : List (MetaArity chainSig)} {Γ : Ctx chainSig}
    (t : Term (withMetas chainSig M) Γ ()) : Term (withMetas chainSig M) Γ () :=
  .op (.inl .step) (.cons t .nil)

def chainLamM {M : List (MetaArity chainSig)} {Γ : Ctx chainSig}
    (t : Term (withMetas chainSig M) (() :: Γ) ()) : Term (withMetas chainSig M) Γ () :=
  .op (.inl .lam) (.cons t .nil)

def chainStepIterM {M : List (MetaArity chainSig)} {Γ : Ctx chainSig} :
    ℕ → Term (withMetas chainSig M) Γ () → Term (withMetas chainSig M) Γ ()
  | 0, t => t
  | n + 1, t => chainStepM (chainStepIterM n t)

/-- Object-level constructors for `chainSig`. -/
def chainStep {Γ : Ctx chainSig} (t : Term chainSig Γ ()) : Term chainSig Γ () :=
  .op .step (.cons t .nil)

def chainLam {Γ : Ctx chainSig} (t : Term chainSig (() :: Γ) ()) : Term chainSig Γ () :=
  .op .lam (.cons t .nil)

def chainStepIter {Γ : Ctx chainSig} : ℕ → Term chainSig Γ () → Term chainSig Γ ()
  | 0, t => t
  | n + 1, t => chainStep (chainStepIter n t)

/-- Single unary higher-order metavariable `F[x]` under one binder `[()]`. -/
def chainMetaF : Term (withMetas chainSig [([()], ())]) [()] () :=
  .op (.inr (.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)

theorem chainMetaF_miller : IsMillerPattern chainMetaF :=
  ⟨RenInj.id (S := chainSig) [()], fun _ v => by cases v with | zero => rfl | succ w => nomatch w⟩

theorem chainStepIterM_miller (n : ℕ) : IsMillerPattern (chainStepIterM n chainMetaF) := by
  induction n with
  | zero => exact chainMetaF_miller
  | succ m ih => exact ⟨ih, trivial⟩

theorem chainStepIterM_metaCount (n : ℕ) (i : Fin ([([()], ())] : List (MetaArity chainSig)).length) :
    metaCount i (chainStepIterM n chainMetaF) = 1 := by
  induction n with
  | zero => fin_cases i; decide
  | succ m ih =>
      change metaCount i (chainStepIterM m chainMetaF) + 0 = 1
      simpa using ih

theorem chainStepIterM_inj :
    ∀ {m n : ℕ}, chainStepIterM m chainMetaF = chainStepIterM n chainMetaF → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by
      simp only [chainStepIterM, chainStepM] at h
      have hArgs := eq_of_heq (Term.op.inj h).2
      have hHd : chainStepIterM m chainMetaF = chainStepIterM n chainMetaF :=
        (Args.cons.inj hArgs).1
      exact congrArg Nat.succ (chainStepIterM_inj hHd)

/-- The `n`-th binder-bearing higher-order rewrite rule:
`λx. step^{n+1}(F[x]) ~> λx. step^n(F[x])`. -/
def chainRwRule (n : ℕ) : HORewriteRule chainSig ChainJudg where
  metas := [([()], ())]
  sort := ()
  lhs := chainLamM (chainStepIterM (n + 1) chainMetaF)
  rhs := chainLamM (chainStepIterM n chainMetaF)
  premises := []
  lhsMiller := by
    unfold chainLamM
    exact ⟨chainStepIterM_miller (n + 1), trivial⟩
  lhsLinear := fun i => by
    change metaCount i (chainStepIterM (n + 1) chainMetaF) + 0 ≤ 1
    rw [chainStepIterM_metaCount (n + 1) i]
  lhsAllMetas := fun i => by
    change 0 < metaCount i (chainStepIterM (n + 1) chainMetaF) + 0
    rw [chainStepIterM_metaCount (n + 1) i]
    decide

theorem chainRwRule_injective : Function.Injective chainRwRule := by
  intro m n hEq
  have hSig := congrArg (fun r : HORewriteRule chainSig ChainJudg =>
    (⟨r.metas, r.sort, r.lhs⟩ : Σ M, Σ s, Term (withMetas chainSig M) [] s)) hEq
  have hLhs : chainLamM (chainStepIterM (m + 1) chainMetaF) =
      chainLamM (chainStepIterM (n + 1) chainMetaF) := by
    have h1 := eq_of_heq (Sigma.mk.inj hSig).2
    exact eq_of_heq (Sigma.mk.inj h1).2
  simp only [chainLamM] at hLhs
  have hArgs := eq_of_heq (Term.op.inj hLhs).2
  have hHd : chainStepIterM (m + 1) chainMetaF = chainStepIterM (n + 1) chainMetaF :=
    (Args.cons.inj hArgs).1
  exact Nat.succ.inj (chainStepIterM_inj hHd)

/-- Finite stage `n`: contains the first `n` binder-bearing rewrite rules `chainRwRule 0, ..., n - 1`. -/
def ChainStage (n : ℕ) : FiniteHOTheory chainSig ChainJudg where
  rank := fun _ => 0
  equations := []
  rewrites := (List.range n).map chainRwRule
  inferences := []
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ hr _ hp => by
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩
    cases hp
  infStratified := fun _ h => nomatch h

/-- Infinite `ℕ`-indexed directed chain of positive finite higher-order GSLT stages. -/
def chainIndSystem : IndStageSystem ℕ chainSig ChainJudg where
  rank := fun _ => 0
  stage := ChainStage
  stage_rank _ := rfl
  mono {m n} hmn :=
    { rank_eq := rfl
      eq_sub := fun _ h => nomatch h
      rw_sub := fun r hr => by
        simp only [ChainStage, List.mem_map, List.mem_range] at hr ⊢
        rcases hr with ⟨k, hkm, rfl⟩
        exact ⟨k, lt_of_lt_of_le hkm hmn, rfl⟩
      inf_sub := fun _ h => nomatch h }

/-- Identity higher-order body assignment `F[x] ↦ x` (uses the bound variable under `lam`!). -/
def chainBodyId : ContextualAssignment chainSig [([()], ())] [] :=
  fun i => Fin.cases (motive := fun j =>
      Term chainSig ((([([()], ())] : List (MetaArity chainSig)).get j).1 ++ [])
                    ((([([()], ())] : List (MetaArity chainSig)).get j).2))
    (.var .zero) (fun j => Fin.elim0 j) i

theorem instUnderLam_chainStepIterM_id (n : ℕ) :
    ContextualAssignment.instantiate chainBodyId
      (ContextualAssignment.weakenSub [()] idSub) (liftSub (S := chainSig) (Δ := []) emptySub [()])
      (chainStepIterM n chainMetaF) =
      chainStepIter n (.var .zero) := by
  induction n with
  | zero =>
      simp only [chainStepIterM, chainStepIter, chainMetaF, ContextualAssignment.instantiate,
        ContextualAssignment.apply, ContextualAssignment.instantiateArgs]
      rfl
  | succ m ih =>
      simp only [chainStepIterM, chainStepM, chainStepIter, chainStep,
        ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs]
      exact congrArg chainStep ih

theorem instClosed_chainLam_id (n : ℕ) :
    instClosed chainBodyId (chainLamM (chainStepIterM n chainMetaF)) =
      chainLam (chainStepIter n (.var .zero)) := by
  simp only [instClosed, chainLamM, chainLam, ContextualAssignment.instantiate,
    ContextualAssignment.instantiateArgs]
  exact congrArg chainLam (instUnderLam_chainStepIterM_id n)

/-- **Positive Control 1 (`posControl_infinite_ind_chain_compiled_finitely`)**:
1. The `Ind`-colimit `indColimit chainIndSystem` has **infinitely many** binder-bearing
   rewrite rules (`Set.Infinite (indColimit chainIndSystem).rewrites`);
2. Every stage `ChainStage n` compiles via `compileFiniteHO` to a strictly finite program;
3. For EVERY `Γ`, `H`, `g`, `IndColimitPosDerives chainIndSystem H g` holds iff some finite
   stage `ChainStage n` derives `packGoal g` in `compileFiniteHO (ChainStage n)` (and persists
   for all `m ≥ n`);
4. For EVERY `k : ℕ`, the concrete binder-bearing rewrite `λx. step^{k+1}(x) ~> λx. step^k(x)`
   is derivable in `indColimit chainIndSystem`, executes in strictly finite
   `compileFiniteHO (ChainStage (k + 1))`, and is NOT derivable at `ChainStage 0`. -/
theorem posControl_infinite_ind_chain_compiled_finitely :
    (indColimit chainIndSystem).rewrites.Infinite ∧
    (∀ n : ℕ, Finite (Fin (compileFiniteHO (ChainStage n)).rules.length)) ∧
    (∀ {Γ : Ctx chainSig} (H : TheoryHyps chainSig ChainJudg Γ) (g : TheoryGoal chainSig ChainJudg Γ),
      IndColimitPosDerives chainIndSystem H g ↔
        ∃ n : ℕ, FHOProgramDerives (compileFiniteHO (ChainStage n)) (fun _ => 0) 0
          (packHyps H) (packGoal g)) ∧
    (∀ k : ℕ,
      IndColimitPosDerives chainIndSystem (Γ := []) []
        (.rwStep () (chainLam (chainStepIter (k + 1) (.var .zero)))
                    (chainLam (chainStepIter k (.var .zero)))) ∧
      FHOProgramDerives (compileFiniteHO (ChainStage (k + 1))) (fun _ => 0) 0
        (packHyps (Γ := []) [])
        (packGoal (Γ := []) (.rwStep () (chainLam (chainStepIter (k + 1) (.var .zero)))
                                        (chainLam (chainStepIter k (.var .zero))))) ∧
      ¬ TheoryDerives (ChainStage 0) 0 (Γ := []) []
        (.rwStep () (chainLam (chainStepIter (k + 1) (.var .zero)))
                    (chainLam (chainStepIter k (.var .zero))))) := by
  have hInf : (indColimit chainIndSystem).rewrites.Infinite :=
    Set.infinite_of_injective_forall_mem chainRwRule_injective fun k =>
      ⟨k + 1, List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), rfl⟩⟩
  have hFin : ∀ n : ℕ, Finite (Fin (compileFiniteHO (ChainStage n)).rules.length) :=
    fun n => (compileFiniteHO_finite (ChainStage n)).2
  have hAdeq : ∀ {Γ : Ctx chainSig} (H : TheoryHyps chainSig ChainJudg Γ)
      (g : TheoryGoal chainSig ChainJudg Γ),
      IndColimitPosDerives chainIndSystem H g ↔
        ∃ n : ℕ, FHOProgramDerives (compileFiniteHO (ChainStage n)) (fun _ => 0) 0
          (packHyps H) (packGoal g) :=
    fun H g => (ind_compileFiniteHO_positive_adequate chainIndSystem rfl H g).1
  refine ⟨hInf, hFin, hAdeq, fun k => ?_⟩
  have hRwK : TheoryDerives (ChainStage (k + 1)) 0 (Γ := []) []
      (.rwStep () (chainLam (chainStepIter (k + 1) (.var .zero)))
                  (chainLam (chainStepIter k (.var .zero)))) := by
    have hMem : chainRwRule k ∈ (ChainStage (k + 1)).rewrites :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), rfl⟩
    have hStep := TheoryStep.rwRule (T := ChainStage (k + 1)) (k := 0) (prevD := none)
      (D := TheoryDerivesAtN (ChainStage (k + 1)) 0 none 0)
      (H := []) (r := chainRwRule k) hMem chainBodyId (fun _ h => nomatch h)
    have hStep' : TheoryStep (ChainStage (k + 1)) 0 none
        (TheoryDerivesAtN (ChainStage (k + 1)) 0 none 0) (Γ := []) []
        (.rwStep () (chainLam (chainStepIter (k + 1) (.var .zero)))
                    (chainLam (chainStepIter k (.var .zero)))) := by
      simpa only [chainRwRule, instClosed_chainLam_id] using hStep
    exact ⟨1, hStep'⟩
  have hFHO : FHOProgramDerives (compileFiniteHO (ChainStage (k + 1))) (fun _ => 0) 0
      (packHyps (Γ := []) [])
      (packGoal (Γ := []) (.rwStep () (chainLam (chainStepIter (k + 1) (.var .zero)))
                                      (chainLam (chainStepIter k (.var .zero))))) :=
    (compileFiniteHO_adequate (ChainStage (k + 1)) 0 [] _).mpr hRwK
  have hCol : IndColimitPosDerives chainIndSystem (Γ := []) []
      (.rwStep () (chainLam (chainStepIter (k + 1) (.var .zero)))
                  (chainLam (chainStepIter k (.var .zero)))) :=
    (hAdeq [] _).mpr ⟨k + 1, hFHO⟩
  have hNo0 : ∀ (n : ℕ) {Γ : Ctx chainSig} (H : TheoryHyps chainSig ChainJudg Γ)
      (t₁ t₂ : Term chainSig Γ ()),
      ¬ TheoryDerivesAtN (ChainStage 0) 0 none n H (.rwStep () t₁ t₂) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ h; exact False.elim h
    | succ m ih =>
        intro Γ H t₁ t₂ hStep
        generalize hG : TheoryGoal.rwStep (S := chainSig) () t₁ t₂ = G at hStep
        cases hStep with
        | congRw o idx hA =>
            cases hG
            have hEx : ∀ {as : List (List chainSig.Srt × chainSig.Srt)} {i : Fin as.length}
                {a b : Args chainSig as Γ},
                ArgsStepAt (fun bs r u u' =>
                  TheoryDerivesAtN (ChainStage 0) 0 none m (weakenHyps bs H) (.rwStep r u u'))
                  as i a b → False := by
              intro as i a b h
              induction h with
              | zero _ h1 => exact ih _ _ _ h1
              | succ _ _ ihA => exact ihA
            exact hEx hA
        | rwRule hr _ _ => simp [ChainStage] at hr
        | _ => cases hG
  exact ⟨hCol, hFHO, fun ⟨n, hn⟩ => hNo0 n [] _ _ hn⟩

end InfiniteChainControl

/-! ### Positive Control 2: Sealed Cone Lifts `absent` (Stratum-Sealed & Same-Stratum Cone-Sealed) -/

section SealedConeControl

/-- Three judgments `p`, `q`, `r` for sealed-cone positive controls. -/
inductive SealedJudg : Type where
  | p | q | r
  deriving DecidableEq

instance : Fintype SealedJudg where
  elems := {.p, .q, .r}
  complete x := by cases x <;> simp

/-- `q(X) ← absent p(X)` over `atomSig` / `SealedJudg`. -/
def sealedQRule : HOInferenceRule atomSig SealedJudg where
  head := .q
  metas := [([], ())]
  sort := ()
  lhs := atomSlotMeta
  premises := [.absent .p () atomSlotMeta]
  lhsMiller := atomSlotMeta_miller
  lhsLinear := atomSlotMeta_linear
  lhsAllMetas := atomSlotMeta_allMetas

/-- Unrelated fact rule `r(X) ←` over `atomSig` / `SealedJudg`. -/
def sealedRFactRule : HOInferenceRule atomSig SealedJudg where
  head := .r
  metas := [([], ())]
  sort := ()
  lhs := atomSlotMeta
  premises := []
  lhsMiller := atomSlotMeta_miller
  lhsLinear := atomSlotMeta_linear
  lhsAllMetas := atomSlotMeta_allMetas

def sealedRank : SealedJudg → ℕ
  | .p => 0
  | .q => 1
  | .r => 1

def sealedStage0 : FiniteHOTheory atomSig SealedJudg where
  rank := sealedRank
  equations := []
  rewrites := []
  inferences := [sealedQRule]
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    simp only [List.mem_singleton] at hinf; subst hinf
    cases hp with
    | head => simp [PremiseStratified, sealedQRule, sealedRank]
    | tail _ h => cases h

def sealedStage1 : FiniteHOTheory atomSig SealedJudg where
  rank := sealedRank
  equations := []
  rewrites := []
  inferences := [sealedQRule, sealedRFactRule]
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hinf
    rcases hinf with rfl | rfl
    · cases hp with
      | head => simp [PremiseStratified, sealedQRule, sealedRank]
      | tail _ h => cases h
    · cases hp

/-- Concrete 2-stage system where stage 0 seals stratum 0 (predicate `p`) while stage 1
extends unrelated predicate `r`. -/
def sealedIndSystem : IndStageSystem (Fin 2) atomSig SealedJudg where
  rank := sealedRank
  stage i := match i.1 with | 0 => sealedStage0 | _ => sealedStage1
  stage_rank i := by fin_cases i <;> rfl
  mono {i j} hij := by
    fin_cases i <;> fin_cases j
    · exact StageIncludes.refl sealedStage0
    · exact
        { rank_eq := rfl
          eq_sub := fun _ h => nomatch h
          rw_sub := fun _ h => nomatch h
          inf_sub := fun inf hinf => by
            simp only [sealedStage0, sealedStage1, List.mem_singleton] at hinf ⊢
            subst hinf; simp }
    · exact absurd hij (by decide)
    · exact StageIncludes.refl sealedStage1

theorem sealedIndSystem_stratumSealed : StratumSealedFrom sealedIndSystem 0 0 where
  eq_sealed j _ e he := by fin_cases j <;> simp [sealedIndSystem, sealedStage0, sealedStage1] at he
  rw_sealed j _ r hr := by fin_cases j <;> simp [sealedIndSystem, sealedStage0, sealedStage1] at hr
  inf_sealed j _ inf hinf hRk := by
    fin_cases j
    · exact hinf
    · simp only [sealedIndSystem, sealedStage1,
        List.mem_cons, List.not_mem_nil, or_false] at hinf
      rcases hinf with rfl | rfl
      · simp [sealedIndSystem, sealedStage0]
      · simp [sealedIndSystem, sealedRFactRule, sealedRank] at hRk

/-- **Positive Control 2 (`posControl_sealed_cone_lifts_absent`)**:
In `sealedIndSystem` (stage 0 seals `p`, stage 1 extends unrelated `r`):
- `StratumSealedFrom sealedIndSystem 0 0` holds;
- Both `absent p(c)` and `q(c)` derive in `compileFiniteHO (stage 0)` and lift soundly via
  `ind_stratified_sealed_lifting` to `compileFiniteHO (stage 1)` AND to `indColimit sealedIndSystem`;
- Unrelated `r(c)` is NOT derivable at stage 0, yet IS derivable at stage 1 and in the colimit! -/
theorem posControl_sealed_cone_lifts_absent :
    StratumSealedFrom sealedIndSystem 0 0 ∧
    FHOProgramDerives (compileFiniteHO (sealedIndSystem.stage 0)) sealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC)) ∧
    FHOProgramDerives (compileFiniteHO (sealedIndSystem.stage 1)) sealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC)) ∧
    IndColimitDerives sealedIndSystem 1 (Γ := []) [] (.judg .q () atomC) ∧
    (¬ FHOProgramDerives (compileFiniteHO (sealedIndSystem.stage 0)) sealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .r () atomC))) ∧
    FHOProgramDerives (compileFiniteHO (sealedIndSystem.stage 1)) sealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .r () atomC)) ∧
    IndColimitDerives sealedIndSystem 1 (Γ := []) [] (.judg .r () atomC) := by
  have hNoP0 : ¬ TheoryDerives (sealedIndSystem.stage 0) 0 (Γ := []) [] (.judg .p () atomC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps atomSig SealedJudg []) = H0 at hn
        generalize hG : TheoryGoal.judg (S := atomSig) SealedJudg.p () (atomC (Γ := [])) = G at hn
        cases hn with
        | hypStart hLk =>
            cases hG; subst hH
            exact no_hypLookup_empty (sealedIndSystem.stage 0) 0 none m SealedJudg.p () atomC hLk
        | infRule hinf _ _ _ =>
            change _ ∈ sealedStage0.inferences at hinf
            simp only [sealedStage0, List.mem_singleton] at hinf
            subst hinf; simp only [sealedQRule] at hG; cases hG
        | _ => cases hG
  have hQ0Src : TheoryDerives (sealedIndSystem.stage 0) 1 (Γ := []) [] (.judg .q () atomC) := by
    refine ⟨2, TheoryStep.infRule (T := sealedIndSystem.stage 0) (k := 1)
      (prevD := some (fun Δ H' g' => TheoryDerives (sealedIndSystem.stage 0) 0 (Γ := Δ) H' g'))
      (D := TheoryDerivesAtN (sealedIndSystem.stage 0) 1
        (some (fun Δ H' g' => TheoryDerives (sealedIndSystem.stage 0) 0 (Γ := Δ) H' g')) 1)
      (H := []) (inf := sealedQRule) (by simp [sealedIndSystem, sealedStage0])
      (by decide) bodyAtomC (fun p hp => ?_)⟩
    cases hp with
    | head => exact TheoryStep.absentRule rfl (by decide) hNoP0
    | tail _ h => cases h
  have hQ0FHO : FHOProgramDerives (compileFiniteHO (sealedIndSystem.stage 0)) sealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC)) :=
    (compileFiniteHO_adequate (sealedIndSystem.stage 0) 1 [] _).mpr hQ0Src
  have hLiftQ := (ind_stratified_sealed_lifting sealedIndSystem_stratumSealed
    (Γ := []) [] (.judg .q () atomC) trivial).2.1 hQ0FHO
  have hNoR0Src : ¬ TheoryDerives (sealedIndSystem.stage 0) 1 (Γ := []) [] (.judg .r () atomC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps atomSig SealedJudg []) = H0 at hn
        generalize hG : TheoryGoal.judg (S := atomSig) SealedJudg.r () (atomC (Γ := [])) = G at hn
        cases hn with
        | hypStart hLk =>
            cases hG; subst hH
            exact no_hypLookup_empty (sealedIndSystem.stage 0) 1 _ m SealedJudg.r () atomC hLk
        | infRule hinf _ _ _ =>
            change _ ∈ sealedStage0.inferences at hinf
            simp only [sealedStage0, List.mem_singleton] at hinf
            subst hinf; simp only [sealedQRule] at hG; cases hG
        | _ => cases hG
  have hR1Src : TheoryDerives (sealedIndSystem.stage 1) 1 (Γ := []) [] (.judg .r () atomC) :=
    ⟨1, TheoryStep.infRule (T := sealedIndSystem.stage 1) (k := 1)
      (prevD := some (fun Δ H' g' => TheoryDerives (sealedIndSystem.stage 1) 0 (Γ := Δ) H' g'))
      (D := TheoryDerivesAtN (sealedIndSystem.stage 1) 1
        (some (fun Δ H' g' => TheoryDerives (sealedIndSystem.stage 1) 0 (Γ := Δ) H' g')) 0)
      (H := []) (inf := sealedRFactRule) (by simp [sealedIndSystem, sealedStage1])
      (by decide) bodyAtomC (fun _ h => nomatch h)⟩
  have hR1FHO : FHOProgramDerives (compileFiniteHO (sealedIndSystem.stage 1)) sealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .r () atomC)) :=
    (compileFiniteHO_adequate (sealedIndSystem.stage 1) 1 [] _).mpr hR1Src
  have hRCol : IndColimitDerives sealedIndSystem 1 (Γ := []) [] (.judg .r () atomC) :=
    (ind_stratified_sealed_lifting sealedIndSystem_stratumSealed
      (Γ := []) [] (.judg .r () atomC) trivial).2.2.mpr ⟨1, by decide, hR1FHO⟩
  exact ⟨sealedIndSystem_stratumSealed, hQ0FHO, hLiftQ.2 1 (by decide), hLiftQ.1,
    fun h => hNoR0Src ((compileFiniteHO_adequate (sealedIndSystem.stage 0) 1 [] _).mp h),
    hR1FHO, hRCol⟩

/-- Stricter same-stratum variant where unrelated `r` sits at rank `0` (the SAME stratum as
`p`!): stratum `0` is NOT globally sealed, yet predicate cone `P := (· = .p)` IS sealed,
so `ind_cone_sealed_lifting` still lifts `not p(c) → q(c)` soundly! -/
def sameStratumRank : SealedJudg → ℕ
  | .p => 0
  | .q => 1
  | .r => 0

def sameStratumStage0 : FiniteHOTheory atomSig SealedJudg where
  rank := sameStratumRank
  equations := []
  rewrites := []
  inferences := [sealedQRule]
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    simp only [List.mem_singleton] at hinf; subst hinf
    cases hp with
    | head => simp [PremiseStratified, sealedQRule, sameStratumRank]
    | tail _ h => cases h

def sameStratumStage1 : FiniteHOTheory atomSig SealedJudg where
  rank := sameStratumRank
  equations := []
  rewrites := []
  inferences := [sealedQRule, sealedRFactRule]
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hinf
    rcases hinf with rfl | rfl
    · cases hp with
      | head => simp [PremiseStratified, sealedQRule, sameStratumRank]
      | tail _ h => cases h
    · cases hp

def sameStratumIndSystem : IndStageSystem (Fin 2) atomSig SealedJudg where
  rank := sameStratumRank
  stage i := match i.1 with | 0 => sameStratumStage0 | _ => sameStratumStage1
  stage_rank i := by fin_cases i <;> rfl
  mono {i j} hij := by
    fin_cases i <;> fin_cases j
    · exact StageIncludes.refl sameStratumStage0
    · exact
        { rank_eq := rfl
          eq_sub := fun _ h => nomatch h
          rw_sub := fun _ h => nomatch h
          inf_sub := fun inf hinf => by
            simp only [sameStratumStage0, sameStratumStage1, List.mem_singleton] at hinf ⊢
            subst hinf; simp }
    · exact absurd hij (by decide)
    · exact StageIncludes.refl sameStratumStage1

theorem posControl_same_stratum_cone_lifts_absent :
    (¬ StratumSealedFrom sameStratumIndSystem 0 0) ∧
    ConeSealedFrom sameStratumIndSystem 0 (fun j => j = .p) false ∧
    FHOProgramDerives (compileFiniteHO (sameStratumIndSystem.stage 0)) sameStratumIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC)) ∧
    FHOProgramDerives (compileFiniteHO (sameStratumIndSystem.stage 1)) sameStratumIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC)) ∧
    IndColimitDerives sameStratumIndSystem 1 (Γ := []) [] (.judg .q () atomC) := by
  have hNotStratum : ¬ StratumSealedFrom sameStratumIndSystem 0 0 := by
    intro hS
    have hIn0 := hS.inf_sealed 1 (by decide) sealedRFactRule
      (by simp [sameStratumIndSystem, sameStratumStage1]) (by decide)
    change sealedRFactRule ∈ sameStratumStage0.inferences at hIn0
    simp only [sameStratumStage0, List.mem_singleton] at hIn0
    have hHead : sealedRFactRule.head = sealedQRule.head := congrArg HOInferenceRule.head hIn0
    cases hHead
  have hCone : ConeSealedFrom sameStratumIndSystem 0 (fun j => j = .p) false :=
    { inf_sealed := fun j _ inf hinf hP => by
        fin_cases j
        · simp only [sameStratumIndSystem, sameStratumStage0, List.mem_singleton] at hinf
          subst hinf; simp [sealedQRule] at hP
        · simp only [sameStratumIndSystem, sameStratumStage1,
            List.mem_cons, List.not_mem_nil, or_false] at hinf
          rcases hinf with rfl | rfl <;> simp [sealedQRule, sealedRFactRule] at hP
      eq_sealed := fun h => by cases h
      rw_sealed := fun h => by cases h }
  have hAbsIn : AbsentQueriesInCone sameStratumIndSystem 1 (fun j => j = .p) :=
    { eq_absent := fun _ ⟨i, hi⟩ => by fin_cases i <;> simp [sameStratumIndSystem, sameStratumStage0, sameStratumStage1] at hi
      rw_absent := fun _ ⟨i, hi⟩ => by fin_cases i <;> simp [sameStratumIndSystem, sameStratumStage0, sameStratumStage1] at hi
      inf_absent := fun inf ⟨i, hi⟩ _ p hp => by
        fin_cases i
        · simp only [sameStratumIndSystem, sameStratumStage0, List.mem_singleton] at hi
          subst hi
          cases hp with
          | head => rfl
          | tail _ h => cases h
        · simp only [sameStratumIndSystem, sameStratumStage1,
            List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · cases hp with
            | head => rfl
            | tail _ h => cases h
          · cases hp }
  have hNoP0 : ¬ TheoryDerives (sameStratumIndSystem.stage 0) 0 (Γ := []) [] (.judg .p () atomC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps atomSig SealedJudg []) = H0 at hn
        generalize hG : TheoryGoal.judg (S := atomSig) SealedJudg.p () (atomC (Γ := [])) = G at hn
        cases hn with
        | hypStart hLk =>
            cases hG; subst hH
            exact no_hypLookup_empty (sameStratumIndSystem.stage 0) 0 none m SealedJudg.p () atomC hLk
        | infRule hinf _ _ _ =>
            change _ ∈ sameStratumStage0.inferences at hinf
            simp only [sameStratumStage0, List.mem_singleton] at hinf
            subst hinf; simp only [sealedQRule] at hG; cases hG
        | _ => cases hG
  have hQ0Src : TheoryDerives (sameStratumIndSystem.stage 0) 1 (Γ := []) [] (.judg .q () atomC) := by
    refine ⟨2, TheoryStep.infRule (T := sameStratumIndSystem.stage 0) (k := 1)
      (prevD := some (fun Δ H' g' => TheoryDerives (sameStratumIndSystem.stage 0) 0 (Γ := Δ) H' g'))
      (D := TheoryDerivesAtN (sameStratumIndSystem.stage 0) 1
        (some (fun Δ H' g' => TheoryDerives (sameStratumIndSystem.stage 0) 0 (Γ := Δ) H' g')) 1)
      (H := []) (inf := sealedQRule) (by simp [sameStratumIndSystem, sameStratumStage0])
      (by decide) bodyAtomC (fun p hp => ?_)⟩
    cases hp with
    | head => exact TheoryStep.absentRule rfl (by decide) hNoP0
    | tail _ h => cases h
  have hQ0FHO : FHOProgramDerives (compileFiniteHO (sameStratumIndSystem.stage 0))
      sameStratumIndSystem.rank 1 (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC)) :=
    (compileFiniteHO_adequate (sameStratumIndSystem.stage 0) 1 [] _).mpr hQ0Src
  have hLift := (ind_cone_sealed_lifting hCone hAbsIn (Γ := []) [] (.judg .q () atomC) trivial).2.1 hQ0FHO
  exact ⟨hNotStratum, hCone, hQ0FHO, hLift.2 1 (by decide), hLift.1⟩

end SealedConeControl

/-! ### Negative Control 1: Unsealed 2-Stage System Breaks `absent` -/

/-- **Negative Control 1 (`negControl_unsealed_ind_breaks_absent`)**:
Concrete 2-stage unsealed counterexample (`unsealedStage0 ≤ unsealedStage1`) where `q(c)`
holds at `Stage0` and fails at `Stage1` and in `indColimit`. -/
theorem negControl_unsealed_ind_breaks_absent :
    FHOProgramDerives (compileFiniteHO (unsealedIndSystem.stage 0)) unsealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC)) ∧
    (¬ FHOProgramDerives (compileFiniteHO (unsealedIndSystem.stage 1)) unsealedIndSystem.rank 1
      (packHyps (Γ := []) []) (packGoal (Γ := []) (.judg .q () atomC))) ∧
    (¬ IndColimitDerives unsealedIndSystem 1 (Γ := []) [] (.judg .q () atomC)) ∧
    ¬ StratumSealedFrom unsealedIndSystem 0 0 := by
  have h := ind_absent_breaks_colimit_monotonicity
  exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-! ### Concrete `RhoCost` `12 → 6 → 3` Numerical Control -/

section RhoCost1263

/-- Three distinct consumer channels `a`, `b`, `c`. -/
inductive RhoConsumer : Type where
  | a | b | c
  deriving DecidableEq

instance : Fintype RhoConsumer where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-- Five live occurrences: two identical coins (`coin0`, `coin1`) and three distinct
consumer channels (`consA`, `consB`, `consC`). -/
inductive RhoOcc : Type where
  | coin0 | coin1 | consA | consB | consC
  deriving DecidableEq

instance : Fintype RhoOcc where
  elems := {.coin0, .coin1, .consA, .consB, .consC}
  complete x := by cases x <;> simp

/-- Row values carried by occurrences in the `RhoCost` stage configuration. -/
inductive RhoVal : Type where
  | coin
  | cons (ch : RhoConsumer)
  deriving DecidableEq

/-- Value labelling: `coin0` and `coin1` share the identical value `.coin`, while the three
consumers carry distinct values. -/
def rhoLabel : RhoOcc → RhoVal
  | .coin0 => .coin
  | .coin1 => .coin
  | .consA => .cons .a
  | .consB => .cons .b
  | .consC => .cons .c

def consumerOcc : RhoConsumer → RhoOcc
  | .a => .consA
  | .b => .consB
  | .c => .consC

def coinOcc : Bool → RhoOcc
  | false => .coin0
  | true => .coin1

theorem consumerOcc_injective : Function.Injective consumerOcc := by
  intro x y h; cases x <;> cases y <;> first | rfl | cases h

theorem rhoLabel_consumerOcc (ch : RhoConsumer) : rhoLabel (consumerOcc ch) = .cons ch := by
  cases ch <;> rfl

theorem rhoLabel_coinOcc (b : Bool) : rhoLabel (coinOcc b) = .coin := by
  cases b <;> rfl

theorem eq_consumerOcc_of_label {o : RhoOcc} {ch : RhoConsumer} (h : rhoLabel o = .cons ch) :
    o = consumerOcc ch := by
  cases o <;> cases ch <;> simp [rhoLabel, consumerOcc] at h ⊢

theorem eq_coinOcc_of_label {o : RhoOcc} (h : rhoLabel o = .coin) :
    o = .coin0 ∨ o = .coin1 := by
  cases o <;> simp [rhoLabel] at h ⊢

/-- Enabledness of a 1-coin + 2-ordered-consumer firing producing the exact remaining
multiset `remainingBag rhoLabel f.taken`. -/
def rhoValid (f : OccFiring RhoOcc Unit (Multiset RhoVal)) : Prop :=
  match f.taken with
  | [o₁, o₂, o₃] =>
      rhoLabel o₁ = .coin ∧
      (∃ x : RhoConsumer, rhoLabel o₂ = .cons x) ∧
      (∃ y : RhoConsumer, rhoLabel o₃ = .cons y) ∧
      f.target = remainingBag rhoLabel f.taken
  | _ => False

/-- The `RhoCost` multiset stage firing system (`12 → 6 → 3`). -/
def rhoSystem : StageFiringSystem RhoOcc RhoVal Unit (Multiset RhoVal) where
  label := rhoLabel
  Valid := rhoValid
  valid_smul π f hf := by
    rcases f with ⟨r, taken, hNodup, target⟩
    cases taken with
    | nil => exact False.elim hf
    | cons o₁ rest1 =>
        cases rest1 with
        | nil => exact False.elim hf
        | cons o₂ rest2 =>
            cases rest2 with
            | nil => exact False.elim hf
            | cons o₃ rest3 =>
                cases rest3 with
                | cons _ _ => exact False.elim hf
                | nil =>
                    rcases hf with ⟨h1, ⟨x, h2⟩, ⟨y, h3⟩, hTgt⟩
                    refine ⟨?_, ⟨x, ?_⟩, ⟨y, ?_⟩, ?_⟩
                    · rw [π.2 o₁, h1]
                    · rw [π.2 o₂, h2]
                    · rw [π.2 o₃, h3]
                    · change target = remainingBag rhoLabel ([o₁, o₂, o₃].map π.1)
                      exact hTgt.trans (remainingBag_map_labelSym rhoLabel π [o₁, o₂, o₃]).symm

abbrev RhoOccFiring : Type := ValidFiring rhoSystem

/-- Swap the two identical coin occurrences `coin0 ↔ coin1` while fixing all consumers. -/
def swapCoinsPerm : Equiv.Perm RhoOcc := Equiv.swap .coin0 .coin1

def swapCoins : LabelSym rhoLabel :=
  ⟨swapCoinsPerm, fun o => by cases o <;> rfl⟩

/-- Explicit classification: `LabelSym rhoLabel` has exact order `2 = 2!`, consisting solely
of `1` and `swapCoins`. -/
def rhoLabelSymEquivBool : LabelSym rhoLabel ≃ Bool where
  toFun π := decide (π.1 .coin0 = .coin1)
  invFun b := if b then swapCoins else 1
  left_inv π := by
    have hFixA : π.1 .consA = .consA := eq_consumerOcc_of_label (π.2 .consA)
    have hFixB : π.1 .consB = .consB := eq_consumerOcc_of_label (π.2 .consB)
    have hFixC : π.1 .consC = .consC := eq_consumerOcc_of_label (π.2 .consC)
    have hC0 : π.1 .coin0 = .coin0 ∨ π.1 .coin0 = .coin1 := eq_coinOcc_of_label (π.2 .coin0)
    have hC1 : π.1 .coin1 = .coin0 ∨ π.1 .coin1 = .coin1 := eq_coinOcc_of_label (π.2 .coin1)
    rcases hC0 with h00 | h01
    · have h11 : π.1 .coin1 = .coin1 := by
        rcases hC1 with h10 | h11
        · exact absurd (π.1.injective (h00.trans h10.symm)) (by decide)
        · exact h11
      have hDec : decide (π.1 .coin0 = .coin1) = false := by rw [h00]; rfl
      dsimp only; rw [hDec]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply Subtype.ext; ext o
      cases o <;> simp [h00, h11, hFixA, hFixB, hFixC]
    · have h10 : π.1 .coin1 = .coin0 := by
        rcases hC1 with h10 | h11
        · exact h10
        · exact absurd (π.1.injective (h01.trans h11.symm)) (by decide)
      have hDec : decide (π.1 .coin0 = .coin1) = true := by rw [h01]; rfl
      dsimp only; rw [hDec]; simp only [↓reduceIte]
      apply Subtype.ext; ext o
      cases o <;> simp [swapCoins, swapCoinsPerm, h01, h10, hFixA, hFixB, hFixC] <;> decide
  right_inv b := by cases b <;> rfl

instance instFintypeRhoLabelSym : Fintype (LabelSym rhoLabel) :=
  Fintype.ofEquiv Bool rhoLabelSymEquivBool.symm

/-- Ordered distinct consumer pairs `(x, y)` with `x ≠ y` (`3 × 2 = 6` pairs). -/
abbrev OrderedConsumerPair : Type :=
  { p : RhoConsumer × RhoConsumer // p.1 ≠ p.2 }

theorem card_orderedConsumerPair : Fintype.card OrderedConsumerPair = 6 := by
  decide

/-- Construct an enabled `RhoOccFiring` from a coin choice `b : Bool` and an ordered distinct
consumer pair `p : OrderedConsumerPair`. -/
def mkRhoFiring (b : Bool) (p : OrderedConsumerPair) : RhoOccFiring :=
  ⟨{ rule := ()
     taken := [coinOcc b, consumerOcc p.1.1, consumerOcc p.1.2]
     taken_nodup := by
       rcases p with ⟨⟨x, y⟩, hne⟩
       cases b <;> cases x <;> cases y <;> first | exact absurd rfl hne | (dsimp only; decide)
     target := remainingBag rhoLabel [coinOcc b, consumerOcc p.1.1, consumerOcc p.1.2] },
   ⟨rhoLabel_coinOcc b, ⟨p.1.1, rhoLabel_consumerOcc p.1.1⟩,
    ⟨p.1.2, rhoLabel_consumerOcc p.1.2⟩, rfl⟩⟩

/-- Decode an enabled `RhoOccFiring` into `(coinChoice, orderedConsumerPair)`. -/
def decodeRhoFiring (f : RhoOccFiring) : Bool × OrderedConsumerPair :=
  match f with
  | ⟨⟨_, [o₁, o₂, o₃], hNodup, _⟩, hVal⟩ =>
      let b : Bool := decide (o₁ = .coin1)
      let x : RhoConsumer := match o₂ with | .consA => .a | .consB => .b | _ => .c
      let y : RhoConsumer := match o₃ with | .consA => .a | .consB => .b | _ => .c
      (b, ⟨(x, y), by
        rcases hVal with ⟨_, ⟨x', hx'⟩, ⟨y', hy'⟩, _⟩
        have ho₂ := eq_consumerOcc_of_label hx'
        have ho₃ := eq_consumerOcc_of_label hy'
        have hne : o₂ ≠ o₃ := by
          have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hNodup).2).1
          exact fun heq => h2 (heq ▸ List.mem_singleton_self _)
        subst ho₂; subst ho₃
        cases x' <;> cases y' <;> simp_all [x, y, consumerOcc]⟩)
  | ⟨⟨_, [], _, _⟩, hVal⟩ => False.elim hVal
  | ⟨⟨_, [_], _, _⟩, hVal⟩ => False.elim hVal
  | ⟨⟨_, [_, _], _, _⟩, hVal⟩ => False.elim hVal
  | ⟨⟨_, _ :: _ :: _ :: _ :: _, _, _⟩, hVal⟩ => False.elim hVal

/-- Exact equivalence `RhoOccFiring ≃ Bool × OrderedConsumerPair` (`2 × 6 = 12`). -/
def rhoFiringEquiv : RhoOccFiring ≃ Bool × OrderedConsumerPair where
  toFun := decodeRhoFiring
  invFun bp := mkRhoFiring bp.1 bp.2
  left_inv f := by
    rcases f with ⟨⟨r, taken, hNodup, target⟩, hVal⟩
    cases r
    cases taken with
    | nil => exact False.elim hVal
    | cons o₁ r1 =>
        cases r1 with
        | nil => exact False.elim hVal
        | cons o₂ r2 =>
            cases r2 with
            | nil => exact False.elim hVal
            | cons o₃ r3 =>
                cases r3 with
                | cons _ _ => exact False.elim hVal
                | nil =>
                    rcases hVal with ⟨h1, ⟨x, h2⟩, ⟨y, h3⟩, hTgt⟩
                    have ho₁ := eq_coinOcc_of_label h1
                    have ho₂ := eq_consumerOcc_of_label h2
                    have ho₃ := eq_consumerOcc_of_label h3
                    dsimp only at hTgt
                    subst ho₂; subst ho₃; subst hTgt
                    rcases ho₁ with rfl | rfl <;>
                    · cases x <;> cases y <;>
                      · first
                        | (exfalso; simp [consumerOcc] at hNodup; done)
                        | (apply Subtype.ext; apply OccFiring.ext <;> rfl)
  right_inv bp := by
    rcases bp with ⟨b, ⟨⟨x, y⟩, hne⟩⟩
    cases b <;> cases x <;> cases y <;> first | exact absurd rfl hne | rfl

instance instFintypeRhoOccFiring : Fintype RhoOccFiring :=
  Fintype.ofEquiv (Bool × OrderedConsumerPair) rhoFiringEquiv.symm

/-- Exact equivalence `ProofTree rhoSystem ≃ OrderedConsumerPair` (`6` value-level proof trees). -/
def rhoProofTreeEquiv : ProofTree rhoSystem ≃ OrderedConsumerPair where
  toFun := Quotient.lift (fun f => (decodeRhoFiring f).2) (by
    intro f g h
    have hEq := (labelSymSetoid_iff rhoSystem f g).mp (Quotient.sound h)
    have hf : mkRhoFiring (decodeRhoFiring f).1 (decodeRhoFiring f).2 = f := rhoFiringEquiv.left_inv f
    have hg : mkRhoFiring (decodeRhoFiring g).1 (decodeRhoFiring g).2 = g := rhoFiringEquiv.left_inv g
    rcases hfd : decodeRhoFiring f with ⟨bf, pf⟩
    rcases hgd : decodeRhoFiring g with ⟨bg, pg⟩
    rw [hfd] at hf; rw [hgd] at hg
    have hMapF : f.1.taken.map rhoLabel = [.coin, .cons pf.1.1, .cons pf.1.2] := by
      rw [← hf]; simp [mkRhoFiring, rhoLabel_coinOcc, rhoLabel_consumerOcc]
    have hMapG : g.1.taken.map rhoLabel = [.coin, .cons pg.1.1, .cons pg.1.2] := by
      rw [← hg]; simp [mkRhoFiring, rhoLabel_coinOcc, rhoLabel_consumerOcc]
    have hBoth := hMapF.symm.trans (hEq.2.1.trans hMapG)
    simp only [List.cons.injEq, RhoVal.cons.injEq, true_and, and_true] at hBoth
    exact Subtype.ext (Prod.ext hBoth.1 hBoth.2))
  invFun p := toProofTree rhoSystem (mkRhoFiring false p)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ f =>
        change toProofTree rhoSystem (mkRhoFiring false (decodeRhoFiring f).2) =
          toProofTree rhoSystem f
        have hf : mkRhoFiring (decodeRhoFiring f).1 (decodeRhoFiring f).2 = f :=
          rhoFiringEquiv.left_inv f
        rcases hfd : decodeRhoFiring f with ⟨bf, pf⟩
        rw [hfd] at hf
        rw [← hf]
        refine (labelSymSetoid_iff rhoSystem (mkRhoFiring false pf) (mkRhoFiring bf pf)).mpr ?_
        refine ⟨rfl, ?_, ?_⟩
        · simp [rhoSystem, mkRhoFiring, rhoLabel_coinOcc]
        · cases bf
          · rfl
          · change remainingBag rhoLabel [coinOcc false, consumerOcc pf.1.1, consumerOcc pf.1.2] =
              remainingBag rhoLabel [coinOcc true, consumerOcc pf.1.1, consumerOcc pf.1.2]
            have hSwap := remainingBag_map_labelSym rhoLabel swapCoins
              [coinOcc false, consumerOcc pf.1.1, consumerOcc pf.1.2]
            rw [← hSwap]
            rcases pf with ⟨⟨x, y⟩, hne⟩
            cases x <;> cases y <;> first | exact absurd rfl hne | rfl
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, hne⟩
    cases x <;> cases y <;> first | exact absurd rfl hne | rfl

instance instFintypeRhoProofTree : Fintype (ProofTree rhoSystem) :=
  Fintype.ofEquiv OrderedConsumerPair rhoProofTreeEquiv.symm

instance instDecidableEqRhoProofTree : DecidableEq (ProofTree rhoSystem) :=
  fun a b => decidable_of_iff (rhoProofTreeEquiv a = rhoProofTreeEquiv b)
    rhoProofTreeEquiv.injective.eq_iff

/-- Every enabled `RhoOccFiring` has trivial stabilizer (`|Stab| = 1`) under `LabelSym rhoLabel`,
because the consumed coin occurrence breaks the `coin0 ↔ coin1` symmetry. -/
theorem rhoStab_eq_one (f : RhoOccFiring) (s : Stab rhoSystem f) : s = 1 := by
  rcases s with ⟨π, hπ⟩
  apply Subtype.ext
  have hf : mkRhoFiring (decodeRhoFiring f).1 (decodeRhoFiring f).2 = f :=
    rhoFiringEquiv.left_inv f
  rcases hfd : decodeRhoFiring f with ⟨b, p⟩
  rw [hfd] at hf
  have hHead : π.1 (coinOcc b) = coinOcc b := by
    have hTaken : (π • f).1.taken = f.1.taken := congrArg (fun x => x.1.taken) hπ
    rw [← hf] at hTaken
    change [π.1 (coinOcc b), π.1 (consumerOcc p.1.1), π.1 (consumerOcc p.1.2)] =
      [coinOcc b, consumerOcc p.1.1, consumerOcc p.1.2] at hTaken
    exact (List.cons.inj hTaken).1
  have hClass : rhoLabelSymEquivBool.symm (rhoLabelSymEquivBool π) = π :=
    rhoLabelSymEquivBool.symm_apply_apply π
  cases hB : rhoLabelSymEquivBool π with
  | false =>
      rw [hB] at hClass
      exact hClass.symm
  | true =>
      rw [hB] at hClass
      have hSwap : π = swapCoins := hClass.symm
      rw [hSwap] at hHead
      cases b <;> simp [coinOcc, swapCoins, swapCoinsPerm] at hHead

/-- The three distinct remaining-multiset HO successor states:
`{coin, cons a}`, `{coin, cons b}`, `{coin, cons c}`. -/
def rhoTarget (ch : RhoConsumer) : Multiset RhoVal :=
  {.coin, .cons ch}

theorem rhoTarget_injective : Function.Injective rhoTarget := by
  intro x y hEq
  have hCnt := congrArg (Multiset.count (.cons x)) hEq
  cases x <;> cases y <;> first | rfl | (simp [rhoTarget] at hCnt)

/-- The remaining consumer channel left untouched by consuming distinct consumers `x, y`. -/
def leftoverConsumer : OrderedConsumerPair → RhoConsumer
  | ⟨(.a, .b), _⟩ | ⟨(.b, .a), _⟩ => .c
  | ⟨(.a, .c), _⟩ | ⟨(.c, .a), _⟩ => .b
  | ⟨(.b, .c), _⟩ | ⟨(.c, .b), _⟩ => .a
  | ⟨(.a, .a), h⟩ | ⟨(.b, .b), h⟩ | ⟨(.c, .c), h⟩ => False.elim (h rfl)

theorem rhoTarget_of_proofTree (p : OrderedConsumerPair) :
    proofTreeTarget rhoSystem (rhoProofTreeEquiv.symm p) = rhoTarget (leftoverConsumer p) := by
  rcases p with ⟨⟨x, y⟩, hne⟩
  cases x <;> cases y
  · exact absurd rfl hne
  · change remainingBag rhoLabel [coinOcc false, consumerOcc .a, consumerOcc .b] = rhoTarget .c
    decide
  · change remainingBag rhoLabel [coinOcc false, consumerOcc .a, consumerOcc .c] = rhoTarget .b
    decide
  · change remainingBag rhoLabel [coinOcc false, consumerOcc .b, consumerOcc .a] = rhoTarget .c
    decide
  · exact absurd rfl hne
  · change remainingBag rhoLabel [coinOcc false, consumerOcc .b, consumerOcc .c] = rhoTarget .a
    decide
  · change remainingBag rhoLabel [coinOcc false, consumerOcc .c, consumerOcc .a] = rhoTarget .b
    decide
  · change remainingBag rhoLabel [coinOcc false, consumerOcc .c, consumerOcc .b] = rhoTarget .a
    decide
  · exact absurd rfl hne

theorem leftoverConsumer_filter_card (ch : RhoConsumer) :
    (Finset.univ.filter (fun p : OrderedConsumerPair => leftoverConsumer p = ch)).card = 2 := by
  cases ch with
  | a =>
      have hSet : Finset.univ.filter (fun p : OrderedConsumerPair => leftoverConsumer p = .a) =
          {⟨(.b, .c), by decide⟩, ⟨(.c, .b), by decide⟩} := by
        ext ⟨⟨x, y⟩, hne⟩
        rw [Finset.mem_filter]
        cases x <;> cases y <;>
          first
          | exact absurd rfl hne
          | (dsimp only [leftoverConsumer]; simp only [Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]; decide)
      rw [hSet]; decide
  | b =>
      have hSet : Finset.univ.filter (fun p : OrderedConsumerPair => leftoverConsumer p = .b) =
          {⟨(.a, .c), by decide⟩, ⟨(.c, .a), by decide⟩} := by
        ext ⟨⟨x, y⟩, hne⟩
        rw [Finset.mem_filter]
        cases x <;> cases y <;>
          first
          | exact absurd rfl hne
          | (dsimp only [leftoverConsumer]; simp only [Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]; decide)
      rw [hSet]; decide
  | c =>
      have hSet : Finset.univ.filter (fun p : OrderedConsumerPair => leftoverConsumer p = .c) =
          {⟨(.a, .b), by decide⟩, ⟨(.b, .a), by decide⟩} := by
        ext ⟨⟨x, y⟩, hne⟩
        rw [Finset.mem_filter]
        cases x <;> cases y <;>
          first
          | exact absurd rfl hne
          | (dsimp only [leftoverConsumer]; simp only [Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]; decide)
      rw [hSet]; decide

/-- **Concrete `RhoCost` `12 → 6 → 3` Numerical Control (`control_rhoCost_12_6_3`)**:
In the 2-identical-coin + 3-consumer multiset configuration `rhoSystem`:
1. `Fintype.card (LabelSym rhoLabel) = 2` (`2!` coin symmetry);
2. `Fintype.card RhoOccFiring = 12` (occurrence-sensitive position firings);
3. `Fintype.card (ProofTree rhoSystem) = 6` (value-level proof trees);
4. For EVERY firing `f : RhoOccFiring`, the proof-tree fiber has exact cardinality `2`,
   derived directly from the general orbit-stabilizer theorem `fiber_card_eq_orbit_index`;
5. `Finset.card (Finset.image (proofTreeTarget rhoSystem) Finset.univ) = 3` (distinct
   remaining-multiset HO successor states);
6. Each of the `3` final HO successor states is reached by exactly `2` distinct value-level
   proof trees and `4` occurrence-sensitive firings! -/
theorem control_rhoCost_12_6_3 :
    Fintype.card (LabelSym rhoLabel) = 2 ∧
    Fintype.card RhoOccFiring = 12 ∧
    Fintype.card (ProofTree rhoSystem) = 6 ∧
    (∀ f : RhoOccFiring,
      haveI : Fintype (Fiber rhoSystem f) := inferInstance
      Fintype.card (Fiber rhoSystem f) = 2) ∧
    Finset.card (Finset.image (proofTreeTarget rhoSystem) Finset.univ) = 3 ∧
    (∀ ch : RhoConsumer,
      (Finset.univ.filter (fun q : ProofTree rhoSystem =>
        proofTreeTarget rhoSystem q = rhoTarget ch)).card = 2 ∧
      (Finset.univ.filter (fun f : RhoOccFiring =>
        firingTarget rhoSystem f = rhoTarget ch)).card = 4) := by
  have hSymCard : Fintype.card (LabelSym rhoLabel) = 2 := by
    rw [Fintype.card_congr rhoLabelSymEquivBool]
    decide
  have hOccCard : Fintype.card RhoOccFiring = 12 := by
    rw [Fintype.card_congr rhoFiringEquiv, Fintype.card_prod, Fintype.card_bool,
      card_orderedConsumerPair]
  have hPTCard : Fintype.card (ProofTree rhoSystem) = 6 := by
    rw [Fintype.card_congr rhoProofTreeEquiv, card_orderedConsumerPair]
  have hFiber2 : ∀ f : RhoOccFiring, Fintype.card (Fiber rhoSystem f) = 2 := by
    intro f
    classical
    have hUniq : Unique (Stab rhoSystem f) := ⟨⟨1⟩, rhoStab_eq_one f⟩
    have hStab1 : Fintype.card (Stab rhoSystem f) = 1 :=
      @Fintype.card_unique (Stab rhoSystem f) hUniq _
    have hOS := (fiber_card_eq_orbit_index rhoSystem f).2
    rw [hStab1, Nat.mul_one] at hOS
    exact hOS.trans (by convert hSymCard; rfl)
  have hImgEq : Finset.image (proofTreeTarget rhoSystem) Finset.univ =
      Finset.image rhoTarget Finset.univ := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨leftoverConsumer (rhoProofTreeEquiv q), ?_⟩
      have hInv := rhoTarget_of_proofTree (rhoProofTreeEquiv q)
      simpa using hInv.symm
    · rintro ⟨ch, rfl⟩
      cases ch with
      | a =>
          refine ⟨rhoProofTreeEquiv.symm ⟨(.b, .c), by decide⟩, ?_⟩
          simpa [leftoverConsumer] using rhoTarget_of_proofTree ⟨(.b, .c), by decide⟩
      | b =>
          refine ⟨rhoProofTreeEquiv.symm ⟨(.a, .c), by decide⟩, ?_⟩
          simpa [leftoverConsumer] using rhoTarget_of_proofTree ⟨(.a, .c), by decide⟩
      | c =>
          refine ⟨rhoProofTreeEquiv.symm ⟨(.a, .b), by decide⟩, ?_⟩
          simpa [leftoverConsumer] using rhoTarget_of_proofTree ⟨(.a, .b), by decide⟩
  have hImgCard : Finset.card (Finset.image (proofTreeTarget rhoSystem) Finset.univ) = 3 := by
    rw [hImgEq, Finset.card_image_of_injective _ rhoTarget_injective]
    decide
  have hPreimages : ∀ ch : RhoConsumer,
      (Finset.univ.filter (fun q : ProofTree rhoSystem =>
        proofTreeTarget rhoSystem q = rhoTarget ch)).card = 2 ∧
      (Finset.univ.filter (fun f : RhoOccFiring =>
        firingTarget rhoSystem f = rhoTarget ch)).card = 4 := by
    intro ch
    have hPT : (Finset.univ.filter (fun q : ProofTree rhoSystem =>
        proofTreeTarget rhoSystem q = rhoTarget ch)).card =
        (Finset.univ.filter (fun p : OrderedConsumerPair =>
          leftoverConsumer p = ch)).card := by
      refine Finset.card_bij (fun q _ => rhoProofTreeEquiv q) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hEq := rhoTarget_of_proofTree (rhoProofTreeEquiv q)
        simp only [Equiv.symm_apply_apply] at hEq
        exact rhoTarget_injective (hEq.symm.trans hq)
      · intro q₁ _ q₂ _ hEq
        exact rhoProofTreeEquiv.injective hEq
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨rhoProofTreeEquiv.symm p, ?_, rhoProofTreeEquiv.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [rhoTarget_of_proofTree, hp]
    have hPT2 : (Finset.univ.filter (fun q : ProofTree rhoSystem =>
        proofTreeTarget rhoSystem q = rhoTarget ch)).card = 2 := by
      rw [hPT, leftoverConsumer_filter_card ch]
    have hPTq : ∀ f : RhoOccFiring,
        rhoProofTreeEquiv (toProofTree rhoSystem f) = (rhoFiringEquiv f).2 :=
      fun _ => rfl
    have hFiringTgt : ∀ f : RhoOccFiring,
        firingTarget rhoSystem f = rhoTarget (leftoverConsumer (rhoFiringEquiv f).2) := by
      intro f
      have hT := rhoTarget_of_proofTree (rhoFiringEquiv f).2
      rw [← hPTq f, Equiv.symm_apply_apply, proofTreeTarget_toProofTree] at hT
      exact hT
    have hOcc : (Finset.univ.filter (fun f : RhoOccFiring =>
        firingTarget rhoSystem f = rhoTarget ch)).card =
        ((Finset.univ : Finset Bool) ×ˢ
          Finset.univ.filter (fun p : OrderedConsumerPair => leftoverConsumer p = ch)).card := by
      refine Finset.card_bij (fun f _ => rhoFiringEquiv f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hf ⊢
        exact rhoTarget_injective ((hFiringTgt f).symm.trans hf)
      · intro f₁ _ f₂ _ hEq
        exact rhoFiringEquiv.injective hEq
      · intro bp hbp
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hbp
        refine ⟨rhoFiringEquiv.symm bp, ?_, rhoFiringEquiv.apply_symm_apply bp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hFiringTgt (rhoFiringEquiv.symm bp), rhoFiringEquiv.apply_symm_apply, hbp]
    have hOcc4 : (Finset.univ.filter (fun f : RhoOccFiring =>
        firingTarget rhoSystem f = rhoTarget ch)).card = 4 := by
      rw [hOcc, Finset.card_product, Finset.card_univ, Fintype.card_bool,
        leftoverConsumer_filter_card ch]
    exact ⟨hPT2, hOcc4⟩
  exact ⟨hSymCard, hOccCard, hPTCard, hFiber2, hImgCard, hPreimages⟩

end RhoCost1263

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.IndGSLTLifting
