module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.IdempotentOneBasing
public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.InvolutionRows

/-!
# One convergent rule with undecidable finite separation

There is one rewrite rule `undecidableRule` in one binary operation, without constants, that is
terminating and confluent on all terms, and a sequence of pairs `(ruleInputTerm e, ruleAcceptTerm)`
of terms in one variable, such that whether a finite model separates a pair is undecidable. Equality
in the free algebra is decided by normal forms, and there all pairs are different.

* `undecidableRule_convergent`, `ruleNormalForm_spec`: the rule is convergent, with a computable
  normal form.
* `undecidableRule_distinct_normal_forms`, `undecidableRule_one_var`,
  `undecidableRule_normalForms_separate_all`: for every `e` both terms are in normal form, use one
  variable, and differ in the algebra of normal forms at its generator.
* `undecidableRule_finSep_not_computable`, `undecidableRule_query_pairs_not_computable`: finite
  separation is not computable.
* `undecidableRule_effective`: it is recursively enumerable, its complement is not, and no
  computable function bounds the size of a least separating model.
* `undecidableRule_finite_quotient_iff`, `undecidableRule_finite_quotient_not_computable`: the same
  for finite quotients of the algebra of normal forms.
* `finSepMGround_iff`, `undecidableRule_ground_convergent_and_not_computable`: the same for ground
  terms over a new constant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.SingleRuleUndecidable

open FixedRewriteSystem Relation Turing.ToPartrec Encodings.BinaryWithConstants Magma
open Encodings.BoundedChecking Magma.EffectiveConsequences Magma.Tables Magma.Variables
open SingleLaw.Undecidable Magma.Coding SingleLaw.Effective Magma.Rewriting PresentationTransfer
open ConvergentRules.NoConvergentPresentation ConvergentRules.EnforcingRule
open ConvergentRules.InvolutionRows ConvergentRules.IdempotentOneBasing

/-! ## 1. The rule and the pairs of terms -/

/-- One rewrite rule in one binary operation, without constants, that is convergent and has
undecidable finite separation. -/
def undecidableRule : MagmaTerm × MagmaTerm :=
  enforcingRule (translateMOp idempotentLaw.1) (translateMOp idempotentLaw.2)

/-- The first term of the pair for input `e`, in one variable. -/
noncomputable def ruleInputTerm (e : ℕ) : MagmaTerm := translateMOp (idempotentInputTerm e)

/-- The second term of every pair; it does not depend on `e`. -/
def ruleAcceptTerm : MagmaTerm := translateMOp idempotentAcceptTerm

/-- Legality: LHS is not a variable, RHS is a variable, and `Vars(RHS) ⊆ Vars(LHS)`. -/
theorem undecidableRule_wellFormed :
    (∃ a b, undecidableRule.1 = .ap a b) ∧
    (∃ x, undecidableRule.2 = .var x) ∧
    (∀ i, undecidableRule.2.occurs i = true → undecidableRule.1.occurs i = true) := by
  refine ⟨⟨_, _, rfl⟩, ⟨xVar (translateMOp idempotentLaw.1) (translateMOp idempotentLaw.2), rfl⟩, ?_⟩
  intro i hi
  simp only [undecidableRule, enforcingRule, MagmaTerm.occurs] at hi
  have hix : xVar (translateMOp idempotentLaw.1) (translateMOp idempotentLaw.2) = i := by
    simpa [beq_iff_eq] using hi
  subst hix
  exact enforcingRule_occurs_x (translateMOp idempotentLaw.1) (translateMOp idempotentLaw.2)

/-- The rule is terminating and confluent on all terms. -/
theorem undecidableRule_convergent : IsConvergent [undecidableRule] :=
  enforcingRule_convergent (translateMOp idempotentLaw.1) (translateMOp idempotentLaw.2)

/-- For every `e`, the two terms are different normal forms. -/
theorem undecidableRule_distinct_normal_forms (e : ℕ) :
    IsNF [undecidableRule] (ruleInputTerm e) ∧ IsNF [undecidableRule] ruleAcceptTerm ∧ ruleInputTerm e ≠ ruleAcceptTerm :=
  ⟨translateMOp_isNF _ _ (idempotentInputTerm e),
   translateMOp_isNF _ _ idempotentAcceptTerm,
   fun h => idempotentInputTerm_ne_acceptTerm e (translateMOp_injective h)⟩

/-- Both terms use only the variable `0`. -/
theorem undecidableRule_one_var (e : ℕ) (n : ℕ) (hn : n ≠ 0) :
    (ruleInputTerm e).occurs n = false ∧ ruleAcceptTerm.occurs n = false := by
  rw [ruleInputTerm, ruleAcceptTerm, occurs_translateMOp, occurs_translateMOp]
  exact idempotentTerms_one_var e n hn

/-! ## 2. Computing normal forms for a single collapsing rule -/

def lookupBind : List (ℕ × MagmaTerm) → ℕ → Option MagmaTerm
  | [], _ => none
  | (k, v) :: rest, i => if k = i then some v else lookupBind rest i

def matchMTHelper (env : List (ℕ × MagmaTerm)) : MagmaTerm → MagmaTerm → Option (List (ℕ × MagmaTerm))
  | .var i, t =>
      match lookupBind env i with
      | none => some ((i, t) :: env)
      | some u => if u = t then some env else none
  | .ap a b, .ap c d =>
      match matchMTHelper env a c with
      | none => none
      | some env1 => matchMTHelper env1 b d
  | .ap _ _, .var _ => none

def envToSubst (env : List (ℕ × MagmaTerm)) : ℕ → MagmaTerm :=
  fun i => (lookupBind env i).getD (.var 0)

def EnvConsistent (env : List (ℕ × MagmaTerm)) : Prop :=
  ∀ p ∈ env, lookupBind env p.1 = some p.2

def EnvExtends (env env' : List (ℕ × MagmaTerm)) : Prop :=
  ∀ i v, lookupBind env i = some v → lookupBind env' i = some v

theorem envExtends_refl (env : List (ℕ × MagmaTerm)) : EnvExtends env env := fun _ _ h => h

theorem envExtends_trans {e1 e2 e3 : List (ℕ × MagmaTerm)}
    (h12 : EnvExtends e1 e2) (h23 : EnvExtends e2 e3) : EnvExtends e1 e3 :=
  fun i v h => h23 i v (h12 i v h)

theorem matchMTHelper_sound : ∀ (p t : MagmaTerm) (env env' : List (ℕ × MagmaTerm)),
    matchMTHelper env p t = some env' →
    EnvExtends env env' ∧
    ∀ σ : ℕ → MagmaTerm, (∀ i v, lookupBind env' i = some v → σ i = v) → p.subst σ = t
  | .var i, t, env, env', hm => by
      simp only [matchMTHelper] at hm
      cases hlu : lookupBind env i with
      | none =>
          rw [hlu] at hm
          cases Option.some.inj hm
          refine ⟨?_, ?_⟩
          · intro j v hj
            have hne : i ≠ j := fun heq => by subst heq; rw [hlu] at hj; cases hj
            simp [lookupBind, hne, hj]
          · intro σ hσ
            exact hσ i t (by simp [lookupBind])
      | some u =>
          rw [hlu] at hm
          by_cases hut : u = t
          · subst hut
            simp only [↓reduceIte] at hm
            cases Option.some.inj hm
            exact ⟨envExtends_refl env, fun σ hσ => hσ i u hlu⟩
          · simp only [hut, ↓reduceIte] at hm; cases hm
  | .ap a b, .var _, env, env', hm => by simp [matchMTHelper] at hm
  | .ap a b, .ap c d, env, env', hm => by
      simp only [matchMTHelper] at hm
      cases h1 : matchMTHelper env a c with
      | none => rw [h1] at hm; cases hm
      | some env1 =>
          rw [h1] at hm
          obtain ⟨hext1, hsub1⟩ := matchMTHelper_sound a c env env1 h1
          obtain ⟨hext2, hsub2⟩ := matchMTHelper_sound b d env1 env' hm
          refine ⟨envExtends_trans hext1 hext2, fun σ hσ => ?_⟩
          simp only [MagmaTerm.subst]
          rw [hsub1 σ (fun i v hv => hσ i v (hext2 i v hv)), hsub2 σ hσ]

theorem matchMTHelper_complete (σ : ℕ → MagmaTerm) : ∀ (p : MagmaTerm) (env : List (ℕ × MagmaTerm)),
    (∀ i v, lookupBind env i = some v → σ i = v) →
    ∃ env', matchMTHelper env p (p.subst σ) = some env' ∧
      ∀ i v, lookupBind env' i = some v → σ i = v
  | .var i, env, hagree => by
      simp only [matchMTHelper, MagmaTerm.subst]
      cases hlu : lookupBind env i with
      | none =>
          refine ⟨(i, σ i) :: env, rfl, ?_⟩
          intro j v hj
          by_cases hij : i = j
          · subst hij; simp only [lookupBind, ↓reduceIte] at hj; exact Option.some.inj hj
          · simp only [lookupBind, hij, ↓reduceIte] at hj; exact hagree j v hj
      | some u =>
          have hu : σ i = u := hagree i u hlu
          exact ⟨env, by simp [hu], hagree⟩
  | .ap a b, env, hagree => by
      simp only [matchMTHelper, MagmaTerm.subst]
      obtain ⟨env1, hm1, hag1⟩ := matchMTHelper_complete σ a env hagree
      obtain ⟨env2, hm2, hag2⟩ := matchMTHelper_complete σ b env1 hag1
      exact ⟨env2, by rw [hm1]; exact hm2, hag2⟩

/-- Deterministic single-step reducer for a single collapsing rule `(L, .var x)`. -/
def stepCollapsing? (L : MagmaTerm) (x : ℕ) : MagmaTerm → Option MagmaTerm
  | .var i =>
      match matchMTHelper [] L (.var i) with
      | some env => some (envToSubst env x)
      | none => none
  | .ap a b =>
      match matchMTHelper [] L (.ap a b) with
      | some env => some (envToSubst env x)
      | none =>
          match stepCollapsing? L x a with
          | some a' => some (.ap a' b)
          | none =>
              match stepCollapsing? L x b with
              | some b' => some (.ap a b')
              | none => none

theorem stepCollapsing?_sound (L : MagmaTerm) (x : ℕ) : ∀ {t t' : MagmaTerm},
    stepCollapsing? L x t = some t' → MRew [(L, .var x)] t t'
  | .var i, t', hs => by
      simp only [stepCollapsing?] at hs
      cases hm : matchMTHelper [] L (.var i) with
      | none => rw [hm] at hs; cases hs
      | some env =>
          rw [hm] at hs; cases Option.some.inj hs
          obtain ⟨-, hsub⟩ := matchMTHelper_sound L (.var i) [] env hm
          have hL : L.subst (envToSubst env) = .var i :=
            hsub (envToSubst env) (fun k v hv => by simp [envToSubst, hv])
          rw [← hL]
          exact MRew.root (List.mem_singleton.mpr rfl) (envToSubst env)
  | .ap a b, t', hs => by
      simp only [stepCollapsing?] at hs
      cases hm : matchMTHelper [] L (.ap a b) with
      | some env =>
          rw [hm] at hs; cases Option.some.inj hs
          obtain ⟨-, hsub⟩ := matchMTHelper_sound L (.ap a b) [] env hm
          have hL : L.subst (envToSubst env) = .ap a b :=
            hsub (envToSubst env) (fun k v hv => by simp [envToSubst, hv])
          rw [← hL]
          exact MRew.root (List.mem_singleton.mpr rfl) (envToSubst env)
      | none =>
          rw [hm] at hs
          cases ha : stepCollapsing? L x a with
          | some a' =>
              rw [ha] at hs; cases Option.some.inj hs
              exact MRew.apL (stepCollapsing?_sound L x ha)
          | none =>
              rw [ha] at hs
              cases hb : stepCollapsing? L x b with
              | some b' =>
                  rw [hb] at hs; cases Option.some.inj hs
                  exact MRew.apR (stepCollapsing?_sound L x hb)
              | none => rw [hb] at hs; cases hs

theorem stepCollapsing?_none_iff (L : MagmaTerm) (x : ℕ) : ∀ t : MagmaTerm,
    stepCollapsing? L x t = none ↔ IsNF [(L, .var x)] t
  | t => by
      constructor
      · intro hnone t' hrew
        induction hrew with
        | root hr σ =>
            simp only [List.mem_singleton] at hr; cases hr
            obtain ⟨env', hm, -⟩ := matchMTHelper_complete σ L [] (fun _ _ h => by cases h)
            cases hL : L.subst σ with
            | var i =>
                rw [hL] at hm hnone
                simp only [stepCollapsing?, hm] at hnone; cases hnone
            | ap a b =>
                rw [hL] at hm hnone
                simp only [stepCollapsing?, hm] at hnone; cases hnone
        | apL hstep ih =>
            simp only [stepCollapsing?] at hnone
            cases hm : matchMTHelper [] L _ with
            | some _ => rw [hm] at hnone; cases hnone
            | none =>
                rw [hm] at hnone
                cases ha : stepCollapsing? L x _ with
                | some _ => rw [ha] at hnone; cases hnone
                | none => exact ih ha
        | apR hstep ih =>
            simp only [stepCollapsing?] at hnone
            cases hm : matchMTHelper [] L _ with
            | some _ => rw [hm] at hnone; cases hnone
            | none =>
                rw [hm] at hnone
                cases ha : stepCollapsing? L x _ with
                | some _ => rw [ha] at hnone; cases hnone
                | none =>
                    rw [ha] at hnone
                    cases hb : stepCollapsing? L x _ with
                    | some _ => rw [hb] at hnone; cases hnone
                    | none => exact ih hb
      · intro hnf
        cases hs : stepCollapsing? L x t with
        | none => rfl
        | some t' => exact absurd (stepCollapsing?_sound L x hs) (hnf t')

private theorem termSize_var_lt_subst {x : ℕ} (σ : ℕ → MagmaTerm) :
    ∀ {L : MagmaTerm}, (∃ a b, L = .ap a b) → L.occurs x = true → termSize (σ x) < termSize (L.subst σ)
  | .var _, ⟨_, _, h⟩, _ => by cases h
  | .ap a b, _, hx => by
      have hge : ∀ u : MagmaTerm, u.occurs x = true → termSize (σ x) ≤ termSize (u.subst σ) := by
        intro u; induction u with
        | var i =>
            intro hi; have : i = x := by simpa [MagmaTerm.occurs] using hi
            subst this; exact le_refl _
        | ap u1 u2 ih1 ih2 =>
            intro hi; simp only [MagmaTerm.occurs, Bool.or_eq_true] at hi
            simp only [MagmaTerm.subst, termSize]
            rcases hi with h1 | h2
            · have := ih1 h1; omega
            · have := ih2 h2; omega
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at hx
      simp only [MagmaTerm.subst, termSize]
      rcases hx with h1 | h2
      · have := hge a h1; omega
      · have := hge b h2; omega

private theorem termSize_lt_of_mrew_collapsing {L : MagmaTerm} {x : ℕ}
    (hL : ∃ a b, L = .ap a b) (hx : L.occurs x = true) {s t : MagmaTerm}
    (h : MRew [(L, .var x)] s t) : termSize t < termSize s := by
  induction h with
  | root hr σ =>
      simp only [List.mem_singleton] at hr; cases hr
      exact termSize_var_lt_subst σ hL hx
  | apL _ ih => simp only [termSize]; omega
  | apR _ ih => simp only [termSize]; omega

def normCollapsingFuel (L : MagmaTerm) (x : ℕ) : ℕ → MagmaTerm → MagmaTerm
  | 0, t => t
  | fuel + 1, t =>
      match stepCollapsing? L x t with
      | none => t
      | some t' => normCollapsingFuel L x fuel t'

/-- Computes the normal form for a rule `(L, .var x)`. -/
def normCollapsing (L : MagmaTerm) (x : ℕ) (t : MagmaTerm) : MagmaTerm :=
  normCollapsingFuel L x (termSize t) t

theorem normCollapsingFuel_spec {L : MagmaTerm} {x : ℕ} (hL : ∃ a b, L = .ap a b) (hx : L.occurs x = true) :
    ∀ (fuel : ℕ) (t : MagmaTerm), termSize t ≤ fuel →
      ReflTransGen (MRew [(L, .var x)]) t (normCollapsingFuel L x fuel t) ∧
      IsNF [(L, .var x)] (normCollapsingFuel L x fuel t)
  | 0, t, hle => by
      cases t <;> simp [termSize] at hle
  | fuel + 1, t, hle => by
      simp only [normCollapsingFuel]
      cases hs : stepCollapsing? L x t with
      | none => exact ⟨ReflTransGen.refl, (stepCollapsing?_none_iff L x t).mp hs⟩
      | some t' =>
          have hrew := stepCollapsing?_sound L x hs
          have hlt := termSize_lt_of_mrew_collapsing hL hx hrew
          obtain ⟨hsteps, hnf⟩ := normCollapsingFuel_spec hL hx fuel t' (by omega)
          exact ⟨ReflTransGen.head hrew hsteps, hnf⟩

/-- Computes the normal form for `undecidableRule`. -/
def ruleNormalForm (t : MagmaTerm) : MagmaTerm :=
  normCollapsing undecidableRule.1 (xVar (translateMOp idempotentLaw.1) (translateMOp idempotentLaw.2)) t

theorem ruleNormalForm_spec (t : MagmaTerm) :
    ReflTransGen (MRew [undecidableRule]) t (ruleNormalForm t) ∧ IsNF [undecidableRule] (ruleNormalForm t) :=
  normCollapsingFuel_spec (L := undecidableRule.1)
    (x := xVar (translateMOp idempotentLaw.1) (translateMOp idempotentLaw.2))
    ⟨_, _, rfl⟩ (enforcingRule_occurs_x _ _) (termSize t) t (le_refl _)

theorem undecidableRule_derives_iff_ruleNormalForm (s t : MagmaTerm) :
    Derives [undecidableRule] s t ↔ ruleNormalForm s = ruleNormalForm t :=
  convergent_derives_iff_same_nf undecidableRule_convergent
    (ruleNormalForm_spec s).1 (ruleNormalForm_spec s).2
    (ruleNormalForm_spec t).1 (ruleNormalForm_spec t).2

/-! ## 3. Accepting and rejecting runs, and undecidability -/

/-- If `0 ∈ U e`, no finite model of the rule separates `ruleInputTerm e` from `ruleAcceptTerm`. -/
theorem undecidableRule_not_finSep_of_accept {e : ℕ} (hacc : 0 ∈ U e) :
    ¬ FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm := by
  rintro ⟨M, hfin, op, hM, γ, hne⟩
  have _ : Finite M := hfin
  have hPQ : MModels op [(translateMOp idempotentLaw.1, translateMOp idempotentLaw.2)] :=
    enforcingRule_finite_sound hM
  have hIdem : MModels (mOpEval op) [idempotentLaw] := by
    intro r hr δ
    simp only [List.mem_singleton] at hr; subst hr
    have h := hPQ (translateMOp idempotentLaw.1, translateMOp idempotentLaw.2) (List.mem_singleton.mpr rfl) δ
    rwa [eval_translateMOp, eval_translateMOp] at h
  have heq := idempotentLaw_accept hacc hIdem γ
  rw [← eval_translateMOp, ← eval_translateMOp] at heq
  exact hne heq

/-- If `1 ∈ U e`, a finite model of the rule separates them. -/
theorem undecidableRule_finSep_of_reject {e : ℕ} (hrej : 1 ∈ U e) :
    FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm := by
  obtain ⟨A, hfinA, _, opA, e0, hidem, hMod, γ, hne⟩ := idempotentLaw_reject hrej
  have _ : Finite A := hfinA
  refine ⟨InvCarrier A e0, inferInstance, invStar opA e0, ?_, fun i => inA e0 (γ i), ?_⟩
  · exact invStar_models_enforcingRule opA e0 hidem idempotentLaw_both_nonvar.1 idempotentLaw_both_nonvar.2 hMod
  · exact invStar_separates_translateMOp opA e0 hidem (idempotentTerms_not_var e).1 (idempotentTerms_not_var e).2 hne

/-- Finite separation of the pairs `(ruleInputTerm e, ruleAcceptTerm)` is not computable. -/
theorem undecidableRule_finSep_not_computable :
    ¬ ComputablePred (fun e => FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm) := by
  intro hc
  exact U_inseparable ⟨fun e => ¬ FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm, hc.not,
    fun _ h => undecidableRule_not_finSep_of_accept h, fun _ h hn => hn (undecidableRule_finSep_of_reject h)⟩

/-! ## 4. The algebra of normal forms in one variable, and its finite quotients -/

/-- Pure binary terms whose variables all equal `0`. -/
def OneVariableTerm : Type := { t : MagmaTerm // ∀ n, n ≠ 0 → t.occurs n = false }

theorem occurs_subst_false {σ : ℕ → MagmaTerm} {n : ℕ} :
    ∀ t : MagmaTerm, (∀ i, t.occurs i = true → (σ i).occurs n = false) → (t.subst σ).occurs n = false
  | .var i, h => h i (by simp [MagmaTerm.occurs])
  | .ap a b, h => by
      simp only [MagmaTerm.subst, MagmaTerm.occurs, Bool.or_eq_false_iff]
      exact ⟨occurs_subst_false a (fun i hi => h i (by simp [MagmaTerm.occurs, hi])),
             occurs_subst_false b (fun i hi => h i (by simp [MagmaTerm.occurs, hi]))⟩

theorem occurs_subst_true_of {σ : ℕ → MagmaTerm} {i n : ℕ} :
    ∀ t : MagmaTerm, t.occurs i = true → (σ i).occurs n = true → (t.subst σ).occurs n = true
  | .var j, hi, hσ => by
      have hji : j = i := by simpa [MagmaTerm.occurs] using hi
      subst hji; exact hσ
  | .ap a b, hi, hσ => by
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at hi
      simp only [MagmaTerm.subst, MagmaTerm.occurs, Bool.or_eq_true]
      rcases hi with h | h
      · exact Or.inl (occurs_subst_true_of a h hσ)
      · exact Or.inr (occurs_subst_true_of b h hσ)

theorem mrew_preserves_occurs_false {R : List (MagmaTerm × MagmaTerm)}
    (hvars : ∀ r ∈ R, ∀ i, r.2.occurs i = true → r.1.occurs i = true)
    {s t : MagmaTerm} (h : MRew R s t) {n : ℕ} (hs : s.occurs n = false) :
    t.occurs n = false := by
  induction h with
  | root hr σ =>
      apply occurs_subst_false
      intro i hi
      by_contra htrue
      have ht : (σ i).occurs n = true := by cases h' : (σ i).occurs n <;> simp_all
      have h1 := occurs_subst_true_of _ (hvars _ hr i hi) ht
      rw [hs] at h1; exact Bool.false_ne_true h1
  | apL _ ih =>
      simp only [MagmaTerm.occurs, Bool.or_eq_false_iff] at hs ⊢
      exact ⟨ih hs.1, hs.2⟩
  | apR _ ih =>
      simp only [MagmaTerm.occurs, Bool.or_eq_false_iff] at hs ⊢
      exact ⟨hs.1, ih hs.2⟩

private theorem eval_congr_occurs {M : Type} (op : M → M → M) {γ₁ γ₂ : ℕ → M} :
    ∀ t : MagmaTerm, (∀ n, t.occurs n = true → γ₁ n = γ₂ n) → t.eval op γ₁ = t.eval op γ₂
  | .var i, h => h i (by simp [MagmaTerm.occurs])
  | .ap a b, h => by
      simp only [MagmaTerm.eval]
      rw [eval_congr_occurs op a (fun n hn => h n (by simp [MagmaTerm.occurs, hn])),
          eval_congr_occurs op b (fun n hn => h n (by simp [MagmaTerm.occurs, hn]))]

/-- Equality under the rule, on terms in one variable. -/
def oneVariableSetoid : Setoid OneVariableTerm where
  r a b := Derives [undecidableRule] a.1 b.1
  iseqv := ⟨fun a => Derives.refl a.1, fun h => Derives.symm h, fun h1 h2 => Derives.trans h1 h2⟩

/-- The free algebra of the rule on one generator. -/
def OneVariableNormalForms : Type := Quotient oneVariableSetoid

def generator : OneVariableNormalForms := Quotient.mk oneVariableSetoid ⟨.var 0, fun n hn => by simp [MagmaTerm.occurs, Ne.symm hn]⟩

def normalFormMul : OneVariableNormalForms → OneVariableNormalForms → OneVariableNormalForms :=
  Quotient.lift₂
    (fun a b => Quotient.mk oneVariableSetoid ⟨.ap a.1 b.1, fun n hn => by
      simp [MagmaTerm.occurs, a.2 n hn, b.2 n hn]⟩)
    (fun _ _ _ _ ha hb => Quotient.sound (Derives.cong ha hb))

theorem eval_normalFormMul_mk (γ : ℕ → OneVariableTerm) :
    ∀ t : MagmaTerm, t.eval normalFormMul (fun i => Quotient.mk oneVariableSetoid (γ i)) =
      Quotient.mk oneVariableSetoid ⟨t.subst (fun i => (γ i).1), fun n hn =>
        occurs_subst_false t (fun i _ => (γ i).2 n hn)⟩
  | .var _ => rfl
  | .ap a b => by
      simp only [MagmaTerm.eval, eval_normalFormMul_mk γ a, eval_normalFormMul_mk γ b]
      rfl

theorem eval_normalFormMul_generator (t : MagmaTerm) (ht : ∀ n, n ≠ 0 → t.occurs n = false) :
    t.eval normalFormMul (fun _ => generator) = Quotient.mk oneVariableSetoid ⟨t, ht⟩ := by
  have hsub : t.subst (fun _ => .var 0) = t := by
    induction t with
    | var k =>
        by_cases hk : k = 0
        · subst hk; rfl
        · have := ht k hk; simp [MagmaTerm.occurs] at this
    | ap a b iha ihb =>
        simp only [MagmaTerm.subst]
        rw [iha (fun n hn => (Bool.or_eq_false_iff.mp (ht n hn)).1),
            ihb (fun n hn => (Bool.or_eq_false_iff.mp (ht n hn)).2)]
  have h := eval_normalFormMul_mk (fun _ => ⟨.var 0, fun n hn => by simp [MagmaTerm.occurs, Ne.symm hn]⟩) t
  simpa [generator, hsub] using h

theorem normalForms_models : MModels normalFormMul [undecidableRule] := by
  intro r hr γ
  simp only [List.mem_singleton] at hr; subst hr
  have hrep : ∀ i, ∃ a : OneVariableTerm, Quotient.mk oneVariableSetoid a = γ i := fun i => Quotient.exists_rep (γ i)
  choose σ hσ using hrep
  have hγ : γ = fun i => Quotient.mk oneVariableSetoid (σ i) := funext (fun i => (hσ i).symm)
  rw [hγ, eval_normalFormMul_mk, eval_normalFormMul_mk]
  exact Quotient.sound (Derives.ax (List.mem_singleton.mpr rfl) (fun i => (σ i).1))

theorem normalForms_generated (x : OneVariableNormalForms) :
    ∃ t : MagmaTerm, (∀ n, n ≠ 0 → t.occurs n = false) ∧ t.eval normalFormMul (fun _ => generator) = x :=
  Quotient.inductionOn x (fun a => ⟨a.1, a.2, eval_normalFormMul_generator a.1 a.2⟩)

theorem normalForms_eq_iff_derives (a b : OneVariableTerm) :
    (Quotient.mk oneVariableSetoid a = Quotient.mk oneVariableSetoid b) ↔ Derives [undecidableRule] a.1 b.1 :=
  Quotient.eq

/-- The algebra of normal forms in one variable is a model of the rule, is generated by
`generator`, and separates the two terms at its generator, for every `e`. -/
theorem undecidableRule_normalForms_separate_all (e : ℕ) :
    MModels normalFormMul [undecidableRule] ∧
    (∀ x : OneVariableNormalForms, ∃ t : MagmaTerm, (∀ n, n ≠ 0 → t.occurs n = false) ∧ t.eval normalFormMul (fun _ => generator) = x) ∧
    (ruleInputTerm e).eval normalFormMul (fun _ => generator) ≠ ruleAcceptTerm.eval normalFormMul (fun _ => generator) ∧
    ¬ Derives [undecidableRule] (ruleInputTerm e) ruleAcceptTerm := by
  have h1 := fun n hn => (undecidableRule_one_var e n hn).1
  have h2 := fun n hn => (undecidableRule_one_var e n hn).2
  have hnotd : ¬ Derives [undecidableRule] (ruleInputTerm e) ruleAcceptTerm := by
    intro hd
    obtain ⟨hnf1, hnf2, hne⟩ := undecidableRule_distinct_normal_forms e
    exact hne ((convergent_derives_iff_same_nf undecidableRule_convergent
      ReflTransGen.refl hnf1 ReflTransGen.refl hnf2).mp hd)
  refine ⟨normalForms_models, normalForms_generated, ?_, hnotd⟩
  rw [eval_normalFormMul_generator (ruleInputTerm e) h1, eval_normalFormMul_generator ruleAcceptTerm h2]
  intro heq
  exact hnotd ((normalForms_eq_iff_derives ⟨ruleInputTerm e, h1⟩ ⟨ruleAcceptTerm, h2⟩).mp heq)

/-- For terms in one variable, a finite model of the rule separates `s` and `t` exactly if some
homomorphism from `OneVariableNormalForms` to a finite magma separates their classes. -/
theorem undecidableRule_finite_quotient_iff {s t : MagmaTerm}
    (hs : ∀ n, n ≠ 0 → s.occurs n = false) (ht : ∀ n, n ≠ 0 → t.occurs n = false) :
    FinSepM [undecidableRule] s t ↔
      ∃ (F : Type) (_ : Finite F) (opF : F → F → F) (φ : OneVariableNormalForms → F),
        Function.Surjective φ ∧
        (∀ x y, φ (normalFormMul x y) = opF (φ x) (φ y)) ∧
        φ (s.eval normalFormMul (fun _ => generator)) ≠ φ (t.eval normalFormMul (fun _ => generator)) := by
  have heval_hom : ∀ {M : Type} (opM : M → M → M) (φ : OneVariableNormalForms → M),
      (∀ x y, φ (normalFormMul x y) = opM (φ x) (φ y)) →
      ∀ (u : MagmaTerm) (γ : ℕ → OneVariableNormalForms), φ (u.eval normalFormMul γ) = u.eval opM (fun i => φ (γ i)) := by
    intro M opM φ hhom u γ
    induction u with
    | var _ => rfl
    | ap a b iha ihb => simp only [MagmaTerm.eval, hhom, iha, ihb]
  constructor
  · rintro ⟨M, hfin, opM, hM, γ, hne⟩
    have _ : Finite M := hfin
    let ψ : OneVariableNormalForms → M := Quotient.lift (fun a => a.1.eval opM (fun _ => γ 0)) (fun a b hd =>
      (derives_iff_valid [undecidableRule] a.1 b.1).mp hd M opM hM _)
    have hψ_hom : ∀ x y, ψ (normalFormMul x y) = opM (ψ x) (ψ y) := fun x y =>
      Quotient.inductionOn x fun a => Quotient.inductionOn y fun b => rfl
    let F := Set.range ψ
    have _ : Finite F := Subtype.finite
    let opF : F → F → F := fun ⟨x, hx⟩ ⟨y, hy⟩ =>
      ⟨opM x y, by obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨normalFormMul a b, hψ_hom a b⟩⟩
    let φ : OneVariableNormalForms → F := fun x => ⟨ψ x, x, rfl⟩
    refine ⟨F, inferInstance, opF, φ, fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩,
      fun x y => Subtype.ext (hψ_hom x y), ?_⟩
    intro heq
    have hval : ψ (s.eval normalFormMul (fun _ => generator)) = ψ (t.eval normalFormMul (fun _ => generator)) :=
      congrArg Subtype.val heq
    rw [eval_normalFormMul_generator s hs, eval_normalFormMul_generator t ht] at hval
    have hcs : s.eval opM γ = s.eval opM (fun _ => γ 0) :=
      eval_congr_occurs opM s (fun n hn => by
        have h0 : n = 0 := by
          by_contra hne0; rw [hs n hne0] at hn; exact Bool.false_ne_true hn
        rw [h0])
    have hct : t.eval opM γ = t.eval opM (fun _ => γ 0) :=
      eval_congr_occurs opM t (fun n hn => by
        have h0 : n = 0 := by
          by_contra hne0; rw [ht n hne0] at hn; exact Bool.false_ne_true hn
        rw [h0])
    exact hne (by rw [hcs, hct]; exact hval)
  · rintro ⟨F, hfin, opF, φ, hsurj, hhom, hne⟩
    have hMF : MModels opF [undecidableRule] := by
      intro r hr γ
      choose δ hδ using fun i => hsurj (γ i)
      have hγ : γ = fun i => φ (δ i) := funext (fun i => (hδ i).symm)
      rw [hγ, ← heval_hom opF φ hhom r.1 δ, ← heval_hom opF φ hhom r.2 δ, normalForms_models r hr δ]
    refine ⟨F, hfin, opF, hMF, fun _ => φ generator, ?_⟩
    rwa [← heval_hom opF φ hhom s (fun _ => generator), ← heval_hom opF φ hhom t (fun _ => generator)]

/-! ## 5. Enumeration and bounds -/

theorem primrec_sT : Primrec sT :=
  primrec_term_ap.comp (primrec_term_ap.comp Primrec.id Primrec.id) Primrec.id

theorem primrec_r2T : Primrec r2T :=
  primrec_sT.comp (primrec_term_ap.comp Primrec.id primrec_sT)

theorem primrec_rhoT : Primrec ConvergentRules.InvolutionRows.rhoT :=
  primrec_r2T.comp (primrec_r2T.comp primrec_r2T)

theorem primrec_qT : Primrec qT :=
  primrec_term_ap.comp primrec_sT Primrec.id

theorem primrec_tT : Primrec tT :=
  primrec_term_ap.comp (primrec_sT.comp primrec_qT) Primrec.id

theorem primrec_pairT : Primrec₂ pairT :=
  primrec_term_ap.comp (primrec_qT.comp Primrec.fst) (primrec_tT.comp Primrec.snd)

theorem primrec_decT : Primrec decT :=
  primrec_rhoT.comp (primrec_term_ap.comp (primrec_term_ap.comp Primrec.id primrec_sT) Primrec.id)

theorem primrec_mOpT : Primrec₂ mOpT :=
  primrec_decT.comp (primrec_pairT.comp (primrec_rhoT.comp Primrec.fst) (primrec_rhoT.comp Primrec.snd))

def mOp_r3T (t : MagmaTerm) : MagmaTerm := mOpT t (mOpT t t)
def mOp_rStarT (t : MagmaTerm) : MagmaTerm := mOp_r3T (mOpT t t)
def mOp_andStarT (a b : MagmaTerm) : MagmaTerm := mOp_rStarT (mOpT (mOpT a b) (mOp_rStarT (mOpT a b)))
def mOp_obsT3 (t : MagmaTerm) : MagmaTerm := mOp_rStarT (mOpT (translateMOp tagNb) t)

theorem translateMOp_r3T (t : MagmaTerm) : translateMOp (r3T t) = mOp_r3T (translateMOp t) := rfl
theorem translateMOp_rStarT (t : MagmaTerm) : translateMOp (rStarT t) = mOp_rStarT (translateMOp t) := rfl
theorem translateMOp_andStarT (a b : MagmaTerm) :
    translateMOp (andStarT a b) = mOp_andStarT (translateMOp a) (translateMOp b) := rfl
theorem translateMOp_obsT3 (t : MagmaTerm) :
    translateMOp (obsT3 t) = mOp_obsT3 (translateMOp t) := rfl

theorem primrec_mOp_r3T : Primrec mOp_r3T :=
  primrec_mOpT.comp Primrec.id (primrec_mOpT.comp Primrec.id Primrec.id)

theorem primrec_mOp_rStarT : Primrec mOp_rStarT :=
  primrec_mOp_r3T.comp (primrec_mOpT.comp Primrec.id Primrec.id)

theorem primrec_mOp_andStarT : Primrec₂ mOp_andStarT :=
  primrec_mOp_rStarT.comp (primrec_mOpT.comp (primrec_mOpT.comp Primrec.fst Primrec.snd)
    (primrec_mOp_rStarT.comp (primrec_mOpT.comp Primrec.fst Primrec.snd)))

theorem primrec_mOp_obsT3 : Primrec mOp_obsT3 :=
  primrec_mOp_rStarT.comp (primrec_mOpT.comp (Primrec.const (translateMOp tagNb)) Primrec.id)

/-- Translated numeral `mOp(tag1 .suc, ... mOp(tag1 .suc, tag1 .z))`. -/
def ruleNumeral : ℕ → MagmaTerm
  | 0 => translateMOp (tag1 .z)
  | e + 1 => mOpT (translateMOp (tag1 .suc)) (ruleNumeral e)

theorem ruleNumeral_eq : ∀ e : ℕ, translateMOp (numT1 e) = ruleNumeral e
  | 0 => rfl
  | e + 1 => by simp only [numT1, translateMOp, ruleNumeral, ruleNumeral_eq e]

theorem ruleNumeral_primrec : Primrec ruleNumeral := by
  have h : ruleNumeral = fun e => (mOpT (translateMOp (tag1 .suc)))^[e] (translateMOp (tag1 .z)) := by
    funext e; induction e with
    | zero => rfl
    | succ e ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  rw [h]
  exact Primrec.nat_iterate Primrec.id (Primrec.const (translateMOp (tag1 .z)))
    (primrec_mOpT.comp (Primrec.const (translateMOp (tag1 .suc))) Primrec.snd)

noncomputable def wrapRuleInput (numTerm : MagmaTerm) : MagmaTerm :=
  mOp_andStarT (translateMOp guardT3)
    (mOp_obsT3
      (mOpT
        (mOpT
          (mOpT
            (mOpT (translateMOp (tag1 .N)) (translateMOp (trG1 (enc (enCode cU)))))
            (translateMOp (trG1 (enc (enCont .halt)))))
          (mOpT (mOpT (translateMOp (tag1 .cons)) numTerm) (translateMOp (tag1 .nil))))
        (translateMOp (trG1 (enc hnilT)))))

theorem ruleInputTerm_eq_wrap (e : ℕ) : ruleInputTerm e = wrapRuleInput (ruleNumeral e) := by
  rw [ruleInputTerm, idempotentInputTerm, enc_input]
  simp only [trG1, translateMOp_andStarT, translateMOp_obsT3, translateMOp, wrapRuleInput,
    numT1_eq, ruleNumeral_eq]

/-- `e ↦ (ruleInputTerm e, ruleAcceptTerm)` is primitive recursive. -/
theorem ruleTermPair_primrec : Primrec (fun e : ℕ => (ruleInputTerm e, ruleAcceptTerm)) := by
  have h1 : Primrec ruleInputTerm := by
    have heq : ruleInputTerm = fun e => wrapRuleInput (ruleNumeral e) := funext ruleInputTerm_eq_wrap
    rw [heq]
    have hwrap : Primrec wrapRuleInput := by
      unfold wrapRuleInput
      exact primrec_mOp_andStarT.comp (Primrec.const (translateMOp guardT3))
        (primrec_mOp_obsT3.comp
          (primrec_mOpT.comp
            (primrec_mOpT.comp
              (Primrec.const (mOpT (mOpT (translateMOp (tag1 .N))
                (translateMOp (trG1 (enc (enCode cU)))))
                (translateMOp (trG1 (enc (enCont .halt))))))
              (primrec_mOpT.comp
                (primrec_mOpT.comp (Primrec.const (translateMOp (tag1 .cons))) Primrec.id)
                (Primrec.const (translateMOp (tag1 .nil)))))
            (Primrec.const (translateMOp (trG1 (enc hnilT))))))
    exact hwrap.comp ruleNumeral_primrec
  exact h1.pair (Primrec.const ruleAcceptTerm)

/-- The set of pairs of terms that finite models of the rule separate is not computable. -/
theorem undecidableRule_query_pairs_not_computable :
    ¬ ComputablePred (fun p : MagmaTerm × MagmaTerm => FinSepM [undecidableRule] p.1 p.2) := by
  rintro ⟨hdec, hcomp⟩
  exact undecidableRule_finSep_not_computable ⟨fun e => hdec (ruleInputTerm e, ruleAcceptTerm), hcomp.comp ruleTermPair_primrec.to_comp⟩

/-! ### Checking all models of a given size -/

def ruleVariableBound : ℕ := max (maxVar undecidableRule.1) (maxVar undecidableRule.2)
def ruleAssignments (N : ℕ) : List (List ℕ) := allOver (List.range N) ruleVariableBound

private theorem occurs_lt_maxVar_rule : ∀ (t : MagmaTerm) (i : ℕ), t.occurs i = true → i < maxVar t
  | .var n, i, h => by
      have hni : n = i := by simpa [MagmaTerm.occurs] using h
      subst hni; exact Nat.lt_succ_self n
  | .ap a b, i, h => by
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Nat.lt_of_lt_of_le (occurs_lt_maxVar_rule a i h) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (occurs_lt_maxVar_rule b i h) (Nat.le_max_right _ _)

private theorem asgOf_rule_getD {n : ℕ} {γl : List ℕ} (h : γl ∈ ruleAssignments (n + 1)) (i : ℕ) :
    γl.getD i 0 = (asgOf n γl i).val := by
  simp only [asgOf]; symm; apply Nat.mod_eq_of_lt
  obtain ⟨-, hents⟩ := (mem_allOver _ _ _).mp h
  by_cases hi : i < γl.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.mem_range.mp (hents _ (List.getElem_mem hi))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

def ruleAssignmentList {N : ℕ} (γ : ℕ → Fin N) : List ℕ :=
  List.ofFn fun i : Fin ruleVariableBound => (γ i).val

private theorem ruleAssignmentList_mem {N : ℕ} (γ : ℕ → Fin N) : ruleAssignmentList γ ∈ ruleAssignments N := by
  refine (mem_allOver _ _ _).mpr ⟨by simp [ruleAssignmentList], ?_⟩
  intro a ha; simp only [ruleAssignmentList, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha; exact List.mem_range.mpr (γ i).2

private theorem ruleAssignmentList_getD {N : ℕ} (γ : ℕ → Fin N) (i : ℕ) (hi : i < ruleVariableBound) :
    (ruleAssignmentList γ).getD i 0 = (γ i).val := by
  simp only [ruleAssignmentList]; rw [Magma.Tables.getD_ofFn _ _ _ hi]

private theorem modelsRule_iff {n : ℕ} (op : Fin (n + 1) → Fin (n + 1) → Fin (n + 1))
    (T : List (List ℕ)) (hT : ∀ i j : Fin (n + 1), (T.getD i []).getD j 0 = (op i j).val) :
    MModels op [undecidableRule] ↔ (ruleAssignments (n + 1)).all (fun γl => allPairs T γl [undecidableRule]) = true := by
  simp only [List.all_eq_true, allPairs, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
  constructor
  · intro hM γl hγl
    have key := hM undecidableRule (List.mem_singleton.mpr rfl) (asgOf n γl)
    rw [evalT_eq op T hT (asgOf n γl) γl undecidableRule.1 (fun i _ => asgOf_rule_getD hγl i),
        evalT_eq op T hT (asgOf n γl) γl undecidableRule.2 (fun i _ => asgOf_rule_getD hγl i), key]
  · intro h r hr γ
    simp only [List.mem_singleton] at hr; subst hr
    have key := h (ruleAssignmentList γ) (ruleAssignmentList_mem γ)
    have h1 : ∀ i, undecidableRule.1.occurs i = true → (ruleAssignmentList γ).getD i 0 = (γ i).val := fun i hi =>
      ruleAssignmentList_getD γ i (Nat.lt_of_lt_of_le (occurs_lt_maxVar_rule undecidableRule.1 i hi) (Nat.le_max_left _ _))
    have h2 : ∀ i, undecidableRule.2.occurs i = true → (ruleAssignmentList γ).getD i 0 = (γ i).val := fun i hi =>
      ruleAssignmentList_getD γ i (Nat.lt_of_lt_of_le (occurs_lt_maxVar_rule undecidableRule.2 i hi) (Nat.le_max_right _ _))
    rw [evalT_eq op T hT γ _ undecidableRule.1 h1, evalT_eq op T hT γ _ undecidableRule.2 h2] at key
    exact Fin.ext key

noncomputable def ruleInputContext : MagmaTerm := wrapRuleInput (.var 1)

def mOpEvalT (T : List (List ℕ)) (a b : ℕ) : ℕ :=
  evalT T [a, b] (mOpT (.var 0) (.var 1))

theorem mOpEvalT_eq {N : ℕ} (op : Fin N → Fin N → Fin N) (T : List (List ℕ))
    (hT : ∀ i j : Fin N, (T.getD i []).getD j 0 = (op i j).val) (a b : Fin N) :
    mOpEvalT T a b = (mOpEval op a b).val := by
  have h01 : ∀ i, (mOpT (.var 0) (.var 1)).occurs i = true → i = 0 ∨ i = 1 := fun i hi => by
    simp only [occurs_mOpT, MagmaTerm.occurs, Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with h | h <;> omega
  have hev : mOpEval op a b = (mOpT (.var 0) (.var 1)).eval op (fun k => if k = 0 then a else b) := rfl
  rw [mOpEvalT, hev]
  apply evalT_eq op T hT
  intro i hi
  rcases h01 i hi with rfl | rfl <;> rfl

theorem ruleNumeral_eval {M : Type} (op : M → M → M) (γ : ℕ → M) :
    ∀ e, (ruleNumeral e).eval op γ =
      (fun v => mOpEval op ((translateMOp (tag1 .suc)).eval op γ) v)^[e]
        ((translateMOp (tag1 .z)).eval op γ)
  | 0 => rfl
  | e + 1 => by rw [Function.iterate_succ_apply', ← ruleNumeral_eval op γ e]; rfl

def ruleNumeralValue (T : List (List ℕ)) (c e : ℕ) : ℕ :=
  (fun v => mOpEvalT T (evalT T [c] (translateMOp (tag1 .suc))) v)^[e]
    (evalT T [c] (translateMOp (tag1 .z)))

noncomputable def ruleInputValue (T : List (List ℕ)) (c e : ℕ) : ℕ :=
  evalT T [c, ruleNumeralValue T c e] ruleInputContext

private theorem qFlagCtx_occurs (i : ℕ) (h : ruleInputContext.occurs i = true) : i = 0 ∨ i = 1 := by
  by_contra hne
  have h0 : i ≠ 0 := fun h0 => hne (Or.inl h0)
  have h1 : i ≠ 1 := fun h1 => hne (Or.inr h1)
  have hg : guardT3.occurs i = false := by
    simp [guardT3, occurs_andStarT, occurs_rStarT, MagmaTerm.occurs, Ne.symm h0, comb1_occurs i h0]
  have hnb : tagNb.occurs i = false := by simp [tagNb, comb1_occurs i h0]
  have hf : ruleInputContext.occurs i = false := by
    simp [ruleInputContext, wrapRuleInput, mOp_andStarT, mOp_rStarT, mOp_r3T, mOp_obsT3,
      occurs_mOpT, occurs_translateMOp, hg, hnb, tag1_occurs _ i h0, trG1_occurs i h0,
      MagmaTerm.occurs, Ne.symm h1]
  rw [hf] at h; exact Bool.false_ne_true h

private theorem ruleInputTerm_eval_ctx {M : Type} (op : M → M → M) (γ : ℕ → M) (e : ℕ) :
    (ruleInputTerm e).eval op γ =
      ruleInputContext.eval op (fun i => if i = 1 then (ruleNumeral e).eval op γ else γ i) := by
  let δ : ℕ → M := fun i => if i = 1 then (ruleNumeral e).eval op γ else γ i
  have hcongr0 : ∀ t : MagmaTerm, (∀ n, n ≠ 0 → t.occurs n = false) → t.eval op δ = t.eval op γ := by
    intro t ht
    apply eval_congr_occurs op t
    intro i hi
    have h0 : i = 0 := by by_contra hne; rw [ht i hne] at hi; exact Bool.false_ne_true hi
    rw [h0]; rfl
  have hg0 : ∀ n, n ≠ 0 → (translateMOp guardT3).occurs n = false := fun n hn => by
    rw [occurs_translateMOp]; simp [guardT3, occurs_andStarT, occurs_rStarT, MagmaTerm.occurs, Ne.symm hn, comb1_occurs n hn]
  have hnb0 : ∀ n, n ≠ 0 → (translateMOp tagNb).occurs n = false := fun n hn => by
    rw [occurs_translateMOp]; simp [tagNb, comb1_occurs n hn]
  have htag0 : ∀ s n, n ≠ 0 → (translateMOp (tag1 s)).occurs n = false := fun s n hn => by
    rw [occurs_translateMOp]; exact tag1_occurs s n hn
  have htr0 : ∀ b n, n ≠ 0 → (translateMOp (trG1 b)).occurs n = false := fun b n hn => by
    rw [occurs_translateMOp]; exact trG1_occurs n hn b
  rw [ruleInputTerm_eq_wrap, ruleInputContext, wrapRuleInput, wrapRuleInput]
  simp only [mOp_andStarT, mOp_rStarT, mOp_r3T, mOp_obsT3, eval_mOpT, MagmaTerm.eval]
  rw [hcongr0 _ hg0, hcongr0 _ hnb0, hcongr0 _ (htag0 .N), hcongr0 _ (htag0 .cons),
      hcongr0 _ (htag0 .nil), hcongr0 _ (htr0 _), hcongr0 _ (htr0 _), hcongr0 _ (htr0 _)]
  simp

private theorem ruleInputValue_eq {N : ℕ} (op : Fin N → Fin N → Fin N) (T : List (List ℕ))
    (hT : ∀ i j : Fin N, (T.getD i []).getD j 0 = (op i j).val) (c : Fin N) (e : ℕ) :
    ruleInputValue T c e = ((ruleInputTerm e).eval op (fun _ => c)).val := by
  have htag0 : ∀ s i, (translateMOp (tag1 s)).occurs i = true → i = 0 := fun s i hi => by
    by_contra h0; rw [occurs_translateMOp, tag1_occurs s i h0] at hi; exact Bool.false_ne_true hi
  have hz : evalT T [c] (translateMOp (tag1 .z)) = ((translateMOp (tag1 .z)).eval op (fun _ => c)).val :=
    evalT_eq op T hT _ [c] _ (fun i hi => by rw [htag0 _ _ hi]; rfl)
  have hs : evalT T [c] (translateMOp (tag1 .suc)) = ((translateMOp (tag1 .suc)).eval op (fun _ => c)).val :=
    evalT_eq op T hT _ [c] _ (fun i hi => by rw [htag0 _ _ hi]; rfl)
  have hnum : ∀ k, ruleNumeralValue T c k = ((ruleNumeral k).eval op (fun _ => c)).val := by
    intro k; induction k with
    | zero => exact hz
    | succ k ih =>
        unfold ruleNumeralValue at ih ⊢
        rw [Function.iterate_succ_apply', ih, hs, ruleNumeral_eval op _ (k + 1),
            Function.iterate_succ_apply', ← ruleNumeral_eval]
        exact mOpEvalT_eq op T hT _ _
  rw [ruleInputTerm_eval_ctx, ruleInputValue, hnum]
  apply evalT_eq op T hT
  intro i hi
  rcases qFlagCtx_occurs i hi with rfl | rfl <;> rfl

private theorem ruleAcceptTerm_eq {N : ℕ} (op : Fin N → Fin N → Fin N) (T : List (List ℕ))
    (hT : ∀ i j : Fin N, (T.getD i []).getD j 0 = (op i j).val) (c : Fin N) :
    evalT T [c] ruleAcceptTerm = (ruleAcceptTerm.eval op (fun _ => c)).val :=
  evalT_eq op T hT _ [c] _ (fun i hi => by
    have h0 : i = 0 := by
      by_contra hne; rw [(undecidableRule_one_var 0 i hne).2] at hi; exact Bool.false_ne_true hi
    rw [h0]; rfl)

/-- Checks all tables of a given size for a model of the rule that separates the pair of `e`. -/
noncomputable def checkRule (p : ℕ × ℕ) : Bool :=
  (tablesN (p.2 + 1)).any fun T =>
    (ruleAssignments (p.2 + 1)).all (fun γl => allPairs T γl [undecidableRule]) &&
      (List.range (p.2 + 1)).any fun c => !(ruleInputValue T c p.1 == evalT T [c] ruleAcceptTerm)

theorem checkRule_iff (e n : ℕ) :
    checkRule (e, n) = true ↔ FinSepWithin [undecidableRule] (ruleInputTerm e) ruleAcceptTerm n := by
  simp only [checkRule, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    List.mem_range]
  constructor
  · rintro ⟨T, hT, hall, c, hc, hne⟩
    let op := opOf n T
    have hlook := opOf_lookup hT
    refine ⟨op, (modelsRule_iff op T hlook).mpr hall, fun _ => ⟨c, hc⟩, ?_⟩
    intro heq
    apply hne
    rw [ruleInputValue_eq op T hlook ⟨c, hc⟩ e, ruleAcceptTerm_eq op T hlook ⟨c, hc⟩, heq]
  · rintro ⟨op, hM, γ, hne⟩
    refine ⟨tableList op, tableList_mem op, (modelsRule_iff op _ (tableList_lookup op)).mp hM,
      γ 0, (γ 0).2, ?_⟩
    intro heq
    apply hne
    have hd1 : (ruleInputTerm e).eval op γ = (ruleInputTerm e).eval op (fun _ => γ 0) :=
      eval_congr_occurs op (ruleInputTerm e) (fun i hi => by
        have h0 : i = 0 := by by_contra h; rw [(undecidableRule_one_var e i h).1] at hi; exact Bool.false_ne_true hi
        rw [h0])
    have hd2 : ruleAcceptTerm.eval op γ = ruleAcceptTerm.eval op (fun _ => γ 0) :=
      eval_congr_occurs op ruleAcceptTerm (fun i hi => by
        have h0 : i = 0 := by by_contra h; rw [(undecidableRule_one_var e i h).2] at hi; exact Bool.false_ne_true hi
        rw [h0])
    rw [hd1, hd2]
    apply Fin.ext
    rw [← ruleInputValue_eq op _ (tableList_lookup op), ← ruleAcceptTerm_eq op _ (tableList_lookup op)]
    exact heq

theorem checkRule_primrec : Primrec checkRule := by
  have hN : Primrec (fun p : ℕ × ℕ => p.2 + 1) := Primrec.succ.comp Primrec.snd
  have hrows : Primrec (fun N : ℕ => rowsN N) :=
    allOver_primrec.comp Primrec.list_range Primrec.id
  have htables : Primrec (fun p : ℕ × ℕ => tablesN (p.2 + 1)) :=
    allOver_primrec.comp (hrows.comp hN) hN
  have hassigns : Primrec (fun p : ℕ × ℕ => ruleAssignments (p.2 + 1)) :=
    allOver_primrec.comp (Primrec.list_range.comp hN) (Primrec.const ruleVariableBound)
  have hlaws : Primrec₂ (fun (p : ℕ × ℕ) (T : List (List ℕ)) =>
      (ruleAssignments (p.2 + 1)).all (fun γl => allPairs T γl [undecidableRule])) :=
    Primrec.list_all (hassigns.comp Primrec.fst)
      ((allPairs_primrec [undecidableRule]).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hmOpT : Primrec (fun x : (List (List ℕ) × ℕ) × ℕ => mOpEvalT x.1.1 x.1.2 x.2) :=
    (evalT_primrec (mOpT (.var 0) (.var 1))).comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
  have hval : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => ruleNumeralValue x.1.2 x.2 x.1.1.1) := by
    have hT : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have hc1 : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => [x.2]) :=
      Primrec.list_cons.comp Primrec.snd (Primrec.const [])
    have hsuc : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
        evalT x.1.2 [x.2] (translateMOp (tag1 .suc))) :=
      (evalT_primrec _).comp (Primrec.pair hT hc1)
    have hzer : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
        evalT x.1.2 [x.2] (translateMOp (tag1 .z))) :=
      (evalT_primrec _).comp (Primrec.pair hT hc1)
    exact Primrec.nat_iterate (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hzer
      (hmOpT.comp (Primrec.pair (Primrec.pair (hT.comp Primrec.fst) (hsuc.comp Primrec.fst)) Primrec.snd))
  have hq : Primrec₂ (fun (pT : (ℕ × ℕ) × List (List ℕ)) (c : ℕ) =>
      !(ruleInputValue pT.2 c pT.1.1 == evalT pT.2 [c] ruleAcceptTerm)) := by
    have hT : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have hin : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => ruleInputValue x.1.2 x.2 x.1.1.1) :=
      (evalT_primrec ruleInputContext).comp (Primrec.pair hT
        (Primrec.list_cons.comp Primrec.snd (Primrec.list_cons.comp hval (Primrec.const []))))
    have hacc : Primrec (fun x : ((ℕ × ℕ) × List (List ℕ)) × ℕ => evalT x.1.2 [x.2] ruleAcceptTerm) :=
      (evalT_primrec ruleAcceptTerm).comp (Primrec.pair hT (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
    exact Primrec.not.comp (Primrec.beq.comp hin hacc)
  have hinner : Primrec₂ (fun (p : ℕ × ℕ) (T : List (List ℕ)) =>
      (ruleAssignments (p.2 + 1)).all (fun γl => allPairs T γl [undecidableRule]) &&
        (List.range (p.2 + 1)).any fun c => !(ruleInputValue T c p.1 == evalT T [c] ruleAcceptTerm)) :=
    Primrec.and.comp hlaws (Primrec.list_any (Primrec.list_range.comp (hN.comp Primrec.fst)) hq)
  exact Primrec.list_any htables hinner

theorem undecidableRule_boundedCheck_computable :
    ComputablePred (fun p : ℕ × ℕ => FinSepWithin [undecidableRule] (ruleInputTerm p.1) ruleAcceptTerm p.2) := by
  refine ⟨fun p => decidable_of_iff (checkRule p = true) (checkRule_iff p.1 p.2), ?_⟩
  refine checkRule_primrec.to_comp.of_eq fun p => ?_
  cases h : checkRule p
  · symm
    apply @decide_eq_false _ (decidable_of_iff (checkRule p = true) (checkRule_iff p.1 p.2))
    intro hp; have := (checkRule_iff p.1 p.2).mpr hp; rw [h] at this; exact Bool.false_ne_true this
  · symm
    exact @decide_eq_true _ (decidable_of_iff (checkRule p = true) (checkRule_iff p.1 p.2))
      ((checkRule_iff p.1 p.2).mp h)

/-- For `undecidableRule` and its pairs of terms:
1. finite separation is recursively enumerable;
2. its complement is not;
3. no computable system of certificates is complete for the complement;
4. no computable function bounds the size of a least separating model. -/
theorem undecidableRule_effective :
    REPred (fun e => FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm) ∧
    ¬ REPred (fun e => ¬ FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm) ∧
    ¬ (∃ C : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => C p.1 p.2) ∧
        ∀ e, (¬ FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm) ↔ ∃ c, C e c) ∧
    ¬ (∃ b : ℕ → ℕ, Computable b ∧
        ∀ e, FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm →
          FinSepWithin [undecidableRule] (ruleInputTerm e) ruleAcceptTerm (b e)) := by
  have hiff : (fun e => FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm) =
      (fun e => ∃ n, FinSepWithin [undecidableRule] (ruleInputTerm e) ruleAcceptTerm n) :=
    funext fun e => propext (finSepM_iff_within [undecidableRule] _ _)
  have hnot : ¬ ComputablePred (fun e => ∃ n, FinSepWithin [undecidableRule] (ruleInputTerm e) ruleAcceptTerm n) := by
    rw [← hiff]; exact undecidableRule_finSep_not_computable
  have hB := undecidableRule_boundedCheck_computable
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hiff]; exact re_of_exists hB
  · have h := compl_not_re hB hnot
    intro hc; apply h
    have heq : (fun e => ¬ FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm) =
        (fun e => ¬ ∃ n, FinSepWithin [undecidableRule] (ruleInputTerm e) ruleAcceptTerm n) :=
      funext fun e => by rw [finSepM_iff_within]
    rwa [heq] at hc
  · rintro ⟨C, hC, hCiff⟩
    exact no_complete_negative_system hB hnot
      ⟨C, hC, fun e => by rw [← finSepM_iff_within]; exact hCiff e⟩
  · rintro ⟨b, hb, hbound⟩
    exact no_computable_bound hB hnot
      ⟨b, hb, fun e he => hbound e ((finSepM_iff_within [undecidableRule] _ _).mpr he)⟩

/-! ## 6. Ground terms over new constants -/

/-- Evaluation of ground terms over `k` fresh nullary parameters in any magma `(M, op)`. -/
def evalGround {k : ℕ} {M : Type} (op : M → M → M) (c : Fin k → M) : ConstantTerm k → M
  | .const i => c i
  | .ap a b => op (evalGround op c a) (evalGround op c b)

/-- Finite separability for ground terms over `k` fresh nullary parameters outside the rule. -/
def FinSepMGround {k : ℕ} (R : List (MagmaTerm × MagmaTerm)) (s t : ConstantTerm k) : Prop :=
  ∃ (M : Type) (_ : Finite M) (op : M → M → M),
    MModels op R ∧ ∃ c : Fin k → M, evalGround op c s ≠ evalGround op c t

/-- Ground convergence (termination + confluence) on `ConstantTerm k`. -/
def GroundConvergent (k : ℕ) (R : List (MagmaTerm × MagmaTerm)) : Prop :=
  WellFounded (fun b a : ConstantTerm k => GroundRew R a b) ∧
  ∀ a b c : ConstantTerm k, ReflTransGen (GroundRew R) a b → ReflTransGen (GroundRew R) a c →
    ∃ d, ReflTransGen (GroundRew R) b d ∧ ReflTransGen (GroundRew R) c d

def variablesToConstants {k : ℕ} (hk : 0 < k) : MagmaTerm → ConstantTerm k
  | .var i => .const (if h : i < k then ⟨i, h⟩ else ⟨0, hk⟩)
  | .ap a b => .ap (variablesToConstants hk a) (variablesToConstants hk b)

theorem variablesToConstants_constantsToVariables {k : ℕ} (hk : 0 < k) :
    ∀ t : ConstantTerm k, variablesToConstants hk (constantsToVariables t) = t
  | .const i => by simp [constantsToVariables, variablesToConstants, i.isLt]
  | .ap a b => by simp [constantsToVariables, variablesToConstants, variablesToConstants_constantsToVariables hk a, variablesToConstants_constantsToVariables hk b]

theorem constantsToVariables_injective {k : ℕ} : Function.Injective (@constantsToVariables k) := by
  intro a b h
  induction a generalizing b with
  | const i =>
      cases b with
      | const j => exact congrArg ConstantTerm.const (Fin.ext (MagmaTerm.var.inj h))
      | ap _ _ => cases h
  | ap a1 a2 ih1 ih2 =>
      cases b with
      | const _ => cases h
      | ap b1 b2 =>
          obtain ⟨h1, h2⟩ := MagmaTerm.ap.inj h
          rw [ih1 h1, ih2 h2]

theorem constantsToVariables_varsLt {k : ℕ} : ∀ t : ConstantTerm k, varsLt k (constantsToVariables t)
  | .const i => i.isLt
  | .ap a b => ⟨constantsToVariables_varsLt a, constantsToVariables_varsLt b⟩

theorem constantsToVariables_variablesToConstants {k : ℕ} (hk : 0 < k) :
    ∀ {t : MagmaTerm}, varsLt k t → constantsToVariables (variablesToConstants hk t) = t
  | .var i, hi => by
      have hik : i < k := hi
      simp [variablesToConstants, constantsToVariables, hik]
  | .ap a b, ⟨ha, hb⟩ => by
      simp [variablesToConstants, constantsToVariables, constantsToVariables_variablesToConstants hk ha,
        constantsToVariables_variablesToConstants hk hb]

theorem varsLt_of_occurs_subst {k : ℕ} {σ : ℕ → MagmaTerm} :
    ∀ {p : MagmaTerm}, varsLt k (p.subst σ) → ∀ i, p.occurs i = true → varsLt k (σ i)
  | .var j, hv, i, hi => by
      have : j = i := by simpa [MagmaTerm.occurs] using hi
      subst this; exact hv
  | .ap a b, ⟨ha, hb⟩, i, hi => by
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at hi
      rcases hi with h | h
      · exact varsLt_of_occurs_subst ha i h
      · exact varsLt_of_occurs_subst hb i h

theorem varsLt_subst_of {k : ℕ} {σ : ℕ → MagmaTerm} :
    ∀ {p : MagmaTerm}, (∀ i, p.occurs i = true → varsLt k (σ i)) → varsLt k (p.subst σ)
  | .var i, h => h i (by simp [MagmaTerm.occurs])
  | .ap a b, h =>
      ⟨varsLt_subst_of (fun i hi => h i (by simp [MagmaTerm.occurs, hi])),
       varsLt_subst_of (fun i hi => h i (by simp [MagmaTerm.occurs, hi]))⟩

/-- Every `MRew` step from `constantsToVariables s` comes from a `GroundRew` step from `s`. -/
theorem mrew_to_groundRew {k : ℕ} (hk : 0 < k) {R : List (MagmaTerm × MagmaTerm)}
    (hvars : ∀ r ∈ R, ∀ i, r.2.occurs i = true → r.1.occurs i = true) :
    ∀ {s : ConstantTerm k} {u : MagmaTerm}, MRew R (constantsToVariables s) u →
      ∃ t : ConstantTerm k, constantsToVariables t = u ∧ GroundRew R s t := by
  intro s u hrew
  generalize hs : constantsToVariables s = s' at hrew
  induction hrew generalizing s with
  | root hr σ =>
      rename_i r
      have hv1 : varsLt k (r.1.subst σ) := hs ▸ constantsToVariables_varsLt s
      let σg : ℕ → ConstantTerm k := fun i => variablesToConstants hk (σ i)
      have hsub1 : constantsToVariables (evalConst σg r.1) = r.1.subst σ := by
        rw [constantsToVariables_evalConst]
        have hcongr : ∀ t : MagmaTerm, (∀ i, t.occurs i = true → constantsToVariables (σg i) = σ i) →
            t.subst (fun i => constantsToVariables (σg i)) = t.subst σ := by
          intro t ht; induction t with
          | var i => exact ht i (by simp [MagmaTerm.occurs])
          | ap a b iha ihb =>
              simp only [MagmaTerm.subst]
              rw [iha (fun i hi => ht i (by simp [MagmaTerm.occurs, hi])),
                  ihb (fun i hi => ht i (by simp [MagmaTerm.occurs, hi]))]
        exact hcongr r.1 (fun i hi => constantsToVariables_variablesToConstants hk (varsLt_of_occurs_subst hv1 i hi))
      have hsub2 : constantsToVariables (evalConst σg r.2) = r.2.subst σ := by
        rw [constantsToVariables_evalConst]
        have hcongr : ∀ t : MagmaTerm, (∀ i, t.occurs i = true → constantsToVariables (σg i) = σ i) →
            t.subst (fun i => constantsToVariables (σg i)) = t.subst σ := by
          intro t ht; induction t with
          | var i => exact ht i (by simp [MagmaTerm.occurs])
          | ap a b iha ihb =>
              simp only [MagmaTerm.subst]
              rw [iha (fun i hi => ht i (by simp [MagmaTerm.occurs, hi])),
                  ihb (fun i hi => ht i (by simp [MagmaTerm.occurs, hi]))]
        exact hcongr r.2 (fun i hi =>
          constantsToVariables_variablesToConstants hk (varsLt_of_occurs_subst hv1 i (hvars r hr i hi)))
      have hs_eq : evalConst σg r.1 = s := constantsToVariables_injective (hsub1.trans hs.symm)
      refine ⟨evalConst σg r.2, hsub2, hs_eq ▸ GroundRew.root hr σg⟩
  | apL _ ih =>
      cases s with
      | const _ => cases hs
      | ap s1 s2 =>
          obtain ⟨h1, h2⟩ := MagmaTerm.ap.inj hs
          obtain ⟨t1, ht1, hgr1⟩ := ih h1
          exact ⟨.ap t1 s2, by simp [constantsToVariables, ht1, h2], GroundRew.apL hgr1⟩
  | apR _ ih =>
      cases s with
      | const _ => cases hs
      | ap s1 s2 =>
          obtain ⟨h1, h2⟩ := MagmaTerm.ap.inj hs
          obtain ⟨t2, ht2, hgr2⟩ := ih h2
          exact ⟨.ap s1 t2, by simp [constantsToVariables, h1, ht2], GroundRew.apR hgr2⟩

theorem mrewStar_to_groundRewStar {k : ℕ} (hk : 0 < k) {R : List (MagmaTerm × MagmaTerm)}
    (hvars : ∀ r ∈ R, ∀ i, r.2.occurs i = true → r.1.occurs i = true)
    {s : ConstantTerm k} {u : MagmaTerm} (h : ReflTransGen (MRew R) (constantsToVariables s) u) :
    ∃ t : ConstantTerm k, constantsToVariables t = u ∧ ReflTransGen (GroundRew R) s t := by
  generalize hs : constantsToVariables s = s' at h
  induction h generalizing s with
  | refl => exact ⟨s, hs, ReflTransGen.refl⟩
  | tail _ hstep ih =>
      obtain ⟨m, hm, hgr⟩ := ih hs
      obtain ⟨t, ht, hstepg⟩ := mrew_to_groundRew hk hvars (hm ▸ hstep)
      exact ⟨t, ht, hgr.tail hstepg⟩

theorem groundRewStar_to_mrewStar {k : ℕ} {R : List (MagmaTerm × MagmaTerm)} {s t : ConstantTerm k}
    (h : ReflTransGen (GroundRew R) s t) : ReflTransGen (MRew R) (constantsToVariables s) (constantsToVariables t) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (groundRew_to_mrew hstep)

/-- A convergent system is convergent on ground terms over `k ≥ 1` new constants. -/
theorem ground_convergent_of_convergent {k : ℕ} (hk : 0 < k) {R : List (MagmaTerm × MagmaTerm)}
    (hvars : ∀ r ∈ R, ∀ i, r.2.occurs i = true → r.1.occurs i = true)
    (hconv : IsConvergent R) : GroundConvergent k R := by
  refine ⟨?_, ?_⟩
  · exact InvImage.wf constantsToVariables hconv.1 |>.mono (fun _ _ h => groundRew_to_mrew h)
  · intro a b c hab hac
    obtain ⟨d, hbd, hcd⟩ := hconv.2 _ _ _ (groundRewStar_to_mrewStar hab) (groundRewStar_to_mrewStar hac)
    obtain ⟨dg, hdg, hbg⟩ := mrewStar_to_groundRewStar hk hvars hbd
    obtain ⟨dg', hdg', hcg⟩ := mrewStar_to_groundRewStar hk hvars hcd
    have heq : dg' = dg := constantsToVariables_injective (hdg'.trans hdg.symm)
    exact ⟨dg, hbg, heq ▸ hcg⟩

theorem ground_isNF_iff {k : ℕ} (hk : 0 < k) {R : List (MagmaTerm × MagmaTerm)}
    (hvars : ∀ r ∈ R, ∀ i, r.2.occurs i = true → r.1.occurs i = true) (s : ConstantTerm k) :
    (∀ u, ¬ GroundRew R s u) ↔ IsNF R (constantsToVariables s) := by
  constructor
  · intro hgnf u hu
    obtain ⟨t, -, hgr⟩ := mrew_to_groundRew hk hvars hu
    exact hgnf t hgr
  · intro hnf u hu
    exact hnf (constantsToVariables u) (groundRew_to_mrew hu)

theorem evalGround_eq_eval_constantsToVariables {k : ℕ} {M : Type} (op : M → M → M)
    (c : Fin k → M) (γ : ℕ → M) (hc : ∀ i : Fin k, γ i.val = c i) :
    ∀ t : ConstantTerm k, evalGround op c t = (constantsToVariables t).eval op γ
  | .const i => (hc i).symm
  | .ap a b => by
      simp [evalGround, constantsToVariables, MagmaTerm.eval,
        evalGround_eq_eval_constantsToVariables op c γ hc a, evalGround_eq_eval_constantsToVariables op c γ hc b]

/-- Exact Translation Between Fresh-Constant Ground Queries and Free-Generator Queries (`k ≥ 1`). -/
theorem finSepMGround_iff {k : ℕ} (hk : 0 < k) (R : List (MagmaTerm × MagmaTerm)) (s t : ConstantTerm k) :
    FinSepMGround R s t ↔ FinSepM R (constantsToVariables s) (constantsToVariables t) := by
  constructor
  · rintro ⟨M, hfin, op, hM, c, hne⟩
    let γ : ℕ → M := fun n => if h : n < k then c ⟨n, h⟩ else c ⟨0, hk⟩
    have hc : ∀ i : Fin k, γ i.val = c i := fun i => by simp [γ, i.isLt]
    refine ⟨M, hfin, op, hM, γ, ?_⟩
    rwa [← evalGround_eq_eval_constantsToVariables op c γ hc s, ← evalGround_eq_eval_constantsToVariables op c γ hc t]
  · rintro ⟨M, hfin, op, hM, γ, hne⟩
    let c : Fin k → M := fun i => γ i.val
    refine ⟨M, hfin, op, hM, c, ?_⟩
    rwa [evalGround_eq_eval_constantsToVariables op c γ (fun _ => rfl) s,
         evalGround_eq_eval_constantsToVariables op c γ (fun _ => rfl) t]

/-- The two terms with a new constant `a₀` in place of the variable. -/
noncomputable def ruleInputGround (e : ℕ) : ConstantTerm 1 := variablesToConstants (by omega) (ruleInputTerm e)
def ruleAcceptGround : ConstantTerm 1 := variablesToConstants (by omega) ruleAcceptTerm

theorem constantsToVariables_ruleInputGround (e : ℕ) : constantsToVariables (ruleInputGround e) = ruleInputTerm e := by
  apply constantsToVariables_variablesToConstants
  have hlt : ∀ t : MagmaTerm, (∀ n, n ≠ 0 → t.occurs n = false) → varsLt 1 t := by
    intro t ht; induction t with
    | var k =>
        by_cases hk : k = 0
        · subst hk; simp only [varsLt]; omega
        · have := ht k hk; simp [MagmaTerm.occurs] at this
    | ap a b iha ihb =>
        exact ⟨iha (fun n hn => (Bool.or_eq_false_iff.mp (ht n hn)).1),
               ihb (fun n hn => (Bool.or_eq_false_iff.mp (ht n hn)).2)⟩
  exact hlt (ruleInputTerm e) (fun n hn => (undecidableRule_one_var e n hn).1)

theorem constantsToVariables_ruleAcceptGround : constantsToVariables ruleAcceptGround = ruleAcceptTerm := by
  apply constantsToVariables_variablesToConstants
  have hlt : ∀ t : MagmaTerm, (∀ n, n ≠ 0 → t.occurs n = false) → varsLt 1 t := by
    intro t ht; induction t with
    | var k =>
        by_cases hk : k = 0
        · subst hk; simp only [varsLt]; omega
        · have := ht k hk; simp [MagmaTerm.occurs] at this
    | ap a b iha ihb =>
        exact ⟨iha (fun n hn => (Bool.or_eq_false_iff.mp (ht n hn)).1),
               ihb (fun n hn => (Bool.or_eq_false_iff.mp (ht n hn)).2)⟩
  exact hlt ruleAcceptTerm (fun n hn => (undecidableRule_one_var 0 n hn).2)

/-- The rule is convergent on ground terms over `k ≥ 1` new constants, and with one new constant
finite separation of ground terms is not computable. -/
theorem undecidableRule_ground_convergent_and_not_computable :
    (∀ k, 0 < k → GroundConvergent k [undecidableRule]) ∧
    (∀ e, (∀ u, ¬ GroundRew [undecidableRule] (ruleInputGround e) u) ∧
          (∀ u, ¬ GroundRew [undecidableRule] ruleAcceptGround u) ∧
          ruleInputGround e ≠ ruleAcceptGround) ∧
    ¬ ComputablePred (fun e => FinSepMGround [undecidableRule] (ruleInputGround e) ruleAcceptGround) := by
  have hvars : ∀ r ∈ [undecidableRule], ∀ i, r.2.occurs i = true → r.1.occurs i = true := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact undecidableRule_wellFormed.2.2
  refine ⟨fun k hk => ground_convergent_of_convergent hk hvars undecidableRule_convergent, ?_, ?_⟩
  · intro e
    obtain ⟨hnf1, hnf2, hne⟩ := undecidableRule_distinct_normal_forms e
    refine ⟨(ground_isNF_iff (by omega) hvars _).mpr (by rw [constantsToVariables_ruleInputGround]; exact hnf1),
            (ground_isNF_iff (by omega) hvars _).mpr (by rw [constantsToVariables_ruleAcceptGround]; exact hnf2),
            fun h => hne (by rw [← constantsToVariables_ruleInputGround, ← constantsToVariables_ruleAcceptGround, h])⟩
  · have heq : (fun e => FinSepMGround [undecidableRule] (ruleInputGround e) ruleAcceptGround) =
        (fun e => FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm) := funext fun e => propext (by
      rw [finSepMGround_iff (by omega), constantsToVariables_ruleInputGround, constantsToVariables_ruleAcceptGround])
    rw [heq]; exact undecidableRule_finSep_not_computable

/-- The problem is undecidable even phrased as a question about finite
quotients of this one specific algebra and its fixed generator. -/
theorem undecidableRule_finite_quotient_not_computable :
    ¬ ComputablePred (fun e : ℕ =>
      ∃ (F : Type) (_ : Finite F) (opF : F → F → F) (φ : OneVariableNormalForms → F),
        Function.Surjective φ ∧ (∀ x y, φ (normalFormMul x y) = opF (φ x) (φ y)) ∧
        φ ((ruleInputTerm e).eval normalFormMul (fun _ => generator)) ≠ φ (ruleAcceptTerm.eval normalFormMul (fun _ => generator))) := by
  intro algorithm
  apply undecidableRule_finSep_not_computable
  have eq := fun e => propext (undecidableRule_finite_quotient_iff
    (s := ruleInputTerm e) (t := ruleAcceptTerm) (fun n hn => (undecidableRule_one_var e n hn).1)
    (fun n hn => (undecidableRule_one_var e n hn).2))
  rw [funext eq]
  exact algorithm

/-- If this algebra were finite, it would witness every positive answer
and the constant affirmative answer would decide the entire family. -/
theorem nf1_infinite : Infinite OneVariableNormalForms := by
  apply not_finite_iff_infinite.mp
  intro hfin
  apply undecidableRule_finSep_not_computable
  refine ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, ?_⟩
  funext e
  have witness : FinSepM [undecidableRule] (ruleInputTerm e) ruleAcceptTerm :=
    ⟨OneVariableNormalForms, hfin, normalFormMul, normalForms_models, fun _ => generator, (undecidableRule_normalForms_separate_all e).2.2.1⟩
  exact propext ⟨fun _ => rfl, fun _ => witness⟩

/-- `undecidableRule` is not a consequence of the packed law: a magma with two elements satisfies
the law but not the rule. -/
theorem undecidableRule_not_implied_by_undecidableLaw :
    ∃ op : Bool → Bool → Bool, MModels op [undecidableLaw] ∧ ¬ MModels op [undecidableRule] := by
  refine ⟨fun _ _ => false, ?_, ?_⟩
  · intro r hr γ
    rw [List.mem_singleton.mp hr]
    rfl
  · intro law
    have impossible := law undecidableRule (List.mem_singleton.mpr rfl) (fun _ => true)
    exact Bool.false_ne_true impossible

end Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.SingleRuleUndecidable
