module

public import Mettapedia.GSLT.Dedukti.LawsOfRuleTyping

/-!
# Rewrite rules with variables and places

A rule as it is checked has variables, places `{t}` and two sides (`RuleForm`). It stands for the rewrite rule in which
the places are filled with their terms (`RuleForm.toRule`): `[x] f {x} --> x` stands for `f x --> x`.

* `RuleForm.Keeps.toRule`: if a rule keeps types, then so does the rewrite rule that it stands for.
* `HasType.of_step`: if the rules of an earlier signature keep the types of a later one, then every step of the earlier
  signature does. So the rules of a file can be looked at one after the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0 Ctx)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile)
open Mettapedia.Logic.Relation (Confluent)

/-! ## The rewrite rule that a checked rule stands for -/

/-- Only the terms for the variables that occur matter. -/
theorem inst_congr {n : Nat} {t : Term} (inside : LF.WellScoped n t) :
    ∀ {σ τ : Nat → Term}, (∀ i < n, σ i = τ i) → inst σ t = inst τ t := by
  have binder {n : Nat} {σ τ : Nat → Term} (same : ∀ i < n, σ i = τ i) :
      ∀ i < n + 1, underBinder σ i = underBinder τ i
    | 0, _ => rfl
    | i + 1, small => congrArg (lift 1 0) (same i (Nat.lt_of_succ_lt_succ small))
  induction inside with
  | srt => exact fun _ => rfl
  | con => exact fun _ => rfl
  | var small => exact fun same => (inst_var _ _).trans ((same _ small).trans (inst_var _ _).symm)
  | pi _ _ first second => exact fun same => by rw [inst_pi, inst_pi, first same, second (binder same)]
  | lam _ _ first second => exact fun same => by rw [inst_lam, inst_lam, first same, second (binder same)]
  | app _ _ first second => exact fun same => by rw [inst_app, inst_app, first same, second same]

namespace RuleForm

/-- A rule with free variables below `n`. -/
def WellScoped : Nat → RuleForm → Prop
  | n, arrow p q => LF.WellScoped n p ∧ LF.WellScoped n q
  | n, «variable» R => WellScoped (n + 1) R
  | n, guarded t R => LF.WellScoped n t ∧ WellScoped (n + 1) R

/-- The rewrite rule that a rule stands for, where its free variables stand for the terms `σ`. -/
def ruleWith : (Nat → Term) → RuleForm → RewriteRule
  | σ, arrow p q => ⟨Dedukti.inst σ p, Dedukti.inst σ q⟩
  | σ, «variable» R => R.ruleWith (underBinder σ)
  | σ, guarded t R => R.ruleWith (consAssignment (Dedukti.inst σ t) σ)

/-- **The rewrite rule that a rule stands for.** Its places `{t}` are filled with their terms. -/
def toRule (R : RuleForm) : RewriteRule := R.ruleWith .var

/-- The rule `[x] f {x} --> x` stands for `f x --> x`. -/
example : (RuleForm.variable (.guarded (.var 0) (.arrow (.app (.con "f") (.var 0)) (.var 1)))).toRule =
    ⟨.app (.con "f") (.var 0), .var 0⟩ := rfl

section
variable {told used : Theory} {static : String → Prop} {L : RuleTypingLaws told used static} {Δ : Ctx}

theorem underBinder_eq (τ σ : Nat → Term) : (fun i => Dedukti.inst τ (underBinder σ i)) =
    consAssignment (τ 0) fun i => Dedukti.inst (fun j => τ (j + 1)) (σ i) := by
  refine Eq.trans ?_ (consAssignment_comp (τ 0) (fun j => τ (j + 1)) σ)
  refine congrArg (fun (κ : Nat → Term) i => Dedukti.inst κ (underBinder σ i)) (funext fun i => ?_)
  cases i <;> rfl

/-- **If a rule keeps types, then the rewrite rule that it stands for does.** -/
theorem Keeps.ruleWith : ∀ {R : RuleForm} {σ : Nat → Term},
    (∀ τ : Nat → Term, R.Keeps L Δ fun i => Dedukti.inst τ (σ i)) → ∀ (τ : Nat → Term) (T : Term), L.Entries Δ →
      L.Ty Δ (Dedukti.inst τ (R.ruleWith σ).lhs) T →
        ∃ B, L.Ty Δ (Dedukti.inst τ (R.ruleWith σ).lhs) B ∧ L.Ty Δ (Dedukti.inst τ (R.ruleWith σ).rhs) B
  | .arrow p q, σ, keeps, τ, T, entries, typed => by
      have here := keeps τ T entries
      simp only [RuleForm.ruleWith, Dedukti.inst_inst] at typed ⊢
      exact here typed
  | .variable R, σ, keeps, τ, T, entries, typed =>
      Keeps.ruleWith (R := R) (σ := underBinder σ) (fun τ => underBinder_eq τ σ ▸ keeps _ (τ 0)) τ T entries typed
  | .guarded t R, σ, keeps, τ, T, entries, typed => by
      refine Keeps.ruleWith (R := R) (σ := consAssignment (Dedukti.inst σ t) σ) (fun τ => ?_) τ T entries typed
      have here := keeps τ (Dedukti.inst τ (Dedukti.inst σ t)) (.of_eq (Dedukti.inst_inst τ σ t))
      refine cast (congrArg (R.Keeps L Δ) (funext fun i => ?_)) here
      cases i <;> rfl

/-- What a rule without free variables says does not depend on them. -/
theorem keeps_congr : ∀ {R : RuleForm} {n : Nat}, R.WellScoped n → ∀ {σ τ : Nat → Term}, (∀ i < n, σ i = τ i) →
    R.Keeps L Δ σ → R.Keeps L Δ τ
  | .arrow p q, n, inside, σ, τ, same => by
      simp only [RuleForm.Keeps, Dedukti.inst_congr inside.1 same, Dedukti.inst_congr inside.2 same]
      exact id
  | .variable R, n, inside, σ, τ, same => fun keeps a => keeps_congr (R := R) (σ := consAssignment a σ) inside (fun
      | 0, _ => rfl
      | i + 1, small => same i (Nat.lt_of_succ_lt_succ small)) (keeps a)
  | .guarded t R, n, inside, σ, τ, same => fun keeps a given =>
      keeps_congr (R := R) (σ := consAssignment a σ) inside.2 (fun
        | 0, _ => rfl
        | i + 1, small => same i (Nat.lt_of_succ_lt_succ small)) (keeps a (Dedukti.inst_congr inside.1 same ▸ given))

/-- **A rule without free variables that keeps types stands for a rewrite rule that does.** -/
theorem Keeps.toRule {R : RuleForm} (closed : R.WellScoped 0) {σ : Nat → Term} (keeps : R.Keeps L Δ σ)
    (τ : Nat → Term) {T : Term} (entries : L.Entries Δ) (typed : L.Ty Δ (Dedukti.inst τ R.toRule.lhs) T) :
    ∃ B, L.Ty Δ (Dedukti.inst τ R.toRule.lhs) B ∧ L.Ty Δ (Dedukti.inst τ R.toRule.rhs) B :=
  Keeps.ruleWith (fun _ => keeps_congr closed (fun _ small => absurd small (Nat.not_lt_zero _)) keeps) τ T entries typed
end
end RuleForm

/-! ## Steps of an earlier signature -/

section
variable {profile : Profile} {told used : Theory} (contained : told.Extends used)
  (confluent : Confluent (Step used)) (headed : used.Headed) (closedBodies : used.ClosedBodies)
  (closedTypes : used.ClosedTypes) (signature : used.FormedSignature profile) (bodies : used.TypedBodies profile)
  (rules : ∀ rule, told.rule rule → KeepsTypes profile used rule)
include contained confluent headed closedBodies closedTypes signature bodies rules

theorem HasType.of_rootStep {Δ : Ctx} {t u A : Term} (formed : WellFormedCtx profile used Δ)
    (typed : HasType profile used Δ t A) (step : RootStep told t u) : HasType profile used Δ u A := by
  cases step with
  | beta _ _ _ =>
      obtain ⟨_, sorted⟩ := HasType.app_correct closedBodies closedTypes signature formed typed
      exact HasType.beta_root confluent headed closedBodies closedTypes typed sorted
  | delta defined =>
      have defined := contained.body _ _ defined
      obtain ⟨B, found, same⟩ := typed.con_inv
      have body := (bodies _ _ B defined found).weaken_many closedBodies closedTypes Δ
      rw [List.append_nil, (closedBodies _ _ defined).lift, (closedTypes _ B found).lift] at body
      rcases typed.con_cases with declared | ⟨_, sorted⟩
      · rw [found] at declared
        exact Option.some.inj declared ▸ body
      · exact .conv body same sorted
  | rule σ known => exact rules _ known σ Δ A formed typed

/-- **Type preservation for the steps of an earlier signature `told`**, if its rules keep the types of the later one. -/
theorem HasType.of_step {Δ : Ctx} {t A : Term} (formed : WellFormedCtx profile used Δ)
    (typed : HasType profile used Δ t A) : ∀ {u : Term}, Step told t u → HasType profile used Δ u A := by
  have toldHeaded : told.Headed := fun rule known => headed rule (contained.rule rule known)
  have same {t u : Term} (step : Step told t u) : Conv used t u := .rel _ _ (step.mono contained)
  have root {Δ : Ctx} {t u A : Term} (formed : WellFormedCtx profile used Δ) (typed : HasType profile used Δ t A)
      (step : RootStep told t u) : HasType profile used Δ u A :=
    typed.of_rootStep contained confluent headed closedBodies closedTypes signature bodies rules formed step
  induction typed with
  | sort _ =>
      intro _ step
      exact (RootStep.not_srt toldHeaded step.srt_inv).elim
  | var _ =>
      intro _ step
      exact (RootStep.not_var toldHeaded step.var_inv).elim
  | con declared =>
      intro _ step
      exact root formed (.con declared) step.con_inv
  | pi domain body rule first second =>
      intro u step
      rcases step.pi_inv with here | ⟨_, inner, rfl⟩ | ⟨_, inner, rfl⟩
      · exact (RootStep.not_pi toldHeaded here).elim
      · exact .pi (first formed inner) (body.convertHead closedBodies closedTypes (same inner) domain) rule
      · exact .pi domain (second (.cons formed domain) inner) rule
  | lam domain sorted rule body first _ third =>
      intro u step
      rcases step.lam_inv with here | ⟨_, inner, rfl⟩ | ⟨_, inner, rfl⟩
      · exact (RootStep.not_lam toldHeaded here).elim
      · have moved := HasType.lam (first formed inner)
          (sorted.convertHead closedBodies closedTypes (same inner) domain) rule
          (body.convertHead closedBodies closedTypes (same inner) domain)
        exact .conv moved (Conv.pi (.symm _ _ (same inner)) (.refl _)) (.pi domain sorted rule)
      · exact .lam domain sorted rule (third (.cons formed domain) inner)
  | @app _ _ _ _ bodyType function given first second =>
      intro u step
      rcases Step.app_inv step with here | ⟨_, inner, rfl⟩ | ⟨_, inner, rfl⟩
      · exact root formed (.app function given) here
      · exact .app (first formed inner) given
      · obtain ⟨_, target⟩ := HasType.app_correct closedBodies closedTypes signature formed (.app function given)
        exact .conv (.app function (second formed inner))
          (.symm _ _ (Conv.subst0_of_step closedBodies (inner.mono contained) bodyType)) target
  | conv _ equal target ih _ =>
      intro _ step
      exact .conv (ih formed step) equal target
end

end Mettapedia.GSLT.Dedukti
