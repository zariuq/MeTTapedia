module

public import Mettapedia.Logic.HOL.BetaEtaNormalization
public import Mettapedia.Logic.HOL.EtaConfluence
public import Mettapedia.Logic.PolymorphicBetaEtaConfluence

/-!
# Confluence of typed beta/eta reduction

Mixed local forks account for contraction inside an eta expansion, contraction
inside a beta body, and the possible duplication of an eta-reduced argument.
The terms keep their intrinsic context and type indices throughout.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.HOL.BetaEtaConfluence

open EtaConversion
open ContextualTrinity (BetaStep)

universe u v
variable {Base : Type u} {Const : Ty Base → Type v}
variable {gamma : Ctx Base} {type domain result : Ty Base}

abbrev Many {gamma : Ctx Base} {type : Ty Base} :
    Term Const gamma type → Term Const gamma type → Prop :=
  Relation.ReflTransGen BetaEtaStep

private theorem beta_many {source target : Term Const gamma type}
    (steps : BetaNormalization.ReducesStar source target) : Many source target :=
  Relation.ReflTransGen.mono (fun _ _ step => Or.inl step) _ _ steps

private theorem eta_many {source target : Term Const gamma type}
    (steps : EtaPostponement.Star source target) : Many source target :=
  Relation.ReflTransGen.mono (fun _ _ step => Or.inr step) _ _ steps

private theorem eta_root_beta_fork (function : Term Const gamma (domain ⇒ result))
    {other : Term Const gamma (domain ⇒ result)}
    (step : BetaNormalization.Reduces (.lam (.app (weaken function) (.var .vz))) other) :
    Relation.Join Many function other := by
  obtain ⟨body, inner, rfl⟩ := BetaNormalization.lam_cases step
  rcases BetaNormalization.app_cases inner with ⟨nextBody, isLam, rfl⟩ |
      ⟨nextFunction, moved, rfl⟩ | ⟨nextArgument, moved, rfl⟩
  · cases function with
    | lam original =>
        simp only [weaken, rename, Term.lam.injEq] at isLam
        subst isLam
        rw [ContextualTrinity.instantiate_vz_rename_lift_weaken]
        exact ⟨_, .refl, .refl⟩
    | var | const | app => simp [weaken, rename] at isLam
  · obtain ⟨next, sourceStep, rfl⟩ :=
      BetaNormalization.reduces_rename_inv function Rename.weaken moved
    exact ⟨next, .single (Or.inl sourceStep), .single (Or.inr (.eta next))⟩
  · exact False.elim (BetaNormalization.var_irreducible _ _ moved)

private theorem beta_root_eta_fork (body : Term Const (domain :: gamma) result)
    (argument : Term Const gamma domain) {other : Term Const gamma result}
    (step : EtaStep (.app (.lam body) argument) other) :
    Relation.Join Many other (instantiate argument body) := by
  cases step with
  | appFun _ inner =>
      cases inner with
      | eta =>
          refine ⟨_, .refl, ?_⟩
          change Many (.app (instantiate argument (weaken _)) argument) _
          rw [instantiate_weaken]
      | lam inner =>
          exact ⟨_, .single (Or.inl ⟨.beta _ argument⟩),
            eta_many (EtaPostponement.star_subst (Subst.single argument) (.single inner))⟩
  | appArg _ inner =>
      exact ⟨_, .single (Or.inl ⟨.beta body _⟩),
        eta_many (EtaPostponement.instantiate_argument body (.single inner))⟩

private theorem lift_join {other : Ctx Base} {first second : Ty Base}
    (wrap : Term Const gamma first → Term Const other second)
    (beta : ∀ {source target}, BetaStep source target → BetaStep (wrap source) (wrap target))
    (eta : ∀ {source target}, EtaStep source target → EtaStep (wrap source) (wrap target))
    {left right : Term Const gamma first} (joined : Relation.Join Many left right) :
    Relation.Join Many (wrap left) (wrap right) := by
  have move {source target} (step : BetaEtaStep source target) :
      BetaEtaStep (wrap source) (wrap target) := by
    rcases step with reduced | step
    · obtain ⟨step⟩ := reduced
      exact Or.inl ⟨beta step⟩
    · exact Or.inr (eta step)
  obtain ⟨common, before, after⟩ := joined
  exact ⟨wrap common, before.lift wrap (fun _ _ step => move step),
    after.lift wrap (fun _ _ step => move step)⟩

/-- Every fork between one eta contraction and one beta contraction joins. -/
theorem eta_beta_fork {source left right : Term Const gamma type}
    (eta : EtaStep source left) (beta : BetaStep source right) :
    Relation.Join Many left right := by
  induction beta with
  | beta body argument => exact beta_root_eta_fork body argument eta
  | appFun _ inner ih =>
      cases eta with
      | appFun _ step =>
          exact lift_join (fun term => .app term _) (fun step => .appFun _ step)
            (fun step => .appFun _ step) (ih step)
      | appArg _ step =>
          exact ⟨_, .single (Or.inl ⟨.appFun _ inner⟩), .single (Or.inr (.appArg _ step))⟩
  | appArg _ inner ih =>
      cases eta with
      | appFun _ step =>
          exact ⟨_, .single (Or.inl ⟨.appArg _ inner⟩), .single (Or.inr (.appFun _ step))⟩
      | appArg _ step =>
          exact lift_join (Term.app _) (fun step => .appArg _ step)
            (fun step => .appArg _ step) (ih step)
  | lam inner ih =>
      cases eta with
      | eta => exact eta_root_beta_fork _ ⟨.lam inner⟩
      | lam step => exact lift_join Term.lam (fun step => .lam step) (fun step => .lam step) (ih step)
  | andLeft _ inner ih =>
      cases eta with
      | andLeft _ step =>
          exact lift_join (fun term => .and term _) (fun step => .andLeft _ step)
            (fun step => .andLeft _ step) (ih step)
      | andRight _ step =>
          exact ⟨_, .single (Or.inl ⟨.andLeft _ inner⟩), .single (Or.inr (.andRight _ step))⟩
  | andRight _ inner ih =>
      cases eta with
      | andLeft _ step =>
          exact ⟨_, .single (Or.inl ⟨.andRight _ inner⟩), .single (Or.inr (.andLeft _ step))⟩
      | andRight _ step =>
          exact lift_join (Term.and _) (fun step => .andRight _ step)
            (fun step => .andRight _ step) (ih step)
  | orLeft _ inner ih =>
      cases eta with
      | orLeft _ step =>
          exact lift_join (fun term => .or term _) (fun step => .orLeft _ step)
            (fun step => .orLeft _ step) (ih step)
      | orRight _ step =>
          exact ⟨_, .single (Or.inl ⟨.orLeft _ inner⟩), .single (Or.inr (.orRight _ step))⟩
  | orRight _ inner ih =>
      cases eta with
      | orLeft _ step =>
          exact ⟨_, .single (Or.inl ⟨.orRight _ inner⟩), .single (Or.inr (.orLeft _ step))⟩
      | orRight _ step =>
          exact lift_join (Term.or _) (fun step => .orRight _ step)
            (fun step => .orRight _ step) (ih step)
  | impLeft _ inner ih =>
      cases eta with
      | impLeft _ step =>
          exact lift_join (fun term => .imp term _) (fun step => .impLeft _ step)
            (fun step => .impLeft _ step) (ih step)
      | impRight _ step =>
          exact ⟨_, .single (Or.inl ⟨.impLeft _ inner⟩), .single (Or.inr (.impRight _ step))⟩
  | impRight _ inner ih =>
      cases eta with
      | impLeft _ step =>
          exact ⟨_, .single (Or.inl ⟨.impRight _ inner⟩), .single (Or.inr (.impLeft _ step))⟩
      | impRight _ step =>
          exact lift_join (Term.imp _) (fun step => .impRight _ step)
            (fun step => .impRight _ step) (ih step)
  | not inner ih =>
      cases eta with
      | not step => exact lift_join Term.not (fun step => .not step) (fun step => .not step) (ih step)
  | eqLeft _ inner ih =>
      cases eta with
      | eqLeft _ step =>
          exact lift_join (fun term => .eq term _) (fun step => .eqLeft _ step)
            (fun step => .eqLeft _ step) (ih step)
      | eqRight _ step =>
          exact ⟨_, .single (Or.inl ⟨.eqLeft _ inner⟩), .single (Or.inr (.eqRight _ step))⟩
  | eqRight _ inner ih =>
      cases eta with
      | eqLeft _ step =>
          exact ⟨_, .single (Or.inl ⟨.eqRight _ inner⟩), .single (Or.inr (.eqLeft _ step))⟩
      | eqRight _ step =>
          exact lift_join (Term.eq _) (fun step => .eqRight _ step)
            (fun step => .eqRight _ step) (ih step)
  | all inner ih =>
      cases eta with
      | all step => exact lift_join Term.all (fun step => .all step) (fun step => .all step) (ih step)
  | ex inner ih =>
      cases eta with
      | ex step => exact lift_join Term.ex (fun step => .ex step) (fun step => .ex step) (ih step)

/-- Every local beta/eta fork joins in the existing typed reduction relation. -/
theorem local_confluence {source left right : Term Const gamma type}
    (first : BetaEtaStep source left) (second : BetaEtaStep source right) :
    Relation.Join Many left right := by
  rcases first with betaFirst | etaFirst
  · obtain ⟨betaFirst⟩ := betaFirst
    rcases second with betaSecond | etaSecond
    · obtain ⟨common, leftSteps, rightSteps⟩ :=
        BetaNormalization.confluent (.single ⟨betaFirst⟩) (.single betaSecond)
      exact ⟨common, beta_many leftSteps, beta_many rightSteps⟩
    · obtain ⟨common, rightSteps, leftSteps⟩ := eta_beta_fork etaSecond betaFirst
      exact ⟨common, leftSteps, rightSteps⟩
  · rcases second with betaSecond | etaSecond
    · obtain ⟨betaSecond⟩ := betaSecond
      exact eta_beta_fork etaFirst betaSecond
    · obtain ⟨common, leftSteps, rightSteps⟩ := EtaConfluence.local_confluence etaFirst etaSecond
      exact ⟨common, eta_many leftSteps, eta_many rightSteps⟩

/-- Arbitrary typed beta/eta paths from one source have a common reduct. -/
theorem confluent : Mettapedia.Logic.Relation.Confluent
    (BetaEtaStep (Const := Const) (Γ := gamma) (τ := type)) :=
  Mettapedia.Logic.Relation.confluent_of_accessible_forks
    BetaEtaNormalization.stronglyNormalizing (fun _ _ _ => local_confluence)

theorem conversion_iff_join {left right : Term Const gamma type} :
    BetaEtaConv left right ↔ Relation.Join Many left right :=
  Mettapedia.Logic.Relation.Confluent.eqvGen_iff_join confluent

/-- Normal forms from different algorithms agree whenever their inputs are
beta/eta convertible. No model or normalization strategy is selected. -/
theorem normal_eq_of_convertible {left right : Term Const gamma type}
    (leftNormal : Mettapedia.Logic.Relation.IsNormal BetaEtaStep left)
    (rightNormal : Mettapedia.Logic.Relation.IsNormal BetaEtaStep right)
    (converted : BetaEtaConv left right) : left = right := by
  obtain ⟨common, leftSteps, rightSteps⟩ := conversion_iff_join.mp converted
  exact (leftNormal.reflTransGen_eq leftSteps).symm.trans
    (rightNormal.reflTransGen_eq rightSteps)

theorem variable_normal (index : Var gamma type) :
    Mettapedia.Logic.Relation.IsNormal BetaEtaStep (Term.var (Const := Const) index) := by
  intro target step
  rcases step with beta | eta
  · obtain ⟨beta⟩ := beta
    cases beta
  · cases eta

/-- Distinct variables remain distinct under the combined conversion. -/
theorem distinct_variables_not_convertible (first second : Var gamma type)
    (distinct : first ≠ second) :
    ¬ BetaEtaConv (Term.var (Const := Const) first) (.var second) := by
  intro converted
  exact distinct (Term.var.inj
    (normal_eq_of_convertible (variable_normal first) (variable_normal second) converted))

/-! ## Bridge to Shared `Mettapedia.Logic.PolymorphicBetaEtaConfluence`

Type erasure maps intrinsically typed Church HOL terms into the shared parametric
`PolymorphicBetaEtaConfluence.PolyTm` (with `TypeOps.unit`), preserving `BetaStep`,
`EtaStep`, and `BetaEtaConv`. Both simply-typed HOL (`β + η`) and polymorphic calculi
such as Megalodon (`β + tβ + η + tη`) therefore share one confluence core under `Logic`. -/

section SharedPolymorphicBridge

open Mettapedia.Logic.PolymorphicBetaEtaConfluence

inductive HOLAtom (Base : Type u) (Const : Ty Base → Type v) : Type (max u v) where
  | const {τ : Ty Base} (c : Const τ) : HOLAtom Base Const
  | top : HOLAtom Base Const
  | bot : HOLAtom Base Const

inductive HOLBinOp : Type where
  | and | or | imp | eq
  deriving DecidableEq, Repr

inductive HOLBindOp : Type where
  | all | ex
  deriving DecidableEq, Repr

abbrev HOLErasedTm (Base : Type u) (Const : Ty Base → Type v) :=
  PolyTm (HOLAtom Base Const) Unit Unit HOLBinOp HOLBindOp PEmpty.{1}

/-- Underlying de Bruijn index of a typed variable. -/
def varIdx : {Γ : Ctx Base} → {τ : Ty Base} → Var Γ τ → Nat
  | _, _, .vz => 0
  | _, _, .vs v => varIdx v + 1

/-- Erase intrinsically typed HOL terms to `PolyTm`. -/
def eraseHOL : {Γ : Ctx Base} → {τ : Ty Base} → Term Const Γ τ → HOLErasedTm Base Const
  | _, _, .var v => .db (varIdx v)
  | _, _, .const c => .atom (.const c)
  | _, _, .app f x => .app (eraseHOL f) (eraseHOL x)
  | _, _, .lam b => .lam (eraseHOL b)
  | _, _, .top => .atom .top
  | _, _, .bot => .atom .bot
  | _, _, .and p q => .bin .and (eraseHOL p) (eraseHOL q)
  | _, _, .or p q => .bin .or (eraseHOL p) (eraseHOL q)
  | _, _, .imp p q => .bin .imp (eraseHOL p) (eraseHOL q)
  | _, _, .not p => .unary () (eraseHOL p)
  | _, _, .eq l r => .bin .eq (eraseHOL l) (eraseHOL r)
  | _, _, .all b => .bind .all () (eraseHOL b)
  | _, _, .ex b => .bind .ex () (eraseHOL b)

private theorem eraseHOL_rename_shift {Γ Δ : Ctx Base} {τ : Ty Base} (c k : Nat)
    (ρ : Rename Base Γ Δ)
    (hρ : ∀ {σ} (v : Var Γ σ), varIdx (ρ v) = if varIdx v < c then varIdx v else k + varIdx v)
    (t : Term Const Γ τ) :
    eraseHOL (rename ρ t) = pshift c k (eraseHOL t) := by
  induction t generalizing Δ c with
  | var v => simp only [rename, eraseHOL, pshift, hρ v]
  | const _ | top | bot => rfl
  | app _ _ ihf ihx => simp only [rename, eraseHOL, pshift, ihf c ρ hρ, ihx c ρ hρ]
  | lam _ ih =>
    simp only [rename, eraseHOL, pshift]
    congr 1
    apply ih (c + 1) (Rename.lift ρ)
    intro σ v
    cases v with
    | vz => simp [Rename.lift, varIdx]
    | vs w =>
      simp only [Rename.lift, varIdx, hρ w]
      by_cases hlt : varIdx w < c
      · have hlt' : varIdx w + 1 < c + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ varIdx w + 1 < c + 1 := by omega
        simp only [hlt, hlt', ite_false]; omega
  | and _ _ ih1 ih2 => simp only [rename, eraseHOL, pshift, ih1 c ρ hρ, ih2 c ρ hρ]
  | or _ _ ih1 ih2 => simp only [rename, eraseHOL, pshift, ih1 c ρ hρ, ih2 c ρ hρ]
  | imp _ _ ih1 ih2 => simp only [rename, eraseHOL, pshift, ih1 c ρ hρ, ih2 c ρ hρ]
  | not _ ih => simp only [rename, eraseHOL, pshift, ih c ρ hρ]
  | eq _ _ ih1 ih2 => simp only [rename, eraseHOL, pshift, ih1 c ρ hρ, ih2 c ρ hρ]
  | all _ ih | ex _ ih =>
    simp only [rename, eraseHOL, pshift]
    congr 1
    apply ih (c + 1) (Rename.lift ρ)
    intro σ v
    cases v with
    | vz => simp [Rename.lift, varIdx]
    | vs w =>
      simp only [Rename.lift, varIdx, hρ w]
      by_cases hlt : varIdx w < c
      · have hlt' : varIdx w + 1 < c + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ varIdx w + 1 < c + 1 := by omega
        simp only [hlt, hlt', ite_false]; omega

theorem eraseHOL_weaken {Γ : Ctx Base} {σ τ : Ty Base} (t : Term Const Γ τ) :
    eraseHOL (weaken (σ := σ) t) = pshift 0 1 (eraseHOL t) := by
  apply eraseHOL_rename_shift 0 1 Rename.weaken
  intro _ v
  simp only [Rename.weaken, varIdx, Nat.not_lt_zero, ite_false]; omega

private theorem eraseHOL_subst_lift {Γ Δ : Ctx Base} {σ : Ty Base} (d : Nat)
    (arg : HOLErasedTm Base Const) (σs : Subst Const Γ Δ)
    (hσ : ∀ {α} (v : Var Γ α),
      eraseHOL (σs v) =
        if varIdx v < d then .db (varIdx v)
        else if varIdx v = d then pshift 0 d arg
        else .db (varIdx v - 1)) :
    ∀ {α} (v : Var (σ :: Γ) α),
      eraseHOL (Subst.lift (σ := σ) σs v) =
        if varIdx v < d + 1 then .db (varIdx v)
        else if varIdx v = d + 1 then pshift 0 (d + 1) arg
        else .db (varIdx v - 1) := by
  intro α v
  cases v with
  | vz => simp [Subst.lift, eraseHOL, varIdx]
  | vs w =>
    change eraseHOL (weaken (σs w)) = _
    rw [eraseHOL_weaken, hσ w]
    by_cases h1 : varIdx w < d
    · have h1' : varIdx w + 1 < d + 1 := by omega
      simp only [varIdx, h1, h1', ite_true, pshift, Nat.not_lt_zero, ite_false]
      exact congrArg PolyTm.db (by omega)
    · by_cases h2 : varIdx w = d
      · simp only [varIdx, h2, Nat.lt_irrefl, ite_false, ite_true]
        have hsh := pshift_le_add (c1 := 0) (c2 := 0) (k1 := d) (k2 := 1)
          (Nat.le_refl 0) (Nat.zero_le _) arg
        simpa [Nat.add_comm] using hsh
      · have h1' : ¬ varIdx w + 1 < d + 1 := by omega
        have h2' : ¬ varIdx w + 1 = d + 1 := by omega
        simp only [varIdx, h1, h2, h1', h2', ite_false, pshift, Nat.not_lt_zero]
        congr 1; omega

private theorem eraseHOL_subst_inst {Γ Δ : Ctx Base} {τ : Ty Base} (d : Nat)
    (arg : HOLErasedTm Base Const) (σs : Subst Const Γ Δ)
    (hσ : ∀ {α} (v : Var Γ α),
      eraseHOL (σs v) =
        if varIdx v < d then .db (varIdx v)
        else if varIdx v = d then pshift 0 d arg
        else .db (varIdx v - 1))
    (t : Term Const Γ τ) :
    eraseHOL (subst σs t) = pinst TypeOps.unit d arg (eraseHOL t) := by
  induction t generalizing Δ d with
  | var v => simp only [subst, eraseHOL, pinst, hσ v]
  | const _ | top | bot => rfl
  | app _ _ ihf ihx => simp only [subst, eraseHOL, pinst, ihf d σs hσ, ihx d σs hσ]
  | lam _ ih =>
    simp only [subst, eraseHOL, pinst]
    exact congrArg PolyTm.lam (ih (d + 1) (Subst.lift σs) (eraseHOL_subst_lift d arg σs hσ))
  | and _ _ ih1 ih2 => simp only [subst, eraseHOL, pinst, ih1 d σs hσ, ih2 d σs hσ]
  | or _ _ ih1 ih2 => simp only [subst, eraseHOL, pinst, ih1 d σs hσ, ih2 d σs hσ]
  | imp _ _ ih1 ih2 => simp only [subst, eraseHOL, pinst, ih1 d σs hσ, ih2 d σs hσ]
  | not _ ih => simp only [subst, eraseHOL, pinst, ih d σs hσ]
  | eq _ _ ih1 ih2 => simp only [subst, eraseHOL, pinst, ih1 d σs hσ, ih2 d σs hσ]
  | all _ ih =>
    simp only [subst, eraseHOL, pinst]
    exact congrArg (PolyTm.bind .all ()) (ih (d + 1) (Subst.lift σs) (eraseHOL_subst_lift d arg σs hσ))
  | ex _ ih =>
    simp only [subst, eraseHOL, pinst]
    exact congrArg (PolyTm.bind .ex ()) (ih (d + 1) (Subst.lift σs) (eraseHOL_subst_lift d arg σs hσ))

theorem eraseHOL_instantiate {Γ : Ctx Base} {σ τ : Ty Base}
    (argument : Term Const Γ σ) (body : Term Const (σ :: Γ) τ) :
    eraseHOL (instantiate argument body) =
      pinst TypeOps.unit 0 (eraseHOL argument) (eraseHOL body) := by
  apply eraseHOL_subst_inst 0 (eraseHOL argument) (Subst.single argument)
  intro _ v
  cases v with
  | vz => simp [Subst.single, varIdx, pshift_zero]
  | vs w => simp [Subst.single, eraseHOL, varIdx]

theorem eraseHOL_betaStep {Γ : Ctx Base} {τ : Ty Base} {s t : Term Const Γ τ}
    (h : BetaStep s t) : ParBeta TypeOps.unit (eraseHOL s) (eraseHOL t) := by
  induction h with
  | beta body argument =>
    rw [eraseHOL_instantiate]
    exact .beta (parBeta_refl TypeOps.unit _) (parBeta_refl TypeOps.unit _)
  | appFun _ _ ih => exact .app ih (parBeta_refl TypeOps.unit _)
  | appArg _ _ ih => exact .app (parBeta_refl TypeOps.unit _) ih
  | lam _ ih => exact .lam ih
  | andLeft _ _ ih => exact .bin ih (parBeta_refl TypeOps.unit _)
  | andRight _ _ ih => exact .bin (parBeta_refl TypeOps.unit _) ih
  | orLeft _ _ ih => exact .bin ih (parBeta_refl TypeOps.unit _)
  | orRight _ _ ih => exact .bin (parBeta_refl TypeOps.unit _) ih
  | impLeft _ _ ih => exact .bin ih (parBeta_refl TypeOps.unit _)
  | impRight _ _ ih => exact .bin (parBeta_refl TypeOps.unit _) ih
  | not _ ih => exact .unary ih
  | eqLeft _ _ ih => exact .bin ih (parBeta_refl TypeOps.unit _)
  | eqRight _ _ ih => exact .bin (parBeta_refl TypeOps.unit _) ih
  | all _ ih => exact .bind ih
  | ex _ ih => exact .bind ih

theorem eraseHOL_etaStep {Γ : Ctx Base} {τ : Ty Base} {s t : Term Const Γ τ}
    (h : EtaStep s t) : Eta1 TypeOps.unit (eraseHOL s) (eraseHOL t) := by
  induction h with
  | eta function =>
    simp only [eraseHOL, eraseHOL_weaken, varIdx]
    exact .eta
  | appFun _ _ ih => exact .appL ih
  | appArg _ _ ih => exact .appR ih
  | lam _ ih => exact .lam ih
  | andLeft _ _ ih => exact .binL ih
  | andRight _ _ ih => exact .binR ih
  | orLeft _ _ ih => exact .binL ih
  | orRight _ _ ih => exact .binR ih
  | impLeft _ _ ih => exact .binL ih
  | impRight _ _ ih => exact .binR ih
  | not _ ih => exact .unary ih
  | eqLeft _ _ ih => exact .binL ih
  | eqRight _ _ ih => exact .binR ih
  | all _ ih => exact .bind ih
  | ex _ ih => exact .bind ih

/-- Typed HOL `BetaEtaConv` projects directly into the shared polymorphic `Conv TypeOps.unit`. -/
theorem eraseHOL_betaEtaConv {Γ : Ctx Base} {τ : Ty Base} {s t : Term Const Γ τ}
    (h : BetaEtaConv s t) : Conv TypeOps.unit (eraseHOL s) (eraseHOL t) := by
  induction h with
  | rel _ _ step =>
    rcases step with hb | he
    · obtain ⟨hb⟩ := hb
      exact .step (Or.inl (eraseHOL_betaStep hb))
    · exact .step (Or.inr (eraseHOL_etaStep he))
  | refl _ => exact .refl
  | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans ih1 ih2

end SharedPolymorphicBridge

#print axioms eta_beta_fork
#print axioms local_confluence
#print axioms confluent
#print axioms conversion_iff_join
#print axioms normal_eq_of_convertible
#print axioms distinct_variables_not_convertible
#print axioms eraseHOL_betaStep
#print axioms eraseHOL_etaStep
#print axioms eraseHOL_betaEtaConv

end Mettapedia.Logic.HOL.BetaEtaConfluence
