module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.FixedRewriteSystem

/-!
# Strict models of the 38-rule system

A *strict model* of `RS` is a model with an element `⊥` such that every operation returns `⊥`
as soon as one argument is `⊥`, and `acc` is `⊥`. Two strict models are constructed here.

* `strict_finite_of_reject`: if the universal machine rejects `e`, a **finite** strict model
  separates the input term from `acc` (the run model of `FixedRewriteSystem`).
* `strict_separating_model`: one **infinite** strict model separates the input term from
  `acc` for every `e`. Its elements are the normal forms of `RS` that do not contain `acc`,
  plus `⊥`; a term evaluates to its normal form, or to `⊥` if that normal form contains `acc`.
  Terms containing `acc` form an ideal that rewriting preserves, so collapsing it is
  consistent with the rules.

So every encoding that turns a strict model into a model of its own identities covers both
the rejecting runs and the separation of all pairs by an infinite model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings

open FixedRewriteSystem Relation Turing.ToPartrec

/-- A model of `RS` in which every operation is strict in `bot` and `acc` is `bot`. -/
structure StrictModel {D : Type} (A : Alg msig D) (bot : D) : Prop where
  models : Models RS A
  strict : ∀ s (args : Fin (MSym.ar s) → D), (∃ i, args i = bot) → A.fn s args = bot
  acc : A.fn .acc (fun _ => bot) = bot

/-! ## 1. Occurrences of variables -/

theorem occ_app_ne {s : MSym} {ps : Fin (MSym.ar s) → PT} {x : ℕ} (i : Fin (MSym.ar s))
    (h : (ps i).occ x ≠ 0) : (Pat.app s ps : PT).occ x ≠ 0 := by
  simp only [Pat.occ]
  intro h0
  rw [List.sum_eq_zero_iff] at h0
  exact h (h0 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem occ_app_exists {s : MSym} {ps : Fin (MSym.ar s) → PT} {x : ℕ}
    (h : (Pat.app s ps : PT).occ x ≠ 0) : ∃ i, (ps i).occ x ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  simp only [Pat.occ]
  rw [List.sum_eq_zero_iff]
  intro n hn
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
  exact hc i

theorem occ_var_ne {x y : ℕ} (h : (Pat.var y : PT).occ x ≠ 0) : y = x := by
  by_contra hne
  simp [Pat.occ, hne] at h

/-! ## 2. The finite strict model of a rejecting run -/

theorem strict_finite_of_reject {e : ℕ} (h : 1 ∈ U e) :
    ∃ (D : Type) (_ : Finite D) (A : Alg msig D) (bot : D), StrictModel A bot ∧
      (∀ (a : Fin 19) (args : Fin 1 → D), A.fn (.f a) args = args 0 ∧ A.fn (.g a) args = args 0) ∧
      A.evalG (inputT (enCode cU) e) ≠ A.evalG accT := by
  obtain ⟨H', hrun⟩ := halt_sim cU [e] [1] hnilT (halts_of_U cU_spec h)
  let c₀ : T := cN cU .halt [e] hnilT
  let Reach : Set T := {c | MRun c₀ c}
  have hdet : ∀ a b c : T, MStep a b → MStep a c → b = c := fun _ _ _ h1 h2 => mstep_det h1 h2
  have hfin : Reach.Finite := reach_finite hdet hrun (fun b => no_succ_halt [1] H' b)
  have hc₀ : c₀ ∈ Reach := ReflTransGen.refl
  have hnoacc : ∀ H, cR .halt [0] H ∉ Reach := fun H hH =>
    cR_halt_ne H H' (det_terminal hdet (hH : MRun c₀ _) (fun d => no_succ_halt [0] H d) hrun
      (fun d => no_succ_halt [1] H' d))
  have hfinD : Finite (Dom Reach) := dom_finite Reach hfin
  have hc₀' : c₀ ∈ SR Reach := mem_SR_of_mem Reach hc₀
  let A := runAlg c₀ Reach hc₀'
  let bot : Dom Reach := ⟨none, Set.mem_insert _ _⟩
  have hA : Models RS A :=
    runAlg_models c₀ Reach hc₀ (fun c => Iff.rfl) (fun c => no_pred_init c cU .halt [e]) hnoacc
  have hf : ∀ (a : Fin 19) (args : Fin 1 → Dom Reach), A.fn (.f a) args = args 0 := by
    intro a args; apply Subtype.ext; simp [A, runAlg, runFn]
  have hg : ∀ (a : Fin 19) (args : Fin 1 → Dom Reach), A.fn (.g a) args = args 0 := by
    intro a args; apply Subtype.ext; simp [A, runAlg, runFn]
  have hstrict : ∀ s (args : Fin (MSym.ar s) → Dom Reach), (∃ i, args i = bot) →
      A.fn s args = bot := by
    intro s args ⟨i, hi⟩
    by_cases hp : plainB s = true
    · apply Subtype.ext
      show runFn c₀ Reach s (fun j => (args j).1) = none
      rw [runFn_plain c₀ Reach hp]
      have : ¬ ∀ j, ((args j).1).isSome := fun hall => by
        have := hall i; rw [hi] at this; simp [bot] at this
      rw [dite_eq_right this]
    · cases s with
      | f a =>
          have : i = 0 := Subsingleton.elim _ _
          subst this
          rw [hf a args]; exact hi
      | g a =>
          have : i = 0 := Subsingleton.elim _ _
          subst this
          rw [hg a args]; exact hi
      | acc => exact absurd i.2 (by simp [MSym.ar])
      | _ => simp [plainB] at hp
  have hacc : A.fn .acc (fun _ => bot) = bot := by
    apply Subtype.ext; simp [A, runAlg, runFn, bot]
  refine ⟨Dom Reach, hfinD, A, bot, ⟨hA, hstrict, hacc⟩, fun a args => ⟨hf a args, hg a args⟩, ?_⟩
  intro heq
  have h1 := congrArg Subtype.val heq
  rw [runAlg_evalG, runAlg_evalG, evalGO_acc] at h1
  have h2 : evalGO c₀ Reach (cN cU .halt [e] hnilT) = some c₀ :=
    evalGO_cfg c₀ Reach (s := .N) (Or.inl rfl) _ (fun i => by
      fin_cases i
      exacts [dataG_enCode cU, dataG_enCont .halt, dataG_enList [e], dataG_hnilT]) hc₀
  exact Option.some_ne_none _ (h2 ▸ h1)

/-! ## 3. Terms containing `acc` -/

def isAcc : MSym → Bool
  | .acc => true
  | _ => false

def hasAcc : T → Bool
  | .app s args => isAcc s || (List.ofFn fun i => hasAcc (args i)).any id

def hasAccP : PT → Bool
  | .var _ => false
  | .app s ps => isAcc s || (List.ofFn fun i => hasAccP (ps i)).any id

theorem hasAcc_app {s : MSym} {args : Fin (MSym.ar s) → T} :
    hasAcc (.app s args) = true ↔ isAcc s = true ∨ ∃ i, hasAcc (args i) = true := by
  simp [hasAcc, List.any_eq_true, List.mem_ofFn]

theorem hasAccP_app {s : MSym} {ps : Fin (MSym.ar s) → PT} :
    hasAccP (.app s ps) = true ↔ isAcc s = true ∨ ∃ i, hasAccP (ps i) = true := by
  simp [hasAccP, List.any_eq_true, List.mem_ofFn]

theorem hasAcc_subst (θ : ℕ → T) : ∀ p : PT,
    hasAcc (p.subst θ) = true ↔ hasAccP p = true ∨ ∃ x, p.occ x ≠ 0 ∧ hasAcc (θ x) = true
  | .var y => by
      simp only [Pat.subst, hasAccP, Bool.false_eq_true, false_or]
      constructor
      · intro h; exact ⟨y, by simp [Pat.occ], h⟩
      · rintro ⟨x, hx, h⟩; rwa [occ_var_ne hx]
  | .app s ps => by
      have ih : ∀ i, hasAcc ((ps i).subst θ) = true ↔
          hasAccP (ps i) = true ∨ ∃ x, (ps i).occ x ≠ 0 ∧ hasAcc (θ x) = true :=
        fun i => hasAcc_subst θ (ps i)
      simp only [Pat.subst]
      rw [hasAcc_app, hasAccP_app]
      constructor
      · rintro (h | ⟨i, hi⟩)
        · exact Or.inl (Or.inl h)
        · rcases (ih i).mp hi with h | ⟨x, hx, h⟩
          · exact Or.inl (Or.inr ⟨i, h⟩)
          · exact Or.inr ⟨x, occ_app_ne i hx, h⟩
      · rintro ((h | ⟨i, hi⟩) | ⟨x, hx, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, (ih i).mpr (Or.inl hi)⟩
        · obtain ⟨i, hi⟩ := occ_app_exists hx
          exact Or.inr ⟨i, (ih i).mpr (Or.inr ⟨x, hi, h⟩)⟩

/-- `acc` is either in the plugged term, or in the context (and then in every filling). -/
theorem hasAcc_fill : ∀ (K : Ctx msig) (u : T), hasAcc (K.fill u) = true →
    hasAcc u = true ∨ ∀ v, hasAcc (K.fill v) = true
  | .hole, u, h => Or.inl h
  | .app s args i K, u, h => by
      simp only [Ctx.fill] at h ⊢
      rw [hasAcc_app] at h
      rcases h with h | ⟨j, hj⟩
      · exact Or.inr fun v => hasAcc_app.mpr (Or.inl h)
      · by_cases hji : j = i
        · subst hji
          rw [Function.update_self] at hj
          rcases hasAcc_fill K u hj with h' | h'
          · exact Or.inl h'
          · exact Or.inr fun v => hasAcc_app.mpr (Or.inr ⟨j, by rw [Function.update_self]; exact h' v⟩)
        · rw [Function.update_of_ne hji] at hj
          exact Or.inr fun v => hasAcc_app.mpr (Or.inr ⟨j, by rw [Function.update_of_ne hji]; exact hj⟩)

theorem fill_hasAcc : ∀ (K : Ctx msig) (u : T), hasAcc u = true → hasAcc (K.fill u) = true
  | .hole, u, h => h
  | .app s args i K, u, h => by
      simp only [Ctx.fill]
      exact hasAcc_app.mpr (Or.inr ⟨i, by rw [Function.update_self]; exact fill_hasAcc K u h⟩)

/-- Shape facts about the 38 rules, checked by evaluation: no left side contains `acc`;
variables are below 8; no right side has a new variable; a rule that erases a variable has
`acc` on its right side. -/
theorem check_acc : RS.all (fun ρ => !hasAccP ρ.lhs && ρ.lhs.varsLtB 8 && ρ.rhs.varsLtB 8 &&
    (List.finRange 8).all (fun x =>
      (ρ.rhs.occ x == 0 || ρ.lhs.occ x != 0) &&
      (ρ.lhs.occ x == 0 || ρ.rhs.occ x != 0 || hasAccP ρ.rhs))) = true := by decide

theorem rule_facts {ρ : Rule msig} (hρ : ρ ∈ RS) :
    hasAccP ρ.lhs = false ∧
    (∀ x, ρ.rhs.occ x ≠ 0 → ρ.lhs.occ x ≠ 0) ∧
    (∀ x, ρ.lhs.occ x ≠ 0 → ρ.rhs.occ x ≠ 0 ∨ hasAccP ρ.rhs = true) := by
  have h := List.all_eq_true.mp check_acc ρ hρ
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hl, hvl⟩, hvr⟩, hx⟩ := h
  refine ⟨hl, fun x hx' => ?_, fun x hx' => ?_⟩
  · have x8 : x < 8 := by
      by_contra hc
      exact hx' (occ_eq_zero_of_varsLt 8 _ hvr x (by omega))
    rcases (hx ⟨x, x8⟩).1 with h1 | h1
    · exact absurd h1 hx'
    · exact h1
  · have x8 : x < 8 := by
      by_contra hc
      exact hx' (occ_eq_zero_of_varsLt 8 _ hvl x (by omega))
    rcases (hx ⟨x, x8⟩).2 with (h1 | h1) | h1
    · exact absurd h1 hx'
    · exact Or.inl h1
    · exact Or.inr h1

/-- Rewriting never removes `acc`. -/
theorem step_hasAcc {t t' : T} (h : Step RS t t') (ht : hasAcc t = true) : hasAcc t' = true := by
  obtain ⟨K, u, v, ⟨ρ, hρ, θ, rfl, rfl⟩, rfl, rfl⟩ := h
  rcases hasAcc_fill K _ ht with hu | hK
  · apply fill_hasAcc
    obtain ⟨hl, -, herase⟩ := rule_facts hρ
    rcases (hasAcc_subst θ ρ.lhs).mp hu with h1 | ⟨x, hx, h1⟩
    · rw [hl] at h1; exact absurd h1 Bool.false_ne_true
    · rcases herase x hx with h2 | h2
      · exact (hasAcc_subst θ ρ.rhs).mpr (Or.inr ⟨x, h2, h1⟩)
      · exact (hasAcc_subst θ ρ.rhs).mpr (Or.inl h2)
  · exact hK _

theorem steps_hasAcc {t t' : T} (h : ReflTransGen (Step RS) t t') (ht : hasAcc t = true) :
    hasAcc t' = true := by
  induction h with
  | refl => exact ht
  | tail _ hs ih => exact step_hasAcc hs ih

theorem nf_hasAcc {t : T} (ht : hasAcc t = true) : hasAcc (nf RS_criterion t) = true :=
  steps_hasAcc (steps_nf RS_criterion t) ht

theorem data_noAcc : ∀ u : T, dataG u = true → hasAcc u = false
  | .app s args, h => by
      simp only [dataG, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq] at h
      obtain ⟨⟨hpl, -⟩, hargs⟩ := h
      have hs : isAcc s = false := by cases s <;> simp_all [plainB, isAcc]
      have := fun i => data_noAcc (args i) (hargs i)
      simp [hasAcc, hs, this]

/-! ## 4. The normal-form model with `acc` collapsed -/

/-- Normal forms of `RS` that do not contain `acc`. -/
abbrev NV := {t : T // NF RS t ∧ hasAcc t = false}

open Classical in
/-- A term as an element: itself if it is a normal form without `acc`, otherwise `⊥`. -/
noncomputable def nvOf (u : T) : Option NV :=
  if h : NF RS u ∧ hasAcc u = false then some ⟨u, h⟩ else none

theorem nvOf_nf_eq_none {t : T} : nvOf (nf RS_criterion t) = none ↔
    hasAcc (nf RS_criterion t) = true := by
  unfold nvOf
  constructor
  · intro h
    by_contra hc
    rw [dite_eq_left ⟨nf_normal RS_criterion t, by simpa using hc⟩] at h
    exact Option.some_ne_none _ h
  · intro h
    rw [dite_eq_right (fun h' => by rw [h'.2] at h; exact Bool.false_ne_true h)]

theorem nvOf_some {u : T} {v : NV} (h : nvOf u = some v) : v.1 = u := by
  unfold nvOf at h
  split_ifs at h with h'
  · exact (Option.some.inj h).symm ▸ rfl

open Classical in
noncomputable def nfFn (s : MSym) (args : Fin (MSym.ar s) → Option NV) : Option NV :=
  if h : ∀ i, (args i).isSome then nvOf (nf RS_criterion (.app s fun i => ((args i).get (h i)).1))
  else none

noncomputable def nfAlg : Alg msig (Option NV) := ⟨nfFn⟩

/-- The operations compute normal forms. -/
theorem nfFn_nvOf (s : MSym) (ts : Fin (MSym.ar s) → T) :
    nfFn s (fun i => nvOf (nf RS_criterion (ts i))) = nvOf (nf RS_criterion (.app s ts)) := by
  unfold nfFn
  by_cases hall : ∀ i, hasAcc (nf RS_criterion (ts i)) = false
  · have hsome : ∀ i, (nvOf (nf RS_criterion (ts i))).isSome := fun i => by
      rw [Option.isSome_iff_ne_none]
      intro h
      rw [nvOf_nf_eq_none, hall i] at h
      exact Bool.false_ne_true h
    rw [dite_eq_left hsome, nf_congr RS_criterion s ts]
    congr 3
    funext i
    exact nvOf_some (Option.some_get (hsome i)).symm
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hi' : hasAcc (nf RS_criterion (ts i)) = true := by simpa using hi
    have hnone : nvOf (nf RS_criterion (ts i)) = none := nvOf_nf_eq_none.mpr hi'
    rw [dite_eq_right (fun h => by have h2 := h i; simp [hnone] at h2)]
    symm
    rw [nvOf_nf_eq_none, nf_congr RS_criterion s ts]
    exact nf_hasAcc (hasAcc_app.mpr (Or.inr ⟨i, hi'⟩))

theorem nfAlg_evalG : ∀ t : T, nfAlg.evalG t = nvOf (nf RS_criterion t)
  | .app s args => by
      simp only [Alg.evalG]
      rw [show (fun i => nfAlg.evalG (args i)) = fun i => nvOf (nf RS_criterion (args i)) from
        funext fun i => nfAlg_evalG (args i)]
      exact nfFn_nvOf s args

/-- Terms for an assignment: the normal form named by each defined variable. -/
def θof (α : ℕ → Option NV) (x : ℕ) : T :=
  match α x with
  | some v => v.1
  | none => accT

theorem nfAlg_evalP_good (α : ℕ → Option NV) : ∀ p : PT,
    (∀ x, p.occ x ≠ 0 → (α x).isSome) →
    nfAlg.evalP α p = nvOf (nf RS_criterion (p.subst (θof α)))
  | .var x, h => by
      have hx := h x (by simp [Pat.occ])
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
      simp only [Alg.evalP, Pat.subst, θof, hv]
      rw [nf_of_NF RS_criterion _ v.2.1]
      unfold nvOf
      rw [dite_eq_left v.2]
  | .app s ps, h => by
      simp only [Alg.evalP, Pat.subst]
      rw [show (fun i => nfAlg.evalP α (ps i)) =
          fun i => nvOf (nf RS_criterion ((ps i).subst (θof α))) from
        funext fun i => nfAlg_evalP_good α (ps i) (fun x hx => h x (occ_app_ne i hx))]
      exact nfFn_nvOf s _

theorem nfAlg_evalP_bad (α : ℕ → Option NV) : ∀ p : PT,
    (∃ x, p.occ x ≠ 0 ∧ α x = none) → nfAlg.evalP α p = none
  | .var y, ⟨x, hx, h⟩ => by
      rw [occ_var_ne hx]; exact h
  | .app s ps, ⟨x, hx, h⟩ => by
      obtain ⟨i, hi⟩ := occ_app_exists hx
      have hbad := nfAlg_evalP_bad α (ps i) ⟨x, hi, h⟩
      show nfFn s (fun i => nfAlg.evalP α (ps i)) = none
      unfold nfFn
      rw [dite_eq_right (fun hall => by have h2 := hall i; simp [hbad] at h2)]

theorem nfAlg_models : Models RS nfAlg := by
  intro ρ hρ α
  obtain ⟨-, hsub, herase⟩ := rule_facts hρ
  by_cases hl : ∀ x, ρ.lhs.occ x ≠ 0 → (α x).isSome
  · have hr : ∀ x, ρ.rhs.occ x ≠ 0 → (α x).isSome := fun x hx => hl x (hsub x hx)
    rw [nfAlg_evalP_good α _ hl, nfAlg_evalP_good α _ hr,
      nf_rootStep RS_criterion ⟨ρ, hρ, θof α, rfl, rfl⟩]
  · push Not at hl
    obtain ⟨x, hx, hxn⟩ := hl
    have hxn' : α x = none := by simpa using hxn
    rw [nfAlg_evalP_bad α _ ⟨x, hx, hxn'⟩]
    rcases herase x hx with h1 | h1
    · rw [nfAlg_evalP_bad α _ ⟨x, h1, hxn'⟩]
    · by_cases hr : ∀ y, ρ.rhs.occ y ≠ 0 → (α y).isSome
      · rw [nfAlg_evalP_good α _ hr]
        symm
        exact nvOf_nf_eq_none.mpr (nf_hasAcc ((hasAcc_subst _ _).mpr (Or.inl h1)))
      · push Not at hr
        obtain ⟨y, hy, hyn⟩ := hr
        symm
        exact nfAlg_evalP_bad α _ ⟨y, hy, by simpa using hyn⟩

theorem nfAlg_strict : StrictModel nfAlg none where
  models := nfAlg_models
  strict s args := by
    rintro ⟨i, hi⟩
    show nfFn s args = none
    unfold nfFn
    rw [dite_eq_right (fun hall => by have h2 := hall i; simp [hi] at h2)]
  acc := by
    show nfFn .acc (fun _ => none) = none
    unfold nfFn
    rw [dite_eq_left (fun i => absurd i.2 (by simp [MSym.ar]))]
    exact nvOf_nf_eq_none.mpr (nf_hasAcc (hasAcc_app.mpr (Or.inl rfl)))

theorem inputT_noAcc (C : T) (hC : dataG C = true) (e : ℕ) : hasAcc (inputT C e) = false := by
  have h1 := data_noAcc _ hC
  have h2 := data_noAcc _ (dataG_enCont .halt)
  have h3 := data_noAcc _ (dataG_enList [e])
  have h4 := data_noAcc _ dataG_hnilT
  simp [inputT, hasAcc, isAcc, List.ofFn_succ, h1, h2, h3, h4]

/-- One infinite strict model separates every input from `acc`. -/
theorem strict_separating_model :
    ∃ (D : Type) (A : Alg msig D) (bot : D), StrictModel A bot ∧
      ∀ e, A.evalG (inputT (enCode cU) e) ≠ A.evalG accT := by
  refine ⟨Option NV, nfAlg, none, nfAlg_strict, fun e => ?_⟩
  rw [nfAlg_evalG, nfAlg_evalG, nf_of_NF RS_criterion _ (inputT_NF e)]
  have hacc : nvOf (nf RS_criterion accT) = none :=
    nvOf_nf_eq_none.mpr (nf_hasAcc (by simp [accT, hasAcc, isAcc]))
  rw [hacc]
  unfold nvOf
  rw [dite_eq_left ⟨inputT_NF e, inputT_noAcc _ (dataG_enCode cU) e⟩]
  exact Option.some_ne_none _

end Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings
