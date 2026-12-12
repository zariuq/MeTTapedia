module

public import Lean4Lean.Theory.Typing.Env
public import Lean4Lean.Theory.Typing.EnvLemmas
public import Lean4Lean.Theory.Typing.InductiveLemmas
public import Lean4Lean.Theory.Typing.Strong
public import ConLeche.SetModel
meta import Lean4Lean.Theory.Meta

/-!
# Soundness of `Lean4Lean.VEnv.IsDefEq` in `ConLeche.SetModel`

Interprets `Lean4Lean`'s declarative typed core (`VExpr`, `VEnv`, `VEnv.IsDefEq`, including the
quotient system and standard Lean axioms) directly into any model `V` of `ConLeche.SetTheory`
(ZF⁻ plus an ω-chain of Grothendieck universes `univChain 0 ∈ univChain 1 ∈ ...`).

Main results (all sorry-free, standard Lean axioms only):

* `IsDefEqStrong.sound` and `IsDefEq.sound` (using `VEnv.WF.ordered` with full inductive `addInduct_WF`):
  every derivable judgment `env.IsDefEq U Γ e₁ e₂ A` denotes equal elements residing in `eval A`
  under every universe valuation and satisfying context assignment.
* `HasType.no_false_of_model`: no ordered environment with a `VModel` proves `∀ (p : Prop), p`.
* `univ_inj`, `univ_ne_piV`, `sort_inv_of_sat`, `sort_forallE_inv_of_sat`: universe injectivity
  and `Sort`/`∀` non-confusion for satisfiable contexts (including the empty context).
* `Models.extend_def`, `Models.extend_opaque`, `Models.extend_example`, `Models.extend_eq`,
  `Models.extend_quot` (full `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, and `quotDefEq`),
  `Models.extend_propext`, `Models.extend_quot_sound`, and `Models.extend_classical_choice`.
* `SafeVEnv.consistent`: safe environments built from empty, definitions, opaques, examples,
  `Eq`, `Quot`, `{propext, Quot.sound, Classical.choice}`, and model-extending inductive blocks
  admit no closed proof of `∀ (p : Prop), p`.
* Negative controls `raw_VEnv_WF_inconsistent_via_axiom` and
  `raw_VEnv_WF_inconsistent_via_mutualDef`: unrestricted `Lean4Lean.VEnv.WF` admits both an
  unfiltered `axiom boom : False` and a cyclic `mutualDef loop : False := loop`, confirming why
  consistency requires `SafeVEnv`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Lean4Lean
open ConLeche
open ConLeche.SetTheory
open ConLeche.SetModel

universe u

/-- Impredicative `False := ∀ (p : Sort 0), p` in `VExpr`. -/
def vFalse : VExpr := .forallE (.sort .zero) (.bvar 0)

/-! ## 1. Pure Set-Theoretic Separation Facts on `ConLeche.SetModel` -/

section SetFacts

variable {V : Type u} [SetTheory V]

/-- Regularity forbids self-membership `x ∈ˢ x`. -/
theorem mem_irrefl (x : V) : ¬ x ∈ˢ x := by
  intro hx
  let s : V := upair x x
  have hne : ∃ y, y ∈ˢ s := ⟨x, mem_upair.mpr (Or.inl rfl)⟩
  obtain ⟨y, hy, hmin⟩ := SetTheory.regularity s hne
  have hyx : y = x := by
    rcases mem_upair.mp hy with rfl | rfl <;> rfl
  subst hyx
  exact hmin ⟨y, hx, mem_upair.mpr (Or.inl rfl)⟩

/-- Strict monotonicity of the universe tower: `m < n → univ m ∈ˢ univ n`. -/
theorem univ_mem_of_lt {m n : Nat} (h : m < n) : (univ m : V) ∈ˢ univ n :=
  univ_mono (Nat.succ_le_of_lt h) _ (univ_mem_univ m)

/-- Injectivity of `univ : Nat → V`. -/
theorem univ_inj {m n : Nat} (h : (univ m : V) = univ n) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have hm : (univ m : V) ∈ˢ univ n := univ_mem_of_lt hlt
    rw [h] at hm
    exact False.elim (mem_irrefl (univ n) hm)
  · exact heq
  · have hn : (univ n : V) ∈ˢ univ m := univ_mem_of_lt hgt
    rw [h] at hn
    exact False.elim (mem_irrefl (univ n) hn)

/-- Over an inhabited domain, `∅` is never a member of `piSet A B`. -/
theorem empty_not_mem_piSet {A : V} {B : V → V} {x : V} (hx : x ∈ˢ A) :
    ¬ (empty : V) ∈ˢ piSet A B := by
  intro hem
  obtain ⟨_, htot⟩ := mem_piSet.mp hem
  obtain ⟨y, hy, _⟩ := htot x hx
  exact not_mem_empty _ hy

/-- No sort universe `univ n` ever equals a two-regime function space `piV A B`. -/
theorem univ_ne_piV (n : Nat) (A : V) (B : V → V) : (univ n : V) ≠ piV A B := by
  intro heq
  by_cases hp : propN A B = 0
  · have hmem : piV A B ∈ˢ (univZero : V) := by
      unfold piV; rw [hp, piR_zero]; exact truthVal_mem_univZero _
    rw [← heq] at hmem
    exact univ_not_mem_univZero n hmem
  · have hex : ∃ x, x ∈ˢ A := by
      apply Classical.byContradiction
      intro hne
      apply hp
      rw [propN_eq_zero]
      intro x hx
      exact False.elim (hne ⟨x, hx⟩)
    obtain ⟨x, hx⟩ := hex
    have hem : (empty : V) ∈ˢ piSet A B := by
      have h0 : (empty : V) ∈ˢ (univ n : V) := empty_mem_univ n
      rw [heq] at h0
      unfold piV at h0
      rwa [piR_pos hp] at h0
    exact empty_not_mem_piSet hx hem

end SetFacts

/-! ## 2. Constant-Valuation Models and Expression Denotation -/

/-- Interpretation of `Lean4Lean` constant symbols at evaluated natural-number universe arguments. -/
structure VModel (V : Type u) [SetTheory V] where
  const : Lean.Name → List Nat → V

namespace VModel

variable {V : Type u} [SetTheory V]

/-- Update a single constant symbol's interpretation. -/
def update (M : VModel V) (name : Lean.Name) (val : List Nat → V) : VModel V where
  const c ls := if c = name then val ls else M.const c ls

@[simp] theorem update_self (M : VModel V) (name : Lean.Name) (val : List Nat → V) (ls : List Nat) :
    (M.update name val).const name ls = val ls := by
  simp [update]

@[simp] theorem update_ne (M : VModel V) {name c : Lean.Name} (h : c ≠ name)
    (val : List Nat → V) (ls : List Nat) :
    (M.update name val).const c ls = M.const c ls := by
  simp [update, h]

/-- Default empty model mapping every constant to `∅`. -/
noncomputable def empty : VModel V where
  const _ _ := SetTheory.empty

/-- Denotation of a `VExpr` in `ConLeche.SetModel` under universe assignment `ns`
and innermost-first de Bruijn valuation `ρ`. -/
noncomputable def eval (M : VModel V) (ns : List Nat) : List V → VExpr → V
  | ρ, .bvar i => ρ.getD i SetTheory.empty
  | _, .sort l => univ (l.eval ns)
  | _, .const c ls => M.const c (ls.map (VLevel.eval ns))
  | ρ, .app f a => app (eval M ns ρ f) (eval M ns ρ a)
  | ρ, .lam A b => lamV (eval M ns ρ A) (fun x => eval M ns (x :: ρ) b)
  | ρ, .forallE A B => piV (eval M ns ρ A) (fun x => eval M ns (x :: ρ) B)

/-- Every constant name syntactically appearing in `e` satisfies `P`. -/
def AllConsts (P : Lean.Name → Prop) : VExpr → Prop
  | .bvar _ | .sort _ => True
  | .const c _ => P c
  | .app f a | .lam f a | .forallE f a => AllConsts P f ∧ AllConsts P a

theorem eval_congr_const {M₁ M₂ : VModel V} {ns : List Nat} {e : VExpr}
    (h : AllConsts (fun c => ∀ ls, M₁.const c ls = M₂.const c ls) e) :
    ∀ ρ, M₁.eval ns ρ e = M₂.eval ns ρ e := by
  induction e with
  | bvar _ | sort _ => intro _; rfl
  | const c ls => intro _; exact h _
  | app f a ihf iha =>
    intro ρ; simp only [eval, ihf h.1 ρ, iha h.2 ρ]
  | lam A b ihA ihb =>
    intro ρ
    simp only [eval, ihA h.1 ρ]
    exact lamV_congr fun x _ => ihb h.2 (x :: ρ)
  | forallE A B ihA ihB =>
    intro ρ
    simp only [eval, ihA h.1 ρ]
    exact piV_congr fun x _ => ihB h.2 (x :: ρ)

theorem eval_update_of_not_const {M : VModel V} {nm : Lean.Name} {val : List Nat → V}
    {ns : List Nat} {e : VExpr} (h : AllConsts (· ≠ nm) e) (ρ : List V) :
    (M.update nm val).eval ns ρ e = M.eval ns ρ e :=
  eval_congr_const (by
    clear ρ
    induction e with
    | bvar _ | sort _ => trivial
    | const c _ => intro ls; exact update_ne M h val ls
    | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩) ρ

private theorem getD_append_left {α : Type u} (l₁ l₂ : List α) {i : Nat} (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left h]

private theorem getD_append_right {α : Type u} (l₁ l₂ : List α) {i : Nat} (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD, List.getElem?_append_right h]

theorem eval_liftN (M : VModel V) (ns : List Nat) (δ ρ₂ : List V) :
    ∀ (e : VExpr) (ρ₁ : List V),
      M.eval ns (ρ₁ ++ δ ++ ρ₂) (e.liftN δ.length ρ₁.length) = M.eval ns (ρ₁ ++ ρ₂) e
  | .bvar i, ρ₁ => by
    simp only [VExpr.liftN, liftVar, eval]
    split
    · next hlt =>
      rw [List.append_assoc, getD_append_left ρ₁ (δ ++ ρ₂) _ hlt, getD_append_left ρ₁ ρ₂ _ hlt]
    · next hge =>
      have hle : ρ₁.length ≤ i := Nat.le_of_not_lt hge
      have hle' : (ρ₁ ++ δ).length ≤ δ.length + i := by
        simp only [List.length_append]; omega
      rw [getD_append_right (ρ₁ ++ δ) ρ₂ _ hle', getD_append_right ρ₁ ρ₂ _ hle]
      congr 1; simp only [List.length_append]; omega
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, ρ₁ => by
    simp only [VExpr.liftN, eval, eval_liftN M ns δ ρ₂ f ρ₁, eval_liftN M ns δ ρ₂ a ρ₁]
  | .lam A b, ρ₁ => by
    simp only [VExpr.liftN, eval, eval_liftN M ns δ ρ₂ A ρ₁]
    exact lamV_congr fun x _ => eval_liftN M ns δ ρ₂ b (x :: ρ₁)
  | .forallE A B, ρ₁ => by
    simp only [VExpr.liftN, eval, eval_liftN M ns δ ρ₂ A ρ₁]
    exact piV_congr fun x _ => eval_liftN M ns δ ρ₂ B (x :: ρ₁)

theorem eval_lift (M : VModel V) (ns : List Nat) (x : V) (ρ : List V) (e : VExpr) :
    M.eval ns (x :: ρ) e.lift = M.eval ns ρ e :=
  eval_liftN M ns [x] ρ e []

theorem eval_inst (M : VModel V) (ns : List Nat) (ρ₂ : List V) (e₀ : VExpr) :
    ∀ (e : VExpr) (ρ₁ : List V),
      M.eval ns (ρ₁ ++ ρ₂) (e.inst e₀ ρ₁.length) =
        M.eval ns (ρ₁ ++ M.eval ns ρ₂ e₀ :: ρ₂) e
  | .bvar i, ρ₁ => by
    simp only [VExpr.inst, VExpr.instVar]
    by_cases hlt : i < ρ₁.length
    · rw [ite_eq_left hlt]; simp only [eval]
      rw [getD_append_left ρ₁ ρ₂ _ hlt, getD_append_left ρ₁ _ _ hlt]
    · rw [ite_eq_right hlt]
      by_cases heq : i = ρ₁.length
      · rw [ite_eq_left heq]
        subst heq
        have hlift := eval_liftN M ns ρ₁ ρ₂ e₀ []
        simp only [List.nil_append, List.length_nil] at hlift
        rw [hlift]
        simp [eval, List.getD]
      · rw [ite_eq_right heq]
        have hgt : ρ₁.length < i := by omega
        simp only [eval]
        rw [getD_append_right ρ₁ ρ₂ _ (by omega), getD_append_right ρ₁ _ _ (by omega)]
        have hsub : i - ρ₁.length = (i - 1 - ρ₁.length) + 1 := by omega
        rw [hsub]; rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, ρ₁ => by
    simp only [VExpr.inst, eval, eval_inst M ns ρ₂ e₀ f ρ₁, eval_inst M ns ρ₂ e₀ a ρ₁]
  | .lam A b, ρ₁ => by
    simp only [VExpr.inst, eval, eval_inst M ns ρ₂ e₀ A ρ₁]
    exact lamV_congr fun x _ => eval_inst M ns ρ₂ e₀ b (x :: ρ₁)
  | .forallE A B, ρ₁ => by
    simp only [VExpr.inst, eval, eval_inst M ns ρ₂ e₀ A ρ₁]
    exact piV_congr fun x _ => eval_inst M ns ρ₂ e₀ B (x :: ρ₁)

theorem eval_inst_zero (M : VModel V) (ns : List Nat) (ρ : List V) (e e₀ : VExpr) :
    M.eval ns ρ (e.inst e₀) = M.eval ns (M.eval ns ρ e₀ :: ρ) e :=
  eval_inst M ns ρ e₀ e []

theorem eval_instL (M : VModel V) (ns : List Nat) (ls : List VLevel) :
    ∀ (e : VExpr) (ρ : List V),
      M.eval ns ρ (e.instL ls) = M.eval (ls.map (VLevel.eval ns)) ρ e
  | .bvar _, _ => rfl
  | .sort u, _ => by simp only [VExpr.instL, eval, VLevel.eval_inst]
  | .const c us, _ => by
    simp only [VExpr.instL, eval, List.map_map]
    congr 1; apply List.map_congr_left; intro u _; exact VLevel.eval_inst
  | .app f a, ρ => by
    simp only [VExpr.instL, eval, eval_instL M ns ls f ρ, eval_instL M ns ls a ρ]
  | .lam A b, ρ => by
    simp only [VExpr.instL, eval, eval_instL M ns ls A ρ]
    exact lamV_congr fun x _ => eval_instL M ns ls b (x :: ρ)
  | .forallE A B, ρ => by
    simp only [VExpr.instL, eval, eval_instL M ns ls A ρ]
    exact piV_congr fun x _ => eval_instL M ns ls B (x :: ρ)

theorem eval_closedN (M : VModel V) (ns : List Nat) (ρ₂ ρ₂' : List V) :
    ∀ (e : VExpr) (ρ₁ : List V), e.ClosedN ρ₁.length →
      M.eval ns (ρ₁ ++ ρ₂) e = M.eval ns (ρ₁ ++ ρ₂') e
  | .bvar i, ρ₁, h => by
    simp only [eval]
    rw [getD_append_left ρ₁ ρ₂ _ h, getD_append_left ρ₁ ρ₂' _ h]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, ρ₁, h => by
    simp only [eval, eval_closedN M ns ρ₂ ρ₂' f ρ₁ h.1, eval_closedN M ns ρ₂ ρ₂' a ρ₁ h.2]
  | .lam A b, ρ₁, h => by
    simp only [eval, eval_closedN M ns ρ₂ ρ₂' A ρ₁ h.1]
    exact lamV_congr fun x _ => eval_closedN M ns ρ₂ ρ₂' b (x :: ρ₁) h.2
  | .forallE A B, ρ₁, h => by
    simp only [eval, eval_closedN M ns ρ₂ ρ₂' A ρ₁ h.1]
    exact piV_congr fun x _ => eval_closedN M ns ρ₂ ρ₂' B (x :: ρ₁) h.2

theorem eval_closed (M : VModel V) (ns : List Nat) (ρ : List V) {e : VExpr} (h : e.ClosedN 0) :
    M.eval ns ρ e = M.eval ns [] e :=
  eval_closedN M ns ρ [] e [] h

theorem map_eval_eq_of_forall₂ {ns : List Nat} {ls ls' : List VLevel}
    (h : List.Forall₂ (· ≈ ·) ls ls') :
    ls.map (VLevel.eval ns) = ls'.map (VLevel.eval ns) := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [VLevel.equiv_def.mp hab ns, ih]

/-- Semantic satisfaction of a local context `Γ` by value list `ρ`. -/
inductive CtxSat (M : VModel V) (ns : List Nat) : List VExpr → List V → Prop where
  | nil : CtxSat M ns [] []
  | cons {Γ ρ A x} :
      CtxSat M ns Γ ρ → x ∈ˢ M.eval ns ρ A → CtxSat M ns (A :: Γ) (x :: ρ)

theorem Lookup.sat {M : VModel V} {ns : List Nat} {Γ : List VExpr} {ρ : List V}
    {i : Nat} {A : VExpr} (hl : Lookup Γ i A) (hs : M.CtxSat ns Γ ρ) :
    ρ.getD i SetTheory.empty ∈ˢ M.eval ns ρ A := by
  induction hl generalizing ρ with
  | zero =>
    cases hs with
    | cons _ hx =>
      simpa [List.getD, eval_lift] using hx
  | succ _ ih =>
    cases hs with
    | cons hrest _ =>
      simpa [List.getD, eval_lift] using ih hrest

/-- Semantic validity of a `VEnv` in `M`. -/
structure Models (M : VModel V) (env : VEnv) : Prop where
  const_mem : ∀ {c ci}, env.constants c = some ci →
    ∀ ns : List Nat, ns.length = ci.uvars → M.const c ns ∈ˢ M.eval ns [] ci.type
  defeq_eq : ∀ {df}, env.defeqs df →
    ∀ ns : List Nat, ns.length = df.uvars → M.eval ns [] df.lhs = M.eval ns [] df.rhs

/-- Every constant name mentioned in a typed judgment of `env` is declared in `env`
(used to keep `eval` invariant when extending `M` at a fresh constant name). -/
theorem allConsts_of_isDefEq_aux {env : VEnv} {U : Nat}
    (hEnvC : ∀ {c ci}, env.constants c = some ci → AllConsts env.contains ci.type)
    (hEnvD : ∀ {df}, env.defeqs df →
      AllConsts env.contains df.lhs ∧ AllConsts env.contains df.rhs ∧ AllConsts env.contains df.type)
    {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (H : env.IsDefEq U Γ e₁ e₂ A) :
    (∀ T ∈ Γ, AllConsts env.contains T) →
    AllConsts env.contains e₁ ∧ AllConsts env.contains e₂ ∧ AllConsts env.contains A := by
  have hliftN : ∀ {e n k}, AllConsts env.contains e → AllConsts env.contains (e.liftN n k) := by
    intro e
    induction e with
    | bvar _ | sort _ => intro _ _ _; trivial
    | const _ _ => intro _ _ h; exact h
    | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
      intro _ _ h; exact ⟨ih1 h.1, ih2 h.2⟩
  have hinst : ∀ {e e₀ k}, AllConsts env.contains e → AllConsts env.contains e₀ →
      AllConsts env.contains (e.inst e₀ k) := by
    intro e
    induction e with
    | bvar i =>
      intro e₀ k _ h₀
      simp only [VExpr.inst, VExpr.instVar]
      split
      · trivial
      · split
        · exact hliftN h₀
        · trivial
    | sort _ => intro _ _ _ _; trivial
    | const _ _ => intro _ _ h _; exact h
    | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
      intro _ _ h h₀; exact ⟨ih1 h.1 h₀, ih2 h.2 h₀⟩
  have hinstL : ∀ {e ls}, AllConsts env.contains e → AllConsts env.contains (e.instL ls) := by
    intro e
    induction e with
    | bvar _ | sort _ => intro _ _; trivial
    | const _ _ => intro _ h; exact h
    | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
      intro _ h; exact ⟨ih1 h.1, ih2 h.2⟩
  have hlookup : ∀ {Δ i T}, Lookup Δ i T → (∀ X ∈ Δ, AllConsts env.contains X) →
      AllConsts env.contains T := by
    intro Δ i T hl
    induction hl with
    | zero => intro h; exact hliftN (h _ (List.mem_cons_self ..))
    | succ _ ih => intro h; exact hliftN (ih fun X hX => h X (List.mem_cons_of_mem _ hX))
  induction H with
  | bvar hl => intro hΓ; exact ⟨trivial, trivial, hlookup hl hΓ⟩
  | symm _ ih => intro hΓ; obtain ⟨h1, h2, h3⟩ := ih hΓ; exact ⟨h2, h1, h3⟩
  | trans _ _ ih1 ih2 =>
    intro hΓ; obtain ⟨h1, _, h3⟩ := ih1 hΓ; obtain ⟨_, h2, _⟩ := ih2 hΓ; exact ⟨h1, h2, h3⟩
  | sortDF => intro _; exact ⟨trivial, trivial, trivial⟩
  | constDF hc =>
    intro _; exact ⟨⟨_, hc⟩, ⟨_, hc⟩, hinstL (hEnvC hc)⟩
  | appDF _ _ ihf iha =>
    intro hΓ
    obtain ⟨hf1, hf2, hpi⟩ := ihf hΓ
    obtain ⟨ha1, ha2, _⟩ := iha hΓ
    exact ⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩, hinst hpi.2 ha1⟩
  | @lamDF Γ A A' _ body body' _ _ _ ihA ihb =>
    intro hΓ
    obtain ⟨hA1, hA2, _⟩ := ihA hΓ
    have hΓ' : ∀ T ∈ A :: Γ, AllConsts env.contains T := by
      intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
      · exact hA1
      · exact hΓ T hT'
    obtain ⟨hb1, hb2, hB⟩ := ihb hΓ'
    exact ⟨⟨hA1, hb1⟩, ⟨hA2, hb2⟩, ⟨hA1, hB⟩⟩
  | @forallEDF Γ A A' _ body body' _ _ _ ihA ihB =>
    intro hΓ
    obtain ⟨hA1, hA2, _⟩ := ihA hΓ
    have hΓ' : ∀ T ∈ A :: Γ, AllConsts env.contains T := by
      intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
      · exact hA1
      · exact hΓ T hT'
    obtain ⟨hB1, hB2, _⟩ := ihB hΓ'
    exact ⟨⟨hA1, hB1⟩, ⟨hA2, hB2⟩, trivial⟩
  | defeqDF _ _ ihAB ihe =>
    intro hΓ
    obtain ⟨_, hB, _⟩ := ihAB hΓ
    obtain ⟨he1, he2, _⟩ := ihe hΓ
    exact ⟨he1, he2, hB⟩
  | @beta A Γ _ _ _ _ _ ihe iha =>
    intro hΓ
    obtain ⟨ha, _, hA⟩ := iha hΓ
    have hΓ' : ∀ T ∈ A :: Γ, AllConsts env.contains T := by
      intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
      · exact hA
      · exact hΓ T hT'
    obtain ⟨he, _, hB⟩ := ihe hΓ'
    exact ⟨⟨⟨hA, he⟩, ha⟩, hinst he ha, hinst hB ha⟩
  | eta _ ihe =>
    intro hΓ
    obtain ⟨he, _, hpi⟩ := ihe hΓ
    exact ⟨⟨hpi.1, ⟨hliftN he, trivial⟩⟩, he, hpi⟩
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    intro hΓ
    obtain ⟨hp, _, _⟩ := ihp hΓ
    obtain ⟨h1, _, _⟩ := ih1 hΓ
    obtain ⟨h2, _, _⟩ := ih2 hΓ
    exact ⟨h1, h2, hp⟩
  | extra hd =>
    intro _
    obtain ⟨h1, h2, h3⟩ := hEnvD hd
    exact ⟨hinstL h1, hinstL h2, hinstL h3⟩

/-- An environment is syntactically self-contained when all constant types and equations
only mention declared constants. -/
structure ConstClosed (env : VEnv) : Prop where
  const_closed : ∀ {c ci}, env.constants c = some ci → AllConsts env.contains ci.type
  defeq_closed : ∀ {df}, env.defeqs df →
    AllConsts env.contains df.lhs ∧ AllConsts env.contains df.rhs ∧ AllConsts env.contains df.type

theorem ConstClosed.empty : ConstClosed VEnv.empty where
  const_closed h := by cases h
  defeq_closed h := h.elim

theorem allConsts_mono {P Q : Lean.Name → Prop} (hpq : ∀ c, P c → Q c) :
    ∀ {e}, AllConsts P e → AllConsts Q e
  | .bvar _, _ | .sort _, _ => trivial
  | .const _ _, h => hpq _ h
  | .app _ _, h | .lam _ _, h | .forallE _ _, h =>
    ⟨allConsts_mono hpq h.1, allConsts_mono hpq h.2⟩

theorem ConstClosed.addConst {env env' : VEnv} {name : Lean.Name} {ci : VConstant}
    (hc : ConstClosed env) (hty : AllConsts env.contains ci.type)
    (hadd : env.addConst name ci = some env') : ConstClosed env' := by
  have hle : env ≤ env' := by
    unfold VEnv.addConst at hadd
    cases h : env.constants name with
    | some _ => rw [h] at hadd; cases hadd
    | none =>
      rw [h] at hadd; cases hadd
      refine ⟨fun {n a} hn => ?_, id⟩
      by_cases heq : name = n
      · subst heq; rw [h] at hn; cases hn
      · simp [heq, hn]
  have hsub : ∀ c, env.contains c → env'.contains c := fun _ ⟨a, ha⟩ => ⟨a, hle.constants ha⟩
  unfold VEnv.addConst at hadd
  cases h : env.constants name with
  | some _ => rw [h] at hadd; cases hadd
  | none =>
    rw [h] at hadd; cases hadd
    refine ⟨?_, ?_⟩
    · intro c ci' hci'
      by_cases heq : name = c
      · subst heq; simp only [ite_true, Option.some.injEq] at hci'; subst hci'
        exact allConsts_mono hsub hty
      · simp only [heq, ite_false] at hci'
        exact allConsts_mono hsub (hc.const_closed hci')
    · intro df hdf
      obtain ⟨h1, h2, h3⟩ := hc.defeq_closed hdf
      exact ⟨allConsts_mono hsub h1, allConsts_mono hsub h2, allConsts_mono hsub h3⟩

theorem ConstClosed.addDefEq {env : VEnv} {df : VDefEq}
    (hc : ConstClosed env)
    (h1 : AllConsts env.contains df.lhs)
    (h2 : AllConsts env.contains df.rhs)
    (h3 : AllConsts env.contains df.type) : ConstClosed (env.addDefEq df) where
  const_closed h := hc.const_closed h
  defeq_closed h := by
    rcases h with rfl | h'
    · exact ⟨h1, h2, h3⟩
    · exact hc.defeq_closed h'

theorem Ordered.constClosed {env : VEnv} (ho : env.Ordered) : ConstClosed env := by
  induction ho with
  | empty => exact ConstClosed.empty
  | const hord hwf hadd ih =>
    obtain ⟨_, hty⟩ := hwf
    have ht := (allConsts_of_isDefEq_aux ih.const_closed ih.defeq_closed hty (by simp)).1
    exact ih.addConst ht hadd
  | defeq hord hwf ih =>
    have h1 := allConsts_of_isDefEq_aux ih.const_closed ih.defeq_closed hwf.1 (by simp)
    have h2 := allConsts_of_isDefEq_aux ih.const_closed ih.defeq_closed hwf.2 (by simp)
    exact ih.addDefEq h1.1 h2.1 h1.2.2

theorem Models.update_fresh {M : VModel V} {env env' : VEnv} {name : Lean.Name} {ci : VConstant}
    (ho : env.Ordered) (hm : M.Models env) (hadd : env.addConst name ci = some env')
    (val : List Nat → V)
    (hval : ∀ ns, ns.length = ci.uvars → val ns ∈ˢ M.eval ns [] ci.type)
    (hty : AllConsts env.contains ci.type) :
    (M.update name val).Models env' := by
  have hcc := Ordered.constClosed ho
  unfold VEnv.addConst at hadd
  cases hnone : env.constants name with
  | some _ => rw [hnone] at hadd; cases hadd
  | none =>
    rw [hnone] at hadd; cases hadd
    have hne_of : ∀ {e}, AllConsts env.contains e → AllConsts (· ≠ name) e :=
      allConsts_mono fun c ⟨a, ha⟩ heq => by subst heq; rw [hnone] at ha; cases ha
    refine ⟨?_, ?_⟩
    · intro c ci' hci' ns hlen
      by_cases heq : name = c
      · subst heq; simp only [ite_true, Option.some.injEq] at hci'; subst hci'
        rw [update_self, eval_update_of_not_const (hne_of hty)]
        exact hval ns hlen
      · simp only [heq, ite_false] at hci'
        rw [update_ne M (Ne.symm heq), eval_update_of_not_const (hne_of (hcc.const_closed hci'))]
        exact hm.const_mem hci' ns hlen
    · intro df hdf ns hlen
      obtain ⟨h1, h2, _⟩ := hcc.defeq_closed hdf
      rw [eval_update_of_not_const (hne_of h1), eval_update_of_not_const (hne_of h2)]
      exact hm.defeq_eq hdf ns hlen

/-! ## 3. Core Soundness Theorem for All 13 Rules of `IsDefEq` -/

/-- `Lean.Nat.imax` by cases, read off lean4lean's level laws `imax_zero` and
`IsNeverZero.imax_eq_max` at parameter levels. -/
theorem nat_imax_eq_ite (u v : Nat) :
    Lean.Nat.imax u v = if v = 0 then 0 else Nat.max u v := by
  cases v with
  | zero =>
    have h := VLevel.equiv_def.mp (VLevel.imax_zero (a := .param 0)) [u]
    simpa [VLevel.eval] using h
  | succ w =>
    have hnz : VLevel.IsNeverZero (.succ (.param 1)) := fun ls => by simp [VLevel.eval]
    have h := VLevel.equiv_def.mp (VLevel.IsNeverZero.imax_eq_max (a := .param 0) hnz) [u, w]
    simpa [VLevel.eval] using h

theorem IsDefEqStrong.sound {M : VModel V} {env : VEnv} (ho : env.Ordered) (hm : M.Models env)
    {U : Nat} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (H : env.IsDefEqStrong U Γ e₁ e₂ A) :
    ∀ {ns : List Nat} {ρ : List V}, M.CtxSat ns Γ ρ →
      M.eval ns ρ e₁ = M.eval ns ρ e₂ ∧ M.eval ns ρ e₁ ∈ˢ M.eval ns ρ A := by
  induction H with
  | bvar hl _ _ _ =>
    intro ns ρ hsat
    exact ⟨rfl, Lookup.sat hl hsat⟩
  | symm _ ih =>
    intro ns ρ hsat
    obtain ⟨heq, hmem⟩ := ih hsat
    exact ⟨heq.symm, heq ▸ hmem⟩
  | trans _ _ ih1 ih2 =>
    intro ns ρ hsat
    obtain ⟨h12, hm1⟩ := ih1 hsat
    obtain ⟨h23, _⟩ := ih2 hsat
    exact ⟨h12.trans h23, hm1⟩
  | sortDF _ _ heqv =>
    intro ns ρ _
    refine ⟨?_, ?_⟩
    · simp only [eval]; rw [VLevel.equiv_def.mp heqv ns]
    · simp only [eval, VLevel.eval]; exact univ_mem_univ _
  | @constDF _ _ ls _ _ _ hc _ _ hlen hfa _ hty0 _ _ _ =>
    intro ns ρ _
    have hmap := map_eval_eq_of_forall₂ (ns := ns) hfa
    have hclosed : (VExpr.instL _ _).ClosedN 0 :=
      hty0.defeq.closedN ho (show CtxClosed [] from trivial)
    have hcm := hm.const_mem hc (ns := ls.map (VLevel.eval ns)) (by rw [List.length_map]; exact hlen)
    refine ⟨by simp only [eval, hmap], ?_⟩
    simp only [eval]
    rw [eval_closed M ns ρ hclosed, eval_instL]
    exact hcm
  | appDF _ _ _ _ _ _ _ _ _ ihf iha _ =>
    intro ns ρ hsat
    obtain ⟨hf_eq, hf_mem⟩ := ihf hsat
    obtain ⟨ha_eq, ha_mem⟩ := iha hsat
    refine ⟨by simp only [eval, hf_eq, ha_eq], ?_⟩
    simp only [eval]
    rw [eval_inst_zero]
    exact app_mem_piV hf_mem ha_mem
  | lamDF _ _ _ _ _ _ _ ihA ihB _ ihb _ =>
    intro ns ρ hsat
    obtain ⟨hA_eq, _⟩ := ihA hsat
    have hBty : ∀ x, x ∈ˢ M.eval ns ρ _ → IsTy (M.eval ns (x :: ρ) _) := fun x hx =>
      IsTy_of_mem_univ (ihB (hsat.cons hx)).2
    refine ⟨?_, ?_⟩
    · simp only [eval, ← hA_eq]
      exact lamV_congr fun x hx => (ihb (hsat.cons hx)).1
    · simp only [eval]
      exact lamV_mem (fun x hx => (ihb (hsat.cons hx)).2) hBty
  | forallEDF _ _ _ _ _ ihA ihB _ =>
    intro ns ρ hsat
    obtain ⟨hA_eq, hA_mem⟩ := ihA hsat
    refine ⟨?_, ?_⟩
    · simp only [eval, ← hA_eq]
      exact piV_congr fun x hx => (ihB (hsat.cons hx)).1
    · simp only [eval, VLevel.eval]
      have hpi := piV_mem_univ hA_mem (fun x hx => (ihB (hsat.cons hx)).2)
      simpa [nat_imax_eq_ite] using hpi
  | defeqDF _ _ _ ihAB ihe =>
    intro ns ρ hsat
    obtain ⟨hAB, _⟩ := ihAB hsat
    obtain ⟨he, hmem⟩ := ihe hsat
    exact ⟨he, hAB ▸ hmem⟩
  | @beta _ A _ B _ e e' _ _ _ _ _ _ _ _ _ _ ihe iha _ _ =>
    intro ns ρ hsat
    obtain ⟨_, ha_mem⟩ := iha hsat
    have hb_mem := (ihe (hsat.cons ha_mem)).2
    have hbeta : M.eval ns ρ (.app (.lam A e) e') = M.eval ns ρ (e.inst e') := by
      simp only [eval]
      rw [app_lamV ha_mem, eval_inst_zero]
    refine ⟨hbeta, ?_⟩
    rw [hbeta, eval_inst_zero, eval_inst_zero]
    exact hb_mem
  | @eta _ A _ B _ e _ _ _ _ _ _ _ _ _ ihB _ ihe _ _ =>
    intro ns ρ hsat
    obtain ⟨_, he_mem⟩ := ihe hsat
    have hBty : ∀ x, x ∈ˢ M.eval ns ρ A → IsTy (M.eval ns (x :: ρ) B) := fun x hx =>
      IsTy_of_mem_univ (ihB (hsat.cons hx)).2
    have heta : M.eval ns ρ (.lam A (.app e.lift (.bvar 0))) = M.eval ns ρ e := by
      simp only [eval, List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hcongr : lamV (M.eval ns ρ A) (fun x => app (M.eval ns (x :: ρ) e.lift) x) =
          lamV (M.eval ns ρ A) (fun x => app (M.eval ns ρ e) x) :=
        lamV_congr fun x _ => by rw [eval_lift]
      rw [hcongr]
      exact lamV_eta he_mem hBty
    exact ⟨heta, heta ▸ he_mem⟩
  | @proofIrrel _ p _ _ _ _ _ ihp ih1 ih2 =>
    intro ns ρ hsat
    have hp0 : M.eval ns ρ p ∈ˢ (univZero : V) := by
      simpa [eval, VLevel.eval, univ_zero] using (ihp hsat).2
    have h1 := (ih1 hsat).2
    have h2 := (ih2 hsat).2
    exact ⟨(eq_pt_of_mem_univZero hp0 h1).trans (eq_pt_of_mem_univZero hp0 h2).symm, h1⟩
  | @extra _ ls _ _ hd _ hlen _ ht0 h10 h20 _ _ _ ih10 _ _ _ =>
    intro ns ρ hsat
    have hcl1 : (VExpr.instL _ _).ClosedN 0 :=
      h10.defeq.closedN ho (show CtxClosed [] from trivial)
    have hcl2 : (VExpr.instL _ _).ClosedN 0 :=
      h20.defeq.closedN ho (show CtxClosed [] from trivial)
    have hclT : (VExpr.instL _ _).ClosedN 0 :=
      ht0.defeq.closedN ho (show CtxClosed [] from trivial)
    have heq := hm.defeq_eq hd (ns := ls.map (VLevel.eval ns)) (by rw [List.length_map]; exact hlen)
    have hmem0 := (ih10 (ns := ns) .nil).2
    refine ⟨?_, ?_⟩
    · rw [eval_closed M ns ρ hcl1, eval_closed M ns ρ hcl2, eval_instL, eval_instL]
      exact heq
    · rw [eval_closed M ns ρ hcl1, eval_closed M ns ρ hclT]
      exact hmem0

/-- Soundness of `VEnv.IsDefEq` for any ordered environment modeled by `M`. -/
theorem IsDefEq.sound_of_ordered {M : VModel V} {env : VEnv}
    (ho : env.Ordered) (hm : M.Models env)
    {U : Nat} {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    {e₁ e₂ A : VExpr} (H : env.IsDefEq U Γ e₁ e₂ A)
    {ns : List Nat} {ρ : List V} (hsat : M.CtxSat ns Γ ρ) :
    M.eval ns ρ e₁ = M.eval ns ρ e₂ ∧ M.eval ns ρ e₁ ∈ˢ M.eval ns ρ A :=
  IsDefEqStrong.sound ho hm (H.strong ho hΓ) hsat

/-- Soundness of `VEnv.IsDefEq` for any `VEnv.WF` environment modeled by `M`
(using `VEnv.WF.ordered`, backed by the sorry-free `VEnv.addInduct_WF` proof). -/
theorem IsDefEq.sound {M : VModel V} {env : VEnv}
    (hwf : env.WF) (hm : M.Models env)
    {U : Nat} {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    {e₁ e₂ A : VExpr} (H : env.IsDefEq U Γ e₁ e₂ A)
    {ns : List Nat} {ρ : List V} (hsat : M.CtxSat ns Γ ρ) :
    M.eval ns ρ e₁ = M.eval ns ρ e₂ ∧ M.eval ns ρ e₁ ∈ˢ M.eval ns ρ A :=
  IsDefEq.sound_of_ordered hwf.ordered hm hΓ H hsat

/-- `vFalse` denotes `∅` in every model. -/
theorem eval_vFalse (M : VModel V) (ns : List Nat) (ρ : List V) :
    M.eval ns ρ vFalse = SetTheory.empty := by
  simp only [vFalse, eval, VLevel.eval, univ_zero, List.getD, List.getElem?_cons_zero,
    Option.getD_some]
  rw [piV_eq_zero (fun p hp => hp), piR_zero]
  exact truthVal_eq_empty fun hall => by
    have hem : (SetTheory.empty : V) ∈ˢ (univZero : V) := by
      simpa [univ_zero] using empty_mem_univ (V := V) 0
    obtain ⟨y, hy⟩ := hall SetTheory.empty hem
    exact not_mem_empty y hy

/-- **Consistency:** no ordered environment admitting a `VModel` proves `∀ (p : Prop), p`. -/
theorem no_false_of_model {M : VModel V} {env : VEnv}
    (ho : env.Ordered) (hm : M.Models env) (U : Nat) :
    ¬ ∃ e, env.HasType U [] e vFalse := by
  rintro ⟨e, he⟩
  have hmem := (IsDefEq.sound_of_ordered ho hm (show OnCtx [] _ from trivial) he
    (ns := List.replicate U 0) .nil).2
  rw [eval_vFalse] at hmem
  exact not_mem_empty _ hmem

/-! ## 4. Semantic Universe Injectivity & `Sort`/`∀` Disjointness -/

/-- Semantic universe injectivity over any universally satisfiable context. -/
theorem sort_inv_of_sat {M : VModel V} {env : VEnv}
    (ho : env.Ordered) (hm : M.Models env)
    {U : Nat} {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (hsat : ∀ ns : List Nat, ∃ ρ, M.CtxSat ns Γ ρ)
    {l₁ l₂ : VLevel} (h : env.IsDefEqU U Γ (.sort l₁) (.sort l₂)) :
    l₁ ≈ l₂ := by
  obtain ⟨A, hde⟩ := h
  rw [VLevel.equiv_def]
  intro ns
  obtain ⟨ρ, hρ⟩ := hsat ns
  have heq := (IsDefEq.sound_of_ordered ho hm hΓ hde hρ).1
  simp only [eval] at heq
  exact univ_inj heq

/-- Empty-context universe injectivity in any modeled ordered environment. -/
theorem sort_inv_empty {M : VModel V} {env : VEnv}
    (ho : env.Ordered) (hm : M.Models env) {U : Nat}
    {l₁ l₂ : VLevel} (h : env.IsDefEqU U [] (.sort l₁) (.sort l₂)) :
    l₁ ≈ l₂ :=
  sort_inv_of_sat ho hm (show OnCtx [] _ from trivial) (fun _ => ⟨[], .nil⟩) h

/-- Semantic `Sort`/`∀` non-confusion over any satisfiable context. -/
theorem sort_forallE_inv_of_sat {M : VModel V} {env : VEnv}
    (ho : env.Ordered) (hm : M.Models env)
    {U : Nat} {Γ : List VExpr} (hΓ : OnCtx Γ (env.IsType U))
    (hsat : ∃ ns ρ, M.CtxSat ns Γ ρ)
    {l : VLevel} {A B : VExpr} :
    ¬ env.IsDefEqU U Γ (.sort l) (.forallE A B) := by
  rintro ⟨T, hde⟩
  obtain ⟨ns, ρ, hρ⟩ := hsat
  have heq := (IsDefEq.sound_of_ordered ho hm hΓ hde hρ).1
  simp only [eval] at heq
  exact univ_ne_piV _ _ _ heq

/-- Empty-context `Sort`/`∀` non-confusion in any modeled ordered environment. -/
theorem sort_forallE_inv_empty {M : VModel V} {env : VEnv}
    (ho : env.Ordered) (hm : M.Models env) {U : Nat}
    {l : VLevel} {A B : VExpr} :
    ¬ env.IsDefEqU U [] (.sort l) (.forallE A B) :=
  sort_forallE_inv_of_sat ho hm (show OnCtx [] _ from trivial) ⟨[], [], .nil⟩

/-! ## 5. Incremental Model Extensions (`empty`, `def`, `opaque`, `example`, `Eq`, `Quot`, Standard Axioms) -/

theorem Models.empty : (VModel.empty (V := V)).Models VEnv.empty where
  const_mem h := by cases h
  defeq_eq h := h.elim

theorem Models.extend_opaque {M : VModel V} {env env' : VEnv} {ci : VDefVal}
    (ho : env.Ordered) (hm : M.Models env)
    (hwf : ci.WF env) (hadd : env.addConst ci.name ci.toVConstant = some env') :
    ∃ M' : VModel V, M'.Models env' ∧ ∀ c ls, env.contains c → M'.const c ls = M.const c ls := by
  have hcc := Ordered.constClosed ho
  have hall := allConsts_of_isDefEq_aux hcc.const_closed hcc.defeq_closed hwf (by simp)
  let M' := M.update ci.name (fun ns => M.eval ns [] ci.value)
  refine ⟨M', ?_, ?_⟩
  · exact hm.update_fresh ho hadd _
      (fun ns _ => (IsDefEq.sound_of_ordered ho hm (show OnCtx [] _ from trivial) hwf (ns := ns) .nil).2)
      hall.2.2
  · intro c ls ⟨a, ha⟩
    apply update_ne
    intro heq; subst heq
    unfold VEnv.addConst at hadd
    rw [ha] at hadd; cases hadd

theorem Models.extend_def {M : VModel V} {env env' : VEnv} {ci : VDefVal}
    (ho : env.Ordered) (hm : M.Models env)
    (hwf : ci.WF env) (hadd : env.addConst ci.name ci.toVConstant = some env') :
    ∃ M' : VModel V, M'.Models (env'.addDefEq ci.toDefEq) ∧
      ∀ c ls, env.contains c → M'.const c ls = M.const c ls := by
  have hcc := Ordered.constClosed ho
  have hall := allConsts_of_isDefEq_aux hcc.const_closed hcc.defeq_closed hwf (by simp)
  let M' := M.update ci.name (fun ns => M.eval ns [] ci.value)
  have hm' : M'.Models env' := hm.update_fresh ho hadd _
    (fun ns _ => (IsDefEq.sound_of_ordered ho hm (show OnCtx [] _ from trivial) hwf (ns := ns) .nil).2)
    hall.2.2
  have hnone : env.constants ci.name = none := by
    unfold VEnv.addConst at hadd
    cases h : env.constants ci.name with
    | none => rfl
    | some _ => rw [h] at hadd; cases hadd
  have hne_val : AllConsts (· ≠ ci.name) ci.value :=
    allConsts_mono (fun c ⟨a, ha⟩ heq => by subst heq; rw [hnone] at ha; cases ha) hall.1
  refine ⟨M', ⟨hm'.const_mem, ?_⟩, ?_⟩
  · intro df hdf ns hlen
    rcases hdf with rfl | hdf'
    · simp only [VDefVal.toDefEq, eval]
      have hmap : (VLevel.params ci.uvars).map (VLevel.eval ns) = ns := by
        apply List.ext_getElem
        · simp [VLevel.params, VDefVal.toDefEq] at hlen ⊢; exact hlen.symm
        · intro i h1 h2
          simp [VLevel.params, VLevel.eval, List.getD, h2]
      rw [hmap, update_self, eval_update_of_not_const hne_val]
    · exact hm'.defeq_eq hdf' ns hlen
  · intro c ls ⟨a, ha⟩
    apply update_ne
    intro heq; subst heq; rw [hnone] at ha; cases ha

/-- Standard `Eq` interpretation: `Eq.{u} α a b = eqv a b`. -/
noncomputable def eqVal : List Nat → V
  | [u] =>
    lamV (univ u) fun α =>
      lamV α fun a =>
        lamV α fun b => eqv a b
  | _ => SetTheory.empty

/-- Model condition stating that `Eq` is already installed and interpreted by `eqVal`. -/
def EqStandard (M : VModel V) (env : VEnv) : Prop :=
  env.constants ``Eq = some eqConst ∧
  ∀ u : Nat, M.const ``Eq [u] = eqVal [u]

theorem eqVal_mem (u : Nat) :
    eqVal [u] ∈ˢ (VModel.empty (V := V)).eval [u] [] eqConst.type := by
  change eqVal [u] ∈ˢ
    piV (univ u) (fun α => piV α (fun _ => piV α (fun _ => univ 0)))
  unfold eqVal
  refine lamV_mem (fun α hα => ?_) (fun α hα => ?_)
  · refine lamV_mem (fun a _ => ?_) (fun _ _ => ?_)
    · refine lamV_mem (fun b _ => ?_) (fun _ _ => IsTy_univ 0)
      rw [univ_zero]; exact eqv_mem_univZero a b
    · exact IsTy_of_mem_univ (piV_mem_univ hα (fun _ _ => univ_mem_univ 0))
  · exact IsTy_of_mem_univ (piV_mem_univ hα (fun _ _ =>
      piV_mem_univ hα (fun _ _ => univ_mem_univ 0)))

theorem app3_eqVal {u : Nat} {α a b : V} (hα : α ∈ˢ (univ u : V)) (ha : a ∈ˢ α) (hb : b ∈ˢ α) :
    app (app (app (eqVal [u]) α) a) b = eqv a b := by
  unfold eqVal
  rw [app_lamV hα, app_lamV ha, app_lamV hb]

/-- Standard `Quot` interpretation. -/
noncomputable def quotVal : List Nat → V
  | [u] =>
    lamV (univ u) fun α =>
      lamV (piV α fun _ => piV α fun _ => univ 0) fun r =>
        quotSet u α r
  | _ => SetTheory.empty

/-- Standard `Quot.mk` interpretation. -/
noncomputable def quotMkVal : List Nat → V
  | [u] =>
    lamV (univ u) fun α =>
      lamV (piV α fun _ => piV α fun _ => univ 0) fun r =>
        lamV α fun a =>
          quotClass u α r a
  | _ => SetTheory.empty

/-- Standard `Quot.lift` interpretation (picks canonical representative via `qrep`). -/
noncomputable def quotLiftVal : List Nat → V
  | [u, v] =>
    lamV (univ u) fun α =>
      lamV (piV α fun _ => piV α fun _ => univ 0) fun r =>
        lamV (univ v) fun β =>
          lamV (piV α fun _ => β) fun f =>
            lamV (piV α fun a => piV α fun b =>
              piV (app (app r a) b) fun _ => eqv (app f a) (app f b)) fun _ =>
              lamV (quotSet u α r) fun q =>
                app f (qrep u α r q)
  | _ => SetTheory.empty

/-- Standard `Quot.ind` interpretation (lands in `Prop`, hence `pt`). -/
noncomputable def quotIndVal : List Nat → V
  | [_] => pt
  | _ => SetTheory.empty

private theorem isTy_piV_of_univ {u v : Nat} {A : V} {B : V → V}
    (hA : A ∈ˢ (univ u : V)) (hB : ∀ x, x ∈ˢ A → B x ∈ˢ (univ v : V)) :
    IsTy (piV A B) :=
  IsTy_of_mem_univ (piV_mem_univ hA hB)

private theorem relSpace_mem_univ {u : Nat} {α : V} (hα : α ∈ˢ (univ u : V)) :
    piV α (fun _ => piV α (fun _ => (univ 0 : V))) ∈ˢ univ (Nat.max u 1) := by
  have h1 : ∀ _x : V, _x ∈ˢ α → piV α (fun _ => (univ 0 : V)) ∈ˢ univ (Nat.max u 1) := fun _ _ => by
    have hp := piV_mem_univ hα (fun (_ : V) _ => univ_mem_univ 0)
    rwa [ite_eq_right (by decide : (1 : Nat) ≠ 0)] at hp
  have h2 := piV_mem_univ hα h1
  have hne : Nat.max u 1 ≠ 0 := by
    intro h
    have : 1 ≤ Nat.max u 1 := Nat.le_max_right u 1
    omega
  rw [ite_eq_right hne] at h2
  have hmx : Nat.max u (Nat.max u 1) = Nat.max u 1 :=
    Nat.max_eq_right (Nat.le_max_left u 1)
  rwa [hmx] at h2

private theorem addConst_fresh {env env' : VEnv} {n : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') : env.constants n = none := by
  unfold VEnv.addConst at h
  cases hc : env.constants n with
  | none => rfl
  | some _ => rw [hc] at h; cases h

private theorem addConst_self {env env' : VEnv} {n : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') : env'.constants n = some ci := by
  unfold VEnv.addConst at h
  cases hc : env.constants n with
  | some _ => rw [hc] at h; cases h
  | none => rw [hc] at h; cases h; simp

private theorem addConst_ne {env env' : VEnv} {n m : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') (hne : m ≠ n) : env'.constants m = env.constants m := by
  unfold VEnv.addConst at h
  cases hc : env.constants n with
  | some _ => rw [hc] at h; cases h
  | none => rw [hc] at h; cases h; simp [Ne.symm hne]

/-- Full model extension for `VEnv.addQuot` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`,
and the computation rule `Quot.lift f h (Quot.mk r a) ≡ f a`). -/
theorem Models.extend_quot {M : VModel V} {env env' : VEnv}
    (ho : env.Ordered) (hm : M.Models env) (heqS : M.EqStandard env)
    (hadd : env.addQuot = some env') :
    ∃ M' : VModel V, M'.Models env' ∧ M'.EqStandard env' ∧
      (∀ u, M'.const ``Quot [u] = quotVal [u]) ∧
      (∀ u, M'.const ``Quot.mk [u] = quotMkVal [u]) ∧
      (∀ c ls, env.contains c → M'.const c ls = M.const c ls) := by
  have hadd' :
      ((env.addConst ``Quot quotConst).bind fun e1 =>
        (e1.addConst ``Quot.mk quotMkConst).bind fun e2 =>
          (e2.addConst ``Quot.lift quotLiftConst).bind fun e3 =>
            (e3.addConst ``Quot.ind quotIndConst).bind fun e4 =>
              some (e4.addDefEq quotDefEq)) = some env' := hadd
  cases h1 : env.addConst ``Quot quotConst with
  | none => rw [h1] at hadd'; cases hadd'
  | some e1 =>
    rw [h1, Option.bind_some] at hadd'
    cases h2 : e1.addConst ``Quot.mk quotMkConst with
    | none => rw [h2] at hadd'; cases hadd'
    | some e2 =>
      rw [h2, Option.bind_some] at hadd'
      cases h3 : e2.addConst ``Quot.lift quotLiftConst with
      | none => rw [h3] at hadd'; cases hadd'
      | some e3 =>
        rw [h3, Option.bind_some] at hadd'
        cases h4 : e3.addConst ``Quot.ind quotIndConst with
        | none => rw [h4] at hadd'; cases hadd'
        | some e4 =>
          rw [h4, Option.bind_some] at hadd'
          injection hadd' with hadd
          have hf1 := addConst_fresh h1
          have hf2 := addConst_fresh h2
          have hf3 := addConst_fresh h3
          have hf4 := addConst_fresh h4
          -- Build M1..M4 updating one fresh constant at a time
          let M1 := M.update ``Quot quotVal
          let M2 := M1.update ``Quot.mk quotMkVal
          let M3 := M2.update ``Quot.lift quotLiftVal
          let M4 := M3.update ``Quot.ind quotIndVal
          have hq_ne_eq : (``Quot : Lean.Name) ≠ ``Eq := by simp
          have hmk_ne_eq : (``Quot.mk : Lean.Name) ≠ ``Eq := by simp
          have hl_ne_eq : (``Quot.lift : Lean.Name) ≠ ``Eq := by simp
          have hi_ne_eq : (``Quot.ind : Lean.Name) ≠ ``Eq := by simp
          have hmk_ne_q : (``Quot.mk : Lean.Name) ≠ ``Quot := by simp
          have hl_ne_q : (``Quot.lift : Lean.Name) ≠ ``Quot := by simp
          have hl_ne_mk : (``Quot.lift : Lean.Name) ≠ ``Quot.mk := by simp
          have hi_ne_q : (``Quot.ind : Lean.Name) ≠ ``Quot := by simp
          have hi_ne_mk : (``Quot.ind : Lean.Name) ≠ ``Quot.mk := by simp
          have hi_ne_l : (``Quot.ind : Lean.Name) ≠ ``Quot.lift := by simp
          have hM4_old : ∀ c ls, env.contains c → M4.const c ls = M.const c ls := by
            intro c ls ⟨a, ha⟩
            have hne1 : c ≠ ``Quot := fun h => by subst h; rw [hf1] at ha; cases ha
            have ha1 : e1.constants c = some a := by rwa [addConst_ne h1 hne1]
            have hne2 : c ≠ ``Quot.mk := fun h => by subst h; rw [hf2] at ha1; cases ha1
            have ha2 : e2.constants c = some a := by rwa [addConst_ne h2 hne2]
            have hne3 : c ≠ ``Quot.lift := fun h => by subst h; rw [hf3] at ha2; cases ha2
            have ha3 : e3.constants c = some a := by rwa [addConst_ne h3 hne3]
            have hne4 : c ≠ ``Quot.ind := fun h => by subst h; rw [hf4] at ha3; cases ha3
            simp [M4, M3, M2, M1, hne1, hne2, hne3, hne4]
          have hM4_eq : ∀ u, M4.const ``Eq [u] = eqVal [u] := fun u =>
            (hM4_old ``Eq [u] ⟨_, heqS.1⟩).trans (heqS.2 u)
          have hM4_q : ∀ u, M4.const ``Quot [u] = quotVal [u] := fun u => by
            simp [M4, M3, M2, M1, hi_ne_q.symm, hl_ne_q.symm, hmk_ne_q.symm]
          have hM4_mk : ∀ u, M4.const ``Quot.mk [u] = quotMkVal [u] := fun u => by
            simp [M4, M3, M2, M1, hi_ne_mk.symm, hl_ne_mk.symm]
          have hM4_l : ∀ u v, M4.const ``Quot.lift [u, v] = quotLiftVal [u, v] := fun u v => by
            simp [M4, M3, M2, M1, hi_ne_l.symm]
          have hM4_i : ∀ u, M4.const ``Quot.ind [u] = quotIndVal [u] := fun u => by
            simp [M4]
          have app2_quot : ∀ {u : Nat} {α r : V}, α ∈ˢ (univ u : V) →
              r ∈ˢ piV α (fun _ => piV α (fun _ => (univ 0 : V))) →
              app (app (quotVal [u]) α) r = quotSet u α r := fun hα hr => by
            unfold quotVal; rw [app_lamV hα, app_lamV hr]
          have app3_qmk : ∀ {u : Nat} {α r a : V}, α ∈ˢ (univ u : V) →
              r ∈ˢ piV α (fun _ => piV α (fun _ => (univ 0 : V))) → a ∈ˢ α →
              app (app (app (quotMkVal [u]) α) r) a = quotClass u α r a := fun hα hr ha => by
            unfold quotMkVal; rw [app_lamV hα, app_lamV hr, app_lamV ha]
          have hcc := Ordered.constClosed ho
          have hsub_env : env' = e4.addDefEq quotDefEq := hadd.symm
          subst hsub_env
          refine ⟨M4, ⟨?_, ?_⟩, ⟨?_, hM4_eq⟩, hM4_q, hM4_mk, hM4_old⟩
          · -- const_mem
            intro c ci hci ns hlen
            change e4.constants c = some ci at hci
            by_cases hc4 : c = ``Quot.ind
            · subst hc4
              rw [addConst_self h4] at hci; cases hci
              rcases ns with _ | ⟨u, _ | _⟩ <;> simp [quotIndConst] at hlen ⊢
              rw [hM4_i u]; unfold quotIndVal
              change (pt : V) ∈ˢ piV (univ u) (fun α =>
                piV (piV α (fun _ => piV α (fun _ => univ 0))) (fun r =>
                  piV (piV (app (app (M4.const ``Quot [u]) α) r) (fun _ => univ 0)) (fun β =>
                    piV (piV α (fun a => app β (app (app (app (M4.const ``Quot.mk [u]) α) r) a))) (fun _ =>
                      piV (app (app (M4.const ``Quot [u]) α) r) (fun q => app β q)))))
              rw [hM4_q u, hM4_mk u]
              have hfib0 : ∀ α, α ∈ˢ (univ u : V) →
                  ∀ r, r ∈ˢ piV α (fun _ => piV α (fun _ => (univ 0 : V))) →
                  ∀ β, β ∈ˢ piV (app (app (quotVal [u]) α) r) (fun _ => (univ 0 : V)) →
                  ∀ q, q ∈ˢ app (app (quotVal [u]) α) r → app β q ∈ˢ (univZero : V) := fun α _ r _ β hβ q hq => by
                rw [← univ_zero]; exact app_mem_piV hβ hq
              have hstep : ∀ α, α ∈ˢ (univ u : V) →
                  ∀ r, r ∈ˢ piV α (fun _ => piV α (fun _ => (univ 0 : V))) →
                  ∀ β, β ∈ˢ piV (app (app (quotVal [u]) α) r) (fun _ => (univ 0 : V)) →
                  ∀ h, h ∈ˢ piV α (fun a => app β (app (app (app (quotMkVal [u]) α) r) a)) →
                  (pt : V) ∈ˢ piV (app (app (quotVal [u]) α) r) (fun q => app β q) := by
                intro α hα r hr β hβ h hh
                rw [piV_eq_zero (fun q hq => hfib0 α hα r hr β hβ q hq)]
                refine pt_mem_piR_zero fun q hq => ?_
                rw [app2_quot hα hr] at hq
                obtain ⟨a, ha, rfl⟩ := quotClass_surj hq
                refine ⟨app h a, ?_⟩
                have := app_mem_piV hh ha
                rwa [app3_qmk hα hr ha] at this
              rw [piV_eq_zero]
              · refine pt_mem_piR_zero fun α hα => ⟨pt, ?_⟩
                rw [piV_eq_zero]
                · refine pt_mem_piR_zero fun r hr => ⟨pt, ?_⟩
                  rw [piV_eq_zero]
                  · refine pt_mem_piR_zero fun β hβ => ⟨pt, ?_⟩
                    rw [piV_eq_zero]
                    · exact pt_mem_piR_zero fun h hh => ⟨pt, hstep α hα r hr β hβ h hh⟩
                    · intro _ _; rw [piV_eq_zero (fun q hq => hfib0 α hα r hr β hβ q hq), piR_zero]
                      exact truthVal_mem_univZero _
                  · intro β hβ; rw [piV_eq_zero, piR_zero]
                    · exact truthVal_mem_univZero _
                    · intro _ _; rw [piV_eq_zero (fun q hq => hfib0 α hα r hr β hβ q hq), piR_zero]
                      exact truthVal_mem_univZero _
                · intro r hr; rw [piV_eq_zero, piR_zero]
                  · exact truthVal_mem_univZero _
                  · intro β hβ; rw [piV_eq_zero, piR_zero]
                    · exact truthVal_mem_univZero _
                    · intro _ _; rw [piV_eq_zero (fun q hq => hfib0 α hα r hr β hβ q hq), piR_zero]
                      exact truthVal_mem_univZero _
              · intro α hα; rw [piV_eq_zero, piR_zero]
                · exact truthVal_mem_univZero _
                · intro r hr; rw [piV_eq_zero, piR_zero]
                  · exact truthVal_mem_univZero _
                  · intro β hβ; rw [piV_eq_zero, piR_zero]
                    · exact truthVal_mem_univZero _
                    · intro _ _; rw [piV_eq_zero (fun q hq => hfib0 α hα r hr β hβ q hq), piR_zero]
                      exact truthVal_mem_univZero _
            rw [addConst_ne h4 hc4] at hci
            by_cases hc3 : c = ``Quot.lift
            · subst hc3
              rw [addConst_self h3] at hci; cases hci
              rcases ns with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp [quotLiftConst] at hlen ⊢
              rw [hM4_l u v]
              change quotLiftVal [u, v] ∈ˢ piV (univ u) (fun α =>
                piV (piV α (fun _ => piV α (fun _ => univ 0))) (fun r =>
                  piV (univ v) (fun β =>
                    piV (piV α (fun _ => β)) (fun f =>
                      piV (piV α (fun a => piV α (fun b =>
                        piV (app (app r a) b) (fun _ =>
                          app (app (app (M4.const ``Eq [v]) β) (app f a)) (app f b))))) (fun _ =>
                        piV (app (app (M4.const ``Quot [u]) α) r) (fun _ => β))))))
              rw [hM4_q u, hM4_eq v]
              unfold quotLiftVal
              have hinvM_of : ∀ {α r β f : V}, α ∈ˢ (univ u : V) → β ∈ˢ (univ v : V) →
                  f ∈ˢ piV α (fun _ => β) →
                  piV α (fun a => piV α (fun b =>
                    piV (app (app r a) b) (fun _ =>
                      app (app (app (eqVal [v]) β) (app f a)) (app f b)))) ∈ˢ (univ 0 : V) := by
                intro α r β f hα hβ hf
                have h0 : ∀ a, a ∈ˢ α → ∀ b, b ∈ˢ α →
                    piV (app (app r a) b) (fun _ =>
                      app (app (app (eqVal [v]) β) (app f a)) (app f b)) ∈ˢ (univ 0 : V) :=
                  fun a ha b hb => by
                    rw [univ_zero, piV_eq_zero, piR_zero]
                    · exact truthVal_mem_univZero _
                    · intro _ _; rw [app3_eqVal hβ (app_mem_piV hf ha) (app_mem_piV hf hb)]
                      exact eqv_mem_univZero _ _
                have h1 : ∀ a, a ∈ˢ α → piV α (fun b =>
                    piV (app (app r a) b) (fun _ =>
                      app (app (app (eqVal [v]) β) (app f a)) (app f b))) ∈ˢ (univ 0 : V) :=
                  fun a ha => by
                    have hp := piV_mem_univ hα (h0 a ha)
                    rwa [ite_eq_left rfl] at hp
                have h2 := piV_mem_univ hα h1
                rwa [ite_eq_left rfl] at h2
              refine lamV_mem (fun α hα => ?_) (fun α hα => ?_)
              · refine lamV_mem (fun r hr => ?_) (fun r hr => ?_)
                · refine lamV_mem (fun β hβ => ?_) (fun β hβ => ?_)
                  · refine lamV_mem (fun f hf => ?_) (fun f hf => ?_)
                    · have hdom_eq :
                          piV α (fun a => piV α (fun b => piV (app (app r a) b) (fun _ => eqv (app f a) (app f b)))) =
                          piV α (fun a => piV α (fun b => piV (app (app r a) b) (fun _ =>
                            app (app (app (eqVal [v]) β) (app f a)) (app f b)))) :=
                        piV_congr fun a ha => piV_congr fun b hb => piV_congr fun _ _ =>
                          (app3_eqVal hβ (app_mem_piV hf ha) (app_mem_piV hf hb)).symm
                      rw [hdom_eq]
                      refine lamV_mem (fun _ _ => ?_) (fun _ _ => ?_)
                      · rw [app2_quot hα hr]
                        exact lamV_mem (fun q hq => app_mem_piV hf (qrep_spec hq).1)
                          (fun _ _ => IsTy_of_mem_univ hβ)
                      · rw [app2_quot hα hr]
                        exact isTy_piV_of_univ (quotSet_mem_univ hα) (fun _ _ => hβ)
                    · rw [app2_quot hα hr]
                      exact isTy_piV_of_univ (hinvM_of hα hβ hf)
                        (fun _ _ => piV_mem_univ (quotSet_mem_univ hα) (fun _ _ => hβ))
                  · rw [app2_quot hα hr]
                    exact isTy_piV_of_univ (piV_mem_univ hα (fun _ _ => hβ))
                      (fun f hf => piV_mem_univ (hinvM_of hα hβ hf)
                        (fun _ _ => piV_mem_univ (quotSet_mem_univ hα) (fun _ _ => hβ)))
                · rw [app2_quot hα hr]
                  exact isTy_piV_of_univ (univ_mem_univ v) (fun β hβ =>
                    piV_mem_univ (piV_mem_univ hα (fun _ _ => hβ)) (fun f hf =>
                      piV_mem_univ (hinvM_of hα hβ hf)
                        (fun _ _ => piV_mem_univ (quotSet_mem_univ hα) (fun _ _ => hβ))))
              · exact isTy_piV_of_univ (relSpace_mem_univ hα) (fun r hr => by
                  rw [app2_quot hα hr]
                  exact piV_mem_univ (univ_mem_univ v) (fun β hβ =>
                    piV_mem_univ (piV_mem_univ hα (fun _ _ => hβ)) (fun f hf =>
                      piV_mem_univ (hinvM_of hα hβ hf)
                        (fun _ _ => piV_mem_univ (quotSet_mem_univ hα) (fun _ _ => hβ)))))
            rw [addConst_ne h3 hc3] at hci
            by_cases hc2 : c = ``Quot.mk
            · subst hc2
              rw [addConst_self h2] at hci; cases hci
              rcases ns with _ | ⟨u, _ | _⟩ <;> simp [quotMkConst] at hlen ⊢
              rw [hM4_mk u]
              change quotMkVal [u] ∈ˢ piV (univ u) (fun α =>
                piV (piV α (fun _ => piV α (fun _ => univ 0))) (fun r =>
                  piV α (fun _ => app (app (M4.const ``Quot [u]) α) r)))
              rw [hM4_q u]; unfold quotMkVal
              refine lamV_mem (fun α hα => ?_) (fun α hα => ?_)
              · refine lamV_mem (fun r hr => ?_) (fun r hr => ?_)
                · rw [app2_quot hα hr]
                  exact lamV_mem (fun a ha => quotClass_mem ha)
                    (fun _ _ => IsTy_of_mem_univ (quotSet_mem_univ hα))
                · rw [app2_quot hα hr]
                  exact isTy_piV_of_univ hα (fun _ _ => quotSet_mem_univ hα)
              · exact isTy_piV_of_univ (relSpace_mem_univ hα) (fun r hr => by
                  rw [app2_quot hα hr]
                  exact piV_mem_univ hα (fun _ _ => quotSet_mem_univ hα))
            rw [addConst_ne h2 hc2] at hci
            by_cases hc1 : c = ``Quot
            · subst hc1
              rw [addConst_self h1] at hci; cases hci
              rcases ns with _ | ⟨u, _ | _⟩ <;> simp [quotConst] at hlen ⊢
              rw [hM4_q u]
              change quotVal [u] ∈ˢ piV (univ u) (fun α =>
                piV (piV α (fun _ => piV α (fun _ => univ 0))) (fun _ => univ u))
              unfold quotVal
              exact lamV_mem
                (fun α hα => lamV_mem (fun _ _ => quotSet_mem_univ hα) (fun _ _ => IsTy_univ u))
                (fun α hα => isTy_piV_of_univ (relSpace_mem_univ hα) (fun _ _ => univ_mem_univ u))
            rw [addConst_ne h1 hc1] at hci
            rw [hM4_old c ns ⟨ci, hci⟩]
            rw [eval_congr_const (allConsts_mono (fun d hd ls => hM4_old d ls hd) (hcc.const_closed hci))]
            exact hm.const_mem hci ns hlen
          · -- defeq_eq
            intro df hdf ns hlen
            rcases hdf with rfl | hdf'
            · rcases ns with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp [quotDefEq] at hlen ⊢
              change
                lamV (univ u) (fun α =>
                  lamV (piV α fun _ => piV α fun _ => univ 0) (fun r =>
                    lamV (univ v) (fun β =>
                      lamV (piV α fun _ => β) (fun f =>
                        lamV (piV α fun a => piV α fun b =>
                          piV (app (app r a) b) fun _ =>
                            app (app (app (M4.const ``Eq [v]) β) (app f a)) (app f b)) (fun c =>
                          lamV α (fun a =>
                            app (app (app (app (app (app (M4.const ``Quot.lift [u, v]) α) r) β) f) c)
                              (app (app (app (M4.const ``Quot.mk [u]) α) r) a))))))) =
                lamV (univ u) (fun α =>
                  lamV (piV α fun _ => piV α fun _ => univ 0) (fun r =>
                    lamV (univ v) (fun β =>
                      lamV (piV α fun _ => β) (fun f =>
                        lamV (piV α fun a => piV α fun b =>
                          piV (app (app r a) b) fun _ =>
                            app (app (app (M4.const ``Eq [v]) β) (app f a)) (app f b)) (fun _ =>
                          lamV α (fun a => app f a))))))
              rw [hM4_l u v, hM4_mk u, hM4_eq v]
              refine lamV_congr fun α hα => lamV_congr fun r hr => lamV_congr fun β hβ =>
                lamV_congr fun f hf => lamV_congr fun c hc => lamV_congr fun a ha => ?_
              have hc' : c ∈ˢ piV α (fun a' => piV α (fun b' =>
                  piV (app (app r a') b') (fun _ => eqv (app f a') (app f b')))) := by
                rwa [piV_congr fun a' ha' => piV_congr fun b' hb' => piV_congr fun _ _ =>
                  app3_eqVal hβ (app_mem_piV hf ha') (app_mem_piV hf hb')] at hc
              unfold quotLiftVal
              rw [app_lamV hα, app_lamV hr, app_lamV hβ, app_lamV hf, app_lamV hc',
                  app3_qmk hα hr ha, app_lamV (quotClass_mem ha)]
              have hspec := qrep_spec (u := u) (A := α) (R := r) (quotClass_mem ha)
              refine app_eq_of_quotClass_eq hα hspec.1 ha ?_ hspec.2.symm
              intro a' b' ha' hb' ⟨w, hw⟩
              have hc1 := app_mem_piV hc' ha'
              have hc2 := app_mem_piV hc1 hb'
              have hc3 := app_mem_piV hc2 hw
              exact eq_of_mem_eqv hc3
            · have hdf0 : env.defeqs df := by
                -- addConst never alters defeqs
                have step : ∀ {ea eb : VEnv} {n : Lean.Name} {ci : VConstant},
                    ea.addConst n ci = some eb → eb.defeqs = ea.defeqs := by
                  intro ea eb n ci h
                  unfold VEnv.addConst at h
                  cases h' : ea.constants n with
                  | some _ => rw [h'] at h; cases h
                  | none => rw [h'] at h; cases h; rfl
                rw [step h4, step h3, step h2, step h1] at hdf'; exact hdf'
              obtain ⟨hd1, hd2, _⟩ := hcc.defeq_closed hdf0
              rw [eval_congr_const (allConsts_mono (fun d hd ls => hM4_old d ls hd) hd1),
                  eval_congr_const (allConsts_mono (fun d hd ls => hM4_old d ls hd) hd2)]
              exact hm.defeq_eq hdf0 ns hlen
          · -- Eq still present in e4
            change e4.constants ``Eq = some eqConst
            rw [addConst_ne h4 hi_ne_eq.symm, addConst_ne h3 hl_ne_eq.symm,
                addConst_ne h2 hmk_ne_eq.symm, addConst_ne h1 hq_ne_eq.symm]
            exact heqS.1

/-- Model extension installing `Eq` with standard interpretation `eqVal`. -/
theorem Models.extend_eq {M : VModel V} {env env' : VEnv}
    (ho : env.Ordered) (hm : M.Models env)
    (hadd : env.addConst ``Eq eqConst = some env') :
    ∃ M' : VModel V, M'.Models env' ∧ M'.EqStandard env' ∧
      ∀ c ls, env.contains c → M'.const c ls = M.const c ls := by
  have hcl : AllConsts env.contains eqConst.type := by
    simp [eqConst, AllConsts]
  have hf := addConst_fresh hadd
  refine ⟨M.update ``Eq eqVal, ?_, ⟨addConst_self hadd, fun u => update_self M ``Eq eqVal [u]⟩, ?_⟩
  · refine hm.update_fresh ho hadd eqVal (fun ns hlen => ?_) hcl
    rcases ns with _ | ⟨u, _ | _⟩
    · simp [eqConst] at hlen
    · have hcongr : M.eval [u] [] eqConst.type = (VModel.empty (V := V)).eval [u] [] eqConst.type :=
        eval_congr_const (by simp [eqConst, AllConsts]) []
      rw [hcongr]
      exact eqVal_mem u
    · simp [eqConst] at hlen
  · intro c ls ⟨a, ha⟩
    apply update_ne
    intro heq; subst heq; rw [hf] at ha; cases ha

/-- `propext` with Lean's exact universe level `Eq.{1} (Sort 0) a b`:
`∀ (a b : Prop), (a → b) → (b → a) → Eq.{1} Prop a b`. -/
def propextConst : VConstant where
  uvars := 0
  type :=
    .forallE (.sort .zero) <|
      .forallE (.sort .zero) <|
        .forallE (.forallE (.bvar 1) (.bvar 1)) <|
          .forallE (.forallE (.bvar 1) (.bvar 3)) <|
            .app (.app (.app (.const ``Eq [.succ .zero]) (.sort .zero)) (.bvar 3)) (.bvar 2)

/-- `propext` is validated by `pt` in `ConLeche.SetModel` (propositional extensionality
follows from `SetTheory.ext` and `univZero = P({pt})`). -/
theorem Models.extend_propext {M : VModel V} {env env' : VEnv}
    (ho : env.Ordered) (hm : M.Models env) (heqS : M.EqStandard env)
    (name : Lean.Name) (hadd : env.addConst name propextConst = some env') :
    ∃ M' : VModel V, M'.Models env' ∧ M'.EqStandard env' ∧
      ∀ c ls, env.contains c → M'.const c ls = M.const c ls := by
  have hf := addConst_fresh hadd
  have hne_eq : name ≠ ``Eq := fun h => by subst h; rw [heqS.1] at hf; cases hf
  refine ⟨M.update name (fun _ => pt), hm.update_fresh ho hadd _ ?_ ?_,
    ⟨by rw [addConst_ne hadd hne_eq.symm]; exact heqS.1,
     fun u => by rw [update_ne M hne_eq.symm]; exact heqS.2 u⟩, ?_⟩
  · intro ns hlen
    rcases ns with _ | _ <;> simp [propextConst] at hlen ⊢
    change (pt : V) ∈ˢ piV (univ 0) (fun a =>
      piV (univ 0) (fun b =>
        piV (piV a fun _ => b) (fun _ =>
          piV (piV b fun _ => a) (fun _ =>
            app (app (app (M.const ``Eq [1]) (univ 0)) a) b))))
    rw [heqS.2 1]
    have heq_ab : ∀ a b, a ∈ˢ (univ 0 : V) → b ∈ˢ (univ 0 : V) →
        app (app (app (eqVal [1]) (univ 0)) a) b = eqv a b := fun a b ha hb =>
      app3_eqVal (univ_mem_univ 0) ha hb
    have hinner : ∀ a, a ∈ˢ (univ 0 : V) → ∀ b, b ∈ˢ (univ 0 : V) →
        ∀ hab : V, hab ∈ˢ piV a (fun _ => b) →
        ∀ hba : V, hba ∈ˢ piV b (fun _ => a) →
        app (app (app (eqVal [1]) (univ 0)) a) b ∈ˢ (univZero : V) := fun a ha b hb _ _ _ _ => by
      rw [heq_ab a b ha hb]; exact eqv_mem_univZero a b
    rw [piV_eq_zero]
    · refine pt_mem_piR_zero fun a ha => ⟨pt, ?_⟩
      rw [piV_eq_zero]
      · refine pt_mem_piR_zero fun b hb => ⟨pt, ?_⟩
        rw [piV_eq_zero]
        · refine pt_mem_piR_zero fun hab hhab => ⟨pt, ?_⟩
          rw [piV_eq_zero (fun hba hhba => hinner a ha b hb hab hhab hba hhba)]
          refine pt_mem_piR_zero fun hba hhba => ⟨pt, ?_⟩
          rw [heq_ab a b ha hb]
          have hab_eq : a = b := SetTheory.ext fun z => by
            rw [univ_zero] at ha hb
            constructor
            · intro hza
              have hzpt : z = pt := eq_pt_of_mem_univZero ha hza
              subst hzpt
              have hy := app_mem_piV hhab hza
              rwa [eq_pt_of_mem_univZero hb hy] at hy
            · intro hzb
              have hzpt : z = pt := eq_pt_of_mem_univZero hb hzb
              subst hzpt
              have hy := app_mem_piV hhba hzb
              rwa [eq_pt_of_mem_univZero ha hy] at hy
          rw [hab_eq]; exact pt_mem_eqv_self b
        · intro hab hhab
          rw [piV_eq_zero (fun hba hhba => hinner a ha b hb hab hhab hba hhba), piR_zero]
          exact truthVal_mem_univZero _
      · intro b hb
        rw [piV_eq_zero, piR_zero]
        · exact truthVal_mem_univZero _
        · intro hab hhab
          rw [piV_eq_zero (fun hba hhba => hinner a ha b hb hab hhab hba hhba), piR_zero]
          exact truthVal_mem_univZero _
    · intro a ha
      rw [piV_eq_zero, piR_zero]
      · exact truthVal_mem_univZero _
      · intro b hb
        rw [piV_eq_zero, piR_zero]
        · exact truthVal_mem_univZero _
        · intro hab hhab
          rw [piV_eq_zero (fun hba hhba => hinner a ha b hb hab hhab hba hhba), piR_zero]
          exact truthVal_mem_univZero _
  · simp [propextConst, AllConsts]; exact ⟨_, heqS.1⟩
  · intro c ls ⟨a, ha⟩
    apply update_ne; intro heq; subst heq; rw [hf] at ha; cases ha

/-- `Quot.sound` constant schema, extracted verbatim from Lean's `@Quot.sound`. -/
def quotSoundConst : VConstant := vconst(type_of% @Quot.sound)

/-- `Quot.sound` is validated by `pt` in any model with standard `Eq`, `Quot`, and `Quot.mk`. -/
theorem Models.extend_quot_sound {M : VModel V} {env env' : VEnv}
    (ho : env.Ordered) (hm : M.Models env) (heqS : M.EqStandard env)
    (hqC : env.constants ``Quot = some quotConst)
    (hmkC : env.constants ``Quot.mk = some quotMkConst)
    (hqV : ∀ u, M.const ``Quot [u] = quotVal [u])
    (hmkV : ∀ u, M.const ``Quot.mk [u] = quotMkVal [u])
    (hadd : env.addConst ``Quot.sound quotSoundConst = some env') :
    ∃ M' : VModel V, M'.Models env' ∧ M'.EqStandard env' ∧
      ∀ c ls, env.contains c → M'.const c ls = M.const c ls := by
  have hf := addConst_fresh hadd
  have hne_eq : (``Quot.sound : Lean.Name) ≠ ``Eq := by simp
  refine ⟨M.update ``Quot.sound (fun _ => pt), hm.update_fresh ho hadd _ ?_ ?_,
    ⟨by rw [addConst_ne hadd hne_eq.symm]; exact heqS.1,
     fun u => by rw [update_ne M hne_eq.symm]; exact heqS.2 u⟩, ?_⟩
  · intro ns hlen
    rcases ns with _ | ⟨u, _ | _⟩ <;> simp [quotSoundConst] at hlen ⊢
    change (pt : V) ∈ˢ piV (univ u) (fun α =>
      piV (piV α fun _ => piV α fun _ => univ 0) (fun r =>
        piV α (fun a =>
          piV α (fun b =>
            piV (app (app r a) b) (fun _ =>
              app (app (app (M.const ``Eq [u]) (app (app (M.const ``Quot [u]) α) r))
                (app (app (app (M.const ``Quot.mk [u]) α) r) a))
                (app (app (app (M.const ``Quot.mk [u]) α) r) b))))))
    rw [heqS.2 u, hqV u, hmkV u]
    have hq_eq : ∀ {α r : V}, α ∈ˢ (univ u : V) →
        r ∈ˢ piV α (fun _ => piV α (fun _ => (univ 0 : V))) →
        app (app (quotVal [u]) α) r = quotSet u α r := fun hα hr => by
      unfold quotVal; rw [app_lamV hα, app_lamV hr]
    have hmk_eq : ∀ {α r a : V}, α ∈ˢ (univ u : V) →
        r ∈ˢ piV α (fun _ => piV α (fun _ => (univ 0 : V))) → a ∈ˢ α →
        app (app (app (quotMkVal [u]) α) r) a = quotClass u α r a := fun hα hr ha => by
      unfold quotMkVal; rw [app_lamV hα, app_lamV hr, app_lamV ha]
    have heq_f : ∀ {α r a b : V}, α ∈ˢ (univ u : V) →
        r ∈ˢ piV α (fun _ => piV α (fun _ => (univ 0 : V))) → a ∈ˢ α → b ∈ˢ α →
        app (app (app (eqVal [u]) (app (app (quotVal [u]) α) r))
          (app (app (app (quotMkVal [u]) α) r) a))
          (app (app (app (quotMkVal [u]) α) r) b) =
        eqv (quotClass u α r a) (quotClass u α r b) := fun hα hr ha hb => by
      rw [hq_eq hα hr, hmk_eq hα hr ha, hmk_eq hα hr hb]
      exact app3_eqVal (quotSet_mem_univ hα) (quotClass_mem ha) (quotClass_mem hb)
    have hzero : ∀ {α r a b : V}, α ∈ˢ (univ u : V) →
        r ∈ˢ piV α (fun _ => piV α (fun _ => (univ 0 : V))) → a ∈ˢ α → b ∈ˢ α →
        piV (app (app r a) b) (fun _ =>
          app (app (app (eqVal [u]) (app (app (quotVal [u]) α) r))
            (app (app (app (quotMkVal [u]) α) r) a))
            (app (app (app (quotMkVal [u]) α) r) b)) ∈ˢ (univZero : V) := fun hα hr ha hb => by
      rw [piV_eq_zero, piR_zero]
      · exact truthVal_mem_univZero _
      · intro _ _; rw [heq_f hα hr ha hb]; exact eqv_mem_univZero _ _
    rw [piV_eq_zero]
    · refine pt_mem_piR_zero fun α hα => ⟨pt, ?_⟩
      rw [piV_eq_zero]
      · refine pt_mem_piR_zero fun r hr => ⟨pt, ?_⟩
        rw [piV_eq_zero]
        · refine pt_mem_piR_zero fun a ha => ⟨pt, ?_⟩
          rw [piV_eq_zero]
          · refine pt_mem_piR_zero fun b hb => ⟨pt, ?_⟩
            rw [piV_eq_zero (fun _ _ => by rw [heq_f hα hr ha hb]; exact eqv_mem_univZero _ _)]
            refine pt_mem_piR_zero fun w hw => ⟨pt, ?_⟩
            rw [heq_f hα hr ha hb, quotSound ha hb hw]
            exact pt_mem_eqv_self _
          · intro b hb; exact hzero hα hr ha hb
        · intro a ha; rw [piV_eq_zero (fun b hb => hzero hα hr ha hb), piR_zero]
          exact truthVal_mem_univZero _
      · intro r hr; rw [piV_eq_zero, piR_zero]
        · exact truthVal_mem_univZero _
        · intro a ha; rw [piV_eq_zero (fun b hb => hzero hα hr ha hb), piR_zero]
          exact truthVal_mem_univZero _
    · intro α hα; rw [piV_eq_zero, piR_zero]
      · exact truthVal_mem_univZero _
      · intro r hr; rw [piV_eq_zero, piR_zero]
        · exact truthVal_mem_univZero _
        · intro a ha; rw [piV_eq_zero (fun b hb => hzero hα hr ha hb), piR_zero]
          exact truthVal_mem_univZero _
  · simp [quotSoundConst, AllConsts, VEnv.contains, heqS.1, hqC, hmkC]
  · intro c ls ⟨a, ha⟩
    apply update_ne; intro heq; subst heq; rw [hf] at ha; cases ha

/-- `Classical.choice` parameterized by double-negation inhabitation
`∀ (α : Sort u), ((α → vFalse) → vFalse) → α`, independent of any `Nonempty` inductive. -/
def classicalChoiceConst : VConstant where
  uvars := 1
  type :=
    .forallE (.sort (.param 0)) <|
      .forallE (.forallE (.forallE (.bvar 0) vFalse) vFalse) <|
        .bvar 1

/-- Standard `Classical.choice` interpretation using `ConLeche.SetTheory.schoice`. -/
noncomputable def classicalChoiceVal : List Nat → V
  | [u] =>
    lamV (univ u) fun α =>
      lamV (piV (piV α fun _ => SetTheory.empty) fun _ => SetTheory.empty) fun _ =>
        schoice α
  | _ => SetTheory.empty

/-- `Classical.choice` is validated by `schoice` in `ConLeche.SetModel`. -/
theorem Models.extend_classical_choice {M : VModel V} {env env' : VEnv}
    (ho : env.Ordered) (hm : M.Models env)
    (name : Lean.Name) (hadd : env.addConst name classicalChoiceConst = some env') :
    ∃ M' : VModel V, M'.Models env' ∧
      ∀ c ls, env.contains c → M'.const c ls = M.const c ls := by
  have hf := addConst_fresh hadd
  refine ⟨M.update name classicalChoiceVal, hm.update_fresh ho hadd _ ?_ ?_, ?_⟩
  · intro ns hlen
    rcases ns with _ | ⟨u, _ | _⟩ <;> simp [classicalChoiceConst] at hlen ⊢
    change classicalChoiceVal [u] ∈ˢ piV (univ u) (fun α =>
      piV (piV (piV α fun x => M.eval [u] [x, α] vFalse) fun y => M.eval [u] [y, α] vFalse)
        fun _ => α)
    have hcongr : piV (univ u) (fun α =>
        piV (piV (piV α fun x => M.eval [u] [x, α] vFalse) fun y => M.eval [u] [y, α] vFalse)
          fun _ => α) =
        piV (univ u) (fun α =>
          piV (piV (piV α fun _ => SetTheory.empty) fun _ => SetTheory.empty) fun _ => α) := by
      refine piV_congr fun α _ => ?_
      have hsub1 : piV α (fun x => M.eval [u] [x, α] vFalse) = piV α (fun _ => SetTheory.empty) :=
        piV_congr fun x _ => eval_vFalse M [u] [x, α]
      have hsub2 : piV (piV α fun x => M.eval [u] [x, α] vFalse) (fun y => M.eval [u] [y, α] vFalse) =
          piV (piV α fun _ => SetTheory.empty) (fun _ => SetTheory.empty) := by
        rw [hsub1]
        exact piV_congr fun y _ => eval_vFalse M [u] [y, α]
      rw [hsub2]
    rw [hcongr]
    unfold classicalChoiceVal
    refine lamV_mem (fun α hα => ?_) (fun α hα => ?_)
    · refine lamV_mem (fun _ hnn => ?_) (fun _ _ => IsTy_of_mem_univ hα)
      have hinh : ∃ x, x ∈ˢ α := by
        apply Classical.byContradiction
        intro hne
        have hpt : (pt : V) ∈ˢ piV α (fun _ => SetTheory.empty) := by
          rw [piV_of_empty (fun x hx => hne ⟨x, hx⟩)]
          exact mem_unitSet_iff.mpr rfl
        exact not_mem_empty _ (app_mem_piV hnn hpt)
      obtain ⟨x, hx⟩ := hinh
      exact schoice_mem hx
    · have hem0 : (SetTheory.empty : V) ∈ˢ (univ 0 : V) := empty_mem_univ 0
      have hd0 : piV (piV α fun _ => SetTheory.empty) (fun _ => SetTheory.empty) ∈ˢ (univ 0 : V) := by
        simpa using piV_mem_univ (piV_mem_univ hα (fun _ _ => hem0)) (fun _ _ => hem0)
      exact isTy_piV_of_univ hd0 (fun _ _ => hα)
  · simp [classicalChoiceConst, vFalse, AllConsts]
  · intro c ls ⟨a, ha⟩
    apply update_ne; intro heq; subst heq; rw [hf] at ha; cases ha

/-- Reserved names owned by `Eq` and `Quot` primitive admission (so user definitions/axioms
cannot spoof `Eq`, `Quot`, or `Quot.mk` — matching Lean's kernel reservation check). -/
def NotReserved (n : Lean.Name) : Prop :=
  n ≠ ``Eq ∧ n ≠ ``Quot ∧ n ≠ ``Quot.mk

/-- Safe environment formation (empty, `def`, `opaque`, `example`, `Eq`, `Quot`,
`propext`, `Quot.sound`, `Classical.choice`, and model-extending inductive blocks). -/
inductive SafeVEnv (V : Type u) [SetTheory V] : VEnv → Prop where
  | empty : SafeVEnv V VEnv.empty
  | def_ {env env' : VEnv} {ci : VDefVal} :
      SafeVEnv V env → NotReserved ci.name → ci.WF env →
      env.addConst ci.name ci.toVConstant = some env' →
      SafeVEnv V (env'.addDefEq ci.toDefEq)
  | opaque_ {env env' : VEnv} {ci : VDefVal} :
      SafeVEnv V env → NotReserved ci.name → ci.WF env →
      env.addConst ci.name ci.toVConstant = some env' →
      SafeVEnv V env'
  | example_ {env : VEnv} {ci : VDefVal} :
      SafeVEnv V env → ci.WF env → SafeVEnv V env
  | eq_ {env env' : VEnv} :
      SafeVEnv V env → env.addConst ``Eq eqConst = some env' → SafeVEnv V env'
  | quot_ {env env' : VEnv} :
      SafeVEnv V env → env.QuotReady → env.addQuot = some env' → SafeVEnv V env'
  | propext_ {env env' : VEnv} {name : Lean.Name} :
      SafeVEnv V env → NotReserved name → env.QuotReady → propextConst.WF env →
      env.addConst name propextConst = some env' → SafeVEnv V env'
  | quotSound_ {env env' : VEnv} :
      SafeVEnv V env → env.QuotReady →
      env.constants ``Quot = some quotConst →
      env.constants ``Quot.mk = some quotMkConst →
      quotSoundConst.WF env →
      env.addConst ``Quot.sound quotSoundConst = some env' → SafeVEnv V env'
  | choice_ {env env' : VEnv} {name : Lean.Name} :
      SafeVEnv V env → NotReserved name → classicalChoiceConst.WF env →
      env.addConst name classicalChoiceConst = some env' → SafeVEnv V env'
  | induct_ {env env' : VEnv} {decl : VInductDecl} :
      SafeVEnv V env → decl.WF env → env.addInduct decl = some env' →
      (∀ M : VModel V, M.Models env →
        (env.QuotReady → M.EqStandard env) →
        (env.constants ``Quot = some quotConst → ∀ u, M.const ``Quot [u] = quotVal [u]) →
        (env.constants ``Quot.mk = some quotMkConst → ∀ u, M.const ``Quot.mk [u] = quotMkVal [u]) →
        ∃ M' : VModel V, M'.Models env' ∧
          (env'.QuotReady → M'.EqStandard env') ∧
          (env'.constants ``Quot = some quotConst → ∀ u, M'.const ``Quot [u] = quotVal [u]) ∧
          (env'.constants ``Quot.mk = some quotMkConst → ∀ u, M'.const ``Quot.mk [u] = quotMkVal [u])) →
      SafeVEnv V env'

private theorem preserve_reserved {M M' : VModel V} {env env' : VEnv}
    {name : Lean.Name} {ci : VConstant}
    (hnr : NotReserved name)
    (hadd : env.addConst name ci = some env')
    (hpres : ∀ c ls, env.contains c → M'.const c ls = M.const c ls)
    (heq : env.QuotReady → M.EqStandard env)
    (hq : env.constants ``Quot = some quotConst → ∀ u, M.const ``Quot [u] = quotVal [u])
    (hmk : env.constants ``Quot.mk = some quotMkConst → ∀ u, M.const ``Quot.mk [u] = quotMkVal [u]) :
    (env'.QuotReady → M'.EqStandard env') ∧
    (env'.constants ``Quot = some quotConst → ∀ u, M'.const ``Quot [u] = quotVal [u]) ∧
    (env'.constants ``Quot.mk = some quotMkConst → ∀ u, M'.const ``Quot.mk [u] = quotMkVal [u]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    have hr0 : env.constants ``Eq = some eqConst := by
      simpa [VEnv.QuotReady, addConst_ne hadd hnr.1.symm] using hr
    exact ⟨hr, fun u => (hpres ``Eq [u] ⟨_, hr0⟩).trans ((heq hr0).2 u)⟩
  · intro hqc
    have hq0 : env.constants ``Quot = some quotConst := by
      simpa [addConst_ne hadd hnr.2.1.symm] using hqc
    exact fun u => (hpres ``Quot [u] ⟨_, hq0⟩).trans (hq hq0 u)
  · intro hmkc
    have hmk0 : env.constants ``Quot.mk = some quotMkConst := by
      simpa [addConst_ne hadd hnr.2.2.symm] using hmkc
    exact fun u => (hpres ``Quot.mk [u] ⟨_, hmk0⟩).trans (hmk hmk0 u)

theorem SafeVEnv.ordered_and_model {env : VEnv} (hs : SafeVEnv V env) :
    env.Ordered ∧
    ∃ M : VModel V, M.Models env ∧
      (env.QuotReady → M.EqStandard env) ∧
      (env.constants ``Quot = some quotConst → ∀ u, M.const ``Quot [u] = quotVal [u]) ∧
      (env.constants ``Quot.mk = some quotMkConst → ∀ u, M.const ``Quot.mk [u] = quotMkVal [u]) := by
  induction hs with
  | empty =>
    refine ⟨.empty, VModel.empty, Models.empty, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
  | @def_ env env' ci _ hnr hwf hadd ih =>
    obtain ⟨ho, M, hm, heq, hq, hmk⟩ := ih
    obtain ⟨M', hm', hpres⟩ := hm.extend_def ho hwf hadd
    have ⟨p1, p2, p3⟩ := preserve_reserved hnr hadd hpres heq hq hmk
    have hty : ci.toVConstant.WF env := hwf.isType ho (show OnCtx [] _ from trivial)
    have ho1 : env'.Ordered := .const ho hty hadd
    have hle : env ≤ env' := by
      unfold VEnv.addConst at hadd
      cases h : env.constants ci.name with
      | some _ => rw [h] at hadd; cases hadd
      | none =>
        rw [h] at hadd; cases hadd
        exact ⟨fun {n a} hn => by
          by_cases he : ci.name = n
          · subst he; rw [h] at hn; cases hn
          · simp [he, hn], id⟩
    have ho2 : (env'.addDefEq ci.toDefEq).Ordered := by
      have hds := VEnv.addDefEqs_ordered (cis := [ci]) ho1
        (fun c hc => by cases hc with | head => exact addConst_self hadd | tail _ h => cases h)
        (fun c hc => by cases hc with | head => exact hwf.mono hle | tail _ h => cases h)
      exact hds
    exact ⟨ho2, M', hm', p1, p2, p3⟩
  | opaque_ _ hnr hwf hadd ih =>
    obtain ⟨ho, M, hm, heq, hq, hmk⟩ := ih
    obtain ⟨M', hm', hpres⟩ := hm.extend_opaque ho hwf hadd
    have ⟨p1, p2, p3⟩ := preserve_reserved hnr hadd hpres heq hq hmk
    exact ⟨.const ho (hwf.isType ho (show OnCtx [] _ from trivial)) hadd, M', hm', p1, p2, p3⟩
  | example_ _ _ ih => exact ih
  | @eq_ env0 _ _ hadd ih =>
    obtain ⟨ho, M, hm, _, hq, hmk⟩ := ih
    have hwfEq : eqConst.WF env0 := by
      refine ⟨VLevel.imax (.succ (.param 0)) (VLevel.imax (.param 0) (VLevel.imax (.param 0) (.succ .zero))),
        .forallEDF (.sortDF (l := .param 0) (l' := .param 0) (by decide) (by decide) rfl)
          (.forallEDF (.bvar .zero)
            (.forallEDF (.bvar (.succ .zero))
              (.sortDF (l := .zero) (l' := .zero) (by decide) (by decide) rfl)))⟩
    obtain ⟨M', hm', heq', hpres⟩ := hm.extend_eq ho hadd
    have hnq : (``Quot : Lean.Name) ≠ ``Eq := by simp
    have hnmk : (``Quot.mk : Lean.Name) ≠ ``Eq := by simp
    refine ⟨.const ho hwfEq hadd, M', hm', fun _ => heq', ?_, ?_⟩
    · intro hqc; rw [addConst_ne hadd hnq] at hqc
      exact fun u => (hpres ``Quot [u] ⟨_, hqc⟩).trans (hq hqc u)
    · intro hmkc; rw [addConst_ne hadd hnmk] at hmkc
      exact fun u => (hpres ``Quot.mk [u] ⟨_, hmkc⟩).trans (hmk hmkc u)
  | quot_ _ hqr hadd ih =>
    obtain ⟨ho, M, hm, heq, _, _⟩ := ih
    obtain ⟨M', hm', heq', hq', hmk', _⟩ := hm.extend_quot ho (heq hqr) hadd
    exact ⟨VEnv.addQuot_WF ho hqr hadd, M', hm', fun _ => heq', fun _ => hq', fun _ => hmk'⟩
  | propext_ _ hnr hqr hwf hadd ih =>
    obtain ⟨ho, M, hm, heq, hq, hmk⟩ := ih
    obtain ⟨M', hm', _, hpres⟩ := hm.extend_propext ho (heq hqr) _ hadd
    have ⟨p1, p2, p3⟩ := preserve_reserved hnr hadd hpres heq hq hmk
    exact ⟨.const ho hwf hadd, M', hm', p1, p2, p3⟩
  | quotSound_ _ hqr hqc hmkc hwf hadd ih =>
    obtain ⟨ho, M, hm, heq, hq, hmk⟩ := ih
    obtain ⟨M', hm', _, hpres⟩ := hm.extend_quot_sound ho (heq hqr) hqc hmkc (hq hqc) (hmk hmkc) hadd
    have hnr : NotReserved ``Quot.sound := ⟨by simp, by simp, by simp⟩
    have ⟨p1, p2, p3⟩ := preserve_reserved hnr hadd hpres heq hq hmk
    exact ⟨.const ho hwf hadd, M', hm', p1, p2, p3⟩
  | choice_ _ hnr hwf hadd ih =>
    obtain ⟨ho, M, hm, heq, hq, hmk⟩ := ih
    obtain ⟨M', hm', hpres⟩ := hm.extend_classical_choice ho _ hadd
    have ⟨p1, p2, p3⟩ := preserve_reserved hnr hadd hpres heq hq hmk
    exact ⟨.const ho hwf hadd, M', hm', p1, p2, p3⟩
  | induct_ _ hwf hadd hmod ih =>
    obtain ⟨ho, M, hm, heq, hq, hmk⟩ := ih
    exact ⟨VEnv.addInduct_WF ho hwf hadd, hmod M hm heq hq hmk⟩

/-- **Consistency of safe Lean 4 environments in `ConLeche.SetModel`:**
no `SafeVEnv` proves `∀ (p : Prop), p` at any universe arity `U`. -/
theorem SafeVEnv.consistent {env : VEnv} (hs : SafeVEnv V env) (U : Nat) :
    ¬ ∃ e, env.HasType U [] e vFalse := by
  obtain ⟨ho, M, hm, _, _, _⟩ := hs.ordered_and_model
  exact no_false_of_model ho hm U

/-! ## 6. Positive & Negative Controls -/

/-- **Negative control 1:** unrestricted `Lean4Lean.VEnv.WF` admits `axiom boom : vFalse`
and therefore proves `vFalse`, explaining why consistency must restrict axioms. -/
theorem raw_VEnv_WF_inconsistent_via_axiom :
    ∃ env : VEnv, env.WF ∧ ∃ e, env.HasType 0 [] e vFalse := by
  let ci : VConstVal := { name := `boom, uvars := 0, type := vFalse }
  have hwf : ci.toVConstant.WF VEnv.empty :=
    ⟨VLevel.imax (.succ .zero) .zero,
      .forallEDF (.sortDF (l := .zero) (l' := .zero) (show VLevel.WF 0 .zero from trivial)
        (show VLevel.WF 0 .zero from trivial) rfl) (.bvar .zero)⟩
  let env1 : VEnv := { constants := fun n => if `boom = n then some ci.toVConstant else none, defeqs := fun _ => False }
  have hadd : VEnv.empty.addConst `boom ci.toVConstant = some env1 := rfl
  refine ⟨env1, ⟨[.axiom ci], .decl (.axiom hwf hadd) .empty⟩, .const `boom [], ?_⟩
  have h := VEnv.IsDefEq.constDF (env := env1) (uvars := 0) (Γ := []) (c := `boom)
    (ci := ci.toVConstant) (ls := []) (ls' := []) (by simp [env1]) (by simp) (by simp) rfl .nil
  simpa [VEnv.HasType, ci, vFalse, VExpr.instL, VLevel.inst] using h

/-- **Negative control 2:** unrestricted `Lean4Lean.VEnv.WF` admits a cyclic
`mutualDef loop : vFalse := loop` and therefore proves `vFalse`. -/
theorem raw_VEnv_WF_inconsistent_via_mutualDef :
    ∃ env : VEnv, env.WF ∧ ∃ e, env.HasType 0 [] e vFalse := by
  let dv : VDefVal := { name := `loop, uvars := 0, type := vFalse, value := .const `loop [] }
  have hty : dv.toVConstant.WF VEnv.empty :=
    ⟨VLevel.imax (.succ .zero) .zero,
      .forallEDF (.sortDF (l := .zero) (l' := .zero) (show VLevel.WF 0 .zero from trivial)
        (show VLevel.WF 0 .zero from trivial) rfl) (.bvar .zero)⟩
  let env1 : VEnv := { constants := fun n => if `loop = n then some dv.toVConstant else none, defeqs := fun _ => False }
  have hconsts : VEnv.empty.addConsts [dv] = some env1 := rfl
  have hval : dv.WF env1 := by
    have h := VEnv.IsDefEq.constDF (env := env1) (uvars := 0) (Γ := []) (c := `loop)
      (ci := dv.toVConstant) (ls := []) (ls' := []) (by simp [env1]) (by simp) (by simp) rfl .nil
    simpa [VDefVal.WF, VEnv.HasType, dv, vFalse, VExpr.instL, VLevel.inst] using h
  let env2 := env1.addDefEqs [dv]
  have hwf : env2.WF := ⟨[.mutualDef [dv]],
    .decl (.mutualDef (by simp [hty]) hconsts (by simp [hval])) .empty⟩
  refine ⟨env2, hwf, .const `loop [], ?_⟩
  have h := VEnv.IsDefEq.constDF (env := env2) (uvars := 0) (Γ := []) (c := `loop)
    (ci := dv.toVConstant) (ls := []) (ls' := []) (by simp [env2, env1, VEnv.addDefEqs, VEnv.addDefEq])
    (by simp) (by simp) rfl .nil
  simpa [VEnv.HasType, dv, vFalse, VExpr.instL, VLevel.inst] using h

/-- **Positive control:** the empty environment proves no `False`, separates `Sort 0` from `Sort 1`,
and separates `Sort 0` from `∀ p : Sort 0, p`. -/
theorem positive_control_empty_consistent (V : Type u) [SetTheory V] :
    (¬ ∃ e, VEnv.empty.HasType 0 [] e vFalse) ∧
    (¬ VEnv.empty.IsDefEqU 0 [] (.sort .zero) (.sort (.succ .zero))) ∧
    (¬ VEnv.empty.IsDefEqU 0 [] (.sort .zero) vFalse) := by
  refine ⟨no_false_of_model (V := V) .empty Models.empty 0, ?_, ?_⟩
  · intro h
    have heqv := sort_inv_empty (V := V) .empty Models.empty h
    have h01 := VLevel.equiv_def.mp heqv []
    simp [VLevel.eval] at h01
  · exact sort_forallE_inv_empty (V := V) .empty Models.empty

end VModel

end Mettapedia.Languages.Lean.ConLecheModel
