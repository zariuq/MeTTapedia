module

public import Mettapedia.TypeTheory.ParametricJudgment

/-!
# Telescope judgments: dependent hypotheses, variable substitution and cut

A judgment in context `Γ ; Φ ⊢ j` (`Sequent`) has a context of variables `Γ`, a list `Φ` of
hypotheses over `Γ` and a conclusion `j` over `Γ`: hypotheses mention variables. Variables and
the judgments over them are those of `ParametricJudgment` (`Contexts`, `Judgments`).

* **Weakening** (`Weakening`): an inclusion of each context into its extension by a binder,
  natural in the morphisms of contexts.
* **A telescope signature** (`TSignature`) extends a parametric signature: the premise in each
  slot also assumes hypotheses over the variables the slot binds, and moving an instance along a
  morphism moves them along the lifted morphism (`TSignature.assumes_act`). Its derivations are
  those of a judgment signature over judgments in context (`TSignature.signature`). A rule is a
  hypothesis of the context, named by its position (`Var`, well-scoped variables), or an
  instance of a schema; the premise in slot `s` lives in the variables extended by those `s`
  binds, with the hypotheses `s` assumes in front of the context's hypotheses moved along the
  inclusions (`weakenHyps`). The context's hypotheses enter a premise only through the
  inclusions, so the eigenvariable condition is structural rather than a side condition.
* **Renaming of hypotheses** (`TSignature.rename`); weakening, exchange and contraction are
  renamings (`Ren.weakening`, `Ren.exchange`, `Ren.contraction`). The identity does nothing
  (`rename_id`) and renaming twice is renaming along the composite (`rename_rename`); exchanging
  twice and contracting after weakening do nothing (`rename_exchange_exchange`,
  `rename_weakening_contraction`).
* **The variable substitution lemma** (`TSignature.subst`): a morphism `f : Γ → Δ` acts on a
  whole judgment in context, from `Γ ; Φ ⊢ j` to `Δ ; f Φ ⊢ f j`. It is functorial: the identity
  does nothing (`subst_id`) and a composite acts as its two morphisms in turn (`subst_comp`),
  both heterogeneous equalities since the judgments agree only propositionally. Both are
  instances of moving a derivation along a morphism with a map of hypotheses (`ren`, `ren_id`,
  `ren_ren`).
* **Cut** (`TSignature.cut`): substituting derivations for hypotheses. Under a slot the
  substituted derivations are moved along the inclusions into the variables the slot binds, by
  variable substitution, and renamed behind the hypotheses it assumes. The monad laws: cut on a
  hypothesis is the substituted derivation (`cut_hyp`), cutting every hypothesis by itself does
  nothing (`cut_id`), and cut is associative (`cut_cut`). A substitution by hypotheses is a
  renaming (`cut_hyp_ren`), and cut commutes with renaming on both sides (`cut_rename`,
  `rename_cut`).
* **The interaction**: variable substitution commutes with renaming of hypotheses
  (`subst_rename`) and with cut (`subst_cut`), the substitution being moved along the morphism
  (`Sub.map`); the general form moves along any morphism with maps of hypotheses (`ren_rename`,
  `rename_ren`, `ren_cut`). Associativity of cut uses `subst_cut` along the inclusions.

Controls (`Controls`), over the terms and substitutions of `ParametricJudgment.Controls`, with
formulas extended by implication:
* Natural deduction for `→` and `∀` (`deduction`). Universal introduction (`allI`) has its
  premise in the variables extended by the eigenvariable, the hypotheses moved along the
  weakening of variable contexts (`weakening`); implication introduction (`impI`) discharges a
  hypothesis. A derivation of `∀x. P(x) → P(x)` (`identityAll`), moved into a larger variable
  context (`subst_identityAll`) and weakened by a hypothesis (`identityAll_weakened`). From
  `P(x₀)`, a derivation of `∀y. P(y) → P(x₀)` (`constAll`), in whose premise the hypothesis is
  `P(x₁)`: cutting into it a derivation of `P(x₀)` from `∀z. P(z)` computes the derivation with
  the instance moved under both binders (`cut_constAll`); substituting `1` for `x₀` computes the
  expected derivation (`subst_constAll`); and the interaction holds on this example
  (`subst_cut_constAll`).
* Negative: the inclusion of a variable context that keeps every index (`keep`) is not natural
  (`keep_not_natural`). In universal introduction alone (`allOnly`) with the hypotheses moved
  along it, the eigenvariable captures the variable of a hypothesis: `P(x₀) ⊢ ∀y. P(y)` is
  derivable (`captured`), its instance under `x₀ ↦ x₁` is not (`captured_not_stable`), and the
  substitution lemma fails. Along the weakening, `P(x₀) ⊢ ∀y. P(y)` is not derivable
  (`not_captured`).

Not covered: hypotheses that themselves bind variables or assume hypotheses (the higher-order
hypotheses of LF), dependency among the variables beyond what `Contexts` provides, and morphisms
of telescope signatures with their adequacy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.TelescopeJudgment

open JudgmentDerivation ParametricJudgment

universe u w

/-! ## Hypotheses by position -/

/-- A hypothesis named by its position in a list: a well-scoped variable. -/
inductive Var {α : Type u} : List α → α → Type u
  | here {L : List α} {a : α} : Var (a :: L) a
  | there {L : List α} {a b : α} : Var L a → Var (b :: L) a

namespace Var

variable {α β γ δ : Type u}

/-- The position, counted from the front. -/
def idx : {L : List α} → {a : α} → Var L a → ℕ
  | _, _, .here => 0
  | _, _, .there x => x.idx + 1

/-- A position in a list is determined by its index, and so is its judgment. -/
theorem eq_of_idx : ∀ {L : List α} {a b : α} (x : Var L a) (y : Var L b), x.idx = y.idx →
    a = b ∧ HEq x y
  | _, _, _, .here, .here, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, .here, .there _, h => by simp [idx] at h
  | _, _, _, .there _, .here, h => by simp [idx] at h
  | _, _, _, .there x, .there y, h => by
      obtain ⟨rfl, same⟩ := eq_of_idx x y (by simpa [idx] using h)
      obtain rfl := eq_of_heq same
      exact ⟨rfl, HEq.rfl⟩

theorem heq_of_idx {L L' : List α} {a b : α} {x : Var L a} {y : Var L' b} (hL : L = L')
    (h : x.idx = y.idx) : HEq x y := by
  subst hL
  exact (eq_of_idx x y h).2

theorem ext {L : List α} {a : α} {x y : Var L a} (h : x.idx = y.idx) : x = y :=
  eq_of_heq (eq_of_idx x y h).2

theorem eq_of_singleton {a b : α} : Var [a] b → b = a
  | .here => rfl
  | .there x => nomatch x

/-- A position moved along equations of its list and of its judgment. -/
def transport {L L' : List α} {a a' : α} (hL : L = L') (ha : a = a') (x : Var L a) : Var L' a' :=
  _root_.cast (congrArg₂ Var hL ha) x

@[simp] theorem idx_transport {L L' : List α} {a a' : α} (hL : L = L') (ha : a = a')
    (x : Var L a) : (transport hL ha x).idx = x.idx := by
  subst hL
  subst ha
  rfl

/-- A map of positions does not see a change of the judgment of its argument. -/
theorem idx_apply_transport {L : List α} {M : List γ} {G : α → γ}
    (φ : ∀ {a}, Var L a → Var M (G a)) {a a' : α} (ha : a = a') (x : Var L a) :
    (φ (transport rfl ha x)).idx = (φ x).idx := by
  subst ha
  rfl

/-- A position of a list is a position of its image. -/
def map (g : α → β) : {L : List α} → {a : α} → Var L a → Var (L.map g) (g a)
  | _, _, .here => .here
  | _, _, .there x => .there (map g x)

@[simp] theorem idx_map (g : α → β) :
    ∀ {L : List α} {a : α} (x : Var L a), (x.map g).idx = x.idx
  | _, _, .here => rfl
  | _, _, .there x => congrArg (· + 1) (idx_map g x)

/-- A position of the front of an appended list. -/
def inl {W : List α} : {As : List α} → {a : α} → Var As a → Var (As ++ W) a
  | _, _, .here => .here
  | _, _, .there x => .there (inl x)

/-- A position of the back of an appended list. -/
def inr {W : List α} : {As : List α} → {a : α} → Var W a → Var (As ++ W) a
  | [], _, x => x
  | _ :: _, _, x => .there (inr x)

@[simp] theorem idx_inl {W : List α} :
    ∀ {As : List α} {a : α} (x : Var As a), (inl (W := W) x).idx = x.idx
  | _, _, .here => rfl
  | _, _, .there x => congrArg (· + 1) (idx_inl x)

@[simp] theorem idx_inr {W : List α} :
    ∀ {As : List α} {a : α} (x : Var W a), (inr (As := As) x).idx = x.idx + As.length
  | [], _, _ => rfl
  | _ :: _, _, x => congrArg (· + 1) (idx_inr x)

/-- Case analysis on a position of an appended list. -/
def appendCases {W : List α} {R : α → Sort w} :
    {As : List α} → (∀ {a}, Var As a → R a) → (∀ {a}, Var W a → R a) →
      ∀ {a}, Var (As ++ W) a → R a
  | [], _, r, _, x => r x
  | _ :: _, l, _, _, .here => l .here
  | _ :: _, l, r, _, .there x => appendCases (fun y => l (.there y)) r x

@[simp] theorem appendCases_inl {W : List α} {R : α → Sort w} :
    ∀ {As : List α} (l : ∀ {a}, Var As a → R a) (r : ∀ {a}, Var W a → R a) {a} (x : Var As a),
      appendCases l r (inl x) = l x
  | _, _, _, _, .here => rfl
  | _, l, r, _, .there x => appendCases_inl (fun y => l (.there y)) r x

@[simp] theorem appendCases_inr {W : List α} {R : α → Sort w} :
    ∀ {As : List α} (l : ∀ {a}, Var As a → R a) (r : ∀ {a}, Var W a → R a) {a} (x : Var W a),
      appendCases (As := As) l r (inr x) = r x
  | [], _, _, _, _ => rfl
  | _ :: _, l, r, _, x => appendCases_inr (fun y => l (.there y)) r x

/-- Induction on a position of an appended list. -/
theorem append_induction {W As : List α} {motive : (a : α) → Var (As ++ W) a → Prop}
    (left : ∀ {a} (x : Var As a), motive a (inl x))
    (right : ∀ {a} (x : Var W a), motive a (inr x)) {a : α} (x : Var (As ++ W) a) :
    motive a x := by
  induction As with
  | nil => exact right x
  | cons b As ih =>
      cases x with
      | here => exact left .here
      | there x =>
          exact ih (motive := fun a y => motive a (.there y)) (fun y => left (.there y))
            (fun y => right y) x

/-- A map of positions moved along maps of the judgments on both sides, naturally. -/
def mapAlong {F : α → γ} {F' : β → δ} (g : α → β) (g' : γ → δ)
    (nat : ∀ a, F' (g a) = g' (F a)) :
    {L : List α} → {L' : List γ} → (∀ {a}, Var L a → Var L' (F a)) →
      ∀ {b}, Var (L.map g) b → Var (L'.map g') (F' b)
  | [], _, _, _, x => nomatch x
  | _ :: _, _, ρ, _, .here => transport rfl (nat _).symm ((ρ .here).map g')
  | _ :: _, _, ρ, _, .there x => mapAlong g g' nat (fun y => ρ (.there y)) x

theorem idx_mapAlong_map {F : α → γ} {F' : β → δ} (g : α → β) (g' : γ → δ)
    (nat : ∀ a, F' (g a) = g' (F a)) :
    ∀ {L : List α} {L' : List γ} (ρ : ∀ {a}, Var L a → Var L' (F a)) {a} (x : Var L a),
      (mapAlong g g' nat ρ (x.map g)).idx = (ρ x).idx
  | _, _, _, _, .here => (idx_transport _ _ _).trans (idx_map _ _)
  | _, _, ρ, _, .there x => idx_mapAlong_map g g' nat (fun y => ρ (.there y)) x

/-- An index function respected by a map is respected by the moved map. -/
theorem idx_mapAlong {F : α → γ} {F' : β → δ} (g : α → β) (g' : γ → δ)
    (nat : ∀ a, F' (g a) = g' (F a)) :
    ∀ {L : List α} {L' : List γ} (ρ : ∀ {a}, Var L a → Var L' (F a)) (φ : ℕ → ℕ),
      (∀ {a} (x : Var L a), (ρ x).idx = φ x.idx) →
      ∀ {b} (y : Var (L.map g) b), (mapAlong g g' nat ρ y).idx = φ y.idx
  | [], _, _, _, _, _, y => nomatch y
  | _ :: _, _, _, _, h, _, .here => (idx_transport _ _ _).trans ((idx_map _ _).trans (h .here))
  | _ :: _, _, ρ, φ, h, _, .there y =>
      idx_mapAlong g g' nat (fun z => ρ (.there z)) (fun k => φ (k + 1)) (fun z => h (.there z)) y

/-- Moved maps compose as the maps do. -/
theorem idx_mapAlong_comp {ε ζ η θ : Type u} {F₁ : α → γ} {F₁' : β → δ} {F₂ : γ → ε}
    {F₂' : δ → ζ} {F₃ : α → η} {F₃' : β → θ} (g : α → β) (g₁ : γ → δ) (g₂ : ε → ζ)
    (g₃ : η → θ) (nat₁ : ∀ a, F₁' (g a) = g₁ (F₁ a)) (nat₂ : ∀ c, F₂' (g₁ c) = g₂ (F₂ c))
    (nat₃ : ∀ a, F₃' (g a) = g₃ (F₃ a)) {L₁ : List γ} {L₂ : List ε} {L₃ : List η}
    (ρ' : ∀ {c}, Var L₁ c → Var L₂ (F₂ c)) :
    ∀ {L : List α} (ρ : ∀ {a}, Var L a → Var L₁ (F₁ a)) (ρ'' : ∀ {a}, Var L a → Var L₃ (F₃ a)),
      (∀ {a} (x : Var L a), (ρ' (ρ x)).idx = (ρ'' x).idx) →
      ∀ {b} (y : Var (L.map g) b),
        (mapAlong g₁ g₂ nat₂ ρ' (mapAlong g g₁ nat₁ ρ y)).idx = (mapAlong g g₃ nat₃ ρ'' y).idx
  | [], _, _, _, _, y => nomatch y
  | _ :: _, ρ, ρ'', h, _, .here => by
      refine (idx_apply_transport (mapAlong g₁ g₂ nat₂ ρ') _ _).trans ?_
      refine (idx_mapAlong_map g₁ g₂ nat₂ ρ' (ρ .here)).trans ((h .here).trans ?_)
      exact ((idx_transport _ _ _).trans (idx_map _ _)).symm
  | _ :: _, ρ, ρ'', h, _, .there y =>
      idx_mapAlong_comp g g₁ g₂ g₃ nat₁ nat₂ nat₃ ρ' (fun z => ρ (.there z))
        (fun z => ρ'' (.there z)) (fun z => h (.there z)) y

end Var

/-- A **renaming** of hypotheses sends each position to one with the same judgment. -/
abbrev Ren {α : Type u} (L L' : List α) : Type u := ∀ {a : α}, Var L a → Var L' a

/-- A renaming moved along a map of judgments. -/
def Ren.map {α β : Type u} (g : α → β) {L L' : List α} (ρ : Ren L L') :
    Ren (L.map g) (L'.map g) :=
  Var.mapAlong (F := fun a => a) (F' := fun b => b) g g (fun _ => rfl) ρ

/-- A renaming lifted under hypotheses assumed in front. -/
def Ren.lift {α : Type u} (As : List α) {L L' : List α} (ρ : Ren L L') :
    Ren (As ++ L) (As ++ L') :=
  Var.appendCases (R := fun a => Var (As ++ L') a) (fun x => Var.inl x) (fun x => Var.inr (ρ x))

/-! ## Contexts with weakening, and judgments in context -/

/-- **Weakening**: each context is included in its extension by a binder, naturally in the
morphisms: lifting a morphism under the binder commutes with the inclusions. -/
structure Weakening (C : Contexts.{u}) where
  wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)
  natural : ∀ {Γ Δ : C.Ctx} (b : C.Binder) (f : C.Hom Γ Δ),
    C.comp (wk Γ b) (C.lift b f) = C.comp f (wk Δ b)

variable {C : Contexts.{u}}

theorem Weakening.act_wk (W : Weakening C) {Jd : Judgments C} {Γ Δ : C.Ctx} (b : C.Binder)
    (f : C.Hom Γ Δ) (j : Jd.J Γ) :
    Jd.act (C.lift b f) (Jd.act (W.wk Γ b) j) = Jd.act (W.wk Δ b) (Jd.act f j) := by
  rw [← Jd.act_comp, W.natural, Jd.act_comp]

/-- **A judgment in context**: variables, hypotheses over them, and a conclusion over them. -/
structure Sequent (Jd : Judgments C) where
  vars : C.Ctx
  hyps : List (Jd.J vars)
  concl : Jd.J vars

/-- Hypotheses moved along the inclusions into an extension by a list of binders. -/
def weakenHyps {Jd : Judgments C} (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) :
    {Γ : C.Ctx} → (bs : List C.Binder) → List (Jd.J Γ) → List (Jd.J (C.extAll Γ bs))
  | _, [], Hs => Hs
  | Γ, b :: bs, Hs => weakenHyps wk bs (Hs.map (Jd.act (wk Γ b)))

/-- A renaming moved into an extension by a list of binders. -/
def Ren.weaken {Jd : Judgments C} (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) :
    {Γ : C.Ctx} → (bs : List C.Binder) → {Hs Hs' : List (Jd.J Γ)} → Ren Hs Hs' →
      Ren (weakenHyps wk bs Hs) (weakenHyps wk bs Hs')
  | _, [], _, _, ρ => ρ
  | Γ, b :: bs, _, _, ρ => Ren.weaken wk bs (Ren.map (Jd.act (wk Γ b)) ρ)

/-- Positions of `Hs` sent to positions of `Hs'`, their judgments moved along `f`. -/
abbrev RenOver {Jd : Judgments C} {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) (Hs : List (Jd.J Γ))
    (Hs' : List (Jd.J Δ)) : Type u :=
  ∀ {j : Jd.J Γ}, Var Hs j → Var Hs' (Jd.act f j)

/-- A map of positions along `f`, moved into an extension by a list of binders. -/
def RenOver.weaken (W : Weakening C) {Jd : Judgments C} :
    {Γ Δ : C.Ctx} → (bs : List C.Binder) → {f : C.Hom Γ Δ} → {Hs : List (Jd.J Γ)} →
      {Hs' : List (Jd.J Δ)} → RenOver f Hs Hs' →
      RenOver (C.liftAll bs f) (weakenHyps W.wk bs Hs) (weakenHyps W.wk bs Hs')
  | _, _, [], _, _, _, ρ => ρ
  | Γ, Δ, b :: bs, f, _, _, ρ =>
      RenOver.weaken W bs (f := C.lift b f)
        (Var.mapAlong (F := Jd.act f) (F' := Jd.act (C.lift b f)) (Jd.act (W.wk Γ b))
          (Jd.act (W.wk Δ b)) (W.act_wk b f) ρ)

/-! ### Indices of moved maps -/

section indices

variable {Jd : Judgments C}

theorem Ren.idx_weaken (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) :
    ∀ {Γ : C.Ctx} (bs : List C.Binder) {Hs Hs' : List (Jd.J Γ)} (ρ : Ren Hs Hs') (φ : ℕ → ℕ),
      (∀ {a} (x : Var Hs a), (ρ x).idx = φ x.idx) →
      ∀ {a} (x : Var (weakenHyps wk bs Hs) a), (Ren.weaken wk bs ρ x).idx = φ x.idx
  | _, [], _, _, _, _, h, _, x => h x
  | Γ, b :: bs, _, _, ρ, φ, h, _, x =>
      Ren.idx_weaken wk bs _ φ
        (Var.idx_mapAlong (F := fun a => a) (F' := fun a => a) (Jd.act (wk Γ b))
          (Jd.act (wk Γ b)) (fun _ => rfl) ρ φ h) x

theorem RenOver.idx_weaken (W : Weakening C) :
    ∀ {Γ Δ : C.Ctx} (bs : List C.Binder) {f : C.Hom Γ Δ} {Hs : List (Jd.J Γ)}
      {Hs' : List (Jd.J Δ)} (ρ : RenOver f Hs Hs') (φ : ℕ → ℕ),
      (∀ {a} (x : Var Hs a), (ρ x).idx = φ x.idx) →
      ∀ {a} (x : Var (weakenHyps W.wk bs Hs) a), (RenOver.weaken W bs ρ x).idx = φ x.idx
  | _, _, [], _, _, _, _, _, h, _, x => h x
  | Γ, Δ, b :: bs, f, _, _, ρ, φ, h, _, x =>
      RenOver.idx_weaken W bs _ φ
        (Var.idx_mapAlong (F := Jd.act f) (F' := Jd.act (C.lift b f)) (Jd.act (W.wk Γ b))
          (Jd.act (W.wk Δ b)) (W.act_wk b f) ρ φ h) x

/-- Weakened renamings compose as the renamings do. -/
theorem Ren.idx_weaken_comp (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) :
    ∀ {Γ : C.Ctx} (bs : List C.Binder) {Hs₁ Hs₂ Hs₃ Hs₄ : List (Jd.J Γ)} (ρ : Ren Hs₁ Hs₂)
      (ρ' : Ren Hs₂ Hs₃) (ρ'' : Ren Hs₁ Hs₄),
      (∀ {a} (x : Var Hs₁ a), (ρ' (ρ x)).idx = (ρ'' x).idx) →
      ∀ {a} (x : Var (weakenHyps wk bs Hs₁) a),
        (Ren.weaken wk bs ρ' (Ren.weaken wk bs ρ x)).idx = (Ren.weaken wk bs ρ'' x).idx
  | _, [], _, _, _, _, _, _, _, h, _, x => h x
  | Γ, b :: bs, _, _, _, _, ρ, ρ', ρ'', h, _, x =>
      Ren.idx_weaken_comp wk bs _ _ _
        (Var.idx_mapAlong_comp (F₁ := fun a => a) (F₁' := fun a => a) (F₂ := fun a => a)
          (F₂' := fun a => a) (F₃ := fun a => a) (F₃' := fun a => a) (Jd.act (wk Γ b))
          (Jd.act (wk Γ b)) (Jd.act (wk Γ b)) (Jd.act (wk Γ b)) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) ρ' ρ ρ'' h) x

theorem RenOver.idx_weaken_ren (W : Weakening C) :
    ∀ {Γ Δ : C.Ctx} (bs : List C.Binder) {f : C.Hom Γ Δ} {Hs₁ Hs₂ : List (Jd.J Γ)}
      {Hs₃ Hs₄ : List (Jd.J Δ)} (ρ : Ren Hs₁ Hs₂) (ρ' : RenOver f Hs₂ Hs₃)
      (ρ'' : RenOver f Hs₁ Hs₄), (∀ {a} (x : Var Hs₁ a), (ρ' (ρ x)).idx = (ρ'' x).idx) →
      ∀ {a} (x : Var (weakenHyps W.wk bs Hs₁) a),
        (RenOver.weaken W bs ρ' (Ren.weaken W.wk bs ρ x)).idx = (RenOver.weaken W bs ρ'' x).idx
  | _, _, [], _, _, _, _, _, _, _, _, h, _, x => h x
  | Γ, Δ, b :: bs, f, _, _, _, _, ρ, ρ', ρ'', h, _, x =>
      RenOver.idx_weaken_ren W bs _ _ _
        (Var.idx_mapAlong_comp (F₁ := fun a => a) (F₁' := fun a => a) (F₂ := Jd.act f)
          (F₂' := Jd.act (C.lift b f)) (F₃ := Jd.act f) (F₃' := Jd.act (C.lift b f))
          (Jd.act (W.wk Γ b)) (Jd.act (W.wk Γ b)) (Jd.act (W.wk Δ b)) (Jd.act (W.wk Δ b))
          (fun _ => rfl) (W.act_wk b f) (W.act_wk b f) ρ' ρ ρ'' h) x

theorem RenOver.idx_ren_weaken (W : Weakening C) :
    ∀ {Γ Δ : C.Ctx} (bs : List C.Binder) {f : C.Hom Γ Δ} {Hs₁ : List (Jd.J Γ)}
      {Hs₂ Hs₃ Hs₄ : List (Jd.J Δ)} (ρ : RenOver f Hs₁ Hs₂) (ρ' : Ren Hs₂ Hs₃)
      (ρ'' : RenOver f Hs₁ Hs₄), (∀ {a} (x : Var Hs₁ a), (ρ' (ρ x)).idx = (ρ'' x).idx) →
      ∀ {a} (x : Var (weakenHyps W.wk bs Hs₁) a),
        (Ren.weaken W.wk bs ρ' (RenOver.weaken W bs ρ x)).idx = (RenOver.weaken W bs ρ'' x).idx
  | _, _, [], _, _, _, _, _, _, _, _, h, _, x => h x
  | Γ, Δ, b :: bs, f, _, _, _, _, ρ, ρ', ρ'', h, _, x =>
      RenOver.idx_ren_weaken W bs _ _ _
        (Var.idx_mapAlong_comp (F₁ := Jd.act f) (F₁' := Jd.act (C.lift b f)) (F₂ := fun a => a)
          (F₂' := fun a => a) (F₃ := Jd.act f) (F₃' := Jd.act (C.lift b f))
          (Jd.act (W.wk Γ b)) (Jd.act (W.wk Δ b)) (Jd.act (W.wk Δ b)) (Jd.act (W.wk Δ b))
          (W.act_wk b f) (fun _ => rfl) (W.act_wk b f) ρ' ρ ρ'' h) x

theorem RenOver.idx_weaken_comp (W : Weakening C) :
    ∀ {Γ Δ Θ : C.Ctx} (bs : List C.Binder) {f : C.Hom Γ Δ} {g : C.Hom Δ Θ} {h : C.Hom Γ Θ}
      {Hs₁ : List (Jd.J Γ)} {Hs₂ : List (Jd.J Δ)} {Hs₃ Hs₄ : List (Jd.J Θ)}
      (ρ : RenOver f Hs₁ Hs₂) (ρ' : RenOver g Hs₂ Hs₃) (ρ'' : RenOver h Hs₁ Hs₄),
      (∀ {a} (x : Var Hs₁ a), (ρ' (ρ x)).idx = (ρ'' x).idx) →
      ∀ {a} (x : Var (weakenHyps W.wk bs Hs₁) a),
        (RenOver.weaken W bs ρ' (RenOver.weaken W bs ρ x)).idx = (RenOver.weaken W bs ρ'' x).idx
  | _, _, _, [], _, _, _, _, _, _, _, _, _, _, hh, _, x => hh x
  | Γ, Δ, Θ, b :: bs, f, g, h, _, _, _, _, ρ, ρ', ρ'', hh, _, x =>
      RenOver.idx_weaken_comp W bs _ _ _
        (Var.idx_mapAlong_comp (F₁ := Jd.act f) (F₁' := Jd.act (C.lift b f)) (F₂ := Jd.act g)
          (F₂' := Jd.act (C.lift b g)) (F₃ := Jd.act h) (F₃' := Jd.act (C.lift b h))
          (Jd.act (W.wk Γ b)) (Jd.act (W.wk Δ b)) (Jd.act (W.wk Θ b)) (Jd.act (W.wk Θ b))
          (W.act_wk b f) (W.act_wk b g) (W.act_wk b h) ρ' ρ ρ'' hh) x

end indices

theorem map_act_comp {Jd : Judgments C} {Γ Δ Θ : C.Ctx} (f : C.Hom Γ Δ) (g : C.Hom Δ Θ)
    (Hs : List (Jd.J Γ)) : (Hs.map (Jd.act f)).map (Jd.act g) = Hs.map (Jd.act (C.comp f g)) := by
  rw [List.map_map]
  exact List.map_congr_left fun j _ => (Jd.act_comp f g j).symm

/-- **A telescope signature**: a parametric signature whose premises also assume hypotheses over
the variables they bind. Moving an instance along a morphism moves those hypotheses along the
lifted morphism. -/
structure TSignature (C : Contexts.{u}) (Jd : Judgments C) extends PSignature C Jd where
  assumes : {o : Op} → {Γ : C.Ctx} → {j : Jd.J Γ} → Inst o j → (s : Slot o) →
    List (Jd.J (C.extAll Γ (binds o s)))
  assumes_act : ∀ {o : Op} {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {j : Jd.J Γ} (i : Inst o j)
    (s : Slot o), assumes (instAct f i) s = (assumes i s).map (Jd.act (C.liftAll (binds o s) f))

namespace TSignature

variable {Jd : Judgments C} (σ : TSignature C Jd)

/-- **The derivations of a telescope signature** are those of a judgment signature over judgments
in context. A rule is a hypothesis of the context, or an instance of a schema; the premise in
slot `s` lives in the variables extended by those the slot binds, and its hypotheses are those
the slot assumes, in front of the context's hypotheses moved along the inclusions. -/
abbrev signature (wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)) : Signature.{u} where
  Judgment := Sequent Jd
  Rule p := Var p.hyps p.concl ⊕ Σ o : σ.Op, σ.Inst o p.concl
  Premise {_} r := match r with
    | .inl _ => PEmpty
    | .inr r => σ.Slot r.1
  hypothesis {p} r s := match r, s with
    | .inl _, e => nomatch e
    | .inr r, s => ⟨C.extAll p.vars (σ.binds r.1 s),
        σ.assumes r.2 s ++ weakenHyps wk (σ.binds r.1 s) p.hyps, σ.premise r.2 s⟩

variable {wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)}

/-- The rule using a hypothesis of the context. -/
def hyp {p : Sequent Jd} (x : Var p.hyps p.concl) : Derivation (σ.signature wk) p :=
  .node (.inl x) (fun e => nomatch e)

/-! ### Renaming of hypotheses -/

/-- **Renaming of hypotheses**; weakening, exchange and contraction are renamings. -/
def rename : {p : Sequent Jd} → Derivation (σ.signature wk) p → {Hs' : List (Jd.J p.vars)} →
    Ren p.hyps Hs' → Derivation (σ.signature wk) ⟨p.vars, Hs', p.concl⟩
  | _, .node (.inl x) _, _, ρ => σ.hyp (ρ x)
  | _, .node (.inr ⟨o, i⟩) premises, _, ρ =>
      .node (.inr ⟨o, i⟩) fun s =>
        rename (premises s) (Ren.lift (σ.assumes i s) (Ren.weaken wk (σ.binds o s) ρ))
termination_by structural _ d => d

/-! ### Moving derivations along morphisms of contexts -/

variable (W : Weakening C)

/-- A map of positions along `f`, lifted under a slot of an instance: the assumed hypotheses go to
those of the moved instance, and the context's hypotheses along the inclusions. -/
def liftRen {o : σ.Op} {Γ Δ : C.Ctx} {c : Jd.J Γ} (f : C.Hom Γ Δ) (i : σ.Inst o c)
    (s : σ.Slot o) {Hs : List (Jd.J Γ)} {Hs' : List (Jd.J Δ)} (ρ : RenOver f Hs Hs') :
    RenOver (C.liftAll (σ.binds o s) f) (σ.assumes i s ++ weakenHyps W.wk (σ.binds o s) Hs)
      (σ.assumes (σ.instAct f i) s ++ weakenHyps W.wk (σ.binds o s) Hs') :=
  Var.appendCases
    (R := fun j => Var (σ.assumes (σ.instAct f i) s ++ weakenHyps W.wk (σ.binds o s) Hs')
      (Jd.act (C.liftAll (σ.binds o s) f) j))
    (fun a => Var.inl (Var.transport (σ.assumes_act f i s).symm rfl
      (Var.map (Jd.act (C.liftAll (σ.binds o s) f)) a)))
    (fun x => Var.inr (RenOver.weaken W (σ.binds o s) ρ x))

/-- **A derivation moved along a morphism of contexts**, its hypotheses sent along a map of
positions. -/
def ren : {p : Sequent Jd} → Derivation (σ.signature W.wk) p → {Δ : C.Ctx} →
    (f : C.Hom p.vars Δ) → {Hs' : List (Jd.J Δ)} → RenOver f p.hyps Hs' →
    Derivation (σ.signature W.wk) ⟨Δ, Hs', Jd.act f p.concl⟩
  | _, .node (.inl x) _, _, _, _, ρ => σ.hyp (ρ x)
  | _, .node (.inr ⟨o, i⟩) premises, Δ, f, Hs', ρ =>
      .node (.inr ⟨o, σ.instAct f i⟩) fun s =>
        _root_.cast (congrArg (fun c => Derivation (σ.signature W.wk)
            ⟨C.extAll Δ (σ.binds o s), σ.assumes (σ.instAct f i) s ++
              weakenHyps W.wk (σ.binds o s) Hs', c⟩) (σ.premise_act f i s).symm)
          (ren (premises s) (C.liftAll (σ.binds o s) f) (σ.liftRen W f i s ρ))
termination_by structural _ d => d

/-! ### Transport and congruence -/

variable {σ}

@[simp] theorem rename_hyp {p : Sequent Jd} (x : Var p.hyps p.concl) {Hs' : List (Jd.J p.vars)}
    (ρ : Ren p.hyps Hs') : σ.rename (σ.hyp (wk := wk) x) ρ = σ.hyp (ρ x) :=
  rfl

@[simp] theorem ren_hyp {p : Sequent Jd} (x : Var p.hyps p.concl) {Δ : C.Ctx}
    (f : C.Hom p.vars Δ) {Hs' : List (Jd.J Δ)} (ρ : RenOver f p.hyps Hs') :
    σ.ren W (σ.hyp x) f ρ = σ.hyp (ρ x) :=
  rfl

theorem node_inl {p : (σ.signature wk).Judgment} (x : Var p.hyps p.concl)
    (premises : (e : (σ.signature wk).Premise (Sum.inl x)) →
      Derivation (σ.signature wk) ((σ.signature wk).hypothesis (Sum.inl x) e)) :
    Derivation.node (Sum.inl x) premises = σ.hyp x :=
  congrArg (Derivation.node _) (funext fun e => nomatch e)

theorem hyp_heq {p p' : Sequent Jd} (same : p = p') {x : Var p.hyps p.concl}
    {x' : Var p'.hyps p'.concl} (pos : HEq x x') :
    HEq (σ.hyp (wk := wk) x) (σ.hyp (wk := wk) x') := by
  subst same
  obtain rfl := eq_of_heq pos
  rfl

theorem rule_heq {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {c c' : Jd.J Γ} (same : c = c') (o : σ.Op)
    {i : σ.Inst o c} {i' : σ.Inst o c'} (inst : HEq i i') :
    HEq (Sum.inr ⟨o, i⟩ : (σ.signature wk).Rule ⟨Γ, Hs, c⟩)
      (Sum.inr ⟨o, i'⟩ : (σ.signature wk).Rule ⟨Γ, Hs, c'⟩) := by
  subst same
  obtain rfl := eq_of_heq inst
  rfl

theorem assumes_eq {o : σ.Op} {Γ : C.Ctx} {c c' : Jd.J Γ} (same : c = c') {i : σ.Inst o c}
    {i' : σ.Inst o c'} (inst : HEq i i') (s : σ.Slot o) : σ.assumes i s = σ.assumes i' s := by
  subst same
  obtain rfl := eq_of_heq inst
  rfl

theorem rename_congr {p : (σ.signature wk).Judgment} (d : Derivation (σ.signature wk) p)
    {Hs' : List (Jd.J p.vars)} {ρ ρ' : Ren p.hyps Hs'} (h : ∀ {a} (x : Var p.hyps a), ρ x = ρ' x) :
    σ.rename d ρ = σ.rename d ρ' := by
  have : (fun {a} (x : Var p.hyps a) => ρ x) = fun {a} (x : Var p.hyps a) => ρ' x := by
    funext a x
    exact h x
  exact congrArg (fun r : Ren p.hyps Hs' => σ.rename d r) this

theorem ren_congr {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p)
    {Δ : C.Ctx}
    (f : C.Hom p.vars Δ) {Hs' : List (Jd.J Δ)} {ρ ρ' : RenOver f p.hyps Hs'}
    (h : ∀ {j} (x : Var p.hyps j), ρ x = ρ' x) : σ.ren W d f ρ = σ.ren W d f ρ' := by
  have : (fun {j} (x : Var p.hyps j) => ρ x) = fun {j} (x : Var p.hyps j) => ρ' x := by
    funext j x
    exact h x
  exact congrArg (fun r : RenOver f p.hyps Hs' => σ.ren W d f r) this

theorem rename_cast {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {c c' : Jd.J Γ} (same : c = c')
    (d : Derivation (σ.signature wk) ⟨Γ, Hs, c⟩) {Hs' : List (Jd.J Γ)} (ρ : Ren Hs Hs') :
    σ.rename (_root_.cast (congrArg (fun c => Derivation (σ.signature wk) ⟨Γ, Hs, c⟩) same) d) ρ =
      _root_.cast (congrArg (fun c => Derivation (σ.signature wk) ⟨Γ, Hs', c⟩) same)
        (σ.rename d ρ) := by
  subst same
  rfl

theorem ren_cast {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {c c' : Jd.J Γ} (same : c = c')
    (d : Derivation (σ.signature W.wk) ⟨Γ, Hs, c⟩) {Δ : C.Ctx} (f : C.Hom Γ Δ)
    {Hs' : List (Jd.J Δ)} (ρ : RenOver f Hs Hs') :
    HEq (σ.ren W (_root_.cast (congrArg (fun c => Derivation (σ.signature W.wk) ⟨Γ, Hs, c⟩) same)
      d) f ρ) (σ.ren W d f ρ) := by
  subst same
  rfl

/-! ### Laws of renaming -/

/-- **Renaming by the identity does nothing.** -/
theorem rename_id {p : (σ.signature wk).Judgment} (d : Derivation (σ.signature wk) p) :
    ∀ (ρ : Ren p.hyps p.hyps), (∀ {a} (x : Var p.hyps a), (ρ x).idx = x.idx) →
      σ.rename d ρ = d := by
  induction d with
  | node r premises ih =>
      rcases r with x | ⟨o, i⟩
      · intro ρ h
        exact (congrArg σ.hyp (Var.ext (h x))).trans (node_inl x premises).symm
      · intro ρ h
        refine congrArg (Derivation.node _) (funext fun s => ih s _ ?_)
        intro a y
        induction y using Var.append_induction with
        | left y => simp [Ren.lift]
        | right y =>
            simp only [Ren.lift, Var.appendCases_inr, Var.idx_inr]
            rw [Ren.idx_weaken wk _ ρ (fun k => k) h y]

/-- **Renaming twice is renaming along the composite.** -/
theorem rename_rename {p : (σ.signature wk).Judgment} (d : Derivation (σ.signature wk) p) :
    ∀ {Hs' Hs'' : List (Jd.J p.vars)} (ρ : Ren p.hyps Hs') (ρ' : Ren Hs' Hs''),
      σ.rename (σ.rename d ρ) ρ' = σ.rename d (fun x => ρ' (ρ x)) := by
  induction d with
  | node r premises ih =>
      rcases r with x | ⟨o, i⟩
      · intros
        rfl
      · intro Hs' Hs'' ρ ρ'
        refine congrArg (Derivation.node _) (funext fun s => ?_)
        refine Eq.trans (ih s _ _) (rename_congr _ ?_)
        intro a y
        induction y using Var.append_induction with
        | left y => simp [Ren.lift]
        | right y =>
            simp only [Ren.lift, Var.appendCases_inr]
            exact congrArg Var.inr (Var.ext (Ren.idx_weaken_comp wk _ ρ ρ' _ (fun _ => rfl) y))

/-- Renaming, then moving along a morphism, is moving along the composite map of positions. -/
theorem ren_rename {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    ∀ {Hs' : List (Jd.J p.vars)} (ρ : Ren p.hyps Hs') {Δ : C.Ctx} (f : C.Hom p.vars Δ)
      {Hs'' : List (Jd.J Δ)} (ρ' : RenOver f Hs' Hs''),
      σ.ren W (σ.rename d ρ) f ρ' = σ.ren W d f (fun x => ρ' (ρ x)) := by
  induction d with
  | node r premises ih =>
      rcases r with x | ⟨o, i⟩
      · intros
        rfl
      · intro Hs' ρ Δ f Hs'' ρ'
        refine congrArg (Derivation.node _) (funext fun s => congrArg _ ?_)
        refine Eq.trans (ih s _ _ _) (ren_congr W _ _ ?_)
        intro a y
        induction y using Var.append_induction with
        | left y => simp [Ren.lift, liftRen]
        | right y =>
            simp only [Ren.lift, liftRen, Var.appendCases_inr]
            exact congrArg Var.inr
              (Var.ext (RenOver.idx_weaken_ren W _ ρ ρ' _ (fun _ => rfl) y))

/-- Moving along a morphism, then renaming, is moving along the composite map of positions. -/
theorem rename_ren {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    ∀ {Δ : C.Ctx} (f : C.Hom p.vars Δ) {Hs' Hs'' : List (Jd.J Δ)} (ρ : RenOver f p.hyps Hs')
      (ρ' : Ren Hs' Hs''), σ.rename (σ.ren W d f ρ) ρ' = σ.ren W d f (fun x => ρ' (ρ x)) := by
  induction d with
  | node r premises ih =>
      rcases r with x | ⟨o, i⟩
      · intros
        rfl
      · intro Δ f Hs' Hs'' ρ ρ'
        refine congrArg (Derivation.node _) (funext fun s => ?_)
        refine Eq.trans (rename_cast (σ.premise_act f i s).symm _ _) (congrArg _ ?_)
        refine Eq.trans (ih s _ _ _) (ren_congr W _ _ ?_)
        intro a y
        induction y using Var.append_induction with
        | left y => simp [Ren.lift, liftRen]
        | right y =>
            simp only [Ren.lift, liftRen, Var.appendCases_inr]
            exact congrArg Var.inr
              (Var.ext (RenOver.idx_ren_weaken W _ ρ ρ' _ (fun _ => rfl) y))

/-- Moving along the identity, with positions kept, does nothing. -/
theorem ren_id {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    ∀ (g : C.Hom p.vars p.vars), g = C.id p.vars → ∀ {Hs' : List (Jd.J p.vars)}, Hs' = p.hyps →
      ∀ (ρ : RenOver g p.hyps Hs'), (∀ {j} (x : Var p.hyps j), (ρ x).idx = x.idx) →
      HEq (σ.ren W d g ρ) d := by
  induction d with
  | @node p r premises ih =>
      obtain ⟨Γ, Hs, c⟩ := p
      rcases r with x | ⟨o, i⟩
      · intro g hg Hs' hs ρ h
        cases hg
        cases hs
        rw [node_inl x premises]
        exact hyp_heq (congrArg (Sequent.mk Γ Hs) (Jd.act_id c)) (Var.heq_of_idx rfl (h x))
      · intro g hg Hs' hs ρ h
        cases hg
        cases hs
        refine PSignature.node_heq (S := σ.signature W.wk)
          (congrArg (Sequent.mk Γ Hs) (Jd.act_id c)) (rule_heq (Jd.act_id c) o (σ.instAct_id i)) ?_
        intro s s' same
        obtain rfl := eq_of_heq same
        refine (cast_heq _ _).trans ?_
        refine ih s _ (C.liftAll_id _ _)
          (congrArg (· ++ _) (assumes_eq (Jd.act_id c) (σ.instAct_id i) s)) _ ?_
        intro j y
        induction y using Var.append_induction with
        | left y => simp [liftRen]
        | right y =>
            simp only [liftRen, Var.appendCases_inr, Var.idx_inr]
            rw [RenOver.idx_weaken W _ ρ (fun k => k) h y,
              assumes_eq (Jd.act_id c) (σ.instAct_id i) s]

/-- **Moving twice is moving along the composite**, the maps of positions composed. -/
theorem ren_ren {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    ∀ {Δ Θ : C.Ctx} (f : C.Hom p.vars Δ) (g : C.Hom Δ Θ) (h : C.Hom p.vars Θ),
      C.comp f g = h → ∀ {Hs₁ : List (Jd.J Δ)} {Hs₂ Hs₃ : List (Jd.J Θ)}, Hs₂ = Hs₃ →
      ∀ (ρ : RenOver f p.hyps Hs₁) (ρ' : RenOver g Hs₁ Hs₂) (ρ'' : RenOver h p.hyps Hs₃),
      (∀ {j} (x : Var p.hyps j), (ρ' (ρ x)).idx = (ρ'' x).idx) →
      HEq (σ.ren W (σ.ren W d f ρ) g ρ') (σ.ren W d h ρ'') := by
  induction d with
  | @node p r premises ih =>
      obtain ⟨Γ, Hs, c⟩ := p
      rcases r with x | ⟨o, i⟩
      · intro Δ Θ f g h fg Hs₁ Hs₂ Hs₃ hs ρ ρ' ρ'' agree
        subst fg
        subst hs
        exact hyp_heq (congrArg (Sequent.mk Θ Hs₂) (Jd.act_comp f g c).symm)
          (Var.heq_of_idx rfl (agree x))
      · intro Δ Θ f g h fg Hs₁ Hs₂ Hs₃ hs ρ ρ' ρ'' agree
        subst fg
        subst hs
        refine PSignature.node_heq (S := σ.signature W.wk)
          (congrArg (Sequent.mk Θ Hs₂) (Jd.act_comp f g c).symm)
          (rule_heq (Jd.act_comp f g c).symm o (σ.instAct_comp f g i).symm) ?_
        intro s s' same
        obtain rfl := eq_of_heq same
        have hAs : σ.assumes (σ.instAct g (σ.instAct f i)) s =
            σ.assumes (σ.instAct (C.comp f g) i) s :=
          assumes_eq (Jd.act_comp f g c).symm (σ.instAct_comp f g i).symm s
        refine HEq.trans (cast_heq _ _) (HEq.trans (HEq.trans
          (ren_cast W (σ.premise_act f i s).symm _ _ _) ?_) (cast_heq _ _).symm)
        refine ih s _ _ _ (C.liftAll_comp _ f g).symm (congrArg (· ++ _) hAs) _ _ _ ?_
        intro j y
        induction y using Var.append_induction with
        | left y => simp [liftRen]
        | right y =>
            simp only [liftRen, Var.appendCases_inr, Var.idx_inr]
            rw [RenOver.idx_weaken_comp W _ ρ ρ' ρ'' agree y, hAs]

/-! ### Variable substitution -/

/-- **Variable substitution**: a morphism `f : Γ → Δ` acts on a whole judgment in context, on its
hypotheses and on its conclusion. -/
def subst {p : Sequent Jd} (d : Derivation (σ.signature W.wk) p) {Δ : C.Ctx}
    (f : C.Hom p.vars Δ) :
    Derivation (σ.signature W.wk) ⟨Δ, p.hyps.map (Jd.act f), Jd.act f p.concl⟩ :=
  σ.ren W d f fun x => Var.map (Jd.act f) x

/-- **Substituting along the identity does nothing.** -/
theorem subst_id {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    HEq (σ.subst W d (C.id p.vars)) d :=
  ren_id W d _ rfl (List.map_id'' (fun j => Jd.act_id j) _) _ fun x => Var.idx_map _ x

/-- **Substituting along a composite is substituting twice.** -/
theorem subst_comp {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p)
    {Δ Θ : C.Ctx}
    (f : C.Hom p.vars Δ) (g : C.Hom Δ Θ) :
    HEq (σ.subst W d (C.comp f g)) (σ.subst W (σ.subst W d f) g) :=
  (ren_ren W d f g (C.comp f g) rfl (map_act_comp f g p.hyps) _ _ _ fun x => by
    simp only [Var.idx_map]).symm

/-- **Variable substitution commutes with renaming of hypotheses.** -/
theorem subst_rename {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p)
    {Hs' : List (Jd.J p.vars)} (ρ : Ren p.hyps Hs') {Δ : C.Ctx} (f : C.Hom p.vars Δ) :
    σ.subst W (σ.rename d ρ) f = σ.rename (σ.subst W d f) (Ren.map (Jd.act f) ρ) := by
  refine (ren_rename W d ρ f _).trans
    ((ren_congr W d f fun x => ?_).trans (rename_ren W d f _ _).symm)
  exact Var.ext ((Var.idx_map _ _).trans (Var.idx_mapAlong_map (F := fun a => a)
    (F' := fun b => b) _ _ (fun _ => rfl) ρ x).symm)

/-! ### Cut -/

variable (σ) in
/-- A **substitution** of derivations for hypotheses: for each hypothesis of `Hs`, a derivation of
it from `Hs'`, in one context of variables. -/
abbrev Sub (Γ : C.Ctx) (Hs Hs' : List (Jd.J Γ)) : Type u :=
  ∀ {j : Jd.J Γ}, Var Hs j → Derivation (σ.signature W.wk) ⟨Γ, Hs', j⟩

/-- A substitution moved along a morphism of contexts. -/
def Sub.map {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {Hs' : List (Jd.J Γ)} :
    {Hs : List (Jd.J Γ)} → σ.Sub W Γ Hs Hs' →
      σ.Sub W Δ (Hs.map (Jd.act f)) (Hs'.map (Jd.act f))
  | [], _, _, x => nomatch x
  | _ :: _, θ, _, .here => σ.subst W (θ .here) f
  | _ :: _, θ, _, .there x => Sub.map f (fun y => θ (.there y)) x

/-- A substitution moved along the inclusions into an extension by a list of binders. -/
def Sub.weaken : {Γ : C.Ctx} → (bs : List C.Binder) → {Hs Hs' : List (Jd.J Γ)} →
    σ.Sub W Γ Hs Hs' → σ.Sub W (C.extAll Γ bs) (weakenHyps W.wk bs Hs) (weakenHyps W.wk bs Hs')
  | _, [], _, _, θ => θ
  | Γ, b :: bs, _, _, θ => Sub.weaken bs (Sub.map W (W.wk Γ b) θ)

/-- A substitution lifted under hypotheses assumed in front: those are kept, and the substituted
derivations are renamed behind them. -/
def Sub.lift {Γ : C.Ctx} (As : List (Jd.J Γ)) {L L' : List (Jd.J Γ)} (θ : σ.Sub W Γ L L') :
    σ.Sub W Γ (As ++ L) (As ++ L') :=
  Var.appendCases (R := fun j => Derivation (σ.signature W.wk) ⟨Γ, As ++ L', j⟩)
    (fun a => σ.hyp (Var.inl a)) (fun x => σ.rename (θ x) fun y => Var.inr y)

variable (σ) in
/-- **Cut**: substituting derivations for hypotheses. Under a slot, the substituted derivations
are moved into the variables the slot binds, and renamed behind the hypotheses it assumes. -/
def cut : {p : Sequent Jd} → Derivation (σ.signature W.wk) p → {Hs' : List (Jd.J p.vars)} →
    σ.Sub W p.vars p.hyps Hs' → Derivation (σ.signature W.wk) ⟨p.vars, Hs', p.concl⟩
  | _, .node (.inl x) _, _, θ => θ x
  | _, .node (.inr ⟨o, i⟩) premises, _, θ =>
      .node (.inr ⟨o, i⟩) fun s =>
        cut (premises s) (Sub.lift W (σ.assumes i s) (Sub.weaken W (σ.binds o s) θ))
termination_by structural _ d => d

/-- **Cut on a hypothesis is the substituted derivation**: the left unit law. -/
@[simp] theorem cut_hyp {p : Sequent Jd} (x : Var p.hyps p.concl) {Hs' : List (Jd.J p.vars)}
    (θ : σ.Sub W p.vars p.hyps Hs') : σ.cut W (σ.hyp x) θ = θ x :=
  rfl

theorem cut_congr {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p)
    {Hs' : List (Jd.J p.vars)} {θ θ' : σ.Sub W p.vars p.hyps Hs'}
    (h : ∀ {j} (x : Var p.hyps j), θ x = θ' x) : σ.cut W d θ = σ.cut W d θ' := by
  have : (fun {j} (x : Var p.hyps j) => θ x) = fun {j} (x : Var p.hyps j) => θ' x := by
    funext j x
    exact h x
  exact congrArg (fun t : σ.Sub W p.vars p.hyps Hs' => σ.cut W d t) this

theorem cut_cast {Γ : C.Ctx} {Hs : List (Jd.J Γ)} {c c' : Jd.J Γ} (same : c = c')
    (d : Derivation (σ.signature W.wk) ⟨Γ, Hs, c⟩) {Hs' : List (Jd.J Γ)} (θ : σ.Sub W Γ Hs Hs') :
    σ.cut W (_root_.cast (congrArg (fun c => Derivation (σ.signature W.wk) ⟨Γ, Hs, c⟩) same) d) θ =
      _root_.cast (congrArg (fun c => Derivation (σ.signature W.wk) ⟨Γ, Hs', c⟩) same)
        (σ.cut W d θ) := by
  subst same
  rfl

theorem Sub.apply_transport {Γ : C.Ctx} {L L' : List (Jd.J Γ)} (θ : σ.Sub W Γ L L')
    {j j' : Jd.J Γ} (e : j = j') (y : Var L j) : HEq (θ (Var.transport rfl e y)) (θ y) := by
  subst e
  rfl

theorem Sub.weaken_congr {Γ : C.Ctx} (bs : List C.Binder) {Hs Hs' : List (Jd.J Γ)}
    {θ θ' : σ.Sub W Γ Hs Hs'} (h : ∀ {j} (x : Var Hs j), θ x = θ' x) {j : Jd.J _}
    (z : Var (weakenHyps W.wk bs Hs) j) : Sub.weaken W bs θ z = Sub.weaken W bs θ' z := by
  have : (fun {j} (x : Var Hs j) => θ x) = fun {j} (x : Var Hs j) => θ' x := by
    funext j x
    exact h x
  exact congrArg (fun t : σ.Sub W Γ Hs Hs' => Sub.weaken W bs t z) this

theorem Sub.map_map {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {Hs' : List (Jd.J Γ)} :
    ∀ {Hs : List (Jd.J Γ)} (θ : σ.Sub W Γ Hs Hs') {j} (x : Var Hs j),
      Sub.map W f θ (Var.map (Jd.act f) x) = σ.subst W (θ x) f
  | _, _, _, .here => rfl
  | _, θ, _, .there x => Sub.map_map f (fun y => θ (.there y)) x

theorem Sub.map_hyp {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {Hs' : List (Jd.J Γ)} :
    ∀ {Hs : List (Jd.J Γ)} (ρ : Ren Hs Hs') {j} (z : Var (Hs.map (Jd.act f)) j),
      Sub.map W f (fun y => σ.hyp (ρ y)) z = σ.hyp (Ren.map (Jd.act f) ρ z)
  | [], _, _, z => nomatch z
  | _ :: _, _, _, .here => rfl
  | _ :: _, ρ, _, .there z => Sub.map_hyp f (fun y => ρ (.there y)) z

theorem Sub.map_ren {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {Hs' Hs'' : List (Jd.J Γ)}
    (θ : σ.Sub W Γ Hs' Hs'') :
    ∀ {Hs : List (Jd.J Γ)} (ρ : Ren Hs Hs') {j} (z : Var (Hs.map (Jd.act f)) j),
      Sub.map W f θ (Ren.map (Jd.act f) ρ z) = Sub.map W f (fun y => θ (ρ y)) z
  | [], _, _, z => nomatch z
  | _ :: _, ρ, _, .here => Sub.map_map W f θ (ρ .here)
  | _ :: _, ρ, _, .there z => Sub.map_ren f θ (fun y => ρ (.there y)) z

theorem Sub.map_rename {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {Hs' Hs'' : List (Jd.J Γ)}
    (ρ : Ren Hs' Hs'') :
    ∀ {Hs : List (Jd.J Γ)} (θ : σ.Sub W Γ Hs Hs') {j} (z : Var (Hs.map (Jd.act f)) j),
      σ.rename (Sub.map W f θ z) (Ren.map (Jd.act f) ρ) =
        Sub.map W f (fun y => σ.rename (θ y) ρ) z
  | [], _, _, z => nomatch z
  | _ :: _, θ, _, .here => (subst_rename W (θ .here) ρ f).symm
  | _ :: _, θ, _, .there z => Sub.map_rename f ρ (fun y => θ (.there y)) z

theorem Sub.weaken_hyp : ∀ {Γ : C.Ctx} (bs : List C.Binder) {Hs Hs' : List (Jd.J Γ)}
    (ρ : Ren Hs Hs') {j} (z : Var (weakenHyps W.wk bs Hs) j),
    Sub.weaken W bs (fun y => σ.hyp (ρ y)) z = σ.hyp (Ren.weaken W.wk bs ρ z)
  | _, [], _, _, _, _, _ => rfl
  | _, _ :: bs, _, _, ρ, _, z =>
      (Sub.weaken_congr W bs (fun y => Sub.map_hyp W _ ρ y) z).trans (Sub.weaken_hyp bs _ z)

theorem Sub.weaken_ren : ∀ {Γ : C.Ctx} (bs : List C.Binder) {Hs Hs' Hs'' : List (Jd.J Γ)}
    (θ : σ.Sub W Γ Hs' Hs'') (ρ : Ren Hs Hs') {j} (z : Var (weakenHyps W.wk bs Hs) j),
    Sub.weaken W bs θ (Ren.weaken W.wk bs ρ z) = Sub.weaken W bs (fun y => θ (ρ y)) z
  | _, [], _, _, _, _, _, _, _ => rfl
  | _, _ :: bs, _, _, _, θ, ρ, _, z =>
      (Sub.weaken_ren bs _ _ z).trans (Sub.weaken_congr W bs (fun y => Sub.map_ren W _ θ ρ y) z)

theorem Sub.weaken_rename : ∀ {Γ : C.Ctx} (bs : List C.Binder) {Hs Hs' Hs'' : List (Jd.J Γ)}
    (θ : σ.Sub W Γ Hs Hs') (ρ : Ren Hs' Hs'') {j} (z : Var (weakenHyps W.wk bs Hs) j),
    σ.rename (Sub.weaken W bs θ z) (Ren.weaken W.wk bs ρ) =
      Sub.weaken W bs (fun y => σ.rename (θ y) ρ) z
  | _, [], _, _, _, _, _, _, _ => rfl
  | _, _ :: bs, _, _, _, θ, ρ, _, z =>
      (Sub.weaken_rename bs _ _ z).trans
        (Sub.weaken_congr W bs (fun y => Sub.map_rename W _ ρ θ y) z)

/-- Substitutions that agree along a map of positions still agree when moved under a binder. -/
theorem Sub.map_agree {Γ Δ : C.Ctx} (b : C.Binder) (f : C.Hom Γ Δ) {Hs' : List (Jd.J Γ)}
    {Hs₀ Hs'' : List (Jd.J Δ)} (ρ : RenOver f Hs' Hs'') (θ₀ : σ.Sub W Δ Hs₀ Hs'') :
    ∀ {Hs : List (Jd.J Γ)} (θ : σ.Sub W Γ Hs Hs') (ρ₀ : RenOver f Hs Hs₀),
      (∀ {j} (x : Var Hs j), θ₀ (ρ₀ x) = σ.ren W (θ x) f ρ) →
      ∀ {j} (z : Var (Hs.map (Jd.act (W.wk Γ b))) j),
        Sub.map W (W.wk Δ b) θ₀ (Var.mapAlong (F := Jd.act f) (F' := Jd.act (C.lift b f))
          (Jd.act (W.wk Γ b)) (Jd.act (W.wk Δ b)) (W.act_wk b f) ρ₀ z) =
        σ.ren W (Sub.map W (W.wk Γ b) θ z) (C.lift b f)
          (Var.mapAlong (F := Jd.act f) (F' := Jd.act (C.lift b f)) (Jd.act (W.wk Γ b))
            (Jd.act (W.wk Δ b)) (W.act_wk b f) ρ)
  | [], _, _, _, _, z => nomatch z
  | _ :: _, θ, ρ₀, agree, _, .here => by
      let ρ₃ : RenOver (C.comp f (W.wk Δ b)) Hs' (Hs''.map (Jd.act (W.wk Δ b))) := fun x =>
        Var.transport rfl (Jd.act_comp f (W.wk Δ b) _).symm (Var.map (Jd.act (W.wk Δ b)) (ρ x))
      have lhs : HEq (Sub.map W (W.wk Δ b) θ₀ (Var.mapAlong (F := Jd.act f)
          (F' := Jd.act (C.lift b f)) (Jd.act (W.wk Γ b)) (Jd.act (W.wk Δ b)) (W.act_wk b f) ρ₀
          .here)) (σ.ren W (θ .here) (C.comp f (W.wk Δ b)) ρ₃) := by
        refine HEq.trans (Sub.apply_transport W _ (W.act_wk b f _).symm _) ?_
        rw [Sub.map_map, agree]
        exact ren_ren W (θ .here) f (W.wk Δ b) _ rfl rfl ρ _ ρ₃ fun x => by simp [ρ₃]
      have rhs : HEq (σ.ren W (Sub.map W (W.wk Γ b) θ .here) (C.lift b f)
          (Var.mapAlong (F := Jd.act f) (F' := Jd.act (C.lift b f)) (Jd.act (W.wk Γ b))
            (Jd.act (W.wk Δ b)) (W.act_wk b f) ρ))
          (σ.ren W (θ .here) (C.comp f (W.wk Δ b)) ρ₃) :=
        ren_ren W (θ .here) (W.wk Γ b) (C.lift b f) _ (W.natural b f) rfl
          (fun x => Var.map (Jd.act (W.wk Γ b)) x) _ ρ₃ fun x => by
            simp [ρ₃, Var.idx_mapAlong_map]
      exact eq_of_heq (lhs.trans rhs.symm)
  | _ :: _, θ, ρ₀, agree, _, .there z =>
      Sub.map_agree b f ρ θ₀ (fun y => θ (.there y)) (fun y => ρ₀ (.there y))
        (fun x => agree (.there x)) z

theorem Sub.weaken_agree : ∀ {Γ Δ : C.Ctx} (bs : List C.Binder) (f : C.Hom Γ Δ)
    {Hs Hs' : List (Jd.J Γ)} {Hs₀ Hs'' : List (Jd.J Δ)} (θ : σ.Sub W Γ Hs Hs')
    (ρ : RenOver f Hs' Hs'') (ρ₀ : RenOver f Hs Hs₀) (θ₀ : σ.Sub W Δ Hs₀ Hs''),
    (∀ {j} (x : Var Hs j), θ₀ (ρ₀ x) = σ.ren W (θ x) f ρ) →
    ∀ {j} (z : Var (weakenHyps W.wk bs Hs) j),
      Sub.weaken W bs θ₀ (RenOver.weaken W bs ρ₀ z) =
        σ.ren W (Sub.weaken W bs θ z) (C.liftAll bs f) (RenOver.weaken W bs ρ)
  | _, _, [], _, _, _, _, _, _, _, _, _, agree, _, z => agree z
  | Γ, Δ, b :: bs, f, _, _, _, _, θ, ρ, ρ₀, θ₀, agree, _, z =>
      Sub.weaken_agree bs (C.lift b f) (Sub.map W (W.wk Γ b) θ) _ _ (Sub.map W (W.wk Δ b) θ₀)
        (Sub.map_agree W b f ρ θ₀ θ ρ₀ agree) z

/-- **Moving along a morphism commutes with cut**, for substitutions that agree along the maps of
positions. -/
theorem ren_cut {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    ∀ {Hs' : List (Jd.J p.vars)} (θ : σ.Sub W p.vars p.hyps Hs') {Δ : C.Ctx}
      (f : C.Hom p.vars Δ) {Hs₀ Hs'' : List (Jd.J Δ)} (ρ : RenOver f Hs' Hs'')
      (ρ₀ : RenOver f p.hyps Hs₀) (θ₀ : σ.Sub W Δ Hs₀ Hs''),
      (∀ {j} (x : Var p.hyps j), θ₀ (ρ₀ x) = σ.ren W (θ x) f ρ) →
      σ.ren W (σ.cut W d θ) f ρ = σ.cut W (σ.ren W d f ρ₀) θ₀ := by
  induction d with
  | node r premises ih =>
      rcases r with x | ⟨o, i⟩
      · intro Hs' θ Δ f Hs₀ Hs'' ρ ρ₀ θ₀ agree
        exact (agree x).symm
      · intro Hs' θ Δ f Hs₀ Hs'' ρ ρ₀ θ₀ agree
        refine congrArg (Derivation.node _) (funext fun s => ?_)
        refine Eq.trans ?_ (cut_cast W (σ.premise_act f i s).symm _ _).symm
        refine congrArg _ (ih s _ _ _ _ _ ?_)
        intro j y
        induction y using Var.append_induction with
        | left y => simp [liftRen, Sub.lift]
        | right y =>
            simp only [liftRen, Sub.lift, Var.appendCases_inr]
            rw [ren_rename, Sub.weaken_agree W _ f θ ρ ρ₀ θ₀ agree y]
            refine Eq.trans (rename_ren W _ _ _ _) (ren_congr W _ _ fun x => ?_)
            simp

/-- **Variable substitution commutes with cut**: substituting in a cut is cutting the substituted
derivations into the substituted derivation. -/
theorem subst_cut {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p)
    {Hs' : List (Jd.J p.vars)} (θ : σ.Sub W p.vars p.hyps Hs') {Δ : C.Ctx} (f : C.Hom p.vars Δ) :
    σ.subst W (σ.cut W d θ) f = σ.cut W (σ.subst W d f) (Sub.map W f θ) :=
  ren_cut W d θ f (fun x => Var.map (Jd.act f) x) (fun x => Var.map (Jd.act f) x)
    (Sub.map W f θ) fun x => Sub.map_map W f θ x

theorem Sub.map_cut {Γ Δ : C.Ctx} (f : C.Hom Γ Δ) {Hs' Hs'' : List (Jd.J Γ)}
    (θ' : σ.Sub W Γ Hs' Hs'') :
    ∀ {Hs : List (Jd.J Γ)} (θ : σ.Sub W Γ Hs Hs') {j} (z : Var (Hs.map (Jd.act f)) j),
      σ.cut W (Sub.map W f θ z) (Sub.map W f θ') = Sub.map W f (fun y => σ.cut W (θ y) θ') z
  | [], _, _, z => nomatch z
  | _ :: _, θ, _, .here => (subst_cut W (θ .here) θ' f).symm
  | _ :: _, θ, _, .there z => Sub.map_cut f θ' (fun y => θ (.there y)) z

theorem Sub.weaken_cut : ∀ {Γ : C.Ctx} (bs : List C.Binder) {Hs Hs' Hs'' : List (Jd.J Γ)}
    (θ : σ.Sub W Γ Hs Hs') (θ' : σ.Sub W Γ Hs' Hs'') {j} (z : Var (weakenHyps W.wk bs Hs) j),
    σ.cut W (Sub.weaken W bs θ z) (Sub.weaken W bs θ') =
      Sub.weaken W bs (fun y => σ.cut W (θ y) θ') z
  | _, [], _, _, _, _, _, _, _ => rfl
  | _, _ :: bs, _, _, _, θ, θ', _, z =>
      (Sub.weaken_cut bs _ _ z).trans (Sub.weaken_congr W bs (fun y => Sub.map_cut W _ θ' θ y) z)

/-- Renaming, then cutting, is cutting along the composite. -/
theorem cut_rename {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    ∀ {Hs' Hs'' : List (Jd.J p.vars)} (ρ : Ren p.hyps Hs') (θ : σ.Sub W p.vars Hs' Hs''),
      σ.cut W (σ.rename d ρ) θ = σ.cut W d (fun x => θ (ρ x)) := by
  induction d with
  | node r premises ih =>
      rcases r with x | ⟨o, i⟩
      · intros
        rfl
      · intro Hs' Hs'' ρ θ
        refine congrArg (Derivation.node _) (funext fun s => ?_)
        refine Eq.trans (ih s _ _) (cut_congr W _ ?_)
        intro j y
        induction y using Var.append_induction with
        | left y => simp [Ren.lift, Sub.lift]
        | right y =>
            simp only [Ren.lift, Sub.lift, Var.appendCases_inr]
            rw [Sub.weaken_ren]

/-- Cutting, then renaming, is cutting renamed derivations. -/
theorem rename_cut {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    ∀ {Hs' Hs'' : List (Jd.J p.vars)} (θ : σ.Sub W p.vars p.hyps Hs') (ρ : Ren Hs' Hs''),
      σ.rename (σ.cut W d θ) ρ = σ.cut W d (fun x => σ.rename (θ x) ρ) := by
  induction d with
  | node r premises ih =>
      rcases r with x | ⟨o, i⟩
      · intros
        rfl
      · intro Hs' Hs'' θ ρ
        refine congrArg (Derivation.node _) (funext fun s => ?_)
        refine Eq.trans (ih s _ _) (cut_congr W _ ?_)
        intro j y
        induction y using Var.append_induction with
        | left y => simp [Ren.lift, Sub.lift]
        | right y =>
            simp only [Ren.lift, Sub.lift, Var.appendCases_inr]
            rw [rename_rename, ← Sub.weaken_rename, rename_rename]
            refine rename_congr _ fun x => ?_
            simp

/-- **A substitution by hypotheses is a renaming.** -/
theorem cut_hyp_ren {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    ∀ {Hs' : List (Jd.J p.vars)} (ρ : Ren p.hyps Hs'),
      σ.cut W d (fun x => σ.hyp (ρ x)) = σ.rename d ρ := by
  induction d with
  | node r premises ih =>
      rcases r with x | ⟨o, i⟩
      · intros
        rfl
      · intro Hs' ρ
        refine congrArg (Derivation.node _) (funext fun s => ?_)
        refine Eq.trans (cut_congr W _ ?_) (ih s _)
        intro j y
        induction y using Var.append_induction with
        | left y => simp [Ren.lift, Sub.lift]
        | right y =>
            simp only [Ren.lift, Sub.lift, Var.appendCases_inr]
            rw [Sub.weaken_hyp]
            rfl

/-- **Cutting every hypothesis by itself does nothing**: the right unit law. -/
theorem cut_id {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    σ.cut W d (fun x => σ.hyp x) = d :=
  (cut_hyp_ren W d fun x => x).trans (rename_id d _ fun _ => rfl)

/-- **Associativity of cut.** -/
theorem cut_cut {p : (σ.signature W.wk).Judgment} (d : Derivation (σ.signature W.wk) p) :
    ∀ {Hs' Hs'' : List (Jd.J p.vars)} (θ : σ.Sub W p.vars p.hyps Hs')
      (θ' : σ.Sub W p.vars Hs' Hs''),
      σ.cut W (σ.cut W d θ) θ' = σ.cut W d (fun x => σ.cut W (θ x) θ') := by
  induction d with
  | node r premises ih =>
      rcases r with x | ⟨o, i⟩
      · intros
        rfl
      · intro Hs' Hs'' θ θ'
        refine congrArg (Derivation.node _) (funext fun s => ?_)
        refine Eq.trans (ih s _ _) (cut_congr W _ ?_)
        intro j y
        induction y using Var.append_induction with
        | left y => simp [Sub.lift]
        | right y =>
            simp only [Sub.lift, Var.appendCases_inr]
            rw [cut_rename, ← Sub.weaken_cut, rename_cut]
            refine cut_congr W _ fun x => ?_
            simp

end TSignature

/-! ## Weakening, exchange and contraction -/

namespace Ren

variable {α : Type u}

/-- **Weakening**: a new hypothesis in front. -/
def weakening (a : α) {L : List α} : Ren L (a :: L) := fun x => .there x

/-- **Exchange** of the first two hypotheses. -/
def exchange {a b : α} {L : List α} : {c : α} → Var (a :: b :: L) c → Var (b :: a :: L) c
  | _, .here => .there .here
  | _, .there .here => .here
  | _, .there (.there x) => .there (.there x)

/-- **Contraction** of two equal first hypotheses. -/
def contraction {a : α} {L : List α} : {c : α} → Var (a :: a :: L) c → Var (a :: L) c
  | _, .here => .here
  | _, .there .here => .here
  | _, .there (.there x) => .there x

theorem exchange_exchange {a b : α} {L : List α} :
    ∀ {c : α} (x : Var (a :: b :: L) c), exchange (exchange x) = x
  | _, .here => rfl
  | _, .there .here => rfl
  | _, .there (.there _) => rfl

theorem contraction_weakening {a : α} {L : List α} :
    ∀ {c : α} (x : Var (a :: L) c), contraction (weakening a x) = x
  | _, .here => rfl
  | _, .there _ => rfl

end Ren

namespace TSignature

variable {Jd : Judgments C} {σ : TSignature C Jd}
  {wk : (Γ : C.Ctx) → (b : C.Binder) → C.Hom Γ (C.ext Γ b)}

/-- Exchanging twice does nothing. -/
theorem rename_exchange_exchange {Γ : C.Ctx} {a b c : Jd.J Γ} {L : List (Jd.J Γ)}
    (d : Derivation (σ.signature wk) ⟨Γ, a :: b :: L, c⟩) :
    σ.rename (σ.rename d Ren.exchange) Ren.exchange = d :=
  (rename_rename d Ren.exchange Ren.exchange).trans
    (rename_id d _ fun x => congrArg Var.idx (Ren.exchange_exchange x))

/-- **Weakening, then contracting, does nothing.** -/
theorem rename_weakening_contraction {Γ : C.Ctx} {a c : Jd.J Γ} {L : List (Jd.J Γ)}
    (d : Derivation (σ.signature wk) ⟨Γ, a :: L, c⟩) :
    σ.rename (σ.rename d (Ren.weakening a)) Ren.contraction = d :=
  (rename_rename d (Ren.weakening a) Ren.contraction).trans
    (rename_id d _ fun x => congrArg Var.idx (Ren.contraction_weakening x))

end TSignature

/-! ## Controls -/

namespace Controls

open ParametricJudgment.Controls (Term Term.var Term.zero Term.succ Term.subst Term.rename
  Term.subst_var Term.subst_subst Term.subst_instantiate liftSub instantiate liftSub_var
  liftSub_comp substitutions inst_heq)
open TSignature

theorem rename_eq_subst {n m : ℕ} (f : Fin n → Fin m) :
    ∀ t : Term n, t.rename f = t.subst fun x => Term.var (f x)
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg Term.succ (rename_eq_subst f t)

/-- **Weakening of variable contexts**: every variable shifted past the new one. -/
def weakening : Weakening substitutions where
  wk _ _ x := Term.var x.succ
  natural _ σ := funext fun x => rename_eq_subst Fin.succ (σ x)

/-- Formulas over terms, with implication and a universal quantifier. -/
inductive Formula : ℕ → Type
  | atom {n : ℕ} : Term n → Formula n
  | imp {n : ℕ} : Formula n → Formula n → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n

/-- Substituting terms in a formula. -/
def Formula.subst : {n m : ℕ} → (Fin n → Term m) → Formula n → Formula m
  | _, _, σ, .atom t => .atom (t.subst σ)
  | _, _, σ, .imp A B => .imp (A.subst σ) (B.subst σ)
  | _, _, σ, .all A => .all (A.subst (liftSub σ))

theorem Formula.subst_var : ∀ {n : ℕ} (A : Formula n), A.subst Term.var = A
  | _, .atom t => congrArg Formula.atom (Term.subst_var t)
  | _, .imp A B => by
      change Formula.imp (A.subst Term.var) (B.subst Term.var) = .imp A B
      rw [Formula.subst_var A, Formula.subst_var B]
  | _, .all A => by
      change Formula.all (A.subst (liftSub Term.var)) = .all A
      rw [liftSub_var, Formula.subst_var A]

theorem Formula.subst_subst : ∀ {n m k : ℕ} (σ : Fin n → Term m) (τ : Fin m → Term k)
    (A : Formula n), A.subst (fun x => (σ x).subst τ) = (A.subst σ).subst τ
  | _, _, _, σ, τ, .atom t => congrArg Formula.atom (Term.subst_subst σ τ t)
  | _, _, _, σ, τ, .imp A B => by
      change Formula.imp (A.subst _) (B.subst _) =
        .imp ((A.subst σ).subst τ) ((B.subst σ).subst τ)
      rw [Formula.subst_subst σ τ A, Formula.subst_subst σ τ B]
  | _, _, _, σ, τ, .all A => by
      change Formula.all (A.subst (liftSub fun x => (σ x).subst τ)) =
        .all ((A.subst (liftSub σ)).subst (liftSub τ))
      rw [liftSub_comp, Formula.subst_subst (liftSub σ) (liftSub τ) A]

/-- Instantiating the bound variable commutes with substitution. -/
theorem Formula.subst_instantiate {n m : ℕ} (σ : Fin n → Term m) (A : Formula (n + 1))
    (t : Term n) :
    (A.subst (instantiate t)).subst σ =
      (A.subst (liftSub σ)).subst (instantiate (t.subst σ)) := by
  rw [← Formula.subst_subst, ← Formula.subst_subst]
  congr 1
  funext x
  cases x using Fin.cases with
  | zero => rfl
  | succ y => exact (Term.subst_instantiate (t.subst σ) (σ y)).symm

/-- Formulas as judgments in context, acted on by substitution of terms. -/
abbrev formulas : Judgments substitutions where
  J n := Formula n
  act σ A := Formula.subst σ A
  act_id A := Formula.subst_var A
  act_comp σ τ A := Formula.subst_subst σ τ A

/-- The rule schemas of natural deduction for implication and the universal quantifier. -/
inductive NDRule where
  | allIntro
  | allElim
  | impIntro
  | impElim

/-- **Natural deduction for implication and the universal quantifier.** Universal introduction
binds the eigenvariable in its premise; implication introduction assumes the antecedent. The
elimination rules bind and assume nothing. -/
def deduction : TSignature substitutions formulas where
  Op := NDRule
  Slot o := match o with
    | .allIntro => Unit
    | .allElim => Unit
    | .impIntro => Unit
    | .impElim => Bool
  binds o _ := match o with
    | .allIntro => [()]
    | .allElim => []
    | .impIntro => []
    | .impElim => []
  Inst o {n} A := match o with
    | .allIntro => {B : Formula (n + 1) // A = .all B}
    | .allElim => {p : Formula (n + 1) × Term n // A = p.1.subst (instantiate p.2)}
    | .impIntro => {p : Formula n × Formula n // A = .imp p.1 p.2}
    | .impElim => Formula n
  premise {o} {_} {A} i s := match o, i, s with
    | .allIntro, i, _ => i.1
    | .allElim, i, _ => .all i.1.1
    | .impIntro, i, _ => i.1.2
    | .impElim, B, true => .imp B A
    | .impElim, B, false => B
  instAct {o} {_} {_} σ {_} i := match o, i with
    | .allIntro, i => ⟨i.1.subst (liftSub σ), congrArg (Formula.subst σ) i.2⟩
    | .allElim, i => ⟨(i.1.1.subst (liftSub σ), i.1.2.subst σ),
        (congrArg (Formula.subst σ) i.2).trans (Formula.subst_instantiate σ i.1.1 i.1.2)⟩
    | .impIntro, i => ⟨(i.1.1.subst σ, i.1.2.subst σ), congrArg (Formula.subst σ) i.2⟩
    | .impElim, B => B.subst σ
  premise_act {o} _ _ _ _ i s := match o, i, s with
    | .allIntro, _, _ => rfl
    | .allElim, _, _ => rfl
    | .impIntro, _, _ => rfl
    | .impElim, _, true => rfl
    | .impElim, _, false => rfl
  instAct_id {o} {_} {_} i := by
    cases o with
    | allIntro =>
        obtain ⟨B, rfl⟩ := i
        exact inst_heq Formula.all (Formula.subst_var _)
          (by change B.subst (liftSub Term.var) = B; rw [liftSub_var, Formula.subst_var]) _ _
    | allElim =>
        obtain ⟨⟨B, t⟩, rfl⟩ := i
        exact inst_heq (fun p : Formula _ × Term _ => p.1.subst (instantiate p.2))
          (Formula.subst_var _)
          (by
            change (B.subst (liftSub Term.var), t.subst Term.var) = (B, t)
            rw [liftSub_var, Formula.subst_var, Term.subst_var]) _ _
    | impIntro =>
        obtain ⟨⟨A, B⟩, rfl⟩ := i
        exact inst_heq (fun p : Formula _ × Formula _ => Formula.imp p.1 p.2)
          (Formula.subst_var _)
          (by
            change (A.subst Term.var, B.subst Term.var) = (A, B)
            rw [Formula.subst_var, Formula.subst_var]) _ _
    | impElim => exact heq_of_eq (Formula.subst_var i)
  instAct_comp {o} {_} {_} {_} σ τ {_} i := by
    cases o with
    | allIntro =>
        obtain ⟨B, rfl⟩ := i
        exact inst_heq Formula.all (Formula.subst_subst σ τ _)
          (by
            change B.subst (liftSub fun x => (σ x).subst τ) =
              (B.subst (liftSub σ)).subst (liftSub τ)
            rw [liftSub_comp, Formula.subst_subst]) _ _
    | allElim =>
        obtain ⟨⟨B, t⟩, rfl⟩ := i
        exact inst_heq (fun p : Formula _ × Term _ => p.1.subst (instantiate p.2))
          (Formula.subst_subst σ τ _)
          (by
            change (B.subst (liftSub fun x => (σ x).subst τ), t.subst fun x => (σ x).subst τ) =
              ((B.subst (liftSub σ)).subst (liftSub τ), (t.subst σ).subst τ)
            rw [liftSub_comp, Formula.subst_subst, Term.subst_subst]) _ _
    | impIntro =>
        obtain ⟨⟨A, B⟩, rfl⟩ := i
        exact inst_heq (fun p : Formula _ × Formula _ => Formula.imp p.1 p.2)
          (Formula.subst_subst σ τ _)
          (by
            change (A.subst fun x => (σ x).subst τ, B.subst fun x => (σ x).subst τ) =
              ((A.subst σ).subst τ, (B.subst σ).subst τ)
            rw [Formula.subst_subst, Formula.subst_subst]) _ _
    | impElim => exact heq_of_eq (Formula.subst_subst σ τ i)
  assumes {o} {_} {_} i s := match o, i, s with
    | .allIntro, _, _ => []
    | .allElim, _, _ => []
    | .impIntro, i, _ => [i.1.1]
    | .impElim, _, _ => []
  assumes_act {o} _ _ _ _ i s := match o, i, s with
    | .allIntro, _, _ => rfl
    | .allElim, _, _ => rfl
    | .impIntro, _, _ => rfl
    | .impElim, _, _ => rfl

/-- Derivations of natural deduction. -/
abbrev ND (p : Sequent formulas) : Type := Derivation (deduction.signature weakening.wk) p

/-- **Universal introduction**: the premise lives in the variables extended by the eigenvariable,
with the hypotheses moved along the weakening, so none of them mentions the eigenvariable. -/
def allI {n : ℕ} {Hs : List (Formula n)} {B : Formula (n + 1)}
    (d : ND ⟨n + 1, Hs.map (Formula.subst (weakening.wk n ())), B⟩) : ND ⟨n, Hs, .all B⟩ :=
  .node (.inr ⟨.allIntro, ⟨B, rfl⟩⟩) fun _ => d

/-- Universal elimination at a term. -/
def allE {n : ℕ} {Hs : List (Formula n)} {B : Formula (n + 1)} (t : Term n)
    (d : ND ⟨n, Hs, .all B⟩) : ND ⟨n, Hs, B.subst (instantiate t)⟩ :=
  .node (.inr ⟨.allElim, ⟨(B, t), rfl⟩⟩) fun _ => d

/-- **Implication introduction**, discharging the antecedent. -/
def impI {n : ℕ} {Hs : List (Formula n)} {A B : Formula n} (d : ND ⟨n, A :: Hs, B⟩) :
    ND ⟨n, Hs, .imp A B⟩ :=
  .node (.inr ⟨.impIntro, ⟨(A, B), rfl⟩⟩) fun _ => d

/-- Implication elimination. -/
def impE {n : ℕ} {Hs : List (Formula n)} {A B : Formula n} (d : ND ⟨n, Hs, .imp A B⟩)
    (e : ND ⟨n, Hs, A⟩) : ND ⟨n, Hs, B⟩ :=
  .node (.inr ⟨.impElim, A⟩) fun s => match s with
    | true => d
    | false => e

/-- The atom `P(t)`. -/
abbrev P {n : ℕ} (t : Term n) : Formula n := .atom t

/-- **`∀x. P(x) → P(x)`**, through the eigenvariable and the discharge of `P(x)`. -/
def identityAll : ND ⟨0, [], .all (.imp (P (.var 0)) (P (.var 0)))⟩ :=
  allI (Hs := []) (impI (Hs := []) (A := P (.var 0)) (deduction.hyp .here))

/-- Substituting into a larger variable context moves `identityAll` there, its bound variable
untouched. -/
theorem subst_identityAll :
    deduction.subst weakening identityAll (fun x => Fin.elim0 x : Fin 0 → Term 1) =
      allI (Hs := []) (impI (Hs := []) (A := P (.var 0)) (deduction.hyp .here)) :=
  rfl

/-- Weakening `identityAll` by a hypothesis is a renaming. -/
def identityAll_weakened : ND ⟨0, [P .zero], .all (.imp (P (.var 0)) (P (.var 0)))⟩ :=
  deduction.rename identityAll fun x => nomatch x

/-- **A hypothesis moved under the eigenvariable**: from `P(x₀)`, `∀y. P(y) → P(x₀)`. Under the
binder the hypothesis has become `P(x₁)`, moved along the weakening. -/
def constAll : ND ⟨1, [P (.var 0)], .all (.imp (P (.var 0)) (P (.var 1)))⟩ :=
  allI (Hs := [P (.var 0)]) (impI (Hs := [P (.var 1)]) (A := P (.var 0))
    (deduction.hyp (.there .here)))

/-- From `∀z. P(z)`, `P(x₀)`. -/
def instanceAll : ND ⟨1, [.all (P (.var 0))], P (.var 0)⟩ :=
  allE (B := P (.var 0)) (.var 0) (deduction.hyp .here)

/-- The substitution of `instanceAll` for the hypothesis `P(x₀)`. -/
def useInstance : deduction.Sub weakening 1 [P (.var 0)] [.all (P (.var 0))] := fun x =>
  match x with
  | .here => instanceAll
  | .there y => nomatch y

/-- **Cut moves the substituted derivation under the binders**: weakened into the eigenvariable's
context, where the instance is at `x₁`, and renamed behind the discharged hypothesis. -/
theorem cut_constAll : deduction.cut weakening constAll useInstance =
    allI (Hs := [.all (P (.var 0))]) (impI (Hs := [.all (P (.var 0))]) (A := P (.var 0))
      (allE (B := P (.var 0)) (.var 1) (deduction.hyp (.there .here)))) :=
  rfl

/-- Substituting the term `1` for `x₀` in `constAll`: `P(1) ⊢ ∀y. P(y) → P(1)`, the bound variable
not captured. -/
theorem subst_constAll :
    deduction.subst weakening constAll (fun _ => Term.succ Term.zero : Fin 1 → Term 0) =
      allI (Hs := [P (.succ .zero)]) (impI (Hs := [P (.succ .zero)]) (A := P (.var 0))
        (deduction.hyp (.there .here))) :=
  rfl

/-- The interaction on this example: substituting in the cut is cutting the substituted
derivations. -/
theorem subst_cut_constAll :
    deduction.subst weakening (deduction.cut weakening constAll useInstance)
        (fun _ => Term.succ Term.zero : Fin 1 → Term 0) =
      deduction.cut weakening
        (deduction.subst weakening constAll (fun _ => Term.succ Term.zero : Fin 1 → Term 0))
        (Sub.map weakening _ useInstance) :=
  subst_cut weakening constAll useInstance _

/-! ### Negative control: hypotheses not shifted past the eigenvariable -/

/-- Universal introduction alone. -/
def allOnly : TSignature substitutions formulas where
  Op := Unit
  Slot _ := Unit
  binds _ _ := [()]
  Inst _ {n} A := {B : Formula (n + 1) // A = .all B}
  premise {_} {_} {_} i _ := i.1
  instAct {_} {_} {_} σ {_} i := ⟨i.1.subst (liftSub σ), congrArg (Formula.subst σ) i.2⟩
  premise_act {_} {_} {_} _ {_} _ _ := rfl
  instAct_id {_} {_} {_} i := by
    obtain ⟨B, rfl⟩ := i
    exact inst_heq Formula.all (Formula.subst_var _)
      (by change B.subst (liftSub Term.var) = B; rw [liftSub_var, Formula.subst_var]) _ _
  instAct_comp {_} {_} {_} {_} σ τ {_} i := by
    obtain ⟨B, rfl⟩ := i
    exact inst_heq Formula.all (Formula.subst_subst σ τ _)
      (by
        change B.subst (liftSub fun x => (σ x).subst τ) =
          (B.subst (liftSub σ)).subst (liftSub τ)
        rw [liftSub_comp, Formula.subst_subst]) _ _
  assumes {_} {_} {_} _ _ := []
  assumes_act {_} {_} {_} _ {_} _ _ := rfl

/-- The inclusion of a variable context into its extension that keeps every index. The new
variable is `x₀`, so it captures the variable `x₀` of the context. -/
def keep : (n : ℕ) → Unit → Fin n → Term (n + 1) := fun _ _ x => Term.var x.castSucc

/-- **Keeping indices is not a weakening**: it does not commute with lifting a substitution. -/
theorem keep_not_natural : ¬ ∀ {Γ Δ : ℕ} (b : Unit) (f : Fin Γ → Term Δ),
    substitutions.comp (keep Γ b) (substitutions.lift b f) = substitutions.comp f (keep Δ b) := by
  intro h
  have := congrFun (h (Γ := 1) (Δ := 0) () fun _ => Term.zero) 0
  cases this

/-- Universal introduction alone derives no atom from a different atom. -/
theorem atom_underivable {wk : (n : ℕ) → Unit → Fin n → Term (n + 1)} {n : ℕ} {a b : Fin n}
    (h : a ≠ b) {B : Formula n} (hB : B = P (.var b)) :
    Derivation (allOnly.signature wk) ⟨n, [P (.var a)], B⟩ → False
  | .node (.inl x) _ =>
      h (Term.var.inj (Formula.atom.inj ((Var.eq_of_singleton x).symm.trans hB)))
  | .node (.inr ⟨_, _, hB'⟩) _ => nomatch hB.symm.trans hB'

/-- **With indices kept, the eigenvariable captures a hypothesis**: `P(x₀) ⊢ ∀y. P(y)`. -/
def captured : Derivation (allOnly.signature keep) ⟨1, [P (.var 0)], .all (P (.var 0))⟩ :=
  .node (.inr ⟨(), ⟨P (.var 0), rfl⟩⟩) fun _ => allOnly.hyp .here

/-- The renaming `x₀ ↦ x₁`. -/
abbrev shift : Fin 1 → Term 2 := fun _ => Term.var 1

/-- **Keeping the indices of the hypotheses breaks the substitution lemma**: the instance of
`captured` under the renaming `x₀ ↦ x₁` is not derivable. -/
theorem captured_not_stable : ¬ Nonempty (Derivation (allOnly.signature keep)
    ⟨2, [P (.var 0)].map (formulas.act shift), formulas.act shift (.all (P (.var 0)))⟩) :=
  fun ⟨d⟩ => match d with
  | .node (.inl x) _ => nomatch Var.eq_of_singleton x
  | .node (.inr ⟨_, _, hB⟩) premises =>
      atom_underivable (a := Fin.castSucc 1) (b := 0) (by decide) (Formula.all.inj hB).symm
        (premises ())

/-- **With weakening the eigenvariable condition is structural**: `P(x₀) ⊢ ∀y. P(y)` is not
derivable. -/
theorem not_captured :
    ¬ Nonempty (Derivation (allOnly.signature weakening.wk)
      ⟨1, [P (.var 0)], .all (P (.var 0))⟩) :=
  fun ⟨d⟩ => match d with
  | .node (.inl x) _ => nomatch Var.eq_of_singleton x
  | .node (.inr ⟨_, _, hB⟩) premises =>
      atom_underivable (a := Fin.succ 0) (b := 0) (by decide) (Formula.all.inj hB).symm
        (premises ())

end Controls

end Mettapedia.TypeTheory.TelescopeJudgment
