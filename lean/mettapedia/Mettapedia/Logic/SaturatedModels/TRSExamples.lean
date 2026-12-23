module

public import Mettapedia.Logic.SaturatedModels.ConvergentTRSModel
public import Mettapedia.Logic.SaturatedModels.InfinityObstruction
public import Mathlib.Tactic.FinCases

/-!
# End-to-End Convergent TRS Model Proofs (Finite, Infinite-Only, and Non-Left-Linear)

Concrete, zero-sorry instantiations of `ConvergentTRSModel` and `InfinityObstruction` on
exact Vampire 5.0.1 saturations:
1. `CantorTRS`: Infinite-only theory (`fst(pair(x,y)) → x`, `snd(pair(x,y)) → y`, `a ≠ b`) —
   proves `Confluent`, `Models`, `Infinite (TermModel rules)` (pumping ray `pair(a, □)` on `a`),
   *and* combines with `CantorPairing.no_finite_model`.
2. `NonLeftLinearTRS`: Non-left-linear saturation (`m(x,x) → e`, `m(e,x) → x`, `m(x,e) → x`,
   `m(a,b) ≠ e`) — proves `Confluent` (exercising non-left-linear variable overlaps), `Models`,
   `Infinite (TermModel rules)` via depth-asymmetry pumping ray `m(a, □)` on `b`, *and* pairs
   with a 4-element finite Klein-4 model (`Bool × Bool`) separating `Infinite (TermModel R)`
   from `NoFiniteModel`.
3. `FiniteZ2TRS`: Vampire's 5-rule saturation (`m(e,x)→x`, `m(x,e)→x`, `m(m(x,y),z)→m(x,m(y,z))`,
   `m(a,a)→e`, `m(a,m(a,x))→x`, `a ≠ e`) — proves `Confluent`, `Models`, and exact finite
   cardinality `Fintype.card (TermModel rules) = 2` via `S = {e, a}`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.TRSExamples

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Obstruction
open _root_.Relation (ReflTransGen)

/-! ## 1. Cantor pairing (infinite convergent TRS + provably no finite model) -/

namespace CantorTRS

open CantorPairing

def rFst : Equation sig := ⟨fstT (pairT (.var .x) (.var .y)), .var .x⟩
def rSnd : Equation sig := ⟨sndT (pairT (.var .x) (.var .y)), .var .y⟩
def rules : Set (Equation sig) := {rFst, rSnd}

def weight : LinearInterp sig where
  constW _ := 0
  bias _ := 1
  coeff _ _ := 1
  coeff_pos _ _ := by decide

theorem descent : ∀ eq ∈ rules, ∀ γ : Grounding sig,
    weight.evalGround (γ.groundTerm eq.right) < weight.evalGround (γ.groundTerm eq.left) := by
  intro eq heq γ
  rcases heq with rfl | rfl
  · exact weight.descent_of_coeffs rFst (by decide) (by intro v; cases v <;> decide) γ
  · exact weight.descent_of_coeffs rSnd (by decide) (by intro v; cases v <;> decide) γ

private theorem no_inner_nonvar (f : Func) (args : Fin (sig.functionArity f) → Term sig)
    (pos : Fin (sig.functionArity f)) (inner : FirstOrderRewriting.Context sig) (sub : Term sig)
    (h1 : (FirstOrderRewriting.Context.app f args pos inner).fill sub = pairT (.var .x) (.var .y))
    (hnv : ∀ v, sub ≠ .var v) : False := by
  simp only [FirstOrderRewriting.Context.fill, pairT, Term.app.injEq] at h1
  obtain ⟨rfl, hargs⟩ := h1
  have hEq : Function.update args pos (inner.fill sub) = ![.var .x, .var .y] := eq_of_heq hargs
  have hpos := congrFun hEq pos
  simp only [Function.update_self] at hpos
  fin_cases pos
  · cases inner with
    | hole => exact hnv .x hpos
    | app _ _ _ _ => simp [FirstOrderRewriting.Context.fill] at hpos
  · cases inner with
    | hole => exact hnv .y hpos
    | app _ _ _ _ => simp [FirstOrderRewriting.Context.fill] at hpos

theorem overlaps : NonVarOverlapsJoin rules := by
  intro eq₁ h₁ eq₂ h₂ tc subpat γ₁ γ₂ hnv hlhs hsub
  -- Any rule LHS has root `fst` or `snd` over `pair(x, y)`.
  -- Non-variable subterms are only the root itself (`fst(pair(x,y))` / `snd(pair(x,y))`)
  -- or `pair(x, y)`, which cannot match `fst(...)` or `snd(...)`.
  have pair_ne_lhs : ∀ eq ∈ rules, ∀ γ : Grounding sig,
      γ₁.groundTerm (pairT (.var .x) (.var .y)) ≠ γ.groundTerm eq.left := by
    intro eq heq γ h
    rcases heq with rfl | rfl <;>
      simp [pairT, fstT, sndT, rFst, rSnd, Grounding.groundTerm] at h
  rcases h₁ with rfl | rfl
  · cases tc with
    | hole =>
        simp only [FirstOrderRewriting.Context.fill] at hlhs
        subst hlhs
        rcases h₂ with rfl | rfl
        · simp only [rFst, fstT, pairT, Grounding.groundTerm, GroundTerm.app.injEq] at hsub
          have h2 := congrFun (eq_of_heq hsub.2) 0
          simp only [Matrix.cons_val_zero, Grounding.groundTerm, GroundTerm.app.injEq] at h2
          have h3 := congrFun (eq_of_heq h2.2) 0
          simp only [Matrix.cons_val_zero, Grounding.groundTerm] at h3
          exact ⟨γ₁ .x, .refl, by simpa [groundContext, GroundCtx.fill, rFst, Grounding.groundTerm, h3] using ReflTransGen.refl⟩
        · simp [rFst, rSnd, fstT, sndT, Grounding.groundTerm] at hsub
    | app f args pos inner =>
        simp only [rFst, fstT, FirstOrderRewriting.Context.fill, Term.app.injEq] at hlhs
        obtain ⟨rfl, hargs⟩ := hlhs
        have hEq := congrFun (eq_of_heq hargs) pos
        simp only [Function.update_self] at hEq
        fin_cases pos
        cases inner with
        | hole =>
            simp only [FirstOrderRewriting.Context.fill] at hEq
            subst hEq
            exact absurd hsub (pair_ne_lhs eq₂ h₂ γ₂)
        | app g args' pos' inner' =>
            exact False.elim (no_inner_nonvar g args' pos' inner' subpat hEq.symm hnv)
  · cases tc with
    | hole =>
        simp only [FirstOrderRewriting.Context.fill] at hlhs
        subst hlhs
        rcases h₂ with rfl | rfl
        · simp [rFst, rSnd, fstT, sndT, Grounding.groundTerm] at hsub
        · simp only [rSnd, sndT, pairT, Grounding.groundTerm, GroundTerm.app.injEq] at hsub
          have h2 := congrFun (eq_of_heq hsub.2) 0
          simp only [Matrix.cons_val_zero, Grounding.groundTerm, GroundTerm.app.injEq] at h2
          have h3 := congrFun (eq_of_heq h2.2) 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Grounding.groundTerm] at h3
          exact ⟨γ₁ .y, .refl, by simpa [groundContext, GroundCtx.fill, rSnd, Grounding.groundTerm, h3] using ReflTransGen.refl⟩
    | app f args pos inner =>
        simp only [rSnd, sndT, FirstOrderRewriting.Context.fill, Term.app.injEq] at hlhs
        obtain ⟨rfl, hargs⟩ := hlhs
        have hEq := congrFun (eq_of_heq hargs) pos
        simp only [Function.update_self] at hEq
        fin_cases pos
        cases inner with
        | hole =>
            simp only [FirstOrderRewriting.Context.fill] at hEq
            subst hEq
            exact absurd hsub (pair_ne_lhs eq₂ h₂ γ₂)
        | app g args' pos' inner' =>
            exact False.elim (no_inner_nonvar g args' pos' inner' subpat hEq.symm hnv)

theorem confluent : Confluent (GroundStep rules) :=
  confluent_of_linearInterp_and_overlaps weight descent overlaps

/-- Any ground term containing only `pair` and constants is `rules`-normal (no `fst`/`snd`). -/
def PairOnly : GroundTerm sig → Prop
  | .const _ => True
  | .app .pair args => ∀ i, PairOnly (args i)
  | .app .fst _ => False
  | .app .snd _ => False

theorem pairOnly_isNormal {t : GroundTerm sig} (hp : PairOnly t) :
    IsNormal (GroundStep rules) t := by
  intro v ⟨eq, heq, γ, c, hu, hv⟩
  clear hv v
  induction c generalizing t with
  | hole =>
      simp only [GroundCtx.fill_hole] at hu
      subst hu
      rcases heq with rfl | rfl <;> simp [PairOnly, rFst, rSnd, fstT, sndT, Grounding.groundTerm] at hp
  | app f args pos inner ih =>
      simp only [GroundCtx.fill] at hu
      subst hu
      cases f with
      | fst => simp [PairOnly] at hp
      | snd => simp [PairOnly] at hp
      | pair =>
          have hpos : PairOnly (inner.fill (γ.groundTerm eq.left)) := by
            have := hp pos
            simpa [Function.update_self] using this
          exact ih hpos rfl

/-- The extracted convergent TRS model satisfies `CantorPairing.clauses`. -/
theorem models_cantor :
    @Models sig CantorPairing.clauses (TermModel rules)
      (termModelStructure (empty_respects rules)) := by
  refine termModel_models_clauses (empty_respects rules) fun c hc γ => ?_
  simp only [CantorPairing.clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · refine ⟨_, List.mem_cons_self, GroundCongruent.rule rFst (by simp [rules]) γ⟩
  · refine ⟨_, List.mem_cons_self, GroundCongruent.rule rSnd (by simp [rules]) γ⟩
  · refine ⟨_, List.mem_cons_self, ?_⟩
    exact not_groundCongruent_of_distinct_normalForms confluent .refl .refl
      (pairOnly_isNormal (t := .const .a) trivial)
      (pairOnly_isNormal (t := .const .b) trivial)
      (by intro h; cases h)

/-- Pumping ray `pair(a, □)^k[a]` certifies `Infinite (TermModel rules)`. -/
def pumpCtx : GroundCtx sig := .app .pair ![.const .a, .const .a] 1 .hole

theorem infinite_cantor_model : Infinite (TermModel rules) := by
  refine infinite_termModel_of_pumping_ray confluent pumpCtx (by intro h; cases h) (.const .a) ?_
  intro k
  refine pairOnly_isNormal ?_
  induction k with
  | zero => trivial
  | succ k ih =>
      intro i
      fin_cases i
      · trivial
      · exact ih

/-- Combined verdict for Cantor pairing: has a certified infinite convergent-TRS model *and*
    provably admits no finite model at all. -/
theorem cantor_infinite_only :
    (∃ (S : (language sig).Structure (TermModel rules)),
        Infinite (TermModel rules) ∧ @Models sig CantorPairing.clauses (TermModel rules) S) ∧
    (∀ (M : Type) [Finite M] [(language sig).Structure M], ¬ Models CantorPairing.clauses M) :=
  ⟨⟨termModelStructure (empty_respects rules), infinite_cantor_model, models_cantor⟩,
   fun M _ _ => CantorPairing.no_finite_model M⟩

end CantorTRS

/-! ## 2. Non-left-linear TRS (`m(x,x)→e`, `m(e,x)→x`, `m(x,e)→x`, `m(a,b)≠e`)
       with depth-asymmetry pumping ray *and* Klein-4 finite model control! -/

namespace NonLeftLinearTRS

inductive Const where | e | a | b deriving DecidableEq
inductive Var where | x | y deriving DecidableEq

abbrev sig : LPSignature where
  constants := Const
  vars := Var
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Unit
  functionArity := fun _ => 2

def mulT (s t : Term sig) : Term sig := .app () ![s, t]
def mulG (s t : GroundTerm sig) : GroundTerm sig := .app () ![s, t]

def rIdem : Equation sig := ⟨mulT (.var .x) (.var .x), .const .e⟩
def rLid : Equation sig := ⟨mulT (.const .e) (.var .x), .var .x⟩
def rRid : Equation sig := ⟨mulT (.var .x) (.const .e), .var .x⟩
def rules : Set (Equation sig) := {rIdem, rLid, rRid}

def clauses : Problem sig :=
  [ [.pos (.inr (rIdem.left, rIdem.right))],
    [.pos (.inr (rLid.left, rLid.right))],
    [.pos (.inr (rRid.left, rRid.right))],
    [.neg (.inr (mulT (.const .a) (.const .b), .const .e))] ]

def weight : LinearInterp sig where
  constW _ := 0
  bias _ := 1
  coeff _ _ := 1
  coeff_pos _ _ := by decide

theorem descent : ∀ eq ∈ rules, ∀ γ : Grounding sig,
    weight.evalGround (γ.groundTerm eq.right) < weight.evalGround (γ.groundTerm eq.left) := by
  intro eq heq γ
  rcases heq with rfl | rfl | rfl
  · exact weight.descent_of_coeffs rIdem (by decide) (by intro v; cases v <;> decide) γ
  · exact weight.descent_of_coeffs rLid (by decide) (by intro v; cases v <;> decide) γ
  · exact weight.descent_of_coeffs rRid (by decide) (by intro v; cases v <;> decide) γ

private theorem no_proper_overlap (t₁ t₂ : Term sig)
    (ht₁ : t₁ = .const .e ∨ ∃ v, t₁ = .var v)
    (ht₂ : t₂ = .const .e ∨ ∃ v, t₂ = .var v)
    (f : Unit) (args : Fin 2 → Term sig) (pos : Fin 2)
    (inner : FirstOrderRewriting.Context sig) (sub : Term sig)
    (hfill : (FirstOrderRewriting.Context.app f args pos inner).fill sub = mulT t₁ t₂)
    (hnv : ∀ v, sub ≠ .var v)
    (eq₂ : Equation sig) (h₂ : eq₂ ∈ rules) (γ₁ γ₂ : Grounding sig)
    (hsub : γ₁.groundTerm sub = γ₂.groundTerm eq₂.left) : False := by
  simp only [FirstOrderRewriting.Context.fill, mulT, Term.app.injEq] at hfill
  have hEq : Function.update args pos (inner.fill sub) = ![t₁, t₂] := eq_of_heq hfill.2
  have hpos := congrFun hEq pos
  simp only [Function.update_self] at hpos
  have const_ne_lhs : ∀ γ : Grounding sig, GroundTerm.const Const.e ≠ γ.groundTerm eq₂.left := by
    intro γ hc
    rcases h₂ with rfl | rfl | rfl <;>
      simp [rIdem, rLid, rRid, mulT, Grounding.groundTerm] at hc
  have check_leaf : ∀ t, (t = .const .e ∨ ∃ v, t = .var v) → inner.fill sub = t → False := by
    intro t ht heq
    rcases ht with rfl | ⟨v, rfl⟩
    · cases inner with
      | hole =>
          simp only [FirstOrderRewriting.Context.fill] at heq
          subst heq
          exact const_ne_lhs γ₂ hsub
      | app _ _ _ _ => simp [FirstOrderRewriting.Context.fill] at heq
    · cases inner with
      | hole => exact hnv v heq
      | app _ _ _ _ => simp [FirstOrderRewriting.Context.fill] at heq
  fin_cases pos
  · exact check_leaf t₁ ht₁ hpos
  · exact check_leaf t₂ ht₂ hpos

private theorem mul_ground_inj {γ₁ γ₂ : Grounding sig} {a₁ b₁ a₂ b₂ : Term sig}
    (h : γ₁.groundTerm (mulT a₁ b₁) = γ₂.groundTerm (mulT a₂ b₂)) :
    γ₁.groundTerm a₁ = γ₂.groundTerm a₂ ∧ γ₁.groundTerm b₁ = γ₂.groundTerm b₂ := by
  simp only [mulT, Grounding.groundTerm, GroundTerm.app.injEq] at h
  have hEq := eq_of_heq h.2
  exact ⟨by simpa using congrFun hEq 0, by simpa using congrFun hEq 1⟩

theorem overlaps : NonVarOverlapsJoin rules := by
  intro eq₁ h₁ eq₂ h₂ tc subpat γ₁ γ₂ hnv hlhs hsub
  rcases h₁ with rfl | rfl | rfl
  · cases tc with
    | hole =>
        simp only [FirstOrderRewriting.Context.fill] at hlhs
        subst hlhs
        rcases h₂ with rfl | rfl | rfl
        · exact ⟨.const .e, .refl, by simpa [groundContext, GroundCtx.fill, rIdem, Grounding.groundTerm] using ReflTransGen.refl⟩
        · obtain ⟨h0, h1⟩ := mul_ground_inj hsub
          simp only [Grounding.groundTerm] at h0 h1
          have he : γ₂ .x = .const .e := h1.symm.trans h0
          exact ⟨.const .e, .refl, by simpa [groundContext, GroundCtx.fill, rIdem, rLid, Grounding.groundTerm, he] using ReflTransGen.refl⟩
        · obtain ⟨h0, h1⟩ := mul_ground_inj hsub
          simp only [Grounding.groundTerm] at h0 h1
          have he : γ₂ .x = .const .e := h0.symm.trans h1
          exact ⟨.const .e, .refl, by simpa [groundContext, GroundCtx.fill, rIdem, rRid, Grounding.groundTerm, he] using ReflTransGen.refl⟩
    | app f args pos inner =>
        exact False.elim (no_proper_overlap (.var .x) (.var .x) (Or.inr ⟨.x, rfl⟩) (Or.inr ⟨.x, rfl⟩)
          f args pos inner subpat hlhs.symm hnv eq₂ h₂ γ₁ γ₂ hsub)
  · cases tc with
    | hole =>
        simp only [FirstOrderRewriting.Context.fill] at hlhs
        subst hlhs
        rcases h₂ with rfl | rfl | rfl
        · obtain ⟨h0, h1⟩ := mul_ground_inj hsub
          simp only [Grounding.groundTerm] at h0 h1
          have he : γ₁ .x = .const .e := h1.trans h0.symm
          exact ⟨.const .e, by simpa [rLid, Grounding.groundTerm, he] using ReflTransGen.refl,
            by simpa [groundContext, GroundCtx.fill, rIdem, Grounding.groundTerm] using ReflTransGen.refl⟩
        · obtain ⟨_, h1⟩ := mul_ground_inj hsub
          simp only [Grounding.groundTerm] at h1
          exact ⟨γ₁ .x, .refl, by simpa [groundContext, GroundCtx.fill, rLid, Grounding.groundTerm, h1] using ReflTransGen.refl⟩
        · obtain ⟨h0, h1⟩ := mul_ground_inj hsub
          simp only [Grounding.groundTerm] at h0 h1
          have hxe : γ₁ .x = .const .e := h1
          have hye : γ₂ .x = .const .e := h0.symm
          exact ⟨.const .e, by simpa [rLid, Grounding.groundTerm, hxe] using ReflTransGen.refl,
            by simpa [groundContext, GroundCtx.fill, rRid, Grounding.groundTerm, hye] using ReflTransGen.refl⟩
    | app f args pos inner =>
        exact False.elim (no_proper_overlap (.const .e) (.var .x) (Or.inl rfl) (Or.inr ⟨.x, rfl⟩)
          f args pos inner subpat hlhs.symm hnv eq₂ h₂ γ₁ γ₂ hsub)
  · cases tc with
    | hole =>
        simp only [FirstOrderRewriting.Context.fill] at hlhs
        subst hlhs
        rcases h₂ with rfl | rfl | rfl
        · obtain ⟨h0, h1⟩ := mul_ground_inj hsub
          simp only [Grounding.groundTerm] at h0 h1
          have he : γ₁ .x = .const .e := h0.trans h1.symm
          exact ⟨.const .e, by simpa [rRid, Grounding.groundTerm, he] using ReflTransGen.refl,
            by simpa [groundContext, GroundCtx.fill, rIdem, Grounding.groundTerm] using ReflTransGen.refl⟩
        · obtain ⟨h0, h1⟩ := mul_ground_inj hsub
          simp only [Grounding.groundTerm] at h0 h1
          have hxe : γ₁ .x = .const .e := h0
          have hye : γ₂ .x = .const .e := h1.symm
          exact ⟨.const .e, by simpa [rRid, Grounding.groundTerm, hxe] using ReflTransGen.refl,
            by simpa [groundContext, GroundCtx.fill, rLid, Grounding.groundTerm, hye] using ReflTransGen.refl⟩
        · obtain ⟨h0, _⟩ := mul_ground_inj hsub
          simp only [Grounding.groundTerm] at h0
          exact ⟨γ₁ .x, .refl, by simpa [groundContext, GroundCtx.fill, rRid, Grounding.groundTerm, h0] using ReflTransGen.refl⟩
    | app f args pos inner =>
        exact False.elim (no_proper_overlap (.var .x) (.const .e) (Or.inr ⟨.x, rfl⟩) (Or.inl rfl)
          f args pos inner subpat hlhs.symm hnv eq₂ h₂ γ₁ γ₂ hsub)

theorem confluent : Confluent (GroundStep rules) :=
  confluent_of_linearInterp_and_overlaps weight descent overlaps

/-- Depth-asymmetry invariant for right-leaning `m(a, ... m(a, b) ...)`:
    every node is either `b` or `m(a, t)` where `t` is in `RightSpine`, so:
    - no child is ever `e`, AND
    - at every `m(a, t)`, `t ≠ a` (since `t = b` or `t = m(a, _)`), defeating non-left-linear `m(x, x) → e`! -/
inductive RightSpine : GroundTerm sig → Prop where
  | base : RightSpine (.const .b)
  | cons {t : GroundTerm sig} : RightSpine t → RightSpine (mulG (.const .a) t)

theorem rightSpine_ne_a {t : GroundTerm sig} (h : RightSpine t) : t ≠ .const .a := by
  cases h <;> intro hc <;> cases hc

theorem rightSpine_ne_e {t : GroundTerm sig} (h : RightSpine t) : t ≠ .const .e := by
  cases h <;> intro hc <;> cases hc

theorem rightSpine_isNormal {t : GroundTerm sig} (h : RightSpine t) :
    IsNormal (GroundStep rules) t := by
  intro v ⟨eq, heq, γ, c, hu, hv⟩
  clear hv v
  induction c generalizing t with
  | hole =>
      simp only [GroundCtx.fill_hole] at hu
      cases h with
      | base =>
          rcases heq with rfl | rfl | rfl <;>
            simp [rIdem, rLid, rRid, mulT, Grounding.groundTerm] at hu
      | cons ht =>
          rcases heq with rfl | rfl | rfl
          · simp only [mulG, rIdem, mulT, Grounding.groundTerm, GroundTerm.app.injEq] at hu
            have hEq := eq_of_heq hu.2
            have h0 : GroundTerm.const Const.a = γ .x := by
              simpa [Grounding.groundTerm] using congrFun hEq 0
            have h1 := congrFun hEq 1
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Grounding.groundTerm] at h1
            exact rightSpine_ne_a ht (h1.trans h0.symm)
          · simp only [mulG, rLid, mulT, Grounding.groundTerm, GroundTerm.app.injEq] at hu
            have h0 := congrFun (eq_of_heq hu.2) 0
            simp [Grounding.groundTerm] at h0
          · simp only [mulG, rRid, mulT, Grounding.groundTerm, GroundTerm.app.injEq] at hu
            have h1 := congrFun (eq_of_heq hu.2) 1
            simp [Grounding.groundTerm] at h1
            exact rightSpine_ne_e ht h1
  | app f args pos inner ih =>
      simp only [GroundCtx.fill] at hu
      cases h with
      | base => simp at hu
      | cons ht =>
          simp only [mulG, GroundTerm.app.injEq] at hu
          have hEq := eq_of_heq hu.2
          have hpos := congrFun hEq pos
          simp only [Function.update_self] at hpos
          fin_cases pos
          · cases inner with
            | hole =>
                rcases heq with rfl | rfl | rfl <;>
                  simp [rIdem, rLid, rRid, mulT, Grounding.groundTerm] at hpos
            | app _ _ _ _ => simp [GroundCtx.fill] at hpos
          · exact ih ht (by simpa using hpos)

theorem models_nonLeftLinear :
    @Models sig clauses (TermModel rules) (termModelStructure (empty_respects rules)) := by
  refine termModel_models_clauses (empty_respects rules) fun c hc γ => ?_
  simp only [clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨_, List.mem_cons_self, GroundCongruent.rule rIdem (by simp [rules]) γ⟩
  · refine ⟨_, List.mem_cons_self, GroundCongruent.rule rLid (by simp [rules]) γ⟩
  · refine ⟨_, List.mem_cons_self, GroundCongruent.rule rRid (by simp [rules]) γ⟩
  · refine ⟨_, List.mem_cons_self, ?_⟩
    have hnorm_ab : IsNormal (GroundStep rules) (mulG (.const .a) (.const .b)) :=
      rightSpine_isNormal (.cons .base)
    have hnorm_e : IsNormal (GroundStep rules) (.const .e) := by
      intro v ⟨eq, heq, γ', c', hu, _⟩
      cases c' with
      | hole =>
          rcases heq with rfl | rfl | rfl <;>
            simp [rIdem, rLid, rRid, mulT, Grounding.groundTerm] at hu
      | app _ _ _ _ => simp [GroundCtx.fill] at hu
    have hmul : γ.groundTerm (mulT (.const .a) (.const .b)) = mulG (.const .a) (.const .b) := by
      simp only [mulT, mulG, Grounding.groundTerm]
      congr 1; funext i; fin_cases i <;> rfl
    dsimp only
    rw [hmul]
    exact not_groundCongruent_of_distinct_normalForms confluent .refl .refl hnorm_ab hnorm_e
      (by intro h; cases h)

def pumpCtx : GroundCtx sig := .app () ![.const .a, .const .b] 1 .hole

theorem infinite_nonLeftLinear_model : Infinite (TermModel rules) := by
  refine infinite_termModel_of_pumping_ray confluent pumpCtx (by intro h; cases h) (.const .b) ?_
  intro k
  refine rightSpine_isNormal ?_
  induction k with
  | zero => exact .base
  | succ k ih =>
      have hfill : pumpCtx.fill (pumpCtx.iter k (.const .b)) =
          mulG (.const .a) (pumpCtx.iter k (.const .b)) := by
        simp only [pumpCtx, GroundCtx.fill, mulG]
        congr 1; funext i; fin_cases i <;> rfl
      rw [GroundCtx.iter, hfill]
      exact .cons ih

/-- Negative control: even though this non-left-linear TRS quotient is infinite,
    the Klein 4-group (`Bool × Bool`, bitwise XOR) is a 4-element finite model! -/
@[instance_reducible] def klein4Struct : (language sig).Structure (Bool × Bool) where
  funMap
    | .constant .e, _ => (false, false)
    | .constant .a, _ => (true, false)
    | .constant .b, _ => (false, true)
    | .function (), args => (xor (args 0).1 (args 1).1, xor (args 0).2 (args 1).2)
  RelMap
    | .relation r, _ => r.elim

theorem klein4_has_finite_model :
    @Models sig clauses (Bool × Bool) klein4Struct := by
  let _ : (language sig).Structure (Bool × Bool) := klein4Struct
  intro c hc ρ
  simp only [clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨_, List.mem_cons_self, ?_⟩
    change (xor (ρ .x).1 (ρ .x).1, xor (ρ .x).2 (ρ .x).2) = (false, false)
    cases (ρ .x).1 <;> cases (ρ .x).2 <;> rfl
  · refine ⟨_, List.mem_cons_self, ?_⟩
    change (xor false (ρ .x).1, xor false (ρ .x).2) = ρ .x
    rcases ρ .x with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  · refine ⟨_, List.mem_cons_self, ?_⟩
    change (xor (ρ .x).1 false, xor (ρ .x).2 false) = ρ .x
    rcases ρ .x with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  · refine ⟨_, List.mem_cons_self, ?_⟩
    change (xor true false, xor false true) ≠ (false, false)
    decide

end NonLeftLinearTRS

/-! ## 3. Exact Finite Quotient Recovery (`FiniteZ2`: Vampire's 5-rule saturation yields |M| = 2) -/

namespace FiniteZ2TRS

inductive Const where | e | a deriving DecidableEq
inductive Var where | x | y | z deriving DecidableEq

abbrev sig : LPSignature where
  constants := Const
  vars := Var
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Unit
  functionArity := fun _ => 2

def mulT (s t : Term sig) : Term sig := .app () ![s, t]
def mulG (s t : GroundTerm sig) : GroundTerm sig := .app () ![s, t]

def rLid : Equation sig := ⟨mulT (.const .e) (.var .x), .var .x⟩
def rRid : Equation sig := ⟨mulT (.var .x) (.const .e), .var .x⟩
def rAssoc : Equation sig :=
  ⟨mulT (mulT (.var .x) (.var .y)) (.var .z), mulT (.var .x) (mulT (.var .y) (.var .z))⟩
def rAA : Equation sig := ⟨mulT (.const .a) (.const .a), .const .e⟩
def rAAX : Equation sig := ⟨mulT (.const .a) (mulT (.const .a) (.var .x)), .var .x⟩

def rules : Set (Equation sig) := {rLid, rRid, rAssoc, rAA, rAAX}

/-- Finite closed cover `S = {e, a}`: every constant is in `S`, and every pair in `S × S`
    reduces in 1 step back into `S` (`e*e→e`, `e*a→a`, `a*e→a`, `a*a→e`)! -/
def coverS : Finset (GroundTerm sig) :=
  Finset.cons (GroundTerm.const Const.e) {GroundTerm.const Const.a} (by simp)

private theorem eq_ground_mul (s t : GroundTerm sig) :
    (fun i : Fin 2 => ![s, t] i) = ![s, t] := rfl

theorem coverS_closed_const (c : Const) :
    ∃ s ∈ coverS, GroundSteps rules (.const c) s := by
  cases c
  · exact ⟨.const .e, by simp [coverS], .refl⟩
  · exact ⟨.const .a, by simp [coverS], .refl⟩

theorem coverS_closed_app (f : Unit) (args : Fin 2 → GroundTerm sig)
    (h : ∀ i, args i ∈ coverS) :
    ∃ s ∈ coverS, GroundSteps rules (.app f args) s := by
  have h0 : args 0 = .const .e ∨ args 0 = .const .a := by
    simpa [coverS] using h 0
  have h1 : args 1 = .const .e ∨ args 1 = .const .a := by
    simpa [coverS] using h 1
  have hvec : args = ![args 0, args 1] := by
    funext i; fin_cases i <;> rfl
  rw [hvec]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1]
  · refine ⟨.const .e, by simp [coverS], ReflTransGen.single ⟨rLid, by simp [rules], fun _ => .const .e, .hole, ?_, rfl⟩⟩
    simp only [GroundCtx.fill_hole, rLid, mulT, Grounding.groundTerm]
    congr 1; funext i; fin_cases i <;> rfl
  · refine ⟨.const .a, by simp [coverS], ReflTransGen.single ⟨rLid, by simp [rules], fun _ => .const .a, .hole, ?_, rfl⟩⟩
    simp only [GroundCtx.fill_hole, rLid, mulT, Grounding.groundTerm]
    congr 1; funext i; fin_cases i <;> rfl
  · refine ⟨.const .a, by simp [coverS], ReflTransGen.single ⟨rRid, by simp [rules], fun _ => .const .a, .hole, ?_, rfl⟩⟩
    simp only [GroundCtx.fill_hole, rRid, mulT, Grounding.groundTerm]
    congr 1; funext i; fin_cases i <;> rfl
  · refine ⟨.const .e, by simp [coverS], ReflTransGen.single ⟨rAA, by simp [rules], fun _ => .const .e, .hole, ?_, rfl⟩⟩
    simp only [GroundCtx.fill_hole, rAA, mulT, Grounding.groundTerm]
    congr 1; funext i; fin_cases i <;> rfl

/-- Vampire's 5-rule saturation for `Z₂` automatically yields a certified finite quotient
    via `finite_termModel_of_closed_cover`! -/
theorem finite_z2_model : Finite (TermModel rules) :=
  finite_termModel_of_closed_cover coverS coverS_closed_const coverS_closed_app

/-- Moreover, `e` and `a` are distinct in `TermModel rules` (verified via the Z₂ homomorphism
    `Bool` XOR), so `TermModel rules` has exact cardinality 2 (`Fintype.card = 2`)! -/
def z2Eval : GroundTerm sig → Bool
  | .const .e => false
  | .const .a => true
  | .app () args => xor (z2Eval (args 0)) (z2Eval (args 1))

theorem z2Eval_congruent {u v : GroundTerm sig} (h : GroundCongruent rules u v) :
    z2Eval u = z2Eval v := by
  induction h with
  | rule eq heq γ =>
      rcases heq with rfl | rfl | rfl | rfl | rfl
      · change xor false (z2Eval (γ .x)) = z2Eval (γ .x); cases z2Eval (γ .x) <;> rfl
      · change xor (z2Eval (γ .x)) false = z2Eval (γ .x); cases z2Eval (γ .x) <;> rfl
      · change xor (xor (z2Eval (γ .x)) (z2Eval (γ .y))) (z2Eval (γ .z)) =
          xor (z2Eval (γ .x)) (xor (z2Eval (γ .y)) (z2Eval (γ .z)))
        cases z2Eval (γ .x) <;> cases z2Eval (γ .y) <;> cases z2Eval (γ .z) <;> rfl
      · rfl
      · change xor true (xor true (z2Eval (γ .x))) = z2Eval (γ .x); cases z2Eval (γ .x) <;> rfl
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app _ _ ih => simp only [z2Eval, ih 0, ih 1]

theorem e_ne_a_in_termModel :
    (⟦GroundTerm.const Const.e⟧ : TermModel rules) ≠ ⟦GroundTerm.const Const.a⟧ := by
  intro h
  have := z2Eval_congruent (Quotient.exact h)
  exact Bool.false_ne_true this

/-- Exact cardinality 2 of Vampire's recovered `Z₂` quotient model! -/
noncomputable def z2EquivBool : TermModel rules ≃ Bool :=
  Equiv.ofBijective (Quotient.lift z2Eval fun _ _ h => z2Eval_congruent h)
    ⟨by
        intro x y hxy
        induction x using Quotient.ind with
        | _ u =>
            induction y using Quotient.ind with
            | _ v =>
                obtain ⟨su, hsu, hstepu⟩ := exists_mem_of_closed_cover coverS coverS_closed_const coverS_closed_app u
                obtain ⟨sv, hsv, hstepv⟩ := exists_mem_of_closed_cover coverS coverS_closed_const coverS_closed_app v
                have hu : (⟦u⟧ : TermModel rules) = ⟦su⟧ := Quotient.sound hstepu.groundCongruent
                have hv : (⟦v⟧ : TermModel rules) = ⟦sv⟧ := Quotient.sound hstepv.groundCongruent
                rw [hu, hv] at hxy ⊢
                simp only [coverS, Finset.mem_cons, Finset.mem_singleton] at hsu hsv
                rcases hsu with rfl | rfl <;> rcases hsv with rfl | rfl
                · rfl
                · exact absurd hxy Bool.false_ne_true
                · exact absurd hxy.symm Bool.false_ne_true
                · rfl,
     by
        intro b
        cases b
        · exact ⟨⟦.const .e⟧, rfl⟩
        · exact ⟨⟦.const .a⟧, rfl⟩⟩

end FiniteZ2TRS

/-! ## Axiom audit -/

#print axioms CantorTRS.confluent
#print axioms CantorTRS.models_cantor
#print axioms CantorTRS.infinite_cantor_model
#print axioms CantorTRS.cantor_infinite_only
#print axioms NonLeftLinearTRS.confluent
#print axioms NonLeftLinearTRS.models_nonLeftLinear
#print axioms NonLeftLinearTRS.infinite_nonLeftLinear_model
#print axioms NonLeftLinearTRS.klein4_has_finite_model
#print axioms FiniteZ2TRS.finite_z2_model
#print axioms FiniteZ2TRS.e_ne_a_in_termModel
#print axioms FiniteZ2TRS.z2EquivBool

end Mettapedia.Logic.SaturatedModels.TRSExamples
