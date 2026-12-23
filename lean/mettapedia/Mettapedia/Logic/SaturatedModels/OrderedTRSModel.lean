module

public import Mettapedia.Logic.SaturatedModels.ConvergentTRSModel
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.FinCases

/-!
# Ground-Ordered and AC Term-Rewriting Models (Solving Unorientable Saturations)

Plain term rewriting requires every rule `l → r` to orient uniformly (`lσ ≻ rσ` for all `σ`),
which is impossible for permutative and symmetric equations such as commutativity
`m(x, y) = m(y, x)` or AC left-commutativity `m(x, m(y, z)) = m(y, m(x, z))`.

Following Hsiang–Rusinowitch and Bachmair–Ganzinger ordered rewriting, we equip ground terms
with a **total, well-founded, context-compatible strict order** (`TotalGroundOrder σ`) and
orient every ground instance of every equation `eq ∈ E` in whichever direction strictly
descends in `lt`:
- **Automatic termination** (`groundOrderedStep_accessible`): holds unconditionally for *any*
  equation set `E` (including commutativity, AC, and arbitrary permutative laws).
- **Exact congruence coincidence** (`groundCongruent_iff_eqvGen_orderedStep`): trichotomy of
  `lt` guarantees that `EqvGen (GroundOrderedStep E O)` equals `GroundCongruent E`.
- **Trichotomy variable-overlap lemma** (`orderedLocalConfluent_of_nonVarOverlaps`): even for
  unorientable, non-left-linear equations, both disjoint redexes *and* variable overlaps join
  automatically — when rewriting inside a variable flips the orientation of `γ(l)` vs `γ(r)`,
  trichotomy fires the reverse direction (or hits equality) to close the diamond!
- **Convergence & quotient model** (`orderedConfluent_of_overlaps`,
  `ordered_diseq_of_distinct_normalForms`, `ordered_termModel_equiv_closed_normal_cover`,
  `ordered_infinite_termModel_of_pumping_ray`): transfers all finite-cover and pumping-ray
  cardinality certificates directly to ground-ordered & AC saturations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.Ordered

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open _root_.Relation (ReflTransGen EqvGen Join)

universe u v

variable {σ : LPSignature.{u, u, v, u}}

/-! ## Total, well-founded, context-compatible ground simplification orders -/

/-- A strict total well-founded order on ground terms compatible with ground contexts
    (subsuming ground KBO, ground LPO with total precedence, and pairing interpretations). -/
structure TotalGroundOrder (σ : LPSignature.{u, u, v, u}) where
  lt : GroundTerm σ → GroundTerm σ → Prop
  wf : WellFounded lt
  irrefl : ∀ t, ¬ lt t t
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  trich : ∀ a b, a = b ∨ lt a b ∨ lt b a
  ctx_mono : ∀ (c : GroundCtx σ) {u v}, lt u v → lt (c.fill u) (c.fill v)

theorem TotalGroundOrder.asymm (O : TotalGroundOrder σ) {a b : GroundTerm σ}
    (hab : O.lt a b) : ¬ O.lt b a :=
  fun hba => O.irrefl a (O.trans hab hba)

/-- Symmetric closure of an equation set `E`: contains both `l = r` and `r = l`. -/
def symEqs (E : Set (Equation σ)) : Set (Equation σ) :=
  { eq | eq ∈ E ∨ ⟨eq.right, eq.left⟩ ∈ E }

theorem mem_symEqs_left {E : Set (Equation σ)} {eq : Equation σ} (h : eq ∈ E) :
    eq ∈ symEqs E := Or.inl h

theorem mem_symEqs_flip {E : Set (Equation σ)} {eq : Equation σ} (h : eq ∈ symEqs E) :
    ⟨eq.right, eq.left⟩ ∈ symEqs E := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

/-! ## Ground-ordered rewriting -/

/-- One ground-ordered rewrite step under `E` and `O`: applies an equation of `E` in
    whichever direction strictly descends in `O.lt`. -/
def GroundOrderedStep (E : Set (Equation σ)) (O : TotalGroundOrder σ)
    (u v : GroundTerm σ) : Prop :=
  ∃ eq ∈ symEqs E, ∃ (γ : Grounding σ) (c : GroundCtx σ),
    O.lt (γ.groundTerm eq.right) (γ.groundTerm eq.left) ∧
    u = c.fill (γ.groundTerm eq.left) ∧
    v = c.fill (γ.groundTerm eq.right)

abbrev GroundOrderedSteps (E : Set (Equation σ)) (O : TotalGroundOrder σ) :
    GroundTerm σ → GroundTerm σ → Prop :=
  ReflTransGen (GroundOrderedStep E O)

abbrev GroundOrderedJoin (E : Set (Equation σ)) (O : TotalGroundOrder σ) :
    GroundTerm σ → GroundTerm σ → Prop :=
  Join (GroundOrderedSteps E O)

theorem GroundOrderedStep.lt {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    {u v : GroundTerm σ} (step : GroundOrderedStep E O u v) : O.lt v u := by
  obtain ⟨eq, _, γ, c, hlt, rfl, rfl⟩ := step
  exact O.ctx_mono c hlt

/-- **Automatic termination**: ground-ordered rewriting terminates for *every* equation set `E`,
    including commutativity, AC, and arbitrary permutative laws. -/
theorem groundOrderedStep_accessible (E : Set (Equation σ)) (O : TotalGroundOrder σ) :
    ∀ t : GroundTerm σ, Acc (fun v u => GroundOrderedStep E O u v) t := fun t =>
  Subrelation.accessible (r := O.lt) (fun step => step.lt) (O.wf.apply t)

theorem GroundOrderedStep.root {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    {eq : Equation σ} (heq : eq ∈ symEqs E) (γ : Grounding σ)
    (hlt : O.lt (γ.groundTerm eq.right) (γ.groundTerm eq.left)) :
    GroundOrderedStep E O (γ.groundTerm eq.left) (γ.groundTerm eq.right) :=
  ⟨eq, heq, γ, .hole, hlt, rfl, rfl⟩

theorem GroundOrderedStep.ctx {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    {u v : GroundTerm σ} (step : GroundOrderedStep E O u v) (c : GroundCtx σ) :
    GroundOrderedStep E O (c.fill u) (c.fill v) := by
  obtain ⟨eq, heq, γ, d, hlt, rfl, rfl⟩ := step
  exact ⟨eq, heq, γ, c.comp d, hlt, (GroundCtx.fill_comp c d _).symm, (GroundCtx.fill_comp c d _).symm⟩

theorem GroundOrderedSteps.ctx {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    {u v : GroundTerm σ} (steps : GroundOrderedSteps E O u v) (c : GroundCtx σ) :
    GroundOrderedSteps E O (c.fill u) (c.fill v) :=
  steps.lift c.fill fun _ _ step => step.ctx c

theorem GroundOrderedJoin.ctx {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    {u v : GroundTerm σ} (join : GroundOrderedJoin E O u v) (c : GroundCtx σ) :
    GroundOrderedJoin E O (c.fill u) (c.fill v) := by
  obtain ⟨w, hu, hv⟩ := join
  exact ⟨c.fill w, hu.ctx c, hv.ctx c⟩

theorem GroundOrderedJoin.symm {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    {u v : GroundTerm σ} (join : GroundOrderedJoin E O u v) :
    GroundOrderedJoin E O v u := by
  obtain ⟨w, hu, hv⟩ := join
  exact ⟨w, hv, hu⟩

theorem GroundOrderedStep.app_update {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ)
    (i : Fin (σ.functionArity f)) {v : GroundTerm σ}
    (step : GroundOrderedStep E O (args i) v) :
    GroundOrderedStep E O (.app f args) (.app f (Function.update args i v)) := by
  have h := step.ctx (.app f args i .hole)
  simpa [GroundCtx.fill, Function.update_eq_self] using h

theorem GroundOrderedSteps.app_update {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ)
    (i : Fin (σ.functionArity f)) {v : GroundTerm σ}
    (steps : GroundOrderedSteps E O (args i) v) :
    GroundOrderedSteps E O (.app f args) (.app f (Function.update args i v)) := by
  have h := steps.ctx (.app f args i .hole)
  simpa [GroundCtx.fill, Function.update_eq_self] using h

theorem GroundOrderedSteps.app {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    (f : σ.functionSymbols) {left right : Fin (σ.functionArity f) → GroundTerm σ}
    (pointwise : ∀ i, GroundOrderedSteps E O (left i) (right i)) :
    GroundOrderedSteps E O (.app f left) (.app f right) :=
  relates_of_coordinate_updates
    (step := GroundOrderedSteps E O)
    (related := fun a b => GroundOrderedSteps E O (.app f a) (.app f b))
    (fun _ => .refl)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun tuple i _ h => GroundOrderedSteps.app_update f tuple i h)
    left right pointwise

/-- Simultaneous ordered rewriting inside every occurrence of a grounding substitution
    (handles both linear and non-linear terms). -/
theorem GroundOrderedSteps.groundTerm_subst {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    {γ₁ γ₂ : Grounding σ} (hγ : ∀ x, GroundOrderedSteps E O (γ₁ x) (γ₂ x)) (t : Term σ) :
    GroundOrderedSteps E O (γ₁.groundTerm t) (γ₂.groundTerm t) := by
  induction t with
  | var x => exact hγ x
  | const _ => exact .refl
  | app f ts ih => exact GroundOrderedSteps.app f ih

theorem GroundOrderedStep.groundCongruent {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    {u v : GroundTerm σ} (step : GroundOrderedStep E O u v) : GroundCongruent E u v := by
  obtain ⟨eq, heq, γ, c, _, rfl, rfl⟩ := step
  have hbase : GroundCongruent E (γ.groundTerm eq.left) (γ.groundTerm eq.right) := by
    rcases heq with h | h
    · exact .rule eq h γ
    · exact (GroundCongruent.rule ⟨eq.right, eq.left⟩ h γ).symm
  induction c with
  | hole => exact hbase
  | app symbol args pos inner ih =>
      simp only [GroundCtx.fill]
      refine .app symbol fun i => ?_
      by_cases hi : i = pos
      · subst hi; simpa [Function.update_self] using ih
      · simp [Function.update_of_ne hi]; exact .refl _

theorem GroundOrderedSteps.groundCongruent {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    {u v : GroundTerm σ} (steps : GroundOrderedSteps E O u v) : GroundCongruent E u v := by
  induction steps with
  | refl => exact .refl _
  | tail _ step ih => exact .trans ih step.groundCongruent

/-- **Exact congruence coincidence**: the equivalence closure of ground-ordered steps equals
    `GroundCongruent E`, thanks to trichotomy of `O.lt`. -/
theorem groundCongruent_iff_eqvGen_orderedStep {E : Set (Equation σ)} (O : TotalGroundOrder σ)
    {u v : GroundTerm σ} :
    GroundCongruent E u v ↔ EqvGen (GroundOrderedStep E O) u v := by
  constructor
  · intro hc
    induction hc with
    | rule eq heq γ =>
        rcases O.trich (γ.groundTerm eq.left) (γ.groundTerm eq.right) with h | h | h
        · rw [h]; exact .refl _
        · exact .symm _ _ (.rel _ _ (GroundOrderedStep.root (mem_symEqs_flip (mem_symEqs_left heq)) γ h))
        · exact .rel _ _ (GroundOrderedStep.root (mem_symEqs_left heq) γ h)
    | refl t => exact .refl t
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    | app f _ ih =>
        refine relates_of_coordinate_updates
          (step := EqvGen (GroundOrderedStep E O))
          (related := fun a b => EqvGen (GroundOrderedStep E O) (.app f a) (.app f b))
          (fun _ => .refl _)
          (fun _ _ _ h₁ h₂ => .trans _ _ _ h₁ h₂)
          (fun tuple pos _ hstep => ?_)
          _ _ ih
        have hlift : ∀ x y, EqvGen (GroundOrderedStep E O) x y →
            EqvGen (GroundOrderedStep E O)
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

/-! ## Trichotomy variable-overlap & ordered critical-pair confluence theorem -/

/-- Ordered non-variable overlaps: whenever two ground-ordered steps overlap at a non-variable
    subterm position of `eq₁.left` (with both ordering constraints satisfied!), the fork joins. -/
def OrderedNonVarOverlapsJoin (E : Set (Equation σ)) (O : TotalGroundOrder σ) : Prop :=
  ∀ eq₁ ∈ symEqs E, ∀ eq₂ ∈ symEqs E,
    ∀ (tc : FirstOrderRewriting.Context σ) (subpat : Term σ) (γ₁ γ₂ : Grounding σ),
      (∀ x, subpat ≠ .var x) →
      eq₁.left = tc.fill subpat →
      γ₁.groundTerm subpat = γ₂.groundTerm eq₂.left →
      O.lt (γ₁.groundTerm eq₁.right) (γ₁.groundTerm eq₁.left) →
      O.lt (γ₂.groundTerm eq₂.right) (γ₂.groundTerm eq₂.left) →
      GroundOrderedJoin E O (γ₁.groundTerm eq₁.right)
        ((groundContext γ₁ tc).fill (γ₂.groundTerm eq₂.right))

/-- Context split for ordered rewriting (exact analogue of `ctx_split_at_term`, handling both
    left-linear and non-left-linear variable occurrences). -/
theorem ordered_ctx_split [DecidableEq σ.vars] {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    (γ : Grounding σ) (t : Term σ) (c : GroundCtx σ) (sub : GroundTerm σ)
    (heq : c.fill sub = γ.groundTerm t) :
    (∃ (tc : FirstOrderRewriting.Context σ) (subpat : Term σ),
        (∀ x, subpat ≠ .var x) ∧
        t = tc.fill subpat ∧
        γ.groundTerm subpat = sub ∧
        ∀ w, c.fill w = (groundContext γ tc).fill w) ∨
    (∃ (x : σ.vars) (varInner : GroundCtx σ),
        γ x = varInner.fill sub ∧
        ∀ w, GroundOrderedStep E O sub w →
          GroundOrderedSteps E O (c.fill w)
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
              congr 1; funext i
              by_cases hi : i = pos
              · subst hi; simp [Function.update_self, hts]
              · simp [Function.update_of_ne hi]
            · simp only [GroundCtx.fill, groundContext]
              congr 1; funext i
              by_cases hi : i = pos
              · subst hi; simp [Function.update_self, hfill w]
              · simp [Function.update_of_ne hi, hother i hi]
          · right
            refine ⟨x, varInner, hx, fun w hstep => ?_⟩
            let γ' : Grounding σ := Function.update γ x (varInner.fill w)
            have hγstep : ∀ y, GroundOrderedSteps E O (γ y) (γ' y) := fun y => by
              by_cases hy : y = x
              · subst hy
                rw [show γ' y = varInner.fill w from Function.update_self y (varInner.fill w) γ, hx]
                exact ReflTransGen.single (hstep.ctx varInner)
              · rw [show γ' y = γ y from Function.update_of_ne hy (varInner.fill w) γ]
            simp only [GroundCtx.fill, Grounding.groundTerm]
            refine GroundOrderedSteps.app f fun i => ?_
            by_cases hi : i = pos
            · subst hi; simpa [Function.update_self, γ'] using hvar w hstep
            · simp only [Function.update_of_ne hi, hother i hi]
              exact GroundOrderedSteps.groundTerm_subst hγstep (ts i)

/-- **Trichotomy variable-overlap closure**: when an inner step changes `γ₁ x` to `γ₁' x`,
    `γ₁'(eq₁.left)` and `γ₁'(eq₁.right)` may reverse order — trichotomy of `O.lt` closes
    the diamond in ALL 3 cases (forward step, equality, or reverse step via `mem_symEqs_flip`)! -/
theorem ordered_root_vs_ctx_join [DecidableEq σ.vars] {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    (hover : OrderedNonVarOverlapsJoin E O)
    {eq₁ eq₂ : Equation σ} (h₁ : eq₁ ∈ symEqs E) (h₂ : eq₂ ∈ symEqs E)
    (γ₁ γ₂ : Grounding σ) (c₂ : GroundCtx σ)
    (hlt₁ : O.lt (γ₁.groundTerm eq₁.right) (γ₁.groundTerm eq₁.left))
    (hlt₂ : O.lt (γ₂.groundTerm eq₂.right) (γ₂.groundTerm eq₂.left))
    (hsame : γ₁.groundTerm eq₁.left = c₂.fill (γ₂.groundTerm eq₂.left)) :
    GroundOrderedJoin E O (γ₁.groundTerm eq₁.right) (c₂.fill (γ₂.groundTerm eq₂.right)) := by
  rcases ordered_ctx_split (E := E) (O := O) γ₁ eq₁.left c₂ (γ₂.groundTerm eq₂.left) hsame.symm with
    ⟨tc, subpat, hnv, hlhs, hsub, hfill⟩ | ⟨x, varInner, hx, hvar⟩
  · rw [hfill (γ₂.groundTerm eq₂.right)]
    exact hover eq₁ h₁ eq₂ h₂ tc subpat γ₁ γ₂ hnv hlhs hsub hlt₁ hlt₂
  · let w := γ₂.groundTerm eq₂.right
    let γ₁' : Grounding σ := Function.update γ₁ x (varInner.fill w)
    have hstep₂ : GroundOrderedStep E O (γ₂.groundTerm eq₂.left) w :=
      GroundOrderedStep.root h₂ γ₂ hlt₂
    have hγstep : ∀ y, GroundOrderedSteps E O (γ₁ y) (γ₁' y) := fun y => by
      by_cases hy : y = x
      · subst hy
        rw [show γ₁' y = varInner.fill w from Function.update_self y (varInner.fill w) γ₁, hx]
        exact ReflTransGen.single (hstep₂.ctx varInner)
      · rw [show γ₁' y = γ₁ y from Function.update_of_ne hy (varInner.fill w) γ₁]
    have hR : GroundOrderedSteps E O (γ₁.groundTerm eq₁.right) (γ₁'.groundTerm eq₁.right) :=
      GroundOrderedSteps.groundTerm_subst hγstep eq₁.right
    have hL : GroundOrderedSteps E O (c₂.fill w) (γ₁'.groundTerm eq₁.left) :=
      hvar w hstep₂
    rcases O.trich (γ₁'.groundTerm eq₁.left) (γ₁'.groundTerm eq₁.right) with heq | hrev | hfwd
    · exact ⟨γ₁'.groundTerm eq₁.right, hR, heq ▸ hL⟩
    · exact ⟨γ₁'.groundTerm eq₁.left,
        hR.tail (GroundOrderedStep.root (mem_symEqs_flip h₁) γ₁' hrev), hL⟩
    · exact ⟨γ₁'.groundTerm eq₁.right,
        hR, hL.tail (GroundOrderedStep.root h₁ γ₁' hfwd)⟩

/-- Full local confluence of ground-ordered rewriting from `OrderedNonVarOverlapsJoin`. -/
theorem orderedLocalConfluent_of_nonVarOverlaps [DecidableEq σ.vars] {E : Set (Equation σ)}
    {O : TotalGroundOrder σ} (hover : OrderedNonVarOverlapsJoin E O) :
    ∀ u v₁ v₂, GroundOrderedStep E O u v₁ → GroundOrderedStep E O u v₂ →
      GroundOrderedJoin E O v₁ v₂ := by
  intro u v₁ v₂ s₁ s₂
  obtain ⟨eq₁, h₁, γ₁, c₁, hlt₁, rfl, rfl⟩ := s₁
  obtain ⟨eq₂, h₂, γ₂, c₂, hlt₂, hsame, rfl⟩ := s₂
  induction c₁ generalizing c₂ with
  | hole =>
      simp only [GroundCtx.fill_hole] at hsame ⊢
      exact ordered_root_vs_ctx_join hover h₁ h₂ γ₁ γ₂ c₂ hlt₁ hlt₂ hsame
  | app f args₁ i inner₁ ih =>
      cases c₂ with
      | hole =>
          simp only [GroundCtx.fill_hole] at hsame ⊢
          exact (ordered_root_vs_ctx_join hover h₂ h₁ γ₂ γ₁ (.app f args₁ i inner₁)
            hlt₂ hlt₁ hsame.symm).symm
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
              congr 1; funext k
              by_cases hk : k = i
              · subst hk; simp [Function.update_self]
              · simp [Function.update_of_ne hk, hother k hk]
            rw [hrhs] at hlift
            exact hlift
          · have hi_eq : inner₁.fill (γ₁.groundTerm eq₁.left) = args₂ i := by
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
                  GroundOrderedStep E O
                    ((Function.update args₁ i (inner₁.fill (γ₁.groundTerm eq₁.right))) j)
                    (inner₂.fill (γ₂.groundTerm eq₂.right)) := by
                rw [Function.update_of_ne (Ne.symm hij), hj_eq]
                exact (GroundOrderedStep.root h₂ γ₂ hlt₂).ctx inner₂
              exact ReflTransGen.single (GroundOrderedStep.app_update f _ j step2)
            · have step1 :
                  GroundOrderedStep E O
                    ((Function.update args₂ j (inner₂.fill (γ₂.groundTerm eq₂.right))) i)
                    (inner₁.fill (γ₁.groundTerm eq₁.right)) := by
                rw [Function.update_of_ne hij, ← hi_eq]
                exact (GroundOrderedStep.root h₁ γ₁ hlt₁).ctx inner₁
              have hcommon :
                  GroundTerm.app f
                    (Function.update
                      (Function.update args₂ j (inner₂.fill (γ₂.groundTerm eq₂.right)))
                      i (inner₁.fill (γ₁.groundTerm eq₁.right))) = common := by
                simp only [common]
                congr 1; funext k
                by_cases hki : k = i
                · subst hki; simp [Function.update_self, Function.update_of_ne hij]
                · by_cases hkj : k = j
                  · subst hkj; simp [Function.update_self, Function.update_of_ne hki]
                  · simp [Function.update_of_ne hki, Function.update_of_ne hkj, hother k hki hkj]
              rw [← hcommon]
              exact ReflTransGen.single (GroundOrderedStep.app_update f _ i step1)

/-- **Main Ordered Convergence Theorem**: automatic termination + ordered non-variable overlap
    joinability implies full ground confluence (even for unorientable & AC theories!). -/
theorem orderedConfluent_of_overlaps [DecidableEq σ.vars] {E : Set (Equation σ)}
    {O : TotalGroundOrder σ} (hover : OrderedNonVarOverlapsJoin E O) :
    Confluent (GroundOrderedStep E O) :=
  confluent_of_accessible_forks
    (groundOrderedStep_accessible E O)
    (orderedLocalConfluent_of_nonVarOverlaps hover)

/-! ## Quotient model soundness, finite covers, and infinite pumping rays for ordered TRSs -/

theorem ordered_confluent_groundCongruent_iff_join {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    (hconf : Confluent (GroundOrderedStep E O)) {u v : GroundTerm σ} :
    GroundCongruent E u v ↔ GroundOrderedJoin E O u v :=
  (groundCongruent_iff_eqvGen_orderedStep O).trans hconf.eqvGen_iff_join

theorem ordered_normal_neq_of_confluent {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    (hconf : Confluent (GroundOrderedStep E O)) {u v : GroundTerm σ}
    (hu : IsNormal (GroundOrderedStep E O) u) (hv : IsNormal (GroundOrderedStep E O) v)
    (hne : u ≠ v) :
    (⟦u⟧ : TermModel E) ≠ ⟦v⟧ := by
  intro heq
  obtain ⟨w, hwu, hwv⟩ := (ordered_confluent_groundCongruent_iff_join hconf).mp (Quotient.exact heq)
  exact hne ((hu.reflTransGen_eq hwu).symm.trans (hv.reflTransGen_eq hwv))

theorem ordered_not_groundCongruent_of_distinct_normalForms {E : Set (Equation σ)}
    {O : TotalGroundOrder σ} (hconf : Confluent (GroundOrderedStep E O))
    {s t u v : GroundTerm σ}
    (hsu : GroundOrderedSteps E O s u) (htv : GroundOrderedSteps E O t v)
    (hu : IsNormal (GroundOrderedStep E O) u) (hv : IsNormal (GroundOrderedStep E O) v)
    (hne : u ≠ v) :
    ¬ GroundCongruent E s t := by
  intro hcong
  have hs : (⟦s⟧ : TermModel E) = ⟦u⟧ := Quotient.sound hsu.groundCongruent
  have ht : (⟦t⟧ : TermModel E) = ⟦v⟧ := Quotient.sound htv.groundCongruent
  exact ordered_normal_neq_of_confluent hconf hu hv hne (hs.symm.trans ((Quotient.sound hcong).trans ht))

theorem ordered_exists_mem_of_closed_cover {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    (S : Finset (GroundTerm σ))
    (hconst : ∀ c : σ.constants, ∃ s ∈ S, GroundOrderedSteps E O (.const c) s)
    (happ : ∀ (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ),
      (∀ i, args i ∈ S) → ∃ s ∈ S, GroundOrderedSteps E O (.app f args) s) :
    ∀ t : GroundTerm σ, ∃ s ∈ S, GroundOrderedSteps E O t s := by
  intro t
  induction t with
  | const c => exact hconst c
  | app f args ih =>
      choose rep hrep_mem hrep_steps using ih
      obtain ⟨s, hs_mem, hs_steps⟩ := happ f rep hrep_mem
      exact ⟨s, hs_mem, (GroundOrderedSteps.app f hrep_steps).trans hs_steps⟩

/-- Exact finite cardinality bijection for a ground-ordered convergent theory (e.g. semilattice!). -/
noncomputable def ordered_termModel_equiv_closed_normal_cover {E : Set (Equation σ)}
    {O : TotalGroundOrder σ} (hconf : Confluent (GroundOrderedStep E O))
    (S : Finset (GroundTerm σ))
    (hconst : ∀ c : σ.constants, ∃ s ∈ S, GroundOrderedSteps E O (.const c) s)
    (happ : ∀ (f : σ.functionSymbols) (args : Fin (σ.functionArity f) → GroundTerm σ),
      (∀ i, args i ∈ S) → ∃ s ∈ S, GroundOrderedSteps E O (.app f args) s)
    (hnorm : ∀ s ∈ S, IsNormal (GroundOrderedStep E O) s) :
    {t // t ∈ S} ≃ TermModel E :=
  Equiv.ofBijective (fun s : {t // t ∈ S} => (⟦s.1⟧ : TermModel E))
    ⟨by
        intro a b hab
        by_contra hne
        exact ordered_normal_neq_of_confluent hconf (hnorm a.1 a.2) (hnorm b.1 b.2)
          (fun h => hne (Subtype.ext h)) hab,
     by
        intro q
        induction q using Quotient.ind with
        | _ t =>
            obtain ⟨s, hs, hsteps⟩ := ordered_exists_mem_of_closed_cover S hconst happ t
            exact ⟨⟨s, hs⟩, (Quotient.sound hsteps.groundCongruent).symm⟩⟩

/-- Infinite cardinality certificate for a ground-ordered convergent theory (e.g. comm magma, AC monoid!). -/
theorem ordered_infinite_termModel_of_pumping_ray {E : Set (Equation σ)} {O : TotalGroundOrder σ}
    (hconf : Confluent (GroundOrderedStep E O))
    (c : GroundCtx σ) (hc : c ≠ .hole) (base : GroundTerm σ)
    (hnorm : ∀ k : ℕ, IsNormal (GroundOrderedStep E O) (c.iter k base)) :
    Infinite (TermModel E) := by
  have hinj : Function.Injective (fun k : ℕ => (⟦c.iter k base⟧ : TermModel E)) := by
    intro i j hij
    by_contra hne
    exact ordered_normal_neq_of_confluent hconf (hnorm i) (hnorm j)
      (fun heq => hne (GroundCtx.iter_injective hc base heq)) hij
  exact Infinite.of_injective _ hinj

/-! ## Concrete construction of `TotalGroundOrder` from any injective pairing code into `ℕ` -/

/-- Any injective monotone weight `code : GroundTerm σ → ℕ` induces a `TotalGroundOrder σ`
    (for instance, Cantor pairing `Superposition.interp`). -/
def TotalGroundOrder.ofInjectiveCode (code : GroundTerm σ → ℕ)
    (hinj : Function.Injective code)
    (hctx : ∀ (c : GroundCtx σ) {u v}, code u < code v → code (c.fill u) < code (c.fill v)) :
    TotalGroundOrder σ where
  lt u v := code u < code v
  wf := InvImage.wf code wellFounded_lt
  irrefl t := Nat.lt_irrefl (code t)
  trans h₁ h₂ := Nat.lt_trans h₁ h₂
  trich a b := by
    rcases lt_trichotomy (code a) (code b) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hinj h)
    · exact Or.inr (Or.inr h)
  ctx_mono c _ _ h := hctx c h

/-! ## Concrete Zero-Sorry Instantiations: Commutative Magma & Commutative Idempotent Magma! -/

namespace CommMagmaExamples

inductive Const where | a | b deriving DecidableEq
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

/-- Injective strictly context-monotone Cantor-pairing code on `GroundTerm sig`:
    `a ↦ 0`, `b ↦ 2`, `m(u, v) ↦ 2 * Nat.pair (code u) (code v) + 1`!
    Notice `code a = 0` is strictly minimal among ALL ground terms (`0 < code (m(u, v))`),
    so `m(a, t)` is ALWAYS sorted (`code a ≤ code t`)! -/
def code : GroundTerm sig → ℕ
  | .const .a => 0
  | .const .b => 2
  | .app () args => 2 * Nat.pair (code (args 0)) (code (args 1)) + 1

theorem code_injective : Function.Injective code := by
  intro u
  induction u with
  | const c =>
      intro v h
      cases v with
      | const d => cases c <;> cases d <;> simp [code] at h ⊢
      | app f args => cases c <;> simp [code] at h
  | app f args ih =>
      intro v h
      cases v with
      | const d => cases d <;> simp [code] at h
      | app g args' =>
          cases f; cases g
          simp only [code] at h
          have hp : Nat.pair (code (args 0)) (code (args 1)) =
              Nat.pair (code (args' 0)) (code (args' 1)) := by omega
          obtain ⟨h0, h1⟩ := Nat.pair_eq_pair.mp hp
          congr 1; funext i; fin_cases i
          · exact ih 0 h0
          · exact ih 1 h1

theorem code_ctx_mono (c : GroundCtx sig) {u v : GroundTerm sig} (h : code u < code v) :
    code (c.fill u) < code (c.fill v) := by
  induction c with
  | hole => exact h
  | app f args pos inner ih =>
      cases f
      simp only [GroundCtx.fill, code]
      fin_cases pos
      · change 2 * Nat.pair (code (Function.update args 0 (inner.fill u) 0))
              (code (Function.update args 0 (inner.fill u) 1)) + 1 <
            2 * Nat.pair (code (Function.update args 0 (inner.fill v) 0))
              (code (Function.update args 0 (inner.fill v) 1)) + 1
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        have := Nat.pair_lt_pair_left (code (args 1)) ih
        omega
      · change 2 * Nat.pair (code (Function.update args 1 (inner.fill u) 0))
              (code (Function.update args 1 (inner.fill u) 1)) + 1 <
            2 * Nat.pair (code (Function.update args 1 (inner.fill v) 0))
              (code (Function.update args 1 (inner.fill v) 1)) + 1
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        have := Nat.pair_lt_pair_right (code (args 0)) ih
        omega

def ord : TotalGroundOrder sig :=
  TotalGroundOrder.ofInjectiveCode code code_injective code_ctx_mono

theorem pair_lt_swap_iff (x y : ℕ) : Nat.pair x y < Nat.pair y x ↔ x < y := by
  unfold Nat.pair
  split_ifs with h1 h2
  · omega
  · omega
  · omega
  · have : x = y := by omega
    subst this; omega

theorem mul_code_lt_swap {u v : GroundTerm sig} :
    ord.lt (mulG v u) (mulG u v) ↔ code v < code u := by
  change code (mulG v u) < code (mulG u v) ↔ code v < code u
  simp only [mulG, code, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := pair_lt_swap_iff (code v) (code u)
  omega

theorem subterm_lt_mul_left (u v : GroundTerm sig) : ord.lt u (mulG u v) := by
  change code u < code (mulG u v)
  simp only [mulG, code, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Nat.left_le_pair (code u) (code v)
  omega

theorem subterm_lt_mul_right (u v : GroundTerm sig) : ord.lt v (mulG u v) := by
  change code v < code (mulG u v)
  simp only [mulG, code, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Nat.right_le_pair (code u) (code v)
  omega

def eqComm : Equation sig := ⟨mulT (.var .x) (.var .y), mulT (.var .y) (.var .x)⟩
def eqIdem : Equation sig := ⟨mulT (.var .x) (.var .x), .var .x⟩

/-- Unorientable + non-left-linear commutative idempotent magma: `{m(x,y)=m(y,x), m(x,x)=x}`. -/
def commIdemEqs : Set (Equation sig) := {eqComm, eqIdem}

def commIdemClauses : Problem sig :=
  [ [.pos (.inr (eqComm.left, eqComm.right))],
    [.pos (.inr (eqIdem.left, eqIdem.right))],
    [.neg (.inr (mulT (.const .a) (.const .b), .const .a))] ]

private theorem mul_ground_eq {γ₁ γ₂ : Grounding sig} {a₁ b₁ a₂ b₂ : Term sig}
    (h : γ₁.groundTerm (mulT a₁ b₁) = γ₂.groundTerm (mulT a₂ b₂)) :
    γ₁.groundTerm a₁ = γ₂.groundTerm a₂ ∧ γ₁.groundTerm b₁ = γ₂.groundTerm b₂ := by
  simp only [mulT, Grounding.groundTerm, GroundTerm.app.injEq] at h
  have hEq := eq_of_heq h.2
  exact ⟨by simpa using congrFun hEq 0, by simpa using congrFun hEq 1⟩

private theorem no_proper_mul_var_overlap (v₁ v₂ : Var)
    (f : Unit) (args : Fin 2 → Term sig) (pos : Fin 2)
    (inner : FirstOrderRewriting.Context sig) (sub : Term sig)
    (hfill : (FirstOrderRewriting.Context.app f args pos inner).fill sub = mulT (.var v₁) (.var v₂))
    (hnv : ∀ v, sub ≠ .var v) : False := by
  simp only [FirstOrderRewriting.Context.fill, mulT, Term.app.injEq] at hfill
  have hpos := congrFun (eq_of_heq hfill.2) pos
  simp only [Function.update_self] at hpos
  fin_cases pos
  · cases inner with
    | hole => exact hnv v₁ hpos
    | app _ _ _ _ => simp [FirstOrderRewriting.Context.fill] at hpos
  · cases inner with
    | hole => exact hnv v₂ hpos
    | app _ _ _ _ => simp [FirstOrderRewriting.Context.fill] at hpos

private theorem eq_ground_mul_def (γ : Grounding sig) (s t : Term sig) :
    γ.groundTerm (mulT s t) = mulG (γ.groundTerm s) (γ.groundTerm t) := by
  simp only [mulT, mulG, Grounding.groundTerm]
  congr 1; funext i; fin_cases i <;> rfl

/-- All ordered non-variable overlaps of `{m(x,y)=m(y,x), m(x,x)=x}` join!
    Notice:
    - `eqIdem` flipped (`x → m(x,x)`) can NEVER satisfy `ord.lt (m(u,u)) u`, so it never fires!
    - `eqComm` on `m(u, u)` can NEVER satisfy `ord.lt (m(u,u)) (m(u,u))`, so `eqComm` and `eqIdem`
      have ZERO firing root overlap! -/
theorem commIdem_overlaps : OrderedNonVarOverlapsJoin commIdemEqs ord := by
  intro eq₁ h₁ eq₂ h₂ tc subpat γ₁ γ₂ hnv hlhs hsub hlt₁ hlt₂
  -- Rule out the flipped `eqIdem` direction (`x → m(x,x)`) using `subterm_lt_mul_left`
  have classify : ∀ eq ∈ symEqs commIdemEqs, ∀ γ : Grounding sig,
      ord.lt (γ.groundTerm eq.right) (γ.groundTerm eq.left) →
      eq = eqComm ∨ eq = ⟨eqComm.right, eqComm.left⟩ ∨ eq = eqIdem := by
    intro eq heq γ hlt
    rcases heq with (rfl | rfl) | (h | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · cases eq; cases h
      exact Or.inr (Or.inl rfl)
    · cases eq; cases h
      simp only [Grounding.groundTerm] at hlt
      exact absurd hlt (ord.asymm (subterm_lt_mul_left (γ .x) (γ .x)))
  have h1c := classify eq₁ h₁ γ₁ hlt₁
  have h2c := classify eq₂ h₂ γ₂ hlt₂
  -- Every firing rule has LHS `m(var, var)`, so `tc` MUST be `.hole`!
  have tc_hole : tc = .hole := by
    cases tc with
    | hole => rfl
    | app f args pos inner =>
        rcases h1c with rfl | rfl | rfl
        · exact False.elim (no_proper_mul_var_overlap .x .y f args pos inner subpat hlhs.symm hnv)
        · exact False.elim (no_proper_mul_var_overlap .y .x f args pos inner subpat hlhs.symm hnv)
        · exact False.elim (no_proper_mul_var_overlap .x .x f args pos inner subpat hlhs.symm hnv)
  subst tc_hole
  simp only [FirstOrderRewriting.Context.fill] at hlhs
  subst hlhs
  simp only [groundContext, GroundCtx.fill_hole]
  rcases h1c with rfl | rfl | rfl <;> rcases h2c with rfl | rfl | rfl
  · obtain ⟨h0, h1⟩ := mul_ground_eq hsub
    simp only [eqComm, eq_ground_mul_def, Grounding.groundTerm] at h0 h1 ⊢
    rw [h0, h1]; exact ⟨_, .refl, .refl⟩
  · obtain ⟨h0, h1⟩ := mul_ground_eq hsub
    simp only [eqComm, eq_ground_mul_def, Grounding.groundTerm] at h0 h1 ⊢
    rw [h0, h1]; exact ⟨_, .refl, .refl⟩
  · obtain ⟨h0, h1⟩ := mul_ground_eq hsub
    simp only [eqComm, eq_ground_mul_def, Grounding.groundTerm] at h0 h1 hlt₁
    have heq : γ₁ .x = γ₁ .y := h0.trans h1.symm
    rw [heq] at hlt₁
    exact absurd hlt₁ (ord.irrefl _)
  · obtain ⟨h0, h1⟩ := mul_ground_eq hsub
    simp only [eqComm, eq_ground_mul_def, Grounding.groundTerm] at h0 h1 ⊢
    rw [h0, h1]; exact ⟨_, .refl, .refl⟩
  · obtain ⟨h0, h1⟩ := mul_ground_eq hsub
    simp only [eqComm, eq_ground_mul_def, Grounding.groundTerm] at h0 h1 ⊢
    rw [h0, h1]; exact ⟨_, .refl, .refl⟩
  · obtain ⟨h0, h1⟩ := mul_ground_eq hsub
    simp only [eqComm, eq_ground_mul_def, Grounding.groundTerm] at h0 h1 hlt₁
    have heq : γ₁ .y = γ₁ .x := h0.trans h1.symm
    rw [heq] at hlt₁
    exact absurd hlt₁ (ord.irrefl _)
  · obtain ⟨h0, h1⟩ := mul_ground_eq hsub
    simp only [eqComm, eq_ground_mul_def, Grounding.groundTerm] at h0 h1 hlt₂
    have heq : γ₂ .x = γ₂ .y := h0.symm.trans h1
    rw [heq] at hlt₂
    exact absurd hlt₂ (ord.irrefl _)
  · obtain ⟨h0, h1⟩ := mul_ground_eq hsub
    simp only [eqComm, eq_ground_mul_def, Grounding.groundTerm] at h0 h1 hlt₂
    have heq : γ₂ .y = γ₂ .x := h0.symm.trans h1
    rw [heq] at hlt₂
    exact absurd hlt₂ (ord.irrefl _)
  · obtain ⟨h0, _⟩ := mul_ground_eq hsub
    simp only [eqIdem, Grounding.groundTerm] at h0 ⊢
    rw [h0]; exact ⟨_, .refl, .refl⟩

theorem commIdem_confluent : Confluent (GroundOrderedStep commIdemEqs ord) :=
  orderedConfluent_of_overlaps commIdem_overlaps

/-- Right-leaning spine `b, m(a, b), m(a, m(a, b)), ...`:
    at every `m(a, t)`, `code a = 0 < code t` (so `comm` NEVER fires!) and `t ≠ a` (so `idem` NEVER fires!). -/
inductive SortedASpine : GroundTerm sig → Prop where
  | base : SortedASpine (.const .b)
  | cons {t : GroundTerm sig} : SortedASpine t → SortedASpine (mulG (.const .a) t)

theorem sortedASpine_code_pos {t : GroundTerm sig} (h : SortedASpine t) : 0 < code t := by
  cases h with
  | base => simp [code]
  | cons _ => simp [mulG, code]

theorem sortedASpine_ne_a {t : GroundTerm sig} (h : SortedASpine t) : t ≠ .const .a := by
  intro hc
  have hpos := sortedASpine_code_pos h
  rw [hc] at hpos
  simp [code] at hpos

theorem sortedASpine_isNormal {t : GroundTerm sig} (h : SortedASpine t) :
    IsNormal (GroundOrderedStep commIdemEqs ord) t := by
  intro v ⟨eq, heq, γ, c, hlt, hu, hv⟩
  clear hv v
  have classify : eq = eqComm ∨ eq = ⟨eqComm.right, eqComm.left⟩ ∨ eq = eqIdem := by
    rcases heq with (rfl | rfl) | (h' | h')
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · cases eq; cases h'
      exact Or.inr (Or.inl rfl)
    · cases eq; cases h'
      simp only [Grounding.groundTerm] at hlt
      exact absurd hlt (ord.asymm (subterm_lt_mul_left (γ .x) (γ .x)))
  induction c generalizing t with
  | hole =>
      simp only [GroundCtx.fill_hole] at hu
      cases h with
      | base =>
          rcases classify with rfl | rfl | rfl <;>
            simp [eqComm, eqIdem, mulT, Grounding.groundTerm] at hu
      | @cons t' ht =>
          rcases classify with rfl | rfl | rfl
          · simp only [eqComm, eq_ground_mul_def, mulG, Grounding.groundTerm, GroundTerm.app.injEq] at hu hlt
            have hEq := eq_of_heq hu.2
            have h0 : GroundTerm.const Const.a = γ .x := by simpa using congrFun hEq 0
            have h1 : t' = γ .y := by simpa using congrFun hEq 1
            have hlt' : ord.lt (mulG (γ .y) (γ .x)) (mulG (γ .x) (γ .y)) := hlt
            rw [← h0, ← h1, mul_code_lt_swap] at hlt'
            simp [code] at hlt'
          · simp only [eqComm, eq_ground_mul_def, mulG, Grounding.groundTerm, GroundTerm.app.injEq] at hu hlt
            have hEq := eq_of_heq hu.2
            have h0 : GroundTerm.const Const.a = γ .y := by simpa using congrFun hEq 0
            have h1 : t' = γ .x := by simpa using congrFun hEq 1
            have hlt' : ord.lt (mulG (γ .x) (γ .y)) (mulG (γ .y) (γ .x)) := hlt
            rw [← h0, ← h1, mul_code_lt_swap] at hlt'
            simp [code] at hlt'
          · simp only [eqIdem, eq_ground_mul_def, mulG, Grounding.groundTerm, GroundTerm.app.injEq] at hu
            have hEq := eq_of_heq hu.2
            have h0 : GroundTerm.const Const.a = γ .x := by simpa using congrFun hEq 0
            have h1 : t' = γ .x := by simpa using congrFun hEq 1
            exact sortedASpine_ne_a ht (h1.trans h0.symm)
  | app f args pos inner ih =>
      simp only [GroundCtx.fill] at hu
      cases h with
      | base => simp at hu
      | cons ht =>
          cases f
          simp only [mulG, GroundTerm.app.injEq] at hu
          have hpos := congrFun (eq_of_heq hu.2) pos
          simp only [Function.update_self] at hpos
          fin_cases pos
          · cases inner with
            | hole =>
                rcases classify with rfl | rfl | rfl <;>
                  simp [eqComm, eqIdem, mulT, Grounding.groundTerm] at hpos
            | app _ _ _ _ => simp [GroundCtx.fill] at hpos
          · exact ih ht (by simpa using hpos)

theorem commIdem_models :
    @Models sig commIdemClauses (TermModel commIdemEqs)
      (termModelStructure (empty_respects commIdemEqs)) := by
  refine termModel_models_clauses (empty_respects commIdemEqs) fun c hc γ => ?_
  simp only [commIdemClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self, GroundCongruent.rule eqComm (by simp [commIdemEqs]) γ⟩
  · exact ⟨_, List.mem_cons_self, GroundCongruent.rule eqIdem (by simp [commIdemEqs]) γ⟩
  · refine ⟨_, List.mem_cons_self, ?_⟩
    dsimp only
    rw [eq_ground_mul_def]
    simp only [Grounding.groundTerm]
    have hnorm_a : IsNormal (GroundOrderedStep commIdemEqs ord) (.const .a) := by
      intro v ⟨eq, heq, γ', c', hlt, hu, _⟩
      cases c' with
      | hole =>
          rcases heq with (rfl | rfl) | (h' | h')
          · simp [eqComm, mulT, Grounding.groundTerm] at hu
          · simp [eqIdem, mulT, Grounding.groundTerm] at hu
          · cases eq; cases h'
            simp [Grounding.groundTerm] at hu
          · cases eq; cases h'
            simp only [Grounding.groundTerm] at hlt
            exact absurd hlt (ord.asymm (subterm_lt_mul_left (γ' .x) (γ' .x)))
      | app _ _ _ _ => simp [GroundCtx.fill] at hu
    exact ordered_not_groundCongruent_of_distinct_normalForms commIdem_confluent .refl .refl
      (sortedASpine_isNormal (.cons .base)) hnorm_a (by intro h; cases h)

def pumpCtx : GroundCtx sig := .app () ![.const .a, .const .b] 1 .hole

/-- **First Certified Infinite Model of an Unorientable + Non-Left-Linear Saturation!** -/
theorem commIdem_infinite : Infinite (TermModel commIdemEqs) := by
  refine ordered_infinite_termModel_of_pumping_ray commIdem_confluent pumpCtx
    (by intro h; cases h) (.const .b) ?_
  intro k
  refine sortedASpine_isNormal ?_
  induction k with
  | zero => exact .base
  | succ k ih =>
      have hfill : pumpCtx.fill (pumpCtx.iter k (.const .b)) =
          mulG (.const .a) (pumpCtx.iter k (.const .b)) := by
        simp only [pumpCtx, GroundCtx.fill, mulG]
        congr 1; funext i; fin_cases i <;> rfl
      rw [GroundCtx.iter, hfill]
      exact .cons ih

end CommMagmaExamples

/-! ## Axiom audit -/

#print axioms groundOrderedStep_accessible
#print axioms groundCongruent_iff_eqvGen_orderedStep
#print axioms orderedLocalConfluent_of_nonVarOverlaps
#print axioms orderedConfluent_of_overlaps
#print axioms ordered_not_groundCongruent_of_distinct_normalForms
#print axioms ordered_termModel_equiv_closed_normal_cover
#print axioms ordered_infinite_termModel_of_pumping_ray
#print axioms CommMagmaExamples.commIdem_confluent
#print axioms CommMagmaExamples.commIdem_models
#print axioms CommMagmaExamples.commIdem_infinite

end Mettapedia.Logic.SaturatedModels.Ordered
