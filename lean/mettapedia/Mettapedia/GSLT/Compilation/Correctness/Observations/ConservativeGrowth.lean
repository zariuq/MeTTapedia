module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.LocalModalTransport
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictRules
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DisplayActions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StationaryPaths
public import Mettapedia.GSLT.Compilation.Correctness.DependentSeparation
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# Conservative signature growth and up-to-display modal transport

This module develops conservative growth for contextual GSLT programs
(`IndCompiler.Contextual.Program`) via saturation invariants (`B.Saturated`)
and typed up-to-`Motion.Display.Related` decoding, preserving higher-order
binders and collection displays (`HashBag`, `HashSet`, `Vec`).

## Main components

1. `PointRelated` (same-fiber `Display.Related` on values, implying
   `P.sourceGraph.Equiv`) and `DisplayPointRelated` (`sameFacts` on assumptions
   and `Display.Related` on both endpoint types and values), together with the
   display-quotiented GSLT `displayGraph P` and up-to-display decoders
   `SameFiberDecodes` and `DisplayDecodes`.
2. The saturation invariants `Pull` and `ClosedPull`, the non-circular
   `ConservativeExtension` and `ClosedConservativeExtension` interfaces
   isolating every source of fresh symbols (declared rules, equations,
   premises, congruence positions, services, equation contexts, and display
   changes), equation reflection via `DecodesReflects`, and general retraction
   reflection theorems (`retraction_equiv_reflects`, `retraction_step_reflects`,
   `retraction_closed_reflects`).
3. General conservative-growth and modal-transport theorems on both
   `Program.sourceGraph` and `displayGraph`: `conservative_saturated`,
   `conservative_closed`, `conservative_equiv_decodes`,
   `conservative_equiv_reflects`, `conservative_step_decodes`,
   `conservative_coversOutgoingAt`, `conservative_coversSameSortOutgoingAt`,
   `conservative_display_coversOutgoingAt`, and direct polarity-sensitive
   transport bridges into `LocalModal`.
4. Higher-order confluence modulo bag/set displays (`CollEq`, `StepMod`,
   `stepMod_diamond`, `related_churchRosser`) and fresh-constant purity
   (`FreshFree`, `AllFreshReachable`) yielding rigid-head and collection
   subterm extraction (`allFreshReachable_const`, `allFreshReachable_app_const`,
   `allFreshReachable_collCons`) and a general signature-extension discharge
   theorem (`conservativeExtension_of_plain_retraction`).
5. Concrete controls on compiled `IndCompiler.Contextual.Program` instances:
   `BaseToIdle`, `BaseToShared`, `LooseToLooseIdle`, and `HiddenFreshSymbols`
   (equation-symmetry fresh variable and premise-synthesized fresh symbol),
   including both the vacuous value β-redex witness and the type-redex
   obstruction separating raw `sourceGraph` from `displayGraph`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational (allNext logic generated generatedMap)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule Pattern TypeExpr)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
  (ActionOf PositiveImages StrictRules DisplayAction)
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.GSLT.Compilation.Correctness.Observations.LocalModal
open Motion (Query Endpoint AtPoint observe)
open Motion.Display (Related plainTerms)
open Relation (EqvGen ReflTransGen)

/-! ## Section 1: `Display.Related` point equivalences, `displayGraph`, and decoding -/

section DisplayPoints

variable {P A B : Program}

/-- Two states in the same fiber (identical depth, context, ordered assumption list,
and endpoint type) whose endpoint values are `Motion.Display.Related`. -/
def PointRelated (P : Program) (x y : P.State) : Prop :=
  ∃ (n : Nat) (Γ : Context n) (hs : List (Call P.root.judgments n))
    (ty u v : Term n),
    x.val = ⟨n, Γ, hs, ⟨ty, u⟩⟩ ∧
    y.val = ⟨n, Γ, hs, ⟨ty, v⟩⟩ ∧
    Related P.root u v

theorem pointRelated_refl (P : Program) (x : P.State) : PointRelated P x x := by
  rcases x with ⟨⟨n, Γ, hs, ⟨ty, u⟩⟩, _⟩
  exact ⟨n, Γ, hs, ty, u, u, rfl, rfl, .same u⟩

theorem pointRelated_symm {x y : P.State} (h : PointRelated P x y) : PointRelated P y x := by
  obtain ⟨n, Γ, hs, ty, u, v, hx, hy, rel⟩ := h
  exact ⟨n, Γ, hs, ty, v, u, hy, hx, .symm rel⟩

theorem pointRelated_trans {x y z : P.State}
    (h₁ : PointRelated P x y) (h₂ : PointRelated P y z) : PointRelated P x z := by
  obtain ⟨n, Γ, hs, ty, u, v, hx, hy, rel₁⟩ := h₁
  obtain ⟨n', Γ', hs', ty', v', w, hy', hz, rel₂⟩ := h₂
  cases hy.symm.trans hy'
  exact ⟨n, Γ, hs, ty, u, w, hx, hz, .trans rel₁ rel₂⟩

/-- Every same-fiber `PointRelated` pair is equivalent in `P.sourceGraph`. -/
theorem pointRelated_equiv {x y : P.State} (h : PointRelated P x y) :
    P.sourceGraph.Equiv x y := by
  obtain ⟨n, Γ, hs, ty, u, v, hx, hy, rel⟩ := h
  have hx' : AtPoint P.root ⟨n, Γ, hs, ⟨ty, u⟩⟩ := hx ▸ x.property
  have hy' : AtPoint P.root ⟨n, Γ, hs, ⟨ty, v⟩⟩ := hy ▸ y.property
  have hq0_typed : Motion.Typed P.root ⟨n, Γ, hs, .equation ty u u⟩ := by
    simp only [Motion.AtPoint, Motion.Endpoint.requirements, Valid, List.mem_append,
      List.mem_cons, or_imp, forall_and] at hx'
    simp only [Motion.Typed, Motion.Sequent.requirements, Motion.Goal.requirements,
      Valid, List.mem_append, List.mem_cons, or_imp, forall_and]
    tauto
  have hq1_typed : Motion.Typed P.root ⟨n, Γ, hs, .equation ty u v⟩ := by
    simp only [Motion.AtPoint, Motion.Endpoint.requirements, Valid, List.mem_append,
      List.mem_cons, or_imp, forall_and] at hx' hy'
    simp only [Motion.Typed, Motion.Sequent.requirements, Motion.Goal.requirements,
      Valid, List.mem_append, List.mem_cons, or_imp, forall_and]
    tauto
  let q0 : P.Claim := ⟨⟨n, Γ, hs, .equation ty u u⟩, hq0_typed⟩
  let q1 : P.Claim := ⟨⟨n, Γ, hs, .equation ty u v⟩, hq1_typed⟩
  have hclosed0 : P.closed q0 := by
    refine Program.closed_by_rule ?_
    change Motion.Direct P.root _ q0.val
    exact .conversion Γ hs ty u u hq0_typed (.refl _)
  have hagrees : ∃ fuel, Motion.Display.agrees P.root fuel q0.val q1.val := by
    refine Motion.Display.agrees_complete P.root (fun _ => Iff.rfl)
      (ps := [(ty, ty), (u, u), (u, v)]) rfl ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact .same ty
    · exact .same u
    · exact rel
  obtain ⟨fuel, hfuel⟩ := hagrees
  have hclosed1 : P.closed q1 :=
    Program.closed_of_shows ⟨fuel, hfuel⟩ hclosed0
  have hobs : Motion.observe q1.val = .equation x.val y.val := by
    simp [q1, Motion.observe, hx, hy]
  exact (P.law_iff q1 hobs).mpr hclosed1

/-- Higher-order vacuous β-redexes `(λ_ . t) u` in value position are both
`PointRelated` and `P.sourceGraph.Equiv` to `t`. -/
theorem pointRelated_beta_vacuous {n : Nat} {Γ : Context n}
    {hs : List (Call P.root.judgments n)} {ty t u : Term n}
    (hx : AtPoint P.root ⟨n, Γ, hs, ⟨ty, t⟩⟩)
    (hy : AtPoint P.root ⟨n, Γ, hs, ⟨ty, .app (.lam (rename wk t)) u⟩⟩) :
    PointRelated P ⟨_, hx⟩ ⟨_, hy⟩ ∧ P.sourceGraph.Equiv ⟨_, hx⟩ ⟨_, hy⟩ := by
  have hbeta : Conv Tower.rules.headEq (.app (.lam (rename wk t)) u) t Tower.rules.computation := by
    have hstep := StepCore.betaPi (root := Tower.rules.computation) (headEq := Tower.rules.headEq)
      (rename wk t) u
    rw [inst0_rename_wk] at hstep
    exact .rel _ _ hstep
  have hpr : PointRelated P ⟨_, hx⟩ ⟨_, hy⟩ :=
    ⟨n, Γ, hs, ty, t, .app (.lam (rename wk t)) u, rfl, rfl, .symm (.computation hbeta)⟩
  exact ⟨hpr, pointRelated_equiv hpr⟩

/-- General display relation between two states: same depth and context, equivalent
assumption sets (`sameFacts`), and `Motion.Display.Related` on both endpoint type
and endpoint value. -/
def DisplayPointRelated (P : Program) (x y : P.State) : Prop :=
  ∃ (n : Nat) (Γ : Context n) (hs ks : List (Call P.root.judgments n))
    (a b : Endpoint n),
    x.val = ⟨n, Γ, hs, a⟩ ∧
    y.val = ⟨n, Γ, ks, b⟩ ∧
    (∀ c, c ∈ hs ↔ c ∈ ks) ∧
    Related P.root a.type b.type ∧
    Related P.root a.value b.value

theorem displayPointRelated_refl (P : Program) (x : P.State) : DisplayPointRelated P x x := by
  rcases x with ⟨⟨n, Γ, hs, a⟩, _⟩
  exact ⟨n, Γ, hs, hs, a, a, rfl, rfl, fun _ => Iff.rfl, .same _, .same _⟩

theorem displayPointRelated_symm {x y : P.State} (h : DisplayPointRelated P x y) :
    DisplayPointRelated P y x := by
  obtain ⟨n, Γ, hs, ks, a, b, hx, hy, facts, hty, hval⟩ := h
  exact ⟨n, Γ, ks, hs, b, a, hy, hx, fun c => (facts c).symm, .symm hty, .symm hval⟩

theorem displayPointRelated_trans {x y z : P.State}
    (h₁ : DisplayPointRelated P x y) (h₂ : DisplayPointRelated P y z) :
    DisplayPointRelated P x z := by
  obtain ⟨n, Γ, hs, ks, a, b, hx, hy, facts₁, hty₁, hval₁⟩ := h₁
  obtain ⟨n', Γ', ks', ls, b', c, hy', hz, facts₂, hty₂, hval₂⟩ := h₂
  cases hy.symm.trans hy'
  exact ⟨n, Γ, hs, ls, a, c, hx, hz, fun d => (facts₁ d).trans (facts₂ d),
    .trans hty₁ hty₂, .trans hval₁ hval₂⟩

theorem pointRelated_to_displayPointRelated {x y : P.State} (h : PointRelated P x y) :
    DisplayPointRelated P x y := by
  obtain ⟨n, Γ, hs, ty, u, v, hx, hy, rel⟩ := h
  exact ⟨n, Γ, hs, hs, ⟨ty, u⟩, ⟨ty, v⟩, hx, hy, fun _ => Iff.rfl, .same ty, rel⟩

theorem displayPointRelated_to_pointRelated {x y : P.State} (h : DisplayPointRelated P x y)
    (hass : HEq x.val.assumptions y.val.assumptions)
    (hty : HEq x.val.endpoint.type y.val.endpoint.type) :
    PointRelated P x y := by
  obtain ⟨n, Γ, hs, ks, ⟨ta, va⟩, ⟨tb, vb⟩, hx, hy, _, _, hval⟩ := h
  rw [hx, hy] at hass hty
  obtain rfl : hs = ks := eq_of_heq hass
  obtain rfl : ta = tb := eq_of_heq hty
  exact ⟨n, Γ, hs, ta, va, vb, hx, hy, hval⟩

theorem displayPointRelated_equiv_of_sameFiber {x y : P.State} (h : DisplayPointRelated P x y)
    (hass : HEq x.val.assumptions y.val.assumptions)
    (hty : HEq x.val.endpoint.type y.val.endpoint.type) :
    P.sourceGraph.Equiv x y :=
  pointRelated_equiv (displayPointRelated_to_pointRelated h hass hty)

/-- Higher-order vacuous β-redexes in type position are `DisplayPointRelated`
but strictly separated in `P.sourceGraph.Equiv` by `Program.same_sort`. -/
theorem displayPointRelated_type_beta_not_sourceEquiv {n : Nat} {Γ : Context n}
    {hs : List (Call P.root.judgments n)} {ty t u : Term n}
    (hx : AtPoint P.root ⟨n, Γ, hs, ⟨ty, t⟩⟩)
    (hy : AtPoint P.root ⟨n, Γ, hs, ⟨.app (.lam (rename wk ty)) u, t⟩⟩)
    (hne : ty ≠ .app (.lam (rename wk ty)) u) :
    DisplayPointRelated P ⟨_, hx⟩ ⟨_, hy⟩ ∧ ¬ P.sourceGraph.Equiv ⟨_, hx⟩ ⟨_, hy⟩ := by
  have hbeta : Conv Tower.rules.headEq (.app (.lam (rename wk ty)) u) ty Tower.rules.computation := by
    have hstep := StepCore.betaPi (root := Tower.rules.computation) (headEq := Tower.rules.headEq)
      (rename wk ty) u
    rw [inst0_rename_wk] at hstep
    exact .rel _ _ hstep
  refine ⟨⟨n, Γ, hs, hs, ⟨ty, t⟩, ⟨.app (.lam (rename wk ty)) u, t⟩,
    rfl, rfl, fun _ => Iff.rfl, .symm (.computation hbeta), .same t⟩, ?_⟩
  intro heq
  have ht := (P.same_sort heq).2.2.2
  exact hne (eq_of_heq ht)

/-- The display-quotiented operational GSLT of a contextual program `P`:
its equivalence closes `P.sourceGraph.Equiv` under `DisplayPointRelated P`
(restoring Martin-Löf type-conversion and assumption-set invariance matching
`Motion.Display.agrees` on `.step`), with the same raw step generators. -/
def displayGraph (P : Program) : GSLT.{0} :=
  generated
    (fun x y => P.sourceGraph.Equiv x y ∨ DisplayPointRelated P x y)
    (PathPremises.Edge P.view P.closed)

theorem sourceEquiv_to_displayEquiv {x y : P.State} (h : P.sourceGraph.Equiv x y) :
    (displayGraph P).Equiv x y :=
  .rel _ _ (.inl h)

theorem displayPointRelated_to_displayEquiv {x y : P.State} (h : DisplayPointRelated P x y) :
    (displayGraph P).Equiv x y :=
  .rel _ _ (.inr h)

theorem pointRelated_to_displayEquiv {x y : P.State} (h : PointRelated P x y) :
    (displayGraph P).Equiv x y :=
  displayPointRelated_to_displayEquiv (pointRelated_to_displayPointRelated h)

theorem sourceStep_to_displayStep {x y : P.State} (h : P.sourceGraph.Step x y) :
    (displayGraph P).Step x y := by
  obtain ⟨l, r, hxl, hedge, hry⟩ := h
  exact ⟨l, r, sourceEquiv_to_displayEquiv hxl, hedge, sourceEquiv_to_displayEquiv hry⟩

/-- Same-fiber decoding into `A.State`: `y'` is `PointRelated` in `B` to `a.state y`. -/
def SameFiberDecodes (a : ActionOf A B) (y' : B.State) (y : A.State) : Prop :=
  PointRelated B (a.state y) y'

theorem sameFiberDecodes_self (a : ActionOf A B) (x : A.State) :
    SameFiberDecodes a (a.state x) x :=
  pointRelated_refl B (a.state x)

theorem sameFiberDecodes_to_equiv (a : ActionOf A B) {y' : B.State} {y : A.State}
    (h : SameFiberDecodes a y' y) : B.sourceGraph.Equiv (a.state y) y' :=
  pointRelated_equiv h

theorem sameFiberDecodes_resp_pointRelated (a : ActionOf A B) {y' z' : B.State} {y : A.State}
    (hrel : PointRelated B y' z') (hdec : SameFiberDecodes a y' y) :
    SameFiberDecodes a z' y :=
  pointRelated_trans hdec hrel

/-- Full up-to-display decoding into `A.State`: `y'` is `DisplayPointRelated` in `B`
to `a.state y` (handling higher-order β-redexes in both type and value positions
as well as reordered/deduplicated assumption lists). -/
def DisplayDecodes (a : ActionOf A B) (y' : B.State) (y : A.State) : Prop :=
  DisplayPointRelated B (a.state y) y'

theorem displayDecodes_self (a : ActionOf A B) (x : A.State) :
    DisplayDecodes a (a.state x) x :=
  displayPointRelated_refl B (a.state x)

theorem displayDecodes_to_displayEquiv (a : ActionOf A B) {y' : B.State} {y : A.State}
    (h : DisplayDecodes a y' y) : (displayGraph B).Equiv (a.state y) y' :=
  displayPointRelated_to_displayEquiv h

theorem displayDecodes_to_equiv_of_sameFiber (a : ActionOf A B) {y' : B.State} {y : A.State}
    (h : DisplayDecodes a y' y)
    (hass : HEq (a.state y).val.assumptions y'.val.assumptions)
    (hty : HEq (a.state y).val.endpoint.type y'.val.endpoint.type) :
    B.sourceGraph.Equiv (a.state y) y' :=
  displayPointRelated_equiv_of_sameFiber h hass hty

theorem displayDecodes_resp_displayPointRelated (a : ActionOf A B)
    {y' z' : B.State} {y : A.State}
    (hrel : DisplayPointRelated B y' z') (hdec : DisplayDecodes a y' y) :
    DisplayDecodes a z' y :=
  displayPointRelated_trans hdec hrel

theorem displayDecodes_resp_pointRelated (a : ActionOf A B)
    {y' z' : B.State} {y : A.State}
    (hrel : PointRelated B y' z') (hdec : DisplayDecodes a y' y) :
    DisplayDecodes a z' y :=
  displayPointRelated_trans hdec (pointRelated_to_displayPointRelated hrel)

/-- `a.state` preserves `DisplayPointRelated` whenever `a` is a `DisplayAction`
and `A` has plain terms (`algebra? = none`). -/
theorem displayPointRelated_map {a : ActionOf A B} (hdisp : DisplayAction a)
    (hplain : plainTerms A.root) {x y : A.State} (h : DisplayPointRelated A x y) :
    DisplayPointRelated B (a.state x) (a.state y) := by
  obtain ⟨n, Γ, hs, ks, e₁, e₂, hx, hy, facts, hty, hval⟩ := h
  refine ⟨n, ConstantExpansion.expandCtx a.val.symbols Γ,
    hs.map a.val.call, ks.map a.val.call, a.val.endpoint e₁, a.val.endpoint e₂,
    ?_, ?_, ?_, ?_, ?_⟩
  · change a.val.point x.val = _; rw [hx]; rfl
  · change a.val.point y.val = _; rw [hy]; rfl
  · intro c; simp only [List.mem_map, facts]
  · exact Related.expanded hplain hdisp.fixed hty
  · exact Related.expanded hplain hdisp.fixed hval

/-- `a.state` preserves `(displayGraph A).Equiv` when `Positive.Preserves a R`
and `DisplayAction a` hold on a plain source program. -/
theorem displayGraph_mapEquiv {a : ActionOf A B} {R : Program.Reading B}
    (hpres : Positive.Preserves a R) (hdisp : DisplayAction a) (hplain : plainTerms A.root)
    {x y : A.State} (h : (displayGraph A).Equiv x y) :
    (displayGraph B).Equiv (a.state x) (a.state y) := by
  change EqvGen _ x y at h
  induction h with
  | rel u v huv =>
    rcases huv with heq | hrel
    · exact sourceEquiv_to_displayEquiv (hpres.conversion heq)
    · exact displayPointRelated_to_displayEquiv (displayPointRelated_map hdisp hplain hrel)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- `a.state` preserves `(displayGraph A).Step` when `Positive.Preserves a (.one B)`
and `DisplayAction a` hold on a plain source program. -/
theorem displayGraph_mapStep {a : ActionOf A B}
    (hpres : Positive.Preserves a (.one B)) (hdisp : DisplayAction a) (hplain : plainTerms A.root)
    {x y : A.State} (h : (displayGraph A).Step x y) :
    (displayGraph B).Step (a.state x) (a.state y) := by
  obtain ⟨l, r, hxl, hedge, hry⟩ := h
  have hstep_lr : B.sourceGraph.Step (a.state l) (a.state r) :=
    hpres.step ⟨l, r, .refl _, hedge, .refl _⟩
  obtain ⟨l', r', hl', hedge', hr'⟩ := hstep_lr
  exact ⟨l', r',
    .trans _ _ _ (displayGraph_mapEquiv hpres hdisp hplain hxl) (sourceEquiv_to_displayEquiv hl'),
    hedge',
    .trans _ _ _ (sourceEquiv_to_displayEquiv hr') (displayGraph_mapEquiv hpres hdisp hplain hry)⟩

theorem displayGraph_preservesStepsAt {a : ActionOf A B}
    (hpres : Positive.Preserves a (.one B)) (hdisp : DisplayAction a) (hplain : plainTerms A.root)
    (x : A.State) :
    PreservesStepsAt (displayGraph A) (displayGraph B) a.state x :=
  fun _ hstep => displayGraph_mapStep hpres hdisp hplain hstep

/-- Exact characterization of `(displayGraph P).Equiv` under `P.Retypes`:
on any fixed `(depth, context, assumptions, endpoint.type)` fiber, `(displayGraph P).Equiv`
collapses identically to `P.sourceGraph.Equiv`. -/
theorem displayGraph_equiv_iff_sourceEquiv_of_retypes (hretypes : P.Retypes)
    {x y : P.State}
    (hd : x.val.depth = y.val.depth)
    (hctx : HEq x.val.context y.val.context)
    (hass : HEq x.val.assumptions y.val.assumptions)
    (hty : HEq x.val.endpoint.type y.val.endpoint.type) :
    (displayGraph P).Equiv x y ↔ P.sourceGraph.Equiv x y := by
  refine ⟨?_, sourceEquiv_to_displayEquiv⟩
  let S : P.State → P.State → Prop := fun u v =>
    ∃ (n : Nat) (Γ : Context n) (hs ks : List (Call P.root.judgments n))
      (a b : Endpoint n) (hu : AtPoint P.root ⟨n, Γ, hs, a⟩),
      u = ⟨⟨n, Γ, hs, a⟩, hu⟩ ∧ v.val = ⟨n, Γ, ks, b⟩ ∧
      (∀ c, c ∈ hs ↔ c ∈ ks) ∧ Related P.root a.type b.type ∧
      ∃ (hb' : AtPoint P.root ⟨n, Γ, hs, ⟨a.type, b.value⟩⟩),
        P.sourceGraph.Equiv ⟨⟨n, Γ, hs, a⟩, hu⟩ ⟨⟨n, Γ, hs, ⟨a.type, b.value⟩⟩, hb'⟩
  have hS_refl : ∀ u : P.State, S u u := by
    rintro ⟨⟨n, Γ, hs, a⟩, hu⟩
    exact ⟨n, Γ, hs, hs, a, a, hu, rfl, rfl, fun _ => Iff.rfl, .same _, hu, .refl _⟩
  have hS_symm : ∀ {u v : P.State}, S u v → S v u := by
    rintro u ⟨pv, hv⟩
      ⟨n, Γ, hs, ks, a, b, hu, rfl, h2, facts, hty_ab, hb', heq⟩
    dsimp only at h2
    subst h2
    have ha' : AtPoint P.root ⟨n, Γ, ks, ⟨b.type, a.value⟩⟩ :=
      Program.Alternatives.exchange hretypes hty_ab hu hv
    have heq' : P.sourceGraph.Equiv ⟨⟨n, Γ, ks, ⟨b.type, a.value⟩⟩, ha'⟩ ⟨⟨n, Γ, ks, b⟩, hv⟩ :=
      Program.Alternatives.equation (P := P) (a := a) (b := ⟨a.type, b.value⟩)
        (c := ⟨b.type, a.value⟩) (d := b) facts
        ⟨hty_ab, .same _⟩ ⟨hty_ab, .same _⟩ rfl rfl heq
    exact ⟨n, Γ, ks, hs, b, a, hv, rfl, rfl, fun c => (facts c).symm, .symm hty_ab, ha', .symm _ _ heq'⟩
  have hS_trans : ∀ {u v w : P.State}, S u v → S v w → S u w := by
    rintro u v ⟨pw, hw⟩
      ⟨n, Γ, hs, ks, a, b, hu, rfl, h2, facts₁, hty₁, hb', heq₁⟩
      ⟨n', Γ', ks', ls, b', c, hv, rfl, h4, facts₂, hty₂, hc', heq₂⟩
    dsimp only at h2 h4
    subst h4
    cases h2.symm
    have hc'' : AtPoint P.root ⟨n, Γ, hs, ⟨a.type, c.value⟩⟩ :=
      Program.Alternatives.exchange hretypes (.symm (.trans hty₁ hty₂)) hw hu
    have heq₂' : P.sourceGraph.Equiv ⟨⟨n, Γ, hs, ⟨a.type, b.value⟩⟩, hb'⟩
        ⟨⟨n, Γ, hs, ⟨a.type, c.value⟩⟩, hc''⟩ :=
      Program.Alternatives.equation (P := P) (a := b) (b := ⟨b.type, c.value⟩)
        (c := ⟨a.type, b.value⟩) (d := ⟨a.type, c.value⟩) (fun d => (facts₁ d).symm)
        ⟨.symm hty₁, .same _⟩ ⟨.symm hty₁, .same _⟩ rfl rfl heq₂
    exact ⟨n, Γ, hs, ls, a, c, hu, rfl, rfl, fun d => (facts₁ d).trans (facts₂ d),
      .trans hty₁ hty₂, hc'', .trans _ _ _ heq₁ heq₂'⟩
  intro hdisp
  have hSxy : S x y := by
    clear hd hctx hass hty
    change EqvGen _ x y at hdisp
    induction hdisp with
    | rel u v huv =>
      rcases huv with heq | hpr
      · obtain ⟨d, c, ha, ht⟩ := P.same_sort heq
        rcases u with ⟨⟨n, Γ, hs, ⟨tu, vu⟩⟩, hu⟩
        rcases v with ⟨⟨m, Δ, ks, ⟨tv, vv⟩⟩, hv⟩
        dsimp only at d
        subst d
        obtain rfl := eq_of_heq c
        obtain rfl := eq_of_heq ha
        obtain rfl := eq_of_heq ht
        exact ⟨n, Γ, hs, hs, ⟨tu, vu⟩, ⟨tu, vv⟩, hu, rfl, rfl, fun _ => Iff.rfl, .same _, hv, heq⟩
      · obtain ⟨n, Γ, hs, ks, a, b, h1, h2, facts, hty_ab, hval_ab⟩ := hpr
        rcases u with ⟨pu, hu⟩
        rcases v with ⟨pv, hv⟩
        dsimp only at h1 h2
        subst h1; subst h2
        have hb' : AtPoint P.root ⟨n, Γ, hs, ⟨a.type, b.value⟩⟩ :=
          Program.Alternatives.exchange hretypes (.symm hty_ab) hv hu
        refine ⟨n, Γ, hs, ks, a, b, hu, rfl, rfl, facts, hty_ab, hb', ?_⟩
        exact pointRelated_equiv ⟨n, Γ, hs, a.type, a.value, b.value, rfl, rfl, hval_ab⟩
    | refl u => exact hS_refl u
    | symm _ _ _ ih => exact hS_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact hS_trans ih₁ ih₂
  obtain ⟨n, Γ, hs, ks, ⟨ta, va⟩, ⟨tb, vb⟩, hx, rfl, h2, _, _, hb', heq⟩ := hSxy
  rcases y with ⟨py, hy⟩
  dsimp only at h2 hd hctx hass hty
  subst h2
  obtain rfl : hs = ks := eq_of_heq hass
  obtain rfl : ta = tb := eq_of_heq hty
  simpa using heq

end DisplayPoints

/-! ## Section 2: General saturation invariants `Pull` / `ClosedPull` and retractions -/

section SaturationInterface

variable {A B : Program}

/-- Body of the conservative-growth saturation invariant on a typed query `q : Query B.root`.
Equations decode symmetrically into `A.sourceGraph.Equiv`, steps decode into
`A.sourceGraph.Step`, paths decode into `A.sourceGraph.closure.Step` (supporting both
`ReflTransGen` of steps and `conversion_iff` from equations), and ordinary queries
satisfy `OrdPull`. -/
def PullBody (_a : ActionOf A B) (DecP : B.State → A.State → Prop)
    (OrdPull : Query B.root → Prop) (q : Query B.root) (ht : Motion.Typed B.root q) : Prop :=
  match h : observe q with
  | .equation u v =>
    let pts := Motion.equation_points B.root h ht
    (∀ x : A.State, DecP ⟨u, pts.1⟩ x → ∃ y : A.State, DecP ⟨v, pts.2⟩ y ∧ A.sourceGraph.Equiv x y) ∧
    (∀ y : A.State, DecP ⟨v, pts.2⟩ y → ∃ x : A.State, DecP ⟨u, pts.1⟩ x ∧ A.sourceGraph.Equiv x y)
  | .step u v =>
    let pts := (Motion.step_points B.root h).mp ht
    ∀ x : A.State, DecP ⟨u, pts.1⟩ x → ∃ y : A.State, DecP ⟨v, pts.2⟩ y ∧ A.sourceGraph.Step x y
  | .path u v =>
    let pts := (Motion.path_points h).mp ht
    ∀ x : A.State, DecP ⟨u, pts.1⟩ x → ∃ y : A.State, DecP ⟨v, pts.2⟩ y ∧ A.sourceGraph.closure.Step x y
  | .ordinary => OrdPull q

/-- Saturation invariant pairing well-typedness of `q` with `PullBody`. -/
def Pull (a : ActionOf A B) (DecP : B.State → A.State → Prop)
    (OrdPull : Query B.root → Prop) (q : Query B.root) : Prop :=
  ∃ ht : Motion.Typed B.root q, PullBody a DecP OrdPull q ht

/-- Strengthened saturation invariant pairing `B.closed` with `Pull` (inductive form). -/
def ClosedPull (a : ActionOf A B) (DecP : B.State → A.State → Prop)
    (OrdPull : Query B.root → Prop) (q : Query B.root) : Prop :=
  (∃ ht : Motion.Typed B.root q, B.closed ⟨q, ht⟩) ∧ Pull a DecP OrdPull q

theorem pull_equation {a : ActionOf A B} {DecP : B.State → A.State → Prop}
    {OrdPull : Query B.root → Prop} {q : Query B.root} {u v : B.State}
    (hobs : observe q = .equation u.val v.val) (hp : Pull a DecP OrdPull q) :
    (∀ x, DecP u x → ∃ y, DecP v y ∧ A.sourceGraph.Equiv x y) ∧
    (∀ y, DecP v y → ∃ x, DecP u x ∧ A.sourceGraph.Equiv x y) := by
  rcases u with ⟨u0, hu0⟩
  rcases v with ⟨v0, hv0⟩
  dsimp only at hobs
  obtain ⟨ht, body⟩ := hp
  unfold PullBody at body
  split at body
  · rename_i u' v' heq
    rw [hobs] at heq
    obtain ⟨rfl, rfl⟩ := PathPremises.Shape.equation.inj heq
    exact body
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq

theorem pull_step {a : ActionOf A B} {DecP : B.State → A.State → Prop}
    {OrdPull : Query B.root → Prop} {q : Query B.root} {u v : B.State}
    (hobs : observe q = .step u.val v.val) (hp : Pull a DecP OrdPull q) :
    ∀ x, DecP u x → ∃ y, DecP v y ∧ A.sourceGraph.Step x y := by
  rcases u with ⟨u0, hu0⟩
  rcases v with ⟨v0, hv0⟩
  dsimp only at hobs
  obtain ⟨ht, body⟩ := hp
  unfold PullBody at body
  split at body
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i u' v' heq
    rw [hobs] at heq
    obtain ⟨rfl, rfl⟩ := PathPremises.Shape.step.inj heq
    exact body
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq

theorem pull_path {a : ActionOf A B} {DecP : B.State → A.State → Prop}
    {OrdPull : Query B.root → Prop} {q : Query B.root} {u v : B.State}
    (hobs : observe q = .path u.val v.val) (hp : Pull a DecP OrdPull q) :
    ∀ x, DecP u x → ∃ y, DecP v y ∧ A.sourceGraph.closure.Step x y := by
  rcases u with ⟨u0, hu0⟩
  rcases v with ⟨v0, hv0⟩
  dsimp only at hobs
  obtain ⟨ht, body⟩ := hp
  unfold PullBody at body
  split at body
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i u' v' heq
    rw [hobs] at heq
    obtain ⟨rfl, rfl⟩ := PathPremises.Shape.path.inj heq
    exact body
  · rename_i heq; rw [hobs] at heq; cases heq

theorem pull_ordinary {a : ActionOf A B} {DecP : B.State → A.State → Prop}
    {OrdPull : Query B.root → Prop} {q : Query B.root}
    (hobs : observe q = .ordinary) (hp : Pull a DecP OrdPull q) :
    OrdPull q := by
  obtain ⟨ht, body⟩ := hp
  unfold PullBody at body
  split at body
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq
  · exact body

theorem pull_of_equation {a : ActionOf A B} {DecP : B.State → A.State → Prop}
    {OrdPull : Query B.root → Prop} {q : Query B.root} (ht : Motion.Typed B.root q)
    {u v : Motion.Point B.root.judgments} (hobs : observe q = .equation u v)
    (hl : ∀ x, DecP ⟨u, (Motion.equation_points B.root hobs ht).1⟩ x →
      ∃ y, DecP ⟨v, (Motion.equation_points B.root hobs ht).2⟩ y ∧ A.sourceGraph.Equiv x y)
    (hr : ∀ y, DecP ⟨v, (Motion.equation_points B.root hobs ht).2⟩ y →
      ∃ x, DecP ⟨u, (Motion.equation_points B.root hobs ht).1⟩ x ∧ A.sourceGraph.Equiv x y) :
    Pull a DecP OrdPull q := by
  refine ⟨ht, ?_⟩
  unfold PullBody
  split
  · rename_i u' v' heq
    rw [hobs] at heq
    obtain ⟨rfl, rfl⟩ := PathPremises.Shape.equation.inj heq
    exact ⟨hl, hr⟩
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq

theorem pull_of_step {a : ActionOf A B} {DecP : B.State → A.State → Prop}
    {OrdPull : Query B.root → Prop} {q : Query B.root} (ht : Motion.Typed B.root q)
    {u v : Motion.Point B.root.judgments} (hobs : observe q = .step u v)
    (hs : ∀ x, DecP ⟨u, ((Motion.step_points B.root hobs).mp ht).1⟩ x →
      ∃ y, DecP ⟨v, ((Motion.step_points B.root hobs).mp ht).2⟩ y ∧ A.sourceGraph.Step x y) :
    Pull a DecP OrdPull q := by
  refine ⟨ht, ?_⟩
  unfold PullBody
  split
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i u' v' heq
    rw [hobs] at heq
    obtain ⟨rfl, rfl⟩ := PathPremises.Shape.step.inj heq
    exact hs
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq

theorem pull_of_path {a : ActionOf A B} {DecP : B.State → A.State → Prop}
    {OrdPull : Query B.root → Prop} {q : Query B.root} (ht : Motion.Typed B.root q)
    {u v : Motion.Point B.root.judgments} (hobs : observe q = .path u v)
    (hp : ∀ x, DecP ⟨u, ((Motion.path_points hobs).mp ht).1⟩ x →
      ∃ y, DecP ⟨v, ((Motion.path_points hobs).mp ht).2⟩ y ∧ A.sourceGraph.closure.Step x y) :
    Pull a DecP OrdPull q := by
  refine ⟨ht, ?_⟩
  unfold PullBody
  split
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i heq; rw [hobs] at heq; cases heq
  · rename_i u' v' heq
    rw [hobs] at heq
    obtain ⟨rfl, rfl⟩ := PathPremises.Shape.path.inj heq
    exact hp
  · rename_i heq; rw [hobs] at heq; cases heq

theorem pull_of_ordinary {a : ActionOf A B} {DecP : B.State → A.State → Prop}
    {OrdPull : Query B.root → Prop} {q : Query B.root} (ht : Motion.Typed B.root q)
    (hobs : observe q = .ordinary) (ho : OrdPull q) :
    Pull a DecP OrdPull q := by
  refine ⟨ht, ?_⟩
  unfold PullBody
  split <;> simp_all

/-- Explicit, non-circular conservative-extension hypotheses isolating every source
of fresh symbols in `B.system`. Chain closures (`Motion.Changes`, `ReflTransGen`,
`Direct.conversion`, `B.permits` `before`/`after` chains, and `conversion_iff`)
are discharged once and for all by `conservative_saturated`. -/
structure ConservativeExtension (a : ActionOf A B)
    (DecP : B.State → A.State → Prop) (OrdPull : Query B.root → Prop) : Prop where
  decodes_self : ∀ x : A.State, DecP (a.state x) x
  decodes_resp_display : ∀ (x r : B.Claim) (fuel : Nat),
    Motion.Display.agrees B.root fuel r.val x.val →
    Pull a DecP OrdPull r.val → Pull a DecP OrdPull x.val
  root_step_decodes : ∀ {q : Query B.root} (ht : Motion.Typed B.root q)
    {u v : Motion.Point B.root.judgments} (hobs : observe q = .step u v),
    Motion.InstanceAt B.root (Pull a DecP OrdPull) q →
    ∀ x : A.State, DecP ⟨u, ((Motion.step_points B.root hobs).mp ht).1⟩ x →
      ∃ y : A.State, DecP ⟨v, ((Motion.step_points B.root hobs).mp ht).2⟩ y ∧ A.sourceGraph.Step x y
  root_eq_decodes_left : ∀ {q : Query B.root} (ht : Motion.Typed B.root q)
    {u v : Motion.Point B.root.judgments} (hobs : observe q = .equation u v),
    Motion.InstanceAt B.root (Pull a DecP OrdPull) q →
    ∀ x : A.State, DecP ⟨u, (Motion.equation_points B.root hobs ht).1⟩ x →
      ∃ y : A.State, DecP ⟨v, (Motion.equation_points B.root hobs ht).2⟩ y ∧ A.sourceGraph.Equiv x y
  root_eq_decodes_right : ∀ {q : Query B.root} (ht : Motion.Typed B.root q)
    {u v : Motion.Point B.root.judgments} (hobs : observe q = .equation u v),
    Motion.InstanceAt B.root (Pull a DecP OrdPull) q →
    ∀ y : A.State, DecP ⟨v, (Motion.equation_points B.root hobs ht).2⟩ y →
      ∃ x : A.State, DecP ⟨u, (Motion.equation_points B.root hobs ht).1⟩ x ∧ A.sourceGraph.Equiv x y
  root_ord_decodes : ∀ {q : Query B.root}, Motion.Typed B.root q →
    observe q = .ordinary →
    Motion.Direct B.root (Pull a DecP OrdPull) q → OrdPull q
  child_decodes : ∀ (k : Program.Key) (center inner : B.Claim),
    B.child k center.val = some inner.val →
    Pull a DecP OrdPull inner.val → Pull a DecP OrdPull center.val
  provider_decodes : ∀ (x : B.Claim) (provider i : Nat) (ps : List B.Claim) (s : Service),
    B.services[provider]? = some s →
    s.supports B.root x.val i (ps.map Subtype.val) →
    (∀ y ∈ ps, Pull a DecP OrdPull y.val) →
    Pull a DecP OrdPull x.val
  eqContext_decodes : ∀ (x inner : B.Claim) (i width : Nat),
    equationContext B.root i x.val = some (width, inner.val) →
    Pull a DecP OrdPull inner.val → Pull a DecP OrdPull x.val

/-- Inductive conservative-extension interface where every premise additionally carries
its `B.closed` inductive hypothesis (non-circularly via `ClosedPull` / `closed_induction`),
enabling automatic discharge of `eqContext_decodes` on equation-free extensions. -/
structure ClosedConservativeExtension (a : ActionOf A B)
    (DecP : B.State → A.State → Prop) (OrdPull : Query B.root → Prop) : Prop where
  decodes_self : ∀ x : A.State, DecP (a.state x) x
  decodes_resp_display : ∀ (x r : B.Claim) (fuel : Nat),
    Motion.Display.agrees B.root fuel r.val x.val →
    B.closed r → Pull a DecP OrdPull r.val → Pull a DecP OrdPull x.val
  root_step_decodes : ∀ {q : Query B.root} (ht : Motion.Typed B.root q)
    {u v : Motion.Point B.root.judgments} (hobs : observe q = .step u v),
    Motion.InstanceAt B.root (ClosedPull a DecP OrdPull) q →
    ∀ x : A.State, DecP ⟨u, ((Motion.step_points B.root hobs).mp ht).1⟩ x →
      ∃ y : A.State, DecP ⟨v, ((Motion.step_points B.root hobs).mp ht).2⟩ y ∧ A.sourceGraph.Step x y
  root_eq_decodes_left : ∀ {q : Query B.root} (ht : Motion.Typed B.root q)
    {u v : Motion.Point B.root.judgments} (hobs : observe q = .equation u v),
    Motion.InstanceAt B.root (ClosedPull a DecP OrdPull) q →
    ∀ x : A.State, DecP ⟨u, (Motion.equation_points B.root hobs ht).1⟩ x →
      ∃ y : A.State, DecP ⟨v, (Motion.equation_points B.root hobs ht).2⟩ y ∧ A.sourceGraph.Equiv x y
  root_eq_decodes_right : ∀ {q : Query B.root} (ht : Motion.Typed B.root q)
    {u v : Motion.Point B.root.judgments} (hobs : observe q = .equation u v),
    Motion.InstanceAt B.root (ClosedPull a DecP OrdPull) q →
    ∀ y : A.State, DecP ⟨v, (Motion.equation_points B.root hobs ht).2⟩ y →
      ∃ x : A.State, DecP ⟨u, (Motion.equation_points B.root hobs ht).1⟩ x ∧ A.sourceGraph.Equiv x y
  root_ord_decodes : ∀ {q : Query B.root}, Motion.Typed B.root q →
    observe q = .ordinary →
    Motion.Direct B.root (ClosedPull a DecP OrdPull) q → OrdPull q
  child_decodes : ∀ (k : Program.Key) (center inner : B.Claim),
    B.child k center.val = some inner.val →
    B.closed inner → Pull a DecP OrdPull inner.val → Pull a DecP OrdPull center.val
  provider_decodes : ∀ (x : B.Claim) (provider i : Nat) (ps : List B.Claim) (s : Service),
    B.services[provider]? = some s →
    s.supports B.root x.val i (ps.map Subtype.val) →
    (∀ y ∈ ps, B.closed y ∧ Pull a DecP OrdPull y.val) →
    Pull a DecP OrdPull x.val
  eqContext_decodes : ∀ (x inner : B.Claim) (i width : Nat),
    equationContext B.root i x.val = some (width, inner.val) →
    B.closed inner → Pull a DecP OrdPull inner.val → Pull a DecP OrdPull x.val

theorem ConservativeExtension.toClosed {a : ActionOf A B} {DecP : B.State → A.State → Prop}
    {OrdPull : Query B.root → Prop} (hce : ConservativeExtension a DecP OrdPull) :
    ClosedConservativeExtension a DecP OrdPull where
  decodes_self := hce.decodes_self
  decodes_resp_display x r fuel hag _ hp := hce.decodes_resp_display x r fuel hag hp
  root_step_decodes := fun {_} ht {_ _} hobs hinst =>
    hce.root_step_decodes ht hobs (Motion.instance_mono B.root (fun _ h => h.2) hinst)
  root_eq_decodes_left := fun {_} ht {_ _} hobs hinst =>
    hce.root_eq_decodes_left ht hobs (Motion.instance_mono B.root (fun _ h => h.2) hinst)
  root_eq_decodes_right := fun {_} ht {_ _} hobs hinst =>
    hce.root_eq_decodes_right ht hobs (Motion.instance_mono B.root (fun _ h => h.2) hinst)
  root_ord_decodes := fun {q} ht hobs hdir => by
    have hchain_mono : ∀ {u v : Motion.Point B.root.judgments},
        EqvGen (PathConversion.equation observe (ClosedPull a DecP OrdPull)) u v →
        EqvGen (PathConversion.equation observe (Pull a DecP OrdPull)) u v := by
      intro u v ch
      induction ch with
      | rel x y hxy => obtain ⟨r, hobs', hcp⟩ := hxy; exact .rel x y ⟨r, hobs', hcp.2⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    have hdir' : Motion.Direct B.root (Pull a DecP OrdPull) q := by
      cases hdir with
      | source inst => exact .source (Motion.instance_mono B.root (fun _ h => h.2) inst)
      | assumption Γ hs c mem valid => exact .assumption Γ hs c mem valid
      | structural q sep valid => exact .structural q sep valid
      | conversion Γ hs ty l r valid chain =>
        exact .conversion Γ hs ty l r valid (hchain_mono chain)
    exact hce.root_ord_decodes ht hobs hdir'
  child_decodes k c i hc _ hp := hce.child_decodes k c i hc hp
  provider_decodes x p i ps s hs hsup hprem :=
    hce.provider_decodes x p i ps s hs hsup (fun y hy => (hprem y hy).2)
  eqContext_decodes x inner i w hctx _ hp := hce.eqContext_decodes x inner i w hctx hp

/-- Automatic `decodes_resp_display` discharge for `DecP = DisplayDecodes a`. -/
theorem displayDecodes_resp_display {a : ActionOf A B} {OrdPull : Query B.root → Prop}
    (hOrd : ∀ (x r : B.Claim) (fuel : Nat),
      Motion.Display.agrees B.root fuel r.val x.val →
      observe x.val = .ordinary → OrdPull r.val → OrdPull x.val) :
    ∀ (x r : B.Claim) (fuel : Nat),
      Motion.Display.agrees B.root fuel r.val x.val →
      Pull a (DisplayDecodes a) OrdPull r.val → Pull a (DisplayDecodes a) OrdPull x.val := by
  intro x r fuel hag hpull
  obtain ⟨⟨nr, Γr, hsr, gr⟩, htr⟩ := r
  obtain ⟨qx, htx⟩ := x
  obtain ⟨h, ks, ps, rfl, facts, hfields, hall⟩ := Motion.Display.agrees_sound B.root hag
  cases gr with
  | equation ty u v =>
    cases h with
    | equation ty' u' v' =>
      simp only [Motion.fields, Option.some.injEq] at hfields
      subst ps
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hall
      have hpr := pull_equation (u := ⟨_, (Motion.equation_points B.root rfl htr).1⟩)
        (v := ⟨_, (Motion.equation_points B.root rfl htr).2⟩) rfl hpull
      have hrelU : DisplayPointRelated B
          ⟨_, (Motion.equation_points B.root rfl htr).1⟩
          ⟨_, (Motion.equation_points B.root rfl htx).1⟩ :=
        ⟨nr, Γr, hsr, ks, ⟨ty, u⟩, ⟨ty', u'⟩, rfl, rfl, facts, hall.1, hall.2.1⟩
      have hrelV : DisplayPointRelated B
          ⟨_, (Motion.equation_points B.root rfl htr).2⟩
          ⟨_, (Motion.equation_points B.root rfl htx).2⟩ :=
        ⟨nr, Γr, hsr, ks, ⟨ty, v⟩, ⟨ty', v'⟩, rfl, rfl, facts, hall.1, hall.2.2⟩
      refine pull_of_equation htx rfl ?_ ?_
      · intro s hs
        obtain ⟨t, ht', heq⟩ := hpr.1 s (displayPointRelated_trans hs (displayPointRelated_symm hrelU))
        exact ⟨t, displayPointRelated_trans ht' hrelV, heq⟩
      · intro t ht'
        obtain ⟨s, hs, heq⟩ := hpr.2 t (displayPointRelated_trans ht' (displayPointRelated_symm hrelV))
        exact ⟨s, displayPointRelated_trans hs hrelU, heq⟩
    | _ => simp [Motion.fields] at hfields
  | step e₁ e₂ =>
    cases h with
    | step e₁' e₂' =>
      simp only [Motion.fields, Option.some.injEq] at hfields
      subst ps
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hall
      have hpr := pull_step (u := ⟨_, ((Motion.step_points B.root rfl).mp htr).1⟩)
        (v := ⟨_, ((Motion.step_points B.root rfl).mp htr).2⟩) rfl hpull
      have hrel1 : DisplayPointRelated B
          ⟨_, ((Motion.step_points B.root rfl).mp htr).1⟩
          ⟨_, ((Motion.step_points B.root rfl).mp htx).1⟩ :=
        ⟨nr, Γr, hsr, ks, e₁, e₁', rfl, rfl, facts, hall.1, hall.2.1⟩
      have hrel2 : DisplayPointRelated B
          ⟨_, ((Motion.step_points B.root rfl).mp htr).2⟩
          ⟨_, ((Motion.step_points B.root rfl).mp htx).2⟩ :=
        ⟨nr, Γr, hsr, ks, e₂, e₂', rfl, rfl, facts, hall.2.2.1, hall.2.2.2⟩
      refine pull_of_step htx rfl ?_
      intro s hs
      obtain ⟨t, ht', hstep⟩ := hpr s (displayPointRelated_trans hs (displayPointRelated_symm hrel1))
      exact ⟨t, displayPointRelated_trans ht' hrel2, hstep⟩
    | _ => simp [Motion.fields] at hfields
  | path e₁ e₂ =>
    cases h with
    | path e₁' e₂' =>
      simp only [Motion.fields, Option.some.injEq] at hfields
      subst ps
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hall
      have hpr := pull_path (u := ⟨_, ((Motion.path_points rfl).mp htr).1⟩)
        (v := ⟨_, ((Motion.path_points rfl).mp htr).2⟩) rfl hpull
      have hrel1 : DisplayPointRelated B
          ⟨_, ((Motion.path_points rfl).mp htr).1⟩
          ⟨_, ((Motion.path_points rfl).mp htx).1⟩ :=
        ⟨nr, Γr, hsr, ks, e₁, e₁', rfl, rfl, facts, hall.1, hall.2.1⟩
      have hrel2 : DisplayPointRelated B
          ⟨_, ((Motion.path_points rfl).mp htr).2⟩
          ⟨_, ((Motion.path_points rfl).mp htx).2⟩ :=
        ⟨nr, Γr, hsr, ks, e₂, e₂', rfl, rfl, facts, hall.2.2.1, hall.2.2.2⟩
      refine pull_of_path htx rfl ?_
      intro s hs
      obtain ⟨t, ht', hstep⟩ := hpr s (displayPointRelated_trans hs (displayPointRelated_symm hrel1))
      exact ⟨t, displayPointRelated_trans ht' hrel2, hstep⟩
    | _ => simp [Motion.fields] at hfields
  | judgment c =>
    cases h with
    | judgment d =>
      exact pull_of_ordinary htx rfl (hOrd ⟨_, htx⟩ ⟨_, htr⟩ fuel hag rfl (pull_ordinary rfl hpull))
    | _ => simp [Motion.fields] at hfields
  | absent _ _ => simp [Motion.fields] at hfields
  | apart _ _ _ => simp [Motion.fields] at hfields

/-- Equation reflection condition kept separate from `ConservativeExtension` so that
positive modal fragments do not require reflection. -/
def DecodesReflects (a : ActionOf A B) (DecP : B.State → A.State → Prop) : Prop :=
  ∀ x y : A.State, DecP (a.state x) y → A.sourceGraph.Equiv x y

/-- Display-graph equation reflection condition for `DecP`. -/
def DisplayDecodesReflects (a : ActionOf A B) (DecP : B.State → A.State → Prop) : Prop :=
  ∀ x y : A.State, DecP (a.state x) y → (displayGraph A).Equiv x y

/-! ### General retraction reflection theorems -/

/-- A positive retraction `r : ActionOf B A` left-inverse to `a` up to `A.sourceGraph.Equiv`
automatically reflects `B.sourceGraph.Equiv` into `A.sourceGraph.Equiv`.
Note that retraction gives reflection only — NOT outgoing coverage (see `LooseToLooseIdle`). -/
theorem retraction_equiv_reflects {a : ActionOf A B} {r : ActionOf B A} {R : Program.Reading A}
    (hr : Positive.Preserves r R)
    (hinv : ∀ x : A.State, A.sourceGraph.Equiv (r.state (a.state x)) x)
    {x z : A.State} (heq : B.sourceGraph.Equiv (a.state x) (a.state z)) :
    A.sourceGraph.Equiv x z :=
  A.sourceGraph.equations.iseqv.trans
    (A.sourceGraph.equations.iseqv.symm (hinv x))
    (A.sourceGraph.equations.iseqv.trans (hr.conversion heq) (hinv z))

/-- A single-step retraction `r : ActionOf B A` reflects `B.sourceGraph.Step`
between images of source states into `A.sourceGraph.Step`. -/
theorem retraction_step_reflects {a : ActionOf A B} {r : ActionOf B A}
    (hr : Positive.Preserves r (.one A))
    (hinv : ∀ x : A.State, A.sourceGraph.Equiv (r.state (a.state x)) x)
    {x z : A.State} (hstep : B.sourceGraph.Step (a.state x) (a.state z)) :
    A.sourceGraph.Step x z := by
  have h1 : A.sourceGraph.Step (r.state (a.state x)) (r.state (a.state z)) := hr.step hstep
  obtain ⟨w, hxw, hwz⟩ := A.sourceGraph.rewrites_resp_left (hinv x) h1
  exact A.sourceGraph.rewrites_resp_right hxw
    (A.sourceGraph.equations.iseqv.trans (A.sourceGraph.equations.iseqv.symm hwz) (hinv z))

/-- A strict retraction reflects all closed derivations on claims fixed by `r ∘ a`. -/
theorem retraction_closed_reflects {a : ActionOf A B} {r : ActionOf B A}
    (hr : StrictRules r) {q : A.Claim} (hinv : r.claim (a.claim q) = q)
    (hclosed : B.closed (a.claim q)) : A.closed q := by
  have hderiv : B.system.Derives (· ∈ ([] : List B.Claim)) (a.claim q) :=
    (B.derives_iff _ _).mpr hclosed
  have hA : A.system.Derives (· ∈ ([] : List A.Claim)) (r.claim (a.claim q)) :=
    hr.consequence hderiv
  rw [hinv] at hA
  exact (A.derives_iff _ _).mp hA

/-- A display-preserving retraction reflects `(displayGraph B).Equiv` into `(displayGraph A).Equiv`. -/
theorem retraction_display_equiv_reflects {a : ActionOf A B} {r : ActionOf B A}
    {R : Program.Reading A}
    (hr : Positive.Preserves r R) (hdisp : DisplayAction r) (hplain : plainTerms B.root)
    (hinv : ∀ x : A.State, (displayGraph A).Equiv (r.state (a.state x)) x)
    {x z : A.State} (heq : (displayGraph B).Equiv (a.state x) (a.state z)) :
    (displayGraph A).Equiv x z :=
  (displayGraph A).equations.iseqv.trans
    ((displayGraph A).equations.iseqv.symm (hinv x))
    ((displayGraph A).equations.iseqv.trans
      (displayGraph_mapEquiv hr hdisp hplain heq) (hinv z))

/-! ### Helper: Programs without equation rules have `Display.Related` equations -/

private theorem related_collLit_set {T : Motion.Theory} {n : Nat} {k : CollType}
    {a x y : Term n} {xs : List (Term n)} {idx : Nat}
    (hget : xs[idx]? = some x) (hrel : Related T x y) :
    Related T (ConstructorNames.collLit k a xs)
      (ConstructorNames.collLit k a (xs.set idx y)) := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      change Related T (ConstructorNames.collCons k a hd (ConstructorNames.collLit k a tl))
        (ConstructorNames.collCons k a y (ConstructorNames.collLit k a tl))
      exact .app (.app (.same _) hrel) (.same _)
    | succ m =>
      simp only [List.getElem?_cons_succ] at hget
      change Related T (ConstructorNames.collCons k a hd (ConstructorNames.collLit k a tl))
        (ConstructorNames.collCons k a hd (ConstructorNames.collLit k a (tl.set m y)))
      exact .app (.same _) (ih hget)

private theorem related_applyAll {T : Motion.Theory} {k n : Nat}
    {f : Term n} {σ τ : Assignment k n}
    (h : ∀ i, Related T (σ i) (τ i)) :
    Related T
      (Mettapedia.GSLT.LanguageDef.DependentSignatures.ConstructorImage.applyAll σ f)
      (Mettapedia.GSLT.LanguageDef.DependentSignatures.ConstructorImage.applyAll τ f) := by
  induction k with
  | zero => exact .same f
  | succ m ih => exact .app (ih (fun i => h i.succ)) (h 0)

private theorem under_related {T : Motion.Theory} {k : Nat} :
    ∀ {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)}
      {a b : Endpoint n} {sub : Query T} {t' u' v' : Term sub.depth},
      under k Γ hs a b = some sub →
      sub.goal = .step ⟨t', u'⟩ ⟨t', v'⟩ →
      Related T u' v' →
      Related T a.value b.value := by
  induction k with
  | zero =>
    intro n Γ hs a b sub t' u' v' hunder hgoal hrel
    simp only [under, Option.some.injEq] at hunder
    subst sub
    simp only [Motion.Goal.step.injEq] at hgoal
    obtain ⟨h1, h2⟩ := hgoal
    rw [congrArg Endpoint.value h1, congrArg Endpoint.value h2]
    exact hrel
  | succ k ih =>
    intro n Γ hs a b sub t' u' v' hunder hgoal hrel
    rw [under] at hunder
    rcases a with ⟨ta, va⟩
    rcases b with ⟨tb, vb⟩
    cases ta with
    | pi dom cod =>
      cases va with
      | lam bodyA =>
        cases tb with
        | pi dom' cod' =>
          cases vb with
          | lam bodyB =>
            dsimp only at hunder
            split at hunder
            · exact .lam (ih hunder hgoal hrel)
            · contradiction
          | _ => simp at hunder
        | _ => simp at hunder
      | _ => simp at hunder
    | _ => simp at hunder

private theorem collectionArgument_preserves_related {T : Motion.Theory} {i j : Nat}
    {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)}
    {ty u v : Term n} {r : Query T}
    (hca : collectionArgument T i ⟨n, Γ, hs, .equation ty u v⟩ = some (j, r))
    (hinner : ∀ {m : Nat} {Δ : Context m} {ks : List (Call T.judgments m)}
      {t' a' b' : Term m}, r = ⟨m, Δ, ks, .equation t' a' b'⟩ → Related T a' b') :
    Related T u v := by
  unfold collectionArgument at hca
  dsimp only at hca
  obtain ⟨⟨f, k, a, xs⟩, hcu, hca⟩ := Option.bind_eq_some_iff.mp hca
  obtain ⟨⟨g, l, b, ys⟩, hcv, hca⟩ := Option.bind_eq_some_iff.mp hca
  obtain ⟨_, hguard, hca⟩ := Option.bind_eq_some_iff.mp hca
  obtain ⟨rfl, rfl, rfl⟩ : f = g ∧ k = l ∧ a = b := by simpa [guard] using hguard
  obtain ⟨x, hx, hca⟩ := Option.bind_eq_some_iff.mp hca
  obtain ⟨y, _, hca⟩ := Option.bind_eq_some_iff.mp hca
  obtain ⟨_, permitted, hres⟩ := Option.bind_eq_some_iff.mp hca
  cases hres
  have hxy : Related T x y := hinner rfl
  have hfind := (Option.guard_eq_some' _).mp permitted
  unfold collectionReplacement at hfind
  dsimp only at hfind
  have hlit_rel : Related T (ConstructorNames.collLit k a xs) (ConstructorNames.collLit k a ys) := by
    have hstep1 := related_collLit_set (T := T) (k := k) (a := a) hx hxy
    cases k with
    | vec => obtain ⟨_, heq⟩ := of_decide_eq_true hfind; rwa [heq] at hstep1
    | hashBag => exact .trans hstep1 (.bag a (of_decide_eq_true hfind))
    | hashSet =>
      have hperm := of_decide_eq_true hfind
      refine .trans hstep1 (.set a fun z => ?_)
      rw [← List.mem_eraseDups (l := xs.set i.unpair.1 y), ← List.mem_eraseDups (l := ys)]
      exact hperm.mem_iff
  have hread_of_wrapped : ∀ {w : Term n} {fn : String} {k' : CollType} {a' : Term n} {zs : List (Term n)},
      collectionFields T w = some (some fn, k', a', zs) →
      ∃ mw, ConstructorNames.unfoldCollLit mw = some (k', a', zs) ∧
        readHead T.entry fn [mw] = some w := by
    intro w fn k' a' zs hcw
    unfold collectionFields at hcw
    split at hcw
    · cases hcw
    · cases w with
      | app fw mw =>
        dsimp only at hcw
        obtain ⟨⟨k1, a1, zs1⟩, hmw, hcw⟩ := Option.bind_eq_some_iff.mp hcw
        obtain ⟨f1, hf1, hcw⟩ := Option.bind_eq_some_iff.mp hcw
        cases hcw
        obtain ⟨rw1, _, hrw1⟩ := List.exists_of_findSome?_eq_some hf1
        refine ⟨mw, hmw, ?_⟩
        rcases hbp : rw1.bareParams with _ | ⟨bp1, _ | _⟩
        · simp [hbp] at hrw1
        · cases bp1 with
          | simple _ ty1 =>
            cases ty1 with
            | collection kind1 _ =>
              simp only [hbp, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hrw1
              obtain ⟨_, hguard1, rfl⟩ := hrw1
              exact (by simpa [guard] using hguard1 :
                k1 = kind1 ∧ readHead T.entry rw1.label [mw] = some (.app fw mw)).2
            | _ => simp [hbp] at hrw1
          | _ => simp [hbp] at hrw1
        · simp [hbp] at hrw1
      | _ => simp at hcw
  cases f with
  | none =>
    unfold collectionFields at hcu hcv
    split at hcu
    · rename_i p hp; cases hcu
      split at hcv
      · rename_i p' hp'; cases hcv
        rw [ConstructorNames.unfoldCollLit_eq hp, ConstructorNames.unfoldCollLit_eq hp']
        exact hlit_rel
      · cases v with
        | app fv mv =>
          dsimp only at hcv
          obtain ⟨_, _, hcv⟩ := Option.bind_eq_some_iff.mp hcv
          obtain ⟨_, _, hcv⟩ := Option.bind_eq_some_iff.mp hcv
          cases hcv
        | _ => simp at hcv
    · cases u with
      | app fu mu =>
        dsimp only at hcu
        obtain ⟨_, _, hcu⟩ := Option.bind_eq_some_iff.mp hcu
        obtain ⟨_, _, hcu⟩ := Option.bind_eq_some_iff.mp hcu
        cases hcu
      | _ => simp at hcu
  | some fn =>
    obtain ⟨mu, hmu, hread1⟩ := hread_of_wrapped hcu
    obtain ⟨mv, hmv, hread2⟩ := hread_of_wrapped hcv
    unfold readHead at hread1 hread2
    cases hctor : constructor T.entry fn with
    | some ci =>
      simp only [hctor, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hread1 hread2
      obtain ⟨v1, hv1, rfl⟩ := hread1
      obtain ⟨v2, hv2, rfl⟩ := hread2
      have hvec1 := (vector_iff [mu] v1).mp hv1
      have hvec2 := (vector_iff [mv] v2).mp hv2
      have hlen : ci.before.arity = 1 := by
        have := congrArg List.length hvec1; simpa [forward] using this.symm
      have harg_rel : ∀ s : Fin ci.before.arity, Related T (v1 s) (v2 s) := by
        intro s
        have hv1s : v1 s = mu := by
          have h0 := congrArg (·[0]?) hvec1
          simp only [forward, List.getElem?_ofFn, hlen,
            Nat.zero_lt_one, ↓reduceDIte, List.getElem?_cons_zero,
            Option.some.injEq] at h0
          have hs_eq : s = (⟨0, hlen ▸ Nat.zero_lt_one⟩ : Fin ci.before.arity).rev := by
            apply Fin.ext; simp [Fin.rev]; omega
          rw [hs_eq]; exact h0.symm
        have hv2s : v2 s = mv := by
          have h0 := congrArg (·[0]?) hvec2
          simp only [forward, List.getElem?_ofFn, hlen,
            Nat.zero_lt_one, ↓reduceDIte, List.getElem?_cons_zero,
            Option.some.injEq] at h0
          have hs_eq : s = (⟨0, hlen ▸ Nat.zero_lt_one⟩ : Fin ci.before.arity).rev := by
            apply Fin.ext; simp [Fin.rev]; omega
          rw [hs_eq]; exact h0.symm
        rw [hv1s, hv2s, ConstructorNames.unfoldCollLit_eq hmu,
          ConstructorNames.unfoldCollLit_eq hmv]
        exact hlit_rel
      exact related_applyAll (fun s => harg_rel _)
    | none =>
      simp only [hctor, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hread1 hread2
      obtain ⟨hd1, hhd1, rfl⟩ := hread1
      obtain ⟨hd2, hhd2, rfl⟩ := hread2
      cases Option.some.inj (hhd1.symm.trans hhd2)
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ConstructorNames.unfoldCollLit_eq hmu, ConstructorNames.unfoldCollLit_eq hmv]
      exact .app (.same _) hlit_rel

private theorem unpackBranch_preserves_related {T : Motion.Theory} {i width : Nat}
    {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)}
    {u v : Term n} {r : Query T}
    (hfind : (T.entry.view.findSome? fun ci => do
        guard (ci.source.available)
        let left ← unpack ci u
        let right ← unpack ci v
        let j ← (List.finRange ci.before.arity).find? fun pos => (ci.change.slots pos).rev.val == i
        let active ← T.entry.symbols.find? fun s => s.label == ci.source.label && s.kind == ci.source.kind
        let field ← active.active.operation.arguments[j.rev.val]?
        let w := field.locals.length
        guard ((forward left).eraseIdx j.rev.val = (forward right).eraseIdx j.rev.val)
        let t := ci.before.arguments.lookup j
        let sub ← under w Γ hs ⟨subst left t, left j⟩ ⟨subst right t, right j⟩
        let .step a b := sub.goal | none
        guard (a.type = b.type)
        return (w, {sub with goal := .equation a.type a.value b.value})) = some (width, r))
    (hinner : ∀ {m : Nat} {Δ : Context m} {ks : List (Call T.judgments m)}
      {t' a' b' : Term m}, r = ⟨m, Δ, ks, .equation t' a' b'⟩ → Related T a' b') :
    Related T u v := by
  obtain ⟨ci, _, hrow⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [bind, pure, Option.bind_eq_some_iff] at hrow
  obtain ⟨_, _, left, hleft, right, hright, j, _, active, _, field, _, _, hoff, sub, hsub, hlast⟩ := hrow
  split at hlast
  · rename_i a' b' hgoal
    obtain ⟨_, hty_ab, hret⟩ := Option.bind_eq_some_iff.mp hlast
    cases hret
    have hty_eq : a'.type = b'.type := by simpa [guard] using hty_ab
    have hrel_j : Related T (left j) (right j) := by
      rcases a' with ⟨ta', va'⟩; rcases b' with ⟨tb', vb'⟩
      dsimp only at hty_eq; subst hty_eq
      exact under_related hsub hgoal (hinner rfl)
    have hoff_eq : (forward left).eraseIdx j.rev.val = (forward right).eraseIdx j.rev.val := by
      simpa [guard] using hoff
    have hall_args : ∀ s : Fin ci.before.arity, Related T (left s) (right s) := by
      intro s
      by_cases hsj : s = j
      · subst hsj; exact hrel_j
      · have hne : s.rev.val ≠ j.rev.val := fun h => hsj (Fin.rev_injective (Fin.ext h))
        have hget : left s = right s := by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := congrArg (·[s.rev.val]?) hoff_eq
            rw [List.getElem?_eraseIdx_of_lt hlt, List.getElem?_eraseIdx_of_lt hlt] at h1
            simp only [forward, List.getElem?_ofFn, s.rev.isLt, ↓reduceDIte,
              Option.some.injEq] at h1
            have hsrev : (⟨s.rev.val, s.rev.isLt⟩ : Fin ci.before.arity).rev = s := by
              rw [Fin.eta, Fin.rev_rev]
            simpa only [hsrev] using h1
          · have hpred : s.rev.val - 1 ≥ j.rev.val := by omega
            have h1 := congrArg (·[s.rev.val - 1]?) hoff_eq
            rw [List.getElem?_eraseIdx_of_ge hpred, List.getElem?_eraseIdx_of_ge hpred] at h1
            have hidx : s.rev.val - 1 + 1 = s.rev.val := by omega
            rw [hidx] at h1
            simp only [forward, List.getElem?_ofFn, s.rev.isLt, ↓reduceDIte,
              Option.some.injEq] at h1
            have hsrev : (⟨s.rev.val, s.rev.isLt⟩ : Fin ci.before.arity).rev = s := by
              rw [Fin.eta, Fin.rev_rev]
            simpa only [hsrev] using h1
        rw [hget]; exact .same _
    rw [← unpack_head ci u left hleft, ← unpack_head ci v right hright]
    exact related_applyAll (fun s => hall_args _)
  · contradiction

private theorem equationContext_preserves_related {T : Motion.Theory} {i width : Nat}
    {q r : Query T} {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)}
    {ty u v : Term n}
    (hq : q = ⟨n, Γ, hs, .equation ty u v⟩)
    (hctx : equationContext T i q = some (width, r))
    (hinner : ∀ {m : Nat} {Δ : Context m} {ks : List (Call T.judgments m)}
      {t' a' b' : Term m}, r = ⟨m, Δ, ks, .equation t' a' b'⟩ → Related T a' b') :
    Related T u v := by
  subst hq
  rcases equationContext_iff.mp ⟨i,hctx⟩ with ⟨slot,hctx⟩ | ⟨_,_,sel,_⟩
  case inr => exact collectionArgument_preserves_related sel hinner
  have hrest :
      (T.entry.view.findSome? fun ci => do
          guard (ci.source.available)
          let left ← unpack ci u
          let right ← unpack ci v
          let j ← (List.finRange ci.before.arity).find? fun pos => (ci.change.slots pos).rev.val == slot
          let active ← T.entry.symbols.find? fun s => s.label == ci.source.label && s.kind == ci.source.kind
          let field ← active.active.operation.arguments[j.rev.val]?
          let w := field.locals.length
          guard ((forward left).eraseIdx j.rev.val = (forward right).eraseIdx j.rev.val)
          let t := ci.before.arguments.lookup j
          let sub ← under w Γ hs ⟨subst left t, left j⟩ ⟨subst right t, right j⟩
          let .step a b := sub.goal | none
          guard (a.type = b.type)
          return (w, {sub with goal := .equation a.type a.value b.value})) = some (width, r) →
      Related T u v := by
    intro h
    exact unpackBranch_preserves_related h hinner
  unfold equationColumn at hctx
  dsimp only at hctx
  cases ty with
  | pi a b =>
    cases u with
    | lam x =>
      cases v with
      | lam y =>
        simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hctx
        obtain ⟨_, _, hlast⟩ := hctx
        cases hlast
        exact .lam (hinner rfl)
      | _ => exact hrest hctx
    | _ => exact hrest hctx
  | _ => exact hrest hctx

/-- In any program with no declared equation rules, no congruence positions, and no
services, every provable equation `P.closed q` (`observe q = .equation u v`) is
witnessed purely by `Motion.Display.Related` on endpoint values (hence `PointRelated`). -/
theorem eq_is_displayRelated_of_no_eq_rules (P : Program)
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = [])
    (hnoSvc : P.services = []) :
    ∀ q : P.Claim, P.closed q →
      ∀ {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
        {ty u v : Term n},
        q.val = ⟨n, Γ, hs, .equation ty u v⟩ → Related P.root u v := by
  let Inv : Query P.root → Prop := fun q =>
    match q.goal with
    | .equation _ u v => Related P.root u v
    | _ => True
  have hEqv : ∀ {x y : Motion.Point P.root.judgments},
      EqvGen (PathConversion.equation observe Inv) x y →
      ∃ (n : Nat) (Γ : Context n) (hs : List (Call P.root.judgments n))
        (ty u v : Term n),
        x = ⟨n, Γ, hs, ⟨ty, u⟩⟩ ∧ y = ⟨n, Γ, hs, ⟨ty, v⟩⟩ ∧ Related P.root u v := by
    intro x y hchain
    induction hchain with
    | rel a b hab =>
      obtain ⟨⟨n, Γ, hs, g⟩, hobs, hinv⟩ := hab
      cases g with
      | equation ty u v =>
        obtain ⟨rfl, rfl⟩ := PathPremises.Shape.equation.inj hobs
        exact ⟨n, Γ, hs, ty, u, v, rfl, rfl, hinv⟩
      | _ => cases hobs
    | refl a =>
      rcases a with ⟨n, Γ, hs, ⟨ty, u⟩⟩
      exact ⟨n, Γ, hs, ty, u, u, rfl, rfl, .same u⟩
    | symm _ _ _ ih =>
      obtain ⟨n, Γ, hs, ty, u, v, h1, h2, hr⟩ := ih
      exact ⟨n, Γ, hs, ty, v, u, h2, h1, .symm hr⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨n, Γ, hs, ty, u, v, h1, h2, hr₁⟩ := ih₁
      obtain ⟨n', Γ', hs', ty', v', w, h3, h4, hr₂⟩ := ih₂
      cases h2.symm.trans h3
      exact ⟨n, Γ, hs, ty, u, w, h1, h4, .trans hr₁ hr₂⟩
  intro q hclosed
  have hq : Inv q.val := by
    refine hclosed Inv nofun ?_ ?_
    · intro r _ hadv
      unfold Motion.Advance at hadv
      rcases r with ⟨n, Γ, hs, g⟩
      cases g with
      | equation ty u v =>
        cases hadv with
        | source inst =>
          obtain ⟨i, m, Δ, ks, σ, heq, _⟩ := inst
          cases hc : (P.root.atIndex i).conclusion with
          | equation ty₀ u₀ v₀ => exact absurd hc (hnoEq i ty₀ u₀ v₀)
          | _ =>
            have hobs := congrArg Motion.observe heq
            rw [Motion.applyAt, Motion.Goal.atSub.eq_def, hc] at hobs
            cases hobs
        | structural _ hsep _ => cases hsep
        | conversion _ _ _ _ _ _ hchain =>
          obtain ⟨_, _, _, _, _, _, h1, h2, hrel⟩ := hEqv hchain
          cases h1; cases h2
          exact hrel
      | _ => trivial
    · intro x use hgrant hprem
      rcases use with ⟨k, center, before, inner, after⟩ | (law | ⟨i, j, ps⟩) | ⟨fuel | i, r⟩
      · exact (P.no_permissions hnoPos hnoSvc k center inner (P.central hgrant)).elim
      · obtain ⟨_, _, _, _, _⟩ := (P.conversion_iff .modulo x law).mp hgrant
        rcases x with ⟨⟨_, _, _, g⟩, _⟩
        cases g <;> trivial
      · obtain ⟨s, hs, _⟩ := (P.provider_iff .modulo x i j ps).mp hgrant
        simp [hnoSvc] at hs
      · have hdisp := Program.display_iff.mp hgrant
        have hr := hprem r List.mem_cons_self
        rcases r with ⟨⟨nr, Γr, hsr, gr⟩, _⟩
        rcases x with ⟨qx, _⟩
        obtain ⟨h, ks, ps, rfl, _, hfields, hall⟩ := Motion.Display.agrees_sound P.root hdisp
        cases h with
        | equation ty' u' v' =>
          cases gr with
          | equation ty u v =>
            simp only [Motion.fields, Option.some.injEq] at hfields
            subst ps
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hall
            exact .trans (.symm hall.2.1) (.trans hr hall.2.2)
          | _ => simp [Motion.fields] at hfields
        | _ => trivial
      · obtain ⟨_, width, hctx⟩ := (P.congruence_iff .modulo x r i).mp hgrant
        have hr := hprem r List.mem_cons_self
        rcases x with ⟨⟨nx, Γx, hsx, gx⟩, _⟩
        cases gx with
        | equation ty u v =>
          refine equationContext_preserves_related rfl hctx ?_
          intro m Δ ks t' a' b' heq
          rw [heq] at hr
          exact hr
        | _ => simp [equationContext] at hctx
  intro n Γ hs ty u v hq_eq
  rw [hq_eq] at hq
  exact hq

theorem sourceEquiv_is_pointRelated_of_no_eq_rules (P : Program)
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = [])
    (hnoSvc : P.services = [])
    {x y : P.State} (heq : P.sourceGraph.Equiv x y) :
    PointRelated P x y := by
  change EqvGen (PathConversion.equation P.view P.closed) x y at heq
  induction heq with
  | rel u v huv =>
    obtain ⟨q, hview, hclosed⟩ := huv
    have hobs := (P.view_equation q u v).mp hview
    rcases q with ⟨⟨n, Γ, hs, g⟩, ht⟩
    cases g with
    | equation ty a b =>
      obtain ⟨hu, hv⟩ := PathPremises.Shape.equation.inj hobs
      have hrel := eq_is_displayRelated_of_no_eq_rules P hnoEq hnoPos hnoSvc ⟨_, ht⟩ hclosed rfl
      exact ⟨n, Γ, hs, ty, a, b, hu.symm, hv.symm, hrel⟩
    | _ => cases hobs
  | refl u => exact pointRelated_refl P u
  | symm _ _ _ ih => exact pointRelated_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact pointRelated_trans ih₁ ih₂

end SaturationInterface

/-! ## Section 3: Main general conservative-growth and modal-transport theorems -/

section MainTheorems

variable {A B : Program} {a : ActionOf A B}
  {DecP : B.State → A.State → Prop} {OrdPull : Query B.root → Prop}

private theorem eqvGen_atPoint_endpoints {u v : Motion.Point B.root.judgments}
    (hchain : EqvGen (PathConversion.equation observe (Pull a DecP OrdPull)) u v) :
    (AtPoint B.root u → AtPoint B.root v) ∧ (AtPoint B.root v → AtPoint B.root u) := by
  induction hchain with
  | rel _ _ hst =>
    obtain ⟨q, hobs, hq, _⟩ := hst
    have hpts := Motion.equation_points B.root hobs hq
    exact ⟨fun _ => hpts.2, fun _ => hpts.1⟩
  | refl => exact ⟨id, id⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨fun h => ih₂.1 (ih₁.1 h), fun h => ih₁.2 (ih₂.2 h)⟩

private theorem pull_eqvGen {u v : Motion.Point B.root.judgments}
    (hchain : EqvGen (PathConversion.equation observe (Pull a DecP OrdPull)) u v) :
    ∀ (hu : AtPoint B.root u) (hv : AtPoint B.root v),
      (∀ x : A.State, DecP ⟨u, hu⟩ x → ∃ y : A.State, DecP ⟨v, hv⟩ y ∧ A.sourceGraph.Equiv x y) ∧
      (∀ y : A.State, DecP ⟨v, hv⟩ y → ∃ x : A.State, DecP ⟨u, hu⟩ x ∧ A.sourceGraph.Equiv x y) := by
  induction hchain with
  | rel s t hst =>
    intro hs ht
    obtain ⟨q, hobs, hp⟩ := hst
    exact pull_equation (u := ⟨s, hs⟩) (v := ⟨t, ht⟩) hobs hp
  | refl s =>
    intro hs _
    exact ⟨fun x hx => ⟨x, hx, .refl _⟩, fun y hy => ⟨y, hy, .refl _⟩⟩
  | symm s t _ ih =>
    intro ht hs
    have h := ih hs ht
    exact ⟨fun x hx => by
      obtain ⟨y, hy, heq⟩ := h.2 x hx
      exact ⟨y, hy, A.sourceGraph.equations.iseqv.symm heq⟩,
      fun y hy => by
      obtain ⟨x, hx, heq⟩ := h.1 y hy
      exact ⟨x, hx, A.sourceGraph.equations.iseqv.symm heq⟩⟩
  | trans s m t h₁ _ ih₁ ih₂ =>
    intro hs ht
    have hm : AtPoint B.root m := (eqvGen_atPoint_endpoints h₁).1 hs
    have p₁ := ih₁ hs hm
    have p₂ := ih₂ hm ht
    exact ⟨fun x hx => by
      obtain ⟨z, hz, hxz⟩ := p₁.1 x hx
      obtain ⟨y, hy, hzy⟩ := p₂.1 z hz
      exact ⟨y, hy, A.sourceGraph.equations.iseqv.trans hxz hzy⟩,
      fun y hy => by
      obtain ⟨z, hz, hzy⟩ := p₂.2 y hy
      obtain ⟨x, hx, hxz⟩ := p₁.2 z hz
      exact ⟨x, hx, A.sourceGraph.equations.iseqv.trans hxz hzy⟩⟩

private theorem closedPull_reflTransGen_mono {u v : Motion.Point B.root.judgments}
    (hchain : ReflTransGen (PathPremises.Edge observe (ClosedPull a DecP OrdPull)) u v) :
    ReflTransGen (PathPremises.Edge observe (Pull a DecP OrdPull)) u v := by
  induction hchain with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨r, hr, hcp⟩ := hstep
    exact ih.tail ⟨r, hr, hcp.2⟩

private theorem closedPull_eqvGen {u v : Motion.Point B.root.judgments}
    (hchain : EqvGen (PathConversion.equation observe (ClosedPull a DecP OrdPull)) u v) :
    EqvGen (PathConversion.equation observe (Pull a DecP OrdPull)) u v := by
  induction hchain with
  | rel s t hst => obtain ⟨q, hobs, hcp⟩ := hst; exact .rel s t ⟨q, hobs, hcp.2⟩
  | refl s => exact .refl s
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem pull_reflTransGen {u v : Motion.Point B.root.judgments}
    (hchain : ReflTransGen (PathPremises.Edge observe (Pull a DecP OrdPull)) u v) :
    ∀ (hu : AtPoint B.root u) (hv : AtPoint B.root v),
      ∀ x : A.State, DecP ⟨u, hu⟩ x →
        ∃ y : A.State, DecP ⟨v, hv⟩ y ∧ A.sourceGraph.closure.Step x y := by
  induction hchain with
  | refl =>
    intro hu _ x hx
    exact ⟨x, hx, GSLT.closure_step_refl (S := A.sourceGraph) x⟩
  | @tail m w _ hedge ih =>
    intro hu hw x hx
    obtain ⟨q, hstep, hpull⟩ := hedge
    have hobs : observe q = .step m w := Motion.observed_step.mp hstep
    have hm : AtPoint B.root m := ((Motion.step_points B.root hobs).mp hpull.1).1
    obtain ⟨z, hz, hxz⟩ := ih hu hm x hx
    obtain ⟨y, hy, hzy⟩ := pull_step (u := ⟨m, hm⟩) (v := ⟨w, hw⟩) hobs hpull z hz
    exact ⟨y, hy, GSLT.closure_step_trans (S := A.sourceGraph) hxz
      (GSLT.closure_step_of_step (S := A.sourceGraph) hzy)⟩

/-- Main saturation theorem: `ConservativeExtension` implies `B.Saturated (Pull a DecP OrdPull)`. -/
theorem conservative_saturated (hce : ConservativeExtension a DecP OrdPull) :
    B.Saturated (Pull a DecP OrdPull) := by
  refine ⟨?_, ?_⟩
  · intro q ht hadv
    unfold Motion.Advance at hadv
    cases hobs : observe q with
    | ordinary =>
      rw [hobs] at hadv
      exact pull_of_ordinary ht hobs (hce.root_ord_decodes ht hobs hadv)
    | equation u v =>
      rw [hobs] at hadv
      cases hadv with
      | source inst =>
        exact pull_of_equation ht hobs
          (hce.root_eq_decodes_left ht hobs inst)
          (hce.root_eq_decodes_right ht hobs inst)
      | assumption => cases hobs
      | structural _ hsep _ =>
        rcases q with ⟨_, _, _, g⟩
        cases g <;> first | cases hsep | cases hobs
      | conversion Γ hs ty l r hcheck hchain =>
        obtain ⟨rfl, rfl⟩ := PathPremises.Shape.equation.inj hobs
        have hpts := Motion.equation_points B.root rfl ht
        have heq := pull_eqvGen hchain hpts.1 hpts.2
        exact pull_of_equation ht rfl heq.1 heq.2
    | step u v =>
      rw [hobs] at hadv
      obtain ⟨l, r, hleft, ⟨q0, hstep0, hinst0⟩, hright⟩ := hadv
      have hobs0 : observe q0 = .step l r := Motion.observed_step.mp hstep0
      have hq0_typed : Motion.Typed B.root q0 := (Motion.opened_children B.root _ hinst0).1
      have hpts0 := (Motion.step_points B.root hobs0).mp hq0_typed
      have hpts := (Motion.step_points B.root hobs).mp ht
      have hL := pull_eqvGen hleft hpts.1 hpts0.1
      have hR := pull_eqvGen hright hpts0.2 hpts.2
      refine pull_of_step ht hobs fun x hx => ?_
      obtain ⟨lx, hlx, hxlx⟩ := hL.1 x hx
      obtain ⟨rx, hrx, hlxrx⟩ := hce.root_step_decodes hq0_typed hobs0 hinst0 lx hlx
      obtain ⟨y, hy, hrxy⟩ := hR.1 rx hrx
      obtain ⟨w, hxw, hrxw⟩ := A.sourceGraph.rewrites_resp_left
        (A.sourceGraph.equations.iseqv.symm hxlx) hlxrx
      exact ⟨y, hy, A.sourceGraph.rewrites_resp_right hxw
        (A.sourceGraph.equations.iseqv.trans (A.sourceGraph.equations.iseqv.symm hrxw) hrxy)⟩
    | path u v =>
      rw [hobs] at hadv
      have hpts := (Motion.path_points hobs).mp ht
      exact pull_of_path ht hobs (pull_reflTransGen hadv hpts.1 hpts.2)
  · intro x use hgrant hprem
    rcases use with ⟨k, center, before, inner, after⟩ | (law | ⟨provider, i, ps⟩) | ⟨fuel | i, r⟩
    · have hcenter_pull : Pull a DecP OrdPull center.val :=
        hce.child_decodes k center inner (B.central hgrant)
          (hprem inner (List.mem_append_right _ List.mem_cons_self))
      have hperm := hgrant
      change B.permits x (k, center, before, inner, after) = true at hperm
      unfold Program.permits at hperm
      obtain ⟨_, hshape⟩ := Bool.and_eq_true_iff.mp hperm
      dsimp only at hshape
      split at hshape
      · obtain rfl := of_decide_eq_true hshape
        exact hcenter_pull
      · unfold PathConversion.aligned at hshape
        split at hshape
        · rename_i sx tx ac bc hx_step hc_step
          obtain ⟨hbefore, hafter⟩ := Bool.and_eq_true_iff.mp hshape
          have hx_obs : observe x.val = .step sx tx := Motion.observed_step.mp hx_step
          have hc_obs : observe center.val = .step ac bc := Motion.observed_step.mp hc_step
          have hchainL : EqvGen (PathConversion.equation observe (Pull a DecP OrdPull)) sx ac := by
            refine (PathConversion.conversion_iff observe (Pull a DecP OrdPull) sx ac).mp ?_
            refine ⟨before.map (fun z => (z.val, false)), hbefore, ?_⟩
            intro u hu
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
            exact hprem z (List.mem_append_left _ hz)
          have hchainR : EqvGen (PathConversion.equation observe (Pull a DecP OrdPull)) bc tx := by
            refine (PathConversion.conversion_iff observe (Pull a DecP OrdPull) bc tx).mp ?_
            refine ⟨after.map (fun z => (z.val, false)), hafter, ?_⟩
            intro u hu
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
            exact hprem z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
          have hptsX := (Motion.step_points B.root hx_obs).mp x.property
          have hptsC := (Motion.step_points B.root hc_obs).mp center.property
          have hL := pull_eqvGen hchainL hptsX.1 hptsC.1
          have hR := pull_eqvGen hchainR hptsC.2 hptsX.2
          refine pull_of_step x.property hx_obs fun s hs => ?_
          obtain ⟨ls, hls, hsls⟩ := hL.1 s hs
          obtain ⟨rs, hrs, hlsrs⟩ := pull_step (u := ⟨ac, hptsC.1⟩) (v := ⟨bc, hptsC.2⟩)
            hc_obs hcenter_pull ls hls
          obtain ⟨t, ht, hrst⟩ := hR.1 rs hrs
          obtain ⟨w, hsw, hrsw⟩ := A.sourceGraph.rewrites_resp_left
            (A.sourceGraph.equations.iseqv.symm hsls) hlsrs
          exact ⟨t, ht, A.sourceGraph.rewrites_resp_right hsw
            (A.sourceGraph.equations.iseqv.trans (A.sourceGraph.equations.iseqv.symm hrsw) hrst)⟩
        · contradiction
    · obtain ⟨_, u, v, hpath, heq⟩ := (B.conversion_iff .modulo x law).mp hgrant
      have hlaw_pull := hprem law List.mem_cons_self
      have hptsL := Motion.equation_points B.root heq law.property
      refine pull_of_path x.property hpath fun s hs => ?_
      obtain ⟨t, ht, heqt⟩ := (pull_equation (u := ⟨u, hptsL.1⟩) (v := ⟨v, hptsL.2⟩)
        heq hlaw_pull).1 s hs
      exact ⟨t, ht, ⟨s, GSLT.MultiStep.refl (S := A.sourceGraph) s, heqt⟩⟩
    · obtain ⟨s, hs, hsup⟩ := (B.provider_iff .modulo x provider i ps).mp hgrant
      exact hce.provider_decodes x provider i ps s hs hsup hprem
    · exact hce.decodes_resp_display x r fuel (Program.display_iff.mp hgrant)
        (hprem r List.mem_cons_self)
    · obtain ⟨_, width, hctx⟩ := (B.congruence_iff .modulo x r i).mp hgrant
      exact hce.eqContext_decodes x r i width hctx (hprem r List.mem_cons_self)

/-- Saturation theorem for `ClosedConservativeExtension` (`B.Saturated (ClosedPull ...)`). -/
theorem closedConservative_saturated (hce : ClosedConservativeExtension a DecP OrdPull) :
    B.Saturated (ClosedPull a DecP OrdPull) := by
  refine ⟨?_, ?_⟩
  · intro q ht hadv
    have hclosed : B.closed ⟨q, ht⟩ :=
      Program.closed_by_rule (Motion.advance_mono B.root (fun _ h => h.1) hadv)
    refine ⟨⟨ht, hclosed⟩, ?_⟩
    unfold Motion.Advance at hadv
    cases hobs : observe q with
    | ordinary =>
      rw [hobs] at hadv
      exact pull_of_ordinary ht hobs (hce.root_ord_decodes ht hobs hadv)
    | equation u v =>
      rw [hobs] at hadv
      cases hadv with
      | source inst =>
        exact pull_of_equation ht hobs
          (hce.root_eq_decodes_left ht hobs inst)
          (hce.root_eq_decodes_right ht hobs inst)
      | assumption => cases hobs
      | structural _ hsep _ =>
        rcases q with ⟨_, _, _, g⟩
        cases g <;> first | cases hsep | cases hobs
      | conversion Γ hs ty l r hcheck hchain =>
        obtain ⟨rfl, rfl⟩ := PathPremises.Shape.equation.inj hobs
        have hpts := Motion.equation_points B.root rfl ht
        have heq := pull_eqvGen (closedPull_eqvGen hchain) hpts.1 hpts.2
        exact pull_of_equation ht rfl heq.1 heq.2
    | step u v =>
      rw [hobs] at hadv
      obtain ⟨l, r, hleft, ⟨q0, hstep0, hinst0⟩, hright⟩ := hadv
      have hobs0 : observe q0 = .step l r := Motion.observed_step.mp hstep0
      have hq0_typed : Motion.Typed B.root q0 := (Motion.opened_children B.root _ hinst0).1
      have hpts0 := (Motion.step_points B.root hobs0).mp hq0_typed
      have hpts := (Motion.step_points B.root hobs).mp ht
      have hL := pull_eqvGen (closedPull_eqvGen hleft) hpts.1 hpts0.1
      have hR := pull_eqvGen (closedPull_eqvGen hright) hpts0.2 hpts.2
      refine pull_of_step ht hobs fun x hx => ?_
      obtain ⟨lx, hlx, hxlx⟩ := hL.1 x hx
      obtain ⟨rx, hrx, hlxrx⟩ := hce.root_step_decodes hq0_typed hobs0 hinst0 lx hlx
      obtain ⟨y, hy, hrxy⟩ := hR.1 rx hrx
      obtain ⟨w, hxw, hrxw⟩ := A.sourceGraph.rewrites_resp_left
        (A.sourceGraph.equations.iseqv.symm hxlx) hlxrx
      exact ⟨y, hy, A.sourceGraph.rewrites_resp_right hxw
        (A.sourceGraph.equations.iseqv.trans (A.sourceGraph.equations.iseqv.symm hrxw) hrxy)⟩
    | path u v =>
      rw [hobs] at hadv
      have hpts := (Motion.path_points hobs).mp ht
      exact pull_of_path ht hobs (pull_reflTransGen (closedPull_reflTransGen_mono hadv) hpts.1 hpts.2)
  · intro x use hgrant hprem
    have hclosed : B.closed x :=
      Program.closed_by_use hgrant (fun y hy => (hprem y hy).1.choose_spec)
    refine ⟨⟨x.property, hclosed⟩, ?_⟩
    rcases use with ⟨k, center, before, inner, after⟩ | (law | ⟨provider, i, ps⟩) | ⟨fuel | i, r⟩
    · have hinner := hprem inner (List.mem_append_right _ List.mem_cons_self)
      have hcenter_pull : Pull a DecP OrdPull center.val :=
        hce.child_decodes k center inner (B.central hgrant) hinner.1.choose_spec hinner.2
      have hperm := hgrant
      change B.permits x (k, center, before, inner, after) = true at hperm
      unfold Program.permits at hperm
      obtain ⟨_, hshape⟩ := Bool.and_eq_true_iff.mp hperm
      dsimp only at hshape
      split at hshape
      · obtain rfl := of_decide_eq_true hshape
        exact hcenter_pull
      · unfold PathConversion.aligned at hshape
        split at hshape
        · rename_i sx tx ac bc hx_step hc_step
          obtain ⟨hbefore, hafter⟩ := Bool.and_eq_true_iff.mp hshape
          have hx_obs : observe x.val = .step sx tx := Motion.observed_step.mp hx_step
          have hc_obs : observe center.val = .step ac bc := Motion.observed_step.mp hc_step
          have hchainL : EqvGen (PathConversion.equation observe (Pull a DecP OrdPull)) sx ac := by
            refine (PathConversion.conversion_iff observe (Pull a DecP OrdPull) sx ac).mp ?_
            refine ⟨before.map (fun z => (z.val, false)), hbefore, ?_⟩
            intro u hu
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
            exact (hprem z (List.mem_append_left _ hz)).2
          have hchainR : EqvGen (PathConversion.equation observe (Pull a DecP OrdPull)) bc tx := by
            refine (PathConversion.conversion_iff observe (Pull a DecP OrdPull) bc tx).mp ?_
            refine ⟨after.map (fun z => (z.val, false)), hafter, ?_⟩
            intro u hu
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
            exact (hprem z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))).2
          have hptsX := (Motion.step_points B.root hx_obs).mp x.property
          have hptsC := (Motion.step_points B.root hc_obs).mp center.property
          have hL := pull_eqvGen hchainL hptsX.1 hptsC.1
          have hR := pull_eqvGen hchainR hptsC.2 hptsX.2
          refine pull_of_step x.property hx_obs fun s hs => ?_
          obtain ⟨ls, hls, hsls⟩ := hL.1 s hs
          obtain ⟨rs, hrs, hlsrs⟩ := pull_step (u := ⟨ac, hptsC.1⟩) (v := ⟨bc, hptsC.2⟩)
            hc_obs hcenter_pull ls hls
          obtain ⟨t, ht, hrst⟩ := hR.1 rs hrs
          obtain ⟨w, hsw, hrsw⟩ := A.sourceGraph.rewrites_resp_left
            (A.sourceGraph.equations.iseqv.symm hsls) hlsrs
          exact ⟨t, ht, A.sourceGraph.rewrites_resp_right hsw
            (A.sourceGraph.equations.iseqv.trans (A.sourceGraph.equations.iseqv.symm hrsw) hrst)⟩
        · contradiction
    · obtain ⟨_, u, v, hpath, heq⟩ := (B.conversion_iff .modulo x law).mp hgrant
      have hlaw_pull := (hprem law List.mem_cons_self).2
      have hptsL := Motion.equation_points B.root heq law.property
      refine pull_of_path x.property hpath fun s hs => ?_
      obtain ⟨t, ht, heqt⟩ := (pull_equation (u := ⟨u, hptsL.1⟩) (v := ⟨v, hptsL.2⟩)
        heq hlaw_pull).1 s hs
      exact ⟨t, ht, ⟨s, GSLT.MultiStep.refl (S := A.sourceGraph) s, heqt⟩⟩
    · obtain ⟨s, hs, hsup⟩ := (B.provider_iff .modulo x provider i ps).mp hgrant
      exact hce.provider_decodes x provider i ps s hs hsup
        (fun y hy => ⟨(hprem y hy).1.choose_spec, (hprem y hy).2⟩)
    · have hr := hprem r List.mem_cons_self
      exact hce.decodes_resp_display x r fuel (Program.display_iff.mp hgrant)
        hr.1.choose_spec hr.2
    · obtain ⟨_, width, hctx⟩ := (B.congruence_iff .modulo x r i).mp hgrant
      have hr := hprem r List.mem_cons_self
      exact hce.eqContext_decodes x r i width hctx hr.1.choose_spec hr.2

/-- Every closed claim of `B` satisfies `Pull a DecP OrdPull`. -/
theorem closedConservative_closed (hce : ClosedConservativeExtension a DecP OrdPull)
    {q : B.Claim} (hclosed : B.closed q) : Pull a DecP OrdPull q.val := by
  have hsat := closedConservative_saturated hce
  exact (hclosed (ClosedPull a DecP OrdPull) nofun hsat.1 hsat.2).2

theorem conservative_closed (hce : ConservativeExtension a DecP OrdPull)
    {q : B.Claim} (hclosed : B.closed q) : Pull a DecP OrdPull q.val :=
  closedConservative_closed hce.toClosed hclosed

/-- Decoding along any `B.sourceGraph.Equiv` starting from a decoded state. -/
theorem closedConservative_equiv_decodes_from (hce : ClosedConservativeExtension a DecP OrdPull)
    {u' v' : B.State} (heq : B.sourceGraph.Equiv u' v') :
    (∀ x : A.State, DecP u' x → ∃ y : A.State, DecP v' y ∧ A.sourceGraph.Equiv x y) ∧
    (∀ y : A.State, DecP v' y → ∃ x : A.State, DecP u' x ∧ A.sourceGraph.Equiv x y) := by
  change EqvGen (PathConversion.equation B.view B.closed) u' v' at heq
  induction heq with
  | rel s' t' hst =>
    obtain ⟨q, hview, hclosed⟩ := hst
    exact pull_equation ((B.view_equation q s' t').mp hview) (closedConservative_closed hce hclosed)
  | refl _ => exact ⟨fun x hx => ⟨x, hx, .refl _⟩, fun y hy => ⟨y, hy, .refl _⟩⟩
  | symm _ _ _ ih =>
    exact ⟨fun x hx => let ⟨y, hy, h⟩ := ih.2 x hx; ⟨y, hy, A.sourceGraph.equations.iseqv.symm h⟩,
      fun y hy => let ⟨x, hx, h⟩ := ih.1 y hy; ⟨x, hx, A.sourceGraph.equations.iseqv.symm h⟩⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨fun x hx => by
      obtain ⟨z, hz, hxz⟩ := ih₁.1 x hx
      obtain ⟨y, hy, hzy⟩ := ih₂.1 z hz
      exact ⟨y, hy, A.sourceGraph.equations.iseqv.trans hxz hzy⟩,
      fun y hy => by
      obtain ⟨z, hz, hzy⟩ := ih₂.2 y hy
      obtain ⟨x, hx, hxz⟩ := ih₁.2 z hz
      exact ⟨x, hx, A.sourceGraph.equations.iseqv.trans hxz hzy⟩⟩

theorem closedConservative_equiv_decodes (hce : ClosedConservativeExtension a DecP OrdPull)
    {x : A.State} {y' : B.State} (heq : B.sourceGraph.Equiv (a.state x) y') :
    ∃ y : A.State, DecP y' y ∧ A.sourceGraph.Equiv x y :=
  (closedConservative_equiv_decodes_from hce heq).1 x (hce.decodes_self x)

theorem conservative_equiv_decodes (hce : ConservativeExtension a DecP OrdPull)
    {x : A.State} {y' : B.State} (heq : B.sourceGraph.Equiv (a.state x) y') :
    ∃ y : A.State, DecP y' y ∧ A.sourceGraph.Equiv x y :=
  closedConservative_equiv_decodes hce.toClosed heq

theorem closedConservative_equiv_reflects (hce : ClosedConservativeExtension a DecP OrdPull)
    (hrefl : DecodesReflects a DecP)
    {x z : A.State} (heq : B.sourceGraph.Equiv (a.state x) (a.state z)) :
    A.sourceGraph.Equiv x z := by
  obtain ⟨y, hy, hxy⟩ := closedConservative_equiv_decodes hce heq
  exact A.sourceGraph.equations.iseqv.trans hxy
    (A.sourceGraph.equations.iseqv.symm (hrefl z y hy))

theorem conservative_equiv_reflects (hce : ConservativeExtension a DecP OrdPull)
    (hrefl : DecodesReflects a DecP)
    {x z : A.State} (heq : B.sourceGraph.Equiv (a.state x) (a.state z)) :
    A.sourceGraph.Equiv x z :=
  closedConservative_equiv_reflects hce.toClosed hrefl heq

theorem closedConservative_step_decodes (hce : ClosedConservativeExtension a DecP OrdPull)
    {x : A.State} {y' : B.State} (hstep : B.sourceGraph.Step (a.state x) y') :
    ∃ y : A.State, DecP y' y ∧ A.sourceGraph.Step x y := by
  obtain ⟨l', r', hxl', ⟨q, hview, hclosed⟩, hr'y'⟩ := hstep
  obtain ⟨l, hl, hxl⟩ := closedConservative_equiv_decodes hce hxl'
  obtain ⟨r, hr, hlr⟩ := pull_step ((B.view_step q l' r').mp hview)
    (closedConservative_closed hce hclosed) l hl
  obtain ⟨y, hy, hry⟩ := (closedConservative_equiv_decodes_from hce hr'y').1 r hr
  obtain ⟨w, hxw, hrw⟩ := A.sourceGraph.rewrites_resp_left
    (A.sourceGraph.equations.iseqv.symm hxl) hlr
  exact ⟨y, hy, A.sourceGraph.rewrites_resp_right hxw
    (A.sourceGraph.equations.iseqv.trans (A.sourceGraph.equations.iseqv.symm hrw) hry)⟩

theorem conservative_step_decodes (hce : ConservativeExtension a DecP OrdPull)
    {x : A.State} {y' : B.State} (hstep : B.sourceGraph.Step (a.state x) y') :
    ∃ y : A.State, DecP y' y ∧ A.sourceGraph.Step x y :=
  closedConservative_step_decodes hce.toClosed hstep

/-! ### Direct `Program.sourceGraph` outgoing coverage and modal transport -/

theorem closedConservative_coversOutgoingAt (hce : ClosedConservativeExtension a DecP OrdPull)
    (hEq : ∀ y' y, DecP y' y → B.sourceGraph.Equiv (a.state y) y')
    (x : A.State) :
    CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x := by
  intro y' hstep
  obtain ⟨y, hy, hxy⟩ := closedConservative_step_decodes hce hstep
  exact ⟨y, hxy, hEq y' y hy⟩

theorem conservative_coversOutgoingAt (hce : ConservativeExtension a DecP OrdPull)
    (hEq : ∀ y' y, DecP y' y → B.sourceGraph.Equiv (a.state y) y')
    (x : A.State) :
    CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x :=
  closedConservative_coversOutgoingAt hce.toClosed hEq x

/-- At any dead state `x` (having no outgoing `A.sourceGraph.Step`), literal
`CoversOutgoingAt A.sourceGraph B.sourceGraph` holds unconditionally with no `hEq` requirement. -/
theorem closedConservative_coversOutgoingAt_of_dead
    (hce : ClosedConservativeExtension a DecP OrdPull)
    {x : A.State} (hdead : ∀ y : A.State, ¬ A.sourceGraph.Step x y) :
    CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x := by
  intro y' hstep
  obtain ⟨y, _, hxy⟩ := closedConservative_step_decodes hce hstep
  exact False.elim (hdead y hxy)

/-- Same-sort outgoing coverage on `Program.sourceGraph` for `DisplayDecodes`:
every `B.sourceGraph.Step (a.state x) y'` decodes to `A.sourceGraph.Step x y`,
and whenever `y'` stays on the literal endpoint type of `a.state y`, `B.sourceGraph.Equiv (a.state y) y'` holds. -/
theorem closedConservative_coversSameSortOutgoingAt
    (hce : ClosedConservativeExtension a (DisplayDecodes a) OrdPull)
    {x₀ : A.State} {y' : B.State}
    (hstep : B.sourceGraph.Step (a.state x₀) y') :
    ∃ y : A.State, A.sourceGraph.Step x₀ y ∧ DisplayDecodes a y' y ∧
      (HEq (a.state y).val.endpoint.type y'.val.endpoint.type →
       B.sourceGraph.Equiv (a.state y) y') := by
  obtain ⟨y, hdec, hxy⟩ := closedConservative_step_decodes hce hstep
  refine ⟨y, hxy, hdec, fun hty => ?_⟩
  have hctxB := B.same_context hstep
  have hctxA := A.same_context hxy
  have hass : HEq (a.state y).val.assumptions y'.val.assumptions := by
    have h1 : HEq (a.state x₀).val.assumptions (a.state y).val.assumptions := by
      rcases x₀ with ⟨⟨nx, Γx, hsx, ex⟩, _⟩
      rcases y with ⟨⟨ny, Γy, hsy, ey⟩, _⟩
      dsimp only at hctxA
      obtain ⟨rfl, _, ha⟩ := hctxA
      obtain rfl := eq_of_heq ha
      exact HEq.rfl
    exact h1.symm.trans hctxB.2.2
  exact displayDecodes_to_equiv_of_sameFiber a hdec hass hty

theorem conservative_transport_point_positive {R : Program.Reading B}
    (hce : ConservativeExtension a DecP OrdPull)
    (hEq : ∀ y' y, DecP y' y → B.sourceGraph.Equiv (a.state y) y')
    (hpres : Positive.Preserves a R)
    {φ : PointFormula A.sourceGraph} {s : A.State}
    (hpos : φ.isPositive = true)
    (hstepPres : ∀ x, NeedsStepPres A.sourceGraph φ .pos s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x) :
    satPoint A.sourceGraph φ s → satPoint B.sourceGraph (φ.map a.state) (a.state s) :=
  actionOf_transport_point_positive hpres hpos hstepPres
    (fun x _ => conservative_coversOutgoingAt hce hEq x)

theorem conservative_transport_point_iff {R : Program.Reading B}
    (hce : ConservativeExtension a DecP OrdPull)
    (hEq : ∀ y' y, DecP y' y → B.sourceGraph.Equiv (a.state y) y')
    (hrefl : DecodesReflects a DecP)
    (hpres : Positive.Preserves a R)
    {φ : PointFormula A.sourceGraph} {s : A.State}
    (hstepPresPos : ∀ x, NeedsStepPres A.sourceGraph φ .pos s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (hstepPresNeg : ∀ x, NeedsStepPres A.sourceGraph φ .neg s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x) :
    satPoint A.sourceGraph φ s ↔ satPoint B.sourceGraph (φ.map a.state) (a.state s) :=
  actionOf_transport_point_iff hpres
    (fun _ _ _ => conservative_equiv_reflects hce hrefl)
    (fun _ _ _ => conservative_equiv_reflects hce hrefl)
    hstepPresPos hstepPresNeg
    (fun x _ => conservative_coversOutgoingAt hce hEq x)
    (fun x _ => conservative_coversOutgoingAt hce hEq x)

theorem conservative_transport_point_iff_of_retraction {R : Program.Reading B}
    {R' : Program.Reading A}
    (hce : ConservativeExtension a DecP OrdPull)
    (hEq : ∀ y' y, DecP y' y → B.sourceGraph.Equiv (a.state y) y')
    (hpres : Positive.Preserves a R)
    {r : ActionOf B A} (hr : Positive.Preserves r R')
    (hinv : ∀ x : A.State, A.sourceGraph.Equiv (r.state (a.state x)) x)
    {φ : PointFormula A.sourceGraph} {s : A.State}
    (hstepPresPos : ∀ x, NeedsStepPres A.sourceGraph φ .pos s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (hstepPresNeg : ∀ x, NeedsStepPres A.sourceGraph φ .neg s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x) :
    satPoint A.sourceGraph φ s ↔ satPoint B.sourceGraph (φ.map a.state) (a.state s) :=
  actionOf_transport_point_iff hpres
    (fun _ _ _ => retraction_equiv_reflects hr hinv)
    (fun _ _ _ => retraction_equiv_reflects hr hinv)
    hstepPresPos hstepPresNeg
    (fun x _ => conservative_coversOutgoingAt hce hEq x)
    (fun x _ => conservative_coversOutgoingAt hce hEq x)

theorem conservative_transport_point_iff_one
    (hce : ConservativeExtension a DecP OrdPull)
    (hEq : ∀ y' y, DecP y' y → B.sourceGraph.Equiv (a.state y) y')
    (hrefl : DecodesReflects a DecP)
    (hpres : Positive.Preserves a (.one B))
    (φ : PointFormula A.sourceGraph) (s : A.State) :
    satPoint A.sourceGraph φ s ↔ satPoint B.sourceGraph (φ.map a.state) (a.state s) :=
  conservative_transport_point_iff hce hEq hrefl hpres
    (fun x _ => preserves_one_preservesStepsAt hpres x)
    (fun x _ => preserves_one_preservesStepsAt hpres x)

theorem conservative_transport_question_iff {R : Program.Reading B}
    (hce : ConservativeExtension a DecP OrdPull)
    (hEq : ∀ y' y, DecP y' y → B.sourceGraph.Equiv (a.state y) y')
    (hrefl : DecodesReflects a DecP)
    (hpres : Positive.Preserves a R)
    {q : ModalReceipts.Question A.State} {s : A.State}
    (hstepPresPos : ∀ x, NeedsStepPres A.sourceGraph (ofQuestion q) .pos s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (hstepPresNeg : ∀ x, NeedsStepPres A.sourceGraph (ofQuestion q) .neg s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x) :
    (logic (ModalReceipts.point A.sourceGraph)).sat q s ↔
      (logic (ModalReceipts.point B.sourceGraph)).sat (q.map a.state id) (a.state s) :=
  ⟨actionOf_transport_question_point (pol := .pos) hpres
      (fun _ _ _ => conservative_equiv_reflects hce hrefl)
      hstepPresPos
      (fun x _ => conservative_coversOutgoingAt hce hEq x),
   actionOf_transport_question_point (pol := .neg) hpres
      (fun _ _ _ => conservative_equiv_reflects hce hrefl)
      hstepPresNeg
      (fun x _ => conservative_coversOutgoingAt hce hEq x)⟩

/-! ### Unconditional `displayGraph` coverage and modal transport -/

theorem closedConservative_display_equiv_decodes_from
    (hce : ClosedConservativeExtension a (DisplayDecodes a) OrdPull)
    {u' v' : B.State} (heq : (displayGraph B).Equiv u' v') :
    (∀ x : A.State, DisplayDecodes a u' x →
      ∃ y : A.State, DisplayDecodes a v' y ∧ (displayGraph A).Equiv x y) ∧
    (∀ y : A.State, DisplayDecodes a v' y →
      ∃ x : A.State, DisplayDecodes a u' x ∧ (displayGraph A).Equiv x y) := by
  change EqvGen _ u' v' at heq
  induction heq with
  | rel s' t' hst =>
    rcases hst with hsrc | hdisp
    · have h := closedConservative_equiv_decodes_from hce hsrc
      exact ⟨fun x hx => let ⟨y, hy, hxy⟩ := h.1 x hx; ⟨y, hy, sourceEquiv_to_displayEquiv hxy⟩,
        fun y hy => let ⟨x, hx, hxy⟩ := h.2 y hy; ⟨x, hx, sourceEquiv_to_displayEquiv hxy⟩⟩
    · exact ⟨fun x hx => ⟨x, displayPointRelated_trans hx hdisp, .refl _⟩,
        fun y hy => ⟨y, displayPointRelated_trans hy (displayPointRelated_symm hdisp), .refl _⟩⟩
  | refl _ => exact ⟨fun x hx => ⟨x, hx, .refl _⟩, fun y hy => ⟨y, hy, .refl _⟩⟩
  | symm _ _ _ ih =>
    exact ⟨fun x hx => let ⟨y, hy, h⟩ := ih.2 x hx; ⟨y, hy, (displayGraph A).equations.iseqv.symm h⟩,
      fun y hy => let ⟨x, hx, h⟩ := ih.1 y hy; ⟨x, hx, (displayGraph A).equations.iseqv.symm h⟩⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨fun x hx => by
      obtain ⟨z, hz, hxz⟩ := ih₁.1 x hx
      obtain ⟨y, hy, hzy⟩ := ih₂.1 z hz
      exact ⟨y, hy, (displayGraph A).equations.iseqv.trans hxz hzy⟩,
      fun y hy => by
      obtain ⟨z, hz, hzy⟩ := ih₂.2 y hy
      obtain ⟨x, hx, hxz⟩ := ih₁.2 z hz
      exact ⟨x, hx, (displayGraph A).equations.iseqv.trans hxz hzy⟩⟩

theorem closedConservative_display_equiv_decodes
    (hce : ClosedConservativeExtension a (DisplayDecodes a) OrdPull)
    {x : A.State} {y' : B.State} (heq : (displayGraph B).Equiv (a.state x) y') :
    ∃ y : A.State, DisplayDecodes a y' y ∧ (displayGraph A).Equiv x y :=
  (closedConservative_display_equiv_decodes_from hce heq).1 x (displayDecodes_self a x)

theorem closedConservative_display_equiv_reflects
    (hce : ClosedConservativeExtension a (DisplayDecodes a) OrdPull)
    (hrefl : DisplayDecodesReflects a (DisplayDecodes a))
    {x z : A.State} (heq : (displayGraph B).Equiv (a.state x) (a.state z)) :
    (displayGraph A).Equiv x z := by
  obtain ⟨y, hy, hxy⟩ := closedConservative_display_equiv_decodes hce heq
  exact (displayGraph A).equations.iseqv.trans hxy
    ((displayGraph A).equations.iseqv.symm (hrefl z y hy))

/-- Unconditional outgoing coverage at EVERY source state on `displayGraph`
(no same-sort restriction and no `Retypes` assumption needed). -/
theorem closedConservative_display_coversOutgoingAt
    (hce : ClosedConservativeExtension a (DisplayDecodes a) OrdPull) (x : A.State) :
    CoversOutgoingAt (displayGraph A) (displayGraph B) a.state x := by
  intro y' hstep
  obtain ⟨l', r', hxl', ⟨q, hview, hclosed⟩, hr'y'⟩ := hstep
  obtain ⟨l, hl, hxl⟩ := closedConservative_display_equiv_decodes hce hxl'
  obtain ⟨r, hr, hlr⟩ := pull_step ((B.view_step q l' r').mp hview)
    (closedConservative_closed hce hclosed) l hl
  obtain ⟨y, hy, hry⟩ := (closedConservative_display_equiv_decodes_from hce hr'y').1 r hr
  have hlr_d : (displayGraph A).Step l r := sourceStep_to_displayStep hlr
  obtain ⟨w, hxw, hrw⟩ := (displayGraph A).rewrites_resp_left
    ((displayGraph A).equations.iseqv.symm hxl) hlr_d
  exact ⟨y,
    (displayGraph A).rewrites_resp_right hxw
      ((displayGraph A).equations.iseqv.trans ((displayGraph A).equations.iseqv.symm hrw) hry),
    displayDecodes_to_displayEquiv a hy⟩

theorem conservative_display_coversOutgoingAt
    (hce : ConservativeExtension a (DisplayDecodes a) OrdPull) (x : A.State) :
    CoversOutgoingAt (displayGraph A) (displayGraph B) a.state x :=
  closedConservative_display_coversOutgoingAt hce.toClosed x

theorem closedConservative_display_transport_point_positive {R : Program.Reading B}
    (hce : ClosedConservativeExtension a (DisplayDecodes a) OrdPull)
    (hpres : Positive.Preserves a R) (hdisp : DisplayAction a) (hplain : plainTerms A.root)
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (hpos : φ.isPositive = true)
    (hstepPres : ∀ x, NeedsStepPres (displayGraph A) φ .pos s x →
      PreservesStepsAt (displayGraph A) (displayGraph B) a.state x) :
    satPoint (displayGraph A) φ s → satPoint (displayGraph B) (φ.map a.state) (a.state s) :=
  transport_point_positive hpos
    (fun _ _ _ => displayGraph_mapEquiv hpres hdisp hplain)
    hstepPres
    (fun x _ => closedConservative_display_coversOutgoingAt hce x)

theorem closedConservative_display_transport_point_iff
    (hce : ClosedConservativeExtension a (DisplayDecodes a) OrdPull)
    (hrefl : DisplayDecodesReflects a (DisplayDecodes a))
    (hpres : Positive.Preserves a (.one B)) (hdisp : DisplayAction a) (hplain : plainTerms A.root)
    (φ : PointFormula (displayGraph A)) (s : A.State) :
    satPoint (displayGraph A) φ s ↔ satPoint (displayGraph B) (φ.map a.state) (a.state s) :=
  transport_point_iff
    ⟨fun _ _ _ => displayGraph_mapEquiv hpres hdisp hplain,
     fun _ _ _ => closedConservative_display_equiv_reflects hce hrefl,
     fun x _ => displayGraph_preservesStepsAt hpres hdisp hplain x,
     fun x _ => closedConservative_display_coversOutgoingAt hce x⟩
    ⟨fun _ _ _ => displayGraph_mapEquiv hpres hdisp hplain,
     fun _ _ _ => closedConservative_display_equiv_reflects hce hrefl,
     fun x _ => displayGraph_preservesStepsAt hpres hdisp hplain x,
     fun x _ => closedConservative_display_coversOutgoingAt hce x⟩

theorem closedConservative_display_transport_question_iff
    (hce : ClosedConservativeExtension a (DisplayDecodes a) OrdPull)
    (hrefl : DisplayDecodesReflects a (DisplayDecodes a))
    (hpres : Positive.Preserves a (.one B)) (hdisp : DisplayAction a) (hplain : plainTerms A.root)
    (q : ModalReceipts.Question A.State) (s : A.State) :
    (logic (ModalReceipts.point (displayGraph A))).sat q s ↔
      (logic (ModalReceipts.point (displayGraph B))).sat (q.map a.state id) (a.state s) :=
  ⟨transport_question_point (pol := .pos)
      ⟨fun _ _ _ => displayGraph_mapEquiv hpres hdisp hplain,
       fun _ _ _ => closedConservative_display_equiv_reflects hce hrefl,
       fun x _ => displayGraph_preservesStepsAt hpres hdisp hplain x,
       fun x _ => closedConservative_display_coversOutgoingAt hce x⟩,
   transport_question_point (pol := .neg)
      ⟨fun _ _ _ => displayGraph_mapEquiv hpres hdisp hplain,
       fun _ _ _ => closedConservative_display_equiv_reflects hce hrefl,
       fun x _ => displayGraph_preservesStepsAt hpres hdisp hplain x,
       fun x _ => closedConservative_display_coversOutgoingAt hce x⟩⟩

end MainTheorems

/-! ## Section 4: Higher-order confluence modulo bag/set displays and typed decoding -/

section HigherOrderDecoding

open AlgebraicParallel (ParRed par_refl)
open EmptyRootConversion (noSchemas develop par_develop)
open ConstructorNames (collLit collNil collCons collNilName collConsName collOf?)
open ConstantExpansion (constantNames expand expandCtx)

/-- Constant names of a substitution instance come either from the template or from
an instantiated argument. -/
theorem constantNames_subst {m n : Nat} (σ : Assignment m n) (t : Term m) :
    ∀ c ∈ constantNames (subst σ t),
      c ∈ constantNames t ∨ ∃ i : Fin m, c ∈ constantNames (σ i) := by
  induction t generalizing n with
  | var i => intro c hc; exact .inr ⟨i, hc⟩
  | const d => intro c hc; exact .inl hc
  | head _ => intro c hc; cases hc
  | pi a b iha ihb | sigma a b iha ihb =>
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · rcases iha σ c h with h' | ⟨i, hi⟩
      · exact .inl (List.mem_append_left _ h')
      · exact .inr ⟨i, hi⟩
    · rcases ihb (liftSub σ) c h with h' | ⟨i, hi⟩
      · exact .inl (List.mem_append_right _ h')
      · cases i using Fin.cases with
        | zero => simp [liftSub, constantNames] at hi
        | succ j =>
          simp only [liftSub, Fin.cases_succ, ConstantExpansion.constantNames_rename] at hi
          exact .inr ⟨j, hi⟩
  | id a b d iha ihb ihd =>
    intro c hc
    rcases List.mem_append.mp hc with hab | hd
    · rcases List.mem_append.mp hab with ha | hb
      · exact (iha σ c ha).imp (fun h => List.mem_append_left _ (List.mem_append_left _ h)) id
      · exact (ihb σ c hb).imp (fun h => List.mem_append_left _ (List.mem_append_right _ h)) id
    · exact (ihd σ c hd).imp (fun h => List.mem_append_right _ h) id
  | lam b ih =>
    intro c hc
    rcases ih (liftSub σ) c hc with h' | ⟨i, hi⟩
    · exact .inl h'
    · cases i using Fin.cases with
      | zero => simp [liftSub, constantNames] at hi
      | succ j =>
        simp only [liftSub, Fin.cases_succ, ConstantExpansion.constantNames_rename] at hi
        exact .inr ⟨j, hi⟩
  | app f a ihf iha | pair f a ihf iha =>
    intro c hc
    rcases List.mem_append.mp hc with hf | ha
    · exact (ihf σ c hf).imp (fun h => List.mem_append_left _ h) id
    · exact (iha σ c ha).imp (fun h => List.mem_append_right _ h) id
  | fst p ih | snd p ih | refl p ih => exact ih σ

theorem constantNames_inst0 {n : Nat} (a : Term n) (b : Term (n + 1)) :
    ∀ c ∈ constantNames (inst0 a b), c ∈ constantNames b ∨ c ∈ constantNames a := by
  intro c hc
  rcases constantNames_subst (subst0 a) b c hc with hb | ⟨i, hi⟩
  · exact .inl hb
  · cases i using Fin.cases with
    | zero => exact .inr hi
    | succ j => simp [subst0, constantNames] at hi

/-- A term is `FreshFree bad` when none of its syntactic constant occurrences satisfy `bad`. -/
def FreshFree (bad : DeclName → Prop) {n : Nat} (t : Term n) : Prop :=
  ∀ c ∈ constantNames t, ¬ bad c

theorem freshFree_rename {bad : DeclName → Prop} {n m : Nat} (ρ : Ren n m) {t : Term n} :
    FreshFree bad (rename ρ t) ↔ FreshFree bad t := by
  simp [FreshFree, ConstantExpansion.constantNames_rename]

theorem freshFree_subst {bad : DeclName → Prop} {m n : Nat} {σ : Assignment m n} {t : Term m}
    (ht : FreshFree bad t) (hσ : ∀ i, FreshFree bad (σ i)) : FreshFree bad (subst σ t) := by
  intro c hc
  rcases constantNames_subst σ t c hc with h | ⟨i, hi⟩
  · exact ht c h
  · exact hσ i c hi

theorem freshFree_inst0 {bad : DeclName → Prop} {n : Nat} {a : Term n} {b : Term (n + 1)}
    (ha : FreshFree bad a) (hb : FreshFree bad b) : FreshFree bad (inst0 a b) := by
  intro c hc
  rcases constantNames_inst0 a b c hc with h | h
  · exact hb c h
  · exact ha c h

theorem freshFree_of_typing {e : Entry} {n : Nat} {Γ : Context n} {t ty : Term n}
    (htyped : FormationSensitive.Typing (rules e) Γ t ty) :
    FreshFree (fun c => (rules e).constantType c = none) t :=
  fun c hc => htyped.constants_declared c hc

theorem freshFree_expand_eq {bad : DeclName → Prop} {b : ConstantExpansion.Bodies Tower.Head}
    (hfix : ∀ c, ¬ bad c → b c = .const c) {n : Nat} {t : Term n} (hf : FreshFree bad t) :
    expand b t = t := by
  have hagree : ∀ c ∈ constantNames t, b c = (fun name => .const name) c :=
    fun c hc => hfix c (hf c hc)
  rw [ConstantExpansion.expand_eq_of_agreement b (fun name => .const name) t hagree]
  exact ConstantExpansion.expand_identity t

theorem freshFree_expand {bad : DeclName → Prop} {b : ConstantExpansion.Bodies Tower.Head}
    (hb : ∀ c, FreshFree bad (b c)) {n : Nat} (t : Term n) :
    FreshFree bad (expand b t) := by
  intro c hc
  rw [ConstantExpansion.constantNames_expand] at hc
  obtain ⟨d, _, hcd⟩ := List.mem_flatMap.mp hc
  exact hb d c hcd

/-- Structural equivalence generated purely by `hashBag` permutations and `hashSet`
membership equivalence, closed under all term constructors. -/
inductive CollEq : {n : Nat} → Term n → Term n → Prop where
  | same {n : Nat} (x : Term n) : CollEq x x
  | symm {n : Nat} {x y : Term n} : CollEq x y → CollEq y x
  | trans {n : Nat} {x y z : Term n} : CollEq x y → CollEq y z → CollEq x z
  | pi {n : Nat} {a a' : Term n} {b b' : Term (n + 1)} :
      CollEq a a' → CollEq b b' → CollEq (.pi a b) (.pi a' b')
  | sigma {n : Nat} {a a' : Term n} {b b' : Term (n + 1)} :
      CollEq a a' → CollEq b b' → CollEq (.sigma a b) (.sigma a' b')
  | id {n : Nat} {a a' x x' y y' : Term n} :
      CollEq a a' → CollEq x x' → CollEq y y' → CollEq (.id a x y) (.id a' x' y')
  | lam {n : Nat} {b b' : Term (n + 1)} : CollEq b b' → CollEq (.lam b) (.lam b')
  | app {n : Nat} {f f' x x' : Term n} :
      CollEq f f' → CollEq x x' → CollEq (.app f x) (.app f' x')
  | pair {n : Nat} {x x' y y' : Term n} :
      CollEq x x' → CollEq y y' → CollEq (.pair x y) (.pair x' y')
  | fst {n : Nat} {p p' : Term n} : CollEq p p' → CollEq (.fst p) (.fst p')
  | snd {n : Nat} {p p' : Term n} : CollEq p p' → CollEq (.snd p) (.snd p')
  | refl {n : Nat} {x x' : Term n} : CollEq x x' → CollEq (.refl x) (.refl x')
  | bag {n : Nat} (a : Term n) {xs ys : List (Term n)} (perm : List.Perm xs ys) :
      CollEq (collLit .hashBag a xs) (collLit .hashBag a ys)
  | set {n : Nat} (a : Term n) {xs ys : List (Term n)} (mem : ∀ x, x ∈ xs ↔ x ∈ ys) :
      CollEq (collLit .hashSet a xs) (collLit .hashSet a ys)

private theorem collLit_ne_lam {n : Nat} {k : CollType} {a : Term n} {xs : List (Term n)}
    {b : Term (n + 1)} : collLit k a xs ≠ .lam b := by
  cases xs <;> simp [collLit, collNil, collCons]

private theorem collLit_ne_pair {n : Nat} {k : CollType} {a : Term n} {xs : List (Term n)}
    {x y : Term n} : collLit k a xs ≠ .pair x y := by
  cases xs <;> simp [collLit, collNil, collCons]

private theorem collLit_ne_const {n : Nat} {k : CollType} {a : Term n} {xs : List (Term n)}
    {c : DeclName} : collLit k a xs ≠ .const c := by
  cases xs <;> simp [collLit, collNil, collCons]

private theorem collLit_ne_app_const {n : Nat} {k : CollType} {a : Term n} {xs : List (Term n)}
    {f : DeclName} {arg : Term n}
    (hf : collOf? collNilName f = none) :
    collLit k a xs ≠ .app (.const f) arg := by
  cases xs with
  | nil =>
    intro h
    simp only [collLit, List.foldr_nil, collNil, Tm.app.injEq, Tm.const.injEq] at h
    rw [← h.1] at hf
    cases k <;> simp [collOf?, collNilName, ConstructorNames.collTag] at hf
  | cons _ _ => simp [collLit, collCons]

private theorem collLit_ne_app_app_const {n : Nat} {k : CollType} {a : Term n} {xs : List (Term n)}
    {f : DeclName} {u v : Term n} :
    collLit k a xs ≠ .app (.app (.const f) u) v := by
  cases xs <;> simp [collLit, collNil, collCons]

private theorem collLit_rename {n m : Nat} (ρ : Ren n m) (k : CollType) (a : Term n)
    (xs : List (Term n)) :
    rename ρ (collLit k a xs) = collLit k (rename ρ a) (xs.map (rename ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change rename ρ (collCons k a x (collLit k a xs)) = _
    simp only [collCons, rename, ih]; rfl

theorem collEq_rename {n m : Nat} (ρ : Ren n m) {x y : Term n} (h : CollEq x y) :
    CollEq (rename ρ x) (rename ρ y) := by
  induction h generalizing m with
  | same => exact .same _
  | symm _ ih => exact .symm (ih ρ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ ρ) (ih₂ ρ)
  | pi _ _ ih₁ ih₂ => exact .pi (ih₁ ρ) (ih₂ (liftRen ρ))
  | sigma _ _ ih₁ ih₂ => exact .sigma (ih₁ ρ) (ih₂ (liftRen ρ))
  | id _ _ _ ih₁ ih₂ ih₃ => exact .id (ih₁ ρ) (ih₂ ρ) (ih₃ ρ)
  | lam _ ih => exact .lam (ih (liftRen ρ))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ ρ) (ih₂ ρ)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ ρ) (ih₂ ρ)
  | fst _ ih => exact .fst (ih ρ)
  | snd _ ih => exact .snd (ih ρ)
  | refl _ ih => exact .refl (ih ρ)
  | bag a perm =>
    rw [collLit_rename, collLit_rename]
    exact .bag _ (perm.map _)
  | set a mem =>
    rw [collLit_rename, collLit_rename]
    exact .set _ (fun z => by simp only [List.mem_map, mem])

theorem collEq_subst_left {m n : Nat} (σ : Assignment m n) {x y : Term m} (h : CollEq x y) :
    CollEq (subst σ x) (subst σ y) := by
  induction h generalizing n with
  | same => exact .same _
  | symm _ ih => exact .symm (ih σ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ σ) (ih₂ σ)
  | pi _ _ ih₁ ih₂ => exact .pi (ih₁ σ) (ih₂ (liftSub σ))
  | sigma _ _ ih₁ ih₂ => exact .sigma (ih₁ σ) (ih₂ (liftSub σ))
  | id _ _ _ ih₁ ih₂ ih₃ => exact .id (ih₁ σ) (ih₂ σ) (ih₃ σ)
  | lam _ ih => exact .lam (ih (liftSub σ))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ σ) (ih₂ σ)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ σ) (ih₂ σ)
  | fst _ ih => exact .fst (ih σ)
  | snd _ ih => exact .snd (ih σ)
  | refl _ ih => exact .refl (ih σ)
  | bag a perm =>
    rw [ConstructorNames.subst_collLit, ConstructorNames.subst_collLit]
    exact .bag _ (perm.map _)
  | set a mem =>
    rw [ConstructorNames.subst_collLit, ConstructorNames.subst_collLit]
    exact .set _ (fun z => by simp only [List.mem_map, mem])

theorem collEq_subst_right {m n : Nat} {σ τ : Assignment m n}
    (h : ∀ i, CollEq (σ i) (τ i)) (t : Term m) : CollEq (subst σ t) (subst τ t) := by
  induction t generalizing n with
  | var i => exact h i
  | const _ | head _ => exact .same _
  | pi _ _ ih₁ ih₂ =>
    refine .pi (ih₁ h) (ih₂ fun i => ?_)
    cases i using Fin.cases with
    | zero => exact .same _
    | succ j => exact collEq_rename wk (h j)
  | sigma _ _ ih₁ ih₂ =>
    refine .sigma (ih₁ h) (ih₂ fun i => ?_)
    cases i using Fin.cases with
    | zero => exact .same _
    | succ j => exact collEq_rename wk (h j)
  | id _ _ _ ih₁ ih₂ ih₃ => exact .id (ih₁ h) (ih₂ h) (ih₃ h)
  | lam _ ih =>
    refine .lam (ih fun i => ?_)
    cases i using Fin.cases with
    | zero => exact .same _
    | succ j => exact collEq_rename wk (h j)
  | app _ _ ih₁ ih₂ => exact .app (ih₁ h) (ih₂ h)
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ h) (ih₂ h)
  | fst _ ih => exact .fst (ih h)
  | snd _ ih => exact .snd (ih h)
  | refl _ ih => exact .refl (ih h)

theorem collEq_inst0 {n : Nat} {a a' : Term n} {b b' : Term (n + 1)}
    (ha : CollEq a a') (hb : CollEq b b') : CollEq (inst0 a b) (inst0 a' b') := by
  refine .trans (collEq_subst_left (subst0 a) hb) (collEq_subst_right ?_ b')
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ _ => exact .same _

private theorem collEq_lam_iff {n : Nat} {u v : Term n} (h : CollEq u v) :
    (∀ b, u = .lam b → ∃ b', v = .lam b' ∧ CollEq b b') ∧
    (∀ b', v = .lam b' → ∃ b, u = .lam b ∧ CollEq b b') := by
  induction h with
  | same => exact ⟨fun b heq => ⟨b, heq, .same b⟩, fun b heq => ⟨b, heq, .same b⟩⟩
  | symm _ ih => exact ⟨fun b hb => let ⟨b', h1, h2⟩ := ih.2 b hb; ⟨b', h1, .symm h2⟩,
      fun b hb => let ⟨b', h1, h2⟩ := ih.1 b hb; ⟨b', h1, .symm h2⟩⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨fun b hb => by
      obtain ⟨bm, hm, h1⟩ := ih₁.1 b hb
      obtain ⟨b', h', h2⟩ := ih₂.1 bm hm
      exact ⟨b', h', .trans h1 h2⟩,
      fun b' hb' => by
      obtain ⟨bm, hm, h2⟩ := ih₂.2 b' hb'
      obtain ⟨b, h, h1⟩ := ih₁.2 bm hm
      exact ⟨b, h, .trans h1 h2⟩⟩
  | lam h => exact ⟨fun _ heq => by cases heq; exact ⟨_, rfl, h⟩,
      fun _ heq => by cases heq; exact ⟨_, rfl, h⟩⟩
  | bag | set => exact ⟨fun _ heq => absurd heq collLit_ne_lam,
      fun _ heq => absurd heq collLit_ne_lam⟩
  | _ => exact ⟨fun _ heq => (nomatch heq), fun _ heq => (nomatch heq)⟩

private theorem collEq_pair_iff {n : Nat} {u v : Term n} (h : CollEq u v) :
    (∀ a b, u = .pair a b → ∃ a' b', v = .pair a' b' ∧ CollEq a a' ∧ CollEq b b') ∧
    (∀ a' b', v = .pair a' b' → ∃ a b, u = .pair a b ∧ CollEq a a' ∧ CollEq b b') := by
  induction h with
  | same => exact ⟨fun a b heq => ⟨a, b, heq, .same _, .same _⟩,
      fun a b heq => ⟨a, b, heq, .same _, .same _⟩⟩
  | symm _ ih =>
    exact ⟨fun a b hab => let ⟨a', b', h1, h2, h3⟩ := ih.2 a b hab; ⟨a', b', h1, .symm h2, .symm h3⟩,
      fun a b hab => let ⟨a', b', h1, h2, h3⟩ := ih.1 a b hab; ⟨a', b', h1, .symm h2, .symm h3⟩⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨fun a b hab => by
      obtain ⟨am, bm, hm, h1a, h1b⟩ := ih₁.1 a b hab
      obtain ⟨a', b', h', h2a, h2b⟩ := ih₂.1 am bm hm
      exact ⟨a', b', h', .trans h1a h2a, .trans h1b h2b⟩,
      fun a' b' hab => by
      obtain ⟨am, bm, hm, h2a, h2b⟩ := ih₂.2 a' b' hab
      obtain ⟨a, b, h, h1a, h1b⟩ := ih₁.2 am bm hm
      exact ⟨a, b, h, .trans h1a h2a, .trans h1b h2b⟩⟩
  | pair ha hb => exact ⟨fun _ _ heq => by cases heq; exact ⟨_, _, rfl, ha, hb⟩,
      fun _ _ heq => by cases heq; exact ⟨_, _, rfl, ha, hb⟩⟩
  | bag | set => exact ⟨fun _ _ heq => absurd heq collLit_ne_pair,
      fun _ _ heq => absurd heq collLit_ne_pair⟩
  | _ => exact ⟨fun _ _ heq => (nomatch heq), fun _ _ heq => (nomatch heq)⟩

private theorem collEq_const_iff {n : Nat} {u v : Term n} (h : CollEq u v) :
    (∀ c, u = .const c → v = .const c) ∧ (∀ c, v = .const c → u = .const c) := by
  induction h with
  | same => exact ⟨fun _ h => h, fun _ h => h⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨fun c h => ih₂.1 c (ih₁.1 c h), fun c h => ih₁.2 c (ih₂.2 c h)⟩
  | bag | set => exact ⟨fun _ h => absurd h collLit_ne_const, fun _ h => absurd h collLit_ne_const⟩
  | _ => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

private theorem collEq_app_const_iff {n : Nat} {f : DeclName}
    (hf : collOf? collNilName f = none) {u v : Term n} (h : CollEq u v) :
    (∀ a, u = .app (.const f) a → ∃ a', v = .app (.const f) a' ∧ CollEq a a') ∧
    (∀ a', v = .app (.const f) a' → ∃ a, u = .app (.const f) a ∧ CollEq a a') := by
  induction h with
  | same => exact ⟨fun a h => ⟨a, h, .same a⟩, fun a h => ⟨a, h, .same a⟩⟩
  | symm _ ih =>
    exact ⟨fun a ha => let ⟨a', h1, h2⟩ := ih.2 a ha; ⟨a', h1, .symm h2⟩,
      fun a ha => let ⟨a', h1, h2⟩ := ih.1 a ha; ⟨a', h1, .symm h2⟩⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨fun a ha => by
      obtain ⟨am, hm, h1⟩ := ih₁.1 a ha
      obtain ⟨a', h', h2⟩ := ih₂.1 am hm
      exact ⟨a', h', .trans h1 h2⟩,
      fun a' ha' => by
      obtain ⟨am, hm, h2⟩ := ih₂.2 a' ha'
      obtain ⟨a, h, h1⟩ := ih₁.2 am hm
      exact ⟨a, h, .trans h1 h2⟩⟩
  | app hfun harg =>
    exact ⟨fun a heq => by
      obtain ⟨rfl, rfl⟩ := Tm.app.inj heq
      have hg := (collEq_const_iff hfun).1 f rfl
      exact ⟨_, congrArg (Tm.app · _) hg, harg⟩,
      fun a' heq => by
      obtain ⟨rfl, rfl⟩ := Tm.app.inj heq
      have hg := (collEq_const_iff hfun).2 f rfl
      exact ⟨_, congrArg (Tm.app · _) hg, harg⟩⟩
  | bag | set =>
    exact ⟨fun _ heq => absurd heq (collLit_ne_app_const hf),
      fun _ heq => absurd heq (collLit_ne_app_const hf)⟩
  | _ => exact ⟨fun _ heq => (nomatch heq), fun _ heq => (nomatch heq)⟩

private theorem collEq_app_collNil_iff {n : Nat} {k : CollType} {u v : Term n} (h : CollEq u v) :
    (∀ c, u = .app (.const (collNilName k)) c → ∃ c', v = .app (.const (collNilName k)) c' ∧ CollEq c c') ∧
    (∀ c', v = .app (.const (collNilName k)) c' → ∃ c, u = .app (.const (collNilName k)) c ∧ CollEq c c') := by
  induction h with
  | same => exact ⟨fun c h => ⟨c, h, .same c⟩, fun c h => ⟨c, h, .same c⟩⟩
  | symm _ ih =>
    exact ⟨fun c h => let ⟨c', h1, h2⟩ := ih.2 c h; ⟨c', h1, .symm h2⟩,
      fun c h => let ⟨c', h1, h2⟩ := ih.1 c h; ⟨c', h1, .symm h2⟩⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨fun c h => let ⟨cm, hm, h1⟩ := ih₁.1 c h; let ⟨c', h', h2⟩ := ih₂.1 cm hm; ⟨c', h', .trans h1 h2⟩,
      fun c h => let ⟨cm, hm, h2⟩ := ih₂.2 c h; let ⟨c', h', h1⟩ := ih₁.2 cm hm; ⟨c', h', .trans h1 h2⟩⟩
  | app hf' ha' =>
    exact ⟨fun c he => by obtain ⟨rfl, rfl⟩ := Tm.app.inj he; exact ⟨_, congrArg (Tm.app · _) ((collEq_const_iff hf').1 _ rfl), ha'⟩,
      fun c he => by obtain ⟨rfl, rfl⟩ := Tm.app.inj he; exact ⟨_, congrArg (Tm.app · _) ((collEq_const_iff hf').2 _ rfl), ha'⟩⟩
  | @bag _ a0 xs0 ys0 perm =>
    constructor
    · intro c he
      cases xs0 with
      | nil => have hy0 := perm.nil_eq.symm; subst hy0; exact ⟨c, he, .same c⟩
      | cons _ _ => simp [collLit, collCons] at he
    · intro c he
      cases ys0 with
      | nil => have hx0 := perm.symm.nil_eq.symm; subst hx0; exact ⟨c, he, .same c⟩
      | cons _ _ => simp [collLit, collCons] at he
  | @set _ a0 xs0 ys0 mem =>
    constructor
    · intro c he
      cases xs0 with
      | nil =>
        have hy0 : ys0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => by simpa using (mem z).mpr hz
        subst hy0; exact ⟨c, he, .same c⟩
      | cons _ _ => simp [collLit, collCons] at he
    · intro c he
      cases ys0 with
      | nil =>
        have hx0 : xs0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => by simpa using (mem z).mp hz
        subst hx0; exact ⟨c, he, .same c⟩
      | cons _ _ => simp [collLit, collCons] at he
  | _ => exact ⟨fun _ he => (nomatch he), fun _ he => (nomatch he)⟩

private theorem collEq_app_app_const_iff {n : Nat} {u v : Term n} (h : CollEq u v) :
    (∀ f a b, u = .app (.app (.const f) a) b →
      ∃ a' b', v = .app (.app (.const f) a') b' ∧ CollEq a a' ∧ CollEq b b') ∧
    (∀ f a' b', v = .app (.app (.const f) a') b' →
      ∃ a b, u = .app (.app (.const f) a) b ∧ CollEq a a' ∧ CollEq b b') := by
  induction h with
  | same => exact ⟨fun f a b h => ⟨a, b, h, .same _, .same _⟩,
      fun f a b h => ⟨a, b, h, .same _, .same _⟩⟩
  | symm _ ih =>
    exact ⟨fun f a b h => let ⟨a', b', h1, h2, h3⟩ := ih.2 f a b h; ⟨a', b', h1, .symm h2, .symm h3⟩,
      fun f a b h => let ⟨a', b', h1, h2, h3⟩ := ih.1 f a b h; ⟨a', b', h1, .symm h2, .symm h3⟩⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨fun f a b h => by
      obtain ⟨am, bm, hm, h1a, h1b⟩ := ih₁.1 f a b h
      obtain ⟨a', b', h', h2a, h2b⟩ := ih₂.1 f am bm hm
      exact ⟨a', b', h', .trans h1a h2a, .trans h1b h2b⟩,
      fun f a' b' h => by
      obtain ⟨am, bm, hm, h2a, h2b⟩ := ih₂.2 f a' b' h
      obtain ⟨a, b, h0, h1a, h1b⟩ := ih₁.2 f am bm hm
      exact ⟨a, b, h0, .trans h1a h2a, .trans h1b h2b⟩⟩
  | app hfun harg =>
    constructor
    · intro f a b heq
      obtain ⟨rfl, rfl⟩ := Tm.app.inj heq
      cases hfn : collOf? collNilName f with
      | none =>
        obtain ⟨a', hfa', ha⟩ := (collEq_app_const_iff hfn hfun).1 a rfl
        exact ⟨a', _, by rw [hfa'], ha, harg⟩
      | some k =>
        have hf_eq := ConstructorNames.collOf?_eq_some hfn
        subst hf_eq
        obtain ⟨a', hfa', ha⟩ := (collEq_app_collNil_iff hfun).1 a rfl
        exact ⟨a', _, by rw [hfa'], ha, harg⟩
    · intro f a' b' heq
      obtain ⟨rfl, rfl⟩ := Tm.app.inj heq
      cases hfn : collOf? collNilName f with
      | none =>
        obtain ⟨a, hfa, ha⟩ := (collEq_app_const_iff hfn hfun).2 a' rfl
        exact ⟨a, _, by rw [hfa], ha, harg⟩
      | some k =>
        have hf_eq := ConstructorNames.collOf?_eq_some hfn
        subst hf_eq
        obtain ⟨a, hfa, ha⟩ := (collEq_app_collNil_iff hfun).2 a' rfl
        exact ⟨a, _, by rw [hfa], ha, harg⟩
  | bag | set =>
    exact ⟨fun _ _ _ heq => absurd heq collLit_ne_app_app_const,
      fun _ _ _ heq => absurd heq collLit_ne_app_app_const⟩
  | _ => exact ⟨fun _ _ _ heq => (nomatch heq), fun _ _ _ heq => (nomatch heq)⟩

private theorem develop_collLit {n : Nat} (k : CollType) (a : Term n) (xs : List (Term n)) :
    develop (collLit k a xs) = collLit k (develop a) (xs.map develop) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change develop (collCons k a x (collLit k a xs)) = _
    simp only [collCons, develop, ih]
    rfl

/-- Complete development (`EmptyRootConversion.develop`) respects `CollEq`. -/
theorem develop_collEq {n : Nat} {x y : Term n} (h : CollEq x y) :
    CollEq (develop x) (develop y) := by
  induction h with
  | same => exact .same _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | pi _ _ ih₁ ih₂ => exact .pi ih₁ ih₂
  | sigma _ _ ih₁ ih₂ => exact .sigma ih₁ ih₂
  | id _ _ _ ih₁ ih₂ ih₃ => exact .id ih₁ ih₂ ih₃
  | lam _ ih => exact .lam ih
  | @app _ f f' a a' hf ha ihf iha =>
    cases f with
    | lam b =>
      obtain ⟨b', rfl, _⟩ := (collEq_lam_iff hf).1 b rfl
      simp only [develop] at ihf ⊢
      obtain ⟨b'', heq, hrel⟩ := (collEq_lam_iff ihf).1 (develop b) rfl
      cases Tm.lam.inj heq
      exact collEq_inst0 iha hrel
    | _ =>
      cases f' with
      | lam b' =>
        obtain ⟨b, hbad, _⟩ := (collEq_lam_iff hf).2 b' rfl
        cases hbad
      | _ => exact .app ihf iha
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | @fst _ p p' hp ihp =>
    cases p with
    | pair a b =>
      obtain ⟨a', b', rfl, _, _⟩ := (collEq_pair_iff hp).1 a b rfl
      simp only [develop] at ihp ⊢
      obtain ⟨a'', b'', heq, ha, _⟩ := (collEq_pair_iff ihp).1 (develop a) (develop b) rfl
      obtain ⟨rfl, rfl⟩ := Tm.pair.inj heq
      exact ha
    | _ =>
      cases p' with
      | pair a' b' =>
        obtain ⟨_, _, hbad, _, _⟩ := (collEq_pair_iff hp).2 a' b' rfl
        cases hbad
      | _ => exact .fst ihp
  | @snd _ p p' hp ihp =>
    cases p with
    | pair a b =>
      obtain ⟨a', b', rfl, _, _⟩ := (collEq_pair_iff hp).1 a b rfl
      simp only [develop] at ihp ⊢
      obtain ⟨a'', b'', heq, _, hb⟩ := (collEq_pair_iff ihp).1 (develop a) (develop b) rfl
      obtain ⟨rfl, rfl⟩ := Tm.pair.inj heq
      exact hb
    | _ =>
      cases p' with
      | pair a' b' =>
        obtain ⟨_, _, hbad, _, _⟩ := (collEq_pair_iff hp).2 a' b' rfl
        cases hbad
      | _ => exact .snd ihp
  | refl _ ih => exact .refl ih
  | bag a perm =>
    rw [develop_collLit, develop_collLit]
    exact .bag _ (perm.map develop)
  | set a mem =>
    rw [develop_collLit, develop_collLit]
    exact .set _ (fun z => by simp only [List.mem_map, mem])

/-- One parallel β/Σ/head step modulo `CollEq` on both sides. -/
def StepMod {n : Nat} (s t : Term n) : Prop :=
  ∃ s' t', CollEq s s' ∧ ParRed Tower.rules.headEq noSchemas s' t' ∧ CollEq t' t

theorem stepMod_refl {n : Nat} (s : Term n) : StepMod s s :=
  ⟨s, s, .same s, par_refl s, .same s⟩

theorem stepMod_of_collEq {n : Nat} {s t : Term n} (h : CollEq s t) : StepMod s t :=
  ⟨s, s, .same s, par_refl s, h⟩

theorem stepMod_of_parRed {n : Nat} {s t : Term n}
    (h : ParRed Tower.rules.headEq noSchemas s t) : StepMod s t :=
  ⟨s, t, .same s, h, .same t⟩

/-- `StepMod` satisfies the one-step triangle property to `develop s`. -/
theorem stepMod_develop {n : Nat} {s t : Term n} (h : StepMod s t) : StepMod t (develop s) := by
  obtain ⟨s', t', hss', hpar, ht't⟩ := h
  exact ⟨t', develop s', .symm ht't, par_develop LevelTower.headEq_symmetric hpar,
    develop_collEq (.symm hss')⟩

/-- Exact one-step diamond property of `StepMod`. -/
theorem stepMod_diamond {n : Nat} {s u v : Term n} (hu : StepMod s u) (hv : StepMod s v) :
    ∃ w, StepMod u w ∧ StepMod v w :=
  ⟨develop s, stepMod_develop hu, stepMod_develop hv⟩

/-- Exact `k`-step `StepMod` chain. -/
inductive StepModN {n : Nat} : Nat → Term n → Term n → Prop where
  | zero (x : Term n) : StepModN 0 x x
  | succ {k : Nat} {x y z : Term n} : StepMod x y → StepModN k y z → StepModN (k + 1) x z

theorem stepModN_to_reflTransGen {n k : Nat} {x y : Term n} (h : StepModN k x y) :
    ReflTransGen StepMod x y := by
  induction h with
  | zero _ => exact .refl
  | succ hxy _ ih => exact .head hxy ih

theorem reflTransGen_to_stepModN {n : Nat} {x y : Term n} (h : ReflTransGen StepMod x y) :
    ∃ k, StepModN k x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero _⟩
  | head hxy _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .succ hxy hk⟩

private theorem stepMod_strip {n k : Nat} {a b c : Term n}
    (hab : StepMod a b) (hac : StepModN k a c) :
    ∃ d, StepMod c d ∧ StepModN k b d := by
  induction hac generalizing b with
  | zero _ => exact ⟨b, hab, .zero b⟩
  | succ ha1 _ ih =>
    obtain ⟨d, hcd, hdevd⟩ := ih (stepMod_develop ha1)
    exact ⟨d, hcd, .succ (stepMod_develop hab) hdevd⟩

/-- Every `k`-step `StepMod` chain is dominated by `develop^[k]`. -/
theorem stepModN_le_developN {n : Nat} :
    ∀ (k : Nat) {a b : Term n}, StepModN k a b → ReflTransGen StepMod b (develop^[k] a)
  | 0, _, _, .zero _ => .refl
  | k + 1, a, b, .succ ha1 hrest => by
    obtain ⟨d, hbd, hdevd⟩ := stepMod_strip (stepMod_develop ha1) hrest
    have ih := stepModN_le_developN k hdevd
    rw [Function.iterate_succ_apply]
    exact .head hbd ih

theorem stepMod_churchRosser_star {n : Nat} {a b c : Term n}
    (hab : ReflTransGen StepMod a b) (hac : ReflTransGen StepMod a c) :
    ∃ d, ReflTransGen StepMod b d ∧ ReflTransGen StepMod c d := by
  have strip_star : ∀ {x y z : Term n}, StepMod x y → ReflTransGen StepMod x z →
      ∃ w, ReflTransGen StepMod y w ∧ StepMod z w := by
    intro x y z hxy hxz
    obtain ⟨k, hk⟩ := reflTransGen_to_stepModN hxz
    obtain ⟨w, hzw, hyw⟩ := stepMod_strip hxy hk
    exact ⟨w, stepModN_to_reflTransGen hyw, hzw⟩
  induction hab using ReflTransGen.head_induction_on generalizing c with
  | refl => exact ⟨c, hac, .refl⟩
  | head hxy _ ih =>
    obtain ⟨m, hym, hcm⟩ := strip_star hxy hac
    obtain ⟨d, hbd, hmd⟩ := ih hym
    exact ⟨d, hbd, .head hcm hmd⟩

private theorem stepCore_to_parRed {n : Nat} {x y : Term n}
    (h : StepCore Tower.rules.computation Tower.rules.headEq x y) :
    ParRed Tower.rules.headEq noSchemas x y := by
  induction h with
  | betaPi _ _ => exact .betaPi (par_refl _) (par_refl _)
  | betaSigmaFst _ _ => exact .betaSigmaFst (par_refl _) (par_refl _)
  | betaSigmaSnd _ _ => exact .betaSigmaSnd (par_refl _) (par_refl _)
  | head heq => exact .headRel heq
  | root h => exact h.elim
  | congPiDom _ ih => exact .pi ih (par_refl _)
  | congPiCod _ ih => exact .pi (par_refl _) ih
  | congSigmaDom _ ih => exact .sigma ih (par_refl _)
  | congSigmaCod _ ih => exact .sigma (par_refl _) ih
  | congIdTy _ ih => exact .id ih (par_refl _) (par_refl _)
  | congIdLeft _ ih => exact .id (par_refl _) ih (par_refl _)
  | congIdRight _ ih => exact .id (par_refl _) (par_refl _) ih
  | congLam _ ih => exact .lam ih
  | congAppFun _ ih => exact .app ih (par_refl _)
  | congAppArg _ ih => exact .app (par_refl _) ih
  | congPairFst _ ih => exact .pair ih (par_refl _)
  | congPairSnd _ ih => exact .pair (par_refl _) ih
  | congFst _ ih => exact .fst ih
  | congSnd _ ih => exact .snd ih
  | congRefl _ ih => exact .refl ih

private theorem stepMod_app {n : Nat} {f g x y : Term n}
    (hf : StepMod f g) (hx : StepMod x y) : StepMod (.app f x) (.app g y) := by
  obtain ⟨f₁, f₂, hf1, hfp, hf2⟩ := hf
  obtain ⟨x₁, x₂, hx1, hxp, hx2⟩ := hx
  exact ⟨.app f₁ x₁, .app f₂ x₂, .app hf1 hx1, .app hfp hxp, .app hf2 hx2⟩

private theorem stepMod_lam {n : Nat} {u v : Term (n + 1)} (h : StepMod u v) :
    StepMod (.lam u) (.lam v) := by
  obtain ⟨u₁, u₂, h1, hp, h2⟩ := h
  exact ⟨.lam u₁, .lam u₂, .lam h1, .lam hp, .lam h2⟩

private theorem stepModStar_app {n : Nat} {f g x y : Term n}
    (hf : ReflTransGen StepMod f g) (hx : ReflTransGen StepMod x y) :
    ReflTransGen StepMod (.app f x) (.app g y) := by
  have h1 : ReflTransGen StepMod (.app f x) (.app g x) := by
    induction hf with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (stepMod_app h (stepMod_refl x))
  have h2 : ReflTransGen StepMod (.app g x) (.app g y) := by
    induction hx with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (stepMod_app (stepMod_refl g) h)
  exact h1.trans h2

private theorem stepModStar_lam {n : Nat} {u v : Term (n + 1)}
    (h : ReflTransGen StepMod u v) : ReflTransGen StepMod (.lam u) (.lam v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (stepMod_lam hstep)

/-- Church-Rosser theorem for `Motion.Display.Related` on any plain theory (`plainTerms T`). -/
theorem related_churchRosser {T : Motion.Theory} (hplain : plainTerms T)
    {n : Nat} {x y : Term n} (h : Related T x y) :
    ∃ w, ReflTransGen StepMod x w ∧ ReflTransGen StepMod y w := by
  induction h with
  | computation hconv =>
    induction hconv with
    | rel a b hstep => exact ⟨b, .single (stepMod_of_parRed (stepCore_to_parRed hstep)), .refl⟩
    | refl a => exact ⟨a, .refl, .refl⟩
    | symm _ _ _ ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h2, h1⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨w₁, h1, h2⟩ := ih₁
      obtain ⟨w₂, h3, h4⟩ := ih₂
      obtain ⟨w, hw1, hw2⟩ := stepMod_churchRosser_star h2 h3
      exact ⟨w, h1.trans hw1, h4.trans hw2⟩
  | same a => exact ⟨a, .refl, .refl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨w₁, h1, h2⟩ := ih₁
    obtain ⟨w₂, h3, h4⟩ := ih₂
    obtain ⟨w, hw1, hw2⟩ := stepMod_churchRosser_star h2 h3
    exact ⟨w, h1.trans hw1, h4.trans hw2⟩
  | symm _ ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h2, h1⟩
  | app _ _ ihf ihx =>
    obtain ⟨wf, hf1, hf2⟩ := ihf
    obtain ⟨wx, hx1, hx2⟩ := ihx
    exact ⟨.app wf wx, stepModStar_app hf1 hx1, stepModStar_app hf2 hx2⟩
  | lam _ ih =>
    obtain ⟨w, h1, h2⟩ := ih
    exact ⟨.lam w, stepModStar_lam h1, stepModStar_lam h2⟩
  | bag a perm => exact ⟨_, .single (stepMod_of_collEq (.bag a perm)), .refl⟩
  | set a mem => exact ⟨_, .single (stepMod_of_collEq (.set a mem)), .refl⟩
  | collapse hsrc hone => simp [Motion.Display.no_reduction hplain hsrc] at hone

private theorem constantNames_collLit_mem {n : Nat} {k : CollType} {a : Term n}
    {xs : List (Term n)} {c : DeclName} :
    c ∈ constantNames (collLit k a xs) ↔
      (xs = [] ∧ (c = collNilName k ∨ c ∈ constantNames a)) ∨
      (xs ≠ [] ∧ (c = collConsName k ∨ c = collNilName k ∨ c ∈ constantNames a ∨
        ∃ x ∈ xs, c ∈ constantNames x)) := by
  induction xs with
  | nil => simp [collLit, collNil, constantNames]
  | cons hd tl ih =>
    change c ∈ constantNames (collCons k a hd (collLit k a tl)) ↔ _
    simp only [collCons, constantNames, List.mem_append, ih,
      ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_and, false_or,
      List.mem_cons, exists_eq_or_imp]
    cases tl with
    | nil =>
      simp only [true_and, not_true_eq_false, false_and, or_false,
        List.not_mem_nil, false_and, exists_false]
      tauto
    | cons _ _ =>
      simp only [reduceCtorEq, false_and, false_or, not_false_eq_true, true_and]
      tauto

theorem collEq_freshFree_iff {bad : DeclName → Prop} {n : Nat} {x y : Term n} (h : CollEq x y) :
    FreshFree bad x ↔ FreshFree bad y := by
  induction h with
  | same => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pi _ _ ih₁ ih₂ | sigma _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at ih₁ ih₂ ⊢
    exact and_congr ih₁ ih₂
  | id _ _ _ ih₁ ih₂ ih₃ =>
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at ih₁ ih₂ ih₃ ⊢
    exact and_congr (and_congr ih₁ ih₂) ih₃
  | lam _ ih | fst _ ih | snd _ ih | refl _ ih => exact ih
  | @bag _ a xs ys perm =>
    have hnil : xs = [] ↔ ys = [] := ⟨fun h => by subst h; exact perm.nil_eq.symm,
      fun h => by subst h; exact perm.symm.nil_eq.symm⟩
    simp only [FreshFree, constantNames_collLit_mem, ne_eq, hnil, perm.mem_iff]
  | @set _ a xs ys mem =>
    have hnil : xs = [] ↔ ys = [] :=
      ⟨fun h => List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
          have := (mem z).mpr hz; simp [h] at this,
       fun h => List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
          have := (mem z).mp hz; simp [h] at this⟩
    simp only [FreshFree, constantNames_collLit_mem, ne_eq, hnil, mem]

private theorem parRed_noSchemas_const {n : Nat} {c : DeclName} {y : Term n}
    (h : ParRed Tower.rules.headEq noSchemas (.const c) y) : y = .const c := by
  generalize hx : (Tm.const c : Term n) = x at h
  cases h with
  | const => cases hx; rfl
  | algebraic imp _ _ _ => exact imp.elim
  | _ => cases hx

private theorem parRed_noSchemas_app_const {n : Nat} {c : DeclName} {a y : Term n}
    (h : ParRed Tower.rules.headEq noSchemas (.app (.const c) a) y) :
    ∃ a', y = .app (.const c) a' ∧ ParRed Tower.rules.headEq noSchemas a a' := by
  generalize hx : (Tm.app (.const c) a : Term n) = x at h
  cases h with
  | app hf ha =>
    cases hx
    obtain rfl := parRed_noSchemas_const hf
    exact ⟨_, rfl, ha⟩
  | betaPi _ _ => cases hx
  | algebraic imp _ _ _ => exact imp.elim
  | _ => cases hx

private theorem parRed_noSchemas_app_app_const {n : Nat} {c : DeclName} {a b y : Term n}
    (h : ParRed Tower.rules.headEq noSchemas (.app (.app (.const c) a) b) y) :
    ∃ a' b', y = .app (.app (.const c) a') b' ∧
      ParRed Tower.rules.headEq noSchemas a a' ∧ ParRed Tower.rules.headEq noSchemas b b' := by
  generalize hx : (Tm.app (.app (.const c) a) b : Term n) = x at h
  cases h with
  | app hf hb =>
    cases hx
    obtain ⟨a', rfl, ha⟩ := parRed_noSchemas_app_const hf
    exact ⟨a', _, rfl, ha, hb⟩
  | betaPi _ _ => cases hx
  | algebraic imp _ _ _ => exact imp.elim
  | _ => cases hx

theorem parRed_freshFree {bad : DeclName → Prop} {n : Nat} {x y : Term n} :
    ParRed Tower.rules.headEq noSchemas x y → FreshFree bad x → FreshFree bad y
  | .var _, hf => hf
  | .const _, hf => hf
  | .head _, hf => hf
  | .headRel _, _ => fun _ hc => by cases hc
  | .pi h₁ h₂, hf => by
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf ⊢
    exact ⟨parRed_freshFree h₁ hf.1, parRed_freshFree h₂ hf.2⟩
  | .sigma h₁ h₂, hf => by
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf ⊢
    exact ⟨parRed_freshFree h₁ hf.1, parRed_freshFree h₂ hf.2⟩
  | .id h₁ h₂ h₃, hf => by
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf ⊢
    exact ⟨⟨parRed_freshFree h₁ hf.1.1, parRed_freshFree h₂ hf.1.2⟩, parRed_freshFree h₃ hf.2⟩
  | .lam (body := u) (body' := v) h, hf => parRed_freshFree (x := u) (y := v) h hf
  | .app h₁ h₂, hf => by
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf ⊢
    exact ⟨parRed_freshFree h₁ hf.1, parRed_freshFree h₂ hf.2⟩
  | .pair h₁ h₂, hf => by
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf ⊢
    exact ⟨parRed_freshFree h₁ hf.1, parRed_freshFree h₂ hf.2⟩
  | .fst (pair := u) (pair' := v) h, hf => parRed_freshFree (x := u) (y := v) h hf
  | .snd (pair := u) (pair' := v) h, hf => parRed_freshFree (x := u) (y := v) h hf
  | .refl (term := u) (term' := v) h, hf => parRed_freshFree (x := u) (y := v) h hf
  | .betaPi hb ha, hf => by
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf
    exact freshFree_inst0 (parRed_freshFree ha hf.2) (parRed_freshFree hb hf.1)
  | .betaSigmaFst h₁ _, hf => by
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf
    exact parRed_freshFree h₁ hf.1
  | .betaSigmaSnd _ h₂, hf => by
    simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf
    exact parRed_freshFree h₂ hf.2
  | .algebraic imp _ _ _, _ => imp.elim

theorem stepMod_freshFree {bad : DeclName → Prop} {n : Nat} {x y : Term n}
    (h : StepMod x y) (hf : FreshFree bad x) : FreshFree bad y := by
  obtain ⟨x', y', hx, hp, hy⟩ := h
  exact (collEq_freshFree_iff hy).mp (parRed_freshFree hp ((collEq_freshFree_iff hx).mp hf))

theorem stepModStar_freshFree {bad : DeclName → Prop} {n : Nat} {x y : Term n}
    (h : ReflTransGen StepMod x y) (hf : FreshFree bad x) : FreshFree bad y := by
  induction h with
  | refl => exact hf
  | tail _ hstep ih => exact stepMod_freshFree hstep ih

private theorem parRed_to_conv {n : Nat} {x y : Term n} :
    ParRed Tower.rules.headEq noSchemas x y →
    Conv Tower.rules.headEq x y Tower.rules.computation
  | .var _ => .refl _
  | .const _ => .refl _
  | .head _ => .refl _
  | .headRel heq => .rel _ _ (.head heq)
  | .pi h₁ h₂ => Conv.congPi (parRed_to_conv h₁) (parRed_to_conv h₂)
  | .sigma h₁ h₂ => Conv.congSigma (parRed_to_conv h₁) (parRed_to_conv h₂)
  | .id h₁ h₂ h₃ => Conv.congId (parRed_to_conv h₁) (parRed_to_conv h₂) (parRed_to_conv h₃)
  | .lam h => Conv.congLam (parRed_to_conv h)
  | .app h₁ h₂ => Conv.congApp (parRed_to_conv h₁) (parRed_to_conv h₂)
  | .pair h₁ h₂ => Conv.congPair (parRed_to_conv h₁) (parRed_to_conv h₂)
  | .fst h => Conv.mapCompatible Tm.fst (fun s => .congFst s) (parRed_to_conv h)
  | .snd h => Conv.mapCompatible Tm.snd (fun s => .congSnd s) (parRed_to_conv h)
  | .refl h => Conv.mapCompatible Tm.refl (fun s => .congRefl s) (parRed_to_conv h)
  | .betaPi hb ha =>
    .trans _ _ _ (Conv.congApp (Conv.congLam (parRed_to_conv hb)) (parRed_to_conv ha))
      (.rel _ _ (.betaPi _ _))
  | .betaSigmaFst h₁ h₂ =>
    .trans _ _ _ (Conv.mapCompatible Tm.fst (fun s => .congFst s)
        (Conv.congPair (parRed_to_conv h₁) (parRed_to_conv h₂)))
      (.rel _ _ (.betaSigmaFst _ _))
  | .betaSigmaSnd h₁ h₂ =>
    .trans _ _ _ (Conv.mapCompatible Tm.snd (fun s => .congSnd s)
        (Conv.congPair (parRed_to_conv h₁) (parRed_to_conv h₂)))
      (.rel _ _ (.betaSigmaSnd _ _))
  | .algebraic imp _ _ _ => imp.elim

private theorem conv_developN {n : Nat} (k : Nat) (x : Term n) :
    Conv Tower.rules.headEq x (develop^[k] x) Tower.rules.computation := by
  induction k with
  | zero => exact .refl x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact .trans _ _ _ ih (parRed_to_conv (par_develop LevelTower.headEq_symmetric (par_refl _)))

/-- A term is `AllFreshReachable bad` when it reduces under `StepMod*` to a `FreshFree bad` term. -/
def AllFreshReachable (bad : DeclName → Prop) {n : Nat} (t : Term n) : Prop :=
  ∃ w, FreshFree bad w ∧ ReflTransGen StepMod t w

theorem allFreshReachable_of_freshFree {bad : DeclName → Prop} {n : Nat} {t : Term n}
    (hf : FreshFree bad t) : AllFreshReachable bad t :=
  ⟨t, hf, .refl⟩

/-- Every `AllFreshReachable` term reaches a `FreshFree` term by pure iterated complete
development (`develop^[k]`), hence by pure β/Σ/head `Conv` without needing bag/set rules. -/
theorem allFreshReachable_develop {bad : DeclName → Prop} {n : Nat} {t : Term n}
    (h : AllFreshReachable bad t) :
    ∃ k, FreshFree bad (develop^[k] t) ∧
      Conv Tower.rules.headEq t (develop^[k] t) Tower.rules.computation := by
  obtain ⟨w, hfw, hred⟩ := h
  obtain ⟨k, hk⟩ := reflTransGen_to_stepModN hred
  exact ⟨k, stepModStar_freshFree (stepModN_le_developN k hk) hfw, conv_developN k t⟩

theorem allFreshReachable_iff_of_stepMod {bad : DeclName → Prop} {n : Nat} {x y : Term n}
    (h : StepMod x y) : AllFreshReachable bad x ↔ AllFreshReachable bad y := by
  constructor
  · rintro ⟨w, hfw, hxw⟩
    obtain ⟨w', hww', hyw'⟩ := stepMod_churchRosser_star hxw (.single h)
    exact ⟨w', stepModStar_freshFree hww' hfw, hyw'⟩
  · rintro ⟨w, hfw, hyw⟩
    exact ⟨w, hfw, .head h hyw⟩

theorem allFreshReachable_iff_of_collEq {bad : DeclName → Prop} {n : Nat} {x y : Term n}
    (h : CollEq x y) : AllFreshReachable bad x ↔ AllFreshReachable bad y :=
  allFreshReachable_iff_of_stepMod (stepMod_of_collEq h)

theorem allFreshReachable_iff_of_parRed {bad : DeclName → Prop} {n : Nat} {x y : Term n}
    (h : ParRed Tower.rules.headEq noSchemas x y) :
    AllFreshReachable bad x ↔ AllFreshReachable bad y :=
  allFreshReachable_iff_of_stepMod (stepMod_of_parRed h)

/-- Exact characterization: on any plain theory `T`, `AllFreshReachable bad t` is equivalent
to `∃ s, FreshFree bad s ∧ Related T s t`. -/
theorem allFreshReachable_iff_related_freshFree {T : Motion.Theory} (hplain : plainTerms T)
    {bad : DeclName → Prop} {n : Nat} {t : Term n} :
    AllFreshReachable bad t ↔ ∃ s, FreshFree bad s ∧ Related T s t := by
  constructor
  · intro h
    obtain ⟨k, hfk, hconv⟩ := allFreshReachable_develop h
    exact ⟨develop^[k] t, hfk, .symm (.computation hconv)⟩
  · rintro ⟨s, hfs, hrel⟩
    obtain ⟨w, hsw, htw⟩ := related_churchRosser hplain hrel
    exact ⟨w, stepModStar_freshFree hsw hfs, htw⟩

/-- Retraction characterization of `AllFreshReachable`: for ANY retraction `r` fixing non-`bad`
constants, `AllFreshReachable bad t` implies pure `Conv (expand r t) t` (hence `Related T (expand r t) t`). -/
theorem allFreshReachable_conv_expand {bad : DeclName → Prop}
    {r : ConstantExpansion.Bodies Tower.Head} (hfix : ∀ c, ¬ bad c → r c = .const c)
    {n : Nat} {t : Term n} (h : AllFreshReachable bad t) :
    Conv Tower.rules.headEq (expand r t) t Tower.rules.computation := by
  obtain ⟨k, hfk, hconv⟩ := allFreshReachable_develop h
  have hexp : Conv Tower.rules.headEq (expand r t) (expand r (develop^[k] t)) Tower.rules.computation :=
    ConstantExpansion.conv_expand (source := Tower.rules.computation) r (fun imp => imp.elim) hconv
  rw [freshFree_expand_eq hfix hfk] at hexp
  exact .trans _ _ _ hexp (.symm _ _ hconv)

theorem allFreshReachable_iff_related_expand {T : Motion.Theory} (hplain : plainTerms T)
    {bad : DeclName → Prop} {r : ConstantExpansion.Bodies Tower.Head}
    (hfix : ∀ c, ¬ bad c → r c = .const c) (hfresh : ∀ c, FreshFree bad (r c))
    {n : Nat} {t : Term n} :
    AllFreshReachable bad t ↔ Related T (expand r t) t := by
  constructor
  · intro h
    exact .computation (allFreshReachable_conv_expand hfix h)
  · intro hrel
    exact (allFreshReachable_iff_related_freshFree hplain).mpr
      ⟨expand r t, freshFree_expand hfresh t, hrel⟩

/-! ### Reusable subterm extraction & congruence combinators for `AllFreshReachable` -/

theorem allFreshReachable_var {bad : DeclName → Prop} {n : Nat} (i : Fin n) :
    AllFreshReachable bad (.var i) :=
  allFreshReachable_of_freshFree (fun _ hc => by cases hc)

theorem allFreshReachable_const_intro {bad : DeclName → Prop} {n : Nat} {c : DeclName}
    (hc : ¬ bad c) : AllFreshReachable bad (.const c : Term n) :=
  allFreshReachable_of_freshFree (fun d hd => by
    obtain rfl := List.mem_singleton.mp hd; exact hc)

theorem allFreshReachable_app {bad : DeclName → Prop} {n : Nat} {f a : Term n}
    (hf : AllFreshReachable bad f) (ha : AllFreshReachable bad a) :
    AllFreshReachable bad (.app f a) := by
  obtain ⟨wf, hfwf, hrf⟩ := hf
  obtain ⟨wa, hfwa, hra⟩ := ha
  refine ⟨.app wf wa, ?_, stepModStar_app hrf hra⟩
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hfwf c h
  · exact hfwa c h

theorem allFreshReachable_lam {bad : DeclName → Prop} {n : Nat} {b : Term (n + 1)}
    (hb : AllFreshReachable bad b) : AllFreshReachable bad (.lam b) := by
  obtain ⟨w, hfw, hr⟩ := hb
  exact ⟨.lam w, hfw, stepModStar_lam hr⟩

/-- Rigid constant extraction: if `AllFreshReachable bad (.const c)`, then `¬ bad c`. -/
theorem allFreshReachable_const {bad : DeclName → Prop} {n : Nat} {c : DeclName}
    (h : AllFreshReachable bad (.const c : Term n)) : ¬ bad c := by
  have hconst_step : ∀ {x y : Term n}, StepMod x y → x = .const c → y = .const c := by
    intro x y hsm hx
    subst hx
    obtain ⟨s', t', h1, hp, h2⟩ := hsm
    obtain rfl := (collEq_const_iff h1).1 c rfl
    obtain rfl := parRed_noSchemas_const hp
    exact (collEq_const_iff h2).1 c rfl
  obtain ⟨w, hfw, hred⟩ := h
  have hw : w = .const c := by
    clear hfw
    induction hred with
    | refl => rfl
    | tail _ hstep ih => exact hconst_step hstep ih
  subst hw
  exact hfw c List.mem_cons_self

/-- Rigid non-collection head application extraction: if `f` is not a `collNil` constructor
and `AllFreshReachable bad (.app (.const f) a)`, then `¬ bad f ∧ AllFreshReachable bad a`. -/
theorem allFreshReachable_app_const {bad : DeclName → Prop} {n : Nat} {f : DeclName}
    (hf : collOf? collNilName f = none) {a : Term n}
    (h : AllFreshReachable bad (.app (.const f) a)) :
    ¬ bad f ∧ AllFreshReachable bad a := by
  have hstep : ∀ {x y : Term n}, StepMod x y → ∀ u, x = .app (.const f) u →
      ∃ u', y = .app (.const f) u' ∧ StepMod u u' := by
    intro x y hsm u hx
    subst hx
    obtain ⟨s', t', h1, hp, h2⟩ := hsm
    obtain ⟨u₁, rfl, hu1⟩ := (collEq_app_const_iff hf h1).1 u rfl
    obtain ⟨u₂, rfl, harg⟩ := parRed_noSchemas_app_const hp
    obtain ⟨u', rfl, hu2⟩ := (collEq_app_const_iff hf h2).1 u₂ rfl
    exact ⟨u', rfl, ⟨u₁, u₂, hu1, harg, hu2⟩⟩
  obtain ⟨w, hfw, hred⟩ := h
  have hstar : ∀ {x y : Term n}, ReflTransGen StepMod x y → ∀ u, x = .app (.const f) u →
      ∃ u', y = .app (.const f) u' ∧ ReflTransGen StepMod u u' := by
    intro x y hr
    induction hr with
    | refl => intro u hu; exact ⟨u, hu, .refl⟩
    | tail _ hs ih =>
      intro u hu
      obtain ⟨u₁, rfl, hru1⟩ := ih u hu
      obtain ⟨u₂, rfl, hsu2⟩ := hstep hs u₁ rfl
      exact ⟨u₂, rfl, hru1.tail hsu2⟩
  obtain ⟨a', rfl, hra'⟩ := hstar hred a rfl
  simp only [FreshFree, constantNames, List.mem_append, List.mem_singleton, or_imp, forall_and] at hfw
  exact ⟨hfw.1 f rfl, ⟨a', hfw.2, hra'⟩⟩

private def AllCollArgs (bad : DeclName → Prop) : {n : Nat} → Term n → Prop
  | _, .app (.app (.app (.const c) A) x) xs =>
    if (collOf? collConsName c).isSome then
      AllFreshReachable bad A ∧ AllFreshReachable bad x ∧ AllCollArgs bad xs
    else True
  | _, .app (.const c) A =>
    if (collOf? collNilName c).isSome then AllFreshReachable bad A else True
  | _, _ => True

private theorem allCollArgs_collLit_iff {bad : DeclName → Prop} {n : Nat}
    {k : CollType} {A : Term n} {xs : List (Term n)} :
    AllCollArgs bad (collLit k A xs) ↔
      AllFreshReachable bad A ∧ ∀ x ∈ xs, AllFreshReachable bad x := by
  induction xs with
  | nil =>
    change (if (collOf? collNilName (collNilName k)).isSome then AllFreshReachable bad A else True) ↔ _
    simp [ConstructorNames.collOf_nil]
  | cons x xs ih =>
    change (if (collOf? collConsName (collConsName k)).isSome then
      AllFreshReachable bad A ∧ AllFreshReachable bad x ∧ AllCollArgs bad (collLit k A xs) else True) ↔ _
    simp only [ConstructorNames.collOf_cons, Option.isSome_some, ↓reduceIte, ih,
      List.mem_cons, forall_eq_or_imp]
    tauto

private theorem allCollArgs_collEq_iff {bad : DeclName → Prop} {n : Nat} {u v : Term n}
    (h : CollEq u v) : AllCollArgs bad u ↔ AllCollArgs bad v := by
  induction h with
  | same => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @app _ f g a b hf ha _ iha =>
    cases f with
    | const c =>
      obtain rfl := (collEq_const_iff hf).1 c rfl
      change (if (collOf? collNilName c).isSome then AllFreshReachable bad a else True) ↔
             (if (collOf? collNilName c).isSome then AllFreshReachable bad b else True)
      split
      · exact allFreshReachable_iff_of_collEq ha
      · exact Iff.rfl
    | app f1 x =>
      cases f1 with
      | app f0 A =>
        cases f0 with
        | const c =>
          obtain ⟨A', x', rfl, hA, hx⟩ := (collEq_app_app_const_iff hf).1 c A x rfl
          change (if (collOf? collConsName c).isSome then
              AllFreshReachable bad A ∧ AllFreshReachable bad x ∧ AllCollArgs bad a else True) ↔
            (if (collOf? collConsName c).isSome then
              AllFreshReachable bad A' ∧ AllFreshReachable bad x' ∧ AllCollArgs bad b else True)
          split
          · exact and_congr (allFreshReachable_iff_of_collEq hA)
              (and_congr (allFreshReachable_iff_of_collEq hx) iha)
          · exact Iff.rfl
        | _ =>
          cases g with
          | const c => exact absurd ((collEq_const_iff hf).2 c rfl) (by simp)
          | app g1 y =>
            cases g1 with
            | app g0 B =>
              cases g0 with
              | const c => obtain ⟨_, _, hbad, _, _⟩ := (collEq_app_app_const_iff hf).2 c B y rfl; cases hbad
              | _ => exact Iff.rfl
            | _ => exact Iff.rfl
          | _ => exact Iff.rfl
      | _ =>
        cases g with
        | const c => exact absurd ((collEq_const_iff hf).2 c rfl) (by simp)
        | app g1 y =>
          cases g1 with
          | app g0 B =>
            cases g0 with
            | const c => obtain ⟨_, _, hbad, _, _⟩ := (collEq_app_app_const_iff hf).2 c B y rfl; cases hbad
            | _ => exact Iff.rfl
          | _ => exact Iff.rfl
        | _ => exact Iff.rfl
    | _ =>
      cases g with
      | const c => exact absurd ((collEq_const_iff hf).2 c rfl) (by simp)
      | app g1 y =>
        cases g1 with
        | app g0 B =>
          cases g0 with
          | const c => obtain ⟨_, _, hbad, _, _⟩ := (collEq_app_app_const_iff hf).2 c B y rfl; cases hbad
          | _ => exact Iff.rfl
        | _ => exact Iff.rfl
      | _ => exact Iff.rfl
  | @bag _ a xs ys perm =>
    rw [allCollArgs_collLit_iff, allCollArgs_collLit_iff]
    exact and_congr_right fun _ => forall_congr' fun z => by rw [perm.mem_iff]
  | @set _ a xs ys mem =>
    rw [allCollArgs_collLit_iff, allCollArgs_collLit_iff]
    exact and_congr_right fun _ => forall_congr' fun z => by rw [mem]
  | _ => exact Iff.rfl

private theorem allCollArgs_parRed_rev {bad : DeclName → Prop} {n : Nat} {u v : Term n} :
    ParRed Tower.rules.headEq noSchemas u v → AllCollArgs bad v → AllCollArgs bad u
  | .app (function := f) (argument := a) hf ha, hv => by
    cases f with
    | const c =>
      obtain rfl := parRed_noSchemas_const hf
      change (if (collOf? collNilName c).isSome then AllFreshReachable bad _ else True) at hv
      change if (collOf? collNilName c).isSome then AllFreshReachable bad a else True
      by_cases hcs : (collOf? collNilName c).isSome = true
      · simp only [hcs, ↓reduceIte] at hv ⊢
        exact (allFreshReachable_iff_of_parRed ha).mpr hv
      · simp [hcs]
    | app f1 x =>
      cases f1 with
      | app f0 A =>
        cases f0 with
        | const c =>
          obtain ⟨A', x', rfl, hA, hx⟩ := parRed_noSchemas_app_app_const hf
          change (if (collOf? collConsName c).isSome then
              AllFreshReachable bad A' ∧ AllFreshReachable bad x' ∧ AllCollArgs bad _ else True) at hv
          change if (collOf? collConsName c).isSome then
              AllFreshReachable bad A ∧ AllFreshReachable bad x ∧ AllCollArgs bad a else True
          by_cases hcs : (collOf? collConsName c).isSome = true
          · simp only [hcs, ↓reduceIte] at hv ⊢
            exact ⟨(allFreshReachable_iff_of_parRed hA).mpr hv.1,
              (allFreshReachable_iff_of_parRed hx).mpr hv.2.1,
              allCollArgs_parRed_rev ha hv.2.2⟩
          · simp [hcs]
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | .var _, _ | .const _, _ | .head _, _ | .headRel _, _
  | .pi _ _, _ | .sigma _ _, _ | .id _ _ _, _ | .lam _, _
  | .pair _ _, _ | .fst _, _ | .snd _, _ | .refl _, _
  | .betaPi _ _, _ | .betaSigmaFst _ _, _ | .betaSigmaSnd _ _, _ => trivial
  | .algebraic imp _ _ _, _ => imp.elim

private theorem allCollArgs_of_freshFree {bad : DeclName → Prop} {n : Nat} :
    ∀ (w : Term n), FreshFree bad w → AllCollArgs bad w := by
  intro w
  induction w with
  | app f a _ iha =>
    intro hf
    cases f with
    | const c =>
      change if (collOf? collNilName c).isSome then AllFreshReachable bad a else True
      split
      · exact allFreshReachable_of_freshFree (fun d hd => hf d (List.mem_append_right _ hd))
      · trivial
    | app f1 x =>
      cases f1 with
      | app f0 A =>
        cases f0 with
        | const c =>
          change if (collOf? collConsName c).isSome then
              AllFreshReachable bad A ∧ AllFreshReachable bad x ∧ AllCollArgs bad a else True
          split
          · simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf
            exact ⟨allFreshReachable_of_freshFree hf.1.1.2,
              allFreshReachable_of_freshFree hf.1.2, iha hf.2⟩
          · trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => intro _; trivial

private theorem allCollArgs_of_allFreshReachable {bad : DeclName → Prop} {n : Nat} {t : Term n}
    (h : AllFreshReachable bad t) : AllCollArgs bad t := by
  obtain ⟨w, hfw, hred⟩ := h
  have hrev : ∀ {u v : Term n}, StepMod u v → AllCollArgs bad v → AllCollArgs bad u := by
    intro u v ⟨u', v', hu, hp, hv⟩ hv_ok
    exact (allCollArgs_collEq_iff hu).mpr
      (allCollArgs_parRed_rev hp ((allCollArgs_collEq_iff hv).mpr hv_ok))
  have hstar : ∀ {u v : Term n}, ReflTransGen StepMod u v → AllCollArgs bad v → AllCollArgs bad u := by
    intro u v hr
    induction hr with
    | refl => exact id
    | tail _ hs ih => exact fun hv => ih (hrev hs hv)
  exact hstar hred (allCollArgs_of_freshFree w hfw)

/-- Exact characterization of `AllFreshReachable` on collection literals `collLit k A xs`. -/
theorem allFreshReachable_collLit_iff {bad : DeclName → Prop} {n : Nat}
    {k : CollType} (hnil : ¬ bad (collNilName k)) (hcons : ¬ bad (collConsName k))
    {A : Term n} {xs : List (Term n)} :
    AllFreshReachable bad (collLit k A xs) ↔
      AllFreshReachable bad A ∧ ∀ x ∈ xs, AllFreshReachable bad x := by
  constructor
  · intro h
    exact allCollArgs_collLit_iff.mp (allCollArgs_of_allFreshReachable h)
  · rintro ⟨hA, hxs⟩
    induction xs with
    | nil =>
      exact allFreshReachable_app (allFreshReachable_const_intro hnil) hA
    | cons hd tl ih =>
      exact allFreshReachable_app
        (allFreshReachable_app (allFreshReachable_app (allFreshReachable_const_intro hcons) hA)
          (hxs hd List.mem_cons_self))
        (ih fun z hz => hxs z (List.mem_cons_of_mem _ hz))

private def CollTopFresh (bad : DeclName → Prop) : {n : Nat} → Term n → Prop
  | _, .app (.app (.app (.const c) A) x) xs =>
    if (collOf? collConsName c).isSome then
      AllFreshReachable bad A ∧ AllFreshReachable bad x ∧ AllFreshReachable bad xs
    else True
  | _, .app (.const c) A =>
    if (collOf? collNilName c).isSome then AllFreshReachable bad A else True
  | _, _ => True

/-- Collection-cons extraction for ANY collection kind `k ∈ {.hashBag, .hashSet, .vec}`
and ANY tail `xs` (literal, variable, or higher-order redex!):
if `AllFreshReachable bad (collCons k A x xs)` then `A`, `x`, and `xs` are ALL `AllFreshReachable bad`. -/
theorem allFreshReachable_collCons {bad : DeclName → Prop}
    (hnil : ∀ k, ¬ bad (collNilName k)) (hcons : ∀ k, ¬ bad (collConsName k))
    {n : Nat} {k : CollType} {A x xs : Term n}
    (h : AllFreshReachable bad (collCons k A x xs)) :
    AllFreshReachable bad A ∧ AllFreshReachable bad x ∧ AllFreshReachable bad xs := by
  have hcoll_iff : ∀ {u v : Term n}, CollEq u v → (CollTopFresh bad u ↔ CollTopFresh bad v) := by
    clear h A x xs
    intro u v hce
    induction hce with
    | same => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @app _ f g a b hf ha _ _ =>
      cases f with
      | const c =>
        obtain rfl := (collEq_const_iff hf).1 c rfl
        change (if (collOf? collNilName c).isSome then AllFreshReachable bad a else True) ↔
               (if (collOf? collNilName c).isSome then AllFreshReachable bad b else True)
        split
        · exact allFreshReachable_iff_of_collEq ha
        · exact Iff.rfl
      | app f1 x1 =>
        cases f1 with
        | app f0 A1 =>
          cases f0 with
          | const c =>
            obtain ⟨A2, x2, rfl, hA, hx⟩ := (collEq_app_app_const_iff hf).1 c A1 x1 rfl
            change (if (collOf? collConsName c).isSome then
                AllFreshReachable bad A1 ∧ AllFreshReachable bad x1 ∧ AllFreshReachable bad a else True) ↔
              (if (collOf? collConsName c).isSome then
                AllFreshReachable bad A2 ∧ AllFreshReachable bad x2 ∧ AllFreshReachable bad b else True)
            split
            · exact and_congr (allFreshReachable_iff_of_collEq hA)
                (and_congr (allFreshReachable_iff_of_collEq hx) (allFreshReachable_iff_of_collEq ha))
            · exact Iff.rfl
          | _ =>
            cases g with
            | const c => exact absurd ((collEq_const_iff hf).2 c rfl) (by simp)
            | app g1 y =>
              cases g1 with
              | app g0 B =>
                cases g0 with
                | const c => obtain ⟨_, _, hbad, _, _⟩ := (collEq_app_app_const_iff hf).2 c B y rfl; cases hbad
                | _ => exact Iff.rfl
              | _ => exact Iff.rfl
            | _ => exact Iff.rfl
        | _ =>
          cases g with
          | const c => exact absurd ((collEq_const_iff hf).2 c rfl) (by simp)
          | app g1 y =>
            cases g1 with
            | app g0 B =>
              cases g0 with
              | const c => obtain ⟨_, _, hbad, _, _⟩ := (collEq_app_app_const_iff hf).2 c B y rfl; cases hbad
              | _ => exact Iff.rfl
            | _ => exact Iff.rfl
          | _ => exact Iff.rfl
      | _ =>
        cases g with
        | const c => exact absurd ((collEq_const_iff hf).2 c rfl) (by simp)
        | app g1 y =>
          cases g1 with
          | app g0 B =>
            cases g0 with
            | const c => obtain ⟨_, _, hbad, _, _⟩ := (collEq_app_app_const_iff hf).2 c B y rfl; cases hbad
            | _ => exact Iff.rfl
          | _ => exact Iff.rfl
        | _ => exact Iff.rfl
    | @bag _ a xs0 ys0 perm =>
      cases xs0 with
      | nil =>
        have hy0 := perm.nil_eq.symm; subst hy0; exact Iff.rfl
      | cons x0 xt0 =>
        cases ys0 with
        | nil => exact absurd perm.symm.nil_eq (by simp)
        | cons y0 yt0 =>
          change (AllFreshReachable bad a ∧ AllFreshReachable bad x0 ∧
                AllFreshReachable bad (collLit .hashBag a xt0)) ↔
            (AllFreshReachable bad a ∧ AllFreshReachable bad y0 ∧
                AllFreshReachable bad (collLit .hashBag a yt0))
          simp only [allFreshReachable_collLit_iff (hnil .hashBag) (hcons .hashBag)]
          constructor
          · rintro ⟨ha, hx0, _, hxt0⟩
            have hall : ∀ z ∈ x0 :: xt0, AllFreshReachable bad z := by
              intro z hz; rcases List.mem_cons.mp hz with rfl | hmem
              · exact hx0
              · exact hxt0 z hmem
            exact ⟨ha, hall y0 (perm.mem_iff.mpr List.mem_cons_self), ha,
              fun z hz => hall z (perm.mem_iff.mpr (List.mem_cons_of_mem _ hz))⟩
          · rintro ⟨ha, hy0, _, hyt0⟩
            have hall : ∀ z ∈ y0 :: yt0, AllFreshReachable bad z := by
              intro z hz; rcases List.mem_cons.mp hz with rfl | hmem
              · exact hy0
              · exact hyt0 z hmem
            exact ⟨ha, hall x0 (perm.mem_iff.mp List.mem_cons_self), ha,
              fun z hz => hall z (perm.mem_iff.mp (List.mem_cons_of_mem _ hz))⟩
    | @set _ a xs0 ys0 mem =>
      cases xs0 with
      | nil =>
        have hy0 : ys0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
          simpa using (mem z).mpr hz
        subst hy0; exact Iff.rfl
      | cons x0 xt0 =>
        cases ys0 with
        | nil => exact absurd ((mem x0).mp List.mem_cons_self) (by simp)
        | cons y0 yt0 =>
          change (AllFreshReachable bad a ∧ AllFreshReachable bad x0 ∧
                AllFreshReachable bad (collLit .hashSet a xt0)) ↔
            (AllFreshReachable bad a ∧ AllFreshReachable bad y0 ∧
                AllFreshReachable bad (collLit .hashSet a yt0))
          simp only [allFreshReachable_collLit_iff (hnil .hashSet) (hcons .hashSet)]
          constructor
          · rintro ⟨ha, hx0, _, hxt0⟩
            have hall : ∀ z ∈ x0 :: xt0, AllFreshReachable bad z := by
              intro z hz; rcases List.mem_cons.mp hz with rfl | hmem
              · exact hx0
              · exact hxt0 z hmem
            exact ⟨ha, hall y0 ((mem y0).mpr List.mem_cons_self), ha,
              fun z hz => hall z ((mem z).mpr (List.mem_cons_of_mem _ hz))⟩
          · rintro ⟨ha, hy0, _, hyt0⟩
            have hall : ∀ z ∈ y0 :: yt0, AllFreshReachable bad z := by
              intro z hz; rcases List.mem_cons.mp hz with rfl | hmem
              · exact hy0
              · exact hyt0 z hmem
            exact ⟨ha, hall x0 ((mem x0).mp List.mem_cons_self), ha,
              fun z hz => hall z ((mem z).mp (List.mem_cons_of_mem _ hz))⟩
    | _ => exact Iff.rfl
  have hpar_rev : ∀ {u v : Term n}, ParRed Tower.rules.headEq noSchemas u v →
      CollTopFresh bad v → CollTopFresh bad u := by
    intro u v hp
    cases hp with
    | @app _ f f' a a' hf ha =>
      cases f with
      | const c =>
        obtain rfl := parRed_noSchemas_const hf
        change (if (collOf? collNilName c).isSome then AllFreshReachable bad a' else True) →
               (if (collOf? collNilName c).isSome then AllFreshReachable bad a else True)
        split
        · exact (allFreshReachable_iff_of_parRed ha).mpr
        · exact id
      | app f1 x1 =>
        cases f1 with
        | app f0 A1 =>
          cases f0 with
          | const c =>
            obtain ⟨A2, x2, rfl, hA, hx⟩ := parRed_noSchemas_app_app_const hf
            change (if (collOf? collConsName c).isSome then
                AllFreshReachable bad A2 ∧ AllFreshReachable bad x2 ∧ AllFreshReachable bad a' else True) →
              (if (collOf? collConsName c).isSome then
                AllFreshReachable bad A1 ∧ AllFreshReachable bad x1 ∧ AllFreshReachable bad a else True)
            split
            · exact fun ⟨h1, h2, h3⟩ =>
                ⟨(allFreshReachable_iff_of_parRed hA).mpr h1,
                 (allFreshReachable_iff_of_parRed hx).mpr h2,
                 (allFreshReachable_iff_of_parRed ha).mpr h3⟩
            · exact id
          | _ => exact fun _ => trivial
        | _ => exact fun _ => trivial
      | _ => exact fun _ => trivial
    | algebraic imp _ _ _ => exact imp.elim
    | _ => exact fun _ => trivial
  have hfresh_top : ∀ w : Term n, FreshFree bad w → CollTopFresh bad w := by
    intro w hf
    cases w with
    | app f a =>
      cases f with
      | const c =>
        change if (collOf? collNilName c).isSome then AllFreshReachable bad a else True
        split
        · exact allFreshReachable_of_freshFree (fun d hd => hf d (List.mem_append_right _ hd))
        · trivial
      | app f1 x1 =>
        cases f1 with
        | app f0 A1 =>
          cases f0 with
          | const c =>
            change if (collOf? collConsName c).isSome then
                AllFreshReachable bad A1 ∧ AllFreshReachable bad x1 ∧ AllFreshReachable bad a else True
            split
            · simp only [FreshFree, constantNames, List.mem_append, or_imp, forall_and] at hf
              exact ⟨allFreshReachable_of_freshFree hf.1.1.2,
                allFreshReachable_of_freshFree hf.1.2, allFreshReachable_of_freshFree hf.2⟩
            · trivial
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  obtain ⟨w, hfw, hred⟩ := h
  have htop : CollTopFresh bad (collCons k A x xs) := by
    have hstar : ∀ {u v : Term n}, ReflTransGen StepMod u v → CollTopFresh bad v → CollTopFresh bad u := by
      intro u v hr
      induction hr with
      | refl => exact id
      | tail _ hsm ih =>
        intro hv
        obtain ⟨u', v', hu, hp, hv'⟩ := hsm
        exact ih ((hcoll_iff hu).mpr (hpar_rev hp ((hcoll_iff hv').mpr hv)))
    exact hstar hred (hfresh_top w hfw)
  simpa [CollTopFresh, collCons, ConstructorNames.collOf_cons] using htop

/-! ### Reusable signature-extension discharge theorem -/

/-- Along a constant inclusion into a plain program, a state that displays a state of `A`
has a type and a value that are both `AllFreshReachable`. -/
theorem allFreshReachable_of_displayDecodes {A B : Program} {a : ActionOf A B}
    (ha_sym : ∀ c, a.val.symbols c = .const c) (hplainB : plainTerms B.root)
    {y' : B.State} {x : A.State} (h : DisplayDecodes a y' x) :
    AllFreshReachable (fun c => (rules A.root.entry).constantType c = none)
      y'.val.endpoint.type ∧
    AllFreshReachable (fun c => (rules A.root.entry).constantType c = none)
      y'.val.endpoint.value := by
  obtain ⟨n, Γ, hs, ks, ea, eb, hx, hy, _, hty, hval⟩ := h
  have ha_term : ∀ {m : Nat} (t : Term m), expand a.val.symbols t = t := by
    intro m t
    rw [show a.val.symbols = fun name => .const name from funext ha_sym]
    exact ConstantExpansion.expand_identity t
  have hfm := formed_iff.mp x.property
  have hty_ty : ∃ u0, FormationSensitive.Typing (rules A.root.entry) x.val.context
      x.val.endpoint.type (.head u0) := by
    cases hfm.2.1 with
    | snoc _ hty_ty _ => exact ⟨_, hty_ty⟩
  rcases x with ⟨⟨nx, Γx, hsx, ex⟩, hxprop⟩
  have hx' : (⟨nx, expandCtx a.val.symbols Γx, hsx.map a.val.call, a.val.endpoint ex⟩ :
      Motion.Point B.root.judgments) = ⟨n, Γ, hs, ea⟩ := hx
  cases hx'
  rw [hy]
  refine ⟨(allFreshReachable_iff_related_freshFree hplainB).mpr ⟨_, ?_, hty⟩,
    (allFreshReachable_iff_related_freshFree hplainB).mpr ⟨_, ?_, hval⟩⟩
  · change FreshFree _ (expand a.val.symbols ex.type)
    rw [ha_term]
    exact freshFree_of_typing hty_ty.choose_spec
  · change FreshFree _ (expand a.val.symbols ex.value)
    rw [ha_term]
    exact freshFree_of_typing hfm.2.2.typing

/-- Pure constant-inclusion / signature-growth discharge theorem:
when `a : ActionOf A B` embeds a plain, equation-free, service-free, judgment-free
source program `A` into a plain, equation-free, service-free, judgment-free extension `B`
with a typed retraction `r : ActionOf B A` fixing `A`'s constants, and every instance of a
declared step rule of `B` whose LHS displays a state of `A` has an `AllFreshReachable` RHS and
projects under `r` to an `A`-local edge, then
`ClosedConservativeExtension a (DisplayDecodes a) (fun _ => True)` holds by theorem.
A rule whose LHS needs an added name is not constrained, since no state of `A` displays
such an LHS. The displayed state is supplied because the induction hypothesis of a premise
speaks about such states. -/
theorem conservativeExtension_of_plain_retraction
    {A B : Program} {a : ActionOf A B} {r : ActionOf B A}
    (ha_sym : ∀ c, a.val.symbols c = .const c)
    (hA_judg : A.root.judgments = [])
    (hB_judg : B.root.judgments = [])
    (hplainB : plainTerms B.root)
    (hnoEq : ∀ (i : B.root.Index) (ty u v : Term (B.root.atIndex i).size),
      (B.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions B.source = [])
    (hnoSvc : B.services = [])
    (hr_fix : ∀ c, (rules A.root.entry).constantType c ≠ none → r.val.symbols c = .const c)
    (hr_fixedHeads : Motion.Display.FixedHeads r.val.symbols)
    (hr_edge : ∀ {q : Query B.root} (ht : Motion.Typed B.root q)
      {u v : Motion.Point B.root.judgments} (hobs : observe q = .step u v),
      Motion.InstanceAt B.root (ClosedPull a (DisplayDecodes a) (fun _ => True)) q →
      ∀ x : A.State, DisplayDecodes a ⟨u, ((Motion.step_points B.root hobs).mp ht).1⟩ x →
      PathPremises.Edge A.view A.closed
        (r.state ⟨u, ((Motion.step_points B.root hobs).mp ht).1⟩)
        (r.state ⟨v, ((Motion.step_points B.root hobs).mp ht).2⟩))
    (hr_rhs_fresh : ∀ {q : Query B.root} (ht : Motion.Typed B.root q)
      {u v : Motion.Point B.root.judgments} (hobs : observe q = .step u v),
      Motion.InstanceAt B.root (ClosedPull a (DisplayDecodes a) (fun _ => True)) q →
      ∀ x : A.State, DisplayDecodes a ⟨u, ((Motion.step_points B.root hobs).mp ht).1⟩ x →
      AllFreshReachable (fun c => (rules A.root.entry).constantType c = none) v.endpoint.type ∧
      AllFreshReachable (fun c => (rules A.root.entry).constantType c = none) v.endpoint.value) :
    ClosedConservativeExtension a (DisplayDecodes a) (fun _ => True) := by
  let bad : DeclName → Prop := fun c => (rules A.root.entry).constantType c = none
  have hfix' : ∀ c, ¬ bad c → r.val.symbols c = .const c := fun c h => hr_fix c h
  have hctx_fix : ∀ {n : Nat} (Γ : Context n),
      FormationSensitive.ContextFormation (rules A.root.entry) Γ →
      expandCtx r.val.symbols Γ = Γ := by
    intro n Γ hcf
    induction hcf with
    | nil => rfl
    | snoc _ hty _ ih =>
      simp only [expandCtx, ih]
      exact congrArg (Ctx.snoc _) (freshFree_expand_eq hfix' (freshFree_of_typing hty))
  have ha_ctx : ∀ {n : Nat} (Γ : Context n), expandCtx a.val.symbols Γ = Γ := by
    intro n Γ
    have hsym : a.val.symbols = fun name => .const name := funext ha_sym
    rw [hsym]
    exact OpenAction.identity_ctx Γ
  have ha_term : ∀ {n : Nat} (t : Term n), expand a.val.symbols t = t := by
    intro n t
    have hsym : a.val.symbols = fun name => .const name := funext ha_sym
    rw [hsym]
    exact ConstantExpansion.expand_identity t
  have hnilA : ∀ {n : Nat} (hs : List (Call A.root.judgments n)), hs = [] := by
    intro n hs
    cases hs with
    | nil => rfl
    | cons c _ =>
      have hlt := c.index.isLt
      have hlen : A.root.judgments.length = 0 := by rw [hA_judg]; rfl
      omega
  have hnilB : ∀ {n : Nat} (hs : List (Call B.root.judgments n)), hs = [] := by
    intro n hs
    cases hs with
    | nil => rfl
    | cons c _ =>
      have hlt := c.index.isLt
      have hlen : B.root.judgments.length = 0 := by rw [hB_judg]; rfl
      omega
  refine
    { decodes_self := displayDecodes_self a
      decodes_resp_display := fun x r fuel hag _ hp =>
        displayDecodes_resp_display (fun _ _ _ _ _ _ => trivial) x r fuel hag hp
      root_step_decodes := ?_
      root_eq_decodes_left := ?_
      root_eq_decodes_right := ?_
      root_ord_decodes := fun _ _ _ => trivial
      child_decodes := fun k c i hc _ _ => (B.no_permissions hnoPos hnoSvc k c i hc).elim
      provider_decodes := fun _ _ _ _ _ hs _ _ => by simp [hnoSvc] at hs
      eqContext_decodes := ?_ }
  · -- `root_step_decodes`
    intro q ht u v hobs hinst x hx
    have hedge_r := hr_edge ht hobs hinst x hx
    obtain ⟨hv_ty_fresh, hv_val_fresh⟩ := hr_rhs_fresh ht hobs hinst x hx
    have hpts := (Motion.step_points B.root hobs).mp ht
    obtain ⟨n, Γ, hs, ks, ea, eb, hxa, hub, _, hty_rel, hval_rel⟩ := hx
    dsimp only at hub
    subst hub
    have hxf : FormationSensitive.ContextFormation (rules A.root.entry) x.val.context ∧
        FormationSensitive.Typing (rules A.root.entry) x.val.context
          x.val.endpoint.value x.val.endpoint.type ∧
        ∃ u0, FormationSensitive.Typing (rules A.root.entry) x.val.context
          x.val.endpoint.type (.head u0) := by
      have hfm := formed_iff.mp x.property
      have hsnoc := hfm.2.1
      cases hsnoc with
      | snoc _ hty_ty _ => exact ⟨hfm.2.2.context, hfm.2.2.typing, _, hty_ty⟩
    rcases x with ⟨⟨nx, Γx, hsx, ex⟩, hxprop⟩
    have h1 : (⟨nx, expandCtx a.val.symbols Γx, hsx.map a.val.call, a.val.endpoint ex⟩ :
        Motion.Point B.root.judgments) = ⟨n, Γ, hs, ea⟩ := hxa
    cases h1
    have hsx_nil : hsx = [] := hnilA hsx
    subst hsx_nil
    have hks_nil : ks = [] := hnilB ks
    subst hks_nil
    rcases v with ⟨nv, Γv, hsv, ev⟩
    have hconnB := Motion.connection hobs
    dsimp only at hconnB
    obtain ⟨rfl, hΓv_heq, _⟩ := hconnB
    obtain rfl := eq_of_heq hΓv_heq
    have hsv_nil : hsv = [] := hnilB hsv
    subst hsv_nil
    have hΓeq : expandCtx a.val.symbols Γx = Γx := ha_ctx Γx
    have hΓr : expandCtx r.val.symbols (expandCtx a.val.symbols Γx) = Γx := by
      rw [hΓeq]; exact hctx_fix Γx hxf.1
    let y : A.State := r.state ⟨⟨n, expandCtx a.val.symbols Γx, [], ev⟩, hpts.2⟩
    have hstep_xy : A.sourceGraph.Step ⟨⟨n, Γx, [], ex⟩, hxprop⟩ y := by
      have hru_val : (r.state ⟨⟨n, expandCtx a.val.symbols Γx, [], eb⟩, hpts.1⟩).val =
          ⟨n, Γx, [], r.val.endpoint eb⟩ := by
        change r.val.point ⟨n, expandCtx a.val.symbols Γx, [], eb⟩ = _
        simp only [OpenAction.point, hΓr, List.map_nil]
      have hry_val : y.val = ⟨n, Γx, [], r.val.endpoint ev⟩ := by
        change r.val.point ⟨n, expandCtx a.val.symbols Γx, [], ev⟩ = _
        simp only [OpenAction.point, hΓr, List.map_nil]
      have hrel_ty : Related A.root (r.val.endpoint eb).type ex.type := by
        have hex_ty : expand r.val.symbols ex.type = ex.type :=
          freshFree_expand_eq hfix' (freshFree_of_typing hxf.2.2.choose_spec)
        have h1' : Related A.root (expand r.val.symbols (expand a.val.symbols ex.type))
            (expand r.val.symbols eb.type) :=
          Related.expanded hplainB hr_fixedHeads hty_rel
        rw [ha_term, hex_ty] at h1'
        exact .symm h1'
      have hrel_val : Related A.root (r.val.endpoint eb).value ex.value := by
        have hex_val : expand r.val.symbols ex.value = ex.value :=
          freshFree_expand_eq hfix' (freshFree_of_typing hxf.2.1)
        have h1' : Related A.root (expand r.val.symbols (expand a.val.symbols ex.value))
            (expand r.val.symbols eb.value) :=
          Related.expanded hplainB hr_fixedHeads hval_rel
        rw [ha_term, hex_val] at h1'
        exact .symm h1'
      have ha_prop : AtPoint A.root ⟨n, Γx, [], r.val.endpoint eb⟩ :=
        hru_val ▸ (r.state ⟨⟨n, expandCtx a.val.symbols Γx, [], eb⟩, hpts.1⟩).property
      have hb_prop : AtPoint A.root ⟨n, Γx, [], r.val.endpoint ev⟩ :=
        hry_val ▸ y.property
      have hedge_cast : PathPremises.Edge A.view A.closed ⟨_, ha_prop⟩ ⟨_, hb_prop⟩ := by
        have hu_eq : r.state ⟨⟨n, expandCtx a.val.symbols Γx, [], eb⟩, hpts.1⟩ = ⟨_, ha_prop⟩ :=
          Subtype.ext hru_val
        have hy_eq : y = ⟨_, hb_prop⟩ := Subtype.ext hry_val
        rwa [← hu_eq, ← hy_eq]
      have hedge_x : PathPremises.Edge A.view A.closed ⟨_, hxprop⟩ ⟨_, hb_prop⟩ :=
        Program.Alternatives.action (P := A) (fun _ => Iff.rfl)
          ⟨hrel_ty, hrel_val⟩ (Program.Alternatives.refl _) hedge_cast
      have hy_eq : y = ⟨_, hb_prop⟩ := Subtype.ext hry_val
      rw [hy_eq]
      exact ⟨_, _, .refl _, hedge_x, .refl _⟩
    refine ⟨y, ?_, hstep_xy⟩
    have hv_ty_conv := allFreshReachable_conv_expand hfix' hv_ty_fresh
    have hv_val_conv := allFreshReachable_conv_expand hfix' hv_val_fresh
    refine ⟨n, expandCtx a.val.symbols Γx, [], [], a.val.endpoint (r.val.endpoint ev), ev,
      ?_, rfl, fun _ => Iff.rfl, ?_, ?_⟩
    · change a.val.point (r.val.point ⟨n, expandCtx a.val.symbols Γx, [], ev⟩) = _
      simp only [OpenAction.point, hΓr, List.map_nil]
    · change Related B.root (expand a.val.symbols (expand r.val.symbols ev.type)) ev.type
      rw [ha_term]; exact .computation hv_ty_conv
    · change Related B.root (expand a.val.symbols (expand r.val.symbols ev.value)) ev.value
      rw [ha_term]; exact .computation hv_val_conv
  · -- `root_eq_decodes_left`
    intro q ht u v hobs hinst
    obtain ⟨i, m, Δ, ks, σ, heq, _⟩ := hinst
    cases hc : (B.root.atIndex i).conclusion with
    | equation ty₀ u₀ v₀ => exact absurd hc (hnoEq i ty₀ u₀ v₀)
    | _ =>
      rw [heq] at hobs
      rw [Motion.applyAt, Motion.Goal.atSub.eq_def, hc] at hobs
      cases hobs
  · -- `root_eq_decodes_right`
    intro q ht u v hobs hinst
    obtain ⟨i, m, Δ, ks, σ, heq, _⟩ := hinst
    cases hc : (B.root.atIndex i).conclusion with
    | equation ty₀ u₀ v₀ => exact absurd hc (hnoEq i ty₀ u₀ v₀)
    | _ =>
      rw [heq] at hobs
      rw [Motion.applyAt, Motion.Goal.atSub.eq_def, hc] at hobs
      cases hobs
  · -- `eqContext_decodes` (discharged automatically via `eq_is_displayRelated_of_no_eq_rules`!)
    intro x inner i width hctx hinner_closed _
    rcases x with ⟨⟨nx, Γx, hsx, gx⟩, htx⟩
    cases gx with
    | equation ty u v =>
      have hrel : Related B.root u v := by
        refine equationContext_preserves_related rfl hctx ?_
        intro m Δ ks t' a' b' heq
        exact eq_is_displayRelated_of_no_eq_rules B hnoEq hnoPos hnoSvc inner hinner_closed heq
      have hpts := Motion.equation_points B.root rfl htx
      have hdp : DisplayPointRelated B ⟨⟨nx, Γx, hsx, ⟨ty, u⟩⟩, hpts.1⟩
          ⟨⟨nx, Γx, hsx, ⟨ty, v⟩⟩, hpts.2⟩ :=
        ⟨nx, Γx, hsx, hsx, ⟨ty, u⟩, ⟨ty, v⟩, rfl, rfl, fun _ => Iff.rfl, .same ty, hrel⟩
      refine pull_of_equation htx rfl ?_ ?_
      · intro s hs; exact ⟨s, displayPointRelated_trans hs hdp, .refl _⟩
      · intro s hs; exact ⟨s, displayPointRelated_trans hs (displayPointRelated_symm hdp), .refl _⟩
    | _ => simp [equationContext] at hctx

/-- Plain constant inclusion reflects `DisplayDecodes` into `(displayGraph A).Equiv`. -/
theorem displayDecodesReflects_of_plain_inclusion
    {A B : Program} {a : ActionOf A B}
    (ha_sym : ∀ c, a.val.symbols c = .const c)
    (hA_judg : A.root.judgments = [])
    (hplainB : plainTerms B.root) :
    DisplayDecodesReflects a (DisplayDecodes a) := by
  have ha_ctx : ∀ {n : Nat} (Γ : Context n), expandCtx a.val.symbols Γ = Γ := by
    intro n Γ
    have hsym : a.val.symbols = fun name => .const name := funext ha_sym
    rw [hsym]; exact OpenAction.identity_ctx Γ
  have ha_term : ∀ {n : Nat} (t : Term n), expand a.val.symbols t = t := by
    intro n t
    have hsym : a.val.symbols = fun name => .const name := funext ha_sym
    rw [hsym]; exact ConstantExpansion.expand_identity t
  have hnilA : ∀ {n : Nat} (hs : List (Call A.root.judgments n)), hs = [] := by
    intro n hs; cases hs with
    | nil => rfl
    | cons c _ =>
      have hlt := c.index.isLt
      have hlen : A.root.judgments.length = 0 := by rw [hA_judg]; rfl
      omega
  intro x y hdec
  obtain ⟨n, Γ, hs, ks, ea, eb, h1, h2, _, hty, hval⟩ := hdec
  rcases x with ⟨⟨nx, Γx, hsx, ex⟩, hx⟩
  rcases y with ⟨⟨ny, Γy, hsy, ey⟩, hy⟩
  have h1' : (⟨ny, Γy, hsy.map a.val.call, a.val.endpoint ey⟩ :
      Motion.Point B.root.judgments) = ⟨n, Γ, hs, ea⟩ := by
    simpa only [ActionOf.state, OpenAction.point, ha_ctx] using h1
  have h2' : (⟨nx, Γx, hsx.map a.val.call, a.val.endpoint ex⟩ :
      Motion.Point B.root.judgments) = ⟨n, Γ, ks, eb⟩ := by
    simpa only [ActionOf.state, OpenAction.point, ha_ctx] using h2
  cases h1'; cases h2'
  have hxnil : hsx = [] := hnilA hsx
  have hynil : hsy = [] := hnilA hsy
  subst hxnil; subst hynil
  have htyA : Related A.root ex.type ey.type := by
    have h := Related.retarget (U := A.root) hplainB (.symm hty)
    simpa only [OpenAction.endpoint, ha_term] using h
  have hvalA : Related A.root ex.value ey.value := by
    have h := Related.retarget (U := A.root) hplainB (.symm hval)
    simpa only [OpenAction.endpoint, ha_term] using h
  exact displayPointRelated_to_displayEquiv
    ⟨n, Γ, [], [], ex, ey, rfl, rfl, fun _ => Iff.rfl, htyA, hvalA⟩

end HigherOrderDecoding

/-! ## Section 5: Concrete controls on compiled `IndCompiler.Contextual.Program`s -/

section ControlInfrastructure

open AlgebraicParallel (ParRed par_refl)
open EmptyRootConversion (noSchemas)
open ConstructorNames (collTy collLit collNil collCons collTyName collNilName collConsName collOf?)
open ConstantExpansion (expand expandCtx)

/-- For any plain, judgment-free, equation-free, position-free, service-free program `A`,
any display-preserving `a : ActionOf A B` whose declared rule instances map to `B`-rule
instances preserves every non-ordinary closed claim (equations, steps, paths) and yields
`Positive.Preserves a (.one B)`. -/
theorem plain_closed_preserves {A B : Program} {a : ActionOf A B}
    (hplainA : plainTerms A.root)
    (hdisp : DisplayAction a)
    (hnoEqA : ∀ (i : A.root.Index) (ty u v : Term (A.root.atIndex i).size),
      (A.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPosA : positions A.source = [])
    (hnoSvcA : A.services = [])
    (hinst_map : ∀ {q : Query A.root} {u v : Motion.Point A.root.judgments},
      Motion.Typed A.root q → Motion.observe q = .step u v →
      Motion.InstanceAt A.root (fun r => ∃ ht', A.closed ⟨r, ht'⟩) q →
      Motion.InstanceAt B.root (fun r => ∃ ht', B.closed ⟨r, ht'⟩) (a.val.sequent q)) :
    ∀ q : A.Claim, Motion.observe q.val ≠ .ordinary → A.closed q → B.closed (a.claim q) := by
  let Inv : Query A.root → Prop := fun q =>
    (∃ ht : Motion.Typed A.root q, A.closed ⟨q, ht⟩) ∧
    (Motion.observe q ≠ .ordinary → ∀ ht : Motion.Typed A.root q, B.closed (a.claim ⟨q, ht⟩))
  have hEqvMap : ∀ {u v : Motion.Point A.root.judgments},
      EqvGen (PathConversion.equation Motion.observe Inv) u v →
      EqvGen (PathConversion.equation Motion.observe (fun r => ∃ ht, B.closed ⟨r, ht⟩))
        (a.val.point u) (a.val.point v) := by
    intro u v hchain
    induction hchain with
    | rel s t hst =>
      obtain ⟨q, hobs, ⟨hq, _⟩, hB⟩ := hst
      have hne : Motion.observe q ≠ .ordinary := by rw [hobs]; intro h; cases h
      exact .rel _ _ ⟨a.val.sequent q, by rw [a.val.observe, hobs]; rfl,
        a.property.sequent hq, hB hne hq⟩
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have hPathMap : ∀ {u v : Motion.Point A.root.judgments},
      ReflTransGen (PathPremises.Edge Motion.observe Inv) u v →
      ReflTransGen (PathPremises.Edge Motion.observe (fun r => ∃ ht, B.closed ⟨r, ht⟩))
        (a.val.point u) (a.val.point v) := by
    intro u v hchain
    induction hchain with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨q, hst, ⟨hq, _⟩, hB⟩ := hstep
      have hobs : Motion.observe q = .step _ _ := Motion.observed_step.mp hst
      have hne : Motion.observe q ≠ .ordinary := by rw [hobs]; intro h; cases h
      refine ih.tail ⟨a.val.sequent q, Motion.observed_step.mpr ?_, a.property.sequent hq, hB hne hq⟩
      rw [a.val.observe, hobs]; rfl
  have hsat : A.Saturated Inv := by
    refine ⟨?_, ?_⟩
    · intro q ht hadv
      have hclosedA : A.closed ⟨q, ht⟩ :=
        Program.closed_by_rule (Motion.advance_mono A.root (fun _ h => h.1) hadv)
      refine ⟨⟨ht, hclosedA⟩, fun hne ht' => ?_⟩
      unfold Motion.Advance at hadv
      cases hobs : Motion.observe q with
      | ordinary => exact absurd hobs hne
      | equation u v =>
        rw [hobs] at hadv
        cases hadv with
        | source inst =>
          obtain ⟨i, m, Δ, ks, σ, heq, _⟩ := inst
          cases hc : (A.root.atIndex i).conclusion with
          | equation ty₀ u₀ v₀ => exact absurd hc (hnoEqA i ty₀ u₀ v₀)
          | _ =>
            rw [heq] at hobs
            rw [Motion.applyAt, Motion.Goal.atSub.eq_def, hc] at hobs
            cases hobs
        | assumption => cases hobs
        | structural _ hsep _ =>
          rcases q with ⟨_, _, _, g⟩
          cases g <;> first | cases hsep | cases hobs
        | conversion Γ hs ty l r _ hchain =>
          have hchainB := hEqvMap hchain
          refine Program.closed_by_rule ?_
          change Motion.Advance B.root _ (a.val.sequent ⟨_, Γ, hs, .equation ty l r⟩)
          exact .conversion (expandCtx a.val.symbols Γ) (hs.map a.val.call)
            (expand a.val.symbols ty) (expand a.val.symbols l) (expand a.val.symbols r)
            (a.property.sequent ht') hchainB
      | step u v =>
        rw [hobs] at hadv
        obtain ⟨l, r, hleft, ⟨q0, hstep0, hinst0⟩, hright⟩ := hadv
        have hobs0 : Motion.observe q0 = .step l r := Motion.observed_step.mp hstep0
        have hq0_typed : Motion.Typed A.root q0 := (Motion.opened_children A.root _ hinst0).1
        have hinst0_B := hinst_map hq0_typed hobs0
          (Motion.instance_mono A.root (fun _ h => h.1) hinst0)
        refine Program.closed_by_rule ?_
        change Motion.Advance B.root _ (a.val.sequent q)
        unfold Motion.Advance
        have hobsB : Motion.observe (a.val.sequent q) = .step (a.val.point u) (a.val.point v) := by
          rw [a.val.observe, hobs]; rfl
        rw [hobsB]
        refine ⟨a.val.point l, a.val.point r, hEqvMap hleft,
          ⟨a.val.sequent q0, Motion.observed_step.mpr ?_, hinst0_B⟩, hEqvMap hright⟩
        rw [a.val.observe, hobs0]; rfl
      | path u v =>
        rw [hobs] at hadv
        refine Program.closed_by_rule ?_
        change Motion.Advance B.root _ (a.val.sequent q)
        unfold Motion.Advance
        have hobsB : Motion.observe (a.val.sequent q) = .path (a.val.point u) (a.val.point v) := by
          rw [a.val.observe, hobs]; rfl
        rw [hobsB]
        exact hPathMap hadv
    · intro x use hgrant hprem
      have hclosedA : A.closed x :=
        Program.closed_by_use hgrant (fun y hy => (hprem y hy).1.choose_spec)
      refine ⟨⟨x.property, hclosedA⟩, fun hne ht' => ?_⟩
      have hx_eq : (⟨x.val, ht'⟩ : A.Claim) = x := Subtype.ext rfl
      rw [hx_eq]
      rcases use with ⟨k, center, before, inner, after⟩ | (law | ⟨provider, i, ps⟩) | ⟨fuel | i, r⟩
      · exact (A.no_permissions hnoPosA hnoSvcA k center inner (A.central hgrant)).elim
      · obtain ⟨_, u, v, hpath, heq⟩ := (A.conversion_iff .modulo x law).mp hgrant
        have hlaw_ne : Motion.observe law.val ≠ .ordinary := by rw [heq]; intro h; cases h
        have hlaw_B : B.closed (a.claim law) :=
          (hprem law List.mem_cons_self).2 hlaw_ne law.property
        have hgrantB : B.grants (a.claim x) (.inr (.inl (.inl (a.claim law)))) := by
          refine (B.conversion_iff .modulo (a.claim x) (a.claim law)).mpr
            ⟨rfl, a.val.point u, a.val.point v, ?_, ?_⟩
          · rw [ActionOf.shape, hpath]; rfl
          · rw [ActionOf.shape, heq]; rfl
        exact Program.closed_by_use hgrantB (fun y hy => by
          obtain rfl := List.mem_singleton.mp hy; exact hlaw_B)
      · obtain ⟨s, hs, _⟩ := (A.provider_iff .modulo x provider i ps).mp hgrant
        simp [hnoSvcA] at hs
      · have hdisp_rx := Program.display_iff.mp hgrant
        have hr_ne : Motion.observe r.val ≠ .ordinary := by
          obtain ⟨⟨nr, Γr, hsr, gr⟩, _⟩ := r
          obtain ⟨qx, _⟩ := x
          obtain ⟨h, ks, ps, rfl, _, hfields, _⟩ := Motion.Display.agrees_sound A.root hdisp_rx
          dsimp only at hfields hne ⊢
          cases gr <;> cases h <;>
            solve | simp [Motion.fields] at hfields | exact absurd rfl hne | (intro hc; cases hc)
        have hr_B : B.closed (a.claim r) := (hprem r List.mem_cons_self).2 hr_ne r.property
        have hshows : Program.Shows (a.claim r) (a.claim x) :=
          hdisp.display hplainA x r ⟨fuel, hdisp_rx⟩
        exact Program.closed_of_shows hshows hr_B
      · obtain ⟨_, width, hctx⟩ := (A.congruence_iff .modulo x r i).mp hgrant
        have hr_closed := (hprem r List.mem_cons_self).1.choose_spec
        rcases x with ⟨⟨nx, Γx, hsx, gx⟩, htx⟩
        cases gx with
        | equation ty u v =>
          have hrelA : Related A.root u v := by
            refine equationContext_preserves_related rfl hctx ?_
            intro m Δ ks t' a' b' heq
            exact eq_is_displayRelated_of_no_eq_rules A hnoEqA hnoPosA hnoSvcA r hr_closed heq
          have hrelB : Related B.root (expand a.val.symbols u) (expand a.val.symbols v) :=
            Related.expanded hplainA hdisp.fixed hrelA
          have hptsB := Motion.equation_points B.root rfl (a.property.sequent htx)
          have hpr : PointRelated B ⟨_, hptsB.1⟩ ⟨_, hptsB.2⟩ :=
            ⟨nx, expandCtx a.val.symbols Γx, hsx.map a.val.call, expand a.val.symbols ty,
              expand a.val.symbols u, expand a.val.symbols v, rfl, rfl, hrelB⟩
          exact (B.law_iff (a.claim ⟨_, htx⟩) rfl).mp (pointRelated_equiv hpr)
        | _ => simp [equationContext] at hctx
  intro q hne hclosed
  exact (hclosed Inv nofun hsat.1 hsat.2).2 hne q.property

theorem plain_preserves_one {A B : Program} {a : ActionOf A B}
    (hA_judg : A.root.judgments = [])
    (hplainA : plainTerms A.root)
    (hdisp : DisplayAction a)
    (hnoEqA : ∀ (i : A.root.Index) (ty u v : Term (A.root.atIndex i).size),
      (A.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPosA : positions A.source = [])
    (hnoSvcA : A.services = [])
    (hinst_map : ∀ {q : Query A.root} {u v : Motion.Point A.root.judgments},
      Motion.Typed A.root q → Motion.observe q = .step u v →
      Motion.InstanceAt A.root (fun r => ∃ ht', A.closed ⟨r, ht'⟩) q →
      Motion.InstanceAt B.root (fun r => ∃ ht', B.closed ⟨r, ht'⟩) (a.val.sequent q)) :
    Positive.Preserves a (.one B) := by
  intro q hpos hclosed
  refine .proved (plain_closed_preserves hplainA hdisp hnoEqA hnoPosA hnoSvcA hinst_map q ?_ hclosed)
  rcases q with ⟨⟨n, Γ, hs, g⟩, _⟩
  cases g with
  | judgment c =>
    have hlt := c.index.isLt
    have hlen : A.root.judgments.length = 0 := by rw [hA_judg]; rfl
    omega
  | absent _ _ => simp [FamilyReading.Receiving.positive, Motion.structural] at hpos
  | apart _ _ _ => simp [FamilyReading.Receiving.positive, Motion.structural] at hpos
  | step _ _ | path _ _ | equation _ _ _ => intro h; cases h

/-- In any program with no equation rules, no congruence positions, and no services,
`(displayGraph P).Equiv` coincides identically with `DisplayPointRelated P`. -/
theorem displayEquiv_iff_displayPointRelated_of_no_eq_rules (P : Program)
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = [])
    (hnoSvc : P.services = []) {x y : P.State} :
    (displayGraph P).Equiv x y ↔ DisplayPointRelated P x y := by
  refine ⟨?_, displayPointRelated_to_displayEquiv⟩
  intro h
  change EqvGen _ x y at h
  induction h with
  | rel u v huv =>
    rcases huv with heq | hdp
    · exact pointRelated_to_displayPointRelated
        (sourceEquiv_is_pointRelated_of_no_eq_rules P hnoEq hnoPos hnoSvc heq)
    · exact hdp
  | refl u => exact displayPointRelated_refl P u
  | symm _ _ _ ih => exact displayPointRelated_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact displayPointRelated_trans ih₁ ih₂

/-- In any program with no equation rules, no congruence positions, and no services,
every closed step claim `P.closed q` (`observe q = .step u v`) is witnessed by a
declared rule instance `q0` (`observe q0 = .step l r`) up to `DisplayPointRelated P`
on both endpoints. -/
theorem closed_step_witness_of_no_eq_rules (P : Program)
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = [])
    (hnoSvc : P.services = []) :
    ∀ q : P.Claim, P.closed q →
      ∀ {u v : P.State}, Motion.observe q.val = .step u.val v.val →
        ∃ (q0 : P.Claim) (l r : P.State),
          Motion.observe q0.val = .step l.val r.val ∧
          Motion.InstanceAt P.root (fun s => ∃ ht, P.closed ⟨s, ht⟩) q0.val ∧
          DisplayPointRelated P u l ∧ DisplayPointRelated P r v := by
  let Inv : Query P.root → Prop := fun q =>
    (∃ ht : Motion.Typed P.root q, P.closed ⟨q, ht⟩) ∧
    (∀ (u v : P.State), Motion.observe q = .step u.val v.val →
      ∃ (q0 : P.Claim) (l r : P.State),
        Motion.observe q0.val = .step l.val r.val ∧
        Motion.InstanceAt P.root (fun s => ∃ ht, P.closed ⟨s, ht⟩) q0.val ∧
        DisplayPointRelated P u l ∧ DisplayPointRelated P r v)
  have hEqvDP : ∀ {x y : Motion.Point P.root.judgments}
      (hx : AtPoint P.root x) (hy : AtPoint P.root y),
      EqvGen (PathConversion.equation Motion.observe Inv) x y →
      DisplayPointRelated P ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hchain
    have heq : P.sourceGraph.Equiv ⟨x, hx⟩ ⟨y, hy⟩ := by
      have hsub : ∀ {s t : Motion.Point P.root.judgments},
          EqvGen (PathConversion.equation Motion.observe Inv) s t →
          ∀ (hs : AtPoint P.root s) (ht : AtPoint P.root t), P.sourceGraph.Equiv ⟨s, hs⟩ ⟨t, ht⟩ := by
        intro s t ch
        induction ch with
        | rel a b hab =>
          intro ha hb
          obtain ⟨q, hobs, ⟨hq, hcl⟩, _⟩ := hab
          exact (P.law_iff ⟨q, hq⟩ hobs).mpr hcl
        | refl _ => intro ha _; exact .refl _
        | symm _ _ _ ih => intro hb ha; exact .symm _ _ (ih ha hb)
        | trans a m b h1 _ ih1 ih2 =>
          intro ha hb
          have hm : AtPoint P.root m := by
            clear ih1 ih2
            have hend : ∀ {p₁ p₂ : Motion.Point P.root.judgments},
                EqvGen (PathConversion.equation Motion.observe Inv) p₁ p₂ →
                (AtPoint P.root p₁ → AtPoint P.root p₂) ∧ (AtPoint P.root p₂ → AtPoint P.root p₁) := by
              intro p₁ p₂ c; induction c with
              | rel _ _ h => obtain ⟨q, hobs, ⟨hq, _⟩, _⟩ := h; exact ⟨fun _ => (Motion.equation_points P.root hobs hq).2, fun _ => (Motion.equation_points P.root hobs hq).1⟩
              | refl => exact ⟨id, id⟩
              | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
              | trans _ _ _ _ _ i1 i2 => exact ⟨fun h => i2.1 (i1.1 h), fun h => i1.2 (i2.2 h)⟩
            exact (hend h1).1 ha
          exact .trans _ _ _ (ih1 ha hm) (ih2 hm hb)
      exact hsub hchain hx hy
    exact pointRelated_to_displayPointRelated
      (sourceEquiv_is_pointRelated_of_no_eq_rules P hnoEq hnoPos hnoSvc heq)
  have hsat : P.Saturated Inv := by
    refine ⟨?_, ?_⟩
    · intro q ht hadv
      have hcl : P.closed ⟨q, ht⟩ :=
        Program.closed_by_rule (Motion.advance_mono P.root (fun _ h => h.1) hadv)
      refine ⟨⟨ht, hcl⟩, fun u v hobs => ?_⟩
      unfold Motion.Advance at hadv
      rw [hobs] at hadv
      obtain ⟨l, r, hleft, ⟨q0, hstep0, hinst0⟩, hright⟩ := hadv
      have hobs0 : Motion.observe q0 = .step l r := Motion.observed_step.mp hstep0
      have hq0_typed : Motion.Typed P.root q0 := (Motion.opened_children P.root _ hinst0).1
      have hpts0 := (Motion.step_points P.root hobs0).mp hq0_typed
      exact ⟨⟨q0, hq0_typed⟩, ⟨l, hpts0.1⟩, ⟨r, hpts0.2⟩, hobs0,
        Motion.instance_mono P.root (fun _ h => h.1) hinst0,
        hEqvDP u.property hpts0.1 hleft, hEqvDP hpts0.2 v.property hright⟩
    · intro x use hgrant hprem
      have hcl : P.closed x :=
        Program.closed_by_use hgrant (fun y hy => (hprem y hy).1.choose_spec)
      refine ⟨⟨x.property, hcl⟩, fun u v hobs => ?_⟩
      rcases use with ⟨k, center, before, inner, after⟩ | (law | ⟨provider, i, ps⟩) | ⟨fuel | i, r⟩
      · exact (P.no_permissions hnoPos hnoSvc k center inner (P.central hgrant)).elim
      · obtain ⟨_, _, _, hpath, _⟩ := (P.conversion_iff .modulo x law).mp hgrant
        rw [hobs] at hpath; cases hpath
      · obtain ⟨s, hs, _⟩ := (P.provider_iff .modulo x provider i ps).mp hgrant
        simp [hnoSvc] at hs
      · have hdisp := Program.display_iff.mp hgrant
        have hr_inv := (hprem r List.mem_cons_self).2
        rcases r with ⟨⟨nr, Γr, hsr, gr⟩, htr⟩
        rcases x with ⟨qx, htx⟩
        obtain ⟨h, ks, ps, rfl, facts, hfields, hall⟩ := Motion.Display.agrees_sound P.root hdisp
        cases gr with
        | step e₁ e₂ =>
          cases h with
          | step e₁' e₂' =>
            simp only [Motion.fields, Option.some.injEq] at hfields
            subst ps
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hall
            obtain ⟨hu, hv⟩ := PathPremises.Shape.step.inj hobs
            have hptsR := (Motion.step_points P.root rfl).mp htr
            obtain ⟨q0, l, r0, hobs0, hinst0, hdpL, hdpR⟩ :=
              hr_inv ⟨_, hptsR.1⟩ ⟨_, hptsR.2⟩ rfl
            have hdp1 : DisplayPointRelated P u ⟨_, hptsR.1⟩ :=
              ⟨nr, Γr, ks, hsr, e₁', e₁, hu.symm, rfl, fun c => (facts c).symm,
                .symm hall.1, .symm hall.2.1⟩
            have hdp2 : DisplayPointRelated P ⟨_, hptsR.2⟩ v :=
              ⟨nr, Γr, hsr, ks, e₂, e₂', rfl, hv.symm, facts, hall.2.2.1, hall.2.2.2⟩
            exact ⟨q0, l, r0, hobs0, hinst0,
              displayPointRelated_trans hdp1 hdpL, displayPointRelated_trans hdpR hdp2⟩
          | _ => simp [Motion.fields] at hfields
        | _ =>
          dsimp only at hfields hobs
          cases h <;> solve | simp [Motion.fields] at hfields | cases hobs
      · obtain ⟨_, _, hctx⟩ := (P.congruence_iff .modulo x r i).mp hgrant
        rcases x with ⟨⟨_, _, _, gx⟩, _⟩
        cases gx <;> first | cases hobs | simp [equationContext] at hctx
  intro q hclosed u v hobs
  exact (hclosed Inv nofun hsat.1 hsat.2).2 u v hobs

/-- In any program with no equation rules, no congruence positions, and no services,
every `(displayGraph P).Step x y` is witnessed by a declared rule instance up to
`DisplayPointRelated P` on both endpoints. -/
theorem displayStep_witness_of_no_eq_rules (P : Program)
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = [])
    (hnoSvc : P.services = []) {x y : P.State} (hstep : (displayGraph P).Step x y) :
    ∃ (q0 : P.Claim) (l r : P.State),
      Motion.observe q0.val = .step l.val r.val ∧
      Motion.InstanceAt P.root (fun s => ∃ ht, P.closed ⟨s, ht⟩) q0.val ∧
      DisplayPointRelated P x l ∧ DisplayPointRelated P r y := by
  obtain ⟨u, v, hxu, ⟨q, hview, hcl⟩, hvy⟩ := hstep
  have hobs := (P.view_step q u v).mp hview
  obtain ⟨q0, l, r, hobs0, hinst0, hdpL, hdpR⟩ :=
    closed_step_witness_of_no_eq_rules P hnoEq hnoPos hnoSvc q hcl hobs
  exact ⟨q0, l, r, hobs0, hinst0,
    displayPointRelated_trans
      ((displayEquiv_iff_displayPointRelated_of_no_eq_rules P hnoEq hnoPos hnoSvc).mp hxu) hdpL,
    displayPointRelated_trans hdpR
      ((displayEquiv_iff_displayPointRelated_of_no_eq_rules P hnoEq hnoPos hnoSvc).mp hvy)⟩

/-! ### Rigid head and collection-cardinality lemmas for concrete controls -/

theorem stepModStar_const {n : Nat} {c : DeclName} {w : Term n}
    (h : ReflTransGen StepMod (.const c) w) : w = .const c := by
  have hstep : ∀ {x y : Term n}, StepMod x y → x = .const c → y = .const c := by
    intro x y ⟨s', t', h1, hp, h2⟩ hx
    subst hx
    obtain rfl := (collEq_const_iff h1).1 c rfl
    obtain rfl := parRed_noSchemas_const hp
    exact (collEq_const_iff h2).1 c rfl
  induction h with
  | refl => rfl
  | tail _ hs ih => exact hstep hs ih

theorem stepModStar_app_const {n : Nat} {f : DeclName} (hf : collOf? collNilName f = none)
    {a w : Term n} (h : ReflTransGen StepMod (.app (.const f) a) w) :
    ∃ a', w = .app (.const f) a' ∧ ReflTransGen StepMod a a' := by
  have hstep : ∀ {x y : Term n}, StepMod x y → ∀ u, x = .app (.const f) u →
      ∃ u', y = .app (.const f) u' ∧ StepMod u u' := by
    intro x y ⟨s', t', h1, hp, h2⟩ u hx
    subst hx
    obtain ⟨u₁, rfl, hu1⟩ := (collEq_app_const_iff hf h1).1 u rfl
    obtain ⟨u₂, rfl, harg⟩ := parRed_noSchemas_app_const hp
    obtain ⟨u', rfl, hu2⟩ := (collEq_app_const_iff hf h2).1 u₂ rfl
    exact ⟨u', rfl, ⟨u₁, u₂, hu1, harg, hu2⟩⟩
  have hstar : ∀ {x y : Term n}, ReflTransGen StepMod x y → ∀ u, x = .app (.const f) u →
      ∃ u', y = .app (.const f) u' ∧ ReflTransGen StepMod u u' := by
    intro x y hr
    induction hr with
    | refl => intro u hu; exact ⟨u, hu, .refl⟩
    | tail _ hs ih =>
      intro u hu
      obtain ⟨u₁, rfl, hr1⟩ := ih u hu
      obtain ⟨u₂, rfl, hs2⟩ := hstep hs u₁ rfl
      exact ⟨u₂, rfl, hr1.tail hs2⟩
  exact hstar h a rfl

theorem related_const_ne {T : Motion.Theory} (hplain : plainTerms T) {n : Nat}
    {c d : DeclName} (hne : c ≠ d) : ¬ Related T (.const c : Term n) (.const d) := by
  intro hrel
  obtain ⟨w, h1, h2⟩ := related_churchRosser hplain hrel
  have hw1 := stepModStar_const h1
  have hw2 := stepModStar_const h2
  exact hne (Tm.const.inj (hw1.symm.trans hw2))

theorem related_app_const_ne_const {T : Motion.Theory} (hplain : plainTerms T) {n : Nat}
    {f d : DeclName} (hf : collOf? collNilName f = none) {a : Term n} :
    ¬ Related T (.app (.const f) a) (.const d) := by
  intro hrel
  obtain ⟨w, h1, h2⟩ := related_churchRosser hplain hrel
  obtain ⟨a', hw1, _⟩ := stepModStar_app_const hf h1
  have hw2 := stepModStar_const h2
  rw [hw1] at hw2
  cases hw2

theorem related_app_const_head_eq {T : Motion.Theory} (hplain : plainTerms T) {n : Nat}
    {f g : DeclName} (hf : collOf? collNilName f = none) (hg : collOf? collNilName g = none)
    {a b : Term n} (hrel : Related T (.app (.const f) a) (.app (.const g) b)) :
    f = g ∧ ∃ w, ReflTransGen StepMod a w ∧ ReflTransGen StepMod b w := by
  obtain ⟨w, h1, h2⟩ := related_churchRosser hplain hrel
  obtain ⟨a', hw1, ha⟩ := stepModStar_app_const hf h1
  obtain ⟨b', hw2, hb⟩ := stepModStar_app_const hg h2
  rw [hw1] at hw2
  obtain ⟨hfg, rfl⟩ := Tm.app.inj hw2
  exact ⟨Tm.const.inj hfg, a', ha, hb⟩

/-- Any term that reduces under `StepMod*` to a `StepMod`-normal form `w` is related
to `w` by pure β/Σ/head `Conv`, hence by `Motion.Display.Related` in every theory. -/
theorem related_of_stepModStar_normal {T : Motion.Theory} {n : Nat} {b w : Term n}
    (hnorm : ∀ u, StepMod w u → u = w) (hred : ReflTransGen StepMod b w) :
    Related T b w := by
  obtain ⟨k, hk⟩ := reflTransGen_to_stepModN hred
  have hdev : ReflTransGen StepMod w (EmptyRootConversion.develop^[k] b) :=
    stepModN_le_developN k hk
  have heq : EmptyRootConversion.develop^[k] b = w := by
    have hfix : ∀ {x y : Term n}, ReflTransGen StepMod x y → x = w → y = w := by
      intro x y hr hx
      induction hr with
      | refl => exact hx
      | tail _ hs ih => subst ih; exact hnorm _ hs
    exact hfix hdev rfl
  have hconv := conv_developN k b
  rw [heq] at hconv
  exact .computation hconv

theorem stepMod_normal_const {n : Nat} (c : DeclName) :
    ∀ u : Term n, StepMod (.const c) u → u = .const c := by
  intro u ⟨s', t', h1, hp, h2⟩
  obtain rfl := (collEq_const_iff h1).1 c rfl
  obtain rfl := parRed_noSchemas_const hp
  exact (collEq_const_iff h2).1 c rfl

theorem stepMod_normal_collNil_const {n : Nat} (k : CollType) (c : DeclName) :
    ∀ u : Term n, StepMod (collNil k (.const c)) u → u = collNil k (.const c) := by
  intro u ⟨s', t', h1, hp, h2⟩
  obtain ⟨a1, rfl, ha1⟩ := (collEq_app_collNil_iff h1).1 (.const c) rfl
  obtain rfl := (collEq_const_iff ha1).1 c rfl
  obtain ⟨a2, rfl, hpa⟩ := parRed_noSchemas_app_const hp
  obtain rfl := parRed_noSchemas_const hpa
  obtain ⟨a3, rfl, ha3⟩ := (collEq_app_collNil_iff h2).1 (.const c) rfl
  obtain rfl := (collEq_const_iff ha3).1 c rfl
  rfl

private theorem collEq_singleton_bag_iff {n : Nat} {c d : DeclName} {u v : Term n} (h : CollEq u v) :
    (u = collLit .hashBag (.const c) [.const d] → v = collLit .hashBag (.const c) [.const d]) ∧
    (v = collLit .hashBag (.const c) [.const d] → u = collLit .hashBag (.const c) [.const d]) := by
  induction h with
  | same => exact ⟨id, id⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨fun h => ih₂.1 (ih₁.1 h), fun h => ih₁.2 (ih₂.2 h)⟩
  | app hf ha =>
    constructor
    · intro hu
      obtain ⟨hf_eq, ha_eq⟩ := Tm.app.inj hu
      obtain ⟨c', d', rfl, hc', hd'⟩ := (collEq_app_app_const_iff hf).1 _ _ _ hf_eq
      obtain rfl := (collEq_const_iff hc').1 c rfl
      obtain rfl := (collEq_const_iff hd').1 d rfl
      obtain ⟨c2, rfl, hc2⟩ := (collEq_app_collNil_iff ha).1 (.const c) ha_eq
      obtain rfl := (collEq_const_iff hc2).1 c rfl
      rfl
    · intro hv
      obtain ⟨hf_eq, ha_eq⟩ := Tm.app.inj hv
      obtain ⟨c', d', rfl, hc', hd'⟩ := (collEq_app_app_const_iff hf).2 _ _ _ hf_eq
      obtain rfl := (collEq_const_iff hc').2 c rfl
      obtain rfl := (collEq_const_iff hd').2 d rfl
      obtain ⟨c2, rfl, hc2⟩ := (collEq_app_collNil_iff ha).2 (.const c) ha_eq
      obtain rfl := (collEq_const_iff hc2).2 c rfl
      rfl
  | @bag _ a xs ys perm =>
    constructor
    · intro hu
      cases xs with
      | nil => simp [collLit, collNil, collCons] at hu
      | cons x0 xt =>
        cases xt with
        | nil =>
          simp only [collLit, List.foldr_cons, List.foldr_nil, collCons, collNil, Tm.app.injEq] at hu
          obtain ⟨⟨⟨_, rfl⟩, rfl⟩, _, _⟩ := hu
          have hys : ys = [.const d] := List.perm_singleton.mp perm.symm
          subst hys; rfl
        | cons _ _ => simp [collLit, collCons, collNil] at hu
    · intro hv
      cases ys with
      | nil => simp [collLit, collNil, collCons] at hv
      | cons y0 yt =>
        cases yt with
        | nil =>
          simp only [collLit, List.foldr_cons, List.foldr_nil, collCons, collNil, Tm.app.injEq] at hv
          obtain ⟨⟨⟨_, rfl⟩, rfl⟩, _, _⟩ := hv
          have hxs : xs = [.const d] := List.perm_singleton.mp perm
          subst hxs; rfl
        | cons _ _ => simp [collLit, collCons, collNil] at hv
  | @set _ a xs ys _ =>
    constructor
    · intro hu; cases xs <;> simp [collLit, collNil, collCons, collConsName, collNilName, ConstructorNames.collTag] at hu
    · intro hv; cases ys <;> simp [collLit, collNil, collCons, collConsName, collNilName, ConstructorNames.collTag] at hv
  | _ => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem stepMod_normal_bag_singleton_const {n : Nat} (c d : DeclName) :
    ∀ u : Term n, StepMod (collLit .hashBag (.const c) [.const d]) u →
      u = collLit .hashBag (.const c) [.const d] := by
  intro u ⟨s', t', h1, hp, h2⟩
  obtain rfl := (collEq_singleton_bag_iff h1).1 rfl
  change ParRed Tower.rules.headEq noSchemas
    (.app (.app (.app (.const (collConsName .hashBag)) (.const c)) (.const d))
      (.app (.const (collNilName .hashBag)) (.const c))) t' at hp
  generalize hx : (Tm.app (.app (.app (.const (collConsName .hashBag)) (.const c)) (.const d))
      (.app (.const (collNilName .hashBag)) (.const c)) : Term n) = x at hp
  cases hp with
  | app hf ha =>
    cases hx
    obtain ⟨c', d', rfl, hc, hd⟩ := parRed_noSchemas_app_app_const hf
    obtain rfl := parRed_noSchemas_const hc
    obtain rfl := parRed_noSchemas_const hd
    obtain ⟨c2, rfl, hc2⟩ := parRed_noSchemas_app_const ha
    obtain rfl := parRed_noSchemas_const hc2
    exact (collEq_singleton_bag_iff h2).1 rfl
  | betaPi _ _ => cases hx
  | algebraic imp _ _ _ => exact imp.elim
  | _ => cases hx

/-- No `collCons` term can ever `StepMod*`-reduce to a `collNil` term. -/
theorem not_stepModStar_collCons_collNil {n : Nat} {k l : CollType} {a x xs b : Term n} :
    ¬ ReflTransGen StepMod (collCons k a x xs) (collNil l b) := by
  let NotCons : {m : Nat} → Term m → Prop := fun t => ∀ k' a' x' xs', t ≠ collCons k' a' x' xs'
  have hcoll : ∀ {m : Nat} {u v : Term m}, CollEq u v → (NotCons u ↔ NotCons v) := by
    clear k l a x xs b
    intro m u v hce
    induction hce with
    | same => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @app _ f g p q hf _ _ _ =>
      constructor
      · intro hu k' a' x' xs' hv
        obtain ⟨rfl, rfl⟩ := Tm.app.inj hv
        obtain ⟨a0, x0, hfa, _, _⟩ := (collEq_app_app_const_iff hf).2 _ a' x' rfl
        exact hu k' a0 x0 p (congrArg (Tm.app · p) hfa)
      · intro hv k' a' x' xs' hu
        obtain ⟨rfl, rfl⟩ := Tm.app.inj hu
        obtain ⟨a0, x0, hga, _, _⟩ := (collEq_app_app_const_iff hf).1 _ a' x' rfl
        exact hv k' a0 x0 q (congrArg (Tm.app · q) hga)
    | @bag _ a0 xs0 ys0 perm =>
      constructor
      · intro hu k' a' x' xs' hv
        cases ys0 with
        | nil => simp [collLit, collNil, collCons] at hv
        | cons y0 yt0 =>
          cases xs0 with
          | nil => exact absurd perm.nil_eq (by simp)
          | cons x0 xt0 => exact hu .hashBag a0 x0 (collLit .hashBag a0 xt0) rfl
      · intro hv k' a' x' xs' hu
        cases xs0 with
        | nil => simp [collLit, collNil, collCons] at hu
        | cons x0 xt0 =>
          cases ys0 with
          | nil => exact absurd perm.symm.nil_eq (by simp)
          | cons y0 yt0 => exact hv .hashBag a0 y0 (collLit .hashBag a0 yt0) rfl
    | @set _ a0 xs0 ys0 mem =>
      constructor
      · intro hu k' a' x' xs' hv
        cases ys0 with
        | nil => simp [collLit, collNil, collCons] at hv
        | cons y0 yt0 =>
          cases xs0 with
          | nil => exact absurd ((mem y0).mpr List.mem_cons_self) (by simp)
          | cons x0 xt0 => exact hu .hashSet a0 x0 (collLit .hashSet a0 xt0) rfl
      · intro hv k' a' x' xs' hu
        cases xs0 with
        | nil => simp [collLit, collNil, collCons] at hu
        | cons x0 xt0 =>
          cases ys0 with
          | nil => exact absurd ((mem x0).mp List.mem_cons_self) (by simp)
          | cons y0 yt0 => exact hv .hashSet a0 y0 (collLit .hashSet a0 yt0) rfl
    | _ =>
      exact ⟨fun _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩
  have hpar : ∀ {u v : Term n}, ParRed Tower.rules.headEq noSchemas u v → NotCons v → NotCons u := by
    intro u v hp hv k' a' x' xs' hu
    subst hu
    generalize hz : (collCons k' a' x' xs' : Term n) = z at hp
    cases hp with
    | app hf hxs =>
      cases hz
      obtain ⟨a0, x0, rfl, _, _⟩ := parRed_noSchemas_app_app_const hf
      exact hv k' a0 x0 _ rfl
    | betaPi _ _ => cases hz
    | algebraic imp _ _ _ => exact imp.elim
    | _ => cases hz
  have hstar : ∀ {u v : Term n}, ReflTransGen StepMod u v → NotCons v → NotCons u := by
    intro u v hr
    induction hr with
    | refl => exact id
    | tail _ hsm ih =>
      intro hv
      obtain ⟨u', v', hc1, hp, hc2⟩ := hsm
      exact ih ((hcoll hc1).mpr (hpar hp ((hcoll hc2).mpr hv)))
  intro hred
  have hnc : NotCons (collCons k a x xs) :=
    hstar hred (fun _ _ _ _ h => by simp [collNil, collCons] at h)
  exact hnc k a x xs rfl

/-- Generalized version of `not_stepModStar_collCons_collNil`: no `collCons` can reduce
under `StepMod*` to any term that is not itself a `collCons`. -/
theorem not_stepModStar_collCons_of_nonCollCons {n : Nat} {k : CollType} {a x xs v : Term n}
    (hv_not : ∀ k' a' x' xs', v ≠ collCons k' a' x' xs') :
    ¬ ReflTransGen StepMod (collCons k a x xs) v := by
  let NotCons : {m : Nat} → Term m → Prop := fun t =>
    ∀ k' a' x' xs', t ≠ collCons k' a' x' xs'
  have hcoll : ∀ {m : Nat} {u w : Term m}, CollEq u w → (NotCons u ↔ NotCons w) := by
    clear a x xs v hv_not
    intro m u w hce
    induction hce with
    | same => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @app _ f g p q hf _ _ _ =>
      constructor
      · intro hu k' a' x' xs' hw
        obtain ⟨rfl, rfl⟩ := Tm.app.inj hw
        obtain ⟨a0, x0, hfa, _, _⟩ := (collEq_app_app_const_iff hf).2 _ a' x' rfl
        exact hu k' a0 x0 p (congrArg (Tm.app · p) hfa)
      · intro hw k' a' x' xs' hu
        obtain ⟨rfl, rfl⟩ := Tm.app.inj hu
        obtain ⟨a0, x0, hga, _, _⟩ := (collEq_app_app_const_iff hf).1 _ a' x' rfl
        exact hw k' a0 x0 q (congrArg (Tm.app · q) hga)
    | @bag _ a0 xs0 ys0 perm =>
      constructor
      · intro hu k' a' x' xs' hw
        cases ys0 with
        | nil => simp [collLit, collNil, collCons] at hw
        | cons y0 yt0 =>
          cases xs0 with
          | nil => exact absurd perm.nil_eq (by simp)
          | cons x0 xt0 => exact hu .hashBag a0 x0 (collLit .hashBag a0 xt0) rfl
      · intro hw k' a' x' xs' hu
        cases xs0 with
        | nil => simp [collLit, collNil, collCons] at hu
        | cons x0 xt0 =>
          cases ys0 with
          | nil => exact absurd perm.symm.nil_eq (by simp)
          | cons y0 yt0 => exact hw .hashBag a0 y0 (collLit .hashBag a0 yt0) rfl
    | @set _ a0 xs0 ys0 mem =>
      constructor
      · intro hu k' a' x' xs' hw
        cases ys0 with
        | nil => simp [collLit, collNil, collCons] at hw
        | cons y0 yt0 =>
          cases xs0 with
          | nil => exact absurd ((mem y0).mpr List.mem_cons_self) (by simp)
          | cons x0 xt0 => exact hu .hashSet a0 x0 (collLit .hashSet a0 xt0) rfl
      · intro hw k' a' x' xs' hu
        cases xs0 with
        | nil => simp [collLit, collNil, collCons] at hu
        | cons x0 xt0 =>
          cases ys0 with
          | nil => exact absurd ((mem x0).mp List.mem_cons_self) (by simp)
          | cons y0 yt0 => exact hw .hashSet a0 y0 (collLit .hashSet a0 yt0) rfl
    | _ =>
      exact ⟨fun _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩
  have hpar : ∀ {u w : Term n}, ParRed Tower.rules.headEq noSchemas u w → NotCons w → NotCons u := by
    intro u w hp hw k' a' x' xs' hu
    subst hu
    generalize hz : (collCons k' a' x' xs' : Term n) = z at hp
    cases hp with
    | app hf _ =>
      cases hz
      obtain ⟨a0, x0, rfl, _, _⟩ := parRed_noSchemas_app_app_const hf
      exact hw k' a0 x0 _ rfl
    | betaPi _ _ => cases hz
    | algebraic imp _ _ _ => exact imp.elim
    | _ => cases hz
  have hstar : ∀ {u w : Term n}, ReflTransGen StepMod u w → NotCons w → NotCons u := by
    intro u w hr
    induction hr with
    | refl => exact id
    | tail _ hsm ih =>
      intro hw
      obtain ⟨u', w', hc1, hp, hc2⟩ := hsm
      exact ih ((hcoll hc1).mpr (hpar hp ((hcoll hc2).mpr hw)))
  intro hred
  exact hstar hred hv_not k a x xs rfl

private theorem applyAll_one {n k : Nat} (hk : k = 1) (f : Fin k → Term n) (hd : Term n) :
    Mettapedia.GSLT.LanguageDef.DependentSignatures.ConstructorImage.applyAll f hd =
      .app hd (f ⟨0, by omega⟩) := by
  subst hk; rfl

/-- Abstract case decomposition of `equationContext` so concrete programs never trigger
`whnf` expansion of `entry.view` during case splits on `ty`, `u`, `v`. -/
private theorem equationContext_cases {T : Motion.Theory} {n : Nat} {Γ : Context n}
    {hs : List (Call T.judgments n)} {ty u v : Term n} {i width : Nat} {r : Query T}
    (hctx : equationContext T i ⟨n, Γ, hs, .equation ty u v⟩ = some (width, r)) :
    (∃ a b x0 y0, ty = .pi a b ∧ u = .lam x0 ∧ v = .lam y0) ∨
    (∃ j, collectionArgument T (i / 2) ⟨n, Γ, hs, .equation ty u v⟩ = some (j, r) ∧ width = 0) ∨
    (∃ ci ∈ T.entry.view, ci.source.available = true ∧
      ∃ left right, unpack ci u = some left ∧ unpack ci v = some right ∧
      ∃ j : Fin ci.before.arity,
        (List.finRange ci.before.arity).find? (fun pos => (ci.change.slots pos).rev.val == i / 2) = some j ∧
      ∃ active, (T.entry.symbols.find? fun s => s.label == ci.source.label && s.kind == ci.source.kind) = some active ∧
      ∃ field, active.active.operation.arguments[j.rev.val]? = some field ∧
      (forward left).eraseIdx j.rev.val = (forward right).eraseIdx j.rev.val ∧
      ∃ sub, under field.locals.length Γ hs ⟨subst left (ci.before.arguments.lookup j), left j⟩
          ⟨subst right (ci.before.arguments.lookup j), right j⟩ = some sub ∧
      ∃ a b, sub.goal = .step a b ∧ a.type = b.type ∧ width = field.locals.length ∧
        r = { sub with goal := .equation a.type a.value b.value }) := by
  simp only [equationContext] at hctx
  split at hctx
  case isFalse =>
    obtain ⟨⟨j,s⟩,hca,eq⟩ := Option.map_eq_some_iff.mp hctx
    cases eq
    exact .inr (.inl ⟨j,hca,rfl⟩)
  have hrest :
      (T.entry.view.findSome? fun ci => do
          guard (ci.source.available)
          let left ← unpack ci u
          let right ← unpack ci v
          let j ← (List.finRange ci.before.arity).find? fun pos => (ci.change.slots pos).rev.val == i / 2
          let active ← T.entry.symbols.find? fun s =>
            s.label == ci.source.label && s.kind == ci.source.kind
          let field ← active.active.operation.arguments[j.rev.val]?
          let w := field.locals.length
          guard ((forward left).eraseIdx j.rev.val = (forward right).eraseIdx j.rev.val)
          let t := ci.before.arguments.lookup j
          let sub ← under w Γ hs ⟨subst left t, left j⟩ ⟨subst right t, right j⟩
          let .step a b := sub.goal | none
          guard (a.type = b.type)
          return (w, {sub with goal := .equation a.type a.value b.value})) = some (width, r) →
      (∃ j, collectionArgument T (i / 2) ⟨n, Γ, hs, .equation ty u v⟩ = some (j, r) ∧ width = 0) ∨
      (∃ ci ∈ T.entry.view, ci.source.available = true ∧
        ∃ left right, unpack ci u = some left ∧ unpack ci v = some right ∧
        ∃ j : Fin ci.before.arity,
          (List.finRange ci.before.arity).find? (fun pos => (ci.change.slots pos).rev.val == i / 2) = some j ∧
        ∃ active, (T.entry.symbols.find? fun s => s.label == ci.source.label && s.kind == ci.source.kind) = some active ∧
        ∃ field, active.active.operation.arguments[j.rev.val]? = some field ∧
        (forward left).eraseIdx j.rev.val = (forward right).eraseIdx j.rev.val ∧
        ∃ sub, under field.locals.length Γ hs ⟨subst left (ci.before.arguments.lookup j), left j⟩
            ⟨subst right (ci.before.arguments.lookup j), right j⟩ = some sub ∧
        ∃ a b, sub.goal = .step a b ∧ a.type = b.type ∧ width = field.locals.length ∧
          r = { sub with goal := .equation a.type a.value b.value }) := by
    intro h
    obtain ⟨ci, hci_mem, hrow⟩ := List.exists_of_findSome?_eq_some h
    simp only [bind, pure, Option.bind_eq_some_iff] at hrow
    obtain ⟨_, hav, left, hleft, right, hright, j, hj, active, hact, field, hfld, _, her, sub, hsub, hlast⟩ := hrow
    have hav' : ci.source.available = true := by simpa [guard] using hav
    have her' : (forward left).eraseIdx j.rev.val = (forward right).eraseIdx j.rev.val := by
      simpa [guard] using her
    cases hsg : sub.goal with
    | step a b =>
      rw [hsg] at hlast
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hlast
      obtain ⟨_, htyeq, hw, hr⟩ := hlast
      have htyeq' : a.type = b.type := by simpa [guard] using htyeq
      exact .inr ⟨ci, hci_mem, hav', left, right, hleft, hright, j, hj, active, hact,
        field, hfld, her', sub, hsub, a, b, hsg, htyeq', hw.symm, hr.symm⟩
    | _ => rw [hsg] at hlast; cases hlast
  unfold equationColumn at hctx
  dsimp only at hctx
  cases ty with
  | pi a b =>
    cases u with
    | lam x0 =>
      cases v with
      | lam y0 => exact .inl ⟨a, b, x0, y0, rfl, rfl, rfl⟩
      | _ => exact .inr (hrest hctx)
    | _ => exact .inr (hrest hctx)
  | _ => exact .inr (hrest hctx)

/-- If `collCons .hashBag a x xs` reduces under `StepMod*` to the singleton bag
`collLit .hashBag (.const c) [.const d]`, then `xs` reduces under `StepMod*` to
`collNil .hashBag (.const c)`. -/
theorem stepModStar_bag_singleton_tail {n : Nat} {c d : DeclName} {a x xs : Term n}
    (hred : ReflTransGen StepMod (collCons .hashBag a x xs) (collLit .hashBag (.const c) [.const d])) :
    ReflTransGen StepMod xs (collNil .hashBag (.const c)) := by
  let TailEmpty : {m : Nat} → Term m → Prop := fun t =>
    ∀ a' x' xs', t = collCons .hashBag a' x' xs' →
      ReflTransGen StepMod a' (.const c) ∧ ReflTransGen StepMod xs' (collNil .hashBag (.const c))
  have hcoll : ∀ {m : Nat} {u v : Term m}, CollEq u v → (TailEmpty u ↔ TailEmpty v) := by
    clear a x xs hred
    intro m u v hce
    induction hce with
    | same => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @app _ f g p q hf hpq _ _ =>
      constructor
      · intro hu a' x' xs' hv
        obtain ⟨rfl, rfl⟩ := Tm.app.inj hv
        obtain ⟨a0, x0, hfa, ha0, _⟩ := (collEq_app_app_const_iff hf).2 _ a' x' rfl
        obtain ⟨ha_red, hp_red⟩ := hu a0 x0 p (congrArg (Tm.app · p) hfa)
        exact ⟨.head (stepMod_of_collEq (.symm ha0)) ha_red,
          .head (stepMod_of_collEq (.symm hpq)) hp_red⟩
      · intro hv a' x' xs' hu
        obtain ⟨rfl, rfl⟩ := Tm.app.inj hu
        obtain ⟨a0, x0, hga, ha0, _⟩ := (collEq_app_app_const_iff hf).1 _ a' x' rfl
        obtain ⟨ha_red, hq_red⟩ := hv a0 x0 q (congrArg (Tm.app · q) hga)
        exact ⟨.head (stepMod_of_collEq ha0) ha_red,
          .head (stepMod_of_collEq hpq) hq_red⟩
    | @bag _ a0 xs0 ys0 perm =>
      constructor
      · intro hu a' x' xs' hv
        cases ys0 with
        | nil => simp [collLit, collNil, collCons] at hv
        | cons y0 yt0 =>
          simp only [collLit, List.foldr_cons, collCons, Tm.app.injEq] at hv
          obtain ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩ := hv
          cases xs0 with
          | nil => exact absurd perm.nil_eq (by simp)
          | cons x0 xt0 =>
            obtain ⟨ha_red, hxt_red⟩ := hu a0 x0 (collLit .hashBag a0 xt0) rfl
            cases xt0 with
            | nil =>
              have hlen : (y0 :: yt0).length = 1 := perm.length_eq.symm
              cases yt0 with
              | nil => exact ⟨ha_red, hxt_red⟩
              | cons _ _ => simp at hlen
            | cons x1 xt1 => exact absurd hxt_red not_stepModStar_collCons_collNil
      · intro hv a' x' xs' hu
        cases xs0 with
        | nil => simp [collLit, collNil, collCons] at hu
        | cons x0 xt0 =>
          simp only [collLit, List.foldr_cons, collCons, Tm.app.injEq] at hu
          obtain ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩ := hu
          cases ys0 with
          | nil => exact absurd perm.symm.nil_eq (by simp)
          | cons y0 yt0 =>
            obtain ⟨ha_red, hyt_red⟩ := hv a0 y0 (collLit .hashBag a0 yt0) rfl
            cases yt0 with
            | nil =>
              have hlen : (x0 :: xt0).length = 1 := perm.length_eq
              cases xt0 with
              | nil => exact ⟨ha_red, hyt_red⟩
              | cons _ _ => simp at hlen
            | cons y1 yt1 => exact absurd hyt_red not_stepModStar_collCons_collNil
    | @set _ a0 xs0 ys0 _ =>
      constructor
      · intro _ a' x' xs' hv
        cases ys0 <;> simp [collLit, collNil, collCons, collConsName, ConstructorNames.collTag] at hv
      · intro _ a' x' xs' hu
        cases xs0 <;> simp [collLit, collNil, collCons, collConsName, ConstructorNames.collTag] at hu
    | _ =>
      exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  have hpar : ∀ {u v : Term n}, ParRed Tower.rules.headEq noSchemas u v →
      TailEmpty v → TailEmpty u := by
    intro u v hp hv a' x' xs' hu
    subst hu
    generalize hz : (collCons .hashBag a' x' xs' : Term n) = z at hp
    cases hp with
    | app hf hxs =>
      cases hz
      obtain ⟨a0, x0, rfl, ha0, _⟩ := parRed_noSchemas_app_app_const hf
      obtain ⟨ha_red, hxs_red⟩ := hv a0 x0 _ rfl
      exact ⟨.head (stepMod_of_parRed ha0) ha_red, .head (stepMod_of_parRed hxs) hxs_red⟩
    | betaPi _ _ => cases hz
    | algebraic imp _ _ _ => exact imp.elim
    | _ => cases hz
  have hstar : ∀ {u v : Term n}, ReflTransGen StepMod u v → TailEmpty v → TailEmpty u := by
    intro u v hr
    induction hr with
    | refl => exact id
    | tail _ hsm ih =>
      intro hv
      obtain ⟨u', v', hc1, hp, hc2⟩ := hsm
      exact ih ((hcoll hc1).mpr (hpar hp ((hcoll hc2).mpr hv)))
  have hbase : TailEmpty (m := n) (collLit .hashBag (.const c) [.const d]) := by
    intro a' x' xs' h
    simp only [collLit, List.foldr_cons, List.foldr_nil, collCons, Tm.app.injEq] at h
    obtain ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩ := h
    exact ⟨.refl, .refl⟩
  exact (hstar hred hbase a x xs rfl).2

end ControlInfrastructure

namespace Controls

/-! ### Section 5.1: Compiled `FlatGrowth` controls (`Base`, `Idle`, `Shared`, `Loose`, `LooseIdle`) -/

namespace FlatGrowth

open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Section)
open ConstructorNames (collTy collLit collNil collCons collNilName collConsName collOf?)
open ConstantExpansion (expand expandCtx)

def ruleA : GrammarRule :=
  { label := "A", category := "T", params := [], syntaxPattern := [.terminal "a"] }

def ruleBag : GrammarRule :=
  { label := "Bag", category := "T",
    params := [.simple "xs" (.collection .hashBag (.base "T"))], syntaxPattern := [] }

def ruleSet : GrammarRule :=
  { label := "Set", category := "T",
    params := [.simple "xs" (.collection .hashSet (.base "T"))], syntaxPattern := [] }

def ruleSeq : GrammarRule :=
  { label := "Seq", category := "T",
    params := [.simple "xs" (.collection .vec (.base "T"))], syntaxPattern := [] }

def ruleNew : GrammarRule :=
  { label := "New", category := "T", params := [], syntaxPattern := [.terminal "new"] }

def ruleAlso : GrammarRule :=
  { label := "Also", category := "T",
    params := [.simple "xs" (.collection .hashBag (.base "T"))], syntaxPattern := [] }

inductive Variant where
  | base | idle | shared | loose | looseIdle
  deriving DecidableEq

def parts : Variant → List Section
  | .base | .loose =>
    [.objects (.types [.plain "T"]),
     .objects (.terms [ruleA, ruleBag, ruleSet, ruleSeq] [])]
  | .idle | .looseIdle =>
    [.objects (.types [.plain "T"]),
     .objects (.terms [ruleA, ruleBag, ruleSet, ruleSeq, ruleNew] [])]
  | .shared =>
    [.objects (.types [.plain "T"]),
     .objects (.terms [ruleA, ruleBag, ruleSet, ruleSeq, ruleAlso] [])]

def dropSite (pos : Nat) (name ctor : String) (k : CollType) : MovementTelescopes.Site :=
  ⟨⟨[], 0, "FlatGrowth", pos, 0, 0⟩,
    .movement ⟨name,
      [("x", .inl (.base "T")), ("xs", .inl (.collection k (.base "T")))],
      [], false,
      .apply ctor [.collection k [.fvar "x"] (some "xs")],
      .apply ctor [.collection k [] (some "xs")]⟩,
    2⟩

def chooseSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "FlatGrowth", 3, 0, 0⟩,
    .movement ⟨"Choose",
      [("x", .inl (.base "T")), ("xs", .inl (.collection .hashBag (.base "T")))],
      [], false,
      .apply "Bag" [.collection .hashBag [] (some "xs")],
      .apply "Bag" [.collection .hashBag [.fvar "x"] (some "xs")]⟩,
    2⟩

def selection (v : Variant) : MovementTelescopes.Selection where
  target := ["FlatGrowth"]
  parts := parts v
  sites :=
    let drops := [dropSite 0 "DropB" "Bag" .hashBag,
                  dropSite 1 "DropS" "Set" .hashSet,
                  dropSite 2 "DropV" "Seq" .vec]
    match v with
    | .base | .idle | .shared => drops
    | .loose | .looseIdle => drops ++ [chooseSite]
  distinct := by cases v <;> simp [dropSite, chooseSite]

set_option maxRecDepth 100000 in
theorem decoded (v : Variant) :
    (assemble (parts v) (Motion.collections (selection v))).toOption.isSome := by
  cases v <;> kernel_reflexivity

def entry (v : Variant) : Entry :=
  (assemble (parts v) (Motion.collections (selection v))).toOption.get (decoded v)

def tmT {n : Nat} : Term n := .const `T
def tmA {n : Nat} : Term n := .const `A
def tmNew {n : Nat} : Term n := .const `New
def tmBag {n : Nat} (xs : Term n) : Term n := .app (.const `Bag) xs
def tmSet {n : Nat} (xs : Term n) : Term n := .app (.const `Set) xs
def tmSeq {n : Nat} (xs : Term n) : Term n := .app (.const `Seq) xs
def tmAlso {n : Nat} (xs : Term n) : Term n := .app (.const `Also) xs

def dropCtx (k : CollType) : Context 2 :=
  .snoc (.snoc .nil tmT) (collTy k tmT)

def dropScheme (ctor : DeclName) (k : CollType) : Motion.Scheme [] :=
  ⟨2, dropCtx k, Motion.together [],
    .step ⟨tmT, .app (.const ctor) (collCons k tmT (.var 1) (.var 0))⟩
          ⟨tmT, .app (.const ctor) (.var 0)⟩⟩

def chooseScheme : Motion.Scheme [] :=
  ⟨2, dropCtx .hashBag, Motion.together [],
    .step ⟨tmT, tmBag (.var 0)⟩
          ⟨tmT, tmBag (collCons .hashBag tmT (.var 1) (.var 0))⟩⟩

def schemes : Variant → List (Motion.Scheme [])
  | .base | .idle | .shared =>
    [dropScheme `Bag .hashBag, dropScheme `Set .hashSet, dropScheme `Seq .vec]
  | .loose | .looseIdle =>
    [dropScheme `Bag .hashBag, dropScheme `Set .hashSet, dropScheme `Seq .vec, chooseScheme]

def constAdvice : Motion.Advice := fun _ _ {_} _ _ => some tmT

set_option maxRecDepth 100000 in
def theory (v : Variant) : Motion.Theory where
  source := selection v
  entry := entry v
  judgments := []
  sites := schemes v
  advice := constAdvice
  objects := by cases v <;> kernel_reflexivity
  headers := by cases v <;> kernel_reflexivity
  installed := by cases v <;> kernel_reflexivity

def prog (v : Variant) : Program where
  source := selection v
  root := theory v
  selected := by cases v <;> kernel_reflexivity
  services := []

abbrev baseProgram : Program := prog .base
abbrev idleProgram : Program := prog .idle
abbrev sharedProgram : Program := prog .shared
abbrev looseProgram : Program := prog .loose
abbrev looseIdleProgram : Program := prog .looseIdle

theorem plain (v : Variant) : plainTerms (prog v).root := by
  cases v <;> rfl

theorem no_positions (v : Variant) : positions (prog v).source = [] := by
  cases v <;> rfl

theorem no_services (v : Variant) : (prog v).services = [] := rfl

theorem no_judgments (v : Variant) : (prog v).root.judgments = [] := rfl

theorem no_eq_rules (v : Variant) (i : (prog v).root.Index)
    (ty u v' : Term ((prog v).root.atIndex i).size) :
    ((prog v).root.atIndex i).conclusion ≠ .equation ty u v' := by
  cases v <;> fin_cases i <;> intro h <;> cases h

/-! #### Direct formation-sensitive typings and open actions (`FlatGrowth`) -/

private theorem typing_T (v : Variant) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil tmT (.head (.sort Tower.zero)) := by
  have hc : (rules (prog v).root.entry).constantType `T = some (.head (.sort Tower.zero)) := by
    cases v <;> kernel_reflexivity
  exact .const hc (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)

private theorem typing_A (v : Variant) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil tmA tmT := by
  have hc : (rules (prog v).root.entry).constantType `A = some tmT := by
    cases v <;> kernel_reflexivity
  exact .const hc (typing_T v) (LevelTower.IsUniverse.sort _)

private theorem typing_New_idle :
    FormationSensitive.Typing (rules idleProgram.root.entry) .nil tmNew tmT := by
  have hc : (rules idleProgram.root.entry).constantType `New = some tmT := by kernel_reflexivity
  exact .const hc (typing_T .idle) (LevelTower.IsUniverse.sort _)

private theorem typing_New_looseIdle :
    FormationSensitive.Typing (rules looseIdleProgram.root.entry) .nil tmNew tmT := by
  have hc : (rules looseIdleProgram.root.entry).constantType `New = some tmT := by kernel_reflexivity
  exact .const hc (typing_T .looseIdle) (LevelTower.IsUniverse.sort _)

private theorem typing_collTyName (v : Variant) (k : CollType) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (.const (ConstructorNames.collTyName k))
      (.pi (.head (.sort Tower.zero)) (.head (.sort Tower.zero))) := by
  have hc : (rules (prog v).root.entry).constantType (ConstructorNames.collTyName k) =
      some (.pi (.head (.sort Tower.zero)) (.head (.sort Tower.zero))) := by
    cases v <;> cases k <;> kernel_reflexivity
  exact .const hc
    (.piForm (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

private theorem typing_collTy_T (v : Variant) (k : CollType) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (collTy k tmT)
      (.head (.sort Tower.zero)) :=
  .appElim (typing_collTyName v k) (typing_T v)

private theorem typing_collNilName (v : Variant) (k : CollType) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (.const (collNilName k))
      (.pi (.head (.sort Tower.zero)) (collTy k (.var 0))) := by
  have hbody : FormationSensitive.Typing (rules (prog v).root.entry)
      (.snoc .nil (.head (.sort Tower.zero))) (collTy k (.var 0)) (.head (.sort Tower.zero)) :=
    .appElim (typing_collTyName v k).weaken (.var 0)
  have hc : (rules (prog v).root.entry).constantType (collNilName k) =
      some (.pi (.head (.sort Tower.zero)) (collTy k (.var 0))) := by
    cases v <;> cases k <;> kernel_reflexivity
  exact .const hc
    (.piForm (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      hbody (LevelTower.IsUniverse.sort _) (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

private theorem typing_collNil_T (v : Variant) (k : CollType) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (collNil k tmT) (collTy k tmT) :=
  .appElim (typing_collNilName v k) (typing_T v)

private theorem typing_collConsName (v : Variant) (k : CollType) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (.const (collConsName k))
      (.pi (.head (.sort Tower.zero))
        (.pi (.var 0) (.pi (collTy k (.var 1)) (collTy k (.var 2))))) := by
  let R := rules (prog v).root.entry
  have h1 : FormationSensitive.Typing R (.snoc .nil (.head (.sort Tower.zero)))
      (.var 0) (.head (.sort Tower.zero)) := .var 0
  have hc1 : FormationSensitive.Typing R (.snoc .nil (.head (.sort Tower.zero)))
      (collTy k (.var 0)) (.head (.sort Tower.zero)) :=
    .appElim (typing_collTyName v k).weaken (.var 0)
  have hc2 : FormationSensitive.Typing R (.snoc (.snoc .nil (.head (.sort Tower.zero))) (.var 0))
      (collTy k (.var 1)) (.head (.sort Tower.zero)) := hc1.weaken
  have hc3 : FormationSensitive.Typing R
      (.snoc (.snoc (.snoc .nil (.head (.sort Tower.zero))) (.var 0)) (collTy k (.var 1)))
      (collTy k (.var 2)) (.head (.sort Tower.zero)) := hc2.weaken
  have hpi3 : FormationSensitive.Typing R (.snoc (.snoc .nil (.head (.sort Tower.zero))) (.var 0))
      (.pi (collTy k (.var 1)) (collTy k (.var 2))) (.head (.sort (.max Tower.zero Tower.zero))) :=
    .piForm hc2 (LevelTower.IsUniverse.sort _) hc3 (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  have hpi2 : FormationSensitive.Typing R (.snoc .nil (.head (.sort Tower.zero)))
      (.pi (.var 0) (.pi (collTy k (.var 1)) (collTy k (.var 2))))
      (.head (.sort (.max Tower.zero (.max Tower.zero Tower.zero)))) :=
    .piForm h1 (LevelTower.IsUniverse.sort _) hpi3 (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  have hpi1 : FormationSensitive.Typing R .nil
      (.pi (.head (.sort Tower.zero)) (.pi (.var 0) (.pi (collTy k (.var 1)) (collTy k (.var 2)))))
      (.head (.sort (.max (.succ Tower.zero) (.max Tower.zero (.max Tower.zero Tower.zero))))) :=
    .piForm (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      hpi2 (LevelTower.IsUniverse.sort _) (LevelTower.Join.sorts _ _)
  have hc : (rules (prog v).root.entry).constantType (collConsName k) =
      some (.pi (.head (.sort Tower.zero))
        (.pi (.var 0) (.pi (collTy k (.var 1)) (collTy k (.var 2))))) := by
    cases v <;> cases k <;> kernel_reflexivity
  exact .const hc hpi1 (LevelTower.IsUniverse.sort _)

private theorem typing_collCons_T (v : Variant) (k : CollType) {x xs : Term 0}
    (hx : FormationSensitive.Typing (rules (prog v).root.entry) .nil x tmT)
    (hxs : FormationSensitive.Typing (rules (prog v).root.entry) .nil xs (collTy k tmT)) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (collCons k tmT x xs) (collTy k tmT) := by
  have h1 := FormationSensitive.Typing.appElim (typing_collConsName v k) (typing_T v)
  have h2 := FormationSensitive.Typing.appElim h1 hx
  exact FormationSensitive.Typing.appElim h2 hxs

private theorem typing_Bag (v : Variant) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (.const `Bag)
      (.pi (collTy .hashBag tmT) tmT) := by
  have hc : (rules (prog v).root.entry).constantType `Bag = some (.pi (collTy .hashBag tmT) tmT) := by
    cases v <;> kernel_reflexivity
  exact .const hc
    (.piForm (typing_collTy_T v .hashBag) (LevelTower.IsUniverse.sort _)
      (typing_T v).weaken (LevelTower.IsUniverse.sort _) (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

private theorem typing_Set (v : Variant) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (.const `Set)
      (.pi (collTy .hashSet tmT) tmT) := by
  have hc : (rules (prog v).root.entry).constantType `Set = some (.pi (collTy .hashSet tmT) tmT) := by
    cases v <;> kernel_reflexivity
  exact .const hc
    (.piForm (typing_collTy_T v .hashSet) (LevelTower.IsUniverse.sort _)
      (typing_T v).weaken (LevelTower.IsUniverse.sort _) (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

private theorem typing_Seq (v : Variant) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (.const `Seq)
      (.pi (collTy .vec tmT) tmT) := by
  have hc : (rules (prog v).root.entry).constantType `Seq = some (.pi (collTy .vec tmT) tmT) := by
    cases v <;> kernel_reflexivity
  exact .const hc
    (.piForm (typing_collTy_T v .vec) (LevelTower.IsUniverse.sort _)
      (typing_T v).weaken (LevelTower.IsUniverse.sort _) (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

def idOpen : OpenAction [] [] := OpenAction.identity []

def retractNewOpen : OpenAction [] [] :=
  ⟨fun c => if c = `New then .const `A else .const c, fun i => Fin.elim0 i⟩

def retractAlsoOpen : OpenAction [] [] :=
  ⟨fun c => if c = `Also then .const `Bag else .const c, fun i => Fin.elim0 i⟩

private theorem constantType_mem_names {e : Entry} {c : DeclName} {ty : Term 0}
    (h : (rules e).constantType c = some ty) : c ∈ e.registration.profiles.map Prod.fst := by
  change (DependentFormation.extend Tower.rules e.registration.profiles).constantType c = some ty at h
  unfold DependentFormation.extend at h; dsimp only at h
  cases hl : e.registration.profiles.lookup c with
  | none => rw [hl] at h; cases h
  | some p =>
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp hl
    exact List.mem_map.mpr ⟨(c, p), by rw [eq]; simp, rfl⟩

private theorem base_profile_names :
    baseProgram.root.entry.registration.profiles.map Prod.fst =
      [`T, `A, `Bag, `Set, `Seq,
       ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
       ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
       ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec] := by
  kernel_reflexivity

private theorem idle_profile_names :
    idleProgram.root.entry.registration.profiles.map Prod.fst =
      [`T, `A, `Bag, `Set, `Seq, `New,
       ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
       ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
       ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec] := by
  kernel_reflexivity

private theorem shared_profile_names :
    sharedProgram.root.entry.registration.profiles.map Prod.fst =
      [`T, `A, `Bag, `Set, `Seq, `Also,
       ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
       ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
       ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec] := by
  kernel_reflexivity

private theorem loose_profile_names :
    looseProgram.root.entry.registration.profiles.map Prod.fst =
      [`T, `A, `Bag, `Set, `Seq,
       ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
       ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
       ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec] := by
  kernel_reflexivity

private theorem looseIdle_profile_names :
    looseIdleProgram.root.entry.registration.profiles.map Prod.fst =
      [`T, `A, `Bag, `Set, `Seq, `New,
       ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
       ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
       ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec] := by
  kernel_reflexivity

private theorem flatGrowth_action_typed_of_names {v w : Variant} {a : OpenAction [] []}
    (hconst : ∀ c ty, (rules (prog v).root.entry).constantType c = some ty →
      FormationSensitive.Typing (rules (prog w).root.entry) .nil (a.symbols c) (expand a.symbols ty)) :
    OpenAction.Typed (prog v).root.signature (prog w).root.signature a :=
  ⟨⟨id, id, id, id, rfl, fun h => hconst _ _ h, fun imp => imp.elim⟩, fun i => Fin.elim0 i⟩

private theorem base_const_typed_in (v w : Variant)
    (hv : v = .base ∨ v = .loose)
    (b : ConstantExpansion.Bodies Tower.Head)
    (hfix : ∀ c ∈ [`T, `A, `Bag, `Set, `Seq,
        ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
        ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
        ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec],
      b c = .const c)
    {c : DeclName} {ty : Term 0}
    (hc_mem : c ∈ [`T, `A, `Bag, `Set, `Seq,
        ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
        ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
        ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec])
    (h : (rules (prog v).root.entry).constantType c = some ty) :
    FormationSensitive.Typing (rules (prog w).root.entry) .nil (b c) (expand b ty) := by
  have hT : b `T = .const `T := hfix `T (by simp)
  have hA : b `A = .const `A := hfix `A (by simp)
  have hBag : b `Bag = .const `Bag := hfix `Bag (by simp)
  have hSet : b `Set = .const `Set := hfix `Set (by simp)
  have hSeq : b `Seq = .const `Seq := hfix `Seq (by simp)
  have htyB : b (ConstructorNames.collTyName .hashBag) = .const (ConstructorNames.collTyName .hashBag) := hfix _ (by simp)
  have hnilB : b (collNilName .hashBag) = .const (collNilName .hashBag) := hfix _ (by simp)
  have hconsB : b (collConsName .hashBag) = .const (collConsName .hashBag) := hfix _ (by simp)
  have htyS : b (ConstructorNames.collTyName .hashSet) = .const (ConstructorNames.collTyName .hashSet) := hfix _ (by simp)
  have hnilS : b (collNilName .hashSet) = .const (collNilName .hashSet) := hfix _ (by simp)
  have hconsS : b (collConsName .hashSet) = .const (collConsName .hashSet) := hfix _ (by simp)
  have htyV : b (ConstructorNames.collTyName .vec) = .const (ConstructorNames.collTyName .vec) := hfix _ (by simp)
  have hnilV : b (collNilName .vec) = .const (collNilName .vec) := hfix _ (by simp)
  have hconsV : b (collConsName .vec) = .const (collConsName .vec) := hfix _ (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_mem
  rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : (rules (prog v).root.entry).constantType `T = some (.head (.sort Tower.zero)) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hT, expand, tmT] using typing_T w
  · have h0 : (rules (prog v).root.entry).constantType `A = some tmT := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hA, hT, expand, liftClosed, rename, tmT, tmA] using typing_A w
  · have h0 : (rules (prog v).root.entry).constantType `Bag = some (.pi (collTy .hashBag tmT) tmT) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hBag, hT, htyB, expand, liftClosed, rename, tmT, collTy] using typing_Bag w
  · have h0 : (rules (prog v).root.entry).constantType `Set = some (.pi (collTy .hashSet tmT) tmT) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hSet, hT, htyS, expand, liftClosed, rename, tmT, collTy] using typing_Set w
  · have h0 : (rules (prog v).root.entry).constantType `Seq = some (.pi (collTy .vec tmT) tmT) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hSeq, hT, htyV, expand, liftClosed, rename, tmT, collTy] using typing_Seq w
  · have h0 : (rules (prog v).root.entry).constantType (ConstructorNames.collTyName .hashBag) =
        some (.pi (.head (.sort Tower.zero)) (.head (.sort Tower.zero))) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [htyB, expand] using typing_collTyName w .hashBag
  · have h0 : (rules (prog v).root.entry).constantType (collNilName .hashBag) =
        some (.pi (.head (.sort Tower.zero)) (collTy .hashBag (.var 0))) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hnilB, htyB, expand, liftClosed, rename, collTy] using typing_collNilName w .hashBag
  · have h0 : (rules (prog v).root.entry).constantType (collConsName .hashBag) =
        some (.pi (.head (.sort Tower.zero))
          (.pi (.var 0) (.pi (collTy .hashBag (.var 1)) (collTy .hashBag (.var 2))))) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hconsB, htyB, expand, liftClosed, rename, collTy] using typing_collConsName w .hashBag
  · have h0 : (rules (prog v).root.entry).constantType (ConstructorNames.collTyName .hashSet) =
        some (.pi (.head (.sort Tower.zero)) (.head (.sort Tower.zero))) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [htyS, expand] using typing_collTyName w .hashSet
  · have h0 : (rules (prog v).root.entry).constantType (collNilName .hashSet) =
        some (.pi (.head (.sort Tower.zero)) (collTy .hashSet (.var 0))) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hnilS, htyS, expand, liftClosed, rename, collTy] using typing_collNilName w .hashSet
  · have h0 : (rules (prog v).root.entry).constantType (collConsName .hashSet) =
        some (.pi (.head (.sort Tower.zero))
          (.pi (.var 0) (.pi (collTy .hashSet (.var 1)) (collTy .hashSet (.var 2))))) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hconsS, htyS, expand, liftClosed, rename, collTy] using typing_collConsName w .hashSet
  · have h0 : (rules (prog v).root.entry).constantType (ConstructorNames.collTyName .vec) =
        some (.pi (.head (.sort Tower.zero)) (.head (.sort Tower.zero))) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [htyV, expand] using typing_collTyName w .vec
  · have h0 : (rules (prog v).root.entry).constantType (collNilName .vec) =
        some (.pi (.head (.sort Tower.zero)) (collTy .vec (.var 0))) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hnilV, htyV, expand, liftClosed, rename, collTy] using typing_collNilName w .vec
  · have h0 : (rules (prog v).root.entry).constantType (collConsName .vec) =
        some (.pi (.head (.sort Tower.zero))
          (.pi (.var 0) (.pi (collTy .vec (.var 1)) (collTy .vec (.var 2))))) := by
      rcases hv with rfl | rfl <;> kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [hconsV, htyV, expand, liftClosed, rename, collTy] using typing_collConsName w .vec

private theorem ext_const_typed_in {v w : Variant} {b : ConstantExpansion.Bodies Tower.Head}
    (hv_base : ∀ c ∈ [`T, `A, `Bag, `Set, `Seq,
        ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
        ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
        ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec],
      (rules (prog v).root.entry).constantType c = (rules baseProgram.root.entry).constantType c)
    (hfix : ∀ c ∈ [`T, `A, `Bag, `Set, `Seq,
        ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
        ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
        ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec],
      b c = .const c)
    {c : DeclName} {ty : Term 0}
    (hc_mem : c ∈ [`T, `A, `Bag, `Set, `Seq,
        ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
        ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
        ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec])
    (h : (rules (prog v).root.entry).constantType c = some ty) :
    FormationSensitive.Typing (rules (prog w).root.entry) .nil (b c) (expand b ty) :=
  base_const_typed_in .base w (.inl rfl) b hfix hc_mem ((hv_base c hc_mem).symm.trans h)

theorem baseToIdle_typed :
    OpenAction.Typed baseProgram.root.signature idleProgram.root.signature idOpen :=
  flatGrowth_action_typed_of_names fun _ _ h =>
    base_const_typed_in .base .idle (.inl rfl) idOpen.symbols (fun _ _ => rfl)
      (base_profile_names ▸ constantType_mem_names h) h

theorem idleToBase_typed :
    OpenAction.Typed idleProgram.root.signature baseProgram.root.signature retractNewOpen :=
  flatGrowth_action_typed_of_names fun c _ h => by
    have hmem := idle_profile_names ▸ constantType_mem_names h
    by_cases hnew : c = `New
    · subst hnew
      have h0 : (rules idleProgram.root.entry).constantType `New = some tmT := by kernel_reflexivity
      obtain rfl := Option.some.inj (h.symm.trans h0)
      simpa [retractNewOpen, expand, liftClosed, rename, tmT, tmA] using typing_A .base
    · have hc_base : c ∈ [`T, `A, `Bag, `Set, `Seq,
          ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
          ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
          ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        tauto
      refine ext_const_typed_in (v := .idle) (w := .base) (b := retractNewOpen.symbols) ?_ ?_ hc_base h
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          kernel_reflexivity
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide

theorem baseToShared_typed :
    OpenAction.Typed baseProgram.root.signature sharedProgram.root.signature idOpen :=
  flatGrowth_action_typed_of_names fun _ _ h =>
    base_const_typed_in .base .shared (.inl rfl) idOpen.symbols (fun _ _ => rfl)
      (base_profile_names ▸ constantType_mem_names h) h

theorem sharedToBase_typed :
    OpenAction.Typed sharedProgram.root.signature baseProgram.root.signature retractAlsoOpen :=
  flatGrowth_action_typed_of_names fun c _ h => by
    have hmem := shared_profile_names ▸ constantType_mem_names h
    by_cases halso : c = `Also
    · subst halso
      have h0 : (rules sharedProgram.root.entry).constantType `Also =
          some (.pi (collTy .hashBag tmT) tmT) := by kernel_reflexivity
      obtain rfl := Option.some.inj (h.symm.trans h0)
      have hT : retractAlsoOpen.symbols `T = .const `T := by decide
      have htyB : retractAlsoOpen.symbols (ConstructorNames.collTyName .hashBag) =
          .const (ConstructorNames.collTyName .hashBag) := by decide
      simpa [retractAlsoOpen, hT, htyB, expand, liftClosed, rename, tmT, collTy] using typing_Bag .base
    · have hc_base : c ∈ [`T, `A, `Bag, `Set, `Seq,
          ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
          ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
          ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        tauto
      refine ext_const_typed_in (v := .shared) (w := .base) (b := retractAlsoOpen.symbols) ?_ ?_ hc_base h
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          kernel_reflexivity
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide

theorem looseToLooseIdle_typed :
    OpenAction.Typed looseProgram.root.signature looseIdleProgram.root.signature idOpen :=
  flatGrowth_action_typed_of_names fun _ _ h =>
    base_const_typed_in .loose .looseIdle (.inr rfl) idOpen.symbols (fun _ _ => rfl)
      (loose_profile_names ▸ constantType_mem_names h) h

theorem looseIdleToLoose_typed :
    OpenAction.Typed looseIdleProgram.root.signature looseProgram.root.signature retractNewOpen :=
  flatGrowth_action_typed_of_names fun c _ h => by
    have hmem := looseIdle_profile_names ▸ constantType_mem_names h
    by_cases hnew : c = `New
    · subst hnew
      have h0 : (rules looseIdleProgram.root.entry).constantType `New = some tmT := by kernel_reflexivity
      obtain rfl := Option.some.inj (h.symm.trans h0)
      simpa [retractNewOpen, expand, liftClosed, rename, tmT, tmA] using typing_A .loose
    · have hc_base : c ∈ [`T, `A, `Bag, `Set, `Seq,
          ConstructorNames.collTyName .hashBag, collNilName .hashBag, collConsName .hashBag,
          ConstructorNames.collTyName .hashSet, collNilName .hashSet, collConsName .hashSet,
          ConstructorNames.collTyName .vec, collNilName .vec, collConsName .vec] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        tauto
      refine ext_const_typed_in (v := .looseIdle) (w := .loose) (b := retractNewOpen.symbols) ?_ ?_ hc_base h
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          kernel_reflexivity
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide

def baseToIdle : ActionOf baseProgram idleProgram := ⟨idOpen, baseToIdle_typed⟩
def idleToBase : ActionOf idleProgram baseProgram := ⟨retractNewOpen, idleToBase_typed⟩
def baseToShared : ActionOf baseProgram sharedProgram := ⟨idOpen, baseToShared_typed⟩
def sharedToBase : ActionOf sharedProgram baseProgram := ⟨retractAlsoOpen, sharedToBase_typed⟩
def looseToLooseIdle : ActionOf looseProgram looseIdleProgram := ⟨idOpen, looseToLooseIdle_typed⟩
def looseIdleToLoose : ActionOf looseIdleProgram looseProgram := ⟨retractNewOpen, looseIdleToLoose_typed⟩

theorem displayAction_idOpen {v w : Variant} (a : ActionOf (prog v) (prog w))
    (h : a.val = idOpen) : DisplayAction a :=
  ⟨fun k => by rw [h]; exact ⟨rfl, rfl⟩, fun i => Fin.elim0 i⟩

theorem displayAction_retractNew {v w : Variant} (a : ActionOf (prog v) (prog w))
    (h : a.val = retractNewOpen) : DisplayAction a :=
  ⟨fun k => by
    rw [h]; cases k <;>
      simp [retractNewOpen, collNilName, collConsName, ConstructorNames.collTag],
    fun i => Fin.elim0 i⟩

theorem displayAction_retractAlso {v w : Variant} (a : ActionOf (prog v) (prog w))
    (h : a.val = retractAlsoOpen) : DisplayAction a :=
  ⟨fun k => by
    rw [h]; cases k <;>
      simp [retractAlsoOpen, collNilName, collConsName, ConstructorNames.collTag],
    fun i => Fin.elim0 i⟩

private theorem map_scheme_instance {v w : Variant} (a : ActionOf (prog v) (prog w))
    (hmatch : ∀ i : (prog v).root.Index, ∃ j : (prog w).root.Index,
      (prog w).root.atIndex j = (prog v).root.atIndex i ∧
      (∀ {n : Nat} (σ : Assignment ((prog v).root.atIndex i).size n) (Γ : Context n)
        (hs : List (Call [] n)),
        ((prog v).root.atIndex i).premises σ Γ hs = Motion.together [] σ Γ hs) ∧
      expandCtx a.val.symbols ((prog v).root.atIndex i).telescope = ((prog v).root.atIndex i).telescope ∧
      ∀ (m : Nat) (ρ : Assignment ((prog v).root.atIndex i).size m),
        a.val.goal (((prog v).root.atIndex i).conclusion.atSub ρ) =
          ((prog v).root.atIndex i).conclusion.atSub (a.val.arguments ρ))
    {D_A : Query (prog v).root → Prop} {D_B : Query (prog w).root → Prop}
    {q : Query (prog v).root} (ht : Motion.Typed (prog v).root q)
    (hinst : Motion.InstanceAt (prog v).root D_A q) :
    Motion.InstanceAt (prog w).root D_B (a.val.sequent q) := by
  obtain ⟨i, n, Γ, hs, σ, rfl, _, hvalid, _⟩ := hinst
  obtain ⟨j, hj, hprem, hctx_eq, hconc⟩ := hmatch i
  have haux : ∀ (schA schB : Motion.Scheme [])
      (σ' : Assignment schA.size n)
      (hsch : schB = schA)
      (ht' : Motion.Typed (prog v).root (Motion.applyAt schA Γ hs σ').result)
      (hvalid' : Valid (prog v).root.entry (Motion.applyAt schA Γ hs σ').obligations.checks)
      (hprem' : ∀ {m : Nat} (ρ : Assignment schA.size m) (Δ : Context m) (ks : List (Call [] m)),
        schA.premises ρ Δ ks = Motion.together [] ρ Δ ks)
      (hctx' : expandCtx a.val.symbols schA.telescope = schA.telescope)
      (hconc' : ∀ (m : Nat) (ρ : Assignment schA.size m),
        a.val.goal (schA.conclusion.atSub ρ) = schA.conclusion.atSub (a.val.arguments ρ)),
      ∃ τ : Assignment schB.size n,
        a.val.sequent (Motion.applyAt schA Γ hs σ').result =
          (Motion.applyAt schB (expandCtx a.val.symbols Γ) (hs.map a.val.call) τ).result ∧
        Motion.Tasks.Holds (prog w).root.entry D_B
          (Motion.applyAt schB (expandCtx a.val.symbols Γ) (hs.map a.val.call) τ).obligations := by
    intro schA schB σ' hsch ht' hvalid' hprem' hctx' hconc'
    subst hsch
    refine ⟨a.val.arguments σ', ?_, ?_, ?_, ?_⟩
    · exact congrArg
        (fun g => (⟨n, expandCtx a.val.symbols Γ, hs.map a.val.call, g⟩ : Query (prog w).root))
        (hconc' n σ')
    · simp only [Motion.applyAt, hprem', Motion.together, Motion.Tasks.all,
        List.map_nil, List.flatMap_nil]
    · have hsrc := (slots_iff (prog v).root.entry schB.telescope Γ σ').mp
        (fun c hc => hvalid' c (List.mem_append_left _ (List.mem_append_left _ hc)))
      have hmor := a.property.constants.contextMorphism hsrc.2
      rw [hctx'] at hmor
      have hslot_ok : Valid (prog w).root.entry
          (slots schB.telescope (expandCtx a.val.symbols Γ) (a.val.arguments σ')) :=
        (slots_iff (prog w).root.entry schB.telescope (expandCtx a.val.symbols Γ) (a.val.arguments σ')).mpr
          ⟨a.property.constants.context hsrc.1, hmor⟩
      have hres_ok : Valid (prog w).root.entry
          (Motion.applyAt schB (expandCtx a.val.symbols Γ) (hs.map a.val.call) (a.val.arguments σ')).result.requirements := by
        have heq : (Motion.applyAt schB (expandCtx a.val.symbols Γ) (hs.map a.val.call) (a.val.arguments σ')).result =
            a.val.sequent (Motion.applyAt schB Γ hs σ').result :=
          congrArg
            (fun g => (⟨n, expandCtx a.val.symbols Γ, hs.map a.val.call, g⟩ : Query (prog w).root))
            (hconc' n σ').symm
        rw [heq]
        exact a.property.sequent ht'
      intro c hc
      simp only [Motion.applyAt, hprem', Motion.together, Motion.Tasks.all,
        List.map_nil, List.flatMap_nil, List.append_nil, List.mem_append] at hc
      rcases hc with h1 | h2
      · exact hslot_ok c h1
      · exact hres_ok c h2
    · intro q0 hq0
      simp only [Motion.applyAt, hprem', Motion.together, Motion.Tasks.all,
        List.map_nil, List.flatMap_nil] at hq0
      cases hq0
  obtain ⟨τ, hres, hholds⟩ := haux ((prog v).root.atIndex i) ((prog w).root.atIndex j) σ hj ht hvalid hprem hctx_eq hconc
  exact ⟨j, n, expandCtx a.val.symbols Γ, hs.map a.val.call, τ, hres, hholds⟩

private theorem expand_drop_ctx {b : ConstantExpansion.Bodies Tower.Head} (k : CollType)
    (hT : b `T = .const `T) (hTy : b (ConstructorNames.collTyName k) = .const (ConstructorNames.collTyName k)) :
    expandCtx b (dropCtx k) = dropCtx k := by
  simp [dropCtx, tmT, collTy, expandCtx, expand, hT, hTy, liftClosed, rename]

private theorem expand_drop_conc {v w : Variant} {a : ActionOf (prog v) (prog w)}
    (ctor : DeclName) (k : CollType)
    (hT : a.val.symbols `T = .const `T)
    (hc : a.val.symbols ctor = .const ctor)
    (hcons : a.val.symbols (collConsName k) = .const (collConsName k))
    (m : Nat) (ρ : Assignment (dropScheme ctor k).size m) :
    a.val.goal ((dropScheme ctor k).conclusion.atSub ρ) =
      (dropScheme ctor k).conclusion.atSub (a.val.arguments ρ) := by
  simp only [dropScheme, Motion.Goal.atSub, Endpoint.atSub, OpenAction.goal, OpenAction.endpoint,
    subst, tmT, collCons, OpenAction.arguments]
  simp only [expand, hT, hc, hcons, liftClosed, rename]
  rfl

private theorem expand_choose_conc {v w : Variant} {a : ActionOf (prog v) (prog w)}
    (hT : a.val.symbols `T = .const `T)
    (hBag : a.val.symbols `Bag = .const `Bag)
    (hcons : a.val.symbols (collConsName .hashBag) = .const (collConsName .hashBag))
    (m : Nat) (ρ : Assignment chooseScheme.size m) :
    a.val.goal (chooseScheme.conclusion.atSub ρ) =
      chooseScheme.conclusion.atSub (a.val.arguments ρ) := by
  simp only [chooseScheme, Motion.Goal.atSub, Endpoint.atSub, OpenAction.goal, OpenAction.endpoint,
    subst, tmT, tmBag, collCons, OpenAction.arguments]
  simp only [expand, hT, hBag, hcons, liftClosed, rename]
  rfl

theorem baseToIdle_closed_preserves :
    ∀ q : baseProgram.Claim, Motion.observe q.val ≠ .ordinary →
      baseProgram.closed q → idleProgram.closed (baseToIdle.claim q) :=
  plain_closed_preserves (plain .base) (displayAction_idOpen baseToIdle rfl)
    (no_eq_rules .base) (no_positions .base) (no_services .base)
    (fun ht _ hinst => map_scheme_instance baseToIdle (fun i => by
      fin_cases i
      · exact ⟨⟨0, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag rfl rfl,
          expand_drop_conc `Bag .hashBag rfl rfl rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashSet rfl rfl,
          expand_drop_conc `Set .hashSet rfl rfl rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .vec rfl rfl,
          expand_drop_conc `Seq .vec rfl rfl rfl⟩) ht hinst)

theorem baseToIdle_preserves_one : Positive.Preserves baseToIdle (.one idleProgram) :=
  plain_preserves_one (no_judgments .base) (plain .base) (displayAction_idOpen baseToIdle rfl)
    (no_eq_rules .base) (no_positions .base) (no_services .base)
    (fun ht _ hinst => map_scheme_instance baseToIdle (fun i => by
      fin_cases i
      · exact ⟨⟨0, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag rfl rfl,
          expand_drop_conc `Bag .hashBag rfl rfl rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashSet rfl rfl,
          expand_drop_conc `Set .hashSet rfl rfl rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .vec rfl rfl,
          expand_drop_conc `Seq .vec rfl rfl rfl⟩) ht hinst)

theorem idleToBase_closed_preserves :
    ∀ q : idleProgram.Claim, Motion.observe q.val ≠ .ordinary →
      idleProgram.closed q → baseProgram.closed (idleToBase.claim q) :=
  plain_closed_preserves (plain .idle) (displayAction_retractNew idleToBase rfl)
    (no_eq_rules .idle) (no_positions .idle) (no_services .idle)
    (fun ht _ hinst => map_scheme_instance idleToBase (fun i => by
      fin_cases i
      · exact ⟨⟨0, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag (by decide) (by decide),
          expand_drop_conc `Bag .hashBag (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨1, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashSet (by decide) (by decide),
          expand_drop_conc `Set .hashSet (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨2, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .vec (by decide) (by decide),
          expand_drop_conc `Seq .vec (by decide) (by decide) (by decide)⟩) ht hinst)

theorem idleToBase_preserves_one : Positive.Preserves idleToBase (.one baseProgram) :=
  plain_preserves_one (no_judgments .idle) (plain .idle) (displayAction_retractNew idleToBase rfl)
    (no_eq_rules .idle) (no_positions .idle) (no_services .idle)
    (fun ht _ hinst => map_scheme_instance idleToBase (fun i => by
      fin_cases i
      · exact ⟨⟨0, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag (by decide) (by decide),
          expand_drop_conc `Bag .hashBag (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨1, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashSet (by decide) (by decide),
          expand_drop_conc `Set .hashSet (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨2, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .vec (by decide) (by decide),
          expand_drop_conc `Seq .vec (by decide) (by decide) (by decide)⟩) ht hinst)

theorem baseToShared_preserves_one : Positive.Preserves baseToShared (.one sharedProgram) :=
  plain_preserves_one (no_judgments .base) (plain .base) (displayAction_idOpen baseToShared rfl)
    (no_eq_rules .base) (no_positions .base) (no_services .base)
    (fun ht _ hinst => map_scheme_instance baseToShared (fun i => by
      fin_cases i
      · exact ⟨⟨0, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag rfl rfl,
          expand_drop_conc `Bag .hashBag rfl rfl rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashSet rfl rfl,
          expand_drop_conc `Set .hashSet rfl rfl rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .vec rfl rfl,
          expand_drop_conc `Seq .vec rfl rfl rfl⟩) ht hinst)

theorem sharedToBase_closed_preserves :
    ∀ q : sharedProgram.Claim, Motion.observe q.val ≠ .ordinary →
      sharedProgram.closed q → baseProgram.closed (sharedToBase.claim q) :=
  plain_closed_preserves (plain .shared) (displayAction_retractAlso sharedToBase rfl)
    (no_eq_rules .shared) (no_positions .shared) (no_services .shared)
    (fun ht _ hinst => map_scheme_instance sharedToBase (fun i => by
      fin_cases i
      · exact ⟨⟨0, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag (by decide) (by decide),
          expand_drop_conc `Bag .hashBag (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨1, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashSet (by decide) (by decide),
          expand_drop_conc `Set .hashSet (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨2, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .vec (by decide) (by decide),
          expand_drop_conc `Seq .vec (by decide) (by decide) (by decide)⟩) ht hinst)

theorem sharedToBase_preserves_one : Positive.Preserves sharedToBase (.one baseProgram) :=
  plain_preserves_one (no_judgments .shared) (plain .shared) (displayAction_retractAlso sharedToBase rfl)
    (no_eq_rules .shared) (no_positions .shared) (no_services .shared)
    (fun ht _ hinst => map_scheme_instance sharedToBase (fun i => by
      fin_cases i
      · exact ⟨⟨0, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag (by decide) (by decide),
          expand_drop_conc `Bag .hashBag (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨1, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashSet (by decide) (by decide),
          expand_drop_conc `Set .hashSet (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨2, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .vec (by decide) (by decide),
          expand_drop_conc `Seq .vec (by decide) (by decide) (by decide)⟩) ht hinst)

theorem looseToLooseIdle_preserves_one :
    Positive.Preserves looseToLooseIdle (.one looseIdleProgram) :=
  plain_preserves_one (no_judgments .loose) (plain .loose) (displayAction_idOpen looseToLooseIdle rfl)
    (no_eq_rules .loose) (no_positions .loose) (no_services .loose)
    (fun ht _ hinst => map_scheme_instance looseToLooseIdle (fun i => by
      fin_cases i
      · exact ⟨⟨0, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag rfl rfl,
          expand_drop_conc `Bag .hashBag rfl rfl rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashSet rfl rfl,
          expand_drop_conc `Set .hashSet rfl rfl rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .vec rfl rfl,
          expand_drop_conc `Seq .vec rfl rfl rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag rfl rfl,
          expand_choose_conc rfl rfl rfl⟩) ht hinst)

theorem looseIdleToLoose_preserves_one :
    Positive.Preserves looseIdleToLoose (.one looseProgram) :=
  plain_preserves_one (no_judgments .looseIdle) (plain .looseIdle)
    (displayAction_retractNew looseIdleToLoose rfl)
    (no_eq_rules .looseIdle) (no_positions .looseIdle) (no_services .looseIdle)
    (fun ht _ hinst => map_scheme_instance looseIdleToLoose (fun i => by
      fin_cases i
      · exact ⟨⟨0, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag (by decide) (by decide),
          expand_drop_conc `Bag .hashBag (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨1, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashSet (by decide) (by decide),
          expand_drop_conc `Set .hashSet (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨2, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .vec (by decide) (by decide),
          expand_drop_conc `Seq .vec (by decide) (by decide) (by decide)⟩
      · exact ⟨⟨3, by decide⟩, rfl, fun _ _ _ => rfl, expand_drop_ctx .hashBag (by decide) (by decide),
          expand_choose_conc (by decide) (by decide) (by decide)⟩) ht hinst)

/-! #### Constant-table helpers for `Base` -/

theorem base_decl_ne_none_of_not_new {c : DeclName}
    (hc : (rules baseProgram.root.entry).constantType c ≠ none) : c ≠ `New := by
  intro rfl
  have hnone : (rules baseProgram.root.entry).constantType `New = none := by kernel_reflexivity
  exact hc hnone

theorem base_decl_ne_none_of_not_also {c : DeclName}
    (hc : (rules baseProgram.root.entry).constantType c ≠ none) : c ≠ `Also := by
  intro rfl
  have hnone : (rules baseProgram.root.entry).constantType `Also = none := by kernel_reflexivity
  exact hc hnone

theorem base_coll_declared (k : CollType) :
    (rules baseProgram.root.entry).constantType (collNilName k) ≠ none ∧
    (rules baseProgram.root.entry).constantType (collConsName k) ≠ none := by
  cases k with
  | hashBag =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hs : ((rules baseProgram.root.entry).constantType (collNilName .hashBag)).isSome = true := by kernel_reflexivity
      simp [h] at hs
    · have hs : ((rules baseProgram.root.entry).constantType (collConsName .hashBag)).isSome = true := by kernel_reflexivity
      simp [h] at hs
  | hashSet =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hs : ((rules baseProgram.root.entry).constantType (collNilName .hashSet)).isSome = true := by kernel_reflexivity
      simp [h] at hs
    · have hs : ((rules baseProgram.root.entry).constantType (collConsName .hashSet)).isSome = true := by kernel_reflexivity
      simp [h] at hs
  | vec =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hs : ((rules baseProgram.root.entry).constantType (collNilName .vec)).isSome = true := by kernel_reflexivity
      simp [h] at hs
    · have hs : ((rules baseProgram.root.entry).constantType (collConsName .vec)).isSome = true := by kernel_reflexivity
      simp [h] at hs

theorem base_T_declared : (rules baseProgram.root.entry).constantType `T ≠ none := by
  intro h
  have hsome : ((rules baseProgram.root.entry).constantType `T).isSome = true := by kernel_reflexivity
  simp [h] at hsome

theorem loose_new_undeclared : (rules looseProgram.root.entry).constantType `New = none := by
  kernel_reflexivity

theorem loose_coll_declared (k : CollType) :
    (rules looseProgram.root.entry).constantType (collNilName k) ≠ none ∧
    (rules looseProgram.root.entry).constantType (collConsName k) ≠ none := by
  cases k with
  | hashBag =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hs : ((rules looseProgram.root.entry).constantType (collNilName .hashBag)).isSome = true := by kernel_reflexivity
      simp [h] at hs
    · have hs : ((rules looseProgram.root.entry).constantType (collConsName .hashBag)).isSome = true := by kernel_reflexivity
      simp [h] at hs
  | hashSet =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hs : ((rules looseProgram.root.entry).constantType (collNilName .hashSet)).isSome = true := by kernel_reflexivity
      simp [h] at hs
    · have hs : ((rules looseProgram.root.entry).constantType (collConsName .hashSet)).isSome = true := by kernel_reflexivity
      simp [h] at hs
  | vec =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hs : ((rules looseProgram.root.entry).constantType (collNilName .vec)).isSome = true := by kernel_reflexivity
      simp [h] at hs
    · have hs : ((rules looseProgram.root.entry).constantType (collConsName .vec)).isSome = true := by kernel_reflexivity
      simp [h] at hs

theorem retract_left_inv_state {v w : Variant} {a : ActionOf (prog v) (prog w)}
    {r : ActionOf (prog w) (prog v)}
    (ha : a.val = idOpen)
    (hr_fix : ∀ c, (rules (prog v).root.entry).constantType c ≠ none → r.val.symbols c = .const c)
    (x : (prog v).State) : r.state (a.state x) = x := by
  have hfm := formed_iff.mp x.property
  have hty_ty : ∃ u0, FormationSensitive.Typing (rules (prog v).root.entry) x.val.context
      x.val.endpoint.type (.head u0) := by
    cases hfm.2.1 with
    | snoc _ hty _ => exact ⟨_, hty⟩
  have hctx_fix : ∀ {m : Nat} (Γ : Context m),
      FormationSensitive.ContextFormation (rules (prog v).root.entry) Γ →
      expandCtx r.val.symbols Γ = Γ := by
    intro m Γ hcf
    induction hcf with
    | nil => rfl
    | snoc _ hty _ ih =>
      simp only [expandCtx, ih]
      exact congrArg (Ctx.snoc _) (freshFree_expand_eq hr_fix (freshFree_of_typing hty))
  rcases x with ⟨⟨n, Γ, hs, ⟨ty, val⟩⟩, hx⟩
  have hhs : hs = [] := by cases hs with | nil => rfl | cons c _ => exact Fin.elim0 c.index
  subst hhs
  apply Subtype.ext
  change r.val.point (a.val.point ⟨n, Γ, [], ⟨ty, val⟩⟩) = ⟨n, Γ, [], ⟨ty, val⟩⟩
  rw [ha]
  simp only [idOpen, OpenAction.point, OpenAction.identity, OpenAction.endpoint,
    OpenAction.identity_ctx, ConstantExpansion.expand_identity, List.map_nil]
  rw [hctx_fix Γ hfm.2.2.context,
    freshFree_expand_eq hr_fix (freshFree_of_typing hty_ty.choose_spec),
    freshFree_expand_eq hr_fix (freshFree_of_typing hfm.2.2.typing)]

private theorem drop_rhs_fresh {v : Variant} (hv : (prog v).root.sites =
      [dropScheme `Bag .hashBag, dropScheme `Set .hashSet, dropScheme `Seq .vec])
    {q : Query (prog v).root} {u w : Motion.Point (prog v).root.judgments}
    (hobs : Motion.observe q = .step u w)
    {D : Query (prog v).root → Prop} (hinst : Motion.InstanceAt (prog v).root D q)
    (hu : AllFreshReachable (fun c => (rules baseProgram.root.entry).constantType c = none) u.endpoint.value) :
    AllFreshReachable (fun c => (rules baseProgram.root.entry).constantType c = none) w.endpoint.type ∧
    AllFreshReachable (fun c => (rules baseProgram.root.entry).constantType c = none) w.endpoint.value := by
  let bad : DeclName → Prop := fun c => (rules baseProgram.root.entry).constantType c = none
  have hstep_drop : ∀ (ctor : DeclName) (k : CollType) {n : Nat} (Γ : Context n) (hs : List (Call [] n))
      (σ : Assignment 2 n),
      collOf? collNilName ctor = none →
      Motion.observe (Motion.applyAt (dropScheme ctor k) Γ hs σ).result = .step u w →
      AllFreshReachable bad w.endpoint.type ∧ AllFreshReachable bad w.endpoint.value := by
    intro ctor k n Γ hs σ hnc hobs'
    simp only [Motion.applyAt, dropScheme, Motion.Goal.atSub, Endpoint.atSub,
      subst, tmT, collCons, Motion.observe] at hobs'
    obtain ⟨rfl, rfl⟩ := PathPremises.Shape.step.inj hobs'
    dsimp only at hu ⊢
    obtain ⟨hctor_ok, hcons_ok⟩ := allFreshReachable_app_const hnc hu
    obtain ⟨_, _, hxs_ok⟩ := allFreshReachable_collCons
      (fun l => (base_coll_declared l).1) (fun l => (base_coll_declared l).2) hcons_ok
    exact ⟨allFreshReachable_const_intro base_T_declared,
      allFreshReachable_app (allFreshReachable_const_intro hctor_ok) hxs_ok⟩
  obtain ⟨i, n, Γ, hs, σ, rfl, _⟩ := hinst
  cases v with
  | base | idle | shared =>
    fin_cases i
    · exact hstep_drop `Bag .hashBag Γ hs σ (by decide) hobs
    · exact hstep_drop `Set .hashSet Γ hs σ (by decide) hobs
    · exact hstep_drop `Seq .vec Γ hs σ (by decide) hobs
  | loose | looseIdle =>
    have hlen := congrArg List.length hv
    simp [prog, theory, schemes] at hlen

/-! #### Concrete states in `FlatGrowth` -/

theorem bagEmpty_formed (v : Variant) :
    AtPoint (prog v).root ⟨0, .nil, [], ⟨tmT, tmBag (collNil .hashBag tmT)⟩⟩ :=
  formed_iff.mpr ⟨nofun, .snoc .nil (typing_T v) (LevelTower.IsUniverse.sort _), .nil,
    .appElim (typing_Bag v) (typing_collNil_T v .hashBag)⟩

theorem bagA_formed (v : Variant) :
    AtPoint (prog v).root ⟨0, .nil, [], ⟨tmT, tmBag (collLit .hashBag tmT [tmA])⟩⟩ :=
  formed_iff.mpr ⟨nofun, .snoc .nil (typing_T v) (LevelTower.IsUniverse.sort _), .nil,
    .appElim (typing_Bag v)
      (typing_collCons_T v .hashBag (typing_A v) (typing_collNil_T v .hashBag))⟩

theorem bagNew_formed_looseIdle :
    AtPoint looseIdleProgram.root ⟨0, .nil, [], ⟨tmT, tmBag (collLit .hashBag tmT [tmNew])⟩⟩ :=
  formed_iff.mpr ⟨nofun, .snoc .nil (typing_T .looseIdle) (LevelTower.IsUniverse.sort _), .nil,
    .appElim (typing_Bag .looseIdle)
      (typing_collCons_T .looseIdle .hashBag typing_New_looseIdle (typing_collNil_T .looseIdle .hashBag))⟩

def bagEmptyState (v : Variant) : (prog v).State := ⟨_, bagEmpty_formed v⟩
def bagAState (v : Variant) : (prog v).State := ⟨_, bagA_formed v⟩
def bagNewStateLooseIdle : looseIdleProgram.State := ⟨_, bagNew_formed_looseIdle⟩

/-- Typing helper for closed vacuous β-redexes `(λ_ : T. t) u` in value and type positions. -/
private theorem typing_vacuous_beta_value {e : Entry} {t u : Term 0}
    (hT_ty : FormationSensitive.Typing (rules e) .nil tmT (.head (.sort Tower.zero)))
    (ht : FormationSensitive.Typing (rules e) .nil t tmT)
    (hu : FormationSensitive.Typing (rules e) .nil u tmT) :
    FormationSensitive.Typing (rules e) .nil (.app (.lam (rename wk t)) u) tmT := by
  have hT_wk : FormationSensitive.Typing (rules e) (.snoc .nil tmT) (rename wk tmT)
      (.head (.sort Tower.zero)) := hT_ty.weaken
  have ht_wk : FormationSensitive.Typing (rules e) (.snoc .nil tmT) (rename wk t) (rename wk tmT) :=
    ht.weaken
  have hpi : FormationSensitive.Typing (rules e) .nil (.pi tmT (rename wk tmT))
      (.head (.sort (.max Tower.zero Tower.zero))) :=
    .piForm hT_ty (LevelTower.IsUniverse.sort _) hT_wk (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  have hlam : FormationSensitive.Typing (rules e) .nil (.lam (rename wk t)) (.pi tmT (rename wk tmT)) :=
    .lamIntro hpi (LevelTower.IsUniverse.sort _) ht_wk
  have happ := FormationSensitive.Typing.appElim hlam hu
  rwa [inst0_rename_wk] at happ

private theorem typing_vacuous_beta_type {e : Entry} {u : Term 0}
    (hT_ty : FormationSensitive.Typing (rules e) .nil tmT (.head (.sort Tower.zero)))
    (hu : FormationSensitive.Typing (rules e) .nil u tmT) :
    FormationSensitive.Typing (rules e) .nil (.app (.lam (rename wk tmT)) u)
      (.head (.sort Tower.zero)) := by
  have hS0_ty : FormationSensitive.Typing (rules e) (.snoc .nil tmT)
      (.head (.sort Tower.zero)) (.head (.sort (.succ Tower.zero))) :=
    .headType (LevelTower.HeadTyping.sort _)
  have hT_wk : FormationSensitive.Typing (rules e) (.snoc .nil tmT) (rename wk tmT)
      (.head (.sort Tower.zero)) := hT_ty.weaken
  have hpi : FormationSensitive.Typing (rules e) .nil (.pi tmT (.head (.sort Tower.zero)))
      (.head (.sort (.max Tower.zero (.succ Tower.zero)))) :=
    .piForm hT_ty (LevelTower.IsUniverse.sort _) hS0_ty (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  have hlam : FormationSensitive.Typing (rules e) .nil (.lam (rename wk tmT))
      (.pi tmT (.head (.sort Tower.zero))) :=
    .lamIntro hpi (LevelTower.IsUniverse.sort _) hT_wk
  exact FormationSensitive.Typing.appElim hlam hu

/-! #### Control 1: `BaseToIdle` (conservative signature growth + vacuous β-redex + type-redex obstruction) -/

theorem baseToIdle_closedConservative :
    ClosedConservativeExtension baseToIdle (DisplayDecodes baseToIdle) (fun _ => True) := by
  refine conservativeExtension_of_plain_retraction (r := idleToBase)
    (fun _ => rfl) (no_judgments .base) (no_judgments .idle) (plain .idle)
    (no_eq_rules .idle) (no_positions .idle) (no_services .idle)
    (fun c hc => by simp [idleToBase, retractNewOpen, base_decl_ne_none_of_not_new hc])
    (displayAction_retractNew idleToBase rfl).fixed
    ?_ ?_
  · intro q ht u v hobs hinst _ _
    have hclosed_idle : idleProgram.closed ⟨q, ht⟩ := by
      refine Program.closed_by_rule ?_
      change Motion.Advance idleProgram.root _ q
      unfold Motion.Advance
      rw [hobs]
      exact ⟨u, v, .refl _, ⟨q, Motion.observed_step.mpr hobs,
        Motion.instance_mono idleProgram.root (fun _ h => h.1) hinst⟩, .refl _⟩
    have hclosed_base : baseProgram.closed (idleToBase.claim ⟨q, ht⟩) :=
      idleToBase_closed_preserves ⟨q, ht⟩ (by rw [hobs]; intro h; cases h) hclosed_idle
    exact ⟨idleToBase.claim ⟨q, ht⟩,
      (baseProgram.view_step _ _ _).mpr (by rw [ActionOf.shape, hobs]; rfl), hclosed_base⟩
  · intro q _ u v hobs hinst _ hx
    exact drop_rhs_fresh (v := .idle) rfl hobs hinst
      (allFreshReachable_of_displayDecodes (fun _ => rfl) (plain .idle) hx).2

theorem baseToIdle_equiv_reflects {x z : baseProgram.State}
    (heq : idleProgram.sourceGraph.Equiv (baseToIdle.state x) (baseToIdle.state z)) :
    baseProgram.sourceGraph.Equiv x z :=
  retraction_equiv_reflects idleToBase_preserves_one
    (fun s => by
      rw [retract_left_inv_state (v := .base) (w := .idle) rfl
        (fun c hc => by simp [idleToBase, retractNewOpen, base_decl_ne_none_of_not_new hc])]
      exact .refl s)
    heq

theorem baseToIdle_display_coversOutgoingAt (x : baseProgram.State) :
    CoversOutgoingAt (displayGraph baseProgram) (displayGraph idleProgram) baseToIdle.state x :=
  closedConservative_display_coversOutgoingAt baseToIdle_closedConservative x

theorem baseToIdle_display_transport_point_iff
    (φ : PointFormula (displayGraph baseProgram)) (x : baseProgram.State) :
    satPoint (displayGraph baseProgram) φ x ↔
      satPoint (displayGraph idleProgram) (φ.map baseToIdle.state) (baseToIdle.state x) :=
  closedConservative_display_transport_point_iff baseToIdle_closedConservative
    (displayDecodesReflects_of_plain_inclusion (fun _ => rfl) (no_judgments .base) (plain .idle))
    baseToIdle_preserves_one (displayAction_idOpen baseToIdle rfl) (plain .base) φ x

/-- Explicit vacuous value β-redex witness: `((λ_ : T. Bag()) New)` contains the fresh
symbol `New` literally, yet is `PointRelated`, `idleProgram.sourceGraph.Equiv`, and
`DisplayDecodes` to `Bag()`. -/
theorem baseToIdle_vacuous_beta_witness :
    ∃ (y' : idleProgram.State),
      y'.val = ⟨0, .nil, [], ⟨tmT, .app (.lam (rename wk (tmBag (collNil .hashBag tmT)))) tmNew⟩⟩ ∧
      PointRelated idleProgram (baseToIdle.state (bagEmptyState .base)) y' ∧
      idleProgram.sourceGraph.Equiv (baseToIdle.state (bagEmptyState .base)) y' ∧
      DisplayDecodes baseToIdle y' (bagEmptyState .base) := by
  have hbag_ty := (formed_iff.mp (bagEmpty_formed .idle)).2.2.typing
  have hredex_ty := typing_vacuous_beta_value (typing_T .idle) hbag_ty typing_New_idle
  have hy'_pt : AtPoint idleProgram.root
      ⟨0, .nil, [], ⟨tmT, .app (.lam (rename wk (tmBag (collNil .hashBag tmT)))) tmNew⟩⟩ :=
    formed_iff.mpr ⟨nofun, .snoc .nil (typing_T .idle) (LevelTower.IsUniverse.sort _), .nil, hredex_ty⟩
  have hbeta := pointRelated_beta_vacuous (P := idleProgram) (bagEmpty_formed .idle) hy'_pt
  have hst_eq : baseToIdle.state (bagEmptyState .base) = bagEmptyState .idle :=
    Subtype.ext (by
      change idOpen.point ⟨0, .nil, [], ⟨tmT, tmBag (collNil .hashBag tmT)⟩⟩ = _
      simp only [idOpen, OpenAction.point, OpenAction.identity, OpenAction.endpoint,
        OpenAction.identity_ctx, ConstantExpansion.expand_identity, List.map_nil]
      rfl)
  refine ⟨⟨_, hy'_pt⟩, rfl, hst_eq ▸ hbeta.1, hst_eq ▸ hbeta.2,
    pointRelated_to_displayPointRelated (hst_eq ▸ hbeta.1)⟩

/-- Concrete raw edge `Bag({A}) ~> Bag()` in any `FlatGrowth` variant. -/
theorem flatGrowth_edge_bagA_bagEmpty (v : Variant) :
    PathPremises.Edge (prog v).view (prog v).closed (bagAState v) (bagEmptyState v) := by
  let q : Query (prog v).root :=
    ⟨0, .nil, [], .step ⟨tmT, tmBag (collLit .hashBag tmT [tmA])⟩ ⟨tmT, tmBag (collNil .hashBag tmT)⟩⟩
  have ht : Motion.Typed (prog v).root q :=
    (Motion.step_points (prog v).root rfl).mpr ⟨bagA_formed v, bagEmpty_formed v⟩
  let σ : Assignment 2 0 := Fin.cases (collNil .hashBag tmT) (Fin.cases tmA Fin.elim0)
  have hmor : FormationSensitive.CtxMor (rules (prog v).root.entry) (dropCtx .hashBag) .nil σ := by
    intro i
    fin_cases i
    · change FormationSensitive.Typing (rules (prog v).root.entry) .nil
        (collNil .hashBag tmT) (subst σ (rename wk (collTy .hashBag tmT)))
      exact typing_collNil_T v .hashBag
    · change FormationSensitive.Typing (rules (prog v).root.entry) .nil
        tmA (subst σ (rename wk (rename wk tmT)))
      exact typing_A v
  have hvalid : Valid (prog v).root.entry
      (Motion.applyAt (dropScheme `Bag .hashBag) .nil [] σ).obligations.checks := by
    intro c hc
    simp only [Motion.applyAt, dropScheme, Motion.together, Motion.Tasks.all,
      List.map_nil, List.flatMap_nil, List.append_nil, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact (slots_iff _ _ _ _).mpr ⟨.nil, hmor⟩ c h1
    · exact ht c h2
  have hinst : Motion.InstanceAt (prog v).root (fun r => ∃ ht', (prog v).closed ⟨r, ht'⟩) q := by
    cases v <;>
      exact ⟨⟨0, by decide⟩, 0, .nil, [], σ, rfl, rfl, hvalid, fun _ h => by cases h⟩
  have hcl : (prog v).closed ⟨q, ht⟩ := by
    refine Program.closed_by_rule ?_
    change Motion.Advance (prog v).root _ q
    unfold Motion.Advance
    exact ⟨_, _, .refl _, ⟨q, Motion.observed_step.mpr rfl, hinst⟩, .refl _⟩
  exact ⟨⟨q, ht⟩, ((prog v).view_step _ _ _).mpr rfl, hcl⟩

/-- Concrete step `Bag({A}) ~> Bag()` in any `FlatGrowth` variant. -/
theorem flatGrowth_step_bagA_bagEmpty (v : Variant) :
    (prog v).sourceGraph.Step (bagAState v) (bagEmptyState v) :=
  ⟨bagAState v, bagEmptyState v, .refl _, flatGrowth_edge_bagA_bagEmpty v, .refl _⟩

/-- Type-redex obstruction on raw `Program.sourceGraph`:
even for the pure idle extension `Base → Idle`, literal `CoversOutgoingAt` on raw
`sourceGraph` FAILS at the live state `Bag({A})`, witnessed by the display-convertible
target `⟨(λ_ : T. T) New, Bag()⟩` whose endpoint type contains `New`. -/
theorem baseToIdle_raw_sourceGraph_type_redex_obstruction :
    ¬ CoversOutgoingAt baseProgram.sourceGraph idleProgram.sourceGraph
        baseToIdle.state (bagAState .base) := by
  let ty' : Term 0 := .app (.lam (rename wk tmT)) tmNew
  have hty'_ty : FormationSensitive.Typing (rules idleProgram.root.entry) .nil
      ty' (.head (.sort Tower.zero)) :=
    typing_vacuous_beta_type (typing_T .idle) typing_New_idle
  have hbeta_ty : Conv Tower.rules.headEq ty' tmT Tower.rules.computation := by
    have hstep := StepCore.betaPi (n := 0) (root := Tower.rules.computation) (headEq := Tower.rules.headEq)
      (rename wk tmT) tmNew
    rw [inst0_rename_wk] at hstep
    exact .rel _ _ hstep
  have hbag_ty' : FormationSensitive.Typing (rules idleProgram.root.entry) .nil
      (tmBag (collNil .hashBag tmT)) ty' :=
    .conv (formed_iff.mp (bagEmpty_formed .idle)).2.2.typing hty'_ty (LevelTower.IsUniverse.sort _) (.symm _ _ hbeta_ty)
  have hy'_pt : AtPoint idleProgram.root ⟨0, .nil, [], ⟨ty', tmBag (collNil .hashBag tmT)⟩⟩ :=
    formed_iff.mpr ⟨nofun, .snoc .nil hty'_ty (LevelTower.IsUniverse.sort _), .nil, hbag_ty'⟩
  let y' : idleProgram.State := ⟨_, hy'_pt⟩
  have hstep_y' : idleProgram.sourceGraph.Step (baseToIdle.state (bagAState .base)) y' := by
    have hst_eq : baseToIdle.state (bagAState .base) = bagAState .idle :=
      Subtype.ext (by
        change idOpen.point ⟨0, .nil, [], ⟨tmT, tmBag (collLit .hashBag tmT [tmA])⟩⟩ = _
        simp only [idOpen, OpenAction.point, OpenAction.identity, OpenAction.endpoint,
          OpenAction.identity_ctx, ConstantExpansion.expand_identity, List.map_nil]
        rfl)
    rw [hst_eq]
    have hedge_y' : PathPremises.Edge idleProgram.view idleProgram.closed (bagAState .idle) y' :=
      Program.Alternatives.action (P := idleProgram)
        (b := ⟨tmT, tmBag (collNil .hashBag tmT)⟩) (hb := bagEmpty_formed .idle)
        (fun _ => Iff.rfl)
        (Program.Alternatives.refl _) ⟨.symm (.computation hbeta_ty), .same _⟩
        (flatGrowth_edge_bagA_bagEmpty .idle)
    exact ⟨bagAState .idle, y', .refl _, hedge_y', .refl _⟩
  intro hcov
  obtain ⟨y, _, heq⟩ := hcov y' hstep_y'
  have hty_eq := (idleProgram.same_sort heq).2.2.2
  have hty_base : (baseToIdle.state y).val.endpoint.type = y.val.endpoint.type := by
    change expand idOpen.symbols y.val.endpoint.type = y.val.endpoint.type
    exact ConstantExpansion.expand_identity _
  have hfm_y := formed_iff.mp y.property
  have hty_fresh : FreshFree (fun c => (rules baseProgram.root.entry).constantType c = none)
      y.val.endpoint.type := by
    cases hfm_y.2.1 with
    | snoc _ hty _ => exact freshFree_of_typing hty
  have hd_eq : y.val.depth = 0 := (idleProgram.same_sort heq).1
  rcases y with ⟨⟨ny, Γy, hsy, ⟨tyy, valy⟩⟩, hy⟩
  dsimp only at hd_eq hty_base hty_eq hty_fresh
  subst hd_eq
  rw [hty_base] at hty_eq
  have hty_lit : tyy = ty' := eq_of_heq hty_eq
  subst hty_lit
  have hnew_mem : `New ∈ ConstantExpansion.constantNames ty' := by
    simp [ty', tmT, tmNew, rename, ConstantExpansion.constantNames]
  have hnew_none : (rules baseProgram.root.entry).constantType `New = none := by kernel_reflexivity
  exact hty_fresh `New hnew_mem hnew_none

/-- Even inside `Base.sourceGraph` alone, `box(is(Bag()))` fails at `Bag({A})` because
raw `sourceGraph` separates `⟨(λ_ : T. T) A, Bag()⟩` from `⟨T, Bag()⟩` via `same_sort`. -/
theorem base_raw_sourceGraph_box_fails :
    ¬ satPoint baseProgram.sourceGraph (.box (.is (bagEmptyState .base))) (bagAState .base) := by
  let tyA : Term 0 := .app (.lam (rename wk tmT)) tmA
  have htyA_ty : FormationSensitive.Typing (rules baseProgram.root.entry) .nil
      tyA (.head (.sort Tower.zero)) :=
    typing_vacuous_beta_type (typing_T .base) (typing_A .base)
  have hbeta_ty : Conv Tower.rules.headEq tyA tmT Tower.rules.computation := by
    have hstep := StepCore.betaPi (n := 0) (root := Tower.rules.computation) (headEq := Tower.rules.headEq)
      (rename wk tmT) tmA
    rw [inst0_rename_wk] at hstep
    exact .rel _ _ hstep
  have hbag_tyA : FormationSensitive.Typing (rules baseProgram.root.entry) .nil
      (tmBag (collNil .hashBag tmT)) tyA :=
    .conv (formed_iff.mp (bagEmpty_formed .base)).2.2.typing htyA_ty (LevelTower.IsUniverse.sort _) (.symm _ _ hbeta_ty)
  have hyA_pt : AtPoint baseProgram.root ⟨0, .nil, [], ⟨tyA, tmBag (collNil .hashBag tmT)⟩⟩ :=
    formed_iff.mpr ⟨nofun, .snoc .nil htyA_ty (LevelTower.IsUniverse.sort _), .nil, hbag_tyA⟩
  let yA : baseProgram.State := ⟨_, hyA_pt⟩
  have hstep : baseProgram.sourceGraph.Step (bagAState .base) yA :=
    ⟨bagAState .base, yA, .refl _,
      Program.Alternatives.action (P := baseProgram)
        (b := ⟨tmT, tmBag (collNil .hashBag tmT)⟩) (hb := bagEmpty_formed .base)
        (fun _ => Iff.rfl)
        (Program.Alternatives.refl _) ⟨.symm (.computation hbeta_ty), .same _⟩
        (flatGrowth_edge_bagA_bagEmpty .base),
      .refl _⟩
  intro hbox
  have heq : baseProgram.sourceGraph.Equiv yA (bagEmptyState .base) := hbox yA hstep
  have hty_eq : tyA = tmT := eq_of_heq (baseProgram.same_sort heq).2.2.2
  dsimp only [tyA, tmT] at hty_eq
  cases hty_eq

/-- `Bag()` is a dead state in `Base` (on both `displayGraph` and `sourceGraph`). -/
theorem base_bagEmpty_dead_display (y : baseProgram.State) :
    ¬ (displayGraph baseProgram).Step (bagEmptyState .base) y := by
  intro hstep
  obtain ⟨q0, l, r, hobs0, hinst0, hdpL, _⟩ :=
    displayStep_witness_of_no_eq_rules baseProgram (no_eq_rules .base) (no_positions .base)
      (no_services .base) hstep
  obtain ⟨i, m, Δ, ks, σ, hq0_eq, _⟩ := hinst0
  obtain ⟨n, Γ, hs, hs', ea, eb, h1, h2, _, _, hval_rel⟩ := hdpL
  have h1' : (⟨0, .nil, [], ⟨tmT, tmBag (collNil .hashBag tmT)⟩⟩ : Motion.Point []) =
      ⟨n, Γ, hs, ea⟩ := h1
  cases h1'
  have hstep_drop : ∀ (ctor : DeclName) (k : CollType) (σ' : Assignment 2 m),
      collOf? collNilName ctor = none →
      Motion.observe (Motion.applyAt (dropScheme ctor k) Δ ks σ').result = .step l.val r.val →
      False := by
    intro ctor k σ' hnc hobs'
    simp only [Motion.applyAt, dropScheme, Motion.Goal.atSub, Endpoint.atSub,
      subst, tmT, collCons, Motion.observe] at hobs'
    obtain ⟨hl_eq', _⟩ := PathPremises.Shape.step.inj hobs'
    have hl_eq : l.val = ⟨m, Δ, ks, ⟨tmT, .app (.const ctor) (collCons k tmT (σ' 1) (σ' 0))⟩⟩ :=
      hl_eq'.symm
    have h2' := hl_eq.symm.trans h2
    cases h2'
    obtain ⟨hctor, w, hw1, hw2⟩ :=
      related_app_const_head_eq (plain .base) (by decide) hnc hval_rel
    have hw1_eq : w = collNil .hashBag tmT := by
      have hfix : ∀ {x y : Term 0}, ReflTransGen StepMod x y → x = collNil .hashBag tmT → y = collNil .hashBag tmT := by
        intro x y hr hx; induction hr with
        | refl => exact hx
        | tail _ hs ih => subst ih; exact stepMod_normal_collNil_const .hashBag `T _ hs
      exact hfix hw1 rfl
    subst hw1_eq
    exact not_stepModStar_collCons_collNil hw2
  rw [hq0_eq] at hobs0
  fin_cases i
  · exact hstep_drop `Bag .hashBag σ (by decide) hobs0
  · exact hstep_drop `Set .hashSet σ (by decide) hobs0
  · exact hstep_drop `Seq .vec σ (by decide) hobs0

theorem base_bagEmpty_dead (y : baseProgram.State) :
    ¬ baseProgram.sourceGraph.Step (bagEmptyState .base) y :=
  fun h => base_bagEmpty_dead_display y (sourceStep_to_displayStep h)

/-- At the dead state `Bag()`, literal `CoversOutgoingAt` holds on raw `Program.sourceGraph`
and transports `box(bot)` bidirectionally. -/
theorem baseToIdle_coversOutgoingAt_bagEmpty :
    CoversOutgoingAt baseProgram.sourceGraph idleProgram.sourceGraph
      baseToIdle.state (bagEmptyState .base) :=
  closedConservative_coversOutgoingAt_of_dead baseToIdle_closedConservative base_bagEmpty_dead

theorem baseToIdle_raw_box_bot_bagEmpty_iff :
    satPoint baseProgram.sourceGraph (.box .bot) (bagEmptyState .base) ↔
      satPoint idleProgram.sourceGraph (.box .bot) (baseToIdle.state (bagEmptyState .base)) := by
  constructor
  · intro _ y' hstep
    obtain ⟨y, hy, _⟩ := baseToIdle_coversOutgoingAt_bagEmpty y' hstep
    exact base_bagEmpty_dead y hy
  · intro _ y hstep
    exact base_bagEmpty_dead y hstep

/-- Concrete modal question on `displayGraph` matching `FlatGrowth.module`:
`box(is(point(Bag())))` holds at `Bag({A})` in `Base` and transports to `Idle`. -/
theorem base_display_bagA_box_bagEmpty :
    satPoint (displayGraph baseProgram) (.box (.is (bagEmptyState .base))) (bagAState .base) := by
  intro y hstep
  obtain ⟨q0, l, r, hobs0, hinst0, hdpL, hdpR⟩ :=
    displayStep_witness_of_no_eq_rules baseProgram (no_eq_rules .base) (no_positions .base)
      (no_services .base) hstep
  obtain ⟨i, m, Δ, ks, σ, hq0_eq, _⟩ := hinst0
  obtain ⟨n, Γ, hs, hs', ea, eb, h1, h2, _, _, hval_rel⟩ := hdpL
  have h1' : (⟨0, .nil, [], ⟨tmT, tmBag (collLit .hashBag tmT [tmA])⟩⟩ : Motion.Point []) =
      ⟨n, Γ, hs, ea⟩ := h1
  cases h1'
  have hstep_drop : ∀ (ctor : DeclName) (k : CollType) (σ' : Assignment 2 m),
      collOf? collNilName ctor = none →
      (ctor = `Bag → k = .hashBag) →
      Motion.observe (Motion.applyAt (dropScheme ctor k) Δ ks σ').result = .step l.val r.val →
      (displayGraph baseProgram).Equiv y (bagEmptyState .base) := by
    intro ctor k σ' hnc hk_of hobs'
    simp only [Motion.applyAt, dropScheme, Motion.Goal.atSub, Endpoint.atSub,
      subst, tmT, collCons, Motion.observe] at hobs'
    obtain ⟨hl_eq', hr_eq'⟩ := PathPremises.Shape.step.inj hobs'
    have hl_eq : l.val = ⟨m, Δ, ks, ⟨tmT, .app (.const ctor) (collCons k tmT (σ' 1) (σ' 0))⟩⟩ :=
      hl_eq'.symm
    have hr_eq : r.val = ⟨m, Δ, ks, ⟨tmT, .app (.const ctor) (σ' 0)⟩⟩ :=
      hr_eq'.symm
    have h2' := hl_eq.symm.trans h2
    cases h2'
    obtain ⟨hctor, w, hw1, hw2⟩ :=
      related_app_const_head_eq (plain .base) (by decide) hnc hval_rel
    cases hctor
    have hk_bag : k = .hashBag := hk_of rfl
    subst hk_bag
    have hw1_eq : w = collLit .hashBag tmT [tmA] := by
      have hfix : ∀ {x z : Term 0}, ReflTransGen StepMod x z →
          x = collLit .hashBag tmT [tmA] → z = collLit .hashBag tmT [tmA] := by
        intro x z hr hx; induction hr with
        | refl => exact hx
        | tail _ hs ih => subst ih; exact stepMod_normal_bag_singleton_const `T `A _ hs
      exact hfix hw1 rfl
    subst hw1_eq
    have hxs_red : ReflTransGen StepMod (σ' 0) (collNil .hashBag tmT) :=
      stepModStar_bag_singleton_tail hw2
    have hxs_rel : Related baseProgram.root (σ' 0) (collNil .hashBag tmT) :=
      related_of_stepModStar_normal (stepMod_normal_collNil_const .hashBag `T) hxs_red
    have hr_dp : DisplayPointRelated baseProgram r (bagEmptyState .base) := by
      have hhs'_nil : hs' = [] := by cases hs' with | nil => rfl | cons c _ => exact Fin.elim0 c.index
      subst hhs'_nil
      exact ⟨0, .nil, [], [], ⟨tmT, tmBag (σ' 0)⟩, ⟨tmT, tmBag (collNil .hashBag tmT)⟩,
        hr_eq, rfl, fun _ => Iff.rfl, .same tmT, .app (.same _) hxs_rel⟩
    exact displayPointRelated_to_displayEquiv
      (displayPointRelated_trans (displayPointRelated_symm hdpR) hr_dp)
  rw [hq0_eq] at hobs0
  fin_cases i
  · exact hstep_drop `Bag .hashBag σ (by decide) (fun _ => rfl) hobs0
  · exact hstep_drop `Set .hashSet σ (by decide) (fun h => by simp at h) hobs0
  · exact hstep_drop `Seq .vec σ (by decide) (fun h => by simp at h) hobs0

theorem idle_display_bagA_box_bagEmpty :
    satPoint (displayGraph idleProgram)
      (.box (.is (baseToIdle.state (bagEmptyState .base))))
      (baseToIdle.state (bagAState .base)) :=
  (baseToIdle_display_transport_point_iff
    (.box (.is (bagEmptyState .base))) (bagAState .base)).mp
    base_display_bagA_box_bagEmpty

/-! #### Control 2: `BaseToShared` (shared `HashBag(T)` and `T` via `Also : HashBag(T) → T`) -/

theorem baseToShared_closedConservative :
    ClosedConservativeExtension baseToShared (DisplayDecodes baseToShared) (fun _ => True) := by
  refine conservativeExtension_of_plain_retraction (r := sharedToBase)
    (fun _ => rfl) (no_judgments .base) (no_judgments .shared) (plain .shared)
    (no_eq_rules .shared) (no_positions .shared) (no_services .shared)
    (fun c hc => by simp [sharedToBase, retractAlsoOpen, base_decl_ne_none_of_not_also hc])
    (displayAction_retractAlso sharedToBase rfl).fixed
    ?_ ?_
  · intro q ht u v hobs hinst _ _
    have hclosed_sh : sharedProgram.closed ⟨q, ht⟩ := by
      refine Program.closed_by_rule ?_
      change Motion.Advance sharedProgram.root _ q
      unfold Motion.Advance
      rw [hobs]
      exact ⟨u, v, .refl _, ⟨q, Motion.observed_step.mpr hobs,
        Motion.instance_mono sharedProgram.root (fun _ h => h.1) hinst⟩, .refl _⟩
    have hclosed_base : baseProgram.closed (sharedToBase.claim ⟨q, ht⟩) :=
      sharedToBase_closed_preserves ⟨q, ht⟩ (by rw [hobs]; intro h; cases h) hclosed_sh
    exact ⟨sharedToBase.claim ⟨q, ht⟩,
      (baseProgram.view_step _ _ _).mpr (by rw [ActionOf.shape, hobs]; rfl), hclosed_base⟩
  · intro q _ u v hobs hinst _ hx
    exact drop_rhs_fresh (v := .shared) rfl hobs hinst
      (allFreshReachable_of_displayDecodes (fun _ => rfl) (plain .shared) hx).2

theorem baseToShared_equiv_reflects {x z : baseProgram.State}
    (heq : sharedProgram.sourceGraph.Equiv (baseToShared.state x) (baseToShared.state z)) :
    baseProgram.sourceGraph.Equiv x z :=
  retraction_equiv_reflects sharedToBase_preserves_one
    (fun s => by
      rw [retract_left_inv_state (v := .base) (w := .shared) rfl
        (fun c hc => by simp [sharedToBase, retractAlsoOpen, base_decl_ne_none_of_not_also hc])]
      exact .refl s)
    heq

theorem baseToShared_display_coversOutgoingAt (x : baseProgram.State) :
    CoversOutgoingAt (displayGraph baseProgram) (displayGraph sharedProgram) baseToShared.state x :=
  closedConservative_display_coversOutgoingAt baseToShared_closedConservative x

theorem baseToShared_display_transport_point_iff
    (φ : PointFormula (displayGraph baseProgram)) (x : baseProgram.State) :
    satPoint (displayGraph baseProgram) φ x ↔
      satPoint (displayGraph sharedProgram) (φ.map baseToShared.state) (baseToShared.state x) :=
  closedConservative_display_transport_point_iff baseToShared_closedConservative
    (displayDecodesReflects_of_plain_inclusion (fun _ => rfl) (no_judgments .base) (plain .shared))
    baseToShared_preserves_one (displayAction_idOpen baseToShared rfl) (plain .base) φ x

theorem shared_display_bagA_box_bagEmpty :
    satPoint (displayGraph sharedProgram)
      (.box (.is (baseToShared.state (bagEmptyState .base))))
      (baseToShared.state (bagAState .base)) :=
  (baseToShared_display_transport_point_iff
    (.box (.is (bagEmptyState .base))) (bagAState .base)).mp
    base_display_bagA_box_bagEmpty

/-! #### Control 3: `LooseToLooseIdle` (retraction reflects, yet outgoing coverage and `box` fail) -/

theorem looseToLooseIdle_equiv_reflects {x z : looseProgram.State}
    (heq : looseIdleProgram.sourceGraph.Equiv (looseToLooseIdle.state x) (looseToLooseIdle.state z)) :
    looseProgram.sourceGraph.Equiv x z :=
  retraction_equiv_reflects looseIdleToLoose_preserves_one
    (fun s => by
      rw [retract_left_inv_state (v := .loose) (w := .looseIdle) rfl
        (fun c hc => by
          simp only [looseIdleToLoose, retractNewOpen]
          have hne : c ≠ `New := fun h => by subst h; exact hc loose_new_undeclared
          simp [hne])]
      exact .refl s)
    heq

theorem looseIdle_step_bagEmpty_bagNew :
    looseIdleProgram.sourceGraph.Step
      (looseToLooseIdle.state (bagEmptyState .loose)) bagNewStateLooseIdle := by
  have hst_eq : looseToLooseIdle.state (bagEmptyState .loose) = bagEmptyState .looseIdle :=
    Subtype.ext (by
      change idOpen.point ⟨0, .nil, [], ⟨tmT, tmBag (collNil .hashBag tmT)⟩⟩ = _
      simp only [idOpen, OpenAction.point, OpenAction.identity, OpenAction.endpoint,
        OpenAction.identity_ctx, ConstantExpansion.expand_identity, List.map_nil]
      rfl)
  rw [hst_eq]
  let q : Query looseIdleProgram.root :=
    ⟨0, .nil, [], .step ⟨tmT, tmBag (collNil .hashBag tmT)⟩ ⟨tmT, tmBag (collLit .hashBag tmT [tmNew])⟩⟩
  have ht : Motion.Typed looseIdleProgram.root q :=
    (Motion.step_points looseIdleProgram.root rfl).mpr ⟨bagEmpty_formed .looseIdle, bagNew_formed_looseIdle⟩
  let σ : Assignment 2 0 := Fin.cases (collNil .hashBag tmT) (Fin.cases tmNew Fin.elim0)
  have hmor : FormationSensitive.CtxMor (rules looseIdleProgram.root.entry) (dropCtx .hashBag) .nil σ := by
    intro i; fin_cases i
    · change FormationSensitive.Typing (rules looseIdleProgram.root.entry) .nil
        (collNil .hashBag tmT) (subst σ (rename wk (collTy .hashBag tmT)))
      exact typing_collNil_T .looseIdle .hashBag
    · change FormationSensitive.Typing (rules looseIdleProgram.root.entry) .nil
        tmNew (subst σ (rename wk (rename wk tmT)))
      exact typing_New_looseIdle
  have hinst : Motion.InstanceAt looseIdleProgram.root
      (fun r => ∃ ht', looseIdleProgram.closed ⟨r, ht'⟩) q := by
    refine ⟨⟨3, by decide⟩, 0, .nil, [], σ, rfl, rfl, ?_, fun _ h => by cases h⟩
    change Valid looseIdleProgram.root.entry
      (Motion.applyAt chooseScheme .nil [] σ).obligations.checks
    intro c hc
    simp only [Motion.applyAt, chooseScheme, Motion.together, Motion.Tasks.all,
      List.map_nil, List.flatMap_nil, List.append_nil, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact (slots_iff _ _ _ _).mpr ⟨.nil, hmor⟩ c h1
    · exact ht c h2
  have hcl : looseIdleProgram.closed ⟨q, ht⟩ := by
    refine Program.closed_by_rule ?_
    change Motion.Advance looseIdleProgram.root _ q
    unfold Motion.Advance
    exact ⟨_, _, .refl _, ⟨q, Motion.observed_step.mpr rfl, hinst⟩, .refl _⟩
  exact ⟨bagEmptyState .looseIdle, bagNewStateLooseIdle, .refl _,
    ⟨⟨q, ht⟩, (looseIdleProgram.view_step _ _ _).mpr rfl, hcl⟩, .refl _⟩

theorem bagNew_not_displayEquiv_loose (y : looseProgram.State) :
    ¬ (displayGraph looseIdleProgram).Equiv (looseToLooseIdle.state y) bagNewStateLooseIdle := by
  intro heq
  have hdp := (displayEquiv_iff_displayPointRelated_of_no_eq_rules looseIdleProgram
    (no_eq_rules .looseIdle) (no_positions .looseIdle) (no_services .looseIdle)).mp heq
  obtain ⟨n, Γ, hs, ks, ea, eb, h1, h2, _, _, hval_rel⟩ := hdp
  have h2' : (⟨0, .nil, [], ⟨tmT, tmBag (collLit .hashBag tmT [tmNew])⟩⟩ : Motion.Point []) =
      ⟨n, Γ, ks, eb⟩ := h2
  cases h2'
  let bad : DeclName → Prop := fun c => (rules looseProgram.root.entry).constantType c = none
  have hea_fresh : FreshFree bad ea.value := by
    have hfm := formed_iff.mp y.property
    have hvf : FreshFree bad y.val.endpoint.value := freshFree_of_typing hfm.2.2.typing
    rcases y with ⟨⟨ny, Γy, hsy, ey⟩, _⟩
    have h1' : (⟨ny, expandCtx idOpen.symbols Γy, hsy.map idOpen.call, idOpen.endpoint ey⟩ :
        Motion.Point []) = ⟨0, .nil, hs, ea⟩ := h1
    have hny : ny = 0 := congrArg Motion.Point.depth h1'
    subst hny
    cases Γy
    cases h1'
    change FreshFree bad (expand (fun name => .const name) ey.value)
    rw [ConstantExpansion.expand_identity]
    exact hvf
  have hbag_fresh : AllFreshReachable bad (tmBag (collLit .hashBag tmT [tmNew])) :=
    (allFreshReachable_iff_related_freshFree (plain .looseIdle)).mpr ⟨ea.value, hea_fresh, hval_rel⟩
  obtain ⟨_, hlit_fresh⟩ := allFreshReachable_app_const (by decide) hbag_fresh
  obtain ⟨_, hnew_fresh, _⟩ := allFreshReachable_collCons
    (fun l => (loose_coll_declared l).1) (fun l => (loose_coll_declared l).2) hlit_fresh
  exact allFreshReachable_const hnew_fresh loose_new_undeclared

theorem looseToLooseIdle_not_coversOutgoingAt_displayGraph :
    ¬ CoversOutgoingAt (displayGraph looseProgram) (displayGraph looseIdleProgram)
        looseToLooseIdle.state (bagEmptyState .loose) := by
  intro hcov
  obtain ⟨y, _, heq⟩ := hcov bagNewStateLooseIdle (sourceStep_to_displayStep looseIdle_step_bagEmpty_bagNew)
  exact bagNew_not_displayEquiv_loose y heq

theorem looseToLooseIdle_not_coversOutgoingAt_sourceGraph :
    ¬ CoversOutgoingAt looseProgram.sourceGraph looseIdleProgram.sourceGraph
        looseToLooseIdle.state (bagEmptyState .loose) := by
  intro hcov
  obtain ⟨y, _, heq⟩ := hcov bagNewStateLooseIdle looseIdle_step_bagEmpty_bagNew
  exact bagNew_not_displayEquiv_loose y (sourceEquiv_to_displayEquiv heq)

/-- Failure of universal modality (`allNext` / `LocalFormula.box`) transport on
`Loose → LooseIdle` at `Bag()` even on `displayGraph`. -/
theorem looseToLooseIdle_box_fails_displayGraph :
    let liftTop : EquationPredicate (displayGraph looseIdleProgram) :=
      liftPred (displayGraph looseIdleProgram) looseToLooseIdle.state (fun _ => True)
    LocalModal.sat (displayGraph looseProgram) (fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩)
      (.box (.atom ())) (bagEmptyState .loose) ∧
    ¬ LocalModal.sat (displayGraph looseIdleProgram) (fun _ => liftTop)
      (.box (.atom ())) (looseToLooseIdle.state (bagEmptyState .loose)) := by
  refine ⟨fun _ _ => trivial, fun hbox => ?_⟩
  obtain ⟨y, _, heq⟩ := hbox bagNewStateLooseIdle (sourceStep_to_displayStep looseIdle_step_bagEmpty_bagNew)
  exact bagNew_not_displayEquiv_loose y heq

end FlatGrowth

/-! ### Section 5.2: Hidden fresh-symbol controls (RHS-closed rewrites alone are insufficient) -/

namespace HiddenFreshSymbols

open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Section Header Rule)
open ConstructorNames (collNilName collOf?)
open ConstantExpansion (expand expandCtx)

/-! #### Control 4(a): Equation-symmetry fresh variable (`Const(x) = Zero`, `Const(x) ~> Done(x)`) -/

namespace EqSym

def ruleZero : GrammarRule :=
  { label := "Zero", category := "T", params := [], syntaxPattern := [.terminal "zero"] }

def ruleConst : GrammarRule :=
  { label := "Const", category := "T", params := [.simple "x" (.base "T")], syntaxPattern := [] }

def ruleDone : GrammarRule :=
  { label := "Done", category := "T", params := [.simple "x" (.base "T")], syntaxPattern := [] }

def ruleNew : GrammarRule :=
  { label := "New", category := "T", params := [], syntaxPattern := [.terminal "new"] }

def parts (ext : Bool) : List Section :=
  [.objects (.types [.plain "T"]),
   .objects (.terms (if ext then [ruleZero, ruleConst, ruleDone, ruleNew]
                     else [ruleZero, ruleConst, ruleDone]) [])]

def eqSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "EqSym", 0, 0, 0⟩,
    .movement ⟨"EqConst", [("x", .inl (.base "T"))], [], true,
      .apply "Const" [.fvar "x"], .apply "Zero" []⟩, 2⟩

def fireSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "EqSym", 1, 0, 0⟩,
    .movement ⟨"FireConst", [("x", .inl (.base "T"))], [], false,
      .apply "Const" [.fvar "x"], .apply "Done" [.fvar "x"]⟩, 2⟩

def selection (ext : Bool) : MovementTelescopes.Selection where
  target := ["EqSym"]
  parts := parts ext
  sites := [eqSite, fireSite]
  distinct := by simp [eqSite, fireSite]

set_option maxRecDepth 100000 in
theorem decoded (ext : Bool) :
    (assemble (parts ext) (Motion.collections (selection ext))).toOption.isSome := by
  cases ext <;> kernel_reflexivity

def entry (ext : Bool) : Entry :=
  (assemble (parts ext) (Motion.collections (selection ext))).toOption.get (decoded ext)

def tmT {n : Nat} : Term n := .const `T
def tmZero {n : Nat} : Term n := .const `Zero
def tmNew {n : Nat} : Term n := .const `New
def tmConst {n : Nat} (x : Term n) : Term n := .app (.const `Const) x
def tmDone {n : Nat} (x : Term n) : Term n := .app (.const `Done) x

def eqScheme : Motion.Scheme [] :=
  ⟨1, .snoc .nil tmT, Motion.together [], .equation tmT (tmConst (.var 0)) tmZero⟩

def fireScheme : Motion.Scheme [] :=
  ⟨1, .snoc .nil tmT, Motion.together [], .step ⟨tmT, tmConst (.var 0)⟩ ⟨tmT, tmDone (.var 0)⟩⟩

def constAdvice : Motion.Advice := fun _ _ {_} _ _ => some tmT

set_option maxRecDepth 100000 in
def theory (ext : Bool) : Motion.Theory where
  source := selection ext
  entry := entry ext
  judgments := []
  sites := [eqScheme, fireScheme]
  advice := constAdvice
  objects := by cases ext <;> kernel_reflexivity
  headers := by cases ext <;> kernel_reflexivity
  installed := by cases ext <;> kernel_reflexivity

def prog (ext : Bool) : Program where
  source := selection ext
  root := theory ext
  selected := by cases ext <;> kernel_reflexivity
  services := []

abbrev baseProgram : Program := prog false
abbrev extProgram : Program := prog true

theorem plain (ext : Bool) : plainTerms (prog ext).root := by cases ext <;> rfl
theorem no_positions (ext : Bool) : positions (prog ext).source = [] := by cases ext <;> rfl
theorem no_services (ext : Bool) : (prog ext).services = [] := rfl

private theorem typing_T (ext : Bool) :
    FormationSensitive.Typing (rules (prog ext).root.entry) .nil tmT (.head (.sort Tower.zero)) := by
  have hc : (rules (prog ext).root.entry).constantType `T = some (.head (.sort Tower.zero)) := by
    cases ext <;> kernel_reflexivity
  exact .const hc (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)

private theorem typing_Zero (ext : Bool) :
    FormationSensitive.Typing (rules (prog ext).root.entry) .nil tmZero tmT := by
  have hc : (rules (prog ext).root.entry).constantType `Zero = some tmT := by
    cases ext <;> kernel_reflexivity
  exact .const hc (typing_T ext) (LevelTower.IsUniverse.sort _)

private theorem typing_New :
    FormationSensitive.Typing (rules extProgram.root.entry) .nil tmNew tmT := by
  have hc : (rules extProgram.root.entry).constantType `New = some tmT := by kernel_reflexivity
  exact .const hc (typing_T true) (LevelTower.IsUniverse.sort _)

private theorem typing_Const (ext : Bool) :
    FormationSensitive.Typing (rules (prog ext).root.entry) .nil (.const `Const) (.pi tmT tmT) := by
  have hc : (rules (prog ext).root.entry).constantType `Const = some (.pi tmT tmT) := by
    cases ext <;> kernel_reflexivity
  exact .const hc
    (.piForm (typing_T ext) (LevelTower.IsUniverse.sort _)
      (typing_T ext).weaken (LevelTower.IsUniverse.sort _) (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

private theorem typing_Done (ext : Bool) :
    FormationSensitive.Typing (rules (prog ext).root.entry) .nil (.const `Done) (.pi tmT tmT) := by
  have hc : (rules (prog ext).root.entry).constantType `Done = some (.pi tmT tmT) := by
    cases ext <;> kernel_reflexivity
  exact .const hc
    (.piForm (typing_T ext) (LevelTower.IsUniverse.sort _)
      (typing_T ext).weaken (LevelTower.IsUniverse.sort _) (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

def incOpen : OpenAction [] [] := OpenAction.identity []

theorem inc_typed : OpenAction.Typed baseProgram.root.signature extProgram.root.signature incOpen := by
  refine ⟨⟨id, id, id, id, rfl, ?_, fun imp => imp.elim⟩, fun i => Fin.elim0 i⟩
  intro c ty h
  have hmem : c ∈ baseProgram.root.entry.registration.profiles.map Prod.fst := by
    change (DependentFormation.extend Tower.rules _).constantType c = some ty at h
    unfold DependentFormation.extend at h; dsimp only at h
    cases hl : baseProgram.root.entry.registration.profiles.lookup c with
    | none => rw [hl] at h; cases h
    | some p =>
      obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp hl
      exact List.mem_map.mpr ⟨(c, p), by rw [eq]; simp, rfl⟩
  have hnames : baseProgram.root.entry.registration.profiles.map Prod.fst =
      [`T, `Zero, `Const, `Done] := by kernel_reflexivity
  rw [hnames] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · have h0 : (rules baseProgram.root.entry).constantType `T = some (.head (.sort Tower.zero)) := by kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [incOpen, OpenAction.identity, ConstantExpansion.expand_identity, tmT] using typing_T true
  · have h0 : (rules baseProgram.root.entry).constantType `Zero = some tmT := by kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [incOpen, OpenAction.identity, ConstantExpansion.expand_identity, tmZero] using typing_Zero true
  · have h0 : (rules baseProgram.root.entry).constantType `Const = some (.pi tmT tmT) := by kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [incOpen, OpenAction.identity, ConstantExpansion.expand_identity] using typing_Const true
  · have h0 : (rules baseProgram.root.entry).constantType `Done = some (.pi tmT tmT) := by kernel_reflexivity
    obtain rfl := Option.some.inj (h.symm.trans h0)
    simpa [incOpen, OpenAction.identity, ConstantExpansion.expand_identity] using typing_Done true

def inc : ActionOf baseProgram extProgram := ⟨incOpen, inc_typed⟩

theorem zero_formed (ext : Bool) : AtPoint (prog ext).root ⟨0, .nil, [], ⟨tmT, tmZero⟩⟩ :=
  formed_iff.mpr ⟨nofun, .snoc .nil (typing_T ext) (LevelTower.IsUniverse.sort _), .nil, typing_Zero ext⟩

theorem constNew_formed : AtPoint extProgram.root ⟨0, .nil, [], ⟨tmT, tmConst tmNew⟩⟩ :=
  formed_iff.mpr ⟨nofun, .snoc .nil (typing_T true) (LevelTower.IsUniverse.sort _), .nil,
    .appElim (typing_Const true) typing_New⟩

theorem doneNew_formed : AtPoint extProgram.root ⟨0, .nil, [], ⟨tmT, tmDone tmNew⟩⟩ :=
  formed_iff.mpr ⟨nofun, .snoc .nil (typing_T true) (LevelTower.IsUniverse.sort _), .nil,
    .appElim (typing_Done true) typing_New⟩

def zeroState (ext : Bool) : (prog ext).State := ⟨_, zero_formed ext⟩
def constNewState : extProgram.State := ⟨_, constNew_formed⟩
def doneNewState : extProgram.State := ⟨_, doneNew_formed⟩

/-- Concrete step `Zero ~> Done(New)` in `EqSymExt`: even though `FireConst` is
strictly RHS-closed (`Const(x) ~> Done(x)`), equation symmetry on `Const(New) = Zero`
synthesizes `New` on the step's RHS. -/
theorem eqSymExt_step_zero_doneNew :
    extProgram.sourceGraph.Step (inc.state (zeroState false)) doneNewState := by
  have hst_eq : inc.state (zeroState false) = zeroState true :=
    Subtype.ext (by
      change incOpen.point ⟨0, .nil, [], ⟨tmT, tmZero⟩⟩ = _
      simp only [incOpen, OpenAction.point, OpenAction.identity, OpenAction.endpoint,
        OpenAction.identity_ctx, ConstantExpansion.expand_identity, List.map_nil]
      rfl)
  rw [hst_eq]
  let σ : Assignment 1 0 := Fin.cases tmNew Fin.elim0
  have hmor : FormationSensitive.CtxMor (rules extProgram.root.entry) (.snoc .nil tmT) .nil σ := by
    intro i; fin_cases i
    change FormationSensitive.Typing (rules extProgram.root.entry) .nil tmNew (subst σ (rename wk tmT))
    exact typing_New
  let qEq : Query extProgram.root := ⟨0, .nil, [], .equation tmT (tmConst tmNew) tmZero⟩
  have hqEq_ty : Motion.Typed extProgram.root qEq := by
    have h1 := constNew_formed
    have h2 := zero_formed true
    simp only [Motion.AtPoint, Motion.Endpoint.requirements, Valid, List.mem_append,
      List.mem_cons, or_imp, forall_and] at h1 h2
    simp only [qEq, Motion.Typed, Motion.Sequent.requirements, Motion.Goal.requirements,
      Valid, List.mem_append, List.mem_cons, or_imp, forall_and]
    tauto
  have hEq_cl : extProgram.closed ⟨qEq, hqEq_ty⟩ := by
    refine Program.closed_by_rule ?_
    change Motion.Advance extProgram.root _ qEq
    refine .source ⟨⟨0, by decide⟩, 0, .nil, [], σ, rfl, rfl, ?_, fun _ h => by cases h⟩
    change Valid extProgram.root.entry (Motion.applyAt eqScheme .nil [] σ).obligations.checks
    intro c hc
    simp only [Motion.applyAt, eqScheme, Motion.together, Motion.Tasks.all,
      List.map_nil, List.flatMap_nil, List.append_nil, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact (slots_iff _ _ _ _).mpr ⟨.nil, hmor⟩ c h1
    · exact hqEq_ty c h2
  have heq_zero_const : extProgram.sourceGraph.Equiv (zeroState true) constNewState :=
    extProgram.sourceGraph.equations.iseqv.symm
      ((extProgram.law_iff ⟨qEq, hqEq_ty⟩ rfl).mpr hEq_cl)
  let qStep : Query extProgram.root :=
    ⟨0, .nil, [], .step ⟨tmT, tmConst tmNew⟩ ⟨tmT, tmDone tmNew⟩⟩
  have hqStep_ty : Motion.Typed extProgram.root qStep :=
    (Motion.step_points extProgram.root rfl).mpr ⟨constNew_formed, doneNew_formed⟩
  have hStep_cl : extProgram.closed ⟨qStep, hqStep_ty⟩ := by
    refine Program.closed_by_rule ?_
    change Motion.Advance extProgram.root _ qStep
    unfold Motion.Advance
    refine ⟨_, _, .refl _, ⟨qStep, Motion.observed_step.mpr rfl,
      ⟨⟨1, by decide⟩, 0, .nil, [], σ, rfl, rfl, ?_, fun _ h => by cases h⟩⟩, .refl _⟩
    change Valid extProgram.root.entry (Motion.applyAt fireScheme .nil [] σ).obligations.checks
    intro c hc
    simp only [Motion.applyAt, fireScheme, Motion.together, Motion.Tasks.all,
      List.map_nil, List.flatMap_nil, List.append_nil, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact (slots_iff _ _ _ _).mpr ⟨.nil, hmor⟩ c h1
    · exact hqStep_ty c h2
  exact ⟨constNewState, doneNewState, heq_zero_const,
    ⟨⟨qStep, hqStep_ty⟩, (extProgram.view_step _ _ _).mpr rfl, hStep_cl⟩, .refl _⟩

/-- Saturation invariant isolating `New` and `Done(New)` in `EqSymExt`:
`EqConst` only relates `Const(x)` and `Zero`, so neither `New` nor `Done(New)` can ever
become equivalent to any `EqSym`-state. -/
private theorem eqSymExt_doneNew_isolated :
    ∀ {x y : extProgram.State}, (displayGraph extProgram).Equiv x y →
      ((∃ a, Related extProgram.root x.val.endpoint.value (tmDone a) ∧
          Related extProgram.root a tmNew) ↔
       (∃ a, Related extProgram.root y.val.endpoint.value (tmDone a) ∧
          Related extProgram.root a tmNew)) := by
  let IsNew : {n : Nat} → Term n → Prop := fun t => Related extProgram.root t tmNew
  let IsDoneNew : {n : Nat} → Term n → Prop := fun t =>
    ∃ a, Related extProgram.root t (tmDone a) ∧ Related extProgram.root a tmNew
  have hNoNew_const : ∀ {n : Nat} (x : Term n), ¬ IsNew (tmConst x) :=
    fun _ => related_app_const_ne_const (plain true) (by decide)
  have hNoNew_zero : ∀ {n : Nat}, ¬ IsNew (tmZero (n := n)) :=
    related_const_ne (plain true) (by decide)
  have hpar_lam : ∀ {n : Nat} {b : Term (n + 1)} {t : Term n},
      AlgebraicParallel.ParRed Tower.rules.headEq EmptyRootConversion.noSchemas (.lam b) t →
      ∃ b', t = .lam b' := by
    intro n b t hp
    generalize hz : (Tm.lam b : Term n) = z at hp
    cases hp with
    | lam _ => cases hz; exact ⟨_, rfl⟩
    | algebraic imp _ _ _ => exact imp.elim
    | _ => cases hz
  have hNoNew_lam : ∀ {n : Nat} (b : Term (n + 1)), ¬ IsNew (.lam b) := by
    intro n b hrel
    obtain ⟨w, h1, h2⟩ := related_churchRosser (plain true) hrel
    have hw2 := stepModStar_const h2
    subst hw2
    have hlam_star : ∀ {u v : Term n}, ReflTransGen StepMod u v → (∃ b', u = .lam b') → ∃ b'', v = .lam b'' := by
      intro u v hr; induction hr with
      | refl => exact id
      | tail _ hsm ih =>
        intro hu; obtain ⟨b1, rfl⟩ := ih hu
        obtain ⟨s', t', hc1, hp, hc2⟩ := hsm
        obtain ⟨b2, rfl, _⟩ := (collEq_lam_iff hc1).1 b1 rfl
        obtain ⟨b3, rfl⟩ := hpar_lam hp
        obtain ⟨b4, rfl, _⟩ := (collEq_lam_iff hc2).1 b3 rfl
        exact ⟨b4, rfl⟩
    obtain ⟨_, hbad⟩ := hlam_star h1 ⟨b, rfl⟩
    cases hbad
  have hNoDone_const : ∀ {n : Nat} (x : Term n), ¬ IsDoneNew (tmConst x) := by
    rintro n x ⟨a, hrel, _⟩
    have ⟨heq, _⟩ := related_app_const_head_eq (plain true) (by decide) (by decide) hrel
    simp at heq
  have hNoDone_zero : ∀ {n : Nat}, ¬ IsDoneNew (tmZero (n := n)) := by
    rintro n ⟨a, hrel, _⟩
    exact related_app_const_ne_const (plain true) (by decide) (.symm hrel)
  have hNoDone_lam : ∀ {n : Nat} (b : Term (n + 1)), ¬ IsDoneNew (.lam b) := by
    rintro n b ⟨a, hrel, _⟩
    obtain ⟨w, h1, h2⟩ := related_churchRosser (plain true) hrel
    obtain ⟨a', hw2, _⟩ := stepModStar_app_const (by decide) h2
    have hlam_star : ∀ {u v : Term n}, ReflTransGen StepMod u v → (∃ b', u = .lam b') → ∃ b'', v = .lam b'' := by
      intro u v hr; induction hr with
      | refl => exact id
      | tail _ hsm ih =>
        intro hu; obtain ⟨b1, rfl⟩ := ih hu
        obtain ⟨s', t', hc1, hp, hc2⟩ := hsm
        obtain ⟨b2, rfl, _⟩ := (collEq_lam_iff hc1).1 b1 rfl
        obtain ⟨b3, rfl⟩ := hpar_lam hp
        obtain ⟨b4, rfl, _⟩ := (collEq_lam_iff hc2).1 b3 rfl
        exact ⟨b4, rfl⟩
    obtain ⟨_, hbad⟩ := hlam_star h1 ⟨b, rfl⟩
    rw [hw2] at hbad; cases hbad
  let Inv : Query extProgram.root → Prop := fun q =>
    match q.goal with
    | .equation _ u v => (IsNew u ↔ IsNew v) ∧ (IsDoneNew u ↔ IsDoneNew v)
    | _ => True
  have hEqvInv : ∀ {x y : Motion.Point []},
      EqvGen (PathConversion.equation Motion.observe Inv) x y →
      (IsNew x.endpoint.value ↔ IsNew y.endpoint.value) ∧
      (IsDoneNew x.endpoint.value ↔ IsDoneNew y.endpoint.value) := by
    intro x y ch; induction ch with
    | rel a b hab =>
      obtain ⟨⟨n, Γ, hs, g⟩, hobs, hinv⟩ := hab
      cases g with
      | equation ty u v =>
        obtain ⟨rfl, rfl⟩ := PathPremises.Shape.equation.inj hobs
        exact hinv
      | _ => cases hobs
    | refl => exact ⟨Iff.rfl, Iff.rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  have hsat : extProgram.Saturated Inv := by
    refine ⟨?_, ?_⟩
    · intro q _ hadv
      unfold Motion.Advance at hadv
      rcases q with ⟨n, Γ, hs, g⟩
      cases g with
      | equation ty u v =>
        cases hadv with
        | source inst =>
          obtain ⟨i, m, Δ, ks, σ, heq, _⟩ := inst
          fin_cases i
          · change _ = (Motion.applyAt eqScheme Δ ks σ).result at heq
            simp only [Motion.applyAt, eqScheme, Motion.Goal.atSub,
              subst, tmT, tmConst, tmZero] at heq
            cases heq
            exact ⟨⟨fun h => (hNoNew_const _ h).elim, fun h => (hNoNew_zero h).elim⟩,
              ⟨fun h => (hNoDone_const _ h).elim, fun h => (hNoDone_zero h).elim⟩⟩
          · change _ = (Motion.applyAt fireScheme Δ ks σ).result at heq
            have hobs := congrArg Motion.observe heq
            simp [Motion.applyAt, fireScheme, Motion.Goal.atSub, Motion.observe] at hobs
        | structural _ hsep _ => cases hsep
        | conversion _ _ _ _ _ _ hchain => exact hEqvInv hchain
      | _ => trivial
    · intro x use hgrant hprem
      rcases use with ⟨k, center, before, inner, after⟩ | (law | ⟨provider, i, ps⟩) | ⟨fuel | i, r⟩
      · exact (extProgram.no_permissions (no_positions true) (no_services true) k center inner
          (extProgram.central hgrant)).elim
      · obtain ⟨_, _, _, _, _⟩ := (extProgram.conversion_iff .modulo x law).mp hgrant
        rcases x with ⟨⟨_, _, _, g⟩, _⟩; cases g <;> trivial
      · obtain ⟨s, hs, _⟩ := (extProgram.provider_iff .modulo x provider i ps).mp hgrant
        simp [no_services] at hs
      · have hdisp := Program.display_iff.mp hgrant
        have hr := hprem r List.mem_cons_self
        rcases r with ⟨⟨nr, Γr, hsr, gr⟩, _⟩
        rcases x with ⟨qx, _⟩
        obtain ⟨h, ks, ps, rfl, _, hfields, hall⟩ := Motion.Display.agrees_sound extProgram.root hdisp
        cases h with
        | equation ty' u' v' =>
          cases gr with
          | equation ty u v =>
            simp only [Motion.fields, Option.some.injEq] at hfields
            subst ps
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hall
            refine ⟨?_, ?_⟩
            · exact ⟨fun hu' => .trans (.symm hall.2.2) (hr.1.mp (.trans hall.2.1 hu')),
                fun hv' => .trans (.symm hall.2.1) (hr.1.mpr (.trans hall.2.2 hv'))⟩
            · constructor
              · rintro ⟨a, hu', ha⟩
                obtain ⟨a', hv, ha'⟩ := hr.2.mp ⟨a, .trans hall.2.1 hu', ha⟩
                exact ⟨a', .trans (.symm hall.2.2) hv, ha'⟩
              · rintro ⟨a, hv', ha⟩
                obtain ⟨a', hu, ha'⟩ := hr.2.mpr ⟨a, .trans hall.2.2 hv', ha⟩
                exact ⟨a', .trans (.symm hall.2.1) hu, ha'⟩
          | _ => simp [Motion.fields] at hfields
        | _ => trivial
      · obtain ⟨_, width, hctx⟩ := (extProgram.congruence_iff .modulo x r i).mp hgrant
        have hr := hprem r List.mem_cons_self
        rcases x with ⟨⟨nx, Γx, hsx, gx⟩, _⟩
        cases gx with
        | equation ty u v =>
          dsimp only [Inv]
          have hcoll_noNew : ∀ {m : Nat} {k : CollType} {a : Term m} {xs : List (Term m)},
              ¬ IsNew (ConstructorNames.collLit k a xs) := by
            intro m k a xs hrel
            cases xs with
            | nil =>
              have hne : ∀ {w : Term m}, ReflTransGen StepMod (ConstructorNames.collNil k a) w →
                  ∃ a', w = ConstructorNames.collNil k a' := by
                intro w hst; induction hst with
                | refl => exact ⟨a, rfl⟩
                | tail _ hsm ih =>
                  obtain ⟨a1, rfl⟩ := ih
                  obtain ⟨s', t', hc1, hp, hc2⟩ := hsm
                  obtain ⟨a2, rfl, _⟩ := (collEq_app_collNil_iff hc1).1 a1 rfl
                  obtain ⟨a3, rfl, _⟩ := parRed_noSchemas_app_const hp
                  obtain ⟨a4, rfl, _⟩ := (collEq_app_collNil_iff hc2).1 a3 rfl
                  exact ⟨a4, rfl⟩
              obtain ⟨w, h1, h2⟩ := related_churchRosser (plain true) hrel
              obtain ⟨_, hw1⟩ := hne h1
              have hw2 := stepModStar_const h2
              rw [hw1] at hw2; cases hw2
            | cons x0 xt0 =>
              obtain ⟨w, h1, h2⟩ := related_churchRosser (plain true) hrel
              have hw2 := stepModStar_const h2
              subst hw2
              exact not_stepModStar_collCons_of_nonCollCons (fun _ _ _ _ h => by cases h) h1
          have hcoll_noDone : ∀ {m : Nat} {k : CollType} {a : Term m} {xs : List (Term m)},
              ¬ IsDoneNew (ConstructorNames.collLit k a xs) := by
            rintro m k a xs ⟨arg, hrel, _⟩
            cases xs with
            | nil =>
              obtain ⟨w, h1, h2⟩ := related_churchRosser (plain true) hrel
              obtain ⟨a', hw2, _⟩ := stepModStar_app_const (by decide) h2
              have hne : ∀ {u : Term m}, ReflTransGen StepMod (ConstructorNames.collNil k a) u →
                  ∃ a0, u = ConstructorNames.collNil k a0 := by
                intro u hst; induction hst with
                | refl => exact ⟨a, rfl⟩
                | tail _ hsm ih =>
                  obtain ⟨a1, rfl⟩ := ih
                  obtain ⟨s', t', hc1, hp, hc2⟩ := hsm
                  obtain ⟨a2, rfl, _⟩ := (collEq_app_collNil_iff hc1).1 a1 rfl
                  obtain ⟨a3, rfl, _⟩ := parRed_noSchemas_app_const hp
                  obtain ⟨a4, rfl, _⟩ := (collEq_app_collNil_iff hc2).1 a3 rfl
                  exact ⟨a4, rfl⟩
              obtain ⟨_, hw1⟩ := hne h1
              rw [hw1] at hw2
              simp [ConstructorNames.collNil, ConstructorNames.collNilName, ConstructorNames.collTag] at hw2
            | cons x0 xt0 =>
              obtain ⟨w, h1, h2⟩ := related_churchRosser (plain true) hrel
              obtain ⟨a', hw2, _⟩ := stepModStar_app_const (by decide) h2
              subst hw2
              exact not_stepModStar_collCons_of_nonCollCons
                (fun _ _ _ _ h => by simp [ConstructorNames.collCons] at h) h1
          rcases equationContext_cases hctx with
            ⟨a, b, x0, y0, rfl, rfl, rfl⟩ |
            ⟨j, hca, _⟩ |
            ⟨ci, hci_mem, _, left, right, hleft, hright, j, _, active, hact, field, hfld, _, sub, hsub, a, b, hsg, _, _, hr_eq⟩
          · exact ⟨⟨fun h => (hNoNew_lam _ h).elim, fun h => (hNoNew_lam _ h).elim⟩,
              ⟨fun h => (hNoDone_lam _ h).elim, fun h => (hNoDone_lam _ h).elim⟩⟩
          · unfold collectionArgument at hca
            dsimp only at hca
            obtain ⟨⟨f, k, a, xs⟩, hcu, hca⟩ := Option.bind_eq_some_iff.mp hca
            obtain ⟨⟨g, l, b, ys⟩, hcv, hca⟩ := Option.bind_eq_some_iff.mp hca
            obtain ⟨_, hguard, _⟩ := Option.bind_eq_some_iff.mp hca
            obtain ⟨rfl, rfl, rfl⟩ : f = g ∧ k = l ∧ a = b := by simpa [guard] using hguard
            have hnone_f : f = none ∧
                ConstructorNames.unfoldCollLit u = some (k, a, xs) ∧
                ConstructorNames.unfoldCollLit v = some (k, a, ys) := by
              have hno_wrap : ∀ {w : Term nx} {fn : String} {k' a' zs},
                  collectionFields extProgram.root w = some (some fn, k', a', zs) → False := by
                intro w fn k' a' zs hcw
                unfold collectionFields at hcw
                split at hcw
                · cases hcw
                · cases w with
                  | app fw mw =>
                    dsimp only at hcw
                    obtain ⟨⟨k1, a1, zs1⟩, _, hcw⟩ := Option.bind_eq_some_iff.mp hcw
                    obtain ⟨f1, hf1, _⟩ := Option.bind_eq_some_iff.mp hcw
                    have hdecl : Motion.Display.declared extProgram.root =
                        [ruleZero, ruleConst, ruleDone, ruleNew] := rfl
                    simp [hdecl, ruleZero, ruleConst, ruleDone, ruleNew, GrammarRule.bareParams] at hf1
                  | _ => simp at hcw
              cases f with
              | some fn => exact (hno_wrap hcu).elim
              | none =>
                unfold collectionFields at hcu hcv
                split at hcu
                · rename_i p1 hp1; cases hcu
                  split at hcv
                  · rename_i p2 hp2; cases hcv
                    exact ⟨rfl, hp1, hp2⟩
                  · cases v with
                    | app _ _ =>
                      dsimp only at hcv
                      obtain ⟨_, _, hcv⟩ := Option.bind_eq_some_iff.mp hcv
                      obtain ⟨_, _, hcv⟩ := Option.bind_eq_some_iff.mp hcv
                      cases hcv
                    | _ => simp at hcv
                · cases u with
                  | app _ _ =>
                    dsimp only at hcu
                    obtain ⟨_, _, hcu⟩ := Option.bind_eq_some_iff.mp hcu
                    obtain ⟨_, _, hcu⟩ := Option.bind_eq_some_iff.mp hcu
                    cases hcu
                  | _ => simp at hcu
            obtain ⟨_, hu_lit, hv_lit⟩ := hnone_f
            rw [ConstructorNames.unfoldCollLit_eq hu_lit, ConstructorNames.unfoldCollLit_eq hv_lit]
            exact ⟨⟨fun h => (hcoll_noNew h).elim, fun h => (hcoll_noNew h).elim⟩,
              ⟨fun h => (hcoll_noDone h).elim, fun h => (hcoll_noDone h).elim⟩⟩
          · have hci_cases : (ci.name = `Const ∧ ci.before.arity = 1 ∧ field.locals.length = 0) ∨
                (ci.name = `Done ∧ ci.before.arity = 1 ∧ field.locals.length = 0) := by
              have hview : extProgram.root.entry.view.all (fun c =>
                  (c.before.arity == 0) || (c.name == `Const && c.before.arity == 1) ||
                  (c.name == `Done && c.before.arity == 1)) = true := by kernel_reflexivity
              have hci_ok := List.all_eq_true.mp hview ci hci_mem
              have hj_lt := j.isLt
              have hloc : extProgram.root.entry.symbols.all (fun s =>
                  s.active.operation.arguments.all (fun arg => arg.locals.length == 0)) = true := by
                kernel_reflexivity
              have hact_mem := List.mem_of_find?_eq_some hact
              have hfld_mem := List.mem_of_getElem? hfld
              have hloc0 : field.locals.length = 0 := by
                have h1 := List.all_eq_true.mp hloc active hact_mem
                have h2 := List.all_eq_true.mp h1 field hfld_mem
                exact beq_iff_eq.mp h2
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hci_ok
              rcases hci_ok with (h0 | ⟨hn, ha⟩) | ⟨hn, ha⟩
              · omega
              · exact .inl ⟨hn, ha, hloc0⟩
              · exact .inr ⟨hn, ha, hloc0⟩
            have hunp : ∀ (nm : DeclName) (t : Term nx) (args : Assignment ci.before.arity nx),
                ci.name = nm → ci.before.arity = 1 → unpack ci t = some args →
                t = .app (.const nm) (args ⟨0, by omega⟩) := by
              intro nm t args hnm ha hun
              have happ := (unpack_head ci t args hun).symm
              rw [happ]
              unfold ConstructorNames.apply
              unfold Mettapedia.GSLT.LanguageDef.DependentSignatures.ConstructorImage.invoke
              rw [hnm]
              have ha_eq : ci.after.arity = 1 := by
                have hcard : Fintype.card (Fin ci.before.arity) = Fintype.card (Fin ci.after.arity) :=
                  Fintype.card_congr ci.change.slots
                simp at hcard; omega
              refine (applyAll_one ha_eq (fun i => args (ci.change.slots.symm i)) (.const nm)).trans ?_
              congr 1; congr 1; apply Fin.ext; omega
            rcases hci_cases with ⟨hnm, har, hloc0⟩ | ⟨hnm, har, hloc0⟩
            · have hu_eq := hunp `Const u left hnm har hleft
              have hv_eq := hunp `Const v right hnm har hright
              rw [hu_eq, hv_eq]
              exact ⟨⟨fun h => (hNoNew_const _ h).elim, fun h => (hNoNew_const _ h).elim⟩,
                ⟨fun h => (hNoDone_const _ h).elim, fun h => (hNoDone_const _ h).elim⟩⟩
            · have hu_eq := hunp `Done u left hnm har hleft
              have hv_eq := hunp `Done v right hnm har hright
              rw [hloc0] at hsub
              simp only [under, Option.some.injEq] at hsub
              subst sub
              simp only [Motion.Goal.step.injEq] at hsg
              obtain ⟨rfl, rfl⟩ := hsg
              rw [hr_eq] at hr
              have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
              rw [hj0] at hr
              rw [hu_eq, hv_eq]
              have hdone_iff : ∀ (z : Term nx), IsDoneNew (tmDone z) ↔ IsNew z := by
                intro z; constructor
                · rintro ⟨a, hrel, ha⟩
                  obtain ⟨_, w, hw1, hw2⟩ :=
                    related_app_const_head_eq (plain true) (by decide) (by decide) hrel
                  obtain ⟨w', hwa, hwn⟩ := related_churchRosser (plain true) ha
                  have hwn_eq := stepModStar_const hwn
                  subst hwn_eq
                  obtain ⟨w2, h1, h2⟩ := stepMod_churchRosser_star hw2 hwa
                  have hw2_eq := stepModStar_const h2
                  subst hw2_eq
                  exact related_of_stepModStar_normal (stepMod_normal_const `New) (hw1.trans h1)
                · intro hz; exact ⟨z, .same _, hz⟩
              exact ⟨⟨fun h => (related_app_const_ne_const (plain true) (by decide) h).elim,
                      fun h => (related_app_const_ne_const (plain true) (by decide) h).elim⟩,
                (hdone_iff _).trans (hr.1.trans (hdone_iff _).symm)⟩
        | _ => trivial
  intro x y heq
  change EqvGen _ x y at heq
  induction heq with
  | rel u v huv =>
    rcases huv with hsrc | hdp
    · change EqvGen (PathConversion.equation extProgram.view extProgram.closed) u v at hsrc
      induction hsrc with
      | rel s t hst =>
        obtain ⟨q, hview, hcl⟩ := hst
        have hobs := (extProgram.view_equation q s t).mp hview
        have hinv := hcl Inv nofun hsat.1 hsat.2
        rcases q with ⟨⟨n, Γ, hs, g⟩, _⟩
        cases g with
        | equation ty a b =>
          obtain ⟨hs_eq, ht_eq⟩ := PathPremises.Shape.equation.inj hobs
          have h1 : s.val = ⟨n, Γ, hs, ⟨ty, a⟩⟩ := hs_eq.symm
          have h2 : t.val = ⟨n, Γ, hs, ⟨ty, b⟩⟩ := ht_eq.symm
          rcases s with ⟨ps, _⟩; rcases t with ⟨pt, _⟩
          dsimp only at h1 h2; subst h1; subst h2
          exact hinv.2
        | _ => cases hobs
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · obtain ⟨n, Γ, hs, ks, ea, eb, h1, h2, _, _, hval⟩ := hdp
      rcases u with ⟨pu, _⟩; rcases v with ⟨pv, _⟩
      dsimp only at h1 h2; subst h1; subst h2
      exact ⟨fun ⟨a, hu, ha⟩ => ⟨a, .trans (.symm hval) hu, ha⟩,
        fun ⟨a, hv, ha⟩ => ⟨a, .trans hval hv, ha⟩⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem doneNew_not_displayEquiv_base (y : baseProgram.State) :
    ¬ (displayGraph extProgram).Equiv (inc.state y) doneNewState := by
  intro heq
  have hdn : ∃ a, Related extProgram.root (inc.state y).val.endpoint.value (tmDone a) ∧
      Related extProgram.root a tmNew :=
    (eqSymExt_doneNew_isolated heq).mpr ⟨tmNew, .same _, .same _⟩
  obtain ⟨a, hdone, ha_new⟩ := hdn
  let bad : DeclName → Prop := fun c => (rules baseProgram.root.entry).constantType c = none
  have hnew_bad : (rules baseProgram.root.entry).constantType `New = none := by kernel_reflexivity
  have hy_fresh : FreshFree bad (inc.state y).val.endpoint.value := by
    have hfm := formed_iff.mp y.property
    have hvf : FreshFree bad y.val.endpoint.value := freshFree_of_typing hfm.2.2.typing
    change FreshFree bad (expand (fun name => .const name) y.val.endpoint.value)
    rw [ConstantExpansion.expand_identity]
    exact hvf
  have hdone_fresh : AllFreshReachable bad (tmDone a) :=
    (allFreshReachable_iff_related_freshFree (plain true)).mpr ⟨_, hy_fresh, hdone⟩
  obtain ⟨_, ha_fresh⟩ := allFreshReachable_app_const (by decide) hdone_fresh
  obtain ⟨w, hfw, hra⟩ := ha_fresh
  obtain ⟨w', hwa, hwn⟩ := related_churchRosser (plain true) ha_new
  have hwn_eq := stepModStar_const hwn
  subst hwn_eq
  obtain ⟨w2, h1, h2⟩ := stepMod_churchRosser_star hra hwa
  have hw2_eq := stepModStar_const h2
  subst hw2_eq
  exact allFreshReachable_const ⟨tmNew, stepModStar_freshFree h1 hfw, .refl⟩ hnew_bad

theorem eqSym_not_coversOutgoingAt_displayGraph :
    ¬ CoversOutgoingAt (displayGraph baseProgram) (displayGraph extProgram)
        inc.state (zeroState false) := by
  intro hcov
  obtain ⟨y, _, heq⟩ := hcov doneNewState (sourceStep_to_displayStep eqSymExt_step_zero_doneNew)
  exact doneNew_not_displayEquiv_base y heq

theorem eqSym_not_coversOutgoingAt_sourceGraph :
    ¬ CoversOutgoingAt baseProgram.sourceGraph extProgram.sourceGraph
        inc.state (zeroState false) := by
  intro hcov
  obtain ⟨y, _, heq⟩ := hcov doneNewState eqSymExt_step_zero_doneNew
  exact doneNew_not_displayEquiv_base y (sourceEquiv_to_displayEquiv heq)

end EqSym

/-! #### Control 4(b): Premise-synthesized fresh symbol (`P(y) ⊢ Start ~> y` + `P(New)`) -/

namespace PremSynth

def ruleStart : GrammarRule :=
  { label := "Start", category := "T", params := [], syntaxPattern := [.terminal "start"] }

def ruleOk : GrammarRule :=
  { label := "Ok", category := "T", params := [], syntaxPattern := [.terminal "ok"] }

def ruleNew : GrammarRule :=
  { label := "New", category := "T", params := [], syntaxPattern := [.terminal "new"] }

def pHeader : Header := ⟨"P", [⟨"x", [], .name "T"⟩], [], .ordinary, some 2, false⟩

def parts (ext : Bool) : List Section :=
  [.objects (.types [.plain "T"]),
   .objects (.terms (if ext then [ruleStart, ruleOk, ruleNew] else [ruleStart, ruleOk]) []),
   .judgments [pHeader]]

def pOkSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "PremSynth", 0, 0, 0⟩,
    .inference ⟨"POk", [], [], ⟨"P", [.apply "Ok" []]⟩, none⟩, 2⟩

def goSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "PremSynth", 1, 0, 0⟩,
    .movement ⟨"Go", [("y", .inl (.base "T"))], [.call ⟨"P", [.fvar "y"]⟩], false,
      .apply "Start" [], .fvar "y"⟩, 2⟩

def pNewSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "PremSynth", 2, 0, 0⟩,
    .inference ⟨"PNew", [], [], ⟨"P", [.apply "New" []]⟩, none⟩, 2⟩

def selection (ext : Bool) : MovementTelescopes.Selection where
  target := ["PremSynth"]
  parts := parts ext
  sites := if ext then [pOkSite, goSite, pNewSite] else [pOkSite, goSite]
  distinct := by cases ext <;> simp [pOkSite, goSite, pNewSite]

theorem collections_nil (ext : Bool) : Motion.collections (selection ext) = [] := by
  cases ext <;>
    simp [Motion.collections, selection, pOkSite, goSite, pNewSite, sectionKinds,
      premisesKinds, patternsKinds, patternKinds, Motion.hypothesisKinds,
      typeExprKinds, Motion.LocalReplies.column, Motion.LocalReplies.quantified]

set_option maxRecDepth 100000 in
theorem decoded (ext : Bool) :
    (assemble (parts ext) []).toOption.isSome := by
  cases ext <;> kernel_reflexivity

def entry (ext : Bool) : Entry :=
  (assemble (parts ext) []).toOption.get (decoded ext)

def tmT {n : Nat} : Term n := .const `T
def tmStart {n : Nat} : Term n := .const `Start
def tmOk {n : Nat} : Term n := .const `Ok
def tmNew {n : Nat} : Term n := .const `New

def sig : Signature := [⟨pHeader, 1, .snoc .nil tmT⟩]

def callP {n : Nat} (x : Term n) : Call sig n :=
  ⟨⟨0, by decide⟩, (vector 1 [x]).get (by simp [vector])⟩

private def callArg {n : Nat} (c : Call sig n) : Term n :=
  c.values ⟨0, by cases c with | mk idx _ => fin_cases idx; exact Nat.zero_lt_one⟩

def pOkScheme : Motion.Scheme sig :=
  ⟨0, .nil, Motion.together [], .judgment (callP tmOk)⟩

def goScheme : Motion.Scheme sig :=
  ⟨1, .snoc .nil tmT,
    Motion.together [Motion.one (.judgment (callP (.var 0))), Motion.together []],
    .step ⟨tmT, tmStart⟩ ⟨tmT, .var 0⟩⟩

def pNewScheme : Motion.Scheme sig :=
  ⟨0, .nil, Motion.together [], .judgment (callP tmNew)⟩

def constAdvice : Motion.Advice := fun _ _ {_} _ _ => some tmT

set_option maxRecDepth 100000 in
def theory (ext : Bool) : Motion.Theory where
  source := selection ext
  entry := entry ext
  judgments := sig
  sites := if ext then [pOkScheme, goScheme, pNewScheme] else [pOkScheme, goScheme]
  advice := constAdvice
  objects := by rw [collections_nil]; cases ext <;> kernel_reflexivity
  headers := by cases ext <;> kernel_reflexivity
  installed := by cases ext <;> kernel_reflexivity

def prog (ext : Bool) : Program where
  source := selection ext
  root := theory ext
  selected := by cases ext <;> kernel_reflexivity
  services := []

abbrev baseProgram : Program := prog false
abbrev extProgram : Program := prog true

theorem plain (ext : Bool) : plainTerms (prog ext).root := by cases ext <;> rfl
theorem no_positions (ext : Bool) : positions (prog ext).source = [] := by cases ext <;> rfl
theorem no_services (ext : Bool) : (prog ext).services = [] := rfl

theorem no_eq_rules (ext : Bool) (i : (prog ext).root.Index)
    (ty u v : Term ((prog ext).root.atIndex i).size) :
    ((prog ext).root.atIndex i).conclusion ≠ .equation ty u v := by
  cases ext <;> fin_cases i <;> intro h <;> cases h

private theorem typing_T (ext : Bool) :
    FormationSensitive.Typing (rules (prog ext).root.entry) .nil tmT (.head (.sort Tower.zero)) := by
  have hc : (rules (prog ext).root.entry).constantType `T = some (.head (.sort Tower.zero)) := by
    cases ext <;> kernel_reflexivity
  exact .const hc (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)

private theorem typing_Start (ext : Bool) :
    FormationSensitive.Typing (rules (prog ext).root.entry) .nil tmStart tmT := by
  have hc : (rules (prog ext).root.entry).constantType `Start = some tmT := by
    cases ext <;> kernel_reflexivity
  exact .const hc (typing_T ext) (LevelTower.IsUniverse.sort _)

private theorem typing_Ok (ext : Bool) :
    FormationSensitive.Typing (rules (prog ext).root.entry) .nil tmOk tmT := by
  have hc : (rules (prog ext).root.entry).constantType `Ok = some tmT := by
    cases ext <;> kernel_reflexivity
  exact .const hc (typing_T ext) (LevelTower.IsUniverse.sort _)

private theorem typing_New :
    FormationSensitive.Typing (rules extProgram.root.entry) .nil tmNew tmT := by
  have hc : (rules extProgram.root.entry).constantType `New = some tmT := by kernel_reflexivity
  exact .const hc (typing_T true) (LevelTower.IsUniverse.sort _)

def incOpen : OpenAction sig sig := OpenAction.identity sig

theorem inc_typed : OpenAction.Typed baseProgram.root.signature extProgram.root.signature incOpen := by
  refine ⟨⟨id, id, id, id, rfl, ?_, fun imp => imp.elim⟩, ?_⟩
  · intro c ty h
    have hmem : c ∈ baseProgram.root.entry.registration.profiles.map Prod.fst := by
      change (DependentFormation.extend Tower.rules _).constantType c = some ty at h
      unfold DependentFormation.extend at h; dsimp only at h
      cases hl : baseProgram.root.entry.registration.profiles.lookup c with
      | none => rw [hl] at h; cases h
      | some p =>
        obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp hl
        exact List.mem_map.mpr ⟨(c, p), by rw [eq]; simp, rfl⟩
    have hnames : baseProgram.root.entry.registration.profiles.map Prod.fst =
        [`T, `Start, `Ok] := by kernel_reflexivity
    rw [hnames] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · have h0 : (rules baseProgram.root.entry).constantType `T = some (.head (.sort Tower.zero)) := by kernel_reflexivity
      obtain rfl := Option.some.inj (h.symm.trans h0)
      simpa [incOpen, OpenAction.identity, ConstantExpansion.expand_identity, tmT] using typing_T true
    · have h0 : (rules baseProgram.root.entry).constantType `Start = some tmT := by kernel_reflexivity
      obtain rfl := Option.some.inj (h.symm.trans h0)
      simpa [incOpen, OpenAction.identity, ConstantExpansion.expand_identity, tmStart] using typing_Start true
    · have h0 : (rules baseProgram.root.entry).constantType `Ok = some tmT := by kernel_reflexivity
      obtain rfl := Option.some.inj (h.symm.trans h0)
      simpa [incOpen, OpenAction.identity, ConstantExpansion.expand_identity, tmOk] using typing_Ok true
  · intro i
    fin_cases i
    intro j
    fin_cases j
    change FormationSensitive.Typing (rules extProgram.root.entry)
      (expandCtx incOpen.symbols (.snoc .nil tmT)) (.var 0) (subst ids (rename wk tmT))
    have hctx : expandCtx incOpen.symbols (.snoc .nil tmT) = .snoc .nil tmT :=
      OpenAction.identity_ctx _
    rw [hctx, subst_ids]
    exact .var 0

def inc : ActionOf baseProgram extProgram := ⟨incOpen, inc_typed⟩

theorem start_formed (ext : Bool) : AtPoint (prog ext).root ⟨0, .nil, [], ⟨tmT, tmStart⟩⟩ :=
  formed_iff.mpr ⟨nofun, .snoc .nil (typing_T ext) (LevelTower.IsUniverse.sort _), .nil, typing_Start ext⟩

theorem ok_formed (ext : Bool) : AtPoint (prog ext).root ⟨0, .nil, [], ⟨tmT, tmOk⟩⟩ :=
  formed_iff.mpr ⟨nofun, .snoc .nil (typing_T ext) (LevelTower.IsUniverse.sort _), .nil, typing_Ok ext⟩

theorem new_formed : AtPoint extProgram.root ⟨0, .nil, [], ⟨tmT, tmNew⟩⟩ :=
  formed_iff.mpr ⟨nofun, .snoc .nil (typing_T true) (LevelTower.IsUniverse.sort _), .nil, typing_New⟩

def startState (ext : Bool) : (prog ext).State := ⟨_, start_formed ext⟩
def okState (ext : Bool) : (prog ext).State := ⟨_, ok_formed ext⟩
def newState : extProgram.State := ⟨_, new_formed⟩

/-- Concrete premise-synthesized step `Start ~> New` in `PremSynthExt`. -/
theorem premSynthExt_step_start_new :
    extProgram.sourceGraph.Step (inc.state (startState false)) newState := by
  have hst_eq : inc.state (startState false) = startState true :=
    Subtype.ext (by
      change incOpen.point ⟨0, .nil, [], ⟨tmT, tmStart⟩⟩ = _
      simp only [incOpen, OpenAction.point, OpenAction.identity, OpenAction.endpoint,
        OpenAction.identity_ctx, ConstantExpansion.expand_identity, List.map_nil]
      rfl)
  rw [hst_eq]
  let qPNew : Query extProgram.root := ⟨0, .nil, [], .judgment (callP tmNew)⟩
  have hmor : FormationSensitive.CtxMor (rules extProgram.root.entry) (.snoc .nil tmT) .nil
      (callP tmNew).values := by
    intro i; fin_cases i
    change FormationSensitive.Typing (rules extProgram.root.entry) .nil tmNew
      (subst (callP tmNew).values (rename wk tmT))
    exact typing_New
  have hqPNew_ty : Motion.Typed extProgram.root qPNew := by
    change Valid extProgram.root.entry ((callP tmNew).requirements .nil)
    exact (slots_iff extProgram.root.entry (.snoc .nil tmT) .nil (callP tmNew).values).mpr
      ⟨.nil, hmor⟩
  have hPNew_cl : extProgram.closed ⟨qPNew, hqPNew_ty⟩ := by
    refine Program.closed_by_rule ?_
    change Motion.Advance extProgram.root _ qPNew
    have hres_pnew : (Motion.applyAt pNewScheme .nil [] Fin.elim0).result = qPNew := by
      refine congrArg (fun c => Motion.Sequent.mk 0 .nil [] (.judgment c)) ?_
      apply congrArg (Call.mk ⟨0, by decide⟩)
      funext i; fin_cases i; rfl
    refine .source ⟨⟨2, by decide⟩, 0, .nil, [], Fin.elim0, hres_pnew.symm, rfl, ?_, fun _ h => by cases h⟩
    change Valid extProgram.root.entry (Motion.applyAt pNewScheme .nil [] Fin.elim0).obligations.checks
    intro c hc
    simp only [Motion.applyAt, pNewScheme, Motion.together, Motion.Tasks.all,
      List.map_nil, List.flatMap_nil, List.append_nil, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact (slots_iff _ _ _ _).mpr ⟨.nil, fun i => Fin.elim0 i⟩ c h1
    · have h2' : c ∈ (Motion.applyAt pNewScheme .nil [] Fin.elim0).result.requirements := h2
      rw [hres_pnew] at h2'
      exact hqPNew_ty c h2'
  let σ : Assignment 1 0 := Fin.cases tmNew Fin.elim0
  have hmor_σ : FormationSensitive.CtxMor (rules extProgram.root.entry) (.snoc .nil tmT) .nil σ := by
    intro i; fin_cases i
    change FormationSensitive.Typing (rules extProgram.root.entry) .nil tmNew (subst σ (rename wk tmT))
    exact typing_New
  let qGo : Query extProgram.root := ⟨0, .nil, [], .step ⟨tmT, tmStart⟩ ⟨tmT, tmNew⟩⟩
  have hqGo_ty : Motion.Typed extProgram.root qGo :=
    (Motion.step_points extProgram.root rfl).mpr ⟨start_formed true, new_formed⟩
  have hGo_cl : extProgram.closed ⟨qGo, hqGo_ty⟩ := by
    refine Program.closed_by_rule ?_
    change Motion.Advance extProgram.root _ qGo
    unfold Motion.Advance
    have heq_p : (callP (.var 0) : Call sig 1).atSub σ = callP tmNew := by
      apply congrArg (Call.mk ⟨0, by decide⟩)
      funext i; fin_cases i; rfl
    have hseq : (⟨0, .nil, [], Motion.Goal.atSub σ (.judgment (callP (.var 0)))⟩ : Query extProgram.root) = qPNew := by
      change Motion.Sequent.mk 0 .nil [] (.judgment ((callP (.var 0)).atSub σ)) = qPNew
      rw [heq_p]; rfl
    refine ⟨_, _, .refl _, ⟨qGo, Motion.observed_step.mpr rfl,
      ⟨⟨1, by decide⟩, 0, .nil, [], σ, rfl, rfl, ?_, ?_⟩⟩, .refl _⟩
    · change Valid extProgram.root.entry (Motion.applyAt goScheme .nil [] σ).obligations.checks
      intro c hc
      simp only [Motion.applyAt, goScheme, Motion.together, Motion.one, Motion.Tasks.all,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at hc
      rcases hc with (h1 | h2) | h3
      · exact (slots_iff _ _ _ _).mpr ⟨.nil, hmor_σ⟩ c h1
      · exact hqGo_ty c h2
      · have h3' : c ∈ (⟨0, .nil, [], Motion.Goal.atSub σ (.judgment (callP (.var 0)))⟩ : Query extProgram.root).requirements := h3
        rw [hseq] at h3'
        exact hqPNew_ty c h3'
    · change ∀ ch ∈ (Motion.applyAt goScheme .nil [] σ).obligations.children, _
      intro ch hch
      simp only [Motion.applyAt, goScheme, Motion.together, Motion.one, Motion.Tasks.all,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hch
      subst ch
      have hseq' : (⟨0, .nil, [], Motion.Goal.atSub σ (.judgment (callP (.var 0)))⟩ : Motion.Sequent sig) = qPNew := hseq
      rw [hseq']
      exact ⟨hqPNew_ty, hPNew_cl⟩
  exact ⟨startState true, newState, .refl _,
    ⟨⟨qGo, hqGo_ty⟩, (extProgram.view_step _ _ _).mpr rfl, hGo_cl⟩, .refl _⟩

theorem new_not_displayEquiv_base (y : baseProgram.State) :
    ¬ (displayGraph extProgram).Equiv (inc.state y) newState := by
  intro heq
  have hdp := (displayEquiv_iff_displayPointRelated_of_no_eq_rules extProgram
    (no_eq_rules true) (no_positions true) (no_services true)).mp heq
  obtain ⟨n, Γ, hs, ks, ea, eb, h1, h2, _, _, hval_rel⟩ := hdp
  have h2' : (⟨0, .nil, [], ⟨tmT, tmNew⟩⟩ : Motion.Point sig) = ⟨n, Γ, ks, eb⟩ := h2
  cases h2'
  let bad : DeclName → Prop := fun c => (rules baseProgram.root.entry).constantType c = none
  have hnew_bad : (rules baseProgram.root.entry).constantType `New = none := by kernel_reflexivity
  have hea_fresh : FreshFree bad ea.value := by
    have hfm := formed_iff.mp y.property
    have hvf : FreshFree bad y.val.endpoint.value := freshFree_of_typing hfm.2.2.typing
    rcases y with ⟨⟨ny, Γy, hsy, ey⟩, _⟩
    have h1' : (⟨ny, expandCtx incOpen.symbols Γy, hsy.map incOpen.call, incOpen.endpoint ey⟩ :
        Motion.Point sig) = ⟨0, .nil, hs, ea⟩ := h1
    have hny : ny = 0 := congrArg Motion.Point.depth h1'
    subst hny
    cases Γy
    cases h1'
    change FreshFree bad (expand (fun name => .const name) ey.value)
    rw [ConstantExpansion.expand_identity]
    exact hvf
  exact allFreshReachable_const
    ((allFreshReachable_iff_related_freshFree (plain true)).mpr ⟨ea.value, hea_fresh, hval_rel⟩)
    hnew_bad

theorem premSynth_not_coversOutgoingAt_displayGraph :
    ¬ CoversOutgoingAt (displayGraph baseProgram) (displayGraph extProgram)
        inc.state (startState false) := by
  intro hcov
  obtain ⟨y, _, heq⟩ := hcov newState (sourceStep_to_displayStep premSynthExt_step_start_new)
  exact new_not_displayEquiv_base y heq

theorem premSynth_not_coversOutgoingAt_sourceGraph :
    ¬ CoversOutgoingAt baseProgram.sourceGraph extProgram.sourceGraph
        inc.state (startState false) := by
  intro hcov
  obtain ⟨y, _, heq⟩ := hcov newState premSynthExt_step_start_new
  exact new_not_displayEquiv_base y (sourceEquiv_to_displayEquiv heq)

/-- In `PremSynth`, every closed empty-assumption derivation of `P(y)` satisfies
`Related y Ok`, so `box(is(point(Ok)))` holds at `Start` on `displayGraph PremSynth`. -/
theorem premSynth_display_box_ok_holds :
    satPoint (displayGraph baseProgram) (.box (.is (okState false))) (startState false) := by
  have hP_ok : ∀ q : baseProgram.Claim, baseProgram.closed q →
      ∀ {n : Nat} {Γ : Context n} {c : Call sig n},
        q.val = ⟨n, Γ, [], .judgment c⟩ → Related baseProgram.root (callArg c) tmOk := by
    let Inv : Query baseProgram.root → Prop := fun q =>
      match q.assumptions, q.goal with
      | [], .judgment c => Related baseProgram.root (callArg c) tmOk
      | _, _ => True
    have hsat : baseProgram.Saturated Inv := by
      refine ⟨?_, ?_⟩
      · intro q _ hadv
        unfold Motion.Advance at hadv
        rcases q with ⟨n, Γ, hs, g⟩
        cases hs with
        | cons _ _ => trivial
        | nil =>
          cases g with
          | judgment c =>
            cases hadv with
            | source inst =>
              obtain ⟨i, m, Δ, ks, σ, heq, _⟩ := inst
              fin_cases i
              · change _ = (Motion.applyAt pOkScheme Δ ks σ).result at heq
                simp only [Motion.applyAt, pOkScheme, Motion.Goal.atSub] at heq
                cases heq
                dsimp only [Inv]
                exact .same tmOk
              · change _ = (Motion.applyAt goScheme Δ ks σ).result at heq
                have hobs := congrArg Motion.observe heq
                simp [Motion.applyAt, goScheme, Motion.Goal.atSub, Motion.observe] at hobs
            | assumption _ _ _ hmem _ => cases hmem
            | structural _ hsep _ => cases hsep
          | _ => trivial
      · intro x use hgrant hprem
        rcases use with ⟨k, center, before, inner, after⟩ | (law | ⟨provider, i, ps⟩) | ⟨fuel | i, r⟩
        · exact (baseProgram.no_permissions (no_positions false) (no_services false) k center inner
            (baseProgram.central hgrant)).elim
        · obtain ⟨_, _, _, hpath, _⟩ := (baseProgram.conversion_iff .modulo x law).mp hgrant
          rcases x with ⟨⟨_, _, hs, g⟩, _⟩
          cases hs <;> cases g <;> trivial
        · obtain ⟨s, hs, _⟩ := (baseProgram.provider_iff .modulo x provider i ps).mp hgrant
          simp [no_services] at hs
        · have hdisp := Program.display_iff.mp hgrant
          have hr := hprem r List.mem_cons_self
          rcases r with ⟨⟨nr, Γr, hsr, gr⟩, _⟩
          rcases x with ⟨qx, _⟩
          obtain ⟨h, ks, ps, rfl, facts, hfields, hall⟩ := Motion.Display.agrees_sound baseProgram.root hdisp
          cases ks with
          | cons _ _ => trivial
          | nil =>
            have hsr_nil : hsr = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
              have := (facts z).mp hz; simp at this
            subst hsr_nil
            cases h with
            | judgment d =>
              cases gr with
              | judgment c =>
                rcases c with ⟨ic, vc⟩
                rcases d with ⟨id, vd⟩
                fin_cases ic; fin_cases id
                dsimp only at hfields
                simp only [Motion.fields, ↓reduceIte, Option.some.injEq] at hfields
                subst ps
                have hmem0 : (vc ⟨0, Nat.zero_lt_one⟩, vd ⟨0, Nat.zero_lt_one⟩) ∈ (forward vc).zip (forward vd) :=
                  FamilyReading.Receiving.Renames.pairs.mpr ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
                exact .trans (.symm (hall _ hmem0)) hr
              | _ => simp [Motion.fields] at hfields
            | _ => trivial
        · obtain ⟨_, _, hctx⟩ := (baseProgram.congruence_iff .modulo x r i).mp hgrant
          rcases x with ⟨⟨_, _, hs, g⟩, _⟩
          cases hs <;> cases g <;> trivial
    intro q hcl n Γ c hq_eq
    have hinv := hcl Inv nofun hsat.1 hsat.2
    rw [hq_eq] at hinv
    exact hinv
  intro y hstep
  obtain ⟨q0, l, r, hobs0, hinst0, hdpL, hdpR⟩ :=
    displayStep_witness_of_no_eq_rules baseProgram (no_eq_rules false) (no_positions false)
      (no_services false) hstep
  obtain ⟨i, m, Δ, ks, σ, hq0_eq, hwait, hvalid, hchildren⟩ := hinst0
  obtain ⟨n, Γ, hs, hs', ea, eb, h1, h2, facts, _, _⟩ := hdpL
  have h1' : (⟨0, .nil, [], ⟨tmT, tmStart⟩⟩ : Motion.Point sig) = ⟨n, Γ, hs, ea⟩ := h1
  cases h1'
  have hs'_nil : hs' = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
    cases (facts z).mpr hz
  subst hs'_nil
  fin_cases i
  · rw [hq0_eq] at hobs0
    change Motion.observe (Motion.applyAt pOkScheme Δ ks σ).result = _ at hobs0
    simp only [Motion.applyAt, pOkScheme, Motion.Goal.atSub, Motion.observe] at hobs0
    cases hobs0
  · rw [hq0_eq] at hobs0
    have hgo : ∀ (σ' : Assignment 1 m),
        Motion.observe (Motion.applyAt goScheme Δ ks σ').result = .step l.val r.val →
        (∀ q ∈ (Motion.applyAt goScheme Δ ks σ').obligations.children,
          ∃ ht, baseProgram.closed ⟨q, ht⟩) →
        (displayGraph baseProgram).Equiv y (okState false) := by
      intro σ' hobs' hch'
      simp only [Motion.applyAt, goScheme, Motion.Goal.atSub, Endpoint.atSub,
        subst, tmT, tmStart, Motion.observe] at hobs'
      obtain ⟨hl_eq', hr_eq'⟩ := PathPremises.Shape.step.inj hobs'
      have hl_eq : l.val = ⟨m, Δ, ks, ⟨tmT, tmStart⟩⟩ := hl_eq'.symm
      have hr_eq : r.val = ⟨m, Δ, ks, ⟨tmT, σ' 0⟩⟩ := hr_eq'.symm
      have h2' := hl_eq.symm.trans h2
      cases h2'
      have hprem_closed : ∃ htP, baseProgram.closed ⟨⟨0, .nil, [], .judgment ((callP (.var 0)).atSub σ')⟩, htP⟩ :=
        hch' ⟨0, .nil, [], .judgment ((callP (.var 0)).atSub σ')⟩ (by
          simp [Motion.applyAt, goScheme, Motion.together, Motion.one, Motion.Tasks.all, Motion.Goal.atSub]; rfl)
      obtain ⟨htP, hclP⟩ := hprem_closed
      have hrel_ok : Related baseProgram.root (σ' 0) tmOk := by
        have h := hP_ok ⟨_, htP⟩ hclP rfl
        exact h
      have hr_dp : DisplayPointRelated baseProgram r (okState false) :=
        ⟨0, .nil, [], [], ⟨tmT, σ' 0⟩, ⟨tmT, tmOk⟩, hr_eq, rfl, fun _ => Iff.rfl, .same tmT, hrel_ok⟩
      exact displayPointRelated_to_displayEquiv
        (displayPointRelated_trans (displayPointRelated_symm hdpR) hr_dp)
    exact hgo σ hobs0 hchildren

/-- Meanwhile in `PremSynthExt`, `box(is(point(Ok)))` FAILS at `Start` because
`P(New)` synthesizes `Start ~> New`. -/
theorem premSynthExt_display_box_ok_fails :
    ¬ satPoint (displayGraph extProgram)
        (.box (.is (inc.state (okState false))))
        (inc.state (startState false)) := by
  intro hbox
  have heq := hbox newState (sourceStep_to_displayStep premSynthExt_step_start_new)
  exact new_not_displayEquiv_base (okState false) ((displayGraph extProgram).equations.iseqv.symm heq)

end PremSynth

end HiddenFreshSymbols

end Controls

end Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth
