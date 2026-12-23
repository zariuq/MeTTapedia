module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.LocalModalTransport
public import Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth
public import Mettapedia.GSLT.Compilation.Correctness.Observations.CheckedCoverage
public import Mettapedia.GSLT.Compilation.Correctness.Observations.FrameChoices
public import Mettapedia.GSLT.Compilation.Correctness.Observations.CollectionRetypes
public import Mettapedia.GSLT.Compilation.Correctness.Families.DisplayRoutes
public import Mettapedia.GSLT.Compilation.Correctness.Families.ModalQuestions
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# Declaration-driven modal observation transport on `displayGraph`

This module derives localized, polarity-sensitive modal observation transport on
`Observations.ConservativeGrowth.displayGraph` directly from concrete authored
declarations, bridging `LocalModal.transport_point` and live Transform execution
(`Frames.Observation.modal .declared`) without inspecting runtime receipts or logs.

## Main components

1. **`KeepsDisplays` and global declaration discharges on `displayGraph`:**
   `KeepsDisplays a` preserves `DisplayPointRelated` (and preserves `(displayGraph A).Equiv`
   given `Positive.Preserves a R` or an equation-, position-, and service-free source).
   - `Receiving.openAt` (including reordered argument positions via `PositionFrames`)
     discharges `KeepsDisplays` and global `PreservesStepsAt` on `displayGraph`.
   - `CheckedCoverage.Reversible.check` (checked inverse) discharges full
     bidirectional `displayGraph` agreement (`PreservesStepsAt`, `CoversOutgoingAt`,
     and equality reflection) for renamings and argument permutations.
2. **Display-closed local bounds and invariants (`DisplayBound`, `DisplayInvariant`):**
   Lifting `MovementBounds.Bound` and `DependentMovementInvariantCheck.Invariant`
   across all five branches of `Program.grants` (contextual positions, path-from-equation,
   services, `Motion.Display.agrees`, and `equationContext`) and `DisplayPointRelated`.
   - Handles languages with equations, declared judgments/inferences, apartness (`x /= y`),
     freshness (`a # p`), collections, and non-injective interpretations.
   - Derives local `CoversOutgoingAt` (including vacuous dead-target coverage when
     `ends` is empty), localized `PreservesStepsAt` (even when other rules are erased
     or freshness/apartness collapses elsewhere), localized equality reflection, and exact
     negative obstructions (erased step, expanded step, collapsed freshness / equality
     reflection, and uncovered successor growth).
3. **Polarity-sensitive master theorem and live Transform execution bridge:**
   Separates the exact minimal hypotheses required for positive/negative signs and
   existential/universal/mixed fragments, and transfers directly to live Transform
   execution via `Frames.Observation.execution`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Observations.DeclaredModal

open Mettapedia.GSLT
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
  (ActionOf Hop openAt open_displays maps_step maps_open KeepsDisplays DisplayAction)
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Installation (identityAt)
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.GSLT.Compilation.Correctness.Observations.LocalModal
open Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth
  (DisplayPointRelated displayGraph displayPointRelated_refl displayPointRelated_symm
   displayPointRelated_trans sourceEquiv_to_displayEquiv displayPointRelated_to_displayEquiv
   sourceStep_to_displayStep)
open Motion (Query Endpoint Point AtPoint observe)
open Motion.Display (Related agrees_iff agrees_sound agrees_complete related_iff)
open Relation (EqvGen)

/-! ## Section 1: `KeepsDisplays` and declaration discharges on `displayGraph` -/

section DisplayMaps

variable {A B C : Program} {a : ActionOf A B} {h : Hop} {k : Nat}

theorem keepsDisplays_displayStep (keeps : KeepsDisplays a)
    (maps : Positive.Preserves a (.one B)) {x y : A.State} (go : (displayGraph A).Step x y) :
    (displayGraph B).Step (a.state x) (a.state y) := by
  obtain ⟨u, v, hxu, hedge, hvy⟩ := go
  have hstep_src : A.sourceGraph.Step u v := ⟨u, v, .refl _, hedge, .refl _⟩
  have hstep_dst : B.sourceGraph.Step (a.state u) (a.state v) := maps.step hstep_src
  obtain ⟨u', v', hu', hedge', hv'⟩ := sourceStep_to_displayStep hstep_dst
  exact ⟨u', v',
    .trans _ _ _ (keeps.equation maps hxu) hu',
    hedge',
    .trans _ _ _ hv' (keeps.equation maps hvy)⟩

theorem keepsDisplays_preservesStepsAt (keeps : KeepsDisplays a) (maps : Positive.Preserves a (.one B))
    (x : A.State) :
    PreservesStepsAt (displayGraph A) (displayGraph B) a.state x :=
  fun _ hstep => keepsDisplays_displayStep keeps maps hstep

theorem keepsDisplays_of_openAt (read : Receiving.action h A B = some a.val) (yes : openAt a h k) :
    KeepsDisplays a :=
  fun x y shown => open_displays read yes x y shown

theorem keepsDisplays_of_displayAction (hdisp : DisplayAction a)
    (hplain : Motion.Display.plainTerms A.root) : KeepsDisplays a :=
  fun x y shown => hdisp.display hplain x y shown

/-- On any equation-free, position-free, service-free source program, `KeepsDisplays a`
alone preserves `(displayGraph A).Equiv` — no global `Positive.Route` is needed. This
enables localized modal transport on maps that collapse freshness/apartness or erase rules elsewhere. -/
theorem keepsDisplays_displayEquiv_of_noEq (keeps : KeepsDisplays a)
    (hnoEq : ∀ (i : A.root.Index) (ty u v : Term (A.root.atIndex i).size),
      (A.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions A.source = []) (hnoSvc : A.services = [])
    {x y : A.State} (same : (displayGraph A).Equiv x y) :
    (displayGraph B).Equiv (a.state x) (a.state y) := by
  change EqvGen _ x y at same
  induction same with
  | rel u v e =>
    rcases e with hsrc | hdisp
    · change EqvGen (PathConversion.equation A.view A.closed) u v at hsrc
      induction hsrc with
      | rel s t h =>
        obtain ⟨q, law, proof⟩ := h
        have hobs := (A.view_equation q s t).mp law
        rcases q with ⟨⟨n, Γ, hs, g⟩, hq⟩
        cases g with
        | equation ty lhs rhs =>
          obtain ⟨hs', ht'⟩ := PathPremises.Shape.equation.inj hobs
          have hrel := ConservativeGrowth.eq_is_displayRelated_of_no_eq_rules A hnoEq hnoPos hnoSvc
            ⟨⟨n, Γ, hs, .equation ty lhs rhs⟩, hq⟩ proof rfl
          exact displayPointRelated_to_displayEquiv (keeps.point
            ⟨n, Γ, hs, hs, ⟨ty, lhs⟩, ⟨ty, rhs⟩, hs'.symm, ht'.symm, fun _ => Iff.rfl, .same ty, hrel⟩)
        | _ => cases hobs
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
    · exact displayPointRelated_to_displayEquiv (keeps.point hdisp)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

/-- Every map passing `Receiving.openAt` (including reordered argument positions
certified by `PositionFrames`) preserves single steps globally on `displayGraph`. -/
theorem openAt_display_preservesStepsAt (read : Receiving.action h A B = some a.val)
    (yes : openAt a h k) (x : A.State) :
    PreservesStepsAt (displayGraph A) (displayGraph B) a.state x :=
  keepsDisplays_preservesStepsAt (keepsDisplays_of_openAt read yes) (Positive.atScale (maps_step read yes)) x

private theorem reread_displayEquiv_fwd (P : Program) (g : Motion.Advice)
    (hok : Receiving.Installation.agrees P g) {u v : P.State}
    (heq : (displayGraph P).Equiv u v) :
    (displayGraph (Receiving.Installation.reread P g hok)).Equiv u v := by
  change EqvGen _ u v at heq
  induction heq with
  | rel s t rel =>
    rcases rel with hsrc | hdisp
    · exact sourceEquiv_to_displayEquiv ((Receiving.Installation.observations P g hok s t).2.mp hsrc)
    · obtain ⟨n, Γ, hs, ks, e, e', hsx, hty, facts, htyRel, hvalRel⟩ := hdisp
      exact displayPointRelated_to_displayEquiv
        ⟨n, Γ, hs, ks, e, e', hsx, hty, facts,
         Receiving.Installation.preservesRelated P g hok htyRel,
         Receiving.Installation.preservesRelated P g hok hvalRel⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

private theorem reread_displayEquiv {f : Motion.Advice} (ok : Receiving.Installation.agrees A f)
    {x y : A.State} :
    (displayGraph A).Equiv x y ↔ (displayGraph (Receiving.Installation.reread A f ok)).Equiv x y := by
  refine ⟨reread_displayEquiv_fwd A f ok, fun heq => ?_⟩
  exact reread_displayEquiv_fwd (Receiving.Installation.reread A f ok) A.root.advice A.root.installed heq

private theorem reread_displayStep_fwd (P : Program) (g : Motion.Advice)
    (hok : Receiving.Installation.agrees P g) {u v : P.State}
    (hstep : (displayGraph P).Step u v) :
    (displayGraph (Receiving.Installation.reread P g hok)).Step u v := by
  obtain ⟨l, r, hxl, hedge, hry⟩ := hstep
  have hsrc : P.sourceGraph.Step l r := ⟨l, r, .refl _, hedge, .refl _⟩
  have hdst : (Receiving.Installation.reread P g hok).sourceGraph.Step l r :=
    (Receiving.Installation.observations P g hok l r).1.mp hsrc
  obtain ⟨l', r', hl', hedge', hr'⟩ := sourceStep_to_displayStep hdst
  exact ⟨l', r',
    .trans _ _ _ (reread_displayEquiv_fwd P g hok hxl) hl',
    hedge',
    .trans _ _ _ hr' (reread_displayEquiv_fwd P g hok hry)⟩

private theorem reread_displayStep {f : Motion.Advice} (ok : Receiving.Installation.agrees A f)
    {x y : A.State} :
    (displayGraph A).Step x y ↔ (displayGraph (Receiving.Installation.reread A f ok)).Step x y := by
  refine ⟨reread_displayStep_fwd A f ok, fun hstep => ?_⟩
  exact reread_displayStep_fwd (Receiving.Installation.reread A f ok) A.root.advice A.root.installed hstep

/-- Full bidirectional `displayGraph` agreement derived from `CheckedCoverage.Reversible.check`
(covering renamings and argument permutations with a declared inverse). -/
theorem reversible_display_agreement {back : Hop → List Hop}
    (read : Receiving.action h A B = some a.val)
    (yes : Reversible.check back a h k) :
    KeepsDisplays a ∧
    (∀ x y : A.State, (displayGraph A).Equiv x y ↔ (displayGraph B).Equiv (a.state x) (a.state y)) ∧
    (∀ x : A.State, PreservesStepsAt (displayGraph A) (displayGraph B) a.state x) ∧
    (∀ x : A.State, CoversOutgoingAt (displayGraph A) (displayGraph B) a.state x) := by
  rcases Bool.or_eq_true_iff.mp yes with same | supplied
  · have hkeep : KeepsDisplays a := fun x y shown =>
      Receiving.Installation.same_displays read same x y shown
    obtain ⟨⟨⟨_, kept⟩, all⟩, sameInst⟩ := (by
      simpa only [identityAt, Bool.and_eq_true] using same :
        ((h.actions.isEmpty = true ∧ Receiving.keepsSymbols a = true) ∧
          Receiving.Installation.ports a = true) ∧ Receiving.Installation.same A B = true)
    have sym := Receiving.unchanged read kept
    obtain ⟨f, ok, rfl⟩ : ∃ f, ∃ ok : Receiving.Installation.agrees A f,
        B = Receiving.Installation.reread A f ok :=
      ⟨_, _, Receiving.Installation.replace A B sameInst⟩
    have id_eq : a.val = OpenAction.identity A.root.judgments :=
      OpenAction.ext _ (congrFun sym) fun i =>
        Receiving.Installation.ports_eq i _
          (of_decide_eq_true (List.all_eq_true.mp all i (List.mem_finRange i)))
    have state_eq (x : A.State) : a.state x = x := by
      let q := reflClaim A x
      have back : a.claim q = q := Subtype.ext (by
        change a.val.sequent q.val = q.val
        rw [id_eq]
        exact OpenAction.identity_sequent q.val)
      have change := Positive.maps_equation a q _ _ (reflClaim_observe A x)
      rw [back] at change
      have obs : observe q.val = .equation x.val x.val := reflClaim_observe A x
      exact Subtype.ext (PathPremises.Shape.equation.inj (change.symm.trans obs)).1
    refine ⟨hkeep, fun x y => ?_, fun x y hxy => ?_, fun x y' hxy' => ?_⟩
    · erw [state_eq x, state_eq y]
      exact reread_displayEquiv ok
    · erw [state_eq x, state_eq y]
      exact (reread_displayStep ok).mp hxy
    · erw [state_eq x] at hxy'
      exact ⟨y', (reread_displayStep ok).mpr hxy', by erw [state_eq y']; exact .refl _⟩
  · obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp supplied
    obtain ⟨g, _, found⟩ := List.any_eq_true.mp rest
    obtain ⟨b, typed, ok⟩ := (Option.any_eq_true ..).mp found
    obtain ⟨⟨second, left⟩, right⟩ := (by
      simp only [Bool.and_eq_true] at ok
      exact ok : (openAt b g k ∧ Reversible.inverse a b) ∧ Reversible.inverse b a)
    have hka := keepsDisplays_of_openAt read first
    have hkb := keepsDisplays_of_openAt (Receiving.atRank_iff.mp typed).1 second
    have hpa : Positive.Preserves a (.one B) := Positive.atScale (maps_step read first)
    have hpb : Positive.Preserves b (.one A) :=
      Positive.atScale (maps_step (Receiving.atRank_iff.mp typed).1 second)
    refine ⟨hka, fun x y => ⟨hka.equation hpa, fun hxy => ?_⟩,
      keepsDisplays_preservesStepsAt hka hpa, fun x y' hstep => ?_⟩
    · have hback := hkb.equation hpb hxy
      rwa [Reversible.undo left x, Reversible.undo left y] at hback
    · have hback := keepsDisplays_displayStep hkb hpb hstep
      rw [Reversible.undo left x] at hback
      exact ⟨b.state y', hback, by rw [Reversible.undo right y']; exact .refl _⟩

end DisplayMaps

/-! ## Section 2: Display-closed local step bounds and equivalence invariants -/

section DisplayBoundsAndInvariants

/-- Two judgment calls in the same context are display-related when they share
the same judgment index and their argument terms are pairwise `Related`. -/
def CallDisplayRelated {n : Nat} (T : Motion.Theory)
    (c d : Call T.judgments n) : Prop :=
  ∃ h : c.index = d.index,
    ∀ i : Fin (T.judgments.get c.index).count,
      Related T (c.values i) (d.values (i.cast (by rw [h])))

/-- A point predicate respects `DisplayPointRelated`-style display changes:
assumption-set equivalence and `Related` endpoint sort and value. -/
def DisplayRespects (P : Program) (S : Point P.root.judgments → Prop) : Prop :=
  ∀ {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
    {a b : Endpoint n},
    (∀ c, c ∈ hs ↔ c ∈ ks) →
    Related P.root a.type b.type →
    Related P.root a.value b.value →
    (S ⟨n, Γ, hs, a⟩ ↔ S ⟨n, Γ, ks, b⟩)

/-- A request predicate respects assumption-set equivalence and `CallDisplayRelated`. -/
def RequestDisplayRespects (P : Program) (D : Request P.root.judgments → Prop) : Prop :=
  ∀ {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
    {c d : Call P.root.judgments n},
    (∀ a, a ∈ hs ↔ a ∈ ks) →
    CallDisplayRelated P.root c d →
    (D ⟨n, Γ, hs, c⟩ ↔ D ⟨n, Γ, ks, d⟩)

private theorem callDisplayRelated_of_zip {n : Nat} {T : Motion.Theory}
    {c d : Call T.judgments n} (hidx : c.index = d.index)
    (hall : ∀ p ∈ (forward c.values).zip (forward d.values), Related T p.1 p.2) :
    CallDisplayRelated T c d := by
  rcases c with ⟨ic, vc⟩
  rcases d with ⟨id, vd⟩
  dsimp only at hidx hall ⊢
  subst hidx
  refine ⟨rfl, fun i => ?_⟩
  have hmem : (vc i, vd i) ∈ (forward vc).zip (forward vd) := by
    rw [List.mem_iff_getElem]
    have hlt : i.rev.val < (T.judgments.get ic).count := i.rev.isLt
    refine ⟨i.rev.val, by simp only [List.length_zip, forward, List.length_ofFn, min_self]; exact hlt, ?_⟩
    have hrev : (⟨i.rev.val, hlt⟩ : Fin (T.judgments.get ic).count).rev = i := by
      ext
      simp [Fin.rev]
      omega
    simp only [List.getElem_zip, forward, List.getElem_ofFn, hrev]
  exact hall (vc i, vd i) hmem

/-- Uniform permit predicate for a one-step movement bound. -/
def BoundPermits {P : Program}
    (starts ends : Point P.root.judgments → Prop)
    (denied : Request P.root.judgments → Prop) (q : Query P.root) : Prop :=
  match observe q with
  | .step x y => starts x → ends y
  | .equation x y => (starts x ↔ starts y) ∧ (ends x ↔ ends y)
  | .path _ _ => True
  | .ordinary =>
    match q.goal with
    | .judgment j => ¬ denied ⟨q.depth, q.context, q.assumptions, j⟩
    | .apart _ _ _ | .absent _ _ => Motion.separated q = true
    | _ => True

/-- A display-closed one-step movement bound on a contextual `Program`.
Unlike literal `Motion.Bound`, its `starts`, `ends`, and `denied` predicates
are invariant under `DisplayPointRelated` and `Motion.Display.agrees`, so
the resulting bound transfers directly to `displayGraph P` and handles all
five branches of `Program.grants` (with path-from-equation and `Display.agrees`
discharged automatically). -/
structure DisplayBound (P : Program) where
  starts : Point P.root.judgments → Prop
  ends : Point P.root.judgments → Prop
  denied : Request P.root.judgments → Prop
  starts_display : DisplayRespects P starts
  ends_display : DisplayRespects P ends
  denied_display : RequestDisplayRespects P denied
  no_denied_hyp : ∀ q, denied q → q.goal ∉ q.assumptions
  sites_safe : ∀ (i : P.root.Index) {n : Nat} (Γ : Context n)
    (hs : List (Call P.root.judgments n)) (σ : Assignment (P.root.atIndex i).size n),
    let f := Motion.applyAt (P.root.atIndex i) Γ hs σ
    f.obligations.waiting = [] →
    (∀ c ∈ f.obligations.children, BoundPermits (P := P) starts ends denied c) →
    BoundPermits (P := P) starts ends denied f.result
  positions_safe : ∀ x use, P.permits x use →
    (∀ y ∈ P.premises (.inl use), BoundPermits (P := P) starts ends denied y.val) →
    BoundPermits (P := P) starts ends denied x.val
  services_safe : ∀ x prov i ps, P.allows .modulo x (.inr (.inl (.inr (prov, i, ps)))) →
    (∀ y ∈ ps, BoundPermits (P := P) starts ends denied y.val) →
    BoundPermits (P := P) starts ends denied x.val
  eqCong_safe : ∀ x i inner, P.allows .modulo x (.inr (.inr (.inr i, inner))) →
    P.closed x →
    BoundPermits (P := P) starts ends denied inner.val →
    BoundPermits (P := P) starts ends denied x.val

namespace DisplayBound

variable {P : Program} (c : DisplayBound P)

abbrev Permits (q : Query P.root) : Prop :=
  BoundPermits (P := P) c.starts c.ends c.denied q

theorem conversion {x y : Point P.root.judgments}
    (chain : EqvGen (PathConversion.equation observe c.Permits) x y) :
    (c.starts x ↔ c.starts y) ∧ (c.ends x ↔ c.ends y) := by
  induction chain with
  | rel a b h =>
    obtain ⟨q, law, ok⟩ := h
    simpa only [Permits, BoundPermits, law] using ok
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ f g => exact ⟨f.1.trans g.1, f.2.trans g.2⟩

theorem display_agrees {fuel : Nat} {orig target : Query P.root}
    (ok : Motion.Display.agrees P.root fuel orig target) (h : c.Permits orig) :
    c.Permits target := by
  obtain ⟨g, ks, ps, rfl, facts, hfields, hrel⟩ := agrees_sound P.root ok
  rcases orig with ⟨n, Γ, hs, g₀⟩
  dsimp only at facts hfields hrel h ⊢
  cases g₀ with
  | step x y =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
    rename_i u v
    have hxt : Related P.root x.type u.type := hrel (x.type, u.type) (by simp)
    have hxv : Related P.root x.value u.value := hrel (x.value, u.value) (by simp)
    have hyt : Related P.root y.type v.type := hrel (y.type, v.type) (by simp)
    have hyv : Related P.root y.value v.value := hrel (y.value, v.value) (by simp)
    intro hstart
    exact (c.ends_display facts hyt hyv).mp (h ((c.starts_display facts hxt hxv).mpr hstart))
  | equation t x y =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
    rename_i t' u v
    have htt : Related P.root t t' := hrel (t, t') (by simp)
    have hxu : Related P.root x u := hrel (x, u) (by simp)
    have hyv : Related P.root y v := hrel (y, v) (by simp)
    have hs1 := c.starts_display (Γ := Γ) (a := ⟨t, x⟩) (b := ⟨t', u⟩) facts htt hxu
    have hs2 := c.starts_display (Γ := Γ) (a := ⟨t, y⟩) (b := ⟨t', v⟩) facts htt hyv
    have he1 := c.ends_display (Γ := Γ) (a := ⟨t, x⟩) (b := ⟨t', u⟩) facts htt hxu
    have he2 := c.ends_display (Γ := Γ) (a := ⟨t, y⟩) (b := ⟨t', v⟩) facts htt hyv
    exact ⟨hs1.symm.trans (h.1.trans hs2), he1.symm.trans (h.2.trans he2)⟩
  | path x y =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
    trivial
  | judgment j =>
    cases g <;> try (dsimp only [Motion.fields] at hfields; cases hfields)
    rename_i j'
    dsimp only [Motion.fields] at hfields
    split at hfields
    · rename_i hidx
      cases Option.some.inj hfields
      have hcd := callDisplayRelated_of_zip hidx hrel
      intro hden
      exact h ((c.denied_display facts hcd).mpr hden)
    · cases hfields
  | apart _ _ _ =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
  | absent _ _ =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)

theorem holds {q : P.Claim} (proof : P.closed q) : c.Permits q.val := by
  refine Program.closed_induction (M := fun r => c.Permits r.val) ?_ ?_ proof
  · rintro ⟨q₀, hq₀⟩ adv
    have adv' := Motion.advance_mono P.root (fun _ ⟨_, _, hm⟩ => hm) adv
    unfold Motion.Advance at adv'
    cases seen : observe q₀ with
    | path _ _ => simp [Permits, BoundPermits, seen]
    | ordinary | equation =>
      rw [seen] at adv'
      cases adv' with
      | source inst =>
        obtain ⟨i, n, Γ, hs, σ, heq, hwait, _, hch⟩ := inst
        rw [heq]
        exact c.sites_safe i Γ hs σ hwait hch
      | assumption Δ us j mem _ =>
        intro hden
        exact c.no_denied_hyp ⟨_, Δ, us, j⟩ hden mem
      | structural _ sep _ =>
        rcases q₀ with ⟨_, _, _, g⟩
        cases g <;> first | exact sep | cases sep
      | conversion Δ us a u v _ chain =>
        exact c.conversion chain
    | step u v =>
      rw [seen] at adv'
      obtain ⟨a, b, left, ⟨q', hedge, inst⟩, right⟩ := adv'
      obtain ⟨i, n, Γ, hs, σ, rfl, hwait, _, hch⟩ := inst
      have hinst := c.sites_safe i Γ hs σ hwait hch
      unfold PathPremises.step at hedge
      split at hedge <;> try contradiction
      rename_i hobs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hedge)
      simp only [Permits, BoundPermits, seen, hobs'] at hinst ⊢
      exact fun hu => (c.conversion right).2.mp (hinst ((c.conversion left).1.mp hu))
  · intro x use hgrant hprem
    rcases use with pos | (law | ⟨prov, idx, ps⟩) | ⟨fuel | idx, inner⟩
    · exact c.positions_safe x pos hgrant (fun y hy => (hprem y hy).2)
    · obtain ⟨_, a, b, hobs, _⟩ := (P.conversion_iff .modulo x law).mp hgrant
      simp [Permits, BoundPermits, hobs]
    · exact c.services_safe x prov idx ps hgrant (fun y hy => (hprem y hy).2)
    · exact c.display_agrees (Program.display_iff.mp hgrant) (hprem inner List.mem_cons_self).2
    · have hclosed_x : P.closed x :=
        Program.closed_by_use hgrant (fun y hy => by
          cases List.mem_singleton.mp hy
          exact (hprem inner List.mem_cons_self).1)
      exact c.eqCong_safe x idx inner hgrant hclosed_x (hprem inner List.mem_cons_self).2

theorem sourceEquiv {x y : P.State} (heq : P.sourceGraph.Equiv x y) :
    (c.starts x.val ↔ c.starts y.val) ∧ (c.ends x.val ↔ c.ends y.val) := by
  apply c.conversion
  change EqvGen (PathConversion.equation P.view P.closed) x y at heq
  induction heq with
  | rel a b h =>
    obtain ⟨q, law, proof⟩ := h
    exact .rel _ _ ⟨q.val, (P.view_equation q a b).mp law, c.holds proof⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem displayEquiv {x y : P.State} (heq : (displayGraph P).Equiv x y) :
    (c.starts x.val ↔ c.starts y.val) ∧ (c.ends x.val ↔ c.ends y.val) := by
  change EqvGen _ x y at heq
  induction heq with
  | rel a b h =>
    rcases h with hsrc | hdisp
    · exact c.sourceEquiv hsrc
    · obtain ⟨n, Γ, hs, ks, ea, eb, ha, hb, facts, hty, hval⟩ := hdisp
      rw [ha, hb]
      exact ⟨c.starts_display facts hty hval, c.ends_display facts hty hval⟩
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih jh => exact ⟨ih.1.trans jh.1, ih.2.trans jh.2⟩

/-- Core upper-bound theorem on `displayGraph`: every outgoing display-graph step
from a state in `starts` lands in `ends`. -/
theorem displayStep {x y : P.State} (hx : c.starts x.val) (hstep : (displayGraph P).Step x y) :
    c.ends y.val := by
  obtain ⟨a, b, hxa, ⟨q, hview, hclosed⟩, hby⟩ := hstep
  have hobs := (P.view_step q a b).mp hview
  have hperm := c.holds hclosed
  simp only [Permits, BoundPermits, hobs] at hperm
  exact (c.displayEquiv hby).2.mp (hperm ((c.displayEquiv hxa).1.mp hx))

/-- Dead-state corollary: if `ends` is empty and `x ∈ starts`, then `x` has NO
outgoing steps in `displayGraph P`. -/
theorem dead (hempty : ∀ y, ¬ c.ends y) {x : P.State} (hx : c.starts x.val) :
    ∀ y, ¬ (displayGraph P).Step x y :=
  fun y hstep => hempty y.val (c.displayStep hx hstep)

/-- A denied judgment is never provable in `P.closed`. -/
theorem not_closed_denied {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {j : Call P.root.judgments n} (htyped : Motion.Typed P.root ⟨n, Γ, hs, .judgment j⟩)
    (hden : c.denied ⟨n, Γ, hs, j⟩) :
    ¬ P.closed ⟨⟨n, Γ, hs, .judgment j⟩, htyped⟩ :=
  fun hclosed => c.holds hclosed hden

/-- Declaration-driven outgoing coverage on `displayGraph` at a single point `x`. -/
theorem coversOutgoingAt {A : Program} (a : ActionOf A P) {x : A.State}
    (hx : c.starts (a.state x).val)
    (hlift : ∀ y' : P.State, c.ends y'.val →
      ∃ y : A.State, (displayGraph A).Step x y ∧ (displayGraph P).Equiv (a.state y) y') :
    CoversOutgoingAt (displayGraph A) (displayGraph P) a.state x :=
  fun y' hstep => hlift y' (c.displayStep hx hstep)

/-- Dead-target outgoing coverage on `displayGraph`: if the target state `a.state x`
has no outgoing steps (certified by `c.ends` empty), `CoversOutgoingAt` holds vacuously
even when `a` erases source steps or collapses freshness/apartness. -/
theorem dead_coversOutgoingAt {A : Program} (a : ActionOf A P) {x : A.State}
    (hempty : ∀ y, ¬ c.ends y) (hx : c.starts (a.state x).val) :
    CoversOutgoingAt (displayGraph A) (displayGraph P) a.state x :=
  fun y' hstep => False.elim (c.dead hempty hx y' hstep)

/-- Dead-target negative diamond obstruction: no `◇ φ` can hold at a dead state. -/
theorem dead_not_dia (hempty : ∀ y, ¬ c.ends y) {x : P.State} (hx : c.starts x.val)
    (φ : PointFormula (displayGraph P)) :
    ¬ satPoint (displayGraph P) (LocalFormula.dia φ) x := by
  rintro ⟨y, hstep, _⟩
  exact c.dead hempty hx y hstep

/-- Dead-target positive box truth: every `□ φ` holds vacuously at a dead state. -/
theorem dead_box (hempty : ∀ y, ¬ c.ends y) {x : P.State} (hx : c.starts x.val)
    (φ : PointFormula (displayGraph P)) :
    satPoint (displayGraph P) (LocalFormula.box φ) x :=
  fun y hstep => False.elim (c.dead hempty hx y hstep)

/-- Localized step preservation at `x` from a source `DisplayBound`:
even when `a` does NOT preserve all rules globally (e.g. erases other rules or
collapses freshness/apartness elsewhere), if every source target in `c.ends` has a corresponding
target step from `a.state x`, then `PreservesStepsAt` holds at `x`. -/
theorem local_preservesStepsAt {B : Program} (a : ActionOf P B) {x : P.State}
    (hx : c.starts x.val)
    (hsend : ∀ y : P.State, c.ends y.val → (displayGraph B).Step (a.state x) (a.state y)) :
    PreservesStepsAt (displayGraph P) (displayGraph B) a.state x :=
  fun y hstep => hsend y (c.displayStep hx hstep)

/-- Localized step preservation via a finite list of source target representatives:
useful when `c.ends` bounds outgoing steps up to `(displayGraph P).Equiv`. -/
theorem local_preservesStepsAt_reps {B : Program} (a : ActionOf P B)
    (keeps : KeepsDisplays a) {R : Program.Reading B} (maps : Positive.Preserves a R)
    {x : P.State} (hx : c.starts x.val)
    (ys : List P.State)
    (hcover : ∀ y : P.State, c.ends y.val → ∃ z ∈ ys, (displayGraph P).Equiv z y)
    (hsteps : ∀ z ∈ ys, (displayGraph B).Step (a.state x) (a.state z)) :
    PreservesStepsAt (displayGraph P) (displayGraph B) a.state x := by
  intro y hstep
  obtain ⟨z, hmem, hzy⟩ := hcover y (c.displayStep hx hstep)
  exact (displayGraph B).rewrites_resp_right (hsteps z hmem) (keeps.equation maps hzy)

end DisplayBound

/-- Uniform permit predicate for a display-closed equivalence-and-step invariant. -/
def InvPermits {P : Program}
    (region : Point P.root.judgments → Prop)
    (excluded : Request P.root.judgments → Prop) (q : Query P.root) : Prop :=
  match observe q with
  | .step x y | .path x y => region x → region y
  | .equation x y => region x ↔ region y
  | .ordinary =>
    match q.goal with
    | .judgment j => ¬ excluded ⟨q.depth, q.context, q.assumptions, j⟩
    | .apart _ _ _ | .absent _ _ => Motion.separated q = true
    | _ => True

/-- A display-closed equivalence-and-step invariant on a contextual `Program`,
certifying non-equivalence (`¬ (displayGraph P).Equiv x y`) and non-reachability
directly from declarations across all five branches of `Program.grants`. -/
structure DisplayInvariant (P : Program) where
  region : Point P.root.judgments → Prop
  excluded : Request P.root.judgments → Prop
  region_display : DisplayRespects P region
  excluded_display : RequestDisplayRespects P excluded
  no_excluded_hyp : ∀ q, excluded q → q.goal ∉ q.assumptions
  sites_safe : ∀ (i : P.root.Index) {n : Nat} (Γ : Context n)
    (hs : List (Call P.root.judgments n)) (σ : Assignment (P.root.atIndex i).size n),
    let f := Motion.applyAt (P.root.atIndex i) Γ hs σ
    f.obligations.waiting = [] →
    (∀ c ∈ f.obligations.children, InvPermits (P := P) region excluded c) →
    InvPermits (P := P) region excluded f.result
  positions_safe : ∀ x use, P.permits x use →
    (∀ y ∈ P.premises (.inl use), InvPermits (P := P) region excluded y.val) →
    InvPermits (P := P) region excluded x.val
  services_safe : ∀ x prov i ps, P.allows .modulo x (.inr (.inl (.inr (prov, i, ps)))) →
    (∀ y ∈ ps, InvPermits (P := P) region excluded y.val) →
    InvPermits (P := P) region excluded x.val
  eqCong_safe : ∀ x i inner, P.allows .modulo x (.inr (.inr (.inr i, inner))) →
    InvPermits (P := P) region excluded inner.val →
    InvPermits (P := P) region excluded x.val

namespace DisplayInvariant

variable {P : Program} (I : DisplayInvariant P)

abbrev Permits (q : Query P.root) : Prop :=
  InvPermits (P := P) I.region I.excluded q

theorem conversion {x y : Point P.root.judgments}
    (chain : EqvGen (PathConversion.equation observe I.Permits) x y) :
    I.region x ↔ I.region y := by
  induction chain with
  | rel a b h =>
    obtain ⟨q, law, ok⟩ := h
    simpa only [Permits, InvPermits, law] using ok
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ f g => exact f.trans g

theorem display_agrees {fuel : Nat} {orig target : Query P.root}
    (ok : Motion.Display.agrees P.root fuel orig target) (h : I.Permits orig) :
    I.Permits target := by
  obtain ⟨g, ks, ps, rfl, facts, hfields, hrel⟩ := agrees_sound P.root ok
  rcases orig with ⟨n, Γ, hs, g₀⟩
  dsimp only at facts hfields hrel h ⊢
  cases g₀ with
  | step x y =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
    rename_i u v
    have hxt : Related P.root x.type u.type := hrel (x.type, u.type) (by simp)
    have hxv : Related P.root x.value u.value := hrel (x.value, u.value) (by simp)
    have hyt : Related P.root y.type v.type := hrel (y.type, v.type) (by simp)
    have hyv : Related P.root y.value v.value := hrel (y.value, v.value) (by simp)
    intro hreg
    exact (I.region_display facts hyt hyv).mp (h ((I.region_display facts hxt hxv).mpr hreg))
  | path x y =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
    rename_i u v
    have hxt : Related P.root x.type u.type := hrel (x.type, u.type) (by simp)
    have hxv : Related P.root x.value u.value := hrel (x.value, u.value) (by simp)
    have hyt : Related P.root y.type v.type := hrel (y.type, v.type) (by simp)
    have hyv : Related P.root y.value v.value := hrel (y.value, v.value) (by simp)
    intro hreg
    exact (I.region_display facts hyt hyv).mp (h ((I.region_display facts hxt hxv).mpr hreg))
  | equation t x y =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
    rename_i t' u v
    have htt : Related P.root t t' := hrel (t, t') (by simp)
    have hxu : Related P.root x u := hrel (x, u) (by simp)
    have hyv : Related P.root y v := hrel (y, v) (by simp)
    exact (I.region_display (a := ⟨t, x⟩) (b := ⟨t', u⟩) facts htt hxu).symm.trans
      (h.trans (I.region_display (a := ⟨t, y⟩) (b := ⟨t', v⟩) facts htt hyv))
  | judgment j =>
    cases g <;> try (dsimp only [Motion.fields] at hfields; cases hfields)
    rename_i j'
    dsimp only [Motion.fields] at hfields
    split at hfields
    · rename_i hidx
      cases Option.some.inj hfields
      have hcd := callDisplayRelated_of_zip hidx hrel
      intro hexcl
      exact h ((I.excluded_display facts hcd).mpr hexcl)
    · cases hfields
  | apart _ _ _ =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
  | absent _ _ =>
    cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)

theorem holds {q : P.Claim} (proof : P.closed q) : I.Permits q.val := by
  refine proof I.Permits (fun _ hm => False.elim (List.not_mem_nil hm)) ?_ ?_
  · intro x _ adv
    unfold Motion.Advance at adv
    cases seen : observe x with
    | ordinary | equation =>
      rw [seen] at adv
      cases adv with
      | source inst =>
        obtain ⟨i, n, Γ, hs, σ, rfl, hwait, _, hch⟩ := inst
        exact I.sites_safe i Γ hs σ hwait hch
      | assumption Δ us j mem _ =>
        intro hexcl
        exact I.no_excluded_hyp ⟨_, Δ, us, j⟩ hexcl mem
      | structural _ sep _ =>
        rcases x with ⟨_, _, _, g⟩
        cases g <;> first | exact sep | cases sep
      | conversion Δ us a u v _ chain =>
        exact I.conversion chain
    | step u v =>
      rw [seen] at adv
      obtain ⟨a, b, left, ⟨q', hedge, inst⟩, right⟩ := adv
      obtain ⟨i, n, Γ, hs, σ, rfl, hwait, _, hch⟩ := inst
      have hinst := I.sites_safe i Γ hs σ hwait hch
      unfold PathPremises.step at hedge
      split at hedge <;> try contradiction
      rename_i hobs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hedge)
      simp only [Permits, InvPermits, seen, hobs'] at hinst ⊢
      exact fun hu => (I.conversion right).mp (hinst ((I.conversion left).mp hu))
    | path u v =>
      rw [seen] at adv
      simp only [Permits, InvPermits, seen]
      clear seen
      induction adv with
      | refl => exact id
      | tail _ hstep ih =>
        obtain ⟨q', hedge, hperm⟩ := hstep
        unfold PathPremises.step at hedge
        split at hedge <;> try contradiction
        rename_i hobs'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hedge)
        simp only [Permits, InvPermits, hobs'] at hperm
        exact fun hu => hperm (ih hu)
  · intro x use hgrant hprem
    rcases use with pos | (law | ⟨prov, idx, ps⟩) | ⟨fuel | idx, inner⟩
    · exact I.positions_safe x pos hgrant hprem
    · obtain ⟨_, a, b, hobs, hlaw⟩ := (P.conversion_iff .modulo x law).mp hgrant
      have hlp := hprem law List.mem_cons_self
      simp only [Permits, InvPermits, hobs, hlaw] at hlp ⊢
      exact hlp.mp
    · exact I.services_safe x prov idx ps hgrant hprem
    · exact I.display_agrees (Program.display_iff.mp hgrant) (hprem inner List.mem_cons_self)
    · exact I.eqCong_safe x idx inner hgrant (hprem inner List.mem_cons_self)

theorem sourceEquiv {x y : P.State} (heq : P.sourceGraph.Equiv x y) :
    I.region x.val ↔ I.region y.val := by
  apply I.conversion
  change EqvGen (PathConversion.equation P.view P.closed) x y at heq
  induction heq with
  | rel a b h =>
    obtain ⟨q, law, proof⟩ := h
    exact .rel _ _ ⟨q.val, (P.view_equation q a b).mp law, I.holds proof⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem displayEquiv {x y : P.State} (heq : (displayGraph P).Equiv x y) :
    I.region x.val ↔ I.region y.val := by
  change EqvGen _ x y at heq
  induction heq with
  | rel a b h =>
    rcases h with hsrc | hdisp
    · exact I.sourceEquiv hsrc
    · obtain ⟨n, Γ, hs, ks, ea, eb, ha, hb, facts, hty, hval⟩ := hdisp
      rw [ha, hb]
      exact I.region_display facts hty hval
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- Exact display-graph non-equivalence certificate: separating `x` and `y`
by a `DisplayInvariant` rules out `(displayGraph P).Equiv x y`. -/
theorem no_displayEquiv {x y : P.State} (hx : I.region x.val) (hy : ¬ I.region y.val) :
    ¬ (displayGraph P).Equiv x y :=
  fun heq => hy ((I.displayEquiv heq).mp hx)

/-- Localized equality reflection at `(x, t)` even for globally non-injective maps:
if `a.state x` and `a.state t` are separated in `B` by `I`, then equality reflection
`(displayGraph B).Equiv (a.state x) (a.state t) → (displayGraph A).Equiv x t` holds. -/
theorem local_reflects {A : Program} (a : ActionOf A P) {x t : A.State}
    (hx : I.region (a.state x).val) (ht : ¬ I.region (a.state t).val) :
    (displayGraph P).Equiv (a.state x) (a.state t) → (displayGraph A).Equiv x t :=
  fun heq => False.elim (I.no_displayEquiv hx ht heq)

/-- Exact non-coverage obstruction: if `a.state x` has a target step to `y'` outside
`I.region` while every mapped source successor lies inside `I.region`, then
`CoversOutgoingAt` fails at `x`. -/
theorem not_coversOutgoingAt {A : Program} (a : ActionOf A P) {x : A.State} {y' : P.State}
    (hstep : (displayGraph P).Step (a.state x) y')
    (hsrc_in : ∀ y : A.State, (displayGraph A).Step x y → I.region (a.state y).val)
    (hy'_out : ¬ I.region y'.val) :
    ¬ CoversOutgoingAt (displayGraph A) (displayGraph P) a.state x := by
  intro hcov
  obtain ⟨y, hxy, heq⟩ := hcov y' hstep
  exact I.no_displayEquiv (hsrc_in y hxy) hy'_out heq

/-- Exact negative witness for `□ (is t)` when `x` steps to `y'` separated from `t`. -/
theorem not_satPoint_box_is {x y' t : P.State} (hstep : (displayGraph P).Step x y')
    (ht : I.region t.val) (hy' : ¬ I.region y'.val) :
    ¬ satPoint (displayGraph P) (LocalFormula.box (PointFormula.is t)) x := by
  intro hbox
  exact I.no_displayEquiv ht hy' ((displayGraph P).equations.iseqv.symm (hbox y' hstep))

end DisplayInvariant

/-- Convenience helper: when a program has no position sites (`positions P.source = []`)
and no external services (`P.services = []`), `P.permits x use` is impossible. -/
theorem permits_false_of_no_positions_services {P : Program}
    (hpos : positions P.source = []) (hserv : P.services = [])
    (x : P.Claim) (use : P.Lift) : ¬ P.permits x use := by
  rcases use with ⟨k, center, before, inner, after⟩
  intro hperm
  have hchild := P.central hperm
  cases k with
  | inl j =>
    obtain ⟨_, _, _, _, hmem, _, _⟩ := P.at_position hchild
    rw [hpos] at hmem
    cases hmem
  | inr j =>
    simp [Program.child, hserv] at hchild

/-- Convenience helper: when `P.services = []`, no service-provider grant can fire. -/
theorem service_false_of_no_services {P : Program} (hserv : P.services = [])
    (x : P.Claim) (prov idx : Nat) (ps : List P.Claim) :
    ¬ P.allows .modulo x (.inr (.inl (.inr (prov, idx, ps)))) := by
  intro h
  obtain ⟨s, hs, _⟩ := (P.provider_iff .modulo x prov idx ps).mp h
  simp [hserv] at hs

/-- For any equation-free, position-free, service-free program, every provable equation
between states in `displayGraph P` collapses to `DisplayPointRelated P` (and hence
any `DisplayRespects` predicate is preserved by all `displayGraph P` equivalences
automatically, without checking `eqCong_safe`!). -/
theorem displayRespects_of_no_eq_rules {P : Program}
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = []) (hnoSvc : P.services = [])
    {S : Point P.root.judgments → Prop} (hdisp : DisplayRespects P S)
    {x y : P.State} (heq : (displayGraph P).Equiv x y) :
    S x.val ↔ S y.val := by
  have hdp := (ConservativeGrowth.displayEquiv_iff_displayPointRelated_of_no_eq_rules
    P hnoEq hnoPos hnoSvc).mp heq
  obtain ⟨n, Γ, hs, ks, ea, eb, hx, hy, facts, hty, hval⟩ := hdp
  rw [hx, hy]
  exact hdisp facts hty hval

/-- For any equation-free, position-free, service-free program, `DisplayBound.ofNoEq`
directly proves `BoundPermits` for every `P.closed q` (strengthening `sites_safe` with
`P.closed` on premise children) by checking ONLY `starts_display`, `ends_display`,
`denied_display`, `no_denied_hyp`, and `sites_safe` — automatically discharging
contextual positions, services, `Display.agrees`, and `equationContext`. -/
theorem DisplayBound.ofNoEq {P : Program}
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = []) (hnoSvc : P.services = [])
    (starts ends : Point P.root.judgments → Prop)
    (denied : Request P.root.judgments → Prop)
    (starts_display : DisplayRespects P starts)
    (ends_display : DisplayRespects P ends)
    (denied_display : RequestDisplayRespects P denied)
    (no_denied_hyp : ∀ q, denied q → q.goal ∉ q.assumptions)
    (sites_safe : ∀ (i : P.root.Index) {n : Nat} (Γ : Context n)
      (hs : List (Call P.root.judgments n)) (σ : Assignment (P.root.atIndex i).size n),
      let f := Motion.applyAt (P.root.atIndex i) Γ hs σ
      f.obligations.waiting = [] →
      (∀ c ∈ f.obligations.children,
        (∃ hc, P.closed ⟨c, hc⟩) ∧ BoundPermits (P := P) starts ends denied c) →
      BoundPermits (P := P) starts ends denied f.result) :
    ∀ {q : P.Claim}, P.closed q → BoundPermits (P := P) starts ends denied q.val := by
  let hconv' : ∀ {x y : Point P.root.judgments},
      EqvGen (PathConversion.equation observe
        (fun c => (∃ hc, P.closed ⟨c, hc⟩) ∧ BoundPermits (P := P) starts ends denied c)) x y →
      (starts x ↔ starts y) ∧ (ends x ↔ ends y) := by
    intro x y chain
    induction chain with
    | rel a b h =>
      obtain ⟨q, law, _, ok⟩ := h
      simpa only [BoundPermits, law] using ok
    | refl => exact ⟨Iff.rfl, Iff.rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ f g => exact ⟨f.1.trans g.1, f.2.trans g.2⟩
  intro q proof
  refine Program.closed_induction
    (M := fun r => BoundPermits (P := P) starts ends denied r.val) ?_ ?_ proof
  · rintro ⟨q₀, hq₀⟩ adv
    have adv' := Motion.advance_mono P.root
      (fun c h => by
        obtain ⟨hc, hcl, hm⟩ := h
        exact (⟨⟨hc, hcl⟩, hm⟩ : (∃ hc, P.closed ⟨c, hc⟩) ∧ BoundPermits (P := P) starts ends denied c))
      adv
    unfold Motion.Advance at adv'
    cases seen : observe q₀ with
    | path _ _ => simp [BoundPermits, seen]
    | ordinary | equation =>
      rw [seen] at adv'
      cases adv' with
      | source inst =>
        obtain ⟨i, n, Γ, hs, σ, heq, hwait, _, hch⟩ := inst
        rw [heq]
        exact sites_safe i Γ hs σ hwait hch
      | assumption Δ us j mem _ =>
        intro hden
        exact no_denied_hyp ⟨_, Δ, us, j⟩ hden mem
      | structural _ sep _ =>
        rcases q₀ with ⟨_, _, _, g⟩
        cases g <;> first | exact sep | cases sep
      | conversion Δ us a u v _ chain =>
        exact hconv' chain
    | step u v =>
      rw [seen] at adv'
      obtain ⟨a, b, left, ⟨q', hedge, inst⟩, right⟩ := adv'
      obtain ⟨i, n, Γ, hs, σ, rfl, hwait, _, hch⟩ := inst
      have hinst := sites_safe i Γ hs σ hwait hch
      unfold PathPremises.step at hedge
      split at hedge <;> try contradiction
      rename_i hobs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hedge)
      simp only [BoundPermits, seen, hobs'] at hinst ⊢
      exact fun hu => (hconv' right).2.mp (hinst ((hconv' left).1.mp hu))
  · intro x use hgrant hprem
    rcases use with pos | (law | ⟨prov, idx, ps⟩) | ⟨fuel | idx, inner⟩
    · exact False.elim (permits_false_of_no_positions_services hnoPos hnoSvc x pos hgrant)
    · obtain ⟨_, a, b, hobs, _⟩ := (P.conversion_iff .modulo x law).mp hgrant
      simp [BoundPermits, hobs]
    · exact False.elim (service_false_of_no_services hnoSvc x prov idx ps hgrant)
    · obtain ⟨g, ks, ps, heq, facts, hfields, hrel⟩ :=
        agrees_sound P.root (Program.display_iff.mp hgrant)
      have horig := (hprem inner List.mem_cons_self).2
      rcases inner with ⟨⟨n, Γ, hs, g₀⟩, _⟩
      dsimp only at facts hfields hrel horig heq ⊢
      rw [← heq]
      cases g₀ with
      | step u v =>
        cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
        rename_i u' v'
        intro hstart
        exact (ends_display facts (hrel (v.type, v'.type) (by simp))
            (hrel (v.value, v'.value) (by simp))).mp
          (horig ((starts_display facts (hrel (u.type, u'.type) (by simp))
            (hrel (u.value, u'.value) (by simp))).mpr hstart))
      | equation t u v =>
        cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
        rename_i t' u' v'
        have htt := hrel (t, t') (by simp)
        have huu := hrel (u, u') (by simp)
        have hvv := hrel (v, v') (by simp)
        exact ⟨(starts_display (Γ := Γ) (a := ⟨t, u⟩) (b := ⟨t', u'⟩) facts htt huu).symm.trans
            (horig.1.trans (starts_display (Γ := Γ) (a := ⟨t, v⟩) (b := ⟨t', v'⟩) facts htt hvv)),
          (ends_display (Γ := Γ) (a := ⟨t, u⟩) (b := ⟨t', u'⟩) facts htt huu).symm.trans
            (horig.2.trans (ends_display (Γ := Γ) (a := ⟨t, v⟩) (b := ⟨t', v'⟩) facts htt hvv))⟩
      | path _ _ =>
        cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
        trivial
      | judgment j =>
        cases g with
        | judgment j' =>
          dsimp only [Motion.fields] at hfields
          split at hfields
          · rename_i hidx
            cases Option.some.inj hfields
            intro hden
            exact horig ((denied_display facts (callDisplayRelated_of_zip hidx hrel)).mpr hden)
          · cases hfields
        | _ => dsimp only [Motion.fields] at hfields; cases hfields
      | apart _ _ _ => cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
      | absent _ _ => cases g <;> (dsimp only [Motion.fields] at hfields; cases hfields)
    · have hclosed_x : P.closed x :=
        Program.closed_by_use hgrant (fun y hy => by
          cases List.mem_singleton.mp hy
          exact (hprem inner List.mem_cons_self).1)
      obtain ⟨_, w, hctx⟩ := (P.congruence_iff .modulo x inner idx).mp hgrant
      rcases x with ⟨⟨n, Γ, hs, g⟩, hx⟩
      cases g with
      | equation t u v =>
        have huv : Related P.root u v :=
          ConservativeGrowth.eq_is_displayRelated_of_no_eq_rules P hnoEq hnoPos hnoSvc
            ⟨⟨n, Γ, hs, .equation t u v⟩, hx⟩ hclosed_x rfl
        exact ⟨starts_display (Γ := Γ) (a := ⟨t, u⟩) (b := ⟨t, v⟩) (fun _ => Iff.rfl) (.same t) huv,
          ends_display (Γ := Γ) (a := ⟨t, u⟩) (b := ⟨t, v⟩) (fun _ => Iff.rfl) (.same t) huv⟩
      | _ => simp [equationContext] at hctx

/-- Direct step upper bound from `DisplayBound.ofNoEq` on `displayGraph P` for any
equation-free, position-free, service-free program. -/
theorem displayStep_ofNoEq {P : Program}
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = []) (hnoSvc : P.services = [])
    (starts ends : Point P.root.judgments → Prop)
    (denied : Request P.root.judgments → Prop)
    (starts_display : DisplayRespects P starts)
    (ends_display : DisplayRespects P ends)
    (denied_display : RequestDisplayRespects P denied)
    (no_denied_hyp : ∀ q, denied q → q.goal ∉ q.assumptions)
    (sites_safe : ∀ (i : P.root.Index) {n : Nat} (Γ : Context n)
      (hs : List (Call P.root.judgments n)) (σ : Assignment (P.root.atIndex i).size n),
      let f := Motion.applyAt (P.root.atIndex i) Γ hs σ
      f.obligations.waiting = [] →
      (∀ c ∈ f.obligations.children,
        (∃ hc, P.closed ⟨c, hc⟩) ∧ BoundPermits (P := P) starts ends denied c) →
      BoundPermits (P := P) starts ends denied f.result)
    {x y : P.State} (hx : starts x.val) (hstep : (displayGraph P).Step x y) :
    ends y.val := by
  obtain ⟨a, b, hxa, ⟨q, hview, hclosed⟩, hby⟩ := hstep
  have hobs := (P.view_step q a b).mp hview
  have hperm := DisplayBound.ofNoEq hnoEq hnoPos hnoSvc starts ends denied
    starts_display ends_display denied_display no_denied_hyp sites_safe hclosed
  simp only [BoundPermits, hobs] at hperm
  have ha := (displayRespects_of_no_eq_rules hnoEq hnoPos hnoSvc starts_display hxa).mp hx
  exact (displayRespects_of_no_eq_rules hnoEq hnoPos hnoSvc ends_display hby).mp (hperm ha)

/-- For any equation-free, position-free, service-free program, any `DisplayRespects`
predicate separating `x` and `y` IMMEDIATELY proves `¬ (displayGraph P).Equiv x y`! -/
theorem no_displayEquiv_of_noEq {P : Program}
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = []) (hnoSvc : P.services = [])
    {S : Point P.root.judgments → Prop} (hdisp : DisplayRespects P S)
    {x y : P.State} (hx : S x.val) (hy : ¬ S y.val) :
    ¬ (displayGraph P).Equiv x y :=
  fun heq => hy ((displayRespects_of_no_eq_rules hnoEq hnoPos hnoSvc hdisp heq).mp hx)

end DisplayBoundsAndInvariants

/-! ## Section 3: Polarity-sensitive master theorem and live Transform execution bridge -/

section MasterTransport

variable {A B : Program}

/-- Localized declaration-level modal transport bundle for `(a : ActionOf A B)`
at polarity `pol`, formula `φ`, and focus `s` on `displayGraph`.
Each obligation is restricted strictly to the points visited at that polarity.
Note that `eqPres` does NOT require a global `Positive.Route`, so non-injective maps
that collapse freshness/apartness or erase rules elsewhere (like `ConcreteFreshCollapse`) still transport
locally wherever their local obligations hold. -/
structure DeclaredModalCert (a : ActionOf A B) (pol : Polarity)
    (φ : PointFormula (displayGraph A)) (s : A.State) : Prop where
  eqPres : ∀ x t, NeedsEqPres (displayGraph A) φ pol s x t →
    (displayGraph A).Equiv x t → (displayGraph B).Equiv (a.state x) (a.state t)
  reflect : ∀ x t, NeedsEqRefl (displayGraph A) φ pol s x t →
    (displayGraph B).Equiv (a.state x) (a.state t) → (displayGraph A).Equiv x t
  step : ∀ x, NeedsStepPres (displayGraph A) φ pol s x →
    PreservesStepsAt (displayGraph A) (displayGraph B) a.state x
  cover : ∀ x, NeedsOutCover (displayGraph A) φ pol s x →
    CoversOutgoingAt (displayGraph A) (displayGraph B) a.state x

/-- Construct a `DeclaredModalCert` from any `Positive.Route` and `KeepsDisplays`
(handles arbitrary equation-rich source theories). -/
theorem DeclaredModalCert.ofRoute {a : ActionOf A B} {pol : Polarity}
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (route : Positive.Route a) (keeps : KeepsDisplays a)
    (reflect : ∀ x t, NeedsEqRefl (displayGraph A) φ pol s x t →
      (displayGraph B).Equiv (a.state x) (a.state t) → (displayGraph A).Equiv x t)
    (step : ∀ x, NeedsStepPres (displayGraph A) φ pol s x →
      PreservesStepsAt (displayGraph A) (displayGraph B) a.state x)
    (cover : ∀ x, NeedsOutCover (displayGraph A) φ pol s x →
      CoversOutgoingAt (displayGraph A) (displayGraph B) a.state x) :
    DeclaredModalCert a pol φ s :=
  ⟨fun _ _ _ => keeps.equation route.preserves, reflect, step, cover⟩

/-- Construct a `DeclaredModalCert` on an equation-free, position-free, service-free
source program using `KeepsDisplays a` alone (without requiring global `Positive.Route`). -/
theorem DeclaredModalCert.ofNoEq {a : ActionOf A B} {pol : Polarity}
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (hnoEq : ∀ (i : A.root.Index) (ty u v : Term (A.root.atIndex i).size),
      (A.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions A.source = []) (hnoSvc : A.services = [])
    (keeps : KeepsDisplays a)
    (reflect : ∀ x t, NeedsEqRefl (displayGraph A) φ pol s x t →
      (displayGraph B).Equiv (a.state x) (a.state t) → (displayGraph A).Equiv x t)
    (step : ∀ x, NeedsStepPres (displayGraph A) φ pol s x →
      PreservesStepsAt (displayGraph A) (displayGraph B) a.state x)
    (cover : ∀ x, NeedsOutCover (displayGraph A) φ pol s x →
      CoversOutgoingAt (displayGraph A) (displayGraph B) a.state x) :
    DeclaredModalCert a pol φ s :=
  ⟨fun _ _ _ => keepsDisplays_displayEquiv_of_noEq keeps hnoEq hnoPos hnoSvc, reflect, step, cover⟩

/-- Master polarity-sensitive modal observation transport theorem on `displayGraph`. -/
theorem declared_modal_transport {a : ActionOf A B} {pol : Polarity}
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (cert : DeclaredModalCert a pol φ s) :
    pol.implies (satPoint (displayGraph A) φ s)
      (satPoint (displayGraph B) (φ.map a.state) (a.state s)) :=
  transport_point (S := displayGraph A) (T := displayGraph B) (f := a.state)
    (pol := pol) (φ := φ) (s := s)
    ⟨cert.eqPres, cert.reflect, cert.step, cert.cover⟩

/-- Positive-sign (`Modal.Question` with `sign = .pos`) transport. -/
theorem declared_modal_transport_pos {a : ActionOf A B}
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (cert : DeclaredModalCert a .pos φ s) :
    satPoint (displayGraph A) φ s →
    satPoint (displayGraph B) (φ.map a.state) (a.state s) :=
  declared_modal_transport cert

/-- Negative-sign (`Modal.Question` with `sign = .neg`) transport. -/
theorem declared_modal_transport_neg {a : ActionOf A B}
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (cert : DeclaredModalCert a .neg φ s) :
    ¬ satPoint (displayGraph A) φ s →
    ¬ satPoint (displayGraph B) (φ.map a.state) (a.state s) :=
  mt (declared_modal_transport cert)

/-- Existential-positive fragment (`is`, `top`, `bot`, `and`, `or`, `dia`, positive sign):
requires ONLY equation preservation and local `PreservesStepsAt` on the cone.
Neither outgoing coverage nor equality reflection is needed. -/
theorem declared_modal_transport_existentialPositive {a : ActionOf A B}
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (hex : φ.isExistentialPositive = true)
    (eqPres : ∀ x t, NeedsEqPres (displayGraph A) φ .pos s x t →
      (displayGraph A).Equiv x t → (displayGraph B).Equiv (a.state x) (a.state t))
    (step : ∀ x, NeedsStepPres (displayGraph A) φ .pos s x →
      PreservesStepsAt (displayGraph A) (displayGraph B) a.state x) :
    satPoint (displayGraph A) φ s →
    satPoint (displayGraph B) (φ.map a.state) (a.state s) :=
  transport_point_existentialPositive (S := displayGraph A) (T := displayGraph B) (f := a.state)
    hex eqPres step

/-- Universal-positive fragment (`is`, `top`, `bot`, `and`, `or`, `box`, positive sign):
requires ONLY equation preservation and local `CoversOutgoingAt` on the cone.
Neither step preservation nor equality reflection is needed. -/
theorem declared_modal_transport_universalPositive {a : ActionOf A B}
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (huniv : φ.isUniversalPositive = true)
    (eqPres : ∀ x t, NeedsEqPres (displayGraph A) φ .pos s x t →
      (displayGraph A).Equiv x t → (displayGraph B).Equiv (a.state x) (a.state t))
    (cover : ∀ x, NeedsOutCover (displayGraph A) φ .pos s x →
      CoversOutgoingAt (displayGraph A) (displayGraph B) a.state x) :
    satPoint (displayGraph A) φ s →
    satPoint (displayGraph B) (φ.map a.state) (a.state s) :=
  transport_point_universalPositive (S := displayGraph A) (T := displayGraph B) (f := a.state)
    huniv eqPres cover

/-- Negative existential-positive fragment (`neg` sign on `◇`/`is`):
polarity flips so ONLY `CoversOutgoingAt` and `NeedsEqRefl` on atoms are needed
(NO step preservation required!). -/
theorem declared_modal_transport_neg_existentialPositive {a : ActionOf A B}
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (hex : φ.isExistentialPositive = true)
    (reflect : ∀ x t, NeedsEqRefl (displayGraph A) φ .neg s x t →
      (displayGraph B).Equiv (a.state x) (a.state t) → (displayGraph A).Equiv x t)
    (cover : ∀ x, NeedsOutCover (displayGraph A) φ .neg s x →
      CoversOutgoingAt (displayGraph A) (displayGraph B) a.state x) :
    ¬ satPoint (displayGraph A) φ s →
    ¬ satPoint (displayGraph B) (φ.map a.state) (a.state s) := by
  have hnoeq : ∀ x t, ¬ NeedsEqPres (displayGraph A) φ .neg s x t := by
    intro x t hreq
    exact isPositive_no_atomNeg (displayGraph A) (LocalFormula.isPositive_of_existentialPositive hex) s x t
      ((needsAtomNeg_iff_flip (displayGraph A) φ .pos s x t).mpr hreq)
  have hnostep : ∀ x, ¬ NeedsStepPres (displayGraph A) φ .neg s x := by
    intro x hx
    have hflip := (needsOutCover_iff_flip (displayGraph A) φ .pos s x).mpr hx
    exact isExistentialPositive_no_outCover (displayGraph A) hex s x hflip
  exact declared_modal_transport_neg
    ⟨fun x t h => False.elim (hnoeq x t h), reflect, fun x hx => False.elim (hnostep x hx), cover⟩

/-- Negative universal-positive fragment (`neg` sign on `□`/`is`):
polarity flips so ONLY `PreservesStepsAt` and `NeedsEqRefl` on atoms are needed
(NO outgoing coverage required!). -/
theorem declared_modal_transport_neg_universalPositive {a : ActionOf A B}
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (huniv : φ.isUniversalPositive = true)
    (reflect : ∀ x t, NeedsEqRefl (displayGraph A) φ .neg s x t →
      (displayGraph B).Equiv (a.state x) (a.state t) → (displayGraph A).Equiv x t)
    (step : ∀ x, NeedsStepPres (displayGraph A) φ .neg s x →
      PreservesStepsAt (displayGraph A) (displayGraph B) a.state x) :
    ¬ satPoint (displayGraph A) φ s →
    ¬ satPoint (displayGraph B) (φ.map a.state) (a.state s) := by
  have hnoeq : ∀ x t, ¬ NeedsEqPres (displayGraph A) φ .neg s x t := by
    intro x t hreq
    exact isPositive_no_atomNeg (displayGraph A) (LocalFormula.isPositive_of_universalPositive huniv) s x t
      ((needsAtomNeg_iff_flip (displayGraph A) φ .pos s x t).mpr hreq)
  have hnocov : ∀ x, ¬ NeedsOutCover (displayGraph A) φ .neg s x := by
    intro x hx
    have hflip := (needsOutCover_iff_flip (displayGraph A) φ .neg s x).mp hx
    exact isUniversalPositive_no_stepPres (displayGraph A) huniv s x hflip
  exact declared_modal_transport_neg
    ⟨fun x t h => False.elim (hnoeq x t h), reflect, step, fun x hx => False.elim (hnocov x hx)⟩

/-- Direct corollary for any map passing `Receiving.openAt`: every existential-positive
formula (`◇⊤`, `◇(is(point t))`, nested `◇`, `and`, `or`) transports globally. -/
theorem declared_modal_transport_openAt_existentialPositive {a : ActionOf A B} {h : Hop} {k : Nat}
    (read : Receiving.action h A B = some a.val) (yes : openAt a h k)
    {φ : PointFormula (displayGraph A)} {s : A.State}
    (hex : φ.isExistentialPositive = true) :
    satPoint (displayGraph A) φ s →
    satPoint (displayGraph B) (φ.map a.state) (a.state s) :=
  declared_modal_transport_existentialPositive hex
    (fun _ _ _ => (keepsDisplays_of_openAt read yes).equation (Positive.atScale ((maps_open read yes).images (.any B))))
    (fun x _ => openAt_display_preservesStepsAt read yes x)

/-- Direct corollary for any reversible map (`CheckedCoverage.Reversible.check`):
EVERY modal formula (including `not`, `dia`, `box`, `is`) transports bidirectionally
on `displayGraph`. -/
theorem declared_modal_transport_reversible_iff {a : ActionOf A B} {h : Hop} {k : Nat}
    {back : Hop → List Hop}
    (read : Receiving.action h A B = some a.val) (yes : Reversible.check back a h k)
    (φ : PointFormula (displayGraph A)) (s : A.State) :
    satPoint (displayGraph A) φ s ↔
    satPoint (displayGraph B) (φ.map a.state) (a.state s) := by
  obtain ⟨_, heq, hstep, hcov⟩ := reversible_display_agreement read yes
  exact transport_point_iff
    ⟨fun x t _ => (heq x t).mp, fun x t _ => (heq x t).mpr,
     fun x _ => hstep x, fun x _ => hcov x⟩
    ⟨fun x t _ => (heq x t).mp, fun x t _ => (heq x t).mpr,
     fun x _ => hstep x, fun x _ => hcov x⟩

/-- Direct corollary for any dead target certified by a `DisplayBound`:
`pos: □ φ` holds at `a.state s` for ANY `φ`, and `neg: ◇ φ` holds at `a.state s`,
even if the map erases source rules or collapses freshness/apartness. -/
theorem declared_modal_transport_dead_box {a : ActionOf A B}
    (c : DisplayBound B) (hempty : ∀ y, ¬ c.ends y)
    {s : A.State} (hs : c.starts (a.state s).val) (φ : PointFormula (displayGraph A)) :
    satPoint (displayGraph B) ((LocalFormula.box φ).map a.state) (a.state s) ∧
    ¬ satPoint (displayGraph B) ((LocalFormula.dia φ).map a.state) (a.state s) :=
  ⟨c.dead_box hempty hs (φ.map a.state), c.dead_not_dia hempty hs (φ.map a.state)⟩

/-- Direct bridge from `displayGraph` satisfaction to live Transform execution
(`Frames.shown (Frames.live X z prior) .declared P`) for every point formula. -/
theorem satPoint_live_shown_iff (P : Program)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G)
    (φ : PointFormula (displayGraph P)) (s : P.State) :
    satPoint (Frames.shown (Frames.live X z prior) .declared P) φ s ↔
    satPoint (displayGraph P) φ s := by
  induction φ generalizing s with
  | atom t =>
    change (Frames.shown (Frames.live X z prior) .declared P).Equiv s t ↔
      (displayGraph P).Equiv s t
    rw [Frames.live_eq]
    exact Frames.shown_equiv .declared s t
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ s) (ih₂ s)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ s) (ih₂ s)
  | not _ ih => exact not_congr (ih s)
  | dia _ ih =>
    constructor
    · rintro ⟨y, hstep, hy⟩
      exact ⟨y, (Frames.live_shown_step X z prior s y).mp hstep, (ih y).mp hy⟩
    · rintro ⟨y, hstep, hy⟩
      exact ⟨y, (Frames.live_shown_step X z prior s y).mpr hstep, (ih y).mpr hy⟩
  | box _ ih =>
    constructor
    · intro h y hstep
      exact (ih y).mp (h y ((Frames.live_shown_step X z prior s y).mpr hstep))
    · intro h y hstep
      exact (ih y).mpr (h y ((Frames.live_shown_step X z prior s y).mp hstep))

/-- Live Transform execution corollary of `declared_modal_transport`:
for any `Modal.Question A` (both `.pos` and `.neg` signs), a `DeclaredModalCert`
transfers truth directly between live Transform executions with zero receipt checking. -/
theorem declared_modal_live_transport {a : ActionOf A B} (m : Modal.Question A)
    (cert : DeclaredModalCert a m.sign m.body m.focus)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    (Frames.Observation.modal .declared m).holds (Frames.live X z prior) →
    (Frames.Observation.modal .declared (m.image a)).holds (Frames.live X z prior) := by
  have hmove := declared_modal_transport cert
  rcases m with ⟨sign, focus, body⟩
  cases sign with
  | pos =>
    intro h
    simp only [Frames.Observation.holds, Modal.Question.image] at h ⊢
    exact (satPoint_live_shown_iff B X z prior _ _).mpr
      (hmove ((satPoint_live_shown_iff A X z prior _ _).mp h))
  | neg =>
    intro h hdst
    simp only [Frames.Observation.holds, Modal.Question.image] at h hdst
    exact h ((satPoint_live_shown_iff A X z prior _ _).mpr
      (hmove ((satPoint_live_shown_iff B X z prior _ _).mp hdst)))

end MasterTransport

/-! ## Section 4: Module-selected installations (`TypedDiagram.Visit`), polarity direction, and cover vs truth -/

section ModuleInstallationsAndSeparations

section TypedDiagramVisits

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
  {plan : Receiving.Plan n} {D : TypedDiagram r lookup plan}

private theorem actionOf_state_stay (x : Submission) (u : x.program.State) :
    (Reindexing.stay x).action.state u = u := by
  let q := reflClaim x.program u
  have back : (Reindexing.stay x).action.claim q = q := Subtype.ext (by
    change (OpenAction.identity x.program.root.judgments).sequent q.val = q.val
    exact OpenAction.identity_sequent q.val)
  have ch := Positive.maps_equation (Reindexing.stay x).action q u u (reflClaim_observe x.program u)
  rw [back] at ch
  exact Subtype.ext (PathPremises.Shape.equation.inj (ch.symm.trans (reflClaim_observe x.program u))).1

private theorem actionOf_state_compose {A B C : Program} (a : ActionOf A B) (b : ActionOf B C)
    (u : A.State) :
    ActionOf.state ⟨a.val.thenMap b.val, a.property.compose b.property⟩ u = b.state (a.state u) := by
  let c : ActionOf A C := ⟨a.val.thenMap b.val, a.property.compose b.property⟩
  let q := reflClaim A u
  have h1 : c.claim q = b.claim (a.claim q) := Subtype.ext (by
    change (a.val.thenMap b.val).sequent q.val = b.val.sequent (a.val.sequent q.val)
    exact OpenAction.composite_sequent a.val b.val q.val)
  have h2 := Positive.maps_equation c q u u (reflClaim_observe A u)
  have h3 := Positive.maps_equation a q u u (reflClaim_observe A u)
  have h4 := Positive.maps_equation b (a.claim q) (a.state u) (a.state u) h3
  rw [h1] at h2
  exact Subtype.ext (PathPremises.Shape.equation.inj (h2.symm.trans h4)).1

/-- When every link of a module-selected visit passes `Receiving.openAt`,
the entire composite route preserves single steps on `displayGraph`. -/
theorem visit_openAt_display_preservesStepsAt (v : D.Visit) {k : Nat}
    (yes : v.via.links.all fun l => openAt l.action l.written k) :
    ∀ x : v.input.program.State,
      PreservesStepsAt (displayGraph v.input.program) (displayGraph D.receiver.program)
        v.via.action.state x := by
  refine Reindexing.along _
    (M := fun {x z} a => ∀ s : x.program.State,
      PreservesStepsAt (displayGraph x.program) (displayGraph z.program) a.state s)
    (fun x s y hstep => by
      rw [actionOf_state_stay x s, actionOf_state_stay x y]
      exact hstep)
    (fun {x m z} a b ha hb s y hstep => by
      change (displayGraph z.program).Step
        (ActionOf.state ⟨a.val.thenMap b.val, a.property.compose b.property⟩ s)
        (ActionOf.state ⟨a.val.thenMap b.val, a.property.compose b.property⟩ y)
      rw [actionOf_state_compose a b s, actionOf_state_compose a b y]
      exact hb (a.state s) (a.state y) (ha s y hstep))
    _ _ _ _ _ v.selected fun l mem =>
      openAt_display_preservesStepsAt l.read (List.all_eq_true.mp yes l mem)

/-- When every link of a module-selected visit passes `CheckedCoverage.Reversible.check`,
the entire composite route yields full bidirectional `displayGraph` agreement. -/
theorem visit_reversible_display_agreement (v : D.Visit) {back : Hop → List Hop} {k : Nat}
    (yes : v.via.links.all fun l => Reversible.check back l.action l.written k) :
    KeepsDisplays v.via.action ∧
    (∀ x y : v.input.program.State,
      (displayGraph v.input.program).Equiv x y ↔
      (displayGraph D.receiver.program).Equiv (v.via.action.state x) (v.via.action.state y)) ∧
    (∀ x : v.input.program.State,
      PreservesStepsAt (displayGraph v.input.program) (displayGraph D.receiver.program)
        v.via.action.state x) ∧
    (∀ x : v.input.program.State,
      CoversOutgoingAt (displayGraph v.input.program) (displayGraph D.receiver.program)
        v.via.action.state x) := by
  refine Reindexing.along _
    (M := fun {x z} a =>
      KeepsDisplays a ∧
      (∀ u w : x.program.State, (displayGraph x.program).Equiv u w ↔
        (displayGraph z.program).Equiv (a.state u) (a.state w)) ∧
      (∀ u : x.program.State, PreservesStepsAt (displayGraph x.program) (displayGraph z.program) a.state u) ∧
      (∀ u : x.program.State, CoversOutgoingAt (displayGraph x.program) (displayGraph z.program) a.state u))
    (fun x => by
      refine ⟨KeepsDisplays.unit rfl,
        fun u w => by
          rw [actionOf_state_stay x u, actionOf_state_stay x w],
        fun u w h => by
          rw [actionOf_state_stay x u, actionOf_state_stay x w]
          exact h,
        fun u w h => by
          change (displayGraph x.program).Step ((Reindexing.stay x).action.state u) w at h
          rw [actionOf_state_stay x u] at h
          exact ⟨w, h, by
            rw [actionOf_state_stay x w]
            exact .refl _⟩⟩)
    (fun {x m z} a b ⟨hka, heqa, hstepa, hcova⟩ ⟨hkb, heqb, hstepb, hcovb⟩ => by
      refine ⟨hka.join hkb rfl,
        fun u w => by
          change (displayGraph x.program).Equiv u w ↔
            (displayGraph z.program).Equiv
              (ActionOf.state ⟨a.val.thenMap b.val, a.property.compose b.property⟩ u)
              (ActionOf.state ⟨a.val.thenMap b.val, a.property.compose b.property⟩ w)
          rw [actionOf_state_compose a b u, actionOf_state_compose a b w]
          exact (heqa u w).trans (heqb (a.state u) (a.state w)),
        fun u w h => by
          change (displayGraph z.program).Step
            (ActionOf.state ⟨a.val.thenMap b.val, a.property.compose b.property⟩ u)
            (ActionOf.state ⟨a.val.thenMap b.val, a.property.compose b.property⟩ w)
          rw [actionOf_state_compose a b u, actionOf_state_compose a b w]
          exact hstepb (a.state u) (a.state w) (hstepa u w h),
        fun u y' hstep => by
          change (displayGraph z.program).Step
            (ActionOf.state ⟨a.val.thenMap b.val, a.property.compose b.property⟩ u) y' at hstep
          rw [actionOf_state_compose a b u] at hstep
          obtain ⟨mid, hmid, hmid_eq⟩ := hcovb (a.state u) y' hstep
          obtain ⟨src, hsrc, hsrc_eq⟩ := hcova u mid hmid
          exact ⟨src, hsrc, by
            change (displayGraph z.program).Equiv
              (ActionOf.state ⟨a.val.thenMap b.val, a.property.compose b.property⟩ src) y'
            rw [actionOf_state_compose a b src]
            exact (displayGraph z.program).equations.iseqv.trans
              ((heqb (a.state src) mid).mp hsrc_eq) hmid_eq⟩⟩)
    _ _ _ _ _ v.selected fun l mem =>
      reversible_display_agreement l.read (List.all_eq_true.mp yes l mem)

/-- Direct transport theorem for any `D.Observation` selected from an actual `.module`
file via `Problem.readModal`: `Positive.Route` and `KeepsDisplays` are discharged
automatically from the module declarations (via `DisplayRoutes.TypedDiagram.Visit.displays`),
leaving ONLY the exact polarity-scoped `(reflect, step, cover)` obligations on `displayGraph`,
and transferring directly to live Transform execution (`Frames.Observation.modal .declared`). -/
theorem observation_declared_live_transport (o : D.Observation)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G)
    (reflect : ∀ x t,
      NeedsEqRefl (displayGraph o.visit.input.program) o.question.body o.question.sign
        o.question.focus x t →
      (displayGraph D.receiver.program).Equiv (o.visit.via.action.state x)
        (o.visit.via.action.state t) →
      (displayGraph o.visit.input.program).Equiv x t)
    (step : ∀ x,
      NeedsStepPres (displayGraph o.visit.input.program) o.question.body o.question.sign
        o.question.focus x →
      PreservesStepsAt (displayGraph o.visit.input.program) (displayGraph D.receiver.program)
        o.visit.via.action.state x)
    (cover : ∀ x,
      NeedsOutCover (displayGraph o.visit.input.program) o.question.body o.question.sign
        o.question.focus x →
      CoversOutgoingAt (displayGraph o.visit.input.program) (displayGraph D.receiver.program)
        o.visit.via.action.state x) :
    (Frames.Observation.modal .declared o.question).holds (Frames.live X z prior) →
    (Frames.Observation.modal .declared o.ask).holds (Frames.live X z prior) :=
  declared_modal_live_transport o.question
    (DeclaredModalCert.ofRoute o.route (o.visit.displays o.authorized) reflect step cover) X z prior

/-- Direct bridge to `Modal.Question.executes` reusing `TypedDiagram.Observation.carry`
for any module-selected observation whose links pass `Receiving.openAt` (existential-positive). -/
theorem observation_openAt_existentialPositive_executes (o : D.Observation)
    (hsign : o.question.sign = .pos)
    (hex : o.question.body.isExistentialPositive = true)
    (hopen : o.visit.via.links.all fun l => openAt l.action l.written D.rank)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (W : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    o.question.executes W z prior → o.ask.executes W z prior :=
  o.carry W z prior
    (fun x t hreq => by
      rw [hsign] at hreq
      exact False.elim (isPositive_no_atomNeg _ (LocalFormula.isPositive_of_existentialPositive hex)
        o.question.focus x t hreq))
    (fun x _ => visit_openAt_display_preservesStepsAt o.visit hopen x)
    (fun x hreq => by
      rw [hsign] at hreq
      exact False.elim (isExistentialPositive_no_outCover _ hex o.question.focus x hreq))

/-- Zero-extra-assumption corollary for a module-selected observation whose route links
pass `Receiving.openAt` and whose question is existential-positive (`pos` sign). -/
theorem observation_openAt_existentialPositive_live (o : D.Observation)
    (hsign : o.question.sign = .pos)
    (hex : o.question.body.isExistentialPositive = true)
    (hopen : o.visit.via.links.all fun l => openAt l.action l.written D.rank)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    (Frames.Observation.modal .declared o.question).holds (Frames.live X z prior) →
    (Frames.Observation.modal .declared o.ask).holds (Frames.live X z prior) := by
  refine observation_declared_live_transport o X z prior ?_ ?_ ?_
  · intro x t hreq
    rw [hsign] at hreq
    exact False.elim (isPositive_no_atomNeg _ (LocalFormula.isPositive_of_existentialPositive hex)
      o.question.focus x t hreq)
  · intro x _
    exact visit_openAt_display_preservesStepsAt o.visit hopen x
  · intro x hreq
    rw [hsign] at hreq
    exact False.elim (isExistentialPositive_no_outCover _ hex o.question.focus x hreq)

/-- Zero-extra-assumption bidirectional corollary for a module-selected observation
whose route links pass `CheckedCoverage.Reversible.check` (arbitrary `not`/`dia`/`box`/`is`
in either `.pos` or `.neg` sign!). -/
theorem observation_reversible_live_iff (o : D.Observation)
    {back : Hop → List Hop}
    (hrev : o.visit.via.links.all fun l => Reversible.check back l.action l.written D.rank)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    (Frames.Observation.modal .declared o.question).holds (Frames.live X z prior) ↔
    (Frames.Observation.modal .declared o.ask).holds (Frames.live X z prior) := by
  obtain ⟨_, heq, hstep, hcov⟩ := visit_reversible_display_agreement o.visit hrev
  have hiff : satPoint (displayGraph o.visit.input.program) o.question.body o.question.focus ↔
      satPoint (displayGraph D.receiver.program)
        (o.question.body.map o.visit.via.action.state)
        (o.visit.via.action.state o.question.focus) :=
    transport_point_iff
      ⟨fun x t _ => (heq x t).mp, fun x t _ => (heq x t).mpr,
       fun x _ => hstep x, fun x _ => hcov x⟩
      ⟨fun x t _ => (heq x t).mp, fun x t _ => (heq x t).mpr,
       fun x _ => hstep x, fun x _ => hcov x⟩
  rcases o with ⟨origin, visit, sel, auth, ⟨sign, focus, body⟩⟩
  cases sign with
  | pos =>
    simp only [Frames.Observation.holds, TypedDiagram.Observation.ask, Modal.Question.image]
    exact (satPoint_live_shown_iff _ X z prior _ _).trans
      (hiff.trans (satPoint_live_shown_iff _ X z prior _ _).symm)
  | neg =>
    simp only [Frames.Observation.holds, TypedDiagram.Observation.ask, Modal.Question.image]
    exact not_congr ((satPoint_live_shown_iff _ X z prior _ _).trans
      (hiff.trans (satPoint_live_shown_iff _ X z prior _ _).symm))

end TypedDiagramVisits

section PolarityAndCoverDistinction

/-- Exact characterization of `NeedsEqPres` and `NeedsEqRefl` on atomic `is(point t)`
and negated `¬ is(point t)` under BOTH signs:
- positive `is(t)` and negative `¬ is(t)` require ONLY equation preservation (`NeedsEqPres`);
- negative `is(t)` and positive `¬ is(t)` require ONLY equation reflection (`NeedsEqRefl`). -/
theorem atom_negation_polarity_table (S : GSLT.{0}) (s t x y : S.Term) :
    (NeedsEqPres S (PointFormula.is t) .pos s x y ↔ x = s ∧ y = t) ∧
    (NeedsEqRefl S (PointFormula.is t) .pos s x y ↔ False) ∧
    (NeedsEqPres S (PointFormula.is t) .neg s x y ↔ False) ∧
    (NeedsEqRefl S (PointFormula.is t) .neg s x y ↔ x = s ∧ y = t) ∧
    (NeedsEqPres S (LocalFormula.not (PointFormula.is t)) .pos s x y ↔ False) ∧
    (NeedsEqRefl S (LocalFormula.not (PointFormula.is t)) .pos s x y ↔ x = s ∧ y = t) ∧
    (NeedsEqPres S (LocalFormula.not (PointFormula.is t)) .neg s x y ↔ x = s ∧ y = t) ∧
    (NeedsEqRefl S (LocalFormula.not (PointFormula.is t)) .neg s x y ↔ False) := by
  simp [NeedsEqPres, NeedsEqRefl, NeedsAtomPos, NeedsAtomNeg, PointFormula.is, Polarity.flip]

/-- Distinguishing **lack of cover** from **a false target formula**:
1. Whenever `CoversOutgoingAt` fails at `s`, `□ ⊤` STILL holds at `f s` (showing why
   an uncovered successor causes a transfer refusal/pending rather than falsifying `□ ⊤`).
2. Yet whenever `s` has a single-class successor `t` in `S` (`∀ y, S.Step s y → S.Equiv y t`)
   and `T` has an uncovered successor `y'` separated from `f t`, the SAME lack of cover
   genuinely falsifies `□ (is t)` (`satPoint S (□ (is t)) s` holds while
   `¬ satPoint T (□ (is (f t))) (f s)`). -/
theorem lack_of_cover_vs_false_formula {S T : GSLT.{0}} (f : S.Term → T.Term) (s t : S.Term)
    {y' : T.Term}
    (hsrc_only : ∀ y, S.Step s y → S.Equiv y t)
    (heq_pres : ∀ {u v}, S.Equiv u v → T.Equiv (f u) (f v))
    (htgt_step : T.Step (f s) y')
    (hsep : ¬ T.Equiv (f t) y') :
    ¬ CoversOutgoingAt S T f s ∧
    satPoint T (LocalFormula.box LocalFormula.top) (f s) ∧
    satPoint S (LocalFormula.box (PointFormula.is t)) s ∧
    ¬ satPoint T ((LocalFormula.box (PointFormula.is t)).map f) (f s) := by
  refine ⟨?_, fun _ _ => trivial, fun y hy => hsrc_only y hy, ?_⟩
  · intro hcov
    obtain ⟨y, hy, hfy⟩ := hcov y' htgt_step
    have hft : T.Equiv (f t) (f y) := heq_pres (S.equations.iseqv.symm (hsrc_only y hy))
    exact hsep (T.equations.iseqv.trans hft hfy)
  · intro hbox
    exact hsep (T.equations.iseqv.symm (hbox y' htgt_step))

end PolarityAndCoverDistinction

end ModuleInstallationsAndSeparations

/-! ## Section 5: Concrete finite declared theories (positive transport and all 4 obstruction classes) -/

section ConcreteDeclaredTheories

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule Pattern TypeExpr)
open JudgmentTelescopes (Section Header)
open Observations.CollectionRetypes
open ConversionCoherence (StepStar)

section PlainNFHelpers

/-- Helper to convert a `propose` certificate into `Valid`. -/
theorem valid_of_propose {e : Entry} {qs : List Check} (fuel : Nat)
    (h : (propose e fuel qs).isSome) : Valid e qs := by
  obtain ⟨_, proof⟩ := Option.isSome_iff_exists.mp h
  exact proposed _ _ _ proof

private theorem stepStar_app1_const {n : Nat} {c : DeclName} {x w : Term n}
    (h : StepStar Tower.rules (.app (.const c) x) w) :
    ∃ x', w = .app (.const c) x' ∧ StepStar Tower.rules x x' := by
  have aux : ∀ {u w : Term n}, StepStar Tower.rules u w →
      ∀ x, u = .app (.const c) x → ∃ x', w = .app (.const c) x' ∧ StepStar Tower.rules x x' := by
    intro u w hr
    induction hr with
    | refl => intro x hx; exact ⟨x, hx, .refl⟩
    | tail _ hstep ih =>
      intro x hx
      obtain ⟨x₁, rfl, hx₁⟩ := ih x hx
      cases hstep with
      | congAppFun h' => exact False.elim (normalForm_const c _ h')
      | congAppArg h' => exact ⟨_, rfl, hx₁.tail h'⟩
      | root e => exact e.elim
  exact aux h x rfl

private theorem stepStar_app2_const {n : Nat} {c : DeclName} {x y w : Term n}
    (h : StepStar Tower.rules (.app (.app (.const c) x) y) w) :
    ∃ x' y', w = .app (.app (.const c) x') y' ∧
      StepStar Tower.rules x x' ∧ StepStar Tower.rules y y' := by
  have aux : ∀ {u w : Term n}, StepStar Tower.rules u w →
      ∀ x y, u = .app (.app (.const c) x) y →
      ∃ x' y', w = .app (.app (.const c) x') y' ∧
        StepStar Tower.rules x x' ∧ StepStar Tower.rules y y' := by
    intro u w hr
    induction hr with
    | refl => intro x y hxy; exact ⟨x, y, hxy, .refl, .refl⟩
    | tail _ hstep ih =>
      intro x y hxy
      obtain ⟨x₁, y₁, rfl, hx₁, hy₁⟩ := ih x y hxy
      cases hstep with
      | congAppFun h' =>
        cases h' with
        | congAppFun h'' => exact False.elim (normalForm_const c _ h'')
        | congAppArg h'' => exact ⟨_, y₁, rfl, hx₁.tail h'', hy₁⟩
        | root e => exact e.elim
      | congAppArg h' => exact ⟨x₁, _, rfl, hx₁, hy₁.tail h'⟩
      | root e => exact e.elim
  exact aux h x y rfl

private theorem stepStar_to_conv {n : Nat} {x y : Term n} (h : StepStar Tower.rules x y) :
    Conv Tower.rules.headEq x y Tower.rules.computation := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact .trans _ _ _ ih (.rel _ _ hstep)

theorem related_nf_eq {T : Motion.Theory} (hplain : Motion.Display.plainTerms T) {n : Nat}
    {u v : Term n} (hu : NormalForm u) (hv : NormalForm v) (hfree : BagSetLitFree v)
    (hrel : Related T u v) : u = v :=
  normalForm_conv_eq hu hv
    (related_to_conv_of_bagSetFreeNormalizable_right hplain hrel
      (bagSetFreeNormalizable_of_free hfree)).1

theorem related_app1_const_ne_const {T : Motion.Theory} (hplain : Motion.Display.plainTerms T)
    {n : Nat} {c d : DeclName} {x : Term n} (hd : isBagSetHead d = false) :
    ¬ Related T (.app (.const c) x) (.const d) := by
  intro hrel
  have hconv := (related_to_conv_of_bagSetFreeNormalizable_right hplain hrel
    (bagSetFreeNormalizable_of_free (bagSetLitFree_const hd))).1
  obtain ⟨w, hl, hr⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric hconv
  obtain ⟨x', hwl, _⟩ := stepStar_app1_const hl
  have hwr := normalForm_stepStar_eq (normalForm_const d) hr
  rw [hwl] at hwr
  cases hwr

theorem related_app2_const_ne_const {T : Motion.Theory} (hplain : Motion.Display.plainTerms T)
    {n : Nat} {c d : DeclName} {x y : Term n} (hd : isBagSetHead d = false) :
    ¬ Related T (.app (.app (.const c) x) y) (.const d) := by
  intro hrel
  have hconv := (related_to_conv_of_bagSetFreeNormalizable_right hplain hrel
    (bagSetFreeNormalizable_of_free (bagSetLitFree_const hd))).1
  obtain ⟨w, hl, hr⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric hconv
  obtain ⟨x', y', hwl, _, _⟩ := stepStar_app2_const hl
  have hwr := normalForm_stepStar_eq (normalForm_const d) hr
  rw [hwl] at hwr
  cases hwr

theorem related_app1_const_ne_app2 {T : Motion.Theory} (hplain : Motion.Display.plainTerms T)
    {n : Nat} {c d : DeclName} {x a b : Term n}
    (ha : NormalForm a) (hb : NormalForm b)
    (hfree : BagSetLitFree (.app (.app (.const d) a) b)) :
    ¬ Related T (.app (.const c) x) (.app (.app (.const d) a) b) := by
  intro hrel
  have hconv := (related_to_conv_of_bagSetFreeNormalizable_right hplain hrel
    (bagSetFreeNormalizable_of_free hfree)).1
  obtain ⟨w, hl, hr⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric hconv
  obtain ⟨x', hwl, _⟩ := stepStar_app1_const hl
  have hnf : NormalForm (.app (.app (.const d) a) b) :=
    normalForm_app (normalForm_app (normalForm_const d) ha (fun _ h => nomatch h)) hb (fun _ h => nomatch h)
  have hwr := normalForm_stepStar_eq hnf hr
  rw [hwl] at hwr
  cases hwr

theorem related_app2_const_ne_app1 {T : Motion.Theory} (hplain : Motion.Display.plainTerms T)
    {n : Nat} {c d : DeclName} {x y a : Term n}
    (ha : NormalForm a) (hfree : BagSetLitFree (.app (.const d) a)) :
    ¬ Related T (.app (.app (.const c) x) y) (.app (.const d) a) := by
  intro hrel
  have hconv := (related_to_conv_of_bagSetFreeNormalizable_right hplain hrel
    (bagSetFreeNormalizable_of_free hfree)).1
  obtain ⟨w, hl, hr⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric hconv
  obtain ⟨x', y', hwl, _, _⟩ := stepStar_app2_const hl
  have hnf : NormalForm (.app (.const d) a) :=
    normalForm_app (normalForm_const d) ha (fun _ h => nomatch h)
  have hwr := normalForm_stepStar_eq hnf hr
  rw [hwl] at hwr
  cases hwr

theorem related_app1_const_inv {T : Motion.Theory} (hplain : Motion.Display.plainTerms T)
    {n : Nat} {c d : DeclName} {x a : Term n}
    (ha : NormalForm a) (hfree : BagSetLitFree (.app (.const d) a))
    (hrel : Related T (.app (.const c) x) (.app (.const d) a)) :
    c = d ∧ Related T x a := by
  have hconv := (related_to_conv_of_bagSetFreeNormalizable_right hplain hrel
    (bagSetFreeNormalizable_of_free hfree)).1
  obtain ⟨w, hl, hr⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric hconv
  obtain ⟨x', hwl, hx⟩ := stepStar_app1_const hl
  have hnf : NormalForm (.app (.const d) a) :=
    normalForm_app (normalForm_const d) ha (fun _ h => nomatch h)
  have hwr := normalForm_stepStar_eq hnf hr
  rw [hwl] at hwr
  obtain ⟨hcd, rfl⟩ := Tm.app.inj hwr
  exact ⟨Tm.const.inj hcd, .computation (stepStar_to_conv hx)⟩

theorem related_app2_const_inv {T : Motion.Theory} (hplain : Motion.Display.plainTerms T)
    {n : Nat} {c d : DeclName} {x y a b : Term n}
    (ha : NormalForm a) (hb : NormalForm b)
    (hfree : BagSetLitFree (.app (.app (.const d) a) b))
    (hrel : Related T (.app (.app (.const c) x) y) (.app (.app (.const d) a) b)) :
    c = d ∧ Related T x a ∧ Related T y b := by
  have hconv := (related_to_conv_of_bagSetFreeNormalizable_right hplain hrel
    (bagSetFreeNormalizable_of_free hfree)).1
  obtain ⟨w, hl, hr⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric hconv
  obtain ⟨x', y', hwl, hx, hy⟩ := stepStar_app2_const hl
  have hnf : NormalForm (.app (.app (.const d) a) b) :=
    normalForm_app (normalForm_app (normalForm_const d) ha (fun _ h => nomatch h)) hb (fun _ h => nomatch h)
  have hwr := normalForm_stepStar_eq hnf hr
  rw [hwl] at hwr
  obtain ⟨h1, rfl⟩ := Tm.app.inj hwr
  obtain ⟨hcd, rfl⟩ := Tm.app.inj h1
  exact ⟨Tm.const.inj hcd, .computation (stepStar_to_conv hx), .computation (stepStar_to_conv hy)⟩

/-- Display-closed predicate identifying a closed point (depth 0, empty assumptions)
whose endpoint type and value are `Motion.Display.Related` to `(ty, target)`. -/
def ClosedValueRel (P : Program) (ty target : ∀ {n : Nat}, Term n) :
    Point P.root.judgments → Prop :=
  fun p => p.depth = 0 ∧ p.assumptions = [] ∧
    Related P.root p.endpoint.type ty ∧ Related P.root p.endpoint.value target

theorem displayRespects_closedValueRel (P : Program) (ty target : ∀ {n : Nat}, Term n) :
    DisplayRespects P (ClosedValueRel P ty target) := by
  intro n Γ hs ks a b facts hty hval
  have hass : hs = [] ↔ ks = [] := by
    constructor
    · intro h; subst h
      exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mpr hq)
    · intro h; subst h
      exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mp hq)
  exact ⟨fun ⟨hd, ha, ht, hv⟩ => ⟨hd, hass.mp ha, .trans (.symm hty) ht, .trans (.symm hval) hv⟩,
    fun ⟨hd, ha, ht, hv⟩ => ⟨hd, hass.mpr ha, .trans hty ht, .trans hval hv⟩⟩

theorem closedValueRel_to_displayEquiv {P : Program} {ty target : ∀ {n : Nat}, Term n}
    {y z : P.State}
    (hz : z.val = ⟨0, .nil, [], ⟨ty, target⟩⟩)
    (hy : ClosedValueRel P ty target y.val) :
    (displayGraph P).Equiv y z := by
  rcases hy with ⟨hd, ha, ht, hv⟩
  rcases y with ⟨⟨n, Γ, hs, e⟩, hy'⟩
  dsimp only at hd ha ht hv
  subst hd
  cases Γ
  subst ha
  exact displayPointRelated_to_displayEquiv
    ⟨0, .nil, [], [], e, ⟨ty, target⟩, rfl, hz, fun _ => Iff.rfl, ht, hv⟩

theorem displayRespects_valueRel (P : Program) (target : ∀ {n : Nat}, Term n) :
    DisplayRespects P (fun p => Related P.root p.endpoint.value target) := by
  intro n Γ hs ks a b _ _ hval
  exact ⟨fun h => .trans (.symm hval) h, fun h => .trans hval h⟩

theorem displayRespects_false (P : Program) : DisplayRespects P (fun _ => False) := by
  intro _ _ _ _ _ _ _ _ _; exact Iff.rfl

theorem requestDisplayRespects_false (P : Program) : RequestDisplayRespects P (fun _ => False) := by
  intro _ _ _ _ _ _ _ _; exact Iff.rfl

theorem words_subst_mem : ∀ {m n : Nat} (σ : Assignment m n) (t : Term m) (w : String),
    w ∈ Motion.words (subst σ t) → w ∈ Motion.words t ∨ ∃ i, w ∈ Motion.words (σ i)
  | _, _, _, .var i, _, hw => .inr ⟨i, hw⟩
  | _, _, _, .head _, _, hw => .inl hw
  | _, _, _, .const _, _, hw => .inl hw
  | _, _, σ, .pi a b, w, hw => by
    simp only [subst, Motion.words, List.mem_append] at hw ⊢
    rcases hw with ha | hb
    · exact (words_subst_mem σ a w ha).imp Or.inl id
    · rcases words_subst_mem (liftSub σ) b w hb with hb' | ⟨i, hi⟩
      · exact .inl (.inr hb')
      · cases i using Fin.cases with
        | zero => simp [liftSub, Motion.words] at hi
        | succ j =>
          simp only [liftSub, Fin.cases_succ, Motion.words_rename] at hi
          exact .inr ⟨j, hi⟩
  | _, _, σ, .sigma a b, w, hw => by
    simp only [subst, Motion.words, List.mem_append] at hw ⊢
    rcases hw with ha | hb
    · exact (words_subst_mem σ a w ha).imp Or.inl id
    · rcases words_subst_mem (liftSub σ) b w hb with hb' | ⟨i, hi⟩
      · exact .inl (.inr hb')
      · cases i using Fin.cases with
        | zero => simp [liftSub, Motion.words] at hi
        | succ j =>
          simp only [liftSub, Fin.cases_succ, Motion.words_rename] at hi
          exact .inr ⟨j, hi⟩
  | _, _, σ, .id a x y, w, hw => by
    simp only [subst, Motion.words, List.mem_append] at hw ⊢
    rcases hw with (ha | hx) | hy
    · exact (words_subst_mem σ a w ha).imp (fun h => .inl (.inl h)) id
    · exact (words_subst_mem σ x w hx).imp (fun h => .inl (.inr h)) id
    · exact (words_subst_mem σ y w hy).imp Or.inr id
  | _, _, σ, .app a b, w, hw => by
    simp only [subst, Motion.words, List.mem_append] at hw ⊢
    rcases hw with ha | hb
    · exact (words_subst_mem σ a w ha).imp Or.inl id
    · exact (words_subst_mem σ b w hb).imp Or.inr id
  | _, _, σ, .pair a b, w, hw => by
    simp only [subst, Motion.words, List.mem_append] at hw ⊢
    rcases hw with ha | hb
    · exact (words_subst_mem σ a w ha).imp Or.inl id
    · exact (words_subst_mem σ b w hb).imp Or.inr id
  | _, _, σ, .lam b, w, hw => by
    simp only [subst, Motion.words] at hw ⊢
    rcases words_subst_mem (liftSub σ) b w hw with hb | ⟨i, hi⟩
    · exact .inl hb
    · cases i using Fin.cases with
      | zero => simp [liftSub, Motion.words] at hi
      | succ j =>
        simp only [liftSub, Fin.cases_succ, Motion.words_rename] at hi
        exact .inr ⟨j, hi⟩
  | _, _, σ, .fst x, w, hw => words_subst_mem σ x w hw
  | _, _, σ, .snd x, w, hw => words_subst_mem σ x w hw
  | _, _, σ, .refl x, w, hw => words_subst_mem σ x w hw

theorem words_stepCore_mem {n : Nat} {t u : Term n} {w : String}
    (hstep : StepCore Tower.rules.computation Tower.rules.headEq t u)
    (hw : w ∈ Motion.words u) : w ∈ Motion.words t := by
  induction hstep with
  | head _ => simp [Motion.words] at hw
  | betaPi b a =>
    simp only [Motion.words, List.mem_append]
    unfold inst0 at hw
    rcases words_subst_mem (subst0 a) b w hw with hb | ⟨i, hi⟩
    · exact .inl hb
    · cases i using Fin.cases with
      | zero => exact .inr hi
      | succ j => simp [subst0, Motion.words] at hi
  | betaSigmaFst => simp only [Motion.words, List.mem_append]; exact .inl hw
  | betaSigmaSnd => simp only [Motion.words, List.mem_append]; exact .inr hw
  | congPiDom _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp ih id
  | congPiCod _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp id ih
  | congSigmaDom _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp ih id
  | congSigmaCod _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp id ih
  | congIdTy _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp (fun h => h.imp ih id) id
  | congIdLeft _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp (fun h => h.imp id ih) id
  | congIdRight _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp id ih
  | congLam _ ih => exact ih hw
  | congAppFun _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp ih id
  | congAppArg _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp id ih
  | congPairFst _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp ih id
  | congPairSnd _ ih =>
    simp only [Motion.words, List.mem_append] at hw ⊢; exact hw.imp id ih
  | congFst _ ih => exact ih hw
  | congSnd _ ih => exact ih hw
  | congRefl _ ih => exact ih hw
  | root e => exact e.elim

theorem words_stepStar_mem {n : Nat} {t u : Term n} {w : String}
    (hstar : StepStar Tower.rules t u) (hw : w ∈ Motion.words u) : w ∈ Motion.words t := by
  induction hstar with
  | refl => exact hw
  | tail _ hstep ih => exact ih (words_stepCore_mem hstep hw)

/-- In any plain theory, every nominal word occurring in a bag/set-free normal form `v`
already occurs in every term `t` display-related to `v` (β-reduction cannot create words). -/
theorem words_related_nf_mem {T : Motion.Theory} (hplain : Motion.Display.plainTerms T)
    {n : Nat} {t v : Term n} {w : String}
    (hv : NormalForm v) (hfree : BagSetLitFree v) (hrel : Related T t v)
    (hw : w ∈ Motion.words v) : w ∈ Motion.words t := by
  have hconv := (related_to_conv_of_bagSetFreeNormalizable_right hplain hrel
    (bagSetFreeNormalizable_of_free hfree)).1
  obtain ⟨u, hl, hr⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric hconv
  have hu := normalForm_stepStar_eq hv hr
  subst hu
  exact words_stepStar_mem hl hw

theorem no_displayEquiv_of_nf_ne {P : Program}
    (hplain : Motion.Display.plainTerms P.root)
    (hnoEq : ∀ (i : P.root.Index) (ty u v : Term (P.root.atIndex i).size),
      (P.root.atIndex i).conclusion ≠ .equation ty u v)
    (hnoPos : positions P.source = []) (hnoSvc : P.services = [])
    {x y : P.State} {u v : ∀ {n : Nat}, Term n}
    (hx : x.val.endpoint.value = u) (hy : y.val.endpoint.value = v)
    (hu : NormalForm (u (n := y.val.depth))) (hv : NormalForm (v (n := y.val.depth)))
    (hfree : BagSetLitFree (u (n := y.val.depth))) (hne : v (n := y.val.depth) ≠ u (n := y.val.depth)) :
    ¬ (displayGraph P).Equiv x y :=
  no_displayEquiv_of_noEq hnoEq hnoPos hnoSvc
    (S := fun p => Related P.root p.endpoint.value u)
    (displayRespects_valueRel P u)
    (by rw [hx]; exact .same _)
    (fun hrel => by
      change Related P.root y.val.endpoint.value u at hrel
      rw [hy] at hrel
      exact hne (related_nf_eq hplain hv hu hfree hrel))

/-- Build a 1-step `displayGraph P` edge from a closed `P.Claim` step. -/
theorem displayStep_of_closed {P : Program} {x y : P.State}
    (q : P.Claim) (hobs : observe q.val = .step x.val y.val) (hclosed : P.closed q) :
    (displayGraph P).Step x y :=
  sourceStep_to_displayStep ⟨x, y, .refl _, ⟨q, (P.view_step q x y).mpr hobs, hclosed⟩, .refl _⟩

/-- Left transport of a `displayGraph P` step along a `displayGraph P` equivalence. -/
theorem displayStep_resp_left {P : Program} {x x' y : P.State}
    (heq : (displayGraph P).Equiv x x') (hstep : (displayGraph P).Step x y) :
    (displayGraph P).Step x' y := by
  obtain ⟨u', hstep', heq'⟩ := (displayGraph P).rewrites_resp_left heq hstep
  exact (displayGraph P).rewrites_resp_right hstep' ((displayGraph P).equations.iseqv.symm heq')

/-- Unfold `Motion.lower` past `LocalReplies.adapt` when a rule has no local-reply column,
eliminating well-founded `LocalReplies.quantified` before `kernel_reflexivity`. -/
theorem lower_of_no_column {e : Entry} {sig : Signature} {guess : Motion.Suggestions}
    {r : MovementTelescopes.Site} (hcol : Motion.LocalReplies.column r.statement = none) :
    Motion.lower e sig guess r =
      (e.atPosition (some r.afterObjects) >>= fun current =>
       Motion.clause r.statement >>= fun c =>
       DependentJudgments.parameters current c.arguments >>= fun p =>
       Motion.premises current sig guess ⟨p.context, p.names, p.sorts⟩ c.premises >>= fun ps =>
       Motion.result current sig guess ⟨p.context, p.names, p.sorts⟩ c.outcome >>= fun g =>
       some ⟨p.size, p.context, ps, g⟩) := by
  simp only [Motion.lower, Motion.openClause, Motion.LocalReplies.adapt, hcol, bind]

end PlainNFHelpers

/-! ### 5.1 Concrete Family 1 (`OpImg`): Erased step, argument reorder, redex-induced coverage growth, and 2-step expansion -/

namespace ConcreteOpImg

set_option maxRecDepth 100000

def mkC (l c : String) : GrammarRule :=
  { label := l, category := c, params := [], syntaxPattern := [.terminal l] }
def mkU (l p c1 c : String) : GrammarRule :=
  { label := l, category := c, params := [.simple p (.base c1)], syntaxPattern := [] }
def mkB (l p1 c1 p2 c2 c : String) : GrammarRule :=
  { label := l, category := c,
    params := [.simple p1 (.base c1), .simple p2 (.base c2)], syntaxPattern := [] }

def tmT {n : Nat} : Term n := .const `T
def tmA {n : Nat} : Term n := .const `A
def tmB {n : Nat} : Term n := .const `B
def tmC {n : Nat} : Term n := .const `C
def tmDone {n : Nat} : Term n := .const `Done
def tmSeed {n : Nat} : Term n := .const `Seed
def tmMid {n : Nat} : Term n := .const `Mid
def tmWrap {n : Nat} (x : Term n) : Term n := .app (.const `Wrap) x
def tmPair {n : Nat} (x y : Term n) : Term n := .app (.app (.const `Pair) x) y
def tmTrig {n : Nat} (x : Term n) : Term n := .app (.const `Trig) x
def tmKeep {n : Nat} (u v : Term n) : Term n := .app (.app (.const `Keep) u) v
def tmRedex {n : Nat} (x : Term n) : Term n := .app (.const `Redex) x

def constAdvice : Motion.Advice := fun _ _ {_} _ _ => some tmT

/-! #### Source theory `Src` -/

def srcParts : List Section :=
  [.objects (.types [.plain "T"]),
   .objects (.terms [mkC "A" "T", mkC "B" "T", mkC "C" "T", mkC "Done" "T",
     mkU "Wrap" "x" "T" "T", mkB "Pair" "x" "T" "y" "T" "T", mkU "Trig" "x" "T" "T"] [])]

def srcStepSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "OpImgSrc", 0, 0, 0⟩,
   .movement ⟨"Step", [], [], false, .apply "A" [], .apply "B" []⟩, 2⟩

def srcWrapCongSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "OpImgSrc", 1, 0, 0⟩,
   .movement ⟨"WrapCong", [("x", .inl (.base "T")), ("y", .inl (.base "T"))],
     [.proving (.holds .step) [] none (.fvar "x") (.fvar "y")], false,
     .apply "Wrap" [.fvar "x"], .apply "Wrap" [.fvar "y"]⟩, 2⟩

def srcPickLeftSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "OpImgSrc", 2, 0, 0⟩,
   .movement ⟨"PickLeft", [("x", .inl (.base "T")), ("y", .inl (.base "T"))],
     [], false, .apply "Pair" [.fvar "x", .fvar "y"], .fvar "x"⟩, 2⟩

def srcFireTrigSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "OpImgSrc", 3, 0, 0⟩,
   .movement ⟨"FireTrig", [("x", .inl (.base "T"))],
     [.proving (.holds .step) [] none (.fvar "x") (.apply "B" [])], false,
     .apply "Trig" [.fvar "x"], .apply "Done" []⟩, 2⟩

def srcSelection : MovementTelescopes.Selection where
  target := ["OpImgSrc"]
  parts := srcParts
  sites := [srcStepSite, srcWrapCongSite, srcPickLeftSite, srcFireTrigSite]
  distinct := by simp [srcStepSite, srcWrapCongSite, srcPickLeftSite, srcFireTrigSite]

theorem srcCollections : Motion.collections srcSelection = [] := by
  simp [Motion.collections, srcSelection, srcStepSite, srcWrapCongSite, srcPickLeftSite,
    srcFireTrigSite, Motion.hypothesisKinds, Motion.LocalReplies.column,
    Motion.LocalReplies.quantified, patternKinds, patternsKinds, typeExprKinds]

theorem srcDecoded : (assemble srcParts []).toOption.isSome := by
  kernel_reflexivity

def srcEntry : Entry :=
  (assemble srcParts []).toOption.get srcDecoded

def srcStepSch : Motion.Scheme [] :=
  ⟨0, .nil, Motion.together [], .step ⟨tmT, tmA⟩ ⟨tmT, tmB⟩⟩

def srcWrapCongSch : Motion.Scheme [] :=
  ⟨2, .snoc (.snoc .nil tmT) tmT,
   Motion.together [Motion.Guard.ask (.step ⟨tmT, .var 1⟩ ⟨tmT, .var 0⟩), Motion.together []],
   .step ⟨tmT, tmWrap (.var 1)⟩ ⟨tmT, tmWrap (.var 0)⟩⟩

def srcPickLeftSch : Motion.Scheme [] :=
  ⟨2, .snoc (.snoc .nil tmT) tmT, Motion.together [],
   .step ⟨tmT, tmPair (.var 1) (.var 0)⟩ ⟨tmT, .var 1⟩⟩

def srcFireTrigSch : Motion.Scheme [] :=
  ⟨1, .snoc .nil tmT,
   Motion.together [Motion.Guard.ask (.step ⟨tmT, .var 0⟩ ⟨tmT, tmB⟩), Motion.together []],
   .step ⟨tmT, tmTrig (.var 0)⟩ ⟨tmT, tmDone⟩⟩

theorem srcStep_read : Motion.lower srcEntry [] (constAdvice srcEntry srcStepSite) srcStepSite = some srcStepSch := by
  kernel_reflexivity
theorem srcWrapCong_read : Motion.lower srcEntry [] (constAdvice srcEntry srcWrapCongSite) srcWrapCongSite = some srcWrapCongSch := by
  rw [lower_of_no_column (by simp [srcWrapCongSite, Motion.LocalReplies.column, Motion.LocalReplies.quantified])]
  kernel_reflexivity
theorem srcPickLeft_read : Motion.lower srcEntry [] (constAdvice srcEntry srcPickLeftSite) srcPickLeftSite = some srcPickLeftSch := by
  kernel_reflexivity
theorem srcFireTrig_read : Motion.lower srcEntry [] (constAdvice srcEntry srcFireTrigSite) srcFireTrigSite = some srcFireTrigSch := by
  rw [lower_of_no_column (by simp [srcFireTrigSite, Motion.LocalReplies.column, Motion.LocalReplies.quantified])]
  kernel_reflexivity

def srcTheory : Motion.Theory where
  source := srcSelection
  entry := srcEntry
  judgments := []
  sites := [srcStepSch, srcWrapCongSch, srcPickLeftSch, srcFireTrigSch]
  advice := constAdvice
  objects := by rw [srcCollections]; kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by
    change List.mapM _ [srcStepSite, srcWrapCongSite, srcPickLeftSite, srcFireTrigSite] = _
    simp [srcStep_read, srcWrapCong_read, srcPickLeft_read, srcFireTrig_read]

def srcProg : Program where
  source := srcSelection
  root := srcTheory
  selected := by kernel_reflexivity
  services := []

theorem srcPlain : Motion.Display.plainTerms srcTheory := by kernel_reflexivity
theorem srcNoPos : positions srcProg.source = [] := by kernel_reflexivity
theorem srcNoEq : ∀ (i : srcTheory.Index) (ty u v : Term (srcTheory.atIndex i).size),
    (srcTheory.atIndex i).conclusion ≠ .equation ty u v := by
  intro i ty u v
  fin_cases i <;> intro h <;> cases h

/-! #### Target theory `Tgt` -/

def tgtParts : List Section :=
  [.objects (.types [.plain "T"]),
   .objects (.terms [mkC "A" "T", mkC "B" "T", mkC "C" "T", mkC "Done" "T", mkC "Seed" "T",
     mkU "Wrap" "x" "T" "T", mkB "Keep" "u" "T" "v" "T" "T", mkU "Redex" "x" "T" "T"] [])]

def tgtStepSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "OpImgTgt", 0, 0, 0⟩,
   .movement ⟨"Step", [], [], false, .apply "A" [], .apply "B" []⟩, 2⟩

def tgtWrapCongSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "OpImgTgt", 1, 0, 0⟩,
   .movement ⟨"WrapCong", [("x", .inl (.base "T")), ("y", .inl (.base "T"))],
     [.proving (.holds .step) [] none (.fvar "x") (.fvar "y")], false,
     .apply "Wrap" [.fvar "x"], .apply "Wrap" [.fvar "y"]⟩, 2⟩

def tgtKeepRightSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "OpImgTgt", 2, 0, 0⟩,
   .movement ⟨"KeepRight", [("u", .inl (.base "T")), ("v", .inl (.base "T"))],
     [], false, .apply "Keep" [.fvar "u", .fvar "v"], .fvar "v"⟩, 2⟩

def tgtRedexCongSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "OpImgTgt", 3, 0, 0⟩,
   .movement ⟨"RedexCong", [("x", .inl (.base "T")), ("y", .inl (.base "T"))],
     [.proving (.holds .step) [] none (.fvar "x") (.fvar "y")], false,
     .apply "Redex" [.fvar "x"], .apply "Redex" [.fvar "y"]⟩, 2⟩

def tgtFireRedexSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "OpImgTgt", 4, 0, 0⟩,
   .movement ⟨"FireRedex", [("x", .inl (.base "T"))],
     [], false, .apply "Redex" [.fvar "x"], .apply "C" []⟩, 2⟩

def tgtSelection : MovementTelescopes.Selection where
  target := ["OpImgTgt"]
  parts := tgtParts
  sites := [tgtStepSite, tgtWrapCongSite, tgtKeepRightSite, tgtRedexCongSite, tgtFireRedexSite]
  distinct := by simp [tgtStepSite, tgtWrapCongSite, tgtKeepRightSite, tgtRedexCongSite, tgtFireRedexSite]

theorem tgtCollections : Motion.collections tgtSelection = [] := by
  simp [Motion.collections, tgtSelection, tgtStepSite, tgtWrapCongSite, tgtKeepRightSite,
    tgtRedexCongSite, tgtFireRedexSite, Motion.hypothesisKinds, Motion.LocalReplies.column,
    Motion.LocalReplies.quantified, patternKinds, patternsKinds, typeExprKinds]

theorem tgtDecoded : (assemble tgtParts []).toOption.isSome := by
  kernel_reflexivity

def tgtEntry : Entry :=
  (assemble tgtParts []).toOption.get tgtDecoded

def tgtKeepRightSch : Motion.Scheme [] :=
  ⟨2, .snoc (.snoc .nil tmT) tmT, Motion.together [],
   .step ⟨tmT, tmKeep (.var 1) (.var 0)⟩ ⟨tmT, .var 0⟩⟩

def tgtRedexCongSch : Motion.Scheme [] :=
  ⟨2, .snoc (.snoc .nil tmT) tmT,
   Motion.together [Motion.Guard.ask (.step ⟨tmT, .var 1⟩ ⟨tmT, .var 0⟩), Motion.together []],
   .step ⟨tmT, tmRedex (.var 1)⟩ ⟨tmT, tmRedex (.var 0)⟩⟩

def tgtFireRedexSch : Motion.Scheme [] :=
  ⟨1, .snoc .nil tmT, Motion.together [],
   .step ⟨tmT, tmRedex (.var 0)⟩ ⟨tmT, tmC⟩⟩

theorem tgtStep_read : Motion.lower tgtEntry [] (constAdvice tgtEntry tgtStepSite) tgtStepSite = some srcStepSch := by
  kernel_reflexivity
theorem tgtWrapCong_read : Motion.lower tgtEntry [] (constAdvice tgtEntry tgtWrapCongSite) tgtWrapCongSite = some srcWrapCongSch := by
  rw [lower_of_no_column (by simp [tgtWrapCongSite, Motion.LocalReplies.column, Motion.LocalReplies.quantified])]
  kernel_reflexivity
theorem tgtKeepRight_read : Motion.lower tgtEntry [] (constAdvice tgtEntry tgtKeepRightSite) tgtKeepRightSite = some tgtKeepRightSch := by
  kernel_reflexivity
theorem tgtRedexCong_read : Motion.lower tgtEntry [] (constAdvice tgtEntry tgtRedexCongSite) tgtRedexCongSite = some tgtRedexCongSch := by
  rw [lower_of_no_column (by simp [tgtRedexCongSite, Motion.LocalReplies.column, Motion.LocalReplies.quantified])]
  kernel_reflexivity
theorem tgtFireRedex_read : Motion.lower tgtEntry [] (constAdvice tgtEntry tgtFireRedexSite) tgtFireRedexSite = some tgtFireRedexSch := by
  kernel_reflexivity

def tgtTheory : Motion.Theory where
  source := tgtSelection
  entry := tgtEntry
  judgments := []
  sites := [srcStepSch, srcWrapCongSch, tgtKeepRightSch, tgtRedexCongSch, tgtFireRedexSch]
  advice := constAdvice
  objects := by rw [tgtCollections]; kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by
    change List.mapM _ [tgtStepSite, tgtWrapCongSite, tgtKeepRightSite, tgtRedexCongSite, tgtFireRedexSite] = _
    simp [tgtStep_read, tgtWrapCong_read, tgtKeepRight_read, tgtRedexCong_read, tgtFireRedex_read]

def tgtProg : Program where
  source := tgtSelection
  root := tgtTheory
  selected := by kernel_reflexivity
  services := []

theorem tgtPlain : Motion.Display.plainTerms tgtTheory := by kernel_reflexivity
theorem tgtNoPos : positions tgtProg.source = [] := by kernel_reflexivity
theorem tgtNoEq : ∀ (i : tgtTheory.Index) (ty u v : Term (tgtTheory.atIndex i).size),
    (tgtTheory.atIndex i).conclusion ≠ .equation ty u v := by
  intro i ty u v
  fin_cases i <;> intro h <;> cases h

/-! #### Interpretation `opImgMap : ActionOf srcProg tgtProg`
Erases `Trig`/`Done` to `Seed`, reorders `Pair(x, y) ↦ Keep(y, x)`, and wraps `Wrap(x) ↦ Redex(Wrap(x))`. -/

def opImgOpen : OpenAction [] [] where
  symbols c :=
    if c = `Trig then .lam tmSeed
    else if c = `Done then tmSeed
    else if c = `Pair then .lam (.lam (tmKeep (.var 0) (.var 1)))
    else if c = `Wrap then .lam (tmRedex (tmWrap (.var 0)))
    else .const c
  ports i := Fin.elim0 i

theorem opImgMap_typed : OpenAction.Typed srcTheory.signature tgtTheory.signature opImgOpen :=
  OpenAction.checked (valid_of_propose 40 (by kernel_reflexivity))

def opImgMap : ActionOf srcProg tgtProg := ⟨opImgOpen, opImgMap_typed⟩

theorem opImgMap_keeps : KeepsDisplays opImgMap :=
  keepsDisplays_of_displayAction ⟨fun k => by cases k <;> decide, fun i => Fin.elim0 i⟩ srcPlain

/-! #### States and concrete closed steps in `Src` and `Tgt` -/

def aSrc : srcProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def bSrc : srcProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def doneSrc : srcProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmDone⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def trigASrc : srcProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmTrig tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def pairABSrc : srcProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmPair tmA tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def wrapASrc : srcProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmWrap tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def wrapBSrc : srcProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmWrap tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩

def aTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def bTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def cTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmC⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def seedTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmSeed⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def keepBATgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmKeep tmB tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def wrapATgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmWrap tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def wrapBTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmWrap tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def redexWrapATgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmRedex (tmWrap tmA)⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def redexWrapBTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmRedex (tmWrap tmB)⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩

theorem src_step_AB_closed : srcProg.closed ⟨⟨0, .nil, [], .step ⟨tmT, tmA⟩ ⟨tmT, tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
  Program.closed_by_instance ⟨⟨0, by decide⟩, 0, .nil, [], Fin.elim0, rfl, rfl, valid_of_propose 20 (by kernel_reflexivity), nofun⟩

theorem src_trigA_steps_done : (displayGraph srcProg).Step trigASrc doneSrc := by
  have hcl : srcProg.closed ⟨⟨0, .nil, [], .step ⟨tmT, tmTrig tmA⟩ ⟨tmT, tmDone⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨3, by decide⟩, 0, .nil, [], fun _ => tmA, rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), fun q hq => by
        cases hq with
        | head => exact ⟨_, src_step_AB_closed⟩
        | tail _ h => cases h⟩
  exact displayStep_of_closed _ rfl hcl

theorem src_pairAB_steps_a : (displayGraph srcProg).Step pairABSrc aSrc := by
  have hcl : srcProg.closed ⟨⟨0, .nil, [], .step ⟨tmT, tmPair tmA tmB⟩ ⟨tmT, tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨2, by decide⟩, 0, .nil, [], ![tmB, tmA], rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), nofun⟩
  exact displayStep_of_closed _ rfl hcl

theorem src_wrapA_steps_wrapB : (displayGraph srcProg).Step wrapASrc wrapBSrc := by
  have hcl : srcProg.closed ⟨⟨0, .nil, [], .step ⟨tmT, tmWrap tmA⟩ ⟨tmT, tmWrap tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨1, by decide⟩, 0, .nil, [], ![tmB, tmA], rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), fun q hq => by
        cases hq with
        | head => exact ⟨_, src_step_AB_closed⟩
        | tail _ h => cases h⟩
  exact displayStep_of_closed _ rfl hcl

/-! #### Beta-conversion display equivalences for mapped endpoints -/

/-! #### Obstruction #1: Erased step (0 actions) at `Trig(A) ↦ Seed` -/

theorem opImg_trigA_maps_seed : (displayGraph tgtProg).Equiv (opImgMap.state trigASrc) seedTgt := by
  refine displayPointRelated_to_displayEquiv
    ⟨0, .nil, [], [], _, _, rfl, rfl, fun _ => Iff.rfl, .same _, ?_⟩
  change Related tgtTheory (.app (.lam tmSeed) tmA) tmSeed
  exact .computation (.rel _ _ (StepCore.betaPi tmSeed tmA))

theorem opImg_pairAB_maps_keepBA : (displayGraph tgtProg).Equiv (opImgMap.state pairABSrc) keepBATgt := by
  refine displayPointRelated_to_displayEquiv
    ⟨0, .nil, [], [], _, _, rfl, rfl, fun _ => Iff.rfl, .same _, ?_⟩
  change Related tgtTheory (.app (.app (.lam (.lam (tmKeep (.var 0) (.var 1)))) tmA) tmB) (tmKeep tmB tmA)
  refine .trans (.app (.computation (.rel _ _ (StepCore.betaPi _ tmA))) (.same tmB)) ?_
  exact .computation (.rel _ _ (StepCore.betaPi _ tmB))

theorem opImg_wrapA_maps_redexWrapA : (displayGraph tgtProg).Equiv (opImgMap.state wrapASrc) redexWrapATgt := by
  refine displayPointRelated_to_displayEquiv
    ⟨0, .nil, [], [], _, _, rfl, rfl, fun _ => Iff.rfl, .same _, ?_⟩
  change Related tgtTheory (.app (.lam (tmRedex (tmWrap (.var 0)))) tmA) (tmRedex (tmWrap tmA))
  exact .computation (.rel _ _ (StepCore.betaPi _ tmA))

theorem opImg_wrapB_maps_redexWrapB : (displayGraph tgtProg).Equiv (opImgMap.state wrapBSrc) redexWrapBTgt := by
  refine displayPointRelated_to_displayEquiv
    ⟨0, .nil, [], [], _, _, rfl, rfl, fun _ => Iff.rfl, .same _, ?_⟩
  change Related tgtTheory (.app (.lam (tmRedex (tmWrap (.var 0)))) tmB) (tmRedex (tmWrap tmB))
  exact .computation (.rel _ _ (StepCore.betaPi _ tmB))

theorem opImg_a_maps_a : opImgMap.state aSrc = aTgt := Subtype.ext rfl

/-- `Seed` is dead in `Tgt` (no rule's LHS is display-related to `Seed`). -/
theorem tgt_seed_dead : ∀ y : tgtProg.State, ¬ (displayGraph tgtProg).Step seedTgt y := by
  intro y hstep
  exact displayStep_ofNoEq tgtNoEq tgtNoPos rfl
    (fun p => Related tgtTheory p.endpoint.value tmSeed) (fun _ => False) (fun _ => False)
    (displayRespects_valueRel tgtProg tmSeed)
    (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ h => h.elim)
    (fun i _ Γ hs σ _ _ => by
      fin_cases i
      · intro h; exact absurd (Tm.const.inj (related_nf_eq tgtPlain (normalForm_const _) (normalForm_const _)
          (bagSetLitFree_const (by decide)) h)) (by decide)
      · intro h; exact related_app1_const_ne_const tgtPlain (by decide) h
      · intro h; exact related_app2_const_ne_const tgtPlain (by decide) h
      · intro h; exact related_app1_const_ne_const tgtPlain (by decide) h
      · intro h; exact related_app1_const_ne_const tgtPlain (by decide) h)
    (.same _) hstep

theorem tgt_opImg_trigA_dead : ∀ y : tgtProg.State, ¬ (displayGraph tgtProg).Step (opImgMap.state trigASrc) y :=
  fun y hstep => tgt_seed_dead y (displayStep_resp_left opImg_trigA_maps_seed hstep)

/-- **Obstruction #1 (erased step / 0 actions) on concrete `OpImg`:**
At `Trig(A) ↦ Seed`, `◇ ⊤` holds in `Src`, yet `PreservesStepsAt` fails at `Trig(A)`
and `◇ ⊤` is false at `opImgMap.state trigASrc` in `Tgt`. -/
theorem obstruction_erased_step :
    satPoint (displayGraph srcProg) (.dia .top) trigASrc ∧
    ¬ PreservesStepsAt (displayGraph srcProg) (displayGraph tgtProg) opImgMap.state trigASrc ∧
    ¬ satPoint (displayGraph tgtProg) ((LocalFormula.dia .top).map opImgMap.state) (opImgMap.state trigASrc) := by
  refine ⟨⟨doneSrc, src_trigA_steps_done, trivial⟩, ?_, ?_⟩
  · intro hpres
    exact tgt_opImg_trigA_dead _ (hpres doneSrc src_trigA_steps_done)
  · rintro ⟨y, hstep, _⟩
    exact tgt_opImg_trigA_dead y hstep

/-- Even though `opImgMap` erases `Trig(A) ~> Done`, universal observations (`□ φ`)
transport positively at `Trig(A)` (both on `displayGraph` and live Transform) because
`Seed` is dead, giving vacuous `CoversOutgoingAt`. -/
theorem erased_step_box_live_transport (φ : PointFormula (displayGraph srcProg))
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    (Frames.Observation.modal .declared ⟨.pos, trigASrc, .box φ⟩).holds (Frames.live X z prior) →
    (Frames.Observation.modal .declared (Modal.Question.image ⟨.pos, trigASrc, .box φ⟩ opImgMap)).holds
      (Frames.live X z prior) := by
  intro _
  simp only [Frames.Observation.holds, Modal.Question.image]
  exact (satPoint_live_shown_iff tgtProg X z prior _ _).mpr
    (fun y hstep => False.elim (tgt_opImg_trigA_dead y hstep))

/-! #### Positive argument reorder at `Pair(A, B) ↦ Keep(B, A)` -/

theorem src_pairAB_only_steps_a :
    ∀ y : srcProg.State, (displayGraph srcProg).Step pairABSrc y → (displayGraph srcProg).Equiv y aSrc := by
  intro y hstep
  have hrel := displayStep_ofNoEq srcNoEq srcNoPos rfl
    (ClosedValueRel srcProg tmT (tmPair tmA tmB)) (ClosedValueRel srcProg tmT tmA) (fun _ => False)
    (displayRespects_closedValueRel srcProg tmT (tmPair tmA tmB))
    (displayRespects_closedValueRel srcProg tmT tmA)
    (fun _ _ => Iff.rfl) (fun _ h => h.elim)
    (fun i _ Γ hs σ _ _ => by
      fin_cases i
      · rintro ⟨_, _, _, hv⟩
        exact absurd (related_nf_eq srcPlain (normalForm_const _)
          (normalForm_app (normalForm_app (normalForm_const _) (normalForm_const _) (fun _ h => nomatch h))
            (normalForm_const _) (fun _ h => nomatch h))
          (bagSetLitFree_app (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide)))
            (bagSetLitFree_const (by decide))) hv) (by intro h; cases h)
      · rintro ⟨_, _, _, hv⟩
        exact False.elim (related_app1_const_ne_app2 srcPlain (normalForm_const _) (normalForm_const _)
          (bagSetLitFree_app (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide)))
            (bagSetLitFree_const (by decide))) hv)
      · rintro ⟨hd, ha, _, hv⟩
        have hinv := related_app2_const_inv srcPlain (normalForm_const _) (normalForm_const _)
          (bagSetLitFree_app (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide)))
            (bagSetLitFree_const (by decide))) hv
        exact ⟨hd, ha, .same _, hinv.2.1⟩
      · rintro ⟨_, _, _, hv⟩
        exact False.elim (related_app1_const_ne_app2 srcPlain (normalForm_const _) (normalForm_const _)
          (bagSetLitFree_app (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide)))
            (bagSetLitFree_const (by decide))) hv))
    ⟨rfl, rfl, .same _, .same _⟩ hstep
  exact closedValueRel_to_displayEquiv rfl hrel

theorem tgt_keepBA_steps_a : (displayGraph tgtProg).Step keepBATgt aTgt := by
  have hcl : tgtProg.closed ⟨⟨0, .nil, [], .step ⟨tmT, tmKeep tmB tmA⟩ ⟨tmT, tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨2, by decide⟩, 0, .nil, [], ![tmA, tmB], rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), nofun⟩
  exact displayStep_of_closed _ rfl hcl

theorem opImg_pairAB_preservesStepsAt :
    PreservesStepsAt (displayGraph srcProg) (displayGraph tgtProg) opImgMap.state pairABSrc := by
  intro y hstep
  have hya := src_pairAB_only_steps_a y hstep
  have hstep' : (displayGraph tgtProg).Step (opImgMap.state pairABSrc) (opImgMap.state aSrc) := by
    rw [opImg_a_maps_a]
    exact displayStep_resp_left ((displayGraph tgtProg).equations.iseqv.symm opImg_pairAB_maps_keepBA)
      tgt_keepBA_steps_a
  exact (displayGraph tgtProg).rewrites_resp_right hstep'
    (keepsDisplays_displayEquiv_of_noEq opImgMap_keeps srcNoEq srcNoPos rfl
      ((displayGraph srcProg).equations.iseqv.symm hya))

/-- Positive argument reorder (`Pair(x,y) ↦ Keep(y,x)`): `◇ (is A)` transports at
`Pair(A, B)` on both `displayGraph` and live Transform even though `opImgMap` erases `Trig`! -/
theorem reorder_dia_is_live_transport
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    (Frames.Observation.modal .declared ⟨.pos, pairABSrc, .dia (.is aSrc)⟩).holds (Frames.live X z prior) ∧
    (Frames.Observation.modal .declared
      (Modal.Question.image ⟨.pos, pairABSrc, .dia (.is aSrc)⟩ opImgMap)).holds (Frames.live X z prior) := by
  have hsrc : satPoint (displayGraph srcProg) (.dia (.is aSrc)) pairABSrc :=
    ⟨aSrc, src_pairAB_steps_a, (displayGraph srcProg).equations.iseqv.refl _⟩
  have hsrc_live := (satPoint_live_shown_iff srcProg X z prior _ _).mpr hsrc
  have hcert : DeclaredModalCert opImgMap .pos (.dia (.is aSrc)) pairABSrc :=
    DeclaredModalCert.ofNoEq srcNoEq srcNoPos rfl opImgMap_keeps
      (fun _ _ h => by simp [NeedsEqRefl, NeedsAtomNeg] at h)
      (fun x hx => by
        simp [NeedsStepPres] at hx
        subst hx
        exact opImg_pairAB_preservesStepsAt)
      (fun _ h => by simp [NeedsOutCover] at h)
  exact ⟨hsrc_live, declared_modal_live_transport ⟨.pos, pairABSrc, .dia (.is aSrc)⟩ hcert X z prior hsrc_live⟩

/-! #### Obstruction #4a: Redex-induced growing coverage at `Wrap(A) ↦ Redex(Wrap(A))` -/

theorem src_a_only_steps_b :
    ∀ y : srcProg.State, (displayGraph srcProg).Step aSrc y → (displayGraph srcProg).Equiv y bSrc := by
  intro y hstep
  have hrel := displayStep_ofNoEq srcNoEq srcNoPos rfl
    (ClosedValueRel srcProg tmT tmA) (ClosedValueRel srcProg tmT tmB) (fun _ => False)
    (displayRespects_closedValueRel srcProg tmT tmA)
    (displayRespects_closedValueRel srcProg tmT tmB)
    (fun _ _ => Iff.rfl) (fun _ h => h.elim)
    (fun i _ Γ hs σ _ _ => by
      fin_cases i
      · rintro ⟨hd, ha, _, _⟩; exact ⟨hd, ha, .same _, .same _⟩
      · rintro ⟨_, _, _, hv⟩; exact False.elim (related_app1_const_ne_const srcPlain (by decide) hv)
      · rintro ⟨_, _, _, hv⟩; exact False.elim (related_app2_const_ne_const srcPlain (by decide) hv)
      · rintro ⟨_, _, _, hv⟩; exact False.elim (related_app1_const_ne_const srcPlain (by decide) hv))
    ⟨rfl, rfl, .same _, .same _⟩ hstep
  exact closedValueRel_to_displayEquiv rfl hrel

private theorem src_index_cases (i : srcTheory.Index) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  rcases i with ⟨i, hi⟩
  have hlt : i < 4 := by simpa [srcTheory, srcSelection] using hi
  simp only [Fin.mk.injEq]
  omega

theorem src_wrapA_only_steps_wrapB :
    ∀ y : srcProg.State, (displayGraph srcProg).Step wrapASrc y → (displayGraph srcProg).Equiv y wrapBSrc := by
  intro y hstep
  have hrel := displayStep_ofNoEq srcNoEq srcNoPos rfl
    (ClosedValueRel srcProg tmT (tmWrap tmA)) (ClosedValueRel srcProg tmT (tmWrap tmB)) (fun _ => False)
    (displayRespects_closedValueRel srcProg tmT (tmWrap tmA))
    (displayRespects_closedValueRel srcProg tmT (tmWrap tmB))
    (fun _ _ => Iff.rfl) (fun _ h => h.elim)
    (fun i _ Γ hs σ _ hch => by
      rcases src_index_cases i with rfl | rfl | rfl | rfl
      · rintro ⟨_, _, _, hv⟩
        exact absurd (related_nf_eq srcPlain (normalForm_const _)
          (normalForm_app (normalForm_const _) (normalForm_const _) (fun _ h => nomatch h))
          (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide))) hv)
          (by intro h; cases h)
      · change Assignment 2 _ at σ
        rintro ⟨hd, ha, _, hv⟩
        have hinv := related_app1_const_inv srcPlain (normalForm_const _)
          (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide))) hv
        obtain ⟨⟨hc, hcl⟩, _⟩ := hch _ List.mem_cons_self
        have hstep_inner : (displayGraph srcProg).Step aSrc ⟨⟨_, Γ, hs, ⟨tmT, σ 0⟩⟩,
            ((Motion.step_points srcTheory rfl).mp hc).2⟩ := by
          have hsrc_pt : (displayGraph srcProg).Equiv aSrc ⟨⟨_, Γ, hs, ⟨tmT, σ 1⟩⟩,
              ((Motion.step_points srcTheory rfl).mp hc).1⟩ := by
            dsimp only at hd ha
            subst hd; cases Γ; subst ha
            exact displayPointRelated_to_displayEquiv
              ⟨0, .nil, [], [], ⟨tmT, tmA⟩, ⟨tmT, σ 1⟩, rfl, rfl, fun _ => Iff.rfl, .same _, .symm hinv.2⟩
          exact displayStep_resp_left ((displayGraph srcProg).equations.iseqv.symm hsrc_pt)
            (displayStep_of_closed ⟨_, hc⟩ rfl hcl)
        have hy_eq := src_a_only_steps_b _ hstep_inner
        have hy_rel : Related srcTheory (σ 0) tmB := by
          have hdisp := displayRespects_of_no_eq_rules srcNoEq srcNoPos rfl
            (S := fun p => Related srcTheory p.endpoint.value tmB)
            (displayRespects_valueRel srcProg tmB) hy_eq
          exact hdisp.mpr (.same _)
        exact ⟨hd, ha, .same _, .app (.same _) hy_rel⟩
      · rintro ⟨_, _, _, hv⟩
        exact False.elim (related_app2_const_ne_app1 srcPlain (normalForm_const _)
          (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide))) hv)
      · rintro ⟨_, _, _, hv⟩
        have hinv := related_app1_const_inv srcPlain (normalForm_const _)
          (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide))) hv
        exact absurd hinv.1 (by decide))
    ⟨rfl, rfl, .same _, .same _⟩ hstep
  exact closedValueRel_to_displayEquiv rfl hrel

theorem tgt_step_AB_closed : tgtProg.closed ⟨⟨0, .nil, [], .step ⟨tmT, tmA⟩ ⟨tmT, tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
  Program.closed_by_instance ⟨⟨0, by decide⟩, 0, .nil, [], Fin.elim0, rfl, rfl, valid_of_propose 20 (by kernel_reflexivity), nofun⟩

theorem tgt_wrapA_steps_wrapB_closed : tgtProg.closed ⟨⟨0, .nil, [], .step ⟨tmT, tmWrap tmA⟩ ⟨tmT, tmWrap tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
  Program.closed_by_instance ⟨⟨1, by decide⟩, 0, .nil, [], ![tmB, tmA], rfl, rfl,
    valid_of_propose 20 (by kernel_reflexivity), fun q hq => by
      cases hq with
      | head => exact ⟨_, tgt_step_AB_closed⟩
      | tail _ h => cases h⟩

theorem tgt_redexWrapA_steps_redexWrapB : (displayGraph tgtProg).Step redexWrapATgt redexWrapBTgt := by
  have hcl : tgtProg.closed ⟨⟨0, .nil, [], .step ⟨tmT, tmRedex (tmWrap tmA)⟩ ⟨tmT, tmRedex (tmWrap tmB)⟩⟩,
      valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨3, by decide⟩, 0, .nil, [], ![tmWrap tmB, tmWrap tmA], rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), fun q hq => by
        cases hq with
        | head => exact ⟨_, tgt_wrapA_steps_wrapB_closed⟩
        | tail _ h => cases h⟩
  exact displayStep_of_closed _ rfl hcl

theorem tgt_redexWrapA_steps_c : (displayGraph tgtProg).Step redexWrapATgt cTgt := by
  have hcl : tgtProg.closed ⟨⟨0, .nil, [], .step ⟨tmT, tmRedex (tmWrap tmA)⟩ ⟨tmT, tmC⟩⟩,
      valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨4, by decide⟩, 0, .nil, [], fun _ => tmWrap tmA, rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), nofun⟩
  exact displayStep_of_closed _ rfl hcl

theorem opImg_wrapA_preservesStepsAt :
    PreservesStepsAt (displayGraph srcProg) (displayGraph tgtProg) opImgMap.state wrapASrc := by
  intro y hstep
  have hy := src_wrapA_only_steps_wrapB y hstep
  have hstep' : (displayGraph tgtProg).Step (opImgMap.state wrapASrc) (opImgMap.state wrapBSrc) :=
    (displayGraph tgtProg).rewrites_resp_right
      (displayStep_resp_left ((displayGraph tgtProg).equations.iseqv.symm opImg_wrapA_maps_redexWrapA)
        tgt_redexWrapA_steps_redexWrapB)
      ((displayGraph tgtProg).equations.iseqv.symm opImg_wrapB_maps_redexWrapB)
  exact (displayGraph tgtProg).rewrites_resp_right hstep'
    (keepsDisplays_displayEquiv_of_noEq opImgMap_keeps srcNoEq srcNoPos rfl
      ((displayGraph srcProg).equations.iseqv.symm hy))

/-- Positive redex-wrap existential transport: `◇ (is (Wrap B))` transports at `Wrap(A)`
on both `displayGraph` and live Transform even though `Wrap(x) ↦ Redex(Wrap(x))` adds a
new outgoing `FireRedex` transition to `C`. -/
theorem redex_wrap_dia_live_transport
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    (Frames.Observation.modal .declared ⟨.pos, wrapASrc, .dia (.is wrapBSrc)⟩).holds (Frames.live X z prior) ∧
    (Frames.Observation.modal .declared
      (Modal.Question.image ⟨.pos, wrapASrc, .dia (.is wrapBSrc)⟩ opImgMap)).holds (Frames.live X z prior) := by
  have hsrc : satPoint (displayGraph srcProg) (.dia (.is wrapBSrc)) wrapASrc :=
    ⟨wrapBSrc, src_wrapA_steps_wrapB, (displayGraph srcProg).equations.iseqv.refl _⟩
  have hsrc_live := (satPoint_live_shown_iff srcProg X z prior _ _).mpr hsrc
  have hcert : DeclaredModalCert opImgMap .pos (.dia (.is wrapBSrc)) wrapASrc :=
    DeclaredModalCert.ofNoEq srcNoEq srcNoPos rfl opImgMap_keeps
      (fun _ _ h => by simp [NeedsEqRefl, NeedsAtomNeg] at h)
      (fun x hx => by
        simp [NeedsStepPres] at hx
        subst hx
        exact opImg_wrapA_preservesStepsAt)
      (fun _ h => by simp [NeedsOutCover] at h)
  exact ⟨hsrc_live, declared_modal_live_transport ⟨.pos, wrapASrc, .dia (.is wrapBSrc)⟩ hcert X z prior hsrc_live⟩

/-- **Obstruction #4a (redex-induced growing successor coverage) + cover vs truth on concrete `OpImg`:**
At `Wrap(A) ↦ Redex(Wrap(A))`, `FireRedex` adds an uncovered step `Redex(Wrap(A)) ~> C` separated
from `Redex(Wrap(B))`:
1. `CoversOutgoingAt` FAILS at `Wrap(A)`;
2. `□ ⊤` STILL HOLDS at `opImgMap.state wrapASrc` (lack of cover ≠ false `□ ⊤`!);
3. `□ (is (Wrap B))` holds at `Wrap(A)` in `Src`, yet is GENUINELY FALSIFIED at `opImgMap.state wrapASrc` in `Tgt`. -/
theorem obstruction_growing_coverage_redex :
    ¬ CoversOutgoingAt (displayGraph srcProg) (displayGraph tgtProg) opImgMap.state wrapASrc ∧
    satPoint (displayGraph tgtProg) (.box .top) (opImgMap.state wrapASrc) ∧
    satPoint (displayGraph srcProg) (.box (.is wrapBSrc)) wrapASrc ∧
    ¬ satPoint (displayGraph tgtProg) ((LocalFormula.box (.is wrapBSrc)).map opImgMap.state)
      (opImgMap.state wrapASrc) := by
  have htgt_step : (displayGraph tgtProg).Step (opImgMap.state wrapASrc) cTgt :=
    displayStep_resp_left ((displayGraph tgtProg).equations.iseqv.symm opImg_wrapA_maps_redexWrapA)
      tgt_redexWrapA_steps_c
  have hsep : ¬ (displayGraph tgtProg).Equiv (opImgMap.state wrapBSrc) cTgt := by
    intro heq
    have hred : (displayGraph tgtProg).Equiv redexWrapBTgt cTgt :=
      (displayGraph tgtProg).equations.iseqv.trans
        ((displayGraph tgtProg).equations.iseqv.symm opImg_wrapB_maps_redexWrapB) heq
    exact no_displayEquiv_of_noEq tgtNoEq tgtNoPos rfl
      (S := fun p => Related tgtTheory p.endpoint.value tmC)
      (displayRespects_valueRel tgtProg tmC)
      (by exact .same _)
      (fun hrel => related_app1_const_ne_const tgtPlain (by decide) hrel)
      ((displayGraph tgtProg).equations.iseqv.symm hred)
  exact lack_of_cover_vs_false_formula (S := displayGraph srcProg) (T := displayGraph tgtProg)
    opImgMap.state wrapASrc wrapBSrc
    src_wrapA_only_steps_wrapB
    (keepsDisplays_displayEquiv_of_noEq opImgMap_keeps srcNoEq srcNoPos rfl)
    htgt_step hsep

/-! #### Obstruction #2: Expanded step (2 actions) `A ~> B` → `A ~> Mid ~> B` -/

def expSrcParts : List Section :=
  [.objects (.types [.plain "T"]),
   .objects (.terms [mkC "A" "T", mkC "B" "T"] [])]

def expSrcSelection : MovementTelescopes.Selection where
  target := ["ExpandSrc"]
  parts := expSrcParts
  sites := [srcStepSite]
  distinct := by simp [srcStepSite]

theorem expSrcCollections : Motion.collections expSrcSelection = [] := by
  simp [Motion.collections, expSrcSelection, srcStepSite, Motion.LocalReplies.column,
    patternKinds, patternsKinds]

theorem expSrcDecoded : (assemble expSrcParts []).toOption.isSome := by
  kernel_reflexivity

def expSrcEntry : Entry :=
  (assemble expSrcParts []).toOption.get expSrcDecoded

theorem expSrcStep_read : Motion.lower expSrcEntry [] (constAdvice expSrcEntry srcStepSite) srcStepSite = some srcStepSch := by
  kernel_reflexivity

def expSrcTheory : Motion.Theory where
  source := expSrcSelection
  entry := expSrcEntry
  judgments := []
  sites := [srcStepSch]
  advice := constAdvice
  objects := by rw [expSrcCollections]; kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by change List.mapM _ [srcStepSite] = _; simp [expSrcStep_read]

def expSrcProg : Program where
  source := expSrcSelection
  root := expSrcTheory
  selected := by kernel_reflexivity
  services := []

def expTgtParts : List Section :=
  [.objects (.types [.plain "T"]),
   .objects (.terms [mkC "A" "T", mkC "Mid" "T", mkC "B" "T"] [])]

def expStep1Site : MovementTelescopes.Site :=
  ⟨⟨[], 0, "ExpandTgt", 0, 0, 0⟩,
   .movement ⟨"Step1", [], [], false, .apply "A" [], .apply "Mid" []⟩, 2⟩

def expStep2Site : MovementTelescopes.Site :=
  ⟨⟨[], 0, "ExpandTgt", 1, 0, 0⟩,
   .movement ⟨"Step2", [], [], false, .apply "Mid" [], .apply "B" []⟩, 2⟩

def expTgtSelection : MovementTelescopes.Selection where
  target := ["ExpandTgt"]
  parts := expTgtParts
  sites := [expStep1Site, expStep2Site]
  distinct := by simp [expStep1Site, expStep2Site]

theorem expTgtCollections : Motion.collections expTgtSelection = [] := by
  simp [Motion.collections, expTgtSelection, expStep1Site, expStep2Site,
    Motion.LocalReplies.column, patternKinds, patternsKinds]

theorem expTgtDecoded : (assemble expTgtParts []).toOption.isSome := by
  kernel_reflexivity

def expTgtEntry : Entry :=
  (assemble expTgtParts []).toOption.get expTgtDecoded

def expStep1Sch : Motion.Scheme [] := ⟨0, .nil, Motion.together [], .step ⟨tmT, tmA⟩ ⟨tmT, tmMid⟩⟩
def expStep2Sch : Motion.Scheme [] := ⟨0, .nil, Motion.together [], .step ⟨tmT, tmMid⟩ ⟨tmT, tmB⟩⟩

theorem expStep1_read : Motion.lower expTgtEntry [] (constAdvice expTgtEntry expStep1Site) expStep1Site = some expStep1Sch := by
  kernel_reflexivity
theorem expStep2_read : Motion.lower expTgtEntry [] (constAdvice expTgtEntry expStep2Site) expStep2Site = some expStep2Sch := by
  kernel_reflexivity

def expTgtTheory : Motion.Theory where
  source := expTgtSelection
  entry := expTgtEntry
  judgments := []
  sites := [expStep1Sch, expStep2Sch]
  advice := constAdvice
  objects := by rw [expTgtCollections]; kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by
    change List.mapM _ [expStep1Site, expStep2Site] = _
    simp [expStep1_read, expStep2_read]

def expTgtProg : Program where
  source := expTgtSelection
  root := expTgtTheory
  selected := by kernel_reflexivity
  services := []

theorem expTgtPlain : Motion.Display.plainTerms expTgtTheory := by kernel_reflexivity
theorem expTgtNoPos : positions expTgtProg.source = [] := by kernel_reflexivity
theorem expTgtNoEq : ∀ (i : expTgtTheory.Index) (ty u v : Term (expTgtTheory.atIndex i).size),
    (expTgtTheory.atIndex i).conclusion ≠ .equation ty u v := by
  intro i ty u v; fin_cases i <;> intro h <;> cases h

def expandOpen : OpenAction [] [] := OpenAction.identity []

theorem expandMap_typed : OpenAction.Typed expSrcTheory.signature expTgtTheory.signature expandOpen :=
  OpenAction.checked (valid_of_propose 40 (by kernel_reflexivity))

def expandMap : ActionOf expSrcProg expTgtProg := ⟨expandOpen, expandMap_typed⟩

def expASrc : expSrcProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def expBSrc : expSrcProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def expATgt : expTgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def expMidTgt : expTgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmMid⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def expBTgt : expTgtProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩

theorem expSrc_A_steps_B : (displayGraph expSrcProg).Step expASrc expBSrc :=
  displayStep_of_closed ⟨⟨0, .nil, [], .step ⟨tmT, tmA⟩ ⟨tmT, tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ rfl
    (Program.closed_by_instance ⟨⟨0, by decide⟩, 0, .nil, [], Fin.elim0, rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), nofun⟩)

theorem expTgt_A_steps_Mid : (displayGraph expTgtProg).Step expATgt expMidTgt :=
  displayStep_of_closed ⟨⟨0, .nil, [], .step ⟨tmT, tmA⟩ ⟨tmT, tmMid⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ rfl
    (Program.closed_by_instance ⟨⟨0, by decide⟩, 0, .nil, [], Fin.elim0, rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), nofun⟩)

theorem expTgt_Mid_steps_B : (displayGraph expTgtProg).Step expMidTgt expBTgt :=
  displayStep_of_closed ⟨⟨0, .nil, [], .step ⟨tmT, tmMid⟩ ⟨tmT, tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ rfl
    (Program.closed_by_instance ⟨⟨1, by decide⟩, 0, .nil, [], Fin.elim0, rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), nofun⟩)

theorem expTgt_A_only_steps_Mid :
    ∀ y : expTgtProg.State, (displayGraph expTgtProg).Step expATgt y → Related expTgtTheory y.val.endpoint.value tmMid :=
  fun y hstep => displayStep_ofNoEq expTgtNoEq expTgtNoPos rfl
    (fun p => Related expTgtTheory p.endpoint.value tmA)
    (fun p => Related expTgtTheory p.endpoint.value tmMid)
    (fun _ => False)
    (displayRespects_valueRel expTgtProg tmA) (displayRespects_valueRel expTgtProg tmMid)
    (fun _ _ => Iff.rfl) (fun _ h => h.elim)
    (fun i _ Γ hs σ _ _ => by
      fin_cases i
      · intro _; exact .same _
      · intro h; exact absurd (Tm.const.inj (related_nf_eq expTgtPlain (normalForm_const _) (normalForm_const _)
          (bagSetLitFree_const (by decide)) h)) (by decide))
    (.same _) hstep

/-- **Obstruction #2 (expanded step / 2 actions) on concrete `ExpandSrc → ExpandTgt`:**
`A ~> B` expands to `A ~> Mid ~> B`:
1. `◇ (is B)` holds at `A` in `ExpandSrc`;
2. 2-step reachability `A ~>* B` holds in `ExpandTgt` (valid positive path image);
3. Yet `PreservesStepsAt` FAILS at `A`, and `◇ (is B)` is FALSE at `A` in `ExpandTgt`. -/
theorem obstruction_expanded_step :
    satPoint (displayGraph expSrcProg) (.dia (.is expBSrc)) expASrc ∧
    Relation.ReflTransGen (displayGraph expTgtProg).Step (expandMap.state expASrc) (expandMap.state expBSrc) ∧
    ¬ PreservesStepsAt (displayGraph expSrcProg) (displayGraph expTgtProg) expandMap.state expASrc ∧
    ¬ satPoint (displayGraph expTgtProg) ((LocalFormula.dia (.is expBSrc)).map expandMap.state)
      (expandMap.state expASrc) := by
  have ha : expandMap.state expASrc = expATgt := Subtype.ext rfl
  have hb : expandMap.state expBSrc = expBTgt := Subtype.ext rfl
  have hno_step_B : ¬ (displayGraph expTgtProg).Step expATgt expBTgt := by
    intro hstep
    have hmid := expTgt_A_only_steps_Mid expBTgt hstep
    exact absurd (related_nf_eq expTgtPlain (normalForm_const _) (normalForm_const _)
      (bagSetLitFree_const (by decide)) hmid) (by decide)
  refine ⟨⟨expBSrc, expSrc_A_steps_B, (displayGraph expSrcProg).equations.iseqv.refl _⟩,
    ?_, ?_, ?_⟩
  · rw [ha, hb]
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single expTgt_A_steps_Mid) expTgt_Mid_steps_B
  · intro hpres
    have hst := hpres expBSrc expSrc_A_steps_B
    rw [ha, hb] at hst
    exact hno_step_B hst
  · rintro ⟨y, hstep, heq⟩
    rw [ha] at hstep
    change (displayGraph expTgtProg).Equiv y (expandMap.state expBSrc) at heq
    rw [hb] at heq
    have hmid := expTgt_A_only_steps_Mid y hstep
    have heq_b : Related expTgtTheory y.val.endpoint.value tmB :=
      (displayRespects_of_no_eq_rules expTgtNoEq expTgtNoPos rfl
        (S := fun p => Related expTgtTheory p.endpoint.value tmB)
        (displayRespects_valueRel expTgtProg tmB) heq).mpr (.same _)
    exact absurd (Tm.const.inj (related_nf_eq expTgtPlain (normalForm_const _) (normalForm_const _)
      (bagSetLitFree_const (by decide)) (.trans (.symm hmid) heq_b))) (by decide)

end ConcreteOpImg

/-! ### 5.2 Concrete Family 2 (`FreshCollapse`): Collapsed freshness (`a # p`), failed `NeedsEqRefl` under negation, and local positive transport despite global non-injectivity -/

namespace ConcreteFreshCollapse

set_option maxRecDepth 100000

open ConcreteOpImg (mkC mkU mkB)

def n1Label : String := Motion.nominalHead "Name" "n1"
def n2Label : String := Motion.nominalHead "Name" "n2"
def n3Label : String := Motion.nominalHead "Name" "n3"
def mLabel : String := Motion.nominalHead "Name" "m"
def kLabel : String := Motion.nominalHead "Name" "k"

def n1Name : DeclName := Lean.Name.mkSimple n1Label
def n2Name : DeclName := Lean.Name.mkSimple n2Label
def n3Name : DeclName := Lean.Name.mkSimple n3Label
def mName : DeclName := Lean.Name.mkSimple mLabel
def kName : DeclName := Lean.Name.mkSimple kLabel

def tmName {n : Nat} : Term n := .const `Name
def tmTerm {n : Nat} : Term n := .const `Term
def tmN1 {n : Nat} : Term n := .const n1Name
def tmN2 {n : Nat} : Term n := .const n2Name
def tmN3 {n : Nat} : Term n := .const n3Name
def tmM {n : Nat} : Term n := .const mName
def tmK {n : Nat} : Term n := .const kName
def tmOk {n : Nat} : Term n := .const `Ok
def tmVar {n : Nat} (x : Term n) : Term n := .app (.const `Var) x
def tmPair {n : Nat} (a p : Term n) : Term n := .app (.app (.const `Pair) a) p

def freshAdvice : Motion.Advice := fun _ _ {_} Γ t =>
  match t with
  | .var i => some (Γ.lookup i)
  | .const `Ok | .app _ _ => some tmTerm
  | _ => some tmName

def srcParts : List Section :=
  [.objects (.types [.plain "Name", .plain "Term"]),
   .objects (.terms [mkC n1Label "Name", mkC n2Label "Name", mkC n3Label "Name",
     mkU "Var" "x" "Name" "Term", mkB "Pair" "a" "Name" "p" "Term" "Term", mkC "Ok" "Term"] [])]

def apartSite (owner : String) : MovementTelescopes.Site :=
  ⟨⟨[], 0, owner, 0, 0, 0⟩,
   .movement ⟨"Apart", [("a", .inl (.base "Name")), ("p", .inl (.base "Term"))],
     [.absent "a" (.fvar "p")], false,
     .apply "Pair" [.fvar "a", .fvar "p"], .apply "Ok" []⟩, 2⟩

def srcSelection : MovementTelescopes.Selection where
  target := ["FreshCollapseSrc"]
  parts := srcParts
  sites := [apartSite "FreshCollapseSrc"]
  distinct := by simp [apartSite]

theorem srcCollections : Motion.collections srcSelection = [] := by
  simp [Motion.collections, srcSelection, apartSite, Motion.hypothesisKinds,
    Motion.LocalReplies.column, Motion.LocalReplies.quantified, patternKinds, patternsKinds, typeExprKinds]

theorem srcDecoded : (assemble srcParts []).toOption.isSome := by kernel_reflexivity
def srcEntry : Entry := (assemble srcParts []).toOption.get srcDecoded

def apartSch : Motion.Scheme [] :=
  ⟨2, .snoc (.snoc .nil tmName) tmTerm,
   Motion.together [Motion.Guard.ask (.absent ⟨tmName, .var 1⟩ ⟨tmTerm, .var 0⟩), Motion.together []],
   .step ⟨tmTerm, tmPair (.var 1) (.var 0)⟩ ⟨tmTerm, tmOk⟩⟩

theorem srcApart_read : Motion.lower srcEntry [] (freshAdvice srcEntry (apartSite "FreshCollapseSrc"))
    (apartSite "FreshCollapseSrc") = some apartSch := by
  rw [lower_of_no_column (by simp [apartSite, Motion.LocalReplies.column, Motion.LocalReplies.quantified])]
  kernel_reflexivity

def srcTheory : Motion.Theory where
  source := srcSelection
  entry := srcEntry
  judgments := []
  sites := [apartSch]
  advice := freshAdvice
  objects := by rw [srcCollections]; kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by change List.mapM _ [apartSite "FreshCollapseSrc"] = _; simp [srcApart_read]

def srcProg : Program where
  source := srcSelection
  root := srcTheory
  selected := by kernel_reflexivity
  services := []

theorem srcPlain : Motion.Display.plainTerms srcTheory := by kernel_reflexivity
theorem srcNoPos : positions srcProg.source = [] := by kernel_reflexivity
theorem srcNoEq : ∀ (i : srcTheory.Index) (ty u v : Term (srcTheory.atIndex i).size),
    (srcTheory.atIndex i).conclusion ≠ .equation ty u v := by
  intro i ty u v; fin_cases i; intro h; cases h

def tgtParts : List Section :=
  [.objects (.types [.plain "Name", .plain "Term"]),
   .objects (.terms [mkC mLabel "Name", mkC kLabel "Name",
     mkU "Var" "x" "Name" "Term", mkB "Pair" "a" "Name" "p" "Term" "Term", mkC "Ok" "Term"] [])]

def tgtSelection : MovementTelescopes.Selection where
  target := ["FreshCollapseTgt"]
  parts := tgtParts
  sites := [apartSite "FreshCollapseTgt"]
  distinct := by simp [apartSite]

theorem tgtCollections : Motion.collections tgtSelection = [] := by
  simp [Motion.collections, tgtSelection, apartSite, Motion.hypothesisKinds,
    Motion.LocalReplies.column, Motion.LocalReplies.quantified, patternKinds, patternsKinds, typeExprKinds]

theorem tgtDecoded : (assemble tgtParts []).toOption.isSome := by kernel_reflexivity
def tgtEntry : Entry := (assemble tgtParts []).toOption.get tgtDecoded

theorem tgtApart_read : Motion.lower tgtEntry [] (freshAdvice tgtEntry (apartSite "FreshCollapseTgt"))
    (apartSite "FreshCollapseTgt") = some apartSch := by
  rw [lower_of_no_column (by simp [apartSite, Motion.LocalReplies.column, Motion.LocalReplies.quantified])]
  kernel_reflexivity

def tgtTheory : Motion.Theory where
  source := tgtSelection
  entry := tgtEntry
  judgments := []
  sites := [apartSch]
  advice := freshAdvice
  objects := by rw [tgtCollections]; kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by change List.mapM _ [apartSite "FreshCollapseTgt"] = _; simp [tgtApart_read]

def tgtProg : Program where
  source := tgtSelection
  root := tgtTheory
  selected := by kernel_reflexivity
  services := []

theorem tgtPlain : Motion.Display.plainTerms tgtTheory := by kernel_reflexivity
theorem tgtNoPos : positions tgtProg.source = [] := by kernel_reflexivity
theorem tgtNoEq : ∀ (i : tgtTheory.Index) (ty u v : Term (tgtTheory.atIndex i).size),
    (tgtTheory.atIndex i).conclusion ≠ .equation ty u v := by
  intro i ty u v; fin_cases i; intro h; cases h

/-- Non-injective interpretation collapsing `N1, N2 ↦ M` while keeping `N3 ↦ K`. -/
def collapseOpen : OpenAction [] [] where
  symbols c :=
    if c = n1Name then tmM
    else if c = n2Name then tmM
    else if c = n3Name then tmK
    else .const c
  ports i := Fin.elim0 i

theorem collapseMap_typed : OpenAction.Typed srcTheory.signature tgtTheory.signature collapseOpen :=
  OpenAction.checked (valid_of_propose 40 (by kernel_reflexivity))

def collapseMap : ActionOf srcProg tgtProg := ⟨collapseOpen, collapseMap_typed⟩

theorem collapseMap_keeps : KeepsDisplays collapseMap :=
  keepsDisplays_of_displayAction ⟨fun k => by cases k <;> decide, fun i => Fin.elim0 i⟩ srcPlain

def n1Src : srcProg.State := ⟨⟨0, .nil, [], ⟨tmName, tmN1⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def n2Src : srcProg.State := ⟨⟨0, .nil, [], ⟨tmName, tmN2⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def n3Src : srcProg.State := ⟨⟨0, .nil, [], ⟨tmName, tmN3⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def okSrc : srcProg.State := ⟨⟨0, .nil, [], ⟨tmTerm, tmOk⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def pair12Src : srcProg.State := ⟨⟨0, .nil, [], ⟨tmTerm, tmPair tmN1 (tmVar tmN2)⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def pair13Src : srcProg.State := ⟨⟨0, .nil, [], ⟨tmTerm, tmPair tmN1 (tmVar tmN3)⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩

def mTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmName, tmM⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def kTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmName, tmK⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def okTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmTerm, tmOk⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def pairMMTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmTerm, tmPair tmM (tmVar tmM)⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def pairMKTgt : tgtProg.State := ⟨⟨0, .nil, [], ⟨tmTerm, tmPair tmM (tmVar tmK)⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩

private theorem headWords_var : Motion.headWords `Var = [] := by decide

theorem src_pair12_steps_ok : (displayGraph srcProg).Step pair12Src okSrc := by
  have habs : srcProg.closed ⟨⟨0, .nil, [], .absent ⟨tmName, tmN1⟩ ⟨tmTerm, tmVar tmN2⟩⟩,
      valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_of_separated
      ((Motion.nominal_absent_iff .nil [] tmName "Name" "n1" ⟨tmTerm, tmVar tmN2⟩).mpr (by
        change "n1" ∉ Motion.headWords `Var ++
          Motion.words (.const (Lean.Name.mkSimple (Motion.nominalHead "Name" "n2")) : Term 0)
        rw [headWords_var, Motion.free_word]
        decide))
  have hcl : srcProg.closed ⟨⟨0, .nil, [], .step ⟨tmTerm, tmPair tmN1 (tmVar tmN2)⟩ ⟨tmTerm, tmOk⟩⟩,
      valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨0, by decide⟩, 0, .nil, [], ![tmVar tmN2, tmN1], rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), fun q hq => by
        cases hq with
        | head => exact ⟨_, habs⟩
        | tail _ h => cases h⟩
  exact displayStep_of_closed _ rfl hcl

theorem src_pair13_steps_ok : (displayGraph srcProg).Step pair13Src okSrc := by
  have habs : srcProg.closed ⟨⟨0, .nil, [], .absent ⟨tmName, tmN1⟩ ⟨tmTerm, tmVar tmN3⟩⟩,
      valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_of_separated
      ((Motion.nominal_absent_iff .nil [] tmName "Name" "n1" ⟨tmTerm, tmVar tmN3⟩).mpr (by
        change "n1" ∉ Motion.headWords `Var ++
          Motion.words (.const (Lean.Name.mkSimple (Motion.nominalHead "Name" "n3")) : Term 0)
        rw [headWords_var, Motion.free_word]
        decide))
  have hcl : srcProg.closed ⟨⟨0, .nil, [], .step ⟨tmTerm, tmPair tmN1 (tmVar tmN3)⟩ ⟨tmTerm, tmOk⟩⟩,
      valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨0, by decide⟩, 0, .nil, [], ![tmVar tmN3, tmN1], rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), fun q hq => by
        cases hq with
        | head => exact ⟨_, habs⟩
        | tail _ h => cases h⟩
  exact displayStep_of_closed _ rfl hcl

theorem tgt_pairMK_steps_ok : (displayGraph tgtProg).Step pairMKTgt okTgt := by
  have habs : tgtProg.closed ⟨⟨0, .nil, [], .absent ⟨tmName, tmM⟩ ⟨tmTerm, tmVar tmK⟩⟩,
      valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_of_separated
      ((Motion.nominal_absent_iff .nil [] tmName "Name" "m" ⟨tmTerm, tmVar tmK⟩).mpr (by
        change "m" ∉ Motion.headWords `Var ++
          Motion.words (.const (Lean.Name.mkSimple (Motion.nominalHead "Name" "k")) : Term 0)
        rw [headWords_var, Motion.free_word]
        decide))
  have hcl : tgtProg.closed ⟨⟨0, .nil, [], .step ⟨tmTerm, tmPair tmM (tmVar tmK)⟩ ⟨tmTerm, tmOk⟩⟩,
      valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨0, by decide⟩, 0, .nil, [], ![tmVar tmK, tmM], rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), fun q hq => by
        cases hq with
        | head => exact ⟨_, habs⟩
        | tail _ h => cases h⟩
  exact displayStep_of_closed _ rfl hcl

private theorem tgt_index_cases (i : tgtTheory.Index) : i = ⟨0, by decide⟩ := by
  rcases i with ⟨i, hi⟩
  have hlt : i < 1 := by simpa [tgtTheory, tgtSelection] using hi
  simp only [Fin.mk.injEq]
  omega

/-- `Pair(M, Var(M))` is genuinely DEAD in `FreshCollapse.Tgt` (even modulo arbitrary
β-conversion in `displayGraph`, because `words` is monotone under β-reduction!). -/
theorem tgt_pairMM_dead : ∀ y : tgtProg.State, ¬ (displayGraph tgtProg).Step pairMMTgt y := by
  intro y hstep
  have hnf_vm : ∀ {n : Nat}, NormalForm (tmVar tmM (n := n)) :=
    fun {_} => normalForm_app (normalForm_const _) (normalForm_const _) (fun _ h => nomatch h)
  have hfree_vm : ∀ {n : Nat}, BagSetLitFree (tmVar tmM (n := n)) :=
    fun {_} => bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide))
  exact displayStep_ofNoEq tgtNoEq tgtNoPos rfl
    (fun p => Related tgtTheory p.endpoint.value (tmPair tmM (tmVar tmM)))
    (fun _ => False) (fun _ => False)
    (displayRespects_valueRel tgtProg (tmPair tmM (tmVar tmM)))
    (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ h => h.elim)
    (fun i _ Γ hs σ _ hch => by
      rcases tgt_index_cases i with rfl
      change Assignment 2 _ at σ
      intro hv
      have hinv := related_app2_const_inv tgtPlain (normalForm_const _) hnf_vm
        (bagSetLitFree_app (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide))) hfree_vm) hv
      dsimp only [subst] at hinv
      have hsep : Motion.separated ⟨_, Γ, hs, .absent ⟨tmName, σ 1⟩ ⟨tmTerm, σ 0⟩⟩ = true :=
        (hch _ List.mem_cons_self).2
      have hm_in : "m" ∈ Motion.words (σ 0) :=
        words_related_nf_mem tgtPlain hnf_vm hfree_vm hinv.2.2 (by
          change "m" ∈ Motion.headWords `Var ++
            Motion.words (.const (Lean.Name.mkSimple (Motion.nominalHead "Name" "m")) : Term _)
          rw [headWords_var, Motion.free_word]
          decide)
      cases ha : σ 1 with
      | var idx =>
        rw [ha] at hinv
        exact absurd (related_nf_eq tgtPlain (normalForm_var idx) (normalForm_const _)
          (bagSetLitFree_const (by decide)) hinv.2.1) (by intro h; cases h)
      | const c =>
        rw [ha] at hinv hsep
        have hcm : c = mName := Tm.const.inj (related_nf_eq tgtPlain (normalForm_const c)
          (normalForm_const _) (bagSetLitFree_const (by decide)) hinv.2.1)
        subst hcm
        have hnot : "m" ∉ Motion.words (σ 0) :=
          (Motion.nominal_absent_iff Γ hs tmName "Name" "m" ⟨tmTerm, σ 0⟩).mp hsep
        exact hnot hm_in
      | head _ | pi _ _ | sigma _ _ | id _ _ _ | lam _ | app _ _ | pair _ _ | fst _ | snd _ | refl _ =>
        rw [ha] at hsep
        simp [Motion.separated] at hsep)
    (.same _) hstep

theorem collapse_pair12_eq : collapseMap.state pair12Src = pairMMTgt := Subtype.ext rfl
theorem collapse_pair13_eq : collapseMap.state pair13Src = pairMKTgt := Subtype.ext rfl
theorem collapse_ok_eq : collapseMap.state okSrc = okTgt := Subtype.ext rfl
theorem collapse_n1_eq : collapseMap.state n1Src = mTgt := Subtype.ext rfl
theorem collapse_n2_eq : collapseMap.state n2Src = mTgt := Subtype.ext rfl
theorem collapse_n3_eq : collapseMap.state n3Src = kTgt := Subtype.ext rfl

/-- **Obstruction #3a (collapsed freshness distinction) on concrete `FreshCollapse`:**
Under non-injective `N1, N2 ↦ M`, `Pair(N1, Var(N2))` steps to `Ok` in `Src` (`◇ ⊤` true),
yet `Pair(M, Var(M))` is genuinely dead in `Tgt` (`¬ PreservesStepsAt`, `◇ ⊤` false),
while `□ ⊤` transports vacuously! -/
theorem obstruction_collapsed_freshness :
    satPoint (displayGraph srcProg) (.dia .top) pair12Src ∧
    ¬ PreservesStepsAt (displayGraph srcProg) (displayGraph tgtProg) collapseMap.state pair12Src ∧
    ¬ satPoint (displayGraph tgtProg) ((LocalFormula.dia .top).map collapseMap.state)
      (collapseMap.state pair12Src) ∧
    satPoint (displayGraph tgtProg) ((LocalFormula.box .top).map collapseMap.state)
      (collapseMap.state pair12Src) := by
  refine ⟨⟨okSrc, src_pair12_steps_ok, trivial⟩, ?_, ?_, fun _ _ => trivial⟩
  · intro hpres
    have h := hpres okSrc src_pair12_steps_ok
    rw [collapse_pair12_eq] at h
    exact tgt_pairMM_dead _ h
  · rintro ⟨y, hstep, _⟩
    rw [collapse_pair12_eq] at hstep
    exact tgt_pairMM_dead y hstep

/-- **Obstruction #3b (failed `NeedsEqRefl` under negation) on concrete `FreshCollapse`:**
At `(N1, N2) ↦ (M, M)`:
1. `¬ (is N2)` holds at `N1` in `Src` (`N1 ≠ N2`);
2. `NeedsEqRefl` is explicitly demanded at `(N1, N2)` by `atom_negation_polarity_table`;
3. Equality reflection FAILS (`M = M` in `Tgt` while `N1 ≠ N2` in `Src`), falsifying `¬ (is M)` at `M`. -/
theorem obstruction_failed_eqRefl_under_negation :
    satPoint (displayGraph srcProg) (.not (.is n2Src)) n1Src ∧
    NeedsEqRefl (displayGraph srcProg) (.not (.is n2Src)) .pos n1Src n1Src n2Src ∧
    ((displayGraph tgtProg).Equiv (collapseMap.state n1Src) (collapseMap.state n2Src) ∧
      ¬ (displayGraph srcProg).Equiv n1Src n2Src) ∧
    ¬ satPoint (displayGraph tgtProg) ((LocalFormula.not (.is n2Src)).map collapseMap.state)
      (collapseMap.state n1Src) := by
  have hneq : ¬ (displayGraph srcProg).Equiv n1Src n2Src :=
    no_displayEquiv_of_nf_ne srcPlain srcNoEq srcNoPos rfl (u := tmN1) (v := tmN2) rfl rfl
      (normalForm_const _) (normalForm_const _) (bagSetLitFree_const (by decide))
      (fun h => absurd (Tm.const.inj h) (by decide))
  have hsame : (displayGraph tgtProg).Equiv (collapseMap.state n1Src) (collapseMap.state n2Src) := by
    rw [collapse_n1_eq, collapse_n2_eq]; exact (displayGraph tgtProg).equations.iseqv.refl _
  refine ⟨hneq, ((atom_negation_polarity_table (displayGraph srcProg) n1Src n2Src n1Src n2Src).2.2.2.2.2.1).mpr ⟨rfl, rfl⟩,
    ⟨hsame, hneq⟩, fun hnot => hnot hsame⟩

/-- Positive local transport without requiring a global `Positive.Route`
(and despite failed `PreservesStepsAt` at `Pair(N1, Var(N2))`):
At `Pair(N1, Var(N3)) ↦ Pair(M, Var(K))` and `(N1, N3) ↦ (M, K)`:
1. `pos: ◇ (is Ok)` transports at `Pair(N1, Var(N3))` (including live Transform via `DeclaredModalCert.ofNoEq`!);
2. `pos: ¬ (is N3)` transports at `N1` (local `EqRefl` holds since `M ≠ K`). -/
theorem retained_freshness_and_eqRefl_live_transport
    {Obj : Type*} {TermObj : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames TermObj Hom) (z : Obj) (prior : G) :
    ((Frames.Observation.modal .declared ⟨.pos, pair13Src, .dia (.is okSrc)⟩).holds (Frames.live X z prior) ∧
     (Frames.Observation.modal .declared
       (Modal.Question.image ⟨.pos, pair13Src, .dia (.is okSrc)⟩ collapseMap)).holds (Frames.live X z prior)) ∧
    ((Frames.Observation.modal .declared ⟨.pos, n1Src, .not (.is n3Src)⟩).holds (Frames.live X z prior) ∧
     (Frames.Observation.modal .declared
       (Modal.Question.image ⟨.pos, n1Src, .not (.is n3Src)⟩ collapseMap)).holds (Frames.live X z prior)) := by
  have hpair13_only_ok : ∀ y : srcProg.State, (displayGraph srcProg).Step pair13Src y →
      (displayGraph srcProg).Equiv y okSrc := by
    intro y hstep
    exact closedValueRel_to_displayEquiv rfl (displayStep_ofNoEq srcNoEq srcNoPos rfl
      (ClosedValueRel srcProg tmTerm (tmPair tmN1 (tmVar tmN3)))
      (ClosedValueRel srcProg tmTerm tmOk) (fun _ => False)
      (displayRespects_closedValueRel srcProg tmTerm (tmPair tmN1 (tmVar tmN3)))
      (displayRespects_closedValueRel srcProg tmTerm tmOk)
      (fun _ _ => Iff.rfl) (fun _ h => h.elim)
      (fun i _ Γ hs σ _ _ => by fin_cases i; rintro ⟨hd, ha, _, _⟩; exact ⟨hd, ha, .same _, .same _⟩)
      ⟨rfl, rfl, .same _, .same _⟩ hstep)
  have hpres13 : PreservesStepsAt (displayGraph srcProg) (displayGraph tgtProg) collapseMap.state pair13Src := by
    intro y hstep
    have hy := hpair13_only_ok y hstep
    have hstep' : (displayGraph tgtProg).Step (collapseMap.state pair13Src) (collapseMap.state okSrc) := by
      rw [collapse_pair13_eq, collapse_ok_eq]; exact tgt_pairMK_steps_ok
    exact (displayGraph tgtProg).rewrites_resp_right hstep'
      (keepsDisplays_displayEquiv_of_noEq collapseMap_keeps srcNoEq srcNoPos rfl
        ((displayGraph srcProg).equations.iseqv.symm hy))
  have hcert1 : DeclaredModalCert collapseMap .pos (.dia (.is okSrc)) pair13Src :=
    DeclaredModalCert.ofNoEq srcNoEq srcNoPos rfl collapseMap_keeps
      (fun _ _ h => by simp [NeedsEqRefl, NeedsAtomNeg] at h)
      (fun x hx => by simp [NeedsStepPres] at hx; subst hx; exact hpres13)
      (fun _ h => by simp [NeedsOutCover] at h)
  have hsrc1 := (satPoint_live_shown_iff srcProg X z prior (.dia (.is okSrc)) pair13Src).mpr
    ⟨okSrc, src_pair13_steps_ok, (displayGraph srcProg).equations.iseqv.refl _⟩
  have hmk_neq : ¬ (displayGraph tgtProg).Equiv mTgt kTgt :=
    no_displayEquiv_of_nf_ne tgtPlain tgtNoEq tgtNoPos rfl (u := tmM) (v := tmK) rfl rfl
      (normalForm_const _) (normalForm_const _) (bagSetLitFree_const (by decide))
      (fun h => absurd (Tm.const.inj h) (by decide))
  have hcert2 : DeclaredModalCert collapseMap .pos (.not (.is n3Src)) n1Src :=
    DeclaredModalCert.ofNoEq srcNoEq srcNoPos rfl collapseMap_keeps
      (fun x t h heq => by
        obtain ⟨rfl, rfl⟩ := ((atom_negation_polarity_table (displayGraph srcProg) n1Src n3Src x t).2.2.2.2.2.1).mp h
        rw [collapse_n1_eq, collapse_n3_eq] at heq
        exact False.elim (hmk_neq heq))
      (fun _ h => by simp [NeedsStepPres] at h)
      (fun _ h => by simp [NeedsOutCover] at h)
  have hsrc2 := (satPoint_live_shown_iff srcProg X z prior (.not (.is n3Src)) n1Src).mpr
    (no_displayEquiv_of_nf_ne srcPlain srcNoEq srcNoPos rfl (u := tmN1) (v := tmN3) rfl rfl
      (normalForm_const _) (normalForm_const _) (bagSetLitFree_const (by decide))
      (fun h => absurd (Tm.const.inj h) (by decide)))
  exact ⟨⟨hsrc1, declared_modal_live_transport ⟨.pos, pair13Src, .dia (.is okSrc)⟩ hcert1 X z prior hsrc1⟩,
    ⟨hsrc2, declared_modal_live_transport ⟨.pos, n1Src, .not (.is n3Src)⟩ hcert2 X z prior hsrc2⟩⟩

end ConcreteFreshCollapse

/-! ### 5.3 Concrete Family 3 (`InfEq`): Reversible renaming isomorphism, equation-enriched `DisplayBound`, and equation-induced coverage growth (`Obstruction #4b`) -/

namespace ConcreteInfEq

set_option maxRecDepth 100000

open ConcreteOpImg (mkC mkU)

def tmT {n : Nat} : Term n := .const `T
def tmAns {n : Nat} : Term n := .const `Ans
def tmA {n : Nat} : Term n := .const `A
def tmB {n : Nat} : Term n := .const `B
def tmRun {n : Nat} (x : Term n) : Term n := .app (.const `Run) x
def tmDone {n : Nat} : Term n := .const `Done

def tmItem {n : Nat} : Term n := .const `Item
def tmOut {n : Nat} : Term n := .const `Out
def tmP {n : Nat} : Term n := .const `P
def tmQ {n : Nat} : Term n := .const `Q
def tmExec {n : Nat} (x : Term n) : Term n := .app (.const `Exec) x
def tmFin {n : Nat} : Term n := .const `Fin

def okHdr : JudgmentTelescopes.Header := ⟨"ok", [⟨"x", [], .name "T"⟩], [], .ordinary, none, false⟩
def goodHdr : JudgmentTelescopes.Header := ⟨"good", [⟨"x", [], .name "Item"⟩], [], .ordinary, none, false⟩

def baseParts : List Section :=
  [.objects (.types [.plain "T", .plain "Ans"]),
   .objects (.terms [mkC "A" "T", mkC "B" "T", mkU "Run" "x" "T" "Ans", mkC "Done" "Ans"] []),
   .judgments [okHdr]]

def okASite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "InfEqBase", 0, 0, 0⟩,
   .inference ⟨"OkA", [], [], ⟨"ok", [.apply "A" []]⟩, none⟩, 2⟩

def goSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "InfEqBase", 1, 0, 0⟩,
   .movement ⟨"Go", [("x", .inl (.base "T"))], [.call ⟨"ok", [.fvar "x"]⟩], false,
     .apply "Run" [.fvar "x"], .apply "Done" []⟩, 2⟩

def baseSelection : MovementTelescopes.Selection where
  target := ["InfEqBase"]
  parts := baseParts
  sites := [okASite, goSite]
  distinct := by simp [okASite, goSite]

theorem baseCollections : Motion.collections baseSelection = [] := by
  simp [Motion.collections, baseSelection, okASite, goSite, sectionKinds, premisesKinds,
    Motion.hypothesisKinds, Motion.LocalReplies.column, Motion.LocalReplies.quantified,
    patternKinds, patternsKinds, typeExprKinds]

theorem baseDecoded : (assemble baseParts []).toOption.isSome := by kernel_reflexivity
def baseEntry : Entry := (assemble baseParts []).toOption.get baseDecoded

def baseSig : Signature := [⟨okHdr, 1, .snoc .nil tmT⟩]

def okCall {n : Nat} (x : Term n) : Call baseSig n :=
  ⟨⟨0, by decide⟩, (DependentJudgments.vector 1 [x]).get (by simp [DependentJudgments.vector])⟩

def okASch : Motion.Scheme baseSig :=
  ⟨0, .nil, Motion.together [], .judgment (okCall tmA)⟩

def goSch : Motion.Scheme baseSig :=
  ⟨1, .snoc .nil tmT,
   Motion.together [Motion.one (.judgment (okCall (.var 0))), Motion.together []],
   .step ⟨tmAns, tmRun (.var 0)⟩ ⟨tmAns, tmDone⟩⟩

def baseAdvice : Motion.Advice := fun _ _ {_} Γ t =>
  match t with
  | .var i => some (Γ.lookup i)
  | .const `A | .const `B => some tmT
  | _ => some tmAns

theorem okA_read : Motion.lower baseEntry baseSig (baseAdvice baseEntry okASite) okASite = some okASch := by
  kernel_reflexivity
theorem go_read : Motion.lower baseEntry baseSig (baseAdvice baseEntry goSite) goSite = some goSch := by
  rw [lower_of_no_column (by simp [goSite, Motion.LocalReplies.column, Motion.LocalReplies.quantified])]
  kernel_reflexivity

def baseTheory : Motion.Theory where
  source := baseSelection
  entry := baseEntry
  judgments := baseSig
  sites := [okASch, goSch]
  advice := baseAdvice
  objects := by rw [baseCollections]; kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by change List.mapM _ [okASite, goSite] = _; simp [okA_read, go_read]

def baseProg : Program where
  source := baseSelection
  root := baseTheory
  selected := by kernel_reflexivity
  services := []

theorem basePlain : Motion.Display.plainTerms baseTheory := by kernel_reflexivity
theorem baseNoPos : positions baseProg.source = [] := by kernel_reflexivity
theorem baseNoEq : ∀ (i : baseTheory.Index) (ty u v : Term (baseTheory.atIndex i).size),
    (baseTheory.atIndex i).conclusion ≠ .equation ty u v := by
  intro i ty u v; fin_cases i <;> intro h <;> cases h

/-! #### Renamed theory `Renamed` (isomorphic renaming of `Base`) and `RenamedEq` (+ `EqQP : Q = P`) -/

def renParts : List Section :=
  [.objects (.types [.plain "Item", .plain "Out"]),
   .objects (.terms [mkC "P" "Item", mkC "Q" "Item", mkU "Exec" "x" "Item" "Out", mkC "Fin" "Out"] []),
   .judgments [goodHdr]]

def goodPSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "InfEqRen", 0, 0, 0⟩,
   .inference ⟨"GoodP", [], [], ⟨"good", [.apply "P" []]⟩, none⟩, 2⟩

def go2Site : MovementTelescopes.Site :=
  ⟨⟨[], 0, "InfEqRen", 1, 0, 0⟩,
   .movement ⟨"Go2", [("x", .inl (.base "Item"))], [.call ⟨"good", [.fvar "x"]⟩], false,
     .apply "Exec" [.fvar "x"], .apply "Fin" []⟩, 2⟩

def eqQPSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "InfEqRen", 2, 0, 0⟩,
   .movement ⟨"EqQP", [], [], true, .apply "Q" [], .apply "P" []⟩, 2⟩

def renSelection : MovementTelescopes.Selection where
  target := ["InfEqRen"]
  parts := renParts
  sites := [goodPSite, go2Site]
  distinct := by simp [goodPSite, go2Site]

def renEqSelection : MovementTelescopes.Selection where
  target := ["InfEqRenEq"]
  parts := renParts
  sites := [goodPSite, go2Site, eqQPSite]
  distinct := by simp [goodPSite, go2Site, eqQPSite]

theorem renCollections : Motion.collections renSelection = [] := by
  simp [Motion.collections, renSelection, goodPSite, go2Site, sectionKinds, premisesKinds,
    Motion.hypothesisKinds, Motion.LocalReplies.column, Motion.LocalReplies.quantified,
    patternKinds, patternsKinds, typeExprKinds]

theorem renEqCollections : Motion.collections renEqSelection = [] := by
  simp [Motion.collections, renEqSelection, goodPSite, go2Site, eqQPSite, sectionKinds, premisesKinds,
    Motion.hypothesisKinds, Motion.LocalReplies.column, Motion.LocalReplies.quantified,
    patternKinds, patternsKinds, typeExprKinds]

theorem renDecoded : (assemble renParts []).toOption.isSome := by kernel_reflexivity
def renEntry : Entry := (assemble renParts []).toOption.get renDecoded

def renSig : Signature := [⟨goodHdr, 1, .snoc .nil tmItem⟩]

def goodCall {n : Nat} (x : Term n) : Call renSig n :=
  ⟨⟨0, by decide⟩, (DependentJudgments.vector 1 [x]).get (by simp [DependentJudgments.vector])⟩

def goodPSch : Motion.Scheme renSig :=
  ⟨0, .nil, Motion.together [], .judgment (goodCall tmP)⟩

def go2Sch : Motion.Scheme renSig :=
  ⟨1, .snoc .nil tmItem,
   Motion.together [Motion.one (.judgment (goodCall (.var 0))), Motion.together []],
   .step ⟨tmOut, tmExec (.var 0)⟩ ⟨tmOut, tmFin⟩⟩

def eqQPSch : Motion.Scheme renSig :=
  ⟨0, .nil, Motion.together [], .equation tmItem tmQ tmP⟩

def renAdvice : Motion.Advice := fun _ _ {_} Γ t =>
  match t with
  | .var i => some (Γ.lookup i)
  | .const `P | .const `Q => some tmItem
  | _ => some tmOut

theorem goodP_read : Motion.lower renEntry renSig (renAdvice renEntry goodPSite) goodPSite = some goodPSch := by
  kernel_reflexivity
theorem go2_read : Motion.lower renEntry renSig (renAdvice renEntry go2Site) go2Site = some go2Sch := by
  rw [lower_of_no_column (by simp [go2Site, Motion.LocalReplies.column, Motion.LocalReplies.quantified])]
  kernel_reflexivity
theorem eqQP_read : Motion.lower renEntry renSig (renAdvice renEntry eqQPSite) eqQPSite = some eqQPSch := by
  kernel_reflexivity

def renTheory : Motion.Theory where
  source := renSelection
  entry := renEntry
  judgments := renSig
  sites := [goodPSch, go2Sch]
  advice := renAdvice
  objects := by rw [renCollections]; kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by change List.mapM _ [goodPSite, go2Site] = _; simp [goodP_read, go2_read]

def renProg : Program where
  source := renSelection
  root := renTheory
  selected := by kernel_reflexivity
  services := []

def renEqTheory : Motion.Theory where
  source := renEqSelection
  entry := renEntry
  judgments := renSig
  sites := [goodPSch, go2Sch, eqQPSch]
  advice := renAdvice
  objects := by rw [renEqCollections]; kernel_reflexivity
  headers := by kernel_reflexivity
  installed := by change List.mapM _ [goodPSite, go2Site, eqQPSite] = _; simp [goodP_read, go2_read, eqQP_read]

def renEqProg : Program where
  source := renEqSelection
  root := renEqTheory
  selected := by kernel_reflexivity
  services := []

theorem renPlain : Motion.Display.plainTerms renTheory := by kernel_reflexivity
theorem renNoPos : positions renProg.source = [] := by kernel_reflexivity
theorem renNoEq : ∀ (i : renTheory.Index) (ty u v : Term (renTheory.atIndex i).size),
    (renTheory.atIndex i).conclusion ≠ .equation ty u v := by
  intro i ty u v; fin_cases i <;> intro h <;> cases h

theorem renEqNoPos : positions renEqProg.source = [] := by kernel_reflexivity

/-! #### Reversible renaming `renMap : Base → Renamed`, `renInv : Renamed → Base`, and `renEqMap : Base → RenamedEq` -/

def swapName (c : DeclName) : DeclName :=
  if c = `T then `Item
  else if c = `Item then `T
  else if c = `Ans then `Out
  else if c = `Out then `Ans
  else if c = `A then `P
  else if c = `P then `A
  else if c = `B then `Q
  else if c = `Q then `B
  else if c = `Run then `Exec
  else if c = `Exec then `Run
  else if c = `Done then `Fin
  else if c = `Fin then `Done
  else c

def swapSym (c : DeclName) : Term 0 := .const (swapName c)

private theorem swapName_inv (c : DeclName) : swapName (swapName c) = c := by
  unfold swapName
  by_cases h1 : c = `T
  · subst h1; decide
  · by_cases h2 : c = `Item
    · subst h2; decide
    · by_cases h3 : c = `Ans
      · subst h3; decide
      · by_cases h4 : c = `Out
        · subst h4; decide
        · by_cases h5 : c = `A
          · subst h5; decide
          · by_cases h6 : c = `P
            · subst h6; decide
            · by_cases h7 : c = `B
              · subst h7; decide
              · by_cases h8 : c = `Q
                · subst h8; decide
                · by_cases h9 : c = `Run
                  · subst h9; decide
                  · by_cases h10 : c = `Exec
                    · subst h10; decide
                    · by_cases h11 : c = `Done
                      · subst h11; decide
                      · by_cases h12 : c = `Fin
                        · subst h12; decide
                        · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem swapName_inj : Function.Injective swapName :=
  Function.LeftInverse.injective swapName_inv

private theorem swapName_nominals (s : String) (hs : (Motion.nominalName? s).isSome) :
    swapName (.str .anonymous s) = .str .anonymous s := by
  unfold swapName
  by_cases h1 : Lean.Name.str .anonymous s = `T
  · rw [show s = "T" from by cases h1; rfl] at hs; simp [Motion.nominalName?] at hs
  · by_cases h2 : Lean.Name.str .anonymous s = `Item
    · rw [show s = "Item" from by cases h2; rfl] at hs; simp [Motion.nominalName?] at hs
    · by_cases h3 : Lean.Name.str .anonymous s = `Ans
      · rw [show s = "Ans" from by cases h3; rfl] at hs; simp [Motion.nominalName?] at hs
      · by_cases h4 : Lean.Name.str .anonymous s = `Out
        · rw [show s = "Out" from by cases h4; rfl] at hs; simp [Motion.nominalName?] at hs
        · by_cases h5 : Lean.Name.str .anonymous s = `A
          · rw [show s = "A" from by cases h5; rfl] at hs; simp [Motion.nominalName?] at hs
          · by_cases h6 : Lean.Name.str .anonymous s = `P
            · rw [show s = "P" from by cases h6; rfl] at hs; simp [Motion.nominalName?] at hs
            · by_cases h7 : Lean.Name.str .anonymous s = `B
              · rw [show s = "B" from by cases h7; rfl] at hs; simp [Motion.nominalName?] at hs
              · by_cases h8 : Lean.Name.str .anonymous s = `Q
                · rw [show s = "Q" from by cases h8; rfl] at hs; simp [Motion.nominalName?] at hs
                · by_cases h9 : Lean.Name.str .anonymous s = `Run
                  · rw [show s = "Run" from by cases h9; rfl] at hs; simp [Motion.nominalName?] at hs
                  · by_cases h10 : Lean.Name.str .anonymous s = `Exec
                    · rw [show s = "Exec" from by cases h10; rfl] at hs; simp [Motion.nominalName?] at hs
                    · by_cases h11 : Lean.Name.str .anonymous s = `Done
                      · rw [show s = "Done" from by cases h11; rfl] at hs; simp [Motion.nominalName?] at hs
                      · by_cases h12 : Lean.Name.str .anonymous s = `Fin
                        · rw [show s = "Fin" from by cases h12; rfl] at hs; simp [Motion.nominalName?] at hs
                        · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem swapName_headWords (c : DeclName) : Motion.headWords (swapName c) = Motion.headWords c := by
  unfold swapName
  by_cases h1 : c = `T
  · subst h1; decide
  · by_cases h2 : c = `Item
    · subst h2; decide
    · by_cases h3 : c = `Ans
      · subst h3; decide
      · by_cases h4 : c = `Out
        · subst h4; decide
        · by_cases h5 : c = `A
          · subst h5; decide
          · by_cases h6 : c = `P
            · subst h6; decide
            · by_cases h7 : c = `B
              · subst h7; decide
              · by_cases h8 : c = `Q
                · subst h8; decide
                · by_cases h9 : c = `Run
                  · subst h9; decide
                  · by_cases h10 : c = `Exec
                    · subst h10; decide
                    · by_cases h11 : c = `Done
                      · subst h11; decide
                      · by_cases h12 : c = `Fin
                        · subst h12; decide
                        · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

def renOpen : OpenAction baseSig renSig where
  symbols := swapSym
  ports := fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => goodCall (.var (⟨0, Nat.zero_lt_one⟩ : Fin 1))

def invOpen : OpenAction renSig baseSig where
  symbols := swapSym
  ports := fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => okCall (.var (⟨0, Nat.zero_lt_one⟩ : Fin 1))

theorem renMap_typed : OpenAction.Typed baseTheory.signature renTheory.signature renOpen :=
  OpenAction.checked (valid_of_propose 40 (by kernel_reflexivity))
theorem renInv_typed : OpenAction.Typed renTheory.signature baseTheory.signature invOpen :=
  OpenAction.checked (valid_of_propose 40 (by kernel_reflexivity))
theorem renEqMap_typed : OpenAction.Typed baseTheory.signature renEqTheory.signature renOpen :=
  OpenAction.checked (valid_of_propose 40 (by kernel_reflexivity))

def renMap : ActionOf baseProg renProg := ⟨renOpen, renMap_typed⟩
def renInv : ActionOf renProg baseProg := ⟨invOpen, renInv_typed⟩
def renEqMap : ActionOf baseProg renEqProg := ⟨renOpen, renEqMap_typed⟩

theorem renMap_keeps : KeepsDisplays renMap :=
  keepsDisplays_of_displayAction ⟨fun k => by cases k <;> decide,
    fun i j => by fin_cases i; fin_cases j; decide⟩ basePlain
theorem renInv_keeps : KeepsDisplays renInv :=
  keepsDisplays_of_displayAction ⟨fun k => by cases k <;> decide,
    fun i j => by fin_cases i; fin_cases j; decide⟩ renPlain
theorem renEqMap_keeps : KeepsDisplays renEqMap :=
  keepsDisplays_of_displayAction ⟨fun k => by cases k <;> decide,
    fun i j => by fin_cases i; fin_cases j; decide⟩ basePlain

/-! #### States and steps in `Base`, `Renamed`, and `RenamedEq` -/

def aSrc : baseProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def bSrc : baseProg.State := ⟨⟨0, .nil, [], ⟨tmT, tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def runASrc : baseProg.State := ⟨⟨0, .nil, [], ⟨tmAns, tmRun tmA⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def runBSrc : baseProg.State := ⟨⟨0, .nil, [], ⟨tmAns, tmRun tmB⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def doneSrc : baseProg.State := ⟨⟨0, .nil, [], ⟨tmAns, tmDone⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩

def pEq : renEqProg.State := ⟨⟨0, .nil, [], ⟨tmItem, tmP⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def qEq : renEqProg.State := ⟨⟨0, .nil, [], ⟨tmItem, tmQ⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def execPEq : renEqProg.State := ⟨⟨0, .nil, [], ⟨tmOut, tmExec tmP⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def execQEq : renEqProg.State := ⟨⟨0, .nil, [], ⟨tmOut, tmExec tmQ⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
def finEq : renEqProg.State := ⟨⟨0, .nil, [], ⟨tmOut, tmFin⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩

private theorem okCall_at {n : Nat} (σ : Assignment 0 n) : (okCall tmA : Call baseSig 0).atSub σ = okCall tmA := by
  refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun i => ?_); fin_cases i; rfl

private theorem okCall_at1 {n : Nat} (σ : Assignment 1 n) : (okCall (.var 0) : Call baseSig 1).atSub σ = okCall (σ 0) := by
  refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun i => ?_); fin_cases i; rfl

private theorem goodCall_at {n : Nat} (σ : Assignment 0 n) : (goodCall tmP : Call renSig 0).atSub σ = goodCall tmP := by
  refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun i => ?_); fin_cases i; rfl

private theorem goodCall_at1 {n : Nat} (σ : Assignment 1 n) : (goodCall (.var 0) : Call renSig 1).atSub σ = goodCall (σ 0) := by
  refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun i => ?_); fin_cases i; rfl

theorem base_okA_closed : baseProg.closed ⟨⟨0, .nil, [], .judgment (okCall tmA)⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ := by
  refine Program.closed_by_instance ⟨⟨0, by decide⟩, 0, .nil, [], Fin.elim0, ?_, rfl,
    valid_of_propose 20 (by kernel_reflexivity), nofun⟩
  exact congrArg (fun c => (⟨0, .nil, [], .judgment c⟩ : Query baseTheory)) (okCall_at Fin.elim0).symm

theorem base_runA_steps_done : (displayGraph baseProg).Step runASrc doneSrc := by
  have hcl : baseProg.closed ⟨⟨0, .nil, [], .step ⟨tmAns, tmRun tmA⟩ ⟨tmAns, tmDone⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨1, by decide⟩, 0, .nil, [], fun _ => tmA, rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), fun q hq => by
        cases hq with
        | head =>
          have heq : (⟨0, .nil, [], (Motion.Goal.judgment (okCall (.var 0))).atSub (fun _ : Fin 1 => tmA)⟩ : Query baseProg.root) =
              ⟨0, .nil, [], .judgment (okCall tmA)⟩ :=
            congrArg (fun c => (⟨0, .nil, [], .judgment c⟩ : Query baseProg.root)) (okCall_at1 (fun _ => tmA))
          exact ⟨Eq.mp (congrArg (Motion.Typed baseProg.root) heq.symm) (valid_of_propose 20 (by kernel_reflexivity)),
            Eq.mp (congrArg baseProg.closed (Subtype.ext heq.symm)) base_okA_closed⟩
        | tail _ h => cases h⟩
  exact displayStep_of_closed _ rfl hcl

theorem renEq_goodP_closed : renEqProg.closed ⟨⟨0, .nil, [], .judgment (goodCall tmP)⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ := by
  refine Program.closed_by_instance ⟨⟨0, by decide⟩, 0, .nil, [], Fin.elim0, ?_, rfl,
    valid_of_propose 20 (by kernel_reflexivity), nofun⟩
  exact congrArg (fun c => (⟨0, .nil, [], .judgment c⟩ : Query renEqTheory)) (goodCall_at Fin.elim0).symm

theorem renEq_execP_steps_fin : (displayGraph renEqProg).Step execPEq finEq := by
  have hcl : renEqProg.closed ⟨⟨0, .nil, [], .step ⟨tmOut, tmExec tmP⟩ ⟨tmOut, tmFin⟩⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
    Program.closed_by_instance ⟨⟨1, by decide⟩, 0, .nil, [], fun _ => tmP, rfl, rfl,
      valid_of_propose 20 (by kernel_reflexivity), fun q hq => by
        cases hq with
        | head =>
          have heq : (⟨0, .nil, [], (Motion.Goal.judgment (goodCall (.var 0))).atSub (fun _ : Fin 1 => tmP)⟩ : Query renEqProg.root) =
              ⟨0, .nil, [], .judgment (goodCall tmP)⟩ :=
            congrArg (fun c => (⟨0, .nil, [], .judgment c⟩ : Query renEqProg.root)) (goodCall_at1 (fun _ => tmP))
          exact ⟨Eq.mp (congrArg (Motion.Typed renEqProg.root) heq.symm) (valid_of_propose 20 (by kernel_reflexivity)),
            Eq.mp (congrArg renEqProg.closed (Subtype.ext heq.symm)) renEq_goodP_closed⟩
        | tail _ h => cases h⟩
  exact displayStep_of_closed _ rfl hcl

theorem renEq_eqQP_closed : renEqProg.closed ⟨⟨0, .nil, [], .equation tmItem tmQ tmP⟩, valid_of_propose 20 (by kernel_reflexivity)⟩ :=
  Program.closed_by_instance ⟨⟨2, by decide⟩, 0, .nil, [], Fin.elim0, rfl, rfl,
    valid_of_propose 20 (by kernel_reflexivity), nofun⟩

theorem renEq_q_equiv_p : (displayGraph renEqProg).Equiv qEq pEq :=
  sourceEquiv_to_displayEquiv
    ((renEqProg.law_iff ⟨⟨0, .nil, [], .equation tmItem tmQ tmP⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
      (x := qEq) (y := pEq) rfl).mpr renEq_eqQP_closed)

theorem renEq_execQ_equiv_execP : (displayGraph renEqProg).Equiv execQEq execPEq := by
  have hctx : equationContext renEqTheory 0 ⟨0, .nil, [], .equation tmOut (tmExec tmQ) (tmExec tmP)⟩ =
      some (0, ⟨0, .nil, [], .equation tmItem tmQ tmP⟩) := by
    kernel_reflexivity
  let qQP : renEqProg.Claim := ⟨⟨0, .nil, [], .equation tmItem tmQ tmP⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
  let qExec : renEqProg.Claim := ⟨⟨0, .nil, [], .equation tmOut (tmExec tmQ) (tmExec tmP)⟩, valid_of_propose 20 (by kernel_reflexivity)⟩
  have hgrant : renEqProg.grants qExec (.inr (.inr (.inr 0, qQP))) :=
    (renEqProg.congruence_iff .modulo qExec qQP 0).mpr ⟨rfl, 0, hctx⟩
  have hcl : renEqProg.closed qExec :=
    Program.closed_by_use hgrant fun y hy => by
      cases List.mem_singleton.mp hy
      exact renEq_eqQP_closed
  exact sourceEquiv_to_displayEquiv ((renEqProg.law_iff qExec (x := execQEq) (y := execPEq) rfl).mpr hcl)

theorem renEq_execQ_steps_fin : (displayGraph renEqProg).Step execQEq finEq :=
  displayStep_resp_left ((displayGraph renEqProg).equations.iseqv.symm renEq_execQ_equiv_execP)
    renEq_execP_steps_fin

/-! #### Equation-enriched `DisplayBound` on `RenamedEq` (using `eqCong_safe` with `P.closed x`) -/

private theorem renEq_index_cases (i : renEqTheory.Index) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
  rcases i with ⟨i, hi⟩
  have hlt : i < 3 := by simpa [renEqTheory, renEqSelection] using hi
  simp only [Fin.mk.injEq]
  omega

/-- Display-closed lift of `(displayGraph P).Equiv · target` to raw `Point`s (closed,
empty assumptions), requiring no `AtPoint` transfer across `DisplayRespects`. -/
def EquivClosed (P : Program) (target : P.State) : Point P.root.judgments → Prop :=
  fun p => ∃ (hd : p.depth = 0), p.assumptions = [] ∧
    ∃ y : P.State, ∃ (hy : y.val.depth = 0), y.val.assumptions = [] ∧
      Related P.root (hd ▸ p.endpoint.type) (hy ▸ y.val.endpoint.type) ∧
      Related P.root (hd ▸ p.endpoint.value) (hy ▸ y.val.endpoint.value) ∧
      (displayGraph P).Equiv y target

theorem displayRespects_equivClosed (P : Program) (target : P.State) :
    DisplayRespects P (EquivClosed P target) := by
  intro n Γ hs ks a b facts hty hval
  have hass : hs = [] ↔ ks = [] := by
    constructor
    · intro h; subst h; exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mpr hq)
    · intro h; subst h; exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mp hq)
  constructor
  · rintro ⟨hd, hh, y, hy, hya, hrt, hrv, heq⟩
    dsimp only at hd hh hrt hrv
    subst hd
    exact ⟨rfl, hass.mp hh, y, hy, hya, .trans (.symm hty) hrt, .trans (.symm hval) hrv, heq⟩
  · rintro ⟨hd, hk, y, hy, hya, hrt, hrv, heq⟩
    dsimp only at hd hk hrt hrv
    subst hd
    exact ⟨rfl, hass.mpr hk, y, hy, hya, .trans hty hrt, .trans hval hrv, heq⟩

theorem equivClosed_to_displayEquiv {P : Program} {target z : P.State}
    (hz : EquivClosed P target z.val) : (displayGraph P).Equiv z target := by
  rcases hz with ⟨hd, ha, y, hy, hya, hrt, hrv, heq⟩
  rcases z with ⟨⟨nz, Γz, hsz, ez⟩, hzp⟩
  rcases y with ⟨⟨ny, Γy, hsy, ey⟩, hyp⟩
  dsimp only at hd ha hy hya hrt hrv
  subst hd; subst hy; cases Γz; cases Γy; subst ha; subst hya
  have hdp : DisplayPointRelated P ⟨⟨0, .nil, [], ez⟩, hzp⟩ ⟨⟨0, .nil, [], ey⟩, hyp⟩ :=
    ⟨0, .nil, [], [], ez, ey, rfl, rfl, fun _ => Iff.rfl, hrt, hrv⟩
  exact (displayGraph P).equations.iseqv.trans (displayPointRelated_to_displayEquiv hdp) heq

theorem equivClosed_iff_of_displayEquiv {P : Program} {target u v : P.State}
    (huv : (displayGraph P).Equiv u v)
    (hdu : u.val.depth = 0 ↔ v.val.depth = 0)
    (hau : u.val.assumptions = [] ↔ v.val.assumptions = []) :
    EquivClosed P target u.val ↔ EquivClosed P target v.val := by
  constructor
  · intro hu
    have hvt : (displayGraph P).Equiv v target :=
      (displayGraph P).equations.iseqv.trans ((displayGraph P).equations.iseqv.symm huv)
        (equivClosed_to_displayEquiv hu)
    rcases hu with ⟨hdu0, hau0, _⟩
    exact ⟨hdu.mp hdu0, hau.mp hau0, v, hdu.mp hdu0, hau.mp hau0, .same _, .same _, hvt⟩
  · intro hv
    have hut : (displayGraph P).Equiv u target :=
      (displayGraph P).equations.iseqv.trans huv (equivClosed_to_displayEquiv hv)
    rcases hv with ⟨hdv0, hav0, _⟩
    exact ⟨hdu.mpr hdv0, hau.mpr hav0, u, hdu.mpr hdv0, hau.mpr hav0, .same _, .same _, hut⟩

/-- Every closed step in `RenamedEq` lands in `finEq` (up to `displayGraph renEqProg`
equivalence), certified by a genuine `DisplayBound renEqProg` respecting `EqQP : Q = P`! -/
def renEqFinBound : DisplayBound renEqProg where
  starts p := p.depth = 0 ∧ p.assumptions = []
  ends := EquivClosed renEqProg finEq
  denied _ := False
  starts_display := by
    intro n Γ hs ks a b facts _ _
    have hass : hs = [] ↔ ks = [] := by
      constructor
      · intro h; subst h; exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mpr hq)
      · intro h; subst h; exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mp hq)
    exact and_congr Iff.rfl hass
  ends_display := displayRespects_equivClosed renEqProg finEq
  denied_display := fun _ _ => Iff.rfl
  no_denied_hyp _ h := h.elim
  sites_safe := by
    intro i n Γ hs σ _ _ _
    rcases renEq_index_cases i with rfl | rfl | rfl
    · exact nofun
    · intro ⟨hd, ha⟩
      dsimp only at hd ha
      subst hd; cases Γ; subst ha
      exact ⟨rfl, rfl, finEq, rfl, rfl, .same _, .same _, (displayGraph renEqProg).equations.iseqv.refl _⟩
    · refine ⟨Iff.rfl, ?_⟩
      by_cases h0 : n = 0 ∧ hs = []
      · rcases h0 with ⟨rfl, rfl⟩
        cases Γ
        exact equivClosed_iff_of_displayEquiv (u := qEq) (v := pEq) renEq_q_equiv_p Iff.rfl Iff.rfl
      · constructor
        · rintro ⟨hd, ha, _⟩; exact False.elim (h0 ⟨hd, ha⟩)
        · rintro ⟨hd, ha, _⟩; exact False.elim (h0 ⟨hd, ha⟩)
  positions_safe x pos h _ := False.elim (permits_false_of_no_positions_services renEqNoPos rfl x pos h)
  services_safe x prov idx ps h _ := False.elim (service_false_of_no_services rfl x prov idx ps h)
  eqCong_safe := by
    intro x idx inner hgrant hclosed _
    obtain ⟨_, _, hctx⟩ := (renEqProg.congruence_iff .modulo x inner idx).mp hgrant
    rcases x with ⟨⟨n, Γ, hs, g⟩, hx⟩
    cases g with
    | equation ty u v =>
      have hpts := Motion.equation_points renEqTheory (show Motion.observe ⟨n, Γ, hs, .equation ty u v⟩ =
        .equation ⟨n, Γ, hs, ⟨ty, u⟩⟩ ⟨n, Γ, hs, ⟨ty, v⟩⟩ from rfl) hx
      have heq : (displayGraph renEqProg).Equiv ⟨⟨n, Γ, hs, ⟨ty, u⟩⟩, hpts.1⟩ ⟨⟨n, Γ, hs, ⟨ty, v⟩⟩, hpts.2⟩ :=
        sourceEquiv_to_displayEquiv
          ((renEqProg.law_iff ⟨⟨n, Γ, hs, .equation ty u v⟩, hx⟩ rfl).mpr hclosed)
      exact ⟨Iff.rfl, equivClosed_iff_of_displayEquiv heq Iff.rfl Iff.rfl⟩
    | _ => simp [equationContext] at hctx

theorem renEq_closed_only_steps_fin {x y : renEqProg.State}
    (hd : x.val.depth = 0) (ha : x.val.assumptions = [])
    (hstep : (displayGraph renEqProg).Step x y) :
    (displayGraph renEqProg).Equiv y finEq :=
  equivClosed_to_displayEquiv (renEqFinBound.displayStep ⟨hd, ha⟩ hstep)

theorem renEqMap_runA_eq : renEqMap.state runASrc = execPEq := Subtype.ext rfl
theorem renEqMap_runB_eq : renEqMap.state runBSrc = execQEq := Subtype.ext rfl
theorem renEqMap_done_eq : renEqMap.state doneSrc = finEq := Subtype.ext rfl
theorem renEqMap_a_eq : renEqMap.state aSrc = pEq := Subtype.ext rfl
theorem renEqMap_b_eq : renEqMap.state bSrc = qEq := Subtype.ext rfl

theorem base_runA_only_steps_done :
    ∀ y : baseProg.State, (displayGraph baseProg).Step runASrc y → (displayGraph baseProg).Equiv y doneSrc := by
  intro y hstep
  exact closedValueRel_to_displayEquiv rfl (displayStep_ofNoEq baseNoEq baseNoPos rfl
    (ClosedValueRel baseProg tmAns (tmRun tmA)) (ClosedValueRel baseProg tmAns tmDone) (fun _ => False)
    (displayRespects_closedValueRel baseProg tmAns (tmRun tmA))
    (displayRespects_closedValueRel baseProg tmAns tmDone)
    (fun _ _ => Iff.rfl) (fun _ h => h.elim)
    (fun i _ Γ hs σ _ _ => by
      fin_cases i
      · exact nofun
      · rintro ⟨hd, ha, _, _⟩; exact ⟨hd, ha, .same _, .same _⟩)
    ⟨rfl, rfl, .same _, .same _⟩ hstep)

/-- **Positive equation-enriched modal transport (`Base → RenamedEq` at `Run(A) ↦ Exec(P)`):**
Even with the added equation `EqQP : Q = P`, `renEqFinBound` certifies BOTH `PreservesStepsAt`
and `CoversOutgoingAt` at `Run(A)`, transporting BOTH `pos: ◇ (is Done)` AND `pos: □ (is Done)`
on `displayGraph` and live Transform (`Frames.Observation.modal .declared`). -/
theorem equation_enriched_box_and_dia_live_transport
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G) :
    ((Frames.Observation.modal .declared ⟨.pos, runASrc, .dia (.is doneSrc)⟩).holds (Frames.live X z prior) ∧
     (Frames.Observation.modal .declared
       (Modal.Question.image ⟨.pos, runASrc, .dia (.is doneSrc)⟩ renEqMap)).holds (Frames.live X z prior)) ∧
    ((Frames.Observation.modal .declared ⟨.pos, runASrc, .box (.is doneSrc)⟩).holds (Frames.live X z prior) ∧
     (Frames.Observation.modal .declared
       (Modal.Question.image ⟨.pos, runASrc, .box (.is doneSrc)⟩ renEqMap)).holds (Frames.live X z prior)) := by
  have hpres : PreservesStepsAt (displayGraph baseProg) (displayGraph renEqProg) renEqMap.state runASrc := by
    intro y hstep
    have hy := base_runA_only_steps_done y hstep
    have hstep' : (displayGraph renEqProg).Step (renEqMap.state runASrc) (renEqMap.state doneSrc) := by
      rw [renEqMap_runA_eq, renEqMap_done_eq]; exact renEq_execP_steps_fin
    exact (displayGraph renEqProg).rewrites_resp_right hstep'
      (keepsDisplays_displayEquiv_of_noEq renEqMap_keeps baseNoEq baseNoPos rfl
        ((displayGraph baseProg).equations.iseqv.symm hy))
  have hcov : CoversOutgoingAt (displayGraph baseProg) (displayGraph renEqProg) renEqMap.state runASrc := by
    intro y' hstep'
    rw [renEqMap_runA_eq] at hstep'
    have hy' : (displayGraph renEqProg).Equiv y' finEq := renEq_closed_only_steps_fin rfl rfl hstep'
    exact ⟨doneSrc, base_runA_steps_done, by
      rw [renEqMap_done_eq]; exact (displayGraph renEqProg).equations.iseqv.symm hy'⟩
  have hcertDia : DeclaredModalCert renEqMap .pos (.dia (.is doneSrc)) runASrc :=
    DeclaredModalCert.ofNoEq baseNoEq baseNoPos rfl renEqMap_keeps
      (fun _ _ h => by simp [NeedsEqRefl, NeedsAtomNeg] at h)
      (fun x hx => by simp [NeedsStepPres] at hx; subst hx; exact hpres)
      (fun _ h => by simp [NeedsOutCover] at h)
  have hcertBox : DeclaredModalCert renEqMap .pos (.box (.is doneSrc)) runASrc :=
    DeclaredModalCert.ofNoEq baseNoEq baseNoPos rfl renEqMap_keeps
      (fun _ _ h => by simp [NeedsEqRefl, NeedsAtomNeg] at h)
      (fun _ h => by simp [NeedsStepPres] at h)
      (fun x hx => by simp [NeedsOutCover] at hx; subst hx; exact hcov)
  have hsrcDia := (satPoint_live_shown_iff baseProg X z prior (.dia (.is doneSrc)) runASrc).mpr
    ⟨doneSrc, base_runA_steps_done, (displayGraph baseProg).equations.iseqv.refl _⟩
  have hsrcBox := (satPoint_live_shown_iff baseProg X z prior (.box (.is doneSrc)) runASrc).mpr
    base_runA_only_steps_done
  exact ⟨⟨hsrcDia, declared_modal_live_transport ⟨.pos, runASrc, .dia (.is doneSrc)⟩ hcertDia X z prior hsrcDia⟩,
    ⟨hsrcBox, declared_modal_live_transport ⟨.pos, runASrc, .box (.is doneSrc)⟩ hcertBox X z prior hsrcBox⟩⟩

/-! #### Obstruction #4b: Equation-induced growing coverage (`Base → RenamedEq` at `Run(B) ↦ Exec(Q)`) -/

private theorem base_index_cases (i : baseTheory.Index) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
  rcases i with ⟨i, hi⟩
  have hlt : i < 2 := by simpa [baseTheory, baseSelection] using hi
  simp only [Fin.mk.injEq]
  omega

private def okVal {n : Nat} (c : Call baseSig n) : Option (Term n) :=
  if h : 0 < (baseSig.get c.index).count then some (c.values ⟨0, h⟩) else none

private theorem okCall_eta {n : Nat} (c : Call baseSig n) : ∃ x, c = okCall x := by
  obtain ⟨⟨i, hi⟩, vs⟩ := c
  have hlt : i < 1 := hi
  obtain rfl : i = 0 := by omega
  refine ⟨vs (⟨0, Nat.zero_lt_one⟩ : Fin 1), ?_⟩
  refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_)
  fin_cases j; rfl

private theorem okCall_inj {n : Nat} {x y : Term n} (h : okCall x = okCall y) : x = y :=
  Option.some.inj (congrArg okVal h)

/-- `Run(B)` is dead in `Base` because `ok(B)` is unprovable (`OkA` only proves `ok(A)`). -/
theorem base_runB_dead : ∀ y : baseProg.State, ¬ (displayGraph baseProg).Step runBSrc y := by
  intro y hstep
  let den : Request baseSig → Prop := fun r =>
    r.assumptions = [] ∧ ∃ x, r.goal = okCall x ∧ Related baseTheory x tmB
  have hden_disp : RequestDisplayRespects baseProg den := by
    intro n Γ hs ks c d facts hcd
    have hass : hs = [] ↔ ks = [] := by
      constructor
      · intro h; subst h; exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mpr hq)
      · intro h; subst h; exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mp hq)
    obtain ⟨xc, rfl⟩ := okCall_eta c
    obtain ⟨xd, rfl⟩ := okCall_eta d
    have hrel_cd : Related baseTheory xc xd := hcd.2 (0 : Fin 1)
    constructor
    · rintro ⟨hh, x, hxc, hxB⟩
      obtain rfl := okCall_inj hxc
      exact ⟨hass.mp hh, xd, rfl, .trans (.symm hrel_cd) hxB⟩
    · rintro ⟨hk, x, hxd, hxB⟩
      obtain rfl := okCall_inj hxd
      exact ⟨hass.mpr hk, xc, rfl, .trans hrel_cd hxB⟩
  exact displayStep_ofNoEq baseNoEq baseNoPos rfl
    (fun p => p.assumptions = [] ∧ Related baseTheory p.endpoint.value (tmRun tmB))
    (fun _ => False) den
    (fun {_ _ hs ks _ _} facts _ hval => by
      have hass : hs = [] ↔ ks = [] := by
        constructor
        · intro h; subst h; exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mpr hq)
        · intro h; subst h; exact List.eq_nil_iff_forall_not_mem.mpr fun q hq => List.not_mem_nil ((facts q).mp hq)
      exact and_congr hass ⟨fun h => .trans (.symm hval) h, fun h => .trans hval h⟩)
    (fun _ _ _ => Iff.rfl) hden_disp
    (fun r hr => by rw [hr.1]; exact List.not_mem_nil)
    (fun i _ Γ hs σ _ hch => by
      rcases base_index_cases i with rfl | rfl
      · change ¬ den ⟨_, Γ, hs, (okCall tmA).atSub σ⟩
        rintro ⟨_, x, hcall, hxB⟩
        have hxA : x = tmA := okCall_inj (hcall.symm.trans (okCall_at σ))
        subst hxA
        exact absurd (Tm.const.inj (related_nf_eq basePlain (normalForm_const _) (normalForm_const _)
          (bagSetLitFree_const (by decide)) hxB)) (by decide)
      · change Assignment 1 _ at σ
        rintro ⟨ha, hv⟩
        have hinv := related_app1_const_inv basePlain (normalForm_const _)
          (bagSetLitFree_app (bagSetLitFree_const (by decide)) (bagSetLitFree_const (by decide))) hv
        dsimp only [subst] at hinv
        have hprem := (hch _ List.mem_cons_self).2
        change ¬ den ⟨_, Γ, hs, (okCall (.var 0)).atSub σ⟩ at hprem
        rw [okCall_at1] at hprem
        exact hprem ⟨ha, σ 0, rfl, hinv.2⟩)
    ⟨rfl, .same _⟩ hstep

/-- **Obstruction #4b (equation-induced growing successor coverage) + cover vs truth on `Base → RenamedEq`:**
At `Run(B) ↦ Exec(Q)`, adding `EqQP : Q = P` induces `Exec(Q) = Exec(P) ~> Fin`:
1. `CoversOutgoingAt` FAILS at `Run(B)`;
2. `□ ⊤` STILL HOLDS at `renEqMap.state runBSrc` (lack of cover ≠ false `□ ⊤`!);
3. `□ ⊥` holds at `Run(B)` in `Base` (`Run(B)` is dead!), yet is GENUINELY FALSIFIED at `Exec(Q)` in `RenamedEq`. -/
theorem obstruction_growing_coverage_eq :
    ¬ CoversOutgoingAt (displayGraph baseProg) (displayGraph renEqProg) renEqMap.state runBSrc ∧
    satPoint (displayGraph renEqProg) (.box .top) (renEqMap.state runBSrc) ∧
    satPoint (displayGraph baseProg) (.box .bot) runBSrc ∧
    ¬ satPoint (displayGraph renEqProg) ((LocalFormula.box .bot).map renEqMap.state)
      (renEqMap.state runBSrc) := by
  have htgt : (displayGraph renEqProg).Step (renEqMap.state runBSrc) finEq := by
    rw [renEqMap_runB_eq]; exact renEq_execQ_steps_fin
  refine ⟨?_, fun _ _ => trivial, fun y hy => base_runB_dead y hy, fun hbox => hbox finEq htgt⟩
  intro hcov
  obtain ⟨y, hy, _⟩ := hcov finEq htgt
  exact base_runB_dead y hy

/-- Bonus: equation-induced `NeedsEqRefl` failure under negation at `(A, B) ↦ (P, Q)`:
`¬ (is B)` holds at `A` in `Base`, `NeedsEqRefl` is demanded at `(A, B)`, yet `EqQP : Q = P`
identifies `P` and `Q` in `RenamedEq`, falsifying `¬ (is Q)` at `P`. -/
theorem obstruction_eq_collapse_refl :
    satPoint (displayGraph baseProg) (.not (.is bSrc)) aSrc ∧
    NeedsEqRefl (displayGraph baseProg) (.not (.is bSrc)) .pos aSrc aSrc bSrc ∧
    ((displayGraph renEqProg).Equiv (renEqMap.state aSrc) (renEqMap.state bSrc) ∧
      ¬ (displayGraph baseProg).Equiv aSrc bSrc) ∧
    ¬ satPoint (displayGraph renEqProg) ((LocalFormula.not (.is bSrc)).map renEqMap.state)
      (renEqMap.state aSrc) := by
  have hneq : ¬ (displayGraph baseProg).Equiv aSrc bSrc :=
    no_displayEquiv_of_nf_ne basePlain baseNoEq baseNoPos rfl (u := tmA) (v := tmB) rfl rfl
      (normalForm_const _) (normalForm_const _) (bagSetLitFree_const (by decide))
      (fun h => absurd (Tm.const.inj h) (by decide))
  have hsame : (displayGraph renEqProg).Equiv (renEqMap.state aSrc) (renEqMap.state bSrc) := by
    rw [renEqMap_a_eq, renEqMap_b_eq]
    exact (displayGraph renEqProg).equations.iseqv.symm renEq_q_equiv_p
  refine ⟨hneq, ((atom_negation_polarity_table (displayGraph baseProg) aSrc bSrc aSrc bSrc).2.2.2.2.2.1).mpr ⟨rfl, rfl⟩,
    ⟨hsame, hneq⟩, fun hnot => hnot hsame⟩

/-! #### Reversible renaming (`Base ↔ Renamed`): full bidirectional modal transport for ALL formulas -/

private theorem swapSym_inv (c : DeclName) :
    ConstantExpansion.expand swapSym (swapSym c) = .const c := by
  simp [swapSym, ConstantExpansion.expand, liftClosed, rename, swapName_inv]

private theorem expand_const_id : ∀ {n : Nat} (t : Term n),
    ConstantExpansion.expand (fun c => .const c) t = t
  | _, .var _ | _, .head _ => rfl
  | _, .const _ => by simp [ConstantExpansion.expand, liftClosed, rename]
  | _, .pi a b => by simp [ConstantExpansion.expand, expand_const_id a, expand_const_id b]
  | _, .sigma a b => by simp [ConstantExpansion.expand, expand_const_id a, expand_const_id b]
  | _, .id a x y => by simp [ConstantExpansion.expand, expand_const_id a, expand_const_id x, expand_const_id y]
  | _, .lam b => by simp [ConstantExpansion.expand, expand_const_id b]
  | _, .app f a => by simp [ConstantExpansion.expand, expand_const_id f, expand_const_id a]
  | _, .pair a b => by simp [ConstantExpansion.expand, expand_const_id a, expand_const_id b]
  | _, .fst x => by simp [ConstantExpansion.expand, expand_const_id x]
  | _, .snd x => by simp [ConstantExpansion.expand, expand_const_id x]
  | _, .refl x => by simp [ConstantExpansion.expand, expand_const_id x]

private theorem expandCtx_const_id : ∀ {n : Nat} (Γ : Context n),
    ConstantExpansion.expandCtx (fun c => .const c) Γ = Γ
  | _, .nil => rfl
  | _, .snoc Γ a => by simp [ConstantExpansion.expandCtx, expandCtx_const_id Γ, expand_const_id a]

private theorem expand_swapSym_inv {n : Nat} (t : Term n) :
    ConstantExpansion.expand swapSym (ConstantExpansion.expand swapSym t) = t := by
  rw [← ConstantExpansion.expand_andThen]
  have hid : ConstantExpansion.andThen swapSym swapSym = fun c => .const c := funext swapSym_inv
  rw [hid]
  exact expand_const_id t

private theorem expandCtx_swapSym_inv {n : Nat} (Γ : Context n) :
    ConstantExpansion.expandCtx swapSym (ConstantExpansion.expandCtx swapSym Γ) = Γ := by
  rw [← ConstantExpansion.expandCtx_andThen]
  have hid : ConstantExpansion.andThen swapSym swapSym = fun c => .const c := funext swapSym_inv
  rw [hid]
  exact expandCtx_const_id Γ

private theorem goodCall_eta {n : Nat} (c : Call renSig n) : ∃ x, c = goodCall x := by
  obtain ⟨⟨i, hi⟩, vs⟩ := c
  have hlt : i < 1 := hi
  obtain rfl : i = 0 := by omega
  refine ⟨vs (⟨0, Nat.zero_lt_one⟩ : Fin 1), ?_⟩
  refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_)
  fin_cases j; rfl

private theorem ren_inv_state_left (x : baseProg.State) : renInv.state (renMap.state x) = x := by
  refine Subtype.ext ?_
  rcases x with ⟨⟨n, Γ, hs, ⟨ty, val⟩⟩, _⟩
  change List (Call baseSig n) at hs
  change Point.mk n (ConstantExpansion.expandCtx swapSym (ConstantExpansion.expandCtx swapSym Γ))
    ((hs.map renOpen.call).map invOpen.call)
    ⟨ConstantExpansion.expand swapSym (ConstantExpansion.expand swapSym ty),
     ConstantExpansion.expand swapSym (ConstantExpansion.expand swapSym val)⟩ = ⟨n, Γ, hs, ⟨ty, val⟩⟩
  have hcalls : (hs.map renOpen.call).map invOpen.call = hs := by
    rw [List.map_map]
    refine List.map_id'' (fun c => ?_) hs
    obtain ⟨v, rfl⟩ := okCall_eta c
    refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_)
    fin_cases j
    change ConstantExpansion.expand swapSym (ConstantExpansion.expand swapSym v) = v
    exact expand_swapSym_inv v
  rw [expandCtx_swapSym_inv, hcalls, expand_swapSym_inv, expand_swapSym_inv]

private theorem ren_inv_state_right (y : renProg.State) : renMap.state (renInv.state y) = y := by
  refine Subtype.ext ?_
  rcases y with ⟨⟨n, Γ, hs, ⟨ty, val⟩⟩, _⟩
  change List (Call renSig n) at hs
  change Point.mk n (ConstantExpansion.expandCtx swapSym (ConstantExpansion.expandCtx swapSym Γ))
    ((hs.map invOpen.call).map renOpen.call)
    ⟨ConstantExpansion.expand swapSym (ConstantExpansion.expand swapSym ty),
     ConstantExpansion.expand swapSym (ConstantExpansion.expand swapSym val)⟩ = ⟨n, Γ, hs, ⟨ty, val⟩⟩
  have hcalls : (hs.map invOpen.call).map renOpen.call = hs := by
    rw [List.map_map]
    refine List.map_id'' (fun c => ?_) hs
    obtain ⟨v, rfl⟩ := goodCall_eta c
    refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_)
    fin_cases j
    change ConstantExpansion.expand swapSym (ConstantExpansion.expand swapSym v) = v
    exact expand_swapSym_inv v
  rw [expandCtx_swapSym_inv, hcalls, expand_swapSym_inv, expand_swapSym_inv]

private theorem step_of_observe {X Q : Type} {read : Q → PathPremises.Shape X} {q : Q} {x y : X}
    (h : read q = .step x y) : PathPremises.step read q = some (x, y) := by
  simp [PathPremises.step, h]

/-- Direct closed-step preservation for `renMap : Base → Renamed` (mapping `OkA ↦ GoodP` and `Go ↦ Go2`). -/
private theorem renMap_preserves_closed :
    ∀ {q : baseProg.Claim}, baseProg.closed q → renProg.closed (renMap.claim q) := by
  intro q hq
  refine Program.closed_induction (M := fun r => renProg.closed (renMap.claim r)) ?_ ?_ hq
  · rintro ⟨q₀, hq₀⟩ adv
    have adv' := Motion.advance_mono baseProg.root
      (fun c h => by
        obtain ⟨hc, _, hm⟩ := h
        exact (⟨hc, hm⟩ : ∃ hc : Motion.Typed baseProg.root c, renProg.closed (renMap.claim ⟨c, hc⟩)))
      adv
    have hmap_conv : ∀ {a b : Point baseSig},
        EqvGen (PathConversion.equation Motion.observe (fun c => ∃ hc, renProg.closed (renMap.claim ⟨c, hc⟩))) a b →
        EqvGen (PathConversion.equation Motion.observe (fun c => ∃ hc, renProg.closed ⟨c, hc⟩))
          (renOpen.point a) (renOpen.point b) := by
      intro a b chain
      induction chain with
      | rel x y h =>
        obtain ⟨r, law, hr, hcl⟩ := h
        have hobs : Motion.observe (renOpen.sequent (r : Query baseTheory)) =
            .equation (renOpen.point x) (renOpen.point y) :=
          (OpenAction.observe renOpen r).trans (congrArg (PathPremises.Shape.map renOpen.point) law)
        exact .rel _ _ ⟨renOpen.sequent r, hobs, renMap.property.sequent hr, hcl⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
    have hmap_inst : ∀ {q₁ : Query baseTheory}, Motion.Typed baseTheory q₁ →
        Motion.InstanceAt baseTheory (fun c => ∃ hc, renProg.closed (renMap.claim ⟨c, hc⟩)) q₁ →
        Motion.InstanceAt renTheory (fun c => ∃ hc, renProg.closed ⟨c, hc⟩) (renOpen.sequent q₁) := by
      intro q₁ ht₁ inst
      obtain ⟨i, n, Γ, hs, σ, rfl, _, hvalid, hch⟩ := inst
      rcases base_index_cases i with rfl | rfl
      · change Assignment 0 n at σ
        have hres_eq : (renOpen.sequent (Motion.applyAt okASch Γ hs σ).result : Query renTheory) =
            (Motion.applyAt goodPSch (ConstantExpansion.expandCtx swapSym Γ)
              (hs.map renOpen.call) Fin.elim0).result := by
          simp only [Motion.applyAt, okASch, goodPSch, OpenAction.sequent, OpenAction.goal,
            Motion.Goal.atSub, okCall_at, goodCall_at]
          congr 1; congr 1; refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_); fin_cases j; rfl
        refine ⟨⟨0, by decide⟩, n, ConstantExpansion.expandCtx swapSym Γ, hs.map renOpen.call, Fin.elim0,
          hres_eq, rfl, ?_, nofun⟩
        change Valid baseEntry (Motion.applyAt okASch Γ hs σ).obligations.checks at hvalid
        have hsrc := (slots_iff baseEntry okASch.telescope Γ σ).mp
          (fun c hc => hvalid c (List.mem_append_left _ (List.mem_append_left _ hc)))
        have hslot_ok : Valid renEntry
            (slots goodPSch.telescope (ConstantExpansion.expandCtx swapSym Γ) Fin.elim0) :=
          (slots_iff renEntry .nil _ _).mpr ⟨renMap.property.constants.context hsrc.1, fun i => i.elim0⟩
        intro c hc
        change c ∈ (Motion.applyAt goodPSch (ConstantExpansion.expandCtx swapSym Γ)
          (hs.map renOpen.call) Fin.elim0).obligations.checks at hc
        simp only [Motion.applyAt, goodPSch, Motion.together, Motion.Tasks.all,
          List.map_nil, List.flatMap_nil, List.append_nil, List.mem_append] at hc
        rcases hc with hc | hc
        · exact hslot_ok c hc
        · have hreq : Valid renEntry (renOpen.sequent (Motion.applyAt okASch Γ hs σ).result).requirements :=
            renMap.property.sequent ht₁
          rw [hres_eq] at hreq
          exact hreq c hc
      · change Assignment 1 n at σ
        have hres_eq : (renOpen.sequent (Motion.applyAt goSch Γ hs σ).result : Query renTheory) =
            (Motion.applyAt go2Sch (ConstantExpansion.expandCtx swapSym Γ)
              (hs.map renOpen.call) (renOpen.arguments σ)).result := rfl
        refine ⟨⟨1, by decide⟩, n, ConstantExpansion.expandCtx swapSym Γ, hs.map renOpen.call,
          renOpen.arguments σ, hres_eq, rfl, ?_, ?_⟩
        · change Valid baseEntry (Motion.applyAt goSch Γ hs σ).obligations.checks at hvalid
          change Motion.Typed baseTheory (Motion.applyAt goSch Γ hs σ).result at ht₁
          change Valid renEntry (Motion.applyAt go2Sch (ConstantExpansion.expandCtx swapSym Γ)
            (hs.map renOpen.call) (renOpen.arguments σ)).obligations.checks
          have hsrc := (slots_iff baseEntry goSch.telescope Γ σ).mp
            (fun c hc => hvalid c (List.mem_append_left _ (List.mem_append_left _ hc)))
          have hmor := renMap.property.constants.contextMorphism hsrc.2
          change FormationSensitive.CtxMor (rules renEntry)
            (ConstantExpansion.expandCtx swapSym goSch.telescope)
            (ConstantExpansion.expandCtx swapSym Γ) (renOpen.arguments σ) at hmor
          have hctx_eq : ConstantExpansion.expandCtx swapSym goSch.telescope = go2Sch.telescope := by
            simp [goSch, go2Sch, tmT, tmItem, ConstantExpansion.expandCtx, ConstantExpansion.expand,
              swapSym, swapName, liftClosed, rename]
          rw [hctx_eq] at hmor
          have hslot_ok : Valid renEntry
              (slots go2Sch.telescope (ConstantExpansion.expandCtx swapSym Γ) (renOpen.arguments σ)) :=
            (slots_iff renEntry go2Sch.telescope _ _).mpr ⟨renMap.property.constants.context hsrc.1, hmor⟩
          have hres_ok : Valid renEntry (renOpen.sequent (Motion.applyAt goSch Γ hs σ).result).requirements :=
            renMap.property.sequent ht₁
          rw [hres_eq] at hres_ok
          have hprem_src : Valid baseEntry (⟨n, Γ, hs, .judgment (okCall (σ 0))⟩ : Query baseTheory).requirements := by
            intro c hc
            apply hvalid c
            simp only [Motion.applyAt, goSch, Motion.together, Motion.Tasks.all, Motion.one,
              Motion.Goal.atSub, okCall_at1, List.map_cons, List.map_nil,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
            exact .inr hc
          have hprem_ok := renMap.property.sequent hprem_src
          intro c hc
          simp only [Motion.applyAt, go2Sch, Motion.together, Motion.Tasks.all, Motion.one,
            Motion.Goal.atSub, goodCall_at1, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hc
          rcases hc with (h1 | h2) | h3
          · exact hslot_ok c h1
          · exact hres_ok c h2
          · have heq : (⟨n, ConstantExpansion.expandCtx swapSym Γ, hs.map renOpen.call,
                .judgment (goodCall (renOpen.arguments σ 0))⟩ : Query renProg.root) =
                (renOpen.sequent ⟨n, Γ, hs, .judgment (okCall (σ 0))⟩ : Query renProg.root) := by
              congr 1; congr 1; refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_); fin_cases j; rfl
            exact hprem_ok c (Eq.mp (congrArg (fun q => c ∈ q.requirements) heq) h3)
        · change ∀ q ∈ (Motion.applyAt goSch Γ hs σ).obligations.children,
            ∃ hc, renProg.closed (renMap.claim ⟨q, hc⟩) at hch
          intro c hc
          change c ∈ (Motion.applyAt go2Sch (ConstantExpansion.expandCtx swapSym Γ)
            (hs.map renOpen.call) (renOpen.arguments σ)).obligations.children at hc
          simp only [Motion.applyAt, go2Sch, Motion.together, Motion.Tasks.all, Motion.one,
            Motion.Goal.atSub, goodCall_at1, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
          cases List.mem_singleton.mp hc
          obtain ⟨hc0, hcl0⟩ := hch _ List.mem_cons_self
          have heq : (⟨n, ConstantExpansion.expandCtx swapSym Γ, hs.map renOpen.call,
              .judgment (goodCall (renOpen.arguments σ 0))⟩ : Query renProg.root) =
              (renOpen.sequent ⟨n, Γ, hs, .judgment ((okCall (.var 0)).atSub σ)⟩ : Query renProg.root) := by
            rw [okCall_at1]; congr 1; congr 1; refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_); fin_cases j; rfl
          exact Eq.mp (congrArg (fun q : Query renProg.root => ∃ hc, renProg.closed ⟨q, hc⟩) heq.symm)
            ⟨renMap.property.sequent hc0, hcl0⟩
    have hmap_direct : Motion.Direct baseProg.root
        (fun c => ∃ hc, renProg.closed (renMap.claim ⟨c, hc⟩)) q₀ →
        Motion.Direct renProg.root (fun c => ∃ hc, renProg.closed ⟨c, hc⟩) (renMap.claim ⟨q₀, hq₀⟩).val := by
      intro hd
      cases hd with
      | source inst => exact .source (hmap_inst hq₀ inst)
      | assumption Δ us j mem _ =>
        exact .assumption _ _ _ (List.mem_map_of_mem mem) (renMap.property.sequent hq₀)
      | structural _ sep _ =>
        exact .structural _
          (FamilyReading.Receiving.Renaming.separated_image (a := renMap) (ρ := swapName)
            (fun _ => rfl) swapName_inj swapName_nominals swapName_headWords q₀ sep)
          (renMap.property.sequent hq₀)
      | conversion Δ us a l r _ chain =>
        exact .conversion _ _ _ _ _ (renMap.property.sequent hq₀) (hmap_conv chain)
    refine Program.closed_by_rule ?_
    unfold Motion.Advance at adv' ⊢
    rcases q₀ with ⟨n₀, Γ₀, hs₀, g₀⟩
    cases g₀ with
    | judgment _ | apart _ _ _ | absent _ _ | equation _ _ _ => exact hmap_direct adv'
    | path a b =>
      have hmap_path : ∀ {x y : Point baseSig},
          Relation.ReflTransGen (PathPremises.Edge Motion.observe
            (fun c => ∃ hc, renProg.closed (renMap.claim ⟨c, hc⟩))) x y →
          Relation.ReflTransGen (PathPremises.Edge Motion.observe
            (fun c => ∃ hc, renProg.closed ⟨c, hc⟩)) (renOpen.point x) (renOpen.point y) := by
        intro x y hp
        induction hp with
        | refl => exact .refl
        | tail _ hedge ih =>
          obtain ⟨q', hst, hc', hcl'⟩ := hedge
          refine ih.tail ⟨renOpen.sequent q', ?_, renMap.property.sequent hc', hcl'⟩
          unfold PathPremises.step at hst
          split at hst <;> try contradiction
          rename_i hobs'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
          exact step_of_observe ((OpenAction.observe renOpen q').trans
            (congrArg (PathPremises.Shape.map renOpen.point) hobs'))
      exact hmap_path adv'
    | step a b =>
      change Motion.Changes _ _ _ _ at adv' ⊢
      obtain ⟨u, v, left, ⟨q', hedge, inst⟩, right⟩ := adv'
      refine ⟨renOpen.point u, renOpen.point v, hmap_conv left, ?_, hmap_conv right⟩
      have hqt : Motion.Typed baseTheory q' := by
        obtain ⟨i, n, Γ, hs, σ, rfl, _, hval, _⟩ := inst
        exact fun c hc => hval c (List.mem_append_left _ (List.mem_append_right _ hc))
      refine ⟨renOpen.sequent q', ?_, hmap_inst hqt inst⟩
      unfold PathPremises.step at hedge
      split at hedge <;> try contradiction
      rename_i hobs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hedge)
      exact step_of_observe ((OpenAction.observe renOpen q').trans
        (congrArg (PathPremises.Shape.map renOpen.point) hobs'))
  · intro x use hgrant hprem
    rcases use with pos | (law | ⟨prov, idx, ps⟩) | ⟨fuel | idx, inner⟩
    · exact False.elim (permits_false_of_no_positions_services baseNoPos rfl x pos hgrant)
    · obtain ⟨_, a, b, hobs, hlaw⟩ := (baseProg.conversion_iff .modulo x law).mp hgrant
      have hconv_src := (hprem law List.mem_cons_self).2
      have hobs' : Motion.observe (renMap.claim x).val = .path (renOpen.point a) (renOpen.point b) :=
        (OpenAction.observe renOpen x.val).trans (congrArg (PathPremises.Shape.map renOpen.point) hobs)
      have hlaw' : Motion.observe (renMap.claim law).val = .equation (renOpen.point a) (renOpen.point b) :=
        (OpenAction.observe renOpen law.val).trans (congrArg (PathPremises.Shape.map renOpen.point) hlaw)
      exact Program.closed_by_use ((renProg.conversion_iff .modulo (renMap.claim x) (renMap.claim law)).mpr
        ⟨rfl, renOpen.point a, renOpen.point b, hobs', hlaw'⟩)
        (fun y hy => by cases List.mem_singleton.mp hy; exact hconv_src)
    · exact False.elim (service_false_of_no_services rfl x prov idx ps hgrant)
    · exact Program.closed_of_shows (renMap_keeps x inner ⟨fuel, Program.display_iff.mp hgrant⟩)
        (hprem inner List.mem_cons_self).2
    · have hclosed_x : baseProg.closed x :=
        Program.closed_by_use hgrant (fun y hy => by
          cases List.mem_singleton.mp hy; exact (hprem inner List.mem_cons_self).1)
      obtain ⟨_, _, hctx⟩ := (baseProg.congruence_iff .modulo x inner idx).mp hgrant
      rcases x with ⟨⟨n, Γ, hs, g⟩, hx⟩
      cases g with
      | equation ty u v =>
        have huv := ConservativeGrowth.eq_is_displayRelated_of_no_eq_rules baseProg baseNoEq baseNoPos rfl
          ⟨⟨n, Γ, hs, .equation ty u v⟩, hx⟩ hclosed_x rfl
        have huv' : Related renTheory (ConstantExpansion.expand swapSym u) (ConstantExpansion.expand swapSym v) :=
          Motion.Display.Related.expanded basePlain (fun k => by cases k <;> decide) huv
        have hx' := renMap.property.sequent hx
        have ht_refl : Motion.Typed renTheory ⟨n, ConstantExpansion.expandCtx swapSym Γ, hs.map renOpen.call,
            .equation (ConstantExpansion.expand swapSym ty) (ConstantExpansion.expand swapSym u)
              (ConstantExpansion.expand swapSym u)⟩ := by
          intro c hc
          simp only [Motion.Sequent.requirements, Motion.Goal.requirements, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          apply hx' c
          simp only [OpenAction.sequent, OpenAction.goal, Motion.Sequent.requirements,
            Motion.Goal.requirements, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          rcases hc with hass | rfl | rfl | rfl
          · exact .inl hass
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inl rfl))
        have hrefl : renProg.closed ⟨_, ht_refl⟩ :=
          Program.closed_by_rule (.conversion _ _ _ _ _ ht_refl (.refl _))
        have hshows : Program.Shows ⟨_, ht_refl⟩
            (renMap.claim ⟨⟨n, Γ, hs, .equation ty u v⟩, hx⟩) :=
          Motion.Display.agrees_complete (T := renTheory)
            (Γ := ConstantExpansion.expandCtx swapSym Γ) (hs := hs.map renOpen.call) (ks := hs.map renOpen.call)
            (g := .equation (ConstantExpansion.expand swapSym ty) (ConstantExpansion.expand swapSym u)
              (ConstantExpansion.expand swapSym u))
            (h := .equation (ConstantExpansion.expand swapSym ty) (ConstantExpansion.expand swapSym u)
              (ConstantExpansion.expand swapSym v))
            (fun _ => Iff.rfl) rfl (by simp [Related.same, huv'])
        exact Program.closed_of_shows hshows hrefl
      | _ => simp [equationContext] at hctx

private theorem ren_index_cases (i : renTheory.Index) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
  rcases i with ⟨i, hi⟩
  have hlt : i < 2 := by simpa [renTheory, renSelection] using hi
  simp only [Fin.mk.injEq]
  omega

/-- Symmetric closed-step preservation for `renInv : Renamed → Base` (`GoodP ↦ OkA` and `Go2 ↦ Go`). -/
private theorem renInv_preserves_closed :
    ∀ {q : renProg.Claim}, renProg.closed q → baseProg.closed (renInv.claim q) := by
  intro q hq
  refine Program.closed_induction (M := fun r => baseProg.closed (renInv.claim r)) ?_ ?_ hq
  · rintro ⟨q₀, hq₀⟩ adv
    have adv' := Motion.advance_mono renProg.root
      (fun c h => by
        obtain ⟨hc, _, hm⟩ := h
        exact (⟨hc, hm⟩ : ∃ hc : Motion.Typed renProg.root c, baseProg.closed (renInv.claim ⟨c, hc⟩)))
      adv
    have hmap_conv : ∀ {a b : Point renSig},
        EqvGen (PathConversion.equation Motion.observe (fun c => ∃ hc, baseProg.closed (renInv.claim ⟨c, hc⟩))) a b →
        EqvGen (PathConversion.equation Motion.observe (fun c => ∃ hc, baseProg.closed ⟨c, hc⟩))
          (invOpen.point a) (invOpen.point b) := by
      intro a b chain
      induction chain with
      | rel x y h =>
        obtain ⟨r, law, hr, hcl⟩ := h
        have hobs : Motion.observe (invOpen.sequent (r : Query renTheory)) =
            .equation (invOpen.point x) (invOpen.point y) :=
          (OpenAction.observe invOpen r).trans (congrArg (PathPremises.Shape.map invOpen.point) law)
        exact .rel _ _ ⟨invOpen.sequent r, hobs, renInv.property.sequent hr, hcl⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
    have hmap_inst : ∀ {q₁ : Query renTheory}, Motion.Typed renTheory q₁ →
        Motion.InstanceAt renTheory (fun c => ∃ hc, baseProg.closed (renInv.claim ⟨c, hc⟩)) q₁ →
        Motion.InstanceAt baseTheory (fun c => ∃ hc, baseProg.closed ⟨c, hc⟩) (invOpen.sequent q₁) := by
      intro q₁ ht₁ inst
      obtain ⟨i, n, Γ, hs, σ, rfl, _, hvalid, hch⟩ := inst
      rcases ren_index_cases i with rfl | rfl
      · change Assignment 0 n at σ
        have hres_eq : (invOpen.sequent (Motion.applyAt goodPSch Γ hs σ).result : Query baseTheory) =
            (Motion.applyAt okASch (ConstantExpansion.expandCtx swapSym Γ)
              (hs.map invOpen.call) Fin.elim0).result := by
          simp only [Motion.applyAt, goodPSch, okASch, OpenAction.sequent, OpenAction.goal,
            Motion.Goal.atSub, goodCall_at, okCall_at]
          congr 1; congr 1; refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_); fin_cases j; rfl
        refine ⟨⟨0, by decide⟩, n, ConstantExpansion.expandCtx swapSym Γ, hs.map invOpen.call, Fin.elim0,
          hres_eq, rfl, ?_, nofun⟩
        change Valid renEntry (Motion.applyAt goodPSch Γ hs σ).obligations.checks at hvalid
        have hsrc := (slots_iff renEntry goodPSch.telescope Γ σ).mp
          (fun c hc => hvalid c (List.mem_append_left _ (List.mem_append_left _ hc)))
        have hslot_ok : Valid baseEntry
            (slots okASch.telescope (ConstantExpansion.expandCtx swapSym Γ) Fin.elim0) :=
          (slots_iff baseEntry .nil _ _).mpr ⟨renInv.property.constants.context hsrc.1, fun i => i.elim0⟩
        intro c hc
        change c ∈ (Motion.applyAt okASch (ConstantExpansion.expandCtx swapSym Γ)
          (hs.map invOpen.call) Fin.elim0).obligations.checks at hc
        simp only [Motion.applyAt, okASch, Motion.together, Motion.Tasks.all,
          List.map_nil, List.flatMap_nil, List.append_nil, List.mem_append] at hc
        rcases hc with hc | hc
        · exact hslot_ok c hc
        · have hreq : Valid baseEntry (invOpen.sequent (Motion.applyAt goodPSch Γ hs σ).result).requirements :=
            renInv.property.sequent ht₁
          rw [hres_eq] at hreq
          exact hreq c hc
      · change Assignment 1 n at σ
        have hres_eq : (invOpen.sequent (Motion.applyAt go2Sch Γ hs σ).result : Query baseTheory) =
            (Motion.applyAt goSch (ConstantExpansion.expandCtx swapSym Γ)
              (hs.map invOpen.call) (invOpen.arguments σ)).result := rfl
        refine ⟨⟨1, by decide⟩, n, ConstantExpansion.expandCtx swapSym Γ, hs.map invOpen.call,
          invOpen.arguments σ, hres_eq, rfl, ?_, ?_⟩
        · change Valid renEntry (Motion.applyAt go2Sch Γ hs σ).obligations.checks at hvalid
          change Motion.Typed renTheory (Motion.applyAt go2Sch Γ hs σ).result at ht₁
          change Valid baseEntry (Motion.applyAt goSch (ConstantExpansion.expandCtx swapSym Γ)
            (hs.map invOpen.call) (invOpen.arguments σ)).obligations.checks
          have hsrc := (slots_iff renEntry go2Sch.telescope Γ σ).mp
            (fun c hc => hvalid c (List.mem_append_left _ (List.mem_append_left _ hc)))
          have hmor := renInv.property.constants.contextMorphism hsrc.2
          change FormationSensitive.CtxMor (rules baseEntry)
            (ConstantExpansion.expandCtx swapSym go2Sch.telescope)
            (ConstantExpansion.expandCtx swapSym Γ) (invOpen.arguments σ) at hmor
          have hctx_eq : ConstantExpansion.expandCtx swapSym go2Sch.telescope = goSch.telescope := by
            simp [goSch, go2Sch, tmT, tmItem, ConstantExpansion.expandCtx, ConstantExpansion.expand,
              swapSym, swapName, liftClosed, rename]
          rw [hctx_eq] at hmor
          have hslot_ok : Valid baseEntry
              (slots goSch.telescope (ConstantExpansion.expandCtx swapSym Γ) (invOpen.arguments σ)) :=
            (slots_iff baseEntry goSch.telescope _ _).mpr ⟨renInv.property.constants.context hsrc.1, hmor⟩
          have hres_ok : Valid baseEntry (invOpen.sequent (Motion.applyAt go2Sch Γ hs σ).result).requirements :=
            renInv.property.sequent ht₁
          rw [hres_eq] at hres_ok
          have hprem_src : Valid renEntry (⟨n, Γ, hs, .judgment (goodCall (σ 0))⟩ : Query renTheory).requirements := by
            intro c hc
            apply hvalid c
            simp only [Motion.applyAt, go2Sch, Motion.together, Motion.Tasks.all, Motion.one,
              Motion.Goal.atSub, goodCall_at1, List.map_cons, List.map_nil,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
            exact .inr hc
          have hprem_ok := renInv.property.sequent hprem_src
          intro c hc
          simp only [Motion.applyAt, goSch, Motion.together, Motion.Tasks.all, Motion.one,
            Motion.Goal.atSub, okCall_at1, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hc
          rcases hc with (h1 | h2) | h3
          · exact hslot_ok c h1
          · exact hres_ok c h2
          · have heq : (⟨n, ConstantExpansion.expandCtx swapSym Γ, hs.map invOpen.call,
                .judgment (okCall (invOpen.arguments σ 0))⟩ : Query baseProg.root) =
                (invOpen.sequent ⟨n, Γ, hs, .judgment (goodCall (σ 0))⟩ : Query baseProg.root) := by
              congr 1; congr 1; refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_); fin_cases j; rfl
            exact hprem_ok c (Eq.mp (congrArg (fun q => c ∈ q.requirements) heq) h3)
        · change ∀ q ∈ (Motion.applyAt go2Sch Γ hs σ).obligations.children,
            ∃ hc, baseProg.closed (renInv.claim ⟨q, hc⟩) at hch
          intro c hc
          change c ∈ (Motion.applyAt goSch (ConstantExpansion.expandCtx swapSym Γ)
            (hs.map invOpen.call) (invOpen.arguments σ)).obligations.children at hc
          simp only [Motion.applyAt, goSch, Motion.together, Motion.Tasks.all, Motion.one,
            Motion.Goal.atSub, okCall_at1, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
          cases List.mem_singleton.mp hc
          obtain ⟨hc0, hcl0⟩ := hch _ List.mem_cons_self
          have heq : (⟨n, ConstantExpansion.expandCtx swapSym Γ, hs.map invOpen.call,
              .judgment (okCall (invOpen.arguments σ 0))⟩ : Query baseProg.root) =
              (invOpen.sequent ⟨n, Γ, hs, .judgment ((goodCall (.var 0)).atSub σ)⟩ : Query baseProg.root) := by
            rw [goodCall_at1]; congr 1; congr 1; refine congrArg (Call.mk ⟨0, by decide⟩) (funext fun j => ?_); fin_cases j; rfl
          exact Eq.mp (congrArg (fun q : Query baseProg.root => ∃ hc, baseProg.closed ⟨q, hc⟩) heq.symm)
            ⟨renInv.property.sequent hc0, hcl0⟩
    have hmap_direct : Motion.Direct renProg.root
        (fun c => ∃ hc, baseProg.closed (renInv.claim ⟨c, hc⟩)) q₀ →
        Motion.Direct baseProg.root (fun c => ∃ hc, baseProg.closed ⟨c, hc⟩) (renInv.claim ⟨q₀, hq₀⟩).val := by
      intro hd
      cases hd with
      | source inst => exact .source (hmap_inst hq₀ inst)
      | assumption Δ us j mem _ =>
        exact .assumption _ _ _ (List.mem_map_of_mem mem) (renInv.property.sequent hq₀)
      | structural _ sep _ =>
        exact .structural _
          (FamilyReading.Receiving.Renaming.separated_image (a := renInv) (ρ := swapName)
            (fun _ => rfl) swapName_inj swapName_nominals swapName_headWords q₀ sep)
          (renInv.property.sequent hq₀)
      | conversion Δ us a l r _ chain =>
        exact .conversion _ _ _ _ _ (renInv.property.sequent hq₀) (hmap_conv chain)
    refine Program.closed_by_rule ?_
    unfold Motion.Advance at adv' ⊢
    rcases q₀ with ⟨n₀, Γ₀, hs₀, g₀⟩
    cases g₀ with
    | judgment _ | apart _ _ _ | absent _ _ | equation _ _ _ => exact hmap_direct adv'
    | path a b =>
      have hmap_path : ∀ {x y : Point renSig},
          Relation.ReflTransGen (PathPremises.Edge Motion.observe
            (fun c => ∃ hc, baseProg.closed (renInv.claim ⟨c, hc⟩))) x y →
          Relation.ReflTransGen (PathPremises.Edge Motion.observe
            (fun c => ∃ hc, baseProg.closed ⟨c, hc⟩)) (invOpen.point x) (invOpen.point y) := by
        intro x y hp
        induction hp with
        | refl => exact .refl
        | tail _ hedge ih =>
          obtain ⟨q', hst, hc', hcl'⟩ := hedge
          refine ih.tail ⟨invOpen.sequent q', ?_, renInv.property.sequent hc', hcl'⟩
          unfold PathPremises.step at hst
          split at hst <;> try contradiction
          rename_i hobs'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
          exact step_of_observe ((OpenAction.observe invOpen q').trans
            (congrArg (PathPremises.Shape.map invOpen.point) hobs'))
      exact hmap_path adv'
    | step a b =>
      change Motion.Changes _ _ _ _ at adv' ⊢
      obtain ⟨u, v, left, ⟨q', hedge, inst⟩, right⟩ := adv'
      refine ⟨invOpen.point u, invOpen.point v, hmap_conv left, ?_, hmap_conv right⟩
      have hqt : Motion.Typed renTheory q' := by
        obtain ⟨i, n, Γ, hs, σ, rfl, _, hval, _⟩ := inst
        exact fun c hc => hval c (List.mem_append_left _ (List.mem_append_right _ hc))
      refine ⟨invOpen.sequent q', ?_, hmap_inst hqt inst⟩
      unfold PathPremises.step at hedge
      split at hedge <;> try contradiction
      rename_i hobs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hedge)
      exact step_of_observe ((OpenAction.observe invOpen q').trans
        (congrArg (PathPremises.Shape.map invOpen.point) hobs'))
  · intro x use hgrant hprem
    rcases use with pos | (law | ⟨prov, idx, ps⟩) | ⟨fuel | idx, inner⟩
    · exact False.elim (permits_false_of_no_positions_services renNoPos rfl x pos hgrant)
    · obtain ⟨_, a, b, hobs, hlaw⟩ := (renProg.conversion_iff .modulo x law).mp hgrant
      have hconv_src := (hprem law List.mem_cons_self).2
      have hobs' : Motion.observe (renInv.claim x).val = .path (invOpen.point a) (invOpen.point b) :=
        (OpenAction.observe invOpen x.val).trans (congrArg (PathPremises.Shape.map invOpen.point) hobs)
      have hlaw' : Motion.observe (renInv.claim law).val = .equation (invOpen.point a) (invOpen.point b) :=
        (OpenAction.observe invOpen law.val).trans (congrArg (PathPremises.Shape.map invOpen.point) hlaw)
      exact Program.closed_by_use ((baseProg.conversion_iff .modulo (renInv.claim x) (renInv.claim law)).mpr
        ⟨rfl, invOpen.point a, invOpen.point b, hobs', hlaw'⟩)
        (fun y hy => by cases List.mem_singleton.mp hy; exact hconv_src)
    · exact False.elim (service_false_of_no_services rfl x prov idx ps hgrant)
    · exact Program.closed_of_shows (renInv_keeps x inner ⟨fuel, Program.display_iff.mp hgrant⟩)
        (hprem inner List.mem_cons_self).2
    · have hclosed_x : renProg.closed x :=
        Program.closed_by_use hgrant (fun y hy => by
          cases List.mem_singleton.mp hy; exact (hprem inner List.mem_cons_self).1)
      obtain ⟨_, _, hctx⟩ := (renProg.congruence_iff .modulo x inner idx).mp hgrant
      rcases x with ⟨⟨n, Γ, hs, g⟩, hx⟩
      cases g with
      | equation ty u v =>
        have huv := ConservativeGrowth.eq_is_displayRelated_of_no_eq_rules renProg renNoEq renNoPos rfl
          ⟨⟨n, Γ, hs, .equation ty u v⟩, hx⟩ hclosed_x rfl
        have huv' : Related baseTheory (ConstantExpansion.expand swapSym u) (ConstantExpansion.expand swapSym v) :=
          Motion.Display.Related.expanded renPlain (fun k => by cases k <;> decide) huv
        have hx' := renInv.property.sequent hx
        have ht_refl : Motion.Typed baseTheory ⟨n, ConstantExpansion.expandCtx swapSym Γ, hs.map invOpen.call,
            .equation (ConstantExpansion.expand swapSym ty) (ConstantExpansion.expand swapSym u)
              (ConstantExpansion.expand swapSym u)⟩ := by
          intro c hc
          simp only [Motion.Sequent.requirements, Motion.Goal.requirements, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hc
          apply hx' c
          simp only [OpenAction.sequent, OpenAction.goal, Motion.Sequent.requirements,
            Motion.Goal.requirements, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          rcases hc with hass | rfl | rfl | rfl
          · exact .inl hass
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inl rfl))
        have hrefl : baseProg.closed ⟨_, ht_refl⟩ :=
          Program.closed_by_rule (.conversion _ _ _ _ _ ht_refl (.refl _))
        have hshows : Program.Shows ⟨_, ht_refl⟩
            (renInv.claim ⟨⟨n, Γ, hs, .equation ty u v⟩, hx⟩) :=
          Motion.Display.agrees_complete (T := baseTheory)
            (Γ := ConstantExpansion.expandCtx swapSym Γ) (hs := hs.map invOpen.call) (ks := hs.map invOpen.call)
            (g := .equation (ConstantExpansion.expand swapSym ty) (ConstantExpansion.expand swapSym u)
              (ConstantExpansion.expand swapSym u))
            (h := .equation (ConstantExpansion.expand swapSym ty) (ConstantExpansion.expand swapSym u)
              (ConstantExpansion.expand swapSym v))
            (fun _ => Iff.rfl) rfl (by simp [Related.same, huv'])
        exact Program.closed_of_shows hshows hrefl
      | _ => simp [equationContext] at hctx

private theorem renMap_preserves_one : Positive.Preserves renMap (.one renProg) :=
  fun _ _ hq => .proved (renMap_preserves_closed hq)

private theorem renInv_preserves_one : Positive.Preserves renInv (.one baseProg) :=
  fun _ _ hq => .proved (renInv_preserves_closed hq)

/-- **Reversible renaming isomorphism (`Base ↔ Renamed`)**: EVERY modal question `m`
(arbitrary combinations of `not`, `dia`, `box`, `and`, `or`, `is` in either `.pos` or `.neg` sign)
transports bidirectionally on `displayGraph` AND live Transform (`Frames.Observation.modal .declared`). -/
theorem reversible_renaming_modal_live_iff (m : Modal.Question baseProg)
    {Obj : Type*} {TermObj : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames TermObj Hom) (z : Obj) (prior : G) :
    (Frames.Observation.modal .declared m).holds (Frames.live X z prior) ↔
    (Frames.Observation.modal .declared (m.image renMap)).holds (Frames.live X z prior) := by
  have heq : ∀ x y : baseProg.State,
      (displayGraph baseProg).Equiv x y ↔
      (displayGraph renProg).Equiv (renMap.state x) (renMap.state y) := by
    intro x y
    refine ⟨renMap_keeps.equation renMap_preserves_one, fun h => ?_⟩
    have hback := renInv_keeps.equation renInv_preserves_one h
    rwa [ren_inv_state_left x, ren_inv_state_left y] at hback
  have hstep : ∀ x : baseProg.State,
      PreservesStepsAt (displayGraph baseProg) (displayGraph renProg) renMap.state x :=
    keepsDisplays_preservesStepsAt renMap_keeps renMap_preserves_one
  have hcov : ∀ x : baseProg.State,
      CoversOutgoingAt (displayGraph baseProg) (displayGraph renProg) renMap.state x := by
    intro x y' hst
    have hback := keepsDisplays_displayStep renInv_keeps renInv_preserves_one hst
    rw [ren_inv_state_left x] at hback
    exact ⟨renInv.state y', hback, by
      rw [ren_inv_state_right y']
      exact (displayGraph renProg).equations.iseqv.refl _⟩
  have hiff := transport_point_iff (S := displayGraph baseProg) (T := displayGraph renProg)
    (f := renMap.state) (φ := m.body) (s := m.focus)
    ⟨fun x t _ => (heq x t).mp, fun x t _ => (heq x t).mpr, fun x _ => hstep x, fun x _ => hcov x⟩
    ⟨fun x t _ => (heq x t).mp, fun x t _ => (heq x t).mpr, fun x _ => hstep x, fun x _ => hcov x⟩
  rcases m with ⟨sign, focus, body⟩
  cases sign with
  | pos =>
    simp only [Frames.Observation.holds, Modal.Question.image]
    exact (satPoint_live_shown_iff baseProg X z prior body focus).trans
      (hiff.trans (satPoint_live_shown_iff renProg X z prior _ _).symm)
  | neg =>
    simp only [Frames.Observation.holds, Modal.Question.image]
    exact not_congr ((satPoint_live_shown_iff baseProg X z prior body focus).trans
      (hiff.trans (satPoint_live_shown_iff renProg X z prior _ _).symm))

end ConcreteInfEq

end ConcreteDeclaredTheories

#print axioms ConcreteOpImg.obstruction_erased_step
#print axioms ConcreteOpImg.erased_step_box_live_transport
#print axioms ConcreteOpImg.reorder_dia_is_live_transport
#print axioms ConcreteOpImg.redex_wrap_dia_live_transport
#print axioms ConcreteOpImg.obstruction_growing_coverage_redex
#print axioms ConcreteOpImg.obstruction_expanded_step
#print axioms ConcreteFreshCollapse.obstruction_collapsed_freshness
#print axioms ConcreteFreshCollapse.obstruction_failed_eqRefl_under_negation
#print axioms ConcreteFreshCollapse.retained_freshness_and_eqRefl_live_transport
#print axioms ConcreteInfEq.equation_enriched_box_and_dia_live_transport
#print axioms ConcreteInfEq.obstruction_growing_coverage_eq
#print axioms ConcreteInfEq.obstruction_eq_collapse_refl
#print axioms ConcreteInfEq.reversible_renaming_modal_live_iff

#print axioms DisplayBound.ofNoEq
#print axioms displayStep_ofNoEq
#print axioms no_displayEquiv_of_noEq
#print axioms visit_openAt_display_preservesStepsAt
#print axioms visit_reversible_display_agreement
#print axioms observation_declared_live_transport
#print axioms observation_openAt_existentialPositive_live
#print axioms observation_openAt_existentialPositive_executes
#print axioms observation_reversible_live_iff
#print axioms atom_negation_polarity_table
#print axioms lack_of_cover_vs_false_formula

#print axioms keepsDisplays_displayStep
#print axioms keepsDisplays_preservesStepsAt
#print axioms keepsDisplays_of_openAt
#print axioms keepsDisplays_of_displayAction
#print axioms keepsDisplays_displayEquiv_of_noEq
#print axioms openAt_display_preservesStepsAt
#print axioms reversible_display_agreement
#print axioms DeclaredModalCert.ofRoute
#print axioms DeclaredModalCert.ofNoEq
#print axioms DisplayBound.holds
#print axioms DisplayBound.displayStep
#print axioms DisplayBound.dead
#print axioms DisplayBound.coversOutgoingAt
#print axioms DisplayBound.dead_coversOutgoingAt
#print axioms DisplayBound.local_preservesStepsAt
#print axioms DisplayInvariant.holds
#print axioms DisplayInvariant.no_displayEquiv
#print axioms DisplayInvariant.local_reflects
#print axioms DisplayInvariant.not_coversOutgoingAt
#print axioms declared_modal_transport
#print axioms declared_modal_transport_existentialPositive
#print axioms declared_modal_transport_universalPositive
#print axioms declared_modal_transport_neg_existentialPositive
#print axioms declared_modal_transport_neg_universalPositive
#print axioms declared_modal_transport_openAt_existentialPositive
#print axioms declared_modal_transport_reversible_iff
#print axioms declared_modal_transport_dead_box
#print axioms satPoint_live_shown_iff
#print axioms declared_modal_live_transport

end Mettapedia.GSLT.Compilation.Correctness.Observations.DeclaredModal
