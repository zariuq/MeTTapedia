module

public import Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
public import Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy
public import Mettapedia.Logic.SaturatedModels.CyclicReadout.BlockedGateQuotient

/-!
# Dynamic Behavioural Types for Infinite Systems

This module formalizes observer-indexed behavioural types over arbitrary (possibly infinite)
labelled transition systems, separating four distinct notions that must never be conflated:

1. **Regular tree-automaton state classification** (`PartitionWitness`);
2. **Exact modal transport** via a typed bounded morphism with valuation agreement on the
   formula's actual observation support (`IsBoundedMorphism` + `ObsAgreesOn`);
3. **One-sided / formula-specific approximation** (existential forward, universal backward);
4. **Answer-set vs. multiplicity / effect equality** (identical answer sets and modal truth
   can hide distinct step multiplicities or per-occurrence effects).

## Main Theorems

- `infinite_transfer_game_adequacy`: Exact composition of `SemanticTransfer` and `GameAdequacy`.
  For any (possibly infinite) LTS `source`, finite abstraction `model : FiniteModel Q Act Obs`,
  bounded morphism `proj : S → Q`, and observation agreement on the formula's support `supp`,
  the infinite-state behavioural type judgment holds at `s : S` iff `program.Denotes model (proj s)`
  iff a winning parity strategy exists iff a valid progress measure exists iff a globally valid
  finite `RegularProofGraph` exists at `program.initial (proj s)`.
- `change_obs_env_invariant` and `subst_obs_transfer`: Support-scoped invariance under changing
  observations outside the formula's support, and exact transport under observation substitution.
- `ho_observer_descends_iff` and `ho_observer_two_demands_separation`: Characterization of when
  a higher-order function-valued observer `Demand → S → Bool` descends through a quotient, with
  concrete witnessing demand pairs (including `three` vs. `plus` on `blockedGateMachine` and
  parity vs. `isZero` on `ℕ`).
- `refinement_reuse_law` and `coarsening_reuse_or_witness`: Exact upward reuse across quotient
  refinements and downward reuse (or explicit distinguishing pair) across coarsenings.
- `countdown_eventual_deadlock`: Proves universal eventual deadlock `μX.(□⊥ ∨ (◇⊤ ∧ □X))` for
  every binary tree in `countdownSystem` by structural well-founded ranking, despite
  `countdown_no_finite_boundedMorphism` proving no finite behavioural quotient exists.
- `infFair_univ_buchi_certified` and `infUnfair_separates_existential_universal`: Infinite-state
  strictly increasing `ℕ`-indexed recurrent system (no finite cycles in `ℕ`) certified for both
  `νX.◇X` and alternating universal Büchi `νZ.μY` via a 3-state finite regular proof graph,
  contrasted with its unfair extension.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.CyclicReadout.DynamicBehaviour

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.Logic.ModalMuCalculus.EvaluationGame
open Mettapedia.Logic.ModalMuCalculus.EvaluationGame.Adequacy
open Mettapedia.Logic.ModalQuantaleSemantics.Boolean
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.MuCalculusBoundary
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.Parity
open Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
open Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy
open Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy.GameControls
open Mettapedia.Logic.SaturatedModels.CyclicReadout.BlockedGateQuotient
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

universe u v w

/-! ## Section 1: Observer-Indexed Behavioural Type Judgments & Semantic Distinctions -/

/-- Explicit semantic mode tagging what kind of evidence or equality a claim carries.
    Different modes carry strictly different mathematical licences and must never be conflated. -/
inductive ObservationMode where
  | regularStateClassification
  | exactBoundedMorphism
  | existentialSimulationForward
  | universalSimulationBackward
  | answerSetOnly
  | multiplicityAndEffects
  deriving DecidableEq, Repr

/-- An observer-indexed behavioural type specification over an arbitrary (possibly infinite)
    state space `S`, typed action signature `Act`, and typed observation signature `Obs`.
    Keeps source transition semantics, observation interpretation, formula, ambient observation
    binding, support, permitted continuation/edit relation, and observation mode explicit. -/
structure BehTypeSpec (S : Type u) (Act : Type v) (Obs : Type w) where
  source : LTS S Act
  interp : Obs → S → Prop
  support : Set Obs
  mode : ObservationMode
  program : Program Act Obs
  support_covers : ∀ i : Fin program.variableCount, program.observation i ∈ support

/-- The observer-indexed semantic environment of a `BehTypeSpec`. -/
def BehTypeSpec.env {S : Type u} {Act : Type v} {Obs : Type w}
    (spec : BehTypeSpec S Act Obs) : Env S spec.program.variableCount :=
  fun i => { s | spec.interp (spec.program.observation i) s }

/-- **Observer-indexed semantic judgment**: state `s : S` satisfies the behavioural type `spec`. -/
def BehTypeSpec.Holds {S : Type u} {Act : Type v} {Obs : Type w}
    (spec : BehTypeSpec S Act Obs) (s : S) : Prop :=
  satisfies spec.source spec.env spec.program.formula s

/-- Observation agreement between a concrete interpretation `sourceObs` and a finite quotient
    `model` along `proj`, scoped ONLY to the observation support `supp`. -/
def ObsAgreesOn {S : Type u} {Q : Type*} {Act : Type v} {Obs : Type w} [Fintype Q]
    (proj : S → Q) (sourceObs : Obs → S → Prop) (model : FiniteModel Q Act Obs)
    (supp : Set Obs) : Prop :=
  ∀ o ∈ supp, ∀ s : S, sourceObs o s ↔ model.holds (proj s) o = true

/-! ### Explicit Distinctions Between Observation Modes -/

/-- **Distinction 1 (Regular Automaton State Classification ≠ Exact Modal Quotient)**:
    On the same infinite `BTree` carrier of `blockedGateMachine`, `blockedGateWitness` is a
    certified 15-state regular tree automaton that fails to be a bounded morphism, whereas
    `obsWord obsThree` is an exact 8-state bounded morphism preserving full modal μ-calculus. -/
theorem distinction_automaton_vs_modal_quotient :
    certifyPartition blockedGateMachine blockedGateWitness = true ∧
    (∀ Q_lts : LTS ℕ Unit,
      ¬ IsBoundedMorphism (ruleLTS blockedGateMachine) Q_lts blockedGateWitness.evalTree) ∧
    (Fintype.card { w // w ∈ wordsThree } = 8 ∧
      IsBoundedMorphism (ruleLTS blockedGateMachine) (wordQuotientLTS wordsThree)
        (fun t => ⟨obsWord obsThree t, obsWord_three_mem t⟩)) :=
  ⟨blockedGateMachine_certified, blockedGateWitness_not_boundedMorphism,
   blockedGate_quotient_three.{0}.1, blockedGate_quotient_three.{0}.2.1⟩

/-- **Distinction 2 (Answer-Set / Modal Equality ≠ Step Multiplicity & Effect Count)**:
    Two 1-step systems with identical start/answer sets and identical modal μ-calculus truth
    can have strictly different outgoing step multiplicities (`1 ≠ 2`). -/
theorem distinction_answer_vs_multiplicity :
    let ltsOne : LTS (Fin 2) Unit := { trans := fun s _ t => s.val = 0 ∧ t.val = 1 }
    let ltsTwo : LTS (Fin 3) Unit := { trans := fun s _ t => s.val = 0 ∧ (t.val = 1 ∨ t.val = 2) }
    let proj : Fin 3 → Fin 2 := fun x => if x.val = 0 then 0 else 1
    IsBoundedMorphism ltsTwo ltsOne proj ∧
    (Finset.univ.filter (fun t : Fin 2 => ltsOne.trans 0 () t)).card = 1 ∧
    (Finset.univ.filter (fun t : Fin 3 => ltsTwo.trans 0 () t)).card = 2 := by
  refine ⟨⟨?_, ?_⟩, by decide, by decide⟩
  · intro s _ s' ⟨hs, ht⟩
    fin_cases s <;> fin_cases s' <;> simp_all
  · intro s _ t' ⟨hs, ht⟩
    fin_cases s <;> fin_cases t' <;> simp_all
    exact ⟨1, Or.inl rfl, by decide⟩

/-! ## Section 2: Composition of `SemanticTransfer` and `GameAdequacy` (Infinite → Finite Proof Graph) -/

section TransferGameComposition

variable {S : Type u} {Q : Type*} {Act : Type*} {Obs : Type*}
variable [Fintype Q] [DecidableEq Q]

/-- **Support-Scoped Environment Invariance**:
    Changing `interp` outside `spec.support` leaves the infinite-state judgment unchanged. -/
theorem change_obs_env_invariant
    (spec : BehTypeSpec S Act Obs) (interp' : Obs → S → Prop)
    (hagree : ∀ o ∈ spec.support, ∀ s : S, interp' o s ↔ spec.interp o s)
    (s : S) :
    let spec' : BehTypeSpec S Act Obs := { spec with interp := interp' }
    spec'.Holds s ↔ spec.Holds s := by
  have henv : ({ spec with interp := interp' } : BehTypeSpec S Act Obs).env = spec.env := by
    funext i; ext x
    exact hagree (spec.program.observation i) (spec.support_covers i) x
  simp only [BehTypeSpec.Holds, henv]

/-- **Observation-Signature Re-indexing / Substitution Law**:
    Renaming observations along `σ : Obs → Obs'` preserves the infinite-state behavioural type
    judgment whenever `interp' (σ o) s ↔ interp o s` on `spec.support`. -/
def mapProgramObs {Obs' : Type*} (σ : Obs → Obs') (prog : Program Act Obs) :
    Program Act Obs' where
  variableCount := prog.variableCount
  formula := prog.formula
  observation := fun i => σ (prog.observation i)
  positive := prog.positive

theorem subst_obs_transfer {Obs' : Type*}
    (spec : BehTypeSpec S Act Obs) (σ : Obs → Obs') (interp' : Obs' → S → Prop)
    (hagree : ∀ o ∈ spec.support, ∀ s : S, interp' (σ o) s ↔ spec.interp o s)
    (s : S) :
    let spec' : BehTypeSpec S Act Obs' :=
      { source := spec.source
        interp := interp'
        support := σ '' spec.support
        mode := spec.mode
        program := mapProgramObs σ spec.program
        support_covers := fun i => ⟨spec.program.observation i, spec.support_covers i, rfl⟩ }
    spec'.Holds s ↔ spec.Holds s := by
  intro spec'
  have henv : spec'.env = spec.env := by
    funext i; ext x
    exact hagree (spec.program.observation i) (spec.support_covers i) x
  unfold BehTypeSpec.Holds
  rw [henv]
  rfl

/-- **Main Composition Theorem (`infinite_transfer_game_adequacy`)**:
    Given ANY (possibly infinite) LTS `spec.source`, a finite abstraction `model : FiniteModel Q Act Obs`,
    a bounded morphism `proj : S → Q`, and observation agreement ONLY on `spec.support`:
    1. `spec.Holds s` (the infinite-state behavioural type judgment)
    2. `↔ spec.program.Denotes model (proj s)`
    3. `↔ ∃ strat, strat.ParityWinning (spec.program.game model) (spec.program.initial (proj s))`
    4. `↔ ∃ strat m, m.Valid (spec.program.game model) strat (spec.program.initial (proj s))`
    5. `↔ ∃ G : RegularProofGraph (spec.program.game model) (spec.program.initial (proj s)), G.GloballyValid`.
    Both directions are exact! -/
theorem infinite_transfer_game_adequacy
    (spec : BehTypeSpec S Act Obs)
    (model : FiniteModel Q Act Obs)
    (proj : S → Q)
    (hbm : IsBoundedMorphism spec.source model.system.toLTS proj)
    (hobs : ObsAgreesOn proj spec.interp model spec.support)
    (s : S) :
    (spec.Holds s ↔ spec.program.Denotes model (proj s)) ∧
    (spec.Holds s ↔ ∃ strat : Strategy (Position Q Act Obs spec.program),
      strat.ParityWinning (spec.program.game model) (spec.program.initial (proj s))) ∧
    (spec.Holds s ↔ ∃ (strat : Strategy (Position Q Act Obs spec.program))
      (m : ProgressMeasure (spec.program.game model)),
      m.Valid (spec.program.game model) strat (spec.program.initial (proj s))) ∧
    (spec.Holds s ↔ ∃ G : RegularProofGraph (spec.program.game model) (spec.program.initial (proj s)),
      G.GloballyValid) := by
  have hpull : pullbackEnv proj (spec.program.semanticEnv model) = spec.env := by
    funext i; ext x
    exact (hobs (spec.program.observation i) (spec.support_covers i) x).symm
  have hden : spec.Holds s ↔ spec.program.Denotes model (proj s) := by
    have htr := satisfies_iff_of_boundedMorphism hbm spec.program.formula spec.program.positive
      (spec.program.semanticEnv model) s
    rw [hpull] at htr
    exact htr
  refine ⟨hden,
    hden.trans (parityWinning_iff_denotes spec.program model (proj s)).symm,
    hden.trans (exists_progressMeasure_iff_denotes spec.program model (proj s)).symm,
    hden.trans (RegularProofGraph.exists_regularProofGraph_iff_denotes spec.program model (proj s)).symm⟩

/-- **Executable Finite-Decision Corollary**:
    When `Act` and `Obs` are decidable/finite as needed by `FiniteMuCalculus.evaluate`,
    checking the finite quotient decides the infinite-state behavioural type judgment! -/
theorem infinite_transfer_decidable_eval [DecidableEq Act] [DecidableEq Obs]
    (spec : BehTypeSpec S Act Obs)
    (model : FiniteModel Q Act Obs)
    (proj : S → Q)
    (hbm : IsBoundedMorphism spec.source model.system.toLTS proj)
    (hobs : ObsAgreesOn proj spec.interp model spec.support)
    (s : S) :
    proj s ∈ Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus.evaluate
        (finiteMuModel model) spec.program.formula (finiteMuEnv spec.program model) ↔
      spec.Holds s := by
  have h1 := decideDenotes_iff_exists_parityWinning spec.program model (proj s)
  have h2 := (infinite_transfer_game_adequacy spec model proj hbm hobs s).2.1
  exact h1.trans h2.symm

end TransferGameComposition

/-! ## Section 3: Higher-Order Function-Valued Observers & Quotient Descent -/

section HigherOrderObservers

/-- A function-valued (higher-order) observer parameterized by a demand `Demand`. -/
abbrev HOObserver (Demand : Type*) (S : Type u) := Demand → S → Bool

/-- **Exact Descent Characterization for Higher-Order Observers**:
    At a given demand `d`, `obs d : S → Bool` factors through `proj : S → Q`
    if and only if `proj` identifies no pair of states distinguished by `obs d`. -/
theorem ho_observer_descends_iff {Demand : Type*} {S : Type u} {Q : Type*}
    (proj : S → Q) (obs : HOObserver Demand S) (d : Demand) :
    (∃ qObs : Q → Bool, ∀ s : S, obs d s = qObs (proj s)) ↔
      (∀ s₁ s₂ : S, proj s₁ = proj s₂ → obs d s₁ = obs d s₂) := by
  constructor
  · rintro ⟨qObs, hq⟩ s₁ s₂ heq
    rw [hq s₁, hq s₂, heq]
  · intro hresp
    classical
    refine ⟨fun q => if h : ∃ s, proj s = q then obs d (Classical.choose h) else false, fun s => ?_⟩
    have hex : ∃ s', proj s' = proj s := ⟨s, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hresp s (Classical.choose hex) (Classical.choose_spec hex).symm

/-- **Concrete Higher-Order Two-Demand Example + Counterexample on `blockedGateMachine`**:
    The function-valued observer `gateDemandObs : Bool → BTree → Bool` evaluates:
    - at demand `false`: `obsThree` (`three`),
    - at demand `true`:  `obsPlus` (`three ∪ {resetQuery}`).
    Through the 8-state quotient `obsWord obsThree`:
    1. At demand `false`, `gateDemandObs false` **descends** cleanly (licensing full μ-calculus transfer);
    2. At demand `true`, `gateDemandObs true` **fails descent**, witnessed explicitly by the pair
       `(resetQuery, reset1 m2MissNext)` (same 8-state quotient `[F,F,F]`, opposite observer values!). -/
def gateDemandObs : HOObserver Bool BTree
  | false => obsThree
  | true => obsPlus

theorem ho_observer_two_demands_separation :
    let proj : BTree → { w // w ∈ wordsThree } := fun t => ⟨obsWord obsThree t, obsWord_three_mem t⟩
    (∃ qObs : { w // w ∈ wordsThree } → Bool, ∀ t : BTree, gateDemandObs false t = qObs (proj t)) ∧
    (¬ ∃ qObs : { w // w ∈ wordsThree } → Bool, ∀ t : BTree, gateDemandObs true t = qObs (proj t)) ∧
    (proj resetQuery = proj (reset1 m2MissNext) ∧
      gateDemandObs true resetQuery = true ∧
      gateDemandObs true (reset1 m2MissNext) = false) := by
  intro proj
  have hdesc : ∀ t : BTree, gateDemandObs false t = wordHeadTrue (proj t).val := fun t =>
    (wordHeadTrue_obsWord obsThree t).symm
  have hproj_res : obsWord obsThree resetQuery = [false, false, false] := by
    unfold resetQuery
    have hstep1 : blockedGateMachine.Step (reset1 openingTree) (box1 blockingTree openingTree) :=
      gateComposite1_step_reset openingTree
    have hstep2 : blockedGateMachine.Step (box1 blockingTree openingTree) (box1 (bNum 2) openingTree) :=
      gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inr ⟨rfl, rfl⟩)) openingTree
    have hst : ∀ y, ¬ blockedGateMachine.Step (box1 (bNum 2) openingTree) y :=
      blockedGate_stuck_box1_b2 openingTree
    rw [obsWord_step obsThree hstep1, obsWord_step obsThree hstep2, obsWord_stuck obsThree hst]
    have h1 : obsThree (reset1 openingTree) = false := by decide +kernel
    have h2 : obsThree (box1 blockingTree openingTree) = false := by decide +kernel
    have h3 : obsThree (box1 (bNum 2) openingTree) = false := by decide +kernel
    rw [h1, h2, h3]
  have hproj_miss : obsWord obsThree (reset1 m2MissNext) = [false, false, false] := by
    have hstep1 : blockedGateMachine.Step (reset1 m2MissNext) (box1 blockingTree m2MissNext) :=
      gateComposite1_step_reset m2MissNext
    have hstep2 : blockedGateMachine.Step (box1 blockingTree m2MissNext) (box1 (bNum 2) m2MissNext) :=
      gateComposite1_step_gate (twoTreeGate_step_iff.mpr (Or.inr ⟨rfl, rfl⟩)) m2MissNext
    have hst : ∀ y, ¬ blockedGateMachine.Step (box1 (bNum 2) m2MissNext) y :=
      blockedGate_stuck_box1_b2 m2MissNext
    rw [obsWord_step obsThree hstep1, obsWord_step obsThree hstep2, obsWord_stuck obsThree hst]
    have h1 : obsThree (reset1 m2MissNext) = false := by decide +kernel
    have h2 : obsThree (box1 blockingTree m2MissNext) = false := by decide +kernel
    have h3 : obsThree (box1 (bNum 2) m2MissNext) = false := by decide +kernel
    rw [h1, h2, h3]
  have heq : proj resetQuery = proj (reset1 m2MissNext) :=
    Subtype.ext (hproj_res.trans hproj_miss.symm)
  have ht1 : gateDemandObs true resetQuery = true := by simp [gateDemandObs, obsPlus]
  have ht2 : gateDemandObs true (reset1 m2MissNext) = false := by
    have hne : reset1 m2MissNext ≠ resetQuery := by
      intro h; simp only [resetQuery, reset1, BTree.pair.injEq] at h
      exact m2MissNext_ne_opening h.2
    have h3f : obsThree (reset1 m2MissNext) = false := by decide +kernel
    simp [gateDemandObs, obsPlus, h3f, hne]
  refine ⟨⟨fun q => wordHeadTrue q.val, hdesc⟩, ?_, heq, ht1, ht2⟩
  rintro ⟨qObs, hq⟩
  have hcontra := (hq resetQuery).trans ((congrArg qObs heq).trans (hq (reset1 m2MissNext)).symm)
  rw [ht1, ht2] at hcontra
  exact Bool.noConfusion hcontra

end HigherOrderObservers

/-! ## Section 4: Generic Refinement, Coarsening & Revision Reuse Laws -/

section RefinementAndRevision

variable {S : Type u} {Q₁ Q₂ : Type*} {Act : Type*} {Obs : Type*}
variable [Fintype Q₁] [Fintype Q₂]

/-- **Upward Refinement Reuse Law**:
    If `proj₂ : S → Q₂` refines `proj₁ : S → Q₁` along a factor map `π : Q₂ → Q₁`
    (`∀ s, π (proj₂ s) = proj₁ s`), where `proj₁` and `proj₂` are bounded morphisms and
    `model₂.holds q o = model₁.holds (π q) o` on `spec.support`, then EVERY judgment verified
    over the coarser abstraction `model₁` transports directly to `model₂` without re-solving! -/
theorem refinement_reuse_law
    (spec : BehTypeSpec S Act Obs)
    (model₁ : FiniteModel Q₁ Act Obs) (model₂ : FiniteModel Q₂ Act Obs)
    (proj₁ : S → Q₁) (proj₂ : S → Q₂) (π : Q₂ → Q₁)
    (hcomm : ∀ s : S, π (proj₂ s) = proj₁ s)
    (hbm₁ : IsBoundedMorphism spec.source model₁.system.toLTS proj₁)
    (hbm₂ : IsBoundedMorphism spec.source model₂.system.toLTS proj₂)
    (hobs₁ : ObsAgreesOn proj₁ spec.interp model₁ spec.support)
    (hcompat : ∀ o ∈ spec.support, ∀ q : Q₂, model₂.holds q o = model₁.holds (π q) o)
    (s : S) :
    spec.program.Denotes model₁ (proj₁ s) ↔ spec.program.Denotes model₂ (proj₂ s) := by
  have hobs₂ : ObsAgreesOn proj₂ spec.interp model₂ spec.support := by
    intro o ho x
    rw [hcompat o ho (proj₂ x), hcomm x]
    exact hobs₁ o ho x
  have hpull₁ : pullbackEnv proj₁ (spec.program.semanticEnv model₁) = spec.env := by
    funext i; ext x; exact (hobs₁ _ (spec.support_covers i) x).symm
  have hpull₂ : pullbackEnv proj₂ (spec.program.semanticEnv model₂) = spec.env := by
    funext i; ext x; exact (hobs₂ _ (spec.support_covers i) x).symm
  have h1 := satisfies_iff_of_boundedMorphism hbm₁ spec.program.formula spec.program.positive
    (spec.program.semanticEnv model₁) s
  have h2 := satisfies_iff_of_boundedMorphism hbm₂ spec.program.formula spec.program.positive
    (spec.program.semanticEnv model₂) s
  rw [hpull₁] at h1; rw [hpull₂] at h2
  exact h1.symm.trans h2

omit [Fintype Q₁] in
/-- **Downward Coarsening Dichotomy (Reuse or Distinguishing Pair)**:
    Given a bounded morphism coarsening `π : Q₂ → Q₁`, an observation `o` on `model₂` either
    descends to `model₁` (licensing coarsening reuse) OR there is an explicit distinguishing
    pair `(q, q')` collapsed by `π` (`π q = π q'`) with `model₂.holds q o ≠ model₂.holds q' o`! -/
theorem coarsening_descent_or_witness
    (model₂ : FiniteModel Q₂ Act Obs) (π : Q₂ → Q₁) (o : Obs) :
    (∃ h₁ : Q₁ → Bool, ∀ q : Q₂, model₂.holds q o = h₁ (π q)) ∨
    (∃ q q' : Q₂, π q = π q' ∧ model₂.holds q o ≠ model₂.holds q' o) := by
  by_cases h : ∀ q q' : Q₂, π q = π q' → model₂.holds q o = model₂.holds q' o
  · left
    exact (ho_observer_descends_iff π (fun _ q => model₂.holds q o) ()).mpr h
  · right
    push Not at h
    exact h

/-- **System Revision Reuse Law**:
    If a revised transition system `source'` still admits the SAME bounded morphism `proj : S → Q`
    onto `model` and `interp'` agrees with `interp` on `spec.support`, then the exact same
    finite proof graph over `model` remains valid for `(source', interp')`! -/
theorem revision_reuse_law [DecidableEq Q₁]
    (spec : BehTypeSpec S Act Obs) (source' : LTS S Act) (interp' : Obs → S → Prop)
    (model : FiniteModel Q₁ Act Obs) (proj : S → Q₁)
    (hbm : IsBoundedMorphism spec.source model.system.toLTS proj)
    (hbm' : IsBoundedMorphism source' model.system.toLTS proj)
    (hobs : ObsAgreesOn proj spec.interp model spec.support)
    (hobs_eq : ∀ o ∈ spec.support, ∀ s : S, interp' o s ↔ spec.interp o s)
    (s : S) :
    let spec' : BehTypeSpec S Act Obs := { spec with source := source', interp := interp' }
    spec'.Holds s ↔ spec.Holds s := by
  have hobs' : ObsAgreesOn proj interp' model spec.support := fun o ho x =>
    (hobs_eq o ho x).trans (hobs o ho x)
  have h1 := (infinite_transfer_game_adequacy spec model proj hbm hobs s).1
  have h2 := (infinite_transfer_game_adequacy { spec with source := source', interp := interp' }
    model proj hbm' hobs' s).1
  exact h2.trans h1.symm

end RefinementAndRevision

/-! ## Section 5: Answering a Nontrivial `μ`-Question on `countdownSystem` Despite No Finite Quotient -/

section CountdownWithoutQuotient

/-- Universal eventual deadlock: `μX. (□⊥ ∨ (◇⊤ ∧ □X))`.
    Holds at a state iff every execution path reaches a deadlocked state in finitely many steps. -/
def eventualDeadlockFormula : Formula Unit 0 :=
  .mu (.disj (.box () .ff) (.conj (.diamond () .tt) (.box () (.var 0))))

theorem eventualDeadlockFormula_positive :
    fixedPointsPositive eventualDeadlockFormula = true := rfl

/-- **Answering a Nontrivial `μ`-Question Without a Finite Quotient**:
    Even though `countdown_no_finite_boundedMorphism` proves `countdownSystem` admits NO finite
    bounded morphism onto ANY finite LTS, EVERY binary tree `t : BTree` satisfies universal
    eventual deadlock `μX.(□⊥ ∨ (◇⊤ ∧ □X))`, proved directly by structural well-founded ranking! -/
theorem countdown_eventual_deadlock (t : BTree) :
    satisfies (ruleLTS countdownSystem) Env.empty eventualDeadlockFormula t := by
  induction t with
  | leaf =>
      intro X hX
      apply hX .leaf
      left
      intro y hy
      have := (countdown_step_iff .leaf y).mp hy
      cases this
  | pair a b _ ihb =>
      cases a with
      | leaf =>
          intro X hX
          have hbX : b ∈ X := ihb X hX
          apply hX (.pair .leaf b)
          right
          refine ⟨⟨b, (countdown_step_iff _ _).mpr rfl, trivial⟩, ?_⟩
          intro y hy
          have hyb := (countdown_step_iff _ _).mp hy
          cases hyb
          exact hbX
      | pair a1 a2 =>
          intro X hX
          apply hX (.pair (.pair a1 a2) b)
          left
          intro y hy
          have := (countdown_step_iff _ _).mp hy
          cases this

/-- Combined contrast theorem: no finite quotient exists for `countdownSystem`, yet universal
    eventual deadlock holds for every `t : BTree`. -/
theorem countdown_no_quotient_yet_mu_answered :
    (∀ (Q : Type) [Fintype Q] (target : LTS Q Unit) (f : BTree → Q),
      ¬ IsBoundedMorphism (ruleLTS countdownSystem) target f) ∧
    (∀ t : BTree, satisfies (ruleLTS countdownSystem) Env.empty eventualDeadlockFormula t) :=
  ⟨fun Q _ target f => countdown_no_finite_boundedMorphism Q target f, countdown_eventual_deadlock⟩

end CountdownWithoutQuotient

/-! ## Section 6: Infinite Recurrent System with `ν` and Alternating `νZ. μY` Certified via Finite Proof Graph -/

section InfiniteRecurrentAlternation

/-- **Infinite-state strictly increasing recurrent LTS on `ℕ`**:
    Every transition strictly increases the natural number (`n < m`), so `infFairLTS` has
    NO finite cycles in `ℕ` — yet its transitions modulo 3 mirror `fairBranchLTS`:
    - `n % 3 = 0`: branches nondeterministically to `n + 1` (`% 3 = 1`) and `n + 2` (`% 3 = 2`);
    - `n % 3 = 1`: steps to `n + 2` (`% 3 = 0`);
    - `n % 3 = 2`: steps to `n + 2` (`% 3 = 1`). -/
def infFairLTS : LTS ℕ Unit where
  trans n _ m :=
    (n % 3 = 0 ∧ (m = n + 1 ∨ m = n + 2)) ∨
    (n % 3 = 1 ∧ m = n + 2) ∨
    (n % 3 = 2 ∧ m = n + 2)

/-- Unfair extension: adds a staying-mod-2 step `n → n + 3` when `n % 3 = 2`, allowing an
    infinite strictly-increasing adversarial run `0 → 2 → 5 → 8 → ...` that never visits `% 3 = 1`! -/
def infUnfairLTS : LTS ℕ Unit where
  trans n _ m := infFairLTS.trans n () m ∨ (n % 3 = 2 ∧ m = n + 3)

/-- Every step in `infFairLTS` strictly increases `n`, so `infFairLTS` has no finite cycles. -/
theorem infFairLTS_strictly_increasing {n m : ℕ} (h : infFairLTS.trans n () m) : n < m := by
  rcases h with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- Projection `n ↦ n % 3` into `Fin 3`. -/
def mod3Proj (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩

/-- Observation predicate on `ℕ`: `.success` holds iff `n % 3 = 1`. -/
def mod3Obs : ObsLabel → ℕ → Prop
  | .success, n => n % 3 = 1
  | .failure, _ => False

theorem mod3Proj_fair_isBoundedMorphism :
    IsBoundedMorphism infFairLTS fairBranchLTS.toFiniteModel.system.toLTS mod3Proj := by
  constructor
  · intro n _ m h
    simp only [FiniteLTS.toLTS, ObservedLTS.toFiniteModel, fairBranchLTS, mod3Proj]
    rcases h with ⟨h0, rfl | rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · have : (n + 1) % 3 = 1 := by omega
      simp [h0, this]
    · have : (n + 2) % 3 = 2 := by omega
      simp [h0, this]
    · have : (n + 2) % 3 = 0 := by omega
      simp [h1, this]
    · have : (n + 2) % 3 = 1 := by omega
      simp [h2, this]
  · intro n _ q hq
    simp only [FiniteLTS.toLTS, ObservedLTS.toFiniteModel, fairBranchLTS, mod3Proj] at hq
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    fin_cases q
    · -- `q = 0`: only possible when `n % 3 = 1`
      have h1 : n % 3 = 1 := by
        rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h <;>
          simp [h] at hq ⊢
      refine ⟨n + 2, Or.inr (Or.inl ⟨h1, rfl⟩), Fin.ext (by simp [mod3Proj]; omega)⟩
    · -- `q = 1`: possible when `n % 3 = 0` or `n % 3 = 2`
      rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
      · exact ⟨n + 1, Or.inl ⟨h, Or.inl rfl⟩, Fin.ext (by simp [mod3Proj]; omega)⟩
      · simp [h] at hq
      · exact ⟨n + 2, Or.inr (Or.inr ⟨h, rfl⟩), Fin.ext (by simp [mod3Proj]; omega)⟩
    · -- `q = 2`: only possible when `n % 3 = 0`
      have h0 : n % 3 = 0 := by
        rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h <;>
          simp [h] at hq ⊢
      exact ⟨n + 2, Or.inl ⟨h0, Or.inr rfl⟩, Fin.ext (by simp [mod3Proj]; omega)⟩

theorem mod3Proj_unfair_isBoundedMorphism :
    IsBoundedMorphism infUnfairLTS unfairBranchLTS.toFiniteModel.system.toLTS mod3Proj := by
  constructor
  · intro n _ m h
    rcases h with hf | ⟨h2, rfl⟩
    · have hfair := mod3Proj_fair_isBoundedMorphism.forth n () m hf
      simp only [FiniteLTS.toLTS, ObservedLTS.toFiniteModel, unfairBranchLTS] at hfair ⊢
      simp [hfair]
    · simp only [FiniteLTS.toLTS, ObservedLTS.toFiniteModel, unfairBranchLTS, mod3Proj]
      have : (n + 3) % 3 = 2 := by omega
      simp [h2, this]
  · intro n _ q hq
    simp only [FiniteLTS.toLTS, ObservedLTS.toFiniteModel, unfairBranchLTS, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, mod3Proj] at hq
    rcases hq with hfair | ⟨h2, hq2⟩
    · obtain ⟨m, hm, hqm⟩ := mod3Proj_fair_isBoundedMorphism.back n () q hfair
      exact ⟨m, Or.inl hm, hqm⟩
    · exact ⟨n + 3, Or.inr ⟨h2, rfl⟩, Fin.ext (by simp [mod3Proj]; omega)⟩

theorem mod3Obs_agrees_fair :
    ObsAgreesOn mod3Proj mod3Obs fairBranchLTS.toFiniteModel Set.univ := by
  intro o _ n
  cases o <;> simp [mod3Obs, ObservedLTS.toFiniteModel, fairBranchLTS, mod3Proj]

theorem mod3Obs_agrees_unfair :
    ObsAgreesOn mod3Proj mod3Obs unfairBranchLTS.toFiniteModel Set.univ := by
  intro o _ n
  cases o <;> simp [mod3Obs, ObservedLTS.toFiniteModel, unfairBranchLTS, fairBranchLTS, mod3Proj]

/-- **Infinite-State `ν` Productivity + Alternating Universal Büchi (`νZ. μY`) Certification**:
    On the infinite strictly-increasing system `infFairLTS`:
    1. Every `n : ℕ` satisfies `νX. ◇X` (infinite productivity);
    2. Every `n : ℕ` satisfies alternating universal Büchi `νZ. μY` (visiting `n % 3 = 1`
       infinitely often along EVERY infinite path across all universal opponent branches);
    3. Both are certified via a 3-state globally valid finite `RegularProofGraph` using
       `infinite_transfer_game_adequacy`;
    4. On `infUnfairLTS`, state `0` (and every `3k`) fails universal Büchi while still satisfying
       existential Büchi! -/
theorem infFair_and_infUnfair_alternating_certified :
    let fairSpec : BehTypeSpec ℕ Unit ObsLabel :=
      ⟨infFairLTS, mod3Obs, Set.univ, .exactBoundedMorphism, univBuchiProg, fun _ => trivial⟩
    let fairProdSpec : BehTypeSpec ℕ Unit ObsLabel :=
      ⟨infFairLTS, mod3Obs, Set.univ, .exactBoundedMorphism, foreverStepProg, fun _ => trivial⟩
    let unfairUnivSpec : BehTypeSpec ℕ Unit ObsLabel :=
      ⟨infUnfairLTS, mod3Obs, Set.univ, .exactBoundedMorphism, univBuchiProg, fun _ => trivial⟩
    let unfairExSpec : BehTypeSpec ℕ Unit ObsLabel :=
      ⟨infUnfairLTS, mod3Obs, Set.univ, .exactBoundedMorphism, buchiSuccessProg, fun _ => trivial⟩
    (∀ n : ℕ, fairProdSpec.Holds n) ∧
    (∀ n : ℕ, fairSpec.Holds n) ∧
    (∀ n : ℕ, ∃ G : RegularProofGraph (univBuchiProg.game fairBranchLTS.toFiniteModel)
      (univBuchiProg.initial (mod3Proj n)), G.GloballyValid) ∧
    (¬ unfairUnivSpec.Holds 0 ∧ unfairExSpec.Holds 0) := by
  intro fairSpec fairProdSpec unfairUnivSpec unfairExSpec
  obtain ⟨hfair_all, _, hunfair_nu, hunfair_ex⟩ := control5_univ_buchi_alternation_all_opponent_moves
  have hprod : ∀ n : ℕ, fairProdSpec.Holds n := fun n => by
    have hden : foreverStepProg.Denotes fairBranchLTS.toFiniteModel (mod3Proj n) := by
      refine ⟨Set.univ, trivial, fun q _ => ?_⟩
      fin_cases q
      · exact ⟨1, rfl, trivial⟩
      · exact ⟨0, rfl, trivial⟩
      · exact ⟨1, rfl, trivial⟩
    exact (infinite_transfer_game_adequacy fairProdSpec fairBranchLTS.toFiniteModel
      mod3Proj mod3Proj_fair_isBoundedMorphism mod3Obs_agrees_fair n).1.mpr hden
  have hfair : ∀ n : ℕ, fairSpec.Holds n := fun n =>
    (infinite_transfer_game_adequacy fairSpec fairBranchLTS.toFiniteModel
      mod3Proj mod3Proj_fair_isBoundedMorphism mod3Obs_agrees_fair n).1.mpr (hfair_all (mod3Proj n))
  have hgraph : ∀ n : ℕ, ∃ G : RegularProofGraph (univBuchiProg.game fairBranchLTS.toFiniteModel)
      (univBuchiProg.initial (mod3Proj n)), G.GloballyValid := fun n =>
    (infinite_transfer_game_adequacy fairSpec fairBranchLTS.toFiniteModel
      mod3Proj mod3Proj_fair_isBoundedMorphism mod3Obs_agrees_fair n).2.2.2.mp (hfair n)
  have hnu0 : ¬ unfairUnivSpec.Holds 0 := fun h =>
    hunfair_nu ((infinite_transfer_game_adequacy unfairUnivSpec unfairBranchLTS.toFiniteModel
      mod3Proj mod3Proj_unfair_isBoundedMorphism mod3Obs_agrees_unfair 0).1.mp h)
  have hex0 : unfairExSpec.Holds 0 :=
    (infinite_transfer_game_adequacy unfairExSpec unfairBranchLTS.toFiniteModel
      mod3Proj mod3Proj_unfair_isBoundedMorphism mod3Obs_agrees_unfair 0).1.mpr hunfair_ex
  exact ⟨hprod, hfair, hgraph, hnu0, hex0⟩

end InfiniteRecurrentAlternation

end Mettapedia.Logic.SaturatedModels.CyclicReadout.DynamicBehaviour
