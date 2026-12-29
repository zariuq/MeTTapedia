module

public import Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
public import Mettapedia.Logic.SaturatedModels.CyclicReadout.DynamicBehaviour
public import Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy

/-!
# Parametric Growing Families, Unbounded-Growth Invariants, and Limit Refutation

This module formalizes the exact mathematical boundary between stage-local truth, truth across
every stage of an unboundedly growing family, and truth at the filtered colimit/limit:

1. **Parametric growing family & filtered limit (`GrowingFamily`, `limitLTS`)**:
   An `ℕ`-indexed monotone chain of transition systems `stage k` with stage-indexed
   observations `obs k`, and its filtered colimit `limitLTS` where `s -a→ t` holds iff
   `∃ k, (stage k).trans s a t`.
2. **Sufficient finite behavioural invariant theorem (`finite_invariant_licenses_all_stages_and_limit`)**:
   If a finite abstraction `model : FiniteModel Q Act Obs` and projection `proj : S → Q`
   satisfy:
   - Stage-0 bounded morphism + observation agreement on the formula's support `supp`,
   - **Successor coverage across growth**: every new transition at stage `k + 1` projects to
     an edge already present in `model`,
   - **Observation stability on `supp`**: `obs k o s ↔ obs 0 o s` for `o ∈ supp`,
   then `proj` is an exact bounded morphism at **every** finite stage `k` AND at `limitLTS`,
   so a single globally valid finite `RegularProofGraph` over `model` certifies BOTH `μ` and `ν`
   (including alternating `νZ.μY`) across all stages and at the limit!
3. **Explicit refutation of naive limit transfer (`increasing_terminating_chain_infinite_limit`)**:
   On the monotone chain `growingChain k` (`n → n + 1` for `n < k`), EVERY finite stage `k`
   terminates universally (`μX.(□⊥ ∨ (◇⊤ ∧ □X))` holds and `νX.◇X` fails at `0`), yet the
   filtered limit `limitLTS growingChain` is the infinite ray (`μX.(□⊥ ∨ (◇⊤ ∧ □X))` FAILS and
   `νX.◇X` HOLDS at `0`), explicitly refuting inference from bounded/finite-stage checks to the limit!
   We prove the exact diagnosis: successor coverage fails at state `k` on stage `k → k + 1`.
4. **Formula-dependent selective reuse on a single growth edit (`formula_dependent_reuse_on_growth`)**:
   Models the `Garden` / `FlatGrowth` phenomenon where one edit `stage₀ → stage₁` (adding a new
   branch `bud → flower` beside `bud → bud`) preserves existential `◇bud` and tautological `□⊤`,
   while falsifying universal `□(¬flower)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.CyclicReadout.IndGrowthBoundary

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.Logic.ModalMuCalculus.EvaluationGame
open Mettapedia.Logic.ModalQuantaleSemantics.Boolean
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.MuCalculusBoundary
open Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
open Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy
open Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy.GameControls
open Mettapedia.Logic.SaturatedModels.CyclicReadout.DynamicBehaviour

universe u v w

/-! ## Section 1: Parametric Growing Families & Filtered Limit LTS -/

/-- A monotone `ℕ`-indexed growing family of labelled transition systems and observations
    over a shared carrier `S`. -/
structure GrowingFamily (S : Type u) (Act : Type v) (Obs : Type w) where
  stage : ℕ → LTS S Act
  obs : ℕ → Obs → S → Prop
  mono : ∀ k s a t, (stage k).trans s a t → (stage (k + 1)).trans s a t

theorem GrowingFamily.mono_le {S : Type u} {Act : Type v} {Obs : Type w}
    (F : GrowingFamily S Act Obs) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {s t : S} {a : Act}
    (h : (F.stage k₁).trans s a t) : (F.stage k₂).trans s a t := by
  induction hle with
  | refl => exact h
  | step _ ih => exact F.mono _ s a t ih

/-- Filtered colimit / limit LTS of a growing family: a step exists in the limit iff it
    appears at some finite stage `k`. -/
def GrowingFamily.limitLTS {S : Type u} {Act : Type v} {Obs : Type w}
    (F : GrowingFamily S Act Obs) : LTS S Act where
  trans s a t := ∃ k : ℕ, (F.stage k).trans s a t

/-! ## Section 2: Sufficient Finite Behavioural Invariant Across All Stages and Limit -/

/-- **Explicit Sufficient Invariant Hypotheses**:
    1. `stage0_bm`: `proj` is a bounded morphism at stage `0`;
    2. `stage0_obs`: observations agree with `model` on `supp` at stage `0`;
    3. `successor_coverage`: every transition at any stage `k` projects to an edge already in `model`;
    4. `obs_stable`: observations on `supp` are invariant across all stages `k`. -/
structure FiniteGrowthInvariant {S : Type u} {Q : Type*} {Act : Type*} {Obs : Type*}
    [Fintype Q] (F : GrowingFamily S Act Obs) (model : FiniteModel Q Act Obs)
    (proj : S → Q) (supp : Set Obs) : Prop where
  stage0_bm : IsBoundedMorphism (F.stage 0) model.system.toLTS proj
  stage0_obs : ObsAgreesOn proj (F.obs 0) model supp
  successor_coverage : ∀ k s a s', (F.stage k).trans s a s' →
    model.system.toLTS.trans (proj s) a (proj s')
  obs_stable : ∀ k, ∀ o ∈ supp, ∀ s : S, F.obs k o s ↔ F.obs 0 o s

/-- Under `FiniteGrowthInvariant`, `proj` is a bounded morphism at EVERY finite stage `k`
    AND at the filtered limit `F.limitLTS`! -/
theorem FiniteGrowthInvariant.bm_all_stages_and_limit
    {S : Type u} {Q : Type*} {Act : Type*} {Obs : Type*} [Fintype Q]
    {F : GrowingFamily S Act Obs} {model : FiniteModel Q Act Obs}
    {proj : S → Q} {supp : Set Obs}
    (inv : FiniteGrowthInvariant F model proj supp) :
    (∀ k : ℕ, IsBoundedMorphism (F.stage k) model.system.toLTS proj) ∧
    IsBoundedMorphism F.limitLTS model.system.toLTS proj := by
  constructor
  · intro k
    refine ⟨fun s a s' h => inv.successor_coverage k s a s' h, fun s a q' hq => ?_⟩
    obtain ⟨s', hs0, hproj⟩ := inv.stage0_bm.back s a q' hq
    exact ⟨s', F.mono_le (Nat.zero_le k) hs0, hproj⟩
  · refine ⟨fun s a s' ⟨k, hk⟩ => inv.successor_coverage k s a s' hk, fun s a q' hq => ?_⟩
    obtain ⟨s', hs0, hproj⟩ := inv.stage0_bm.back s a q' hq
    exact ⟨s', ⟨0, hs0⟩, hproj⟩

/-- **Headline Theorem 1 (Finite Behavioural Invariant Licenses `μ`/`ν` Across All Stages & Limit)**:
    Given `FiniteGrowthInvariant F model proj supp` and ANY `program : Program Act Obs` whose
    observations lie in `supp`, a single globally valid finite `RegularProofGraph` over `model`
    at `proj s` is NECESSARY AND SUFFICIENT for `program` to hold at `s` in EVERY finite stage `k`
    AND in the filtered limit `F.limitLTS`! -/
theorem finite_invariant_licenses_all_stages_and_limit
    {S : Type u} {Q : Type*} {Act : Type*} {Obs : Type*} [Fintype Q] [DecidableEq Q]
    (F : GrowingFamily S Act Obs) (model : FiniteModel Q Act Obs)
    (proj : S → Q) (supp : Set Obs)
    (inv : FiniteGrowthInvariant F model proj supp)
    (program : Program Act Obs)
    (hsupp : ∀ i, program.observation i ∈ supp)
    (s : S) :
    let stageSpec (k : ℕ) : BehTypeSpec S Act Obs :=
      ⟨F.stage k, F.obs k, supp, .exactBoundedMorphism, program, hsupp⟩
    let limitSpec : BehTypeSpec S Act Obs :=
      ⟨F.limitLTS, F.obs 0, supp, .exactBoundedMorphism, program, hsupp⟩
    (∀ k : ℕ, (stageSpec k).Holds s ↔
      ∃ G : RegularProofGraph (program.game model) (program.initial (proj s)), G.GloballyValid) ∧
    (limitSpec.Holds s ↔
      ∃ G : RegularProofGraph (program.game model) (program.initial (proj s)), G.GloballyValid) := by
  intro stageSpec limitSpec
  obtain ⟨hbm_all, hbm_lim⟩ := inv.bm_all_stages_and_limit
  constructor
  · intro k
    have hobs_k : ObsAgreesOn proj (F.obs k) model supp := fun o ho x =>
      (inv.obs_stable k o ho x).trans (inv.stage0_obs o ho x)
    exact (infinite_transfer_game_adequacy (stageSpec k) model proj (hbm_all k) hobs_k s).2.2.2
  · exact (infinite_transfer_game_adequacy limitSpec model proj hbm_lim inv.stage0_obs s).2.2.2

/-- Concrete infinite growing family satisfying `FiniteGrowthInvariant`:
    At stage `k`, `infFairLTS` gains additional redundant forward jumps `n → n + 3*j + 1` (for `j ≤ k`,
    preserving `n % 3` transitions cleanly) while keeping the exact 3-state `fairBranchLTS` quotient! -/
def growingFairFamily : GrowingFamily ℕ Unit ObsLabel where
  stage k :=
    { trans := fun n _ m =>
        infFairLTS.trans n () m ∨
        (n % 3 = 0 ∧ ∃ j ≤ k, m = n + 3 * j + 1) }
  obs _ := mod3Obs
  mono k n _ m h := by
    rcases h with hf | ⟨h0, j, hj, rfl⟩
    · exact Or.inl hf
    · exact Or.inr ⟨h0, j, Nat.le_succ_of_le hj, rfl⟩

theorem growingFairFamily_invariant :
    FiniteGrowthInvariant growingFairFamily fairBranchLTS.toFiniteModel mod3Proj Set.univ where
  stage0_bm := by
    constructor
    · intro n _ m h
      rcases h with hf | ⟨h0, j, hj, rfl⟩
      · exact mod3Proj_fair_isBoundedMorphism.forth n () m hf
      · simp only [FiniteLTS.toLTS, ObservedLTS.toFiniteModel, fairBranchLTS, mod3Proj]
        have : (n + 3 * j + 1) % 3 = 1 := by omega
        simp [h0, this]
    · intro n _ q hq
      obtain ⟨m, hm, hqm⟩ := mod3Proj_fair_isBoundedMorphism.back n () q hq
      exact ⟨m, Or.inl hm, hqm⟩
  stage0_obs := mod3Obs_agrees_fair
  successor_coverage k n _ m h := by
    rcases h with hf | ⟨h0, j, _, rfl⟩
    · exact mod3Proj_fair_isBoundedMorphism.forth n () m hf
    · simp only [FiniteLTS.toLTS, ObservedLTS.toFiniteModel, fairBranchLTS, mod3Proj]
      have : (n + 3 * j + 1) % 3 = 1 := by omega
      simp [h0, this]
  obs_stable _ _ _ _ := Iff.rfl

/-- Every finite stage AND the filtered limit of `growingFairFamily` satisfies universal
    alternating Büchi `νZ.μY` at every `n : ℕ`, certified by one 3-state proof graph! -/
theorem growingFairFamily_univ_buchi_all_stages_and_limit (n : ℕ) :
    (∀ k : ℕ, (⟨growingFairFamily.stage k, growingFairFamily.obs k, Set.univ,
      .exactBoundedMorphism, univBuchiProg, fun _ => trivial⟩ : BehTypeSpec ℕ Unit ObsLabel).Holds n) ∧
    (⟨growingFairFamily.limitLTS, growingFairFamily.obs 0, Set.univ,
      .exactBoundedMorphism, univBuchiProg, fun _ => trivial⟩ : BehTypeSpec ℕ Unit ObsLabel).Holds n := by
  have htr := finite_invariant_licenses_all_stages_and_limit growingFairFamily
    fairBranchLTS.toFiniteModel mod3Proj Set.univ growingFairFamily_invariant univBuchiProg
    (fun _ => trivial) n
  have hgraph : ∃ G : RegularProofGraph (univBuchiProg.game fairBranchLTS.toFiniteModel)
      (univBuchiProg.initial (mod3Proj n)), G.GloballyValid :=
    (RegularProofGraph.exists_regularProofGraph_iff_denotes univBuchiProg
      fairBranchLTS.toFiniteModel (mod3Proj n)).mpr
      (control5_univ_buchi_alternation_all_opponent_moves.1 (mod3Proj n))
  exact ⟨fun k => (htr.1 k).mpr hgraph, htr.2.mpr hgraph⟩

/-! ## Section 3: Explicit Refutation of Naive Limit Transfer (Finite Chains → Infinite Ray) -/

/-- **Counterexample Growing Family (`growingChain`)**:
    At stage `k`, `n → n + 1` holds ONLY for `n < k`.
    Every finite stage `k` has a finite chain of length `k` terminating at `k`,
    yet the filtered limit `limitLTS` is the infinite ray `0 → 1 → 2 → 3 → ...`! -/
def growingChain : GrowingFamily ℕ Unit Unit where
  stage k := { trans := fun n _ m => n < k ∧ m = n + 1 }
  obs _ _ _ := False
  mono _ _ _ _ := fun ⟨hlt, heq⟩ => ⟨Nat.lt_succ_of_lt hlt, heq⟩

/-- At every finite stage `k`, every state `n : ℕ` satisfies universal eventual deadlock
    `μX.(□⊥ ∨ (◇⊤ ∧ □X))`. -/
theorem growingChain_stage_terminates (k : ℕ) :
    ∀ n : ℕ, satisfies (growingChain.stage k) Env.empty eventualDeadlockFormula n := by
  -- Induction on remaining distance `r = k - n`
  have hrem : ∀ r n : ℕ, k - n ≤ r →
      satisfies (growingChain.stage k) Env.empty eventualDeadlockFormula n := by
    intro r
    induction r with
    | zero =>
        intro n hle X hX
        apply hX n; left
        intro m ⟨hlt, _⟩; omega
    | succ r ih =>
        intro n hle X hX
        by_cases hlt : n < k
        · apply hX n; right
          refine ⟨⟨n + 1, ⟨hlt, rfl⟩, trivial⟩, ?_⟩
          intro m ⟨_, hm⟩; subst hm
          exact ih (n + 1) (by omega) X hX
        · apply hX n; left
          intro m ⟨h, _⟩; omega
  intro n; exact hrem (k - n) n (Nat.le_refl _)

/-- At every finite stage `k`, `νX.◇X` FAILS at `0` (and every `n`). -/
theorem growingChain_stage_no_infinite_path (k n : ℕ) :
    ¬ satisfies (growingChain.stage k) Env.empty foreverStepFormula n := by
  rintro ⟨X, hnX, hinv⟩
  have hgo : ∀ r m : ℕ, m ∈ X → k - m ≤ r → False := by
    intro r
    induction r with
    | zero =>
        intro m hm hle
        obtain ⟨m', ⟨hlt, _⟩, _⟩ := hinv m hm
        omega
    | succ r ih =>
        intro m hm hle
        obtain ⟨m', ⟨hlt, rfl⟩, hm'X⟩ := hinv m hm
        exact ih (m + 1) hm'X (by omega)
  exact hgo (k - n) n hnX (Nat.le_refl _)

/-- **Headline Theorem 2 (Refutation of Naive Limit Transfer)**:
    1. At EVERY finite stage `k : ℕ`, state `0` satisfies `μX.(□⊥ ∨ (◇⊤ ∧ □X))` (eventual deadlock)
       and FAILS `νX.◇X` (infinite continuation);
    2. At the filtered limit `growingChain.limitLTS`, state `0` **FAILS** `μX.(□⊥ ∨ (◇⊤ ∧ □X))`
       and **SATISFIES** `νX.◇X`!
    3. Exact diagnosis: successor coverage fails at every stage `k` (state `k` is deadlocked at
       stage `k`, yet acquires step `k → k + 1` at stage `k + 1`). -/
theorem increasing_terminating_chain_infinite_limit :
    (∀ k : ℕ, satisfies (growingChain.stage k) Env.empty eventualDeadlockFormula 0) ∧
    (∀ k : ℕ, ¬ satisfies (growingChain.stage k) Env.empty foreverStepFormula 0) ∧
    (¬ satisfies growingChain.limitLTS Env.empty eventualDeadlockFormula 0) ∧
    (satisfies growingChain.limitLTS Env.empty foreverStepFormula 0) ∧
    (∀ k : ℕ, (∀ m, ¬ (growingChain.stage k).trans k () m) ∧
      (growingChain.stage (k + 1)).trans k () (k + 1)) := by
  have hlim_step : ∀ n : ℕ, growingChain.limitLTS.trans n () (n + 1) :=
    fun n => ⟨n + 1, Nat.lt_succ_self n, rfl⟩
  have hlim_ndead : ¬ satisfies growingChain.limitLTS Env.empty eventualDeadlockFormula 0 := by
    intro h
    have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) := h ∅ (by
      intro n hn
      rcases hn with hbox | ⟨_, hall⟩
      · exact hbox (n + 1) (hlim_step n)
      · exact hall (n + 1) (hlim_step n))
    exact h0
  have hlim_nu : satisfies growingChain.limitLTS Env.empty foreverStepFormula 0 :=
    ⟨Set.univ, trivial, fun n _ => ⟨n + 1, hlim_step n, trivial⟩⟩
  refine ⟨fun k => growingChain_stage_terminates k 0,
    fun k => growingChain_stage_no_infinite_path k 0,
    hlim_ndead, hlim_nu,
    fun k => ⟨fun m ⟨hlt, _⟩ => Nat.lt_irrefl k hlt, ⟨Nat.lt_succ_self k, rfl⟩⟩⟩

/-! ## Section 4: Formula-Dependent Selective Reuse on a Single Growth Edit (`Garden` / `FlatGrowth`) -/

/-- Three-state growth model (`0 = Bud`, `1 = BranchBud`, `2 = Flower`):
    - Stage 0 (`Growing`): `Bud → BranchBud` only.
    - Stage 1 (`Spring`):  `Bud → BranchBud` AND `Bud → Flower` (added target successor). -/
def gardenStage0 : LTS (Fin 3) Unit := { trans := fun s _ t => s = 0 ∧ t = 1 }
def gardenStage1 : LTS (Fin 3) Unit := { trans := fun s _ t => s = 0 ∧ (t = 1 ∨ t = 2) }

def gardenObs : Env (Fin 3) 2 := fun i =>
  if i.val = 0 then {1} else {2}   -- var 0 = isBranchBud, var 1 = isFlower

/-- **Headline Theorem 3 (Formula-Dependent Selective Reuse on One Edit)**:
    On the exact same growth edit `gardenStage0 → gardenStage1`:
    1. Existential `◇isBranchBud` holds at Stage 0 AND transports automatically to Stage 1;
    2. Universal `□(¬isFlower)` holds at Stage 0 yet FAILS at Stage 1 (added successor `2`);
    3. Universal `□⊤` holds at Stage 0 AND still holds at Stage 1. -/
theorem formula_dependent_reuse_on_growth :
    let phiDia : Formula Unit 2 := .diamond () (.var 0)
    let phiBoxNotFlower : Formula Unit 2 := .box () (.neg (.var 1))
    let phiBoxTop : Formula Unit 2 := .box () .tt
    (satisfies gardenStage0 gardenObs phiDia 0 ∧ satisfies gardenStage1 gardenObs phiDia 0) ∧
    (satisfies gardenStage0 gardenObs phiBoxNotFlower 0 ∧ ¬ satisfies gardenStage1 gardenObs phiBoxNotFlower 0) ∧
    (satisfies gardenStage0 gardenObs phiBoxTop 0 ∧ satisfies gardenStage1 gardenObs phiBoxTop 0) := by
  refine ⟨⟨⟨1, ⟨rfl, rfl⟩, rfl⟩, ⟨1, ⟨rfl, Or.inl rfl⟩, rfl⟩⟩,
    ⟨?_, ?_⟩, ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩
  · intro t ⟨_, ht⟩; subst ht; intro h; simp [satisfies, gardenObs] at h
  · intro h; exact h 2 ⟨rfl, Or.inr rfl⟩ rfl

end Mettapedia.Logic.SaturatedModels.CyclicReadout.IndGrowthBoundary
