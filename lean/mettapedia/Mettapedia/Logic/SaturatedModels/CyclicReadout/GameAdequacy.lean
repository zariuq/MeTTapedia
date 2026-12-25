module

public import Mettapedia.Logic.ModalMuCalculusEvaluationGameAdequacy
public import Mettapedia.Logic.ModalMuCalculusBuchi
public import Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

/-!
# Evaluation games for the modal μ-calculus, and a checker for winning strategies

This module closes the global parity adequacy theorems for
`ModalMuCalculus.EvaluationGame.Program` over finite labelled transition systems
(covering arbitrary nested alternating `μ`/`ν`, negation, conjunction, disjunction,
diamond, box, deadlocks, and ambient observations), bridges finite regular proof
graphs to winning parity strategies, provides an executable finite global parity
decision procedure with an equivalence proof, and formalizes the separating
operational controls.

## Main Results

1. **Observed Transition Systems (`ObservedLTS`, `stutterTotalize`)**:
   Explicit representation of actions, `success`, `failure`, and `deadlock`,
   comparing explicit dead-end semantics (`□⊥` vacuous) with stuttering
   totalization (`□⊥` false, `νX.◇X` true).

2. **Executable Global Parity Decision Procedure (`decideNoOddThresholdReturn`,
   `decideParityWinning`)**:
   Finite iterative reachability decides `ProgressMeasure.NoOddThresholdReturn`
   (`decideNoOddThresholdReturn_iff`) and `Strategy.ParityWinning`
   (`decideParityWinning_iff`) on any finite parity game.

3. **Full Evaluation-Game Adequacy (`parityWinning_iff_denotes`,
   `exists_progressMeasure_iff_denotes`)**:
   * **Completeness** (`denotes_implies_exists_progressMeasure`):
     Using `M`-padded depth-indexed signatures (`M = Nat.card State + 1`) over
     exact fixed-point approximants along the lexical binder stack, every
     semantically correct position admits a memoryless `Parity.Strategy` and a
     valid finite `ProgressMeasure`, covering every opponent (falsifier) move.
   * **Dual Play Disjointness & Soundness** (`dual_not_both_parityWinning`,
     `parityWinning_implies_denotes`):
     Polarity reversal swaps verifier/falsifier at every branching node and
     flips the parity of the outermost recurring binder (unique by preorder
     interval containment + fixed-point positivity), establishing soundness as
     a direct corollary of completeness.
   * **Executable Denotation/Game Equivalence** (`decideDenotes_iff_exists_parityWinning`):
     Bridges `FiniteMuCalculus.evaluate` directly to winning parity strategies.

4. **Finite Regular Proof Graphs (`RegularProofGraph`)**:
   Explicit correspondence between finite regular proof graphs (obligations,
   verifier choices, active closure, back-links, global parity) and `Parity.Strategy`.

5. **Separating Controls (`GameControls`)**:
   * Single node with self-loop & no success: fails `μX.(success ∨ ◇X)`, succeeds `νX.◇X`.
   * Branch to success added: `∃`-reachability holds, `∀`-eventual fails.
   * Deadlock vs. stuttering totalization (`□⊥` vacuous at deadlock, false under stuttering).
   * Accepting exit beside losing cycle: finite reachability holds, Büchi recurrence fails.
   * Alternating `μ`/`ν` recurring-observation formula (`νZ. μY. ...`) with explicit
     verified `ProgressMeasure.check = true` certificate and universal opponent-move
     alternation (`νZ. μY. ((obs ∧ □Z) ∨ (¬obs ∧ (◇⊤ ∧ □Y)))`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.Logic.ModalMuCalculus.EvaluationGame
open Mettapedia.Logic.ModalMuCalculus.EvaluationGame.Adequacy
open Mettapedia.Logic.ModalQuantaleSemantics.Boolean
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.MuCalculusBoundary
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.Parity
open Mettapedia.Order.FiniteSetFixedPoints

universe uState uAction uObservation

/-! ## Section 1: Observed Transition Systems (Actions, Success, Failure, Deadlock) -/

section ObservedSystems

/-- An observed finite transition system with explicit `success` and `failure` labels.
    Deadlock at `(s, a)` is explicitly `¬ ∃ t, edge s a t = true`. -/
structure ObservedLTS (State : Type uState) (Action : Type uAction) [Fintype State] where
  edge : State → Action → State → Bool
  success : State → Bool
  failure : State → Bool

/-- Two-label observation vocabulary for an `ObservedLTS`. -/
inductive ObsLabel where
  | success
  | failure
  deriving DecidableEq, Repr

namespace ObservedLTS

variable {State : Type uState} {Action : Type uAction} [Fintype State]

/-- Exact deadlock-preserving `FiniteModel` of an `ObservedLTS`. -/
def toFiniteModel (sys : ObservedLTS State Action) :
    FiniteModel State Action ObsLabel where
  system.edge := sys.edge
  holds state
    | .success => sys.success state
    | .failure => sys.failure state

/-- A state `s` is deadlocked on action `a` iff it has no outgoing `a`-transition. -/
def isDeadlock (sys : ObservedLTS State Action) (state : State) (action : Action) : Bool :=
  !sys.toFiniteModel.system.hasSuccessor state action

/-- Stuttering totalization: any deadlocked `(s, a)` acquires a self-loop `s -a→ s`. -/
def stutterTotalize [DecidableEq State] (sys : ObservedLTS State Action) :
    ObservedLTS State Action where
  edge s a t := if sys.isDeadlock s a then decide (t = s) else sys.edge s a t
  success := sys.success
  failure := sys.failure

theorem stutterTotalize_total [DecidableEq State] (sys : ObservedLTS State Action) :
    sys.stutterTotalize.toFiniteModel.system.toLTS.isTotal := by
  intro s a
  by_cases hd : sys.isDeadlock s a = true
  · exact ⟨s, by simp [stutterTotalize, toFiniteModel, FiniteLTS.toLTS, hd]⟩
  · have hsucc : sys.toFiniteModel.system.hasSuccessor s a = true := by
      unfold isDeadlock at hd
      cases h : sys.toFiniteModel.system.hasSuccessor s a <;> simp [h] at hd ⊢
    obtain ⟨t, ht⟩ := (FiniteLTS.hasSuccessor_eq_true_iff _ s a).mp hsucc
    exact ⟨t, by simp only [stutterTotalize, toFiniteModel, FiniteLTS.toLTS, hd, Bool.false_eq_true, ↓reduceIte]; exact ht⟩

end ObservedLTS

end ObservedSystems

/-! ## Section 2: Executable Finite Decision Procedure for Global Parity -/

section ExecutableParityChecker

variable {State : Type uState} [Fintype State] [DecidableEq State]

/-- Executable boolean version of `Strategy.ControlledEdge`. -/
def controlledEdgeBool (game : Game State) (strategy : Strategy State)
    (source target : State) : Bool :=
  decide (strategy.ControlledEdge game source target)

/-- Executable boolean version of `ProgressMeasure.thresholdEdge`. -/
def thresholdEdgeBool (game : Game State) (strategy : Strategy State)
    (threshold : game.Threshold) (source target : State) : Bool :=
  strategy.active source &&
    controlledEdgeBool game strategy source target &&
    decide (game.priority source ≤ threshold.val) &&
    decide (game.priority target ≤ threshold.val)

theorem thresholdEdgeBool_eq_true_iff (game : Game State) (strategy : Strategy State)
    (threshold : game.Threshold) (source target : State) :
    thresholdEdgeBool game strategy threshold source target = true ↔
      ProgressMeasure.thresholdEdge game strategy threshold source target := by
  simp [thresholdEdgeBool, controlledEdgeBool, ProgressMeasure.thresholdEdge,
    Bool.and_eq_true, and_assoc]

/-- One step of forward reachability expansion along a boolean adjacency relation `adj`. -/
def expandStep (adj : State → State → Bool) (S : Finset State) : Finset State :=
  S ∪ Finset.univ.filter fun t => ∃ s ∈ S, adj s t = true

/-- Finite-step transitive reachability from `start` via `|State|` iterations. -/
def reachableSet (adj : State → State → Bool) (start : State) : Finset State :=
  (expandStep adj)^[Fintype.card State] {start}

theorem subset_expandStep (adj : State → State → Bool) (S : Finset State) :
    S ⊆ expandStep adj S :=
  Finset.subset_union_left

theorem expandStep_iterate_mono (adj : State → State → Bool) {m n : ℕ} (h : m ≤ n)
    (S : Finset State) :
    (expandStep adj)^[m] S ⊆ (expandStep adj)^[n] S := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.Subset.trans ih (subset_expandStep adj _)

theorem expandStep_stabilizes (adj : State → State → Bool) (S : Finset State) :
    expandStep adj ((expandStep adj)^[Fintype.card State] S) =
      (expandStep adj)^[Fintype.card State] S := by
  have hex : ∃ k ≤ Fintype.card State,
      expandStep adj ((expandStep adj)^[k] S) = (expandStep adj)^[k] S := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ Fintype.card State,
        ((expandStep adj)^[k] S).card < ((expandStep adj)^[k + 1] S).card := by
      intro k hk
      have hsub := subset_expandStep adj ((expandStep adj)^[k] S)
      have hne := hno k hk
      rw [Function.iterate_succ_apply']
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne h.symm⟩)
    have hgrow : ∀ k ≤ Fintype.card State, S.card + k ≤ ((expandStep adj)^[k] S).card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have h1 := ih (by omega)
          have h2 := hstrict k (by omega)
          omega
    have hlast := hgrow (Fintype.card State) le_rfl
    have hnext := hstrict (Fintype.card State) le_rfl
    have hle : ((expandStep adj)^[Fintype.card State + 1] S).card ≤ Fintype.card State :=
      Finset.card_le_univ _
    omega
  obtain ⟨k, hkle, hfix⟩ := hex
  have hconst : ∀ d, (expandStep adj)^[k + d] S = (expandStep adj)^[k] S := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkle
  rw [hd, hconst d, hfix]

theorem mem_reachableSet_iff (adj : State → State → Bool) (start target : State) :
    target ∈ reachableSet adj start ↔
      Relation.ReflTransGen (fun u v => adj u v = true) start target := by
  constructor
  · intro hmem
    suffices ∀ n x, x ∈ (expandStep adj)^[n] {start} →
        Relation.ReflTransGen (fun u v => adj u v = true) start x from
      this (Fintype.card State) target hmem
    intro n
    induction n with
    | zero =>
        intro x hx
        simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hx
        subst hx
        exact Relation.ReflTransGen.refl
    | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply'] at hx
        simp only [expandStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with hx | ⟨s, hs, hadj⟩
        · exact ih x hx
        · exact (ih s hs).tail hadj
  · intro hpath
    induction hpath with
    | refl =>
        exact expandStep_iterate_mono adj (Nat.zero_le _) {start} (Finset.mem_singleton_self start)
    | @tail u v _ hadj ih =>
        unfold reachableSet
        rw [← expandStep_stabilizes adj {start}]
        simp only [expandStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨u, ih, hadj⟩

/-- Decidability of `Strategy.LocallyValid` on any finite parity game. -/
instance locallyValidDecidable (game : Game State) (strategy : Strategy State) (root : State) :
    Decidable (strategy.LocallyValid game root) := by
  unfold Strategy.LocallyValid
  infer_instance

/-- Executable finite decision procedure for `ProgressMeasure.NoOddThresholdReturn`. -/
def decideNoOddThresholdReturn (game : Game State) (strategy : Strategy State) : Bool :=
  decide (∀ (threshold : game.Threshold), Odd threshold.val →
    ∀ (source target : State),
      strategy.active source = true →
      strategy.ControlledEdge game source target →
      game.priority source = threshold.val →
      game.priority target ≤ threshold.val →
      source ∉ reachableSet (thresholdEdgeBool game strategy threshold) target)

/-- **Equivalence proof**: `decideNoOddThresholdReturn = true ↔ NoOddThresholdReturn`. -/
theorem decideNoOddThresholdReturn_iff (game : Game State) (strategy : Strategy State) :
    decideNoOddThresholdReturn game strategy = true ↔
      ProgressMeasure.NoOddThresholdReturn game strategy := by
  unfold decideNoOddThresholdReturn ProgressMeasure.NoOddThresholdReturn
  rw [decide_eq_true_eq]
  constructor
  · intro h threshold hodd source target hact hctrl hps hpt hret
    apply h threshold hodd source target hact hctrl hps hpt
    rw [mem_reachableSet_iff]
    exact Relation.ReflTransGen.mono
      (fun u v huv => (thresholdEdgeBool_eq_true_iff game strategy threshold u v).mpr huv)
      _ _ hret
  · intro hno threshold hodd source target hact hctrl hps hpt hmem
    rw [mem_reachableSet_iff] at hmem
    have hret : Relation.ReflTransGen (ProgressMeasure.thresholdEdge game strategy threshold)
        target source :=
      Relation.ReflTransGen.mono
        (fun u v huv => (thresholdEdgeBool_eq_true_iff game strategy threshold u v).mp huv)
        _ _ hmem
    exact hno threshold hodd source target hact hctrl hps hpt hret

/-- Executable root-reachable restriction of a strategy (drops unreachable active states). -/
def execReachableRestriction (game : Game State) (strategy : Strategy State)
    (root : State) : Strategy State where
  active s := decide (s ∈ reachableSet (controlledEdgeBool game strategy) root)
  next := strategy.next

theorem execReachableRestriction_eq (game : Game State) (strategy : Strategy State)
    (root : State) :
    execReachableRestriction game strategy root = strategy.reachableRestriction game root := by
  classical
  simp only [execReachableRestriction, Strategy.reachableRestriction]
  congr 1
  funext s
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, mem_reachableSet_iff]
  unfold Strategy.Reachable
  constructor
  · exact fun h => Relation.ReflTransGen.mono (fun u v huv => by simpa [controlledEdgeBool] using huv) _ _ h
  · exact fun h => Relation.ReflTransGen.mono (fun u v huv => by simpa [controlledEdgeBool] using huv) _ _ h

/-- Executable finite decision procedure for `Strategy.ParityWinning`:
    verifies local validity of `strategy` at `root` and absence of odd-threshold returns
    on its executable root-reachable restriction. -/
def decideParityWinning (game : Game State) (strategy : Strategy State) (root : State) : Bool :=
  decide (strategy.LocallyValid game root) &&
    decideNoOddThresholdReturn game (execReachableRestriction game strategy root)

/-- **Theorem (Executable decision procedure for global parity winning)**:
    On any finite parity game, `decideParityWinning game strategy root = true` if and only if
    `strategy.ParityWinning game root`. -/
theorem decideParityWinning_iff (game : Game State) (strategy : Strategy State) (root : State) :
    decideParityWinning game strategy root = true ↔
      strategy.ParityWinning game root := by
  simp only [decideParityWinning, Bool.and_eq_true, decide_eq_true_eq,
    decideNoOddThresholdReturn_iff, execReachableRestriction_eq]
  constructor
  · rintro ⟨hloc, hno⟩
    have hwin_r : (strategy.reachableRestriction game root).ParityWinning game root := by
      obtain ⟨m, hm⟩ := ProgressMeasure.exists_valid_of_noOddThresholdReturn game
        (strategy.reachableRestriction game root) root
        (Strategy.reachableRestriction_locallyValid hloc) hno
      exact ProgressMeasure.parity_sound hm
    refine ⟨hloc, fun play hbad => ?_⟩
    let play_r : (strategy.reachableRestriction game root).Play game root :=
      { state := play.state
        starts := play.starts
        follows := fun i =>
          (Strategy.reachableRestriction_controlledEdge_iff game strategy root _ _).mpr
            (play.follows i) }
    exact hwin_r.2 play_r hbad
  · intro hwin
    exact ⟨hwin.1, ProgressMeasure.noOddThresholdReturn_reachableRestriction hwin⟩

end ExecutableParityChecker

/-! ## Section 3: Full Evaluation-Game Adequacy (Completeness + Dual Disjointness → Soundness) -/

section EvaluationGameAdequacy

variable {State : Type uState} {Action : Type uAction} {Observation : Type uObservation}

/-- Polarity-aware exact denotation of a formula (`sat` at positive polarity, `satᶜ` at negative). -/
def exactWin (lts : LTS State Action) (pol : Bool) {n : Nat}
    (env : Env State n) (φ : Formula Action n) : Set State :=
  if pol then sat lts env φ else (sat lts env φ)ᶜ

/-- One-step polarity-aware body transformer for a fixed-point binder. -/
def fixedStep (lts : LTS State Action) (pol : Bool) {n : Nat}
    (env : Env State n) (body : Formula Action (n + 1)) (C : Set State) : Set State :=
  exactWin lts pol (env.extend (if pol then C else Cᶜ)) body

theorem fixedStep_monotone (lts : LTS State Action) (pol : Bool) {n : Nat}
    (env : Env State n) (body : Formula Action (n + 1)) (hpos : body.isPositive = true) :
    Monotone (fixedStep lts pol env body) := by
  intro A B hAB s hs
  unfold fixedStep exactWin at hs ⊢
  cases pol with
  | true =>
      simp only [↓reduceIte] at hs ⊢
      exact bodyOrderHom lts env body hpos |>.monotone hAB hs
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hs ⊢
      intro hmem
      have hcompl : Bᶜ ⊆ Aᶜ := Set.compl_subset_compl.mpr hAB
      exact hs ((bodyOrderHom lts env body hpos).monotone hcompl hmem)

/-- At `N = Nat.card State`, `fixedStep^[N] ∅` equals `exactWin` for effective least fixed points
    (and stabilizes at `N + 1` as well). -/
theorem fixedStep_mu_true_card [Fintype State] (lts : LTS State Action) {n : Nat}
    (env : Env State n) (body : Formula Action (n + 1)) (hpos : body.isPositive = true) :
    (fixedStep lts true env body)^[Nat.card State] ∅ = exactWin lts true env (.mu body) := by
  ext s
  have hstep : fixedStep lts true env body = bodyOrderHom lts env body hpos := by
    funext C; rfl
  rw [hstep]
  simpa [exactWin, sat] using
    (satisfies_mu_iff_mem_iterate_empty lts env body hpos s).symm

theorem fixedStep_nu_false_card [Fintype State] (lts : LTS State Action) {n : Nat}
    (env : Env State n) (body : Formula Action (n + 1)) (hpos : body.isPositive = true) :
    (fixedStep lts false env body)^[Nat.card State] ∅ = exactWin lts false env (.nu body) := by
  let orig : Set State → Set State := bodyOrderHom lts env body hpos
  have hdual : ∀ C, fixedStep lts false env body C = (orig Cᶜ)ᶜ := fun _ => rfl
  have hit := iterate_dual orig (fixedStep lts false env body) hdual (Nat.card State) Set.univ
  rw [Set.compl_univ] at hit
  have hnu : orig^[Nat.card State] Set.univ = sat lts env (.nu body) := by
    ext s
    simpa [orig, sat] using (satisfies_nu_iff_mem_iterate_univ lts env body hpos s).symm
  rw [hnu] at hit
  exact hit

theorem fixedStep_mu_true_succ_card [Fintype State] (lts : LTS State Action) {n : Nat}
    (env : Env State n) (body : Formula Action (n + 1)) (hpos : body.isPositive = true) :
    (fixedStep lts true env body)^[Nat.card State + 1] ∅ = exactWin lts true env (.mu body) := by
  rw [Function.iterate_succ_apply', fixedStep_mu_true_card lts env body hpos]
  ext s
  simpa [fixedStep, exactWin, sat] using
    (satisfies_mu_unfold_iff lts env body hpos s).symm

theorem fixedStep_nu_false_succ_card [Fintype State] (lts : LTS State Action) {n : Nat}
    (env : Env State n) (body : Formula Action (n + 1)) (hpos : body.isPositive = true) :
    (fixedStep lts false env body)^[Nat.card State + 1] ∅ = exactWin lts false env (.nu body) := by
  rw [Function.iterate_succ_apply', fixedStep_nu_false_card lts env body hpos]
  ext s
  simp only [fixedStep, exactWin, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
    compl_compl, sat, Set.mem_ofPred_eq]
  exact not_congr (satisfies_nu_unfold_iff lts env body hpos s).symm

/-! ### 3.1 Ranked Signature Table (`sigTableAt`) -/

/-- Entry recorded for each compiled node under a depth-rank vector `r : Nat → Nat`:
    * `pol`: semantic polarity at this occurrence,
    * `depth`: lexical fixed-point nesting depth,
    * `isEffLeast`: whether this node is an effective-least `.fixedPoint`,
    * `win`: verifier winning set under rank vector `r`. -/
structure SigEntry (State : Type uState) where
  pol : Bool
  depth : Nat
  isEffLeast : Bool
  win : Set State

/-- Preorder signature-annotated table aligned with `compileAt`.
    Notice that each fixed-point transformer uses only `exactWin` on the enclosing
    environment `env` (built purely from outer ranks `r 0 . r (depth - 1)`),
    completely decoupling nested rank coordinates. -/
noncomputable def sigTableAt (lts : LTS State Action) (r : Nat → Nat) (depth : Nat)
    (pol : Bool) : {n : Nat} → Env State n → Formula Action n → List (SigEntry State)
  | _, env, φ@.tt => [⟨pol, depth, false, exactWin lts pol env φ⟩]
  | _, env, φ@.ff => [⟨pol, depth, false, exactWin lts pol env φ⟩]
  | _, env, φ@(.var _) => [⟨pol, depth, false, exactWin lts pol env φ⟩]
  | _, env, φ@(.neg child) =>
      ⟨pol, depth, false, exactWin lts pol env φ⟩ ::
        sigTableAt lts r depth (!pol) env child
  | _, env, φ@(.conj l r_f) =>
      ⟨pol, depth, false, exactWin lts pol env φ⟩ ::
        (sigTableAt lts r depth pol env l ++ sigTableAt lts r depth pol env r_f)
  | _, env, φ@(.disj l r_f) =>
      ⟨pol, depth, false, exactWin lts pol env φ⟩ ::
        (sigTableAt lts r depth pol env l ++ sigTableAt lts r depth pol env r_f)
  | _, env, φ@(.diamond _ child) =>
      ⟨pol, depth, false, exactWin lts pol env φ⟩ ::
        sigTableAt lts r depth pol env child
  | _, env, φ@(.box _ child) =>
      ⟨pol, depth, false, exactWin lts pol env φ⟩ ::
        sigTableAt lts r depth pol env child
  | _, env, φ@(.mu body) =>
      if pol then
        let step := fixedStep lts true env body
        ⟨true, depth, true, step^[r depth] ∅⟩ ::
          sigTableAt lts r (depth + 1) true (env.extend (step^[r depth - 1] ∅)) body
      else
        let F := sat lts env φ
        ⟨false, depth, false, Fᶜ⟩ ::
          sigTableAt lts r (depth + 1) false (env.extend F) body
  | _, env, φ@(.nu body) =>
      if pol then
        let F := sat lts env φ
        ⟨true, depth, false, F⟩ ::
          sigTableAt lts r (depth + 1) true (env.extend F) body
      else
        let step := fixedStep lts false env body
        ⟨false, depth, true, step^[r depth] ∅⟩ ::
          sigTableAt lts r (depth + 1) false (env.extend (step^[r depth - 1] ∅)ᶜ) body

theorem sigTableAt_length (lts : LTS State Action) (r : Nat → Nat) (depth : Nat)
    (pol : Bool) {n : Nat} (env : Env State n) (φ : Formula Action n) :
    (sigTableAt lts r depth pol env φ).length = φ.size := by
  induction φ generalizing depth pol with
  | tt | ff | var _ => rfl
  | neg c ih => simp [sigTableAt, Formula.size, ih, Nat.add_comm]
  | conj l rf ihl ihr => simp [sigTableAt, Formula.size, ihl, ihr, Nat.add_comm, Nat.add_assoc]
  | disj l rf ihl ihr => simp [sigTableAt, Formula.size, ihl, ihr, Nat.add_comm, Nat.add_assoc]
  | diamond _ c ih => simp [sigTableAt, Formula.size, ih, Nat.add_comm]
  | box _ c ih => simp [sigTableAt, Formula.size, ih, Nat.add_comm]
  | mu b ih => cases pol <;> simp [sigTableAt, Formula.size, ih, Nat.add_comm]
  | nu b ih => cases pol <;> simp [sigTableAt, Formula.size, ih, Nat.add_comm]

/-- Head of `sigTableAt` when `r depth = Nat.card State + 1` is always `exactWin`. -/
theorem sigTableAt_head_top [Fintype State] (lts : LTS State Action) (r : Nat → Nat) (depth : Nat)
    (pol : Bool) {n : Nat} (env : Env State n) (φ : Formula Action n)
    (hpos : fixedPointsPositive φ = true)
    (hr : r depth = Nat.card State + 1) :
    ((sigTableAt lts r depth pol env φ)[0]'(by rw [sigTableAt_length]; exact formula_size_positive φ)).win =
      exactWin lts pol env φ := by
  cases φ with
  | tt | ff | var _ | neg _ | conj _ _ | disj _ _ | diamond _ _ | box _ _ => rfl
  | mu body =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      cases pol with
      | true =>
          simp only [sigTableAt, ↓reduceIte, List.getElem_cons_zero]
          rw [hr]
          exact fixedStep_mu_true_succ_card lts env body hpos.1
      | false =>
          rfl
  | nu body =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      cases pol with
      | true =>
          rfl
      | false =>
          simp only [sigTableAt, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero]
          rw [hr]
          exact fixedStep_nu_false_succ_card lts env body hpos.1

/-- At the top rank vector `fun _ => Nat.card State + 1`, every entry of `sigTableAt` has
    `win = exactWin` matching `semanticTableAt`. -/
theorem sigTableAt_top_eq_semantic [Fintype State] (lts : LTS State Action) (depth : Nat)
    (pol : Bool) {n : Nat} (env : Env State n) (φ : Formula Action n)
    (hpos : fixedPointsPositive φ = true) :
    (sigTableAt lts (fun _ => Nat.card State + 1) depth pol env φ).map
        (fun e => if e.pol then e.win else e.winᶜ) =
      semanticTableAt lts env φ := by
  induction φ generalizing depth pol with
  | tt | ff | var _ =>
      cases pol <;> simp [sigTableAt, semanticTableAt, exactWin]
  | neg c ih =>
      simp only [fixedPointsPositive] at hpos
      cases pol <;> simp only [sigTableAt, semanticTableAt, List.map_cons, exactWin,
        ↓reduceIte, Bool.false_eq_true, compl_compl, ih depth _ env hpos]
  | conj l rf ihl ihr =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      cases pol <;> simp only [sigTableAt, semanticTableAt, List.map_cons, List.map_append,
        exactWin, ↓reduceIte, Bool.false_eq_true, compl_compl,
        ihl depth _ env hpos.1, ihr depth _ env hpos.2]
  | disj l rf ihl ihr =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      cases pol <;> simp only [sigTableAt, semanticTableAt, List.map_cons, List.map_append,
        exactWin, ↓reduceIte, Bool.false_eq_true, compl_compl,
        ihl depth _ env hpos.1, ihr depth _ env hpos.2]
  | diamond _ c ih =>
      simp only [fixedPointsPositive] at hpos
      cases pol <;> simp only [sigTableAt, semanticTableAt, List.map_cons, exactWin,
        ↓reduceIte, Bool.false_eq_true, compl_compl, ih depth _ env hpos]
  | box _ c ih =>
      simp only [fixedPointsPositive] at hpos
      cases pol <;> simp only [sigTableAt, semanticTableAt, List.map_cons, exactWin,
        ↓reduceIte, Bool.false_eq_true, compl_compl, ih depth _ env hpos]
  | mu body ih =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      cases pol with
      | true =>
          have h1 := fixedStep_mu_true_succ_card lts env body hpos.1
          have h2 := fixedStep_mu_true_card lts env body hpos.1
          simp only [sigTableAt, semanticTableAt, ↓reduceIte, List.map_cons, exactWin,
            Nat.add_sub_cancel] at h1 h2 ⊢
          rw [h1, h2]
          exact congrArg (List.cons _) (ih (depth + 1) true _ hpos.2)
      | false =>
          simp only [sigTableAt, semanticTableAt, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, compl_compl]
          exact congrArg (List.cons _) (ih (depth + 1) false _ hpos.2)
  | nu body ih =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      cases pol with
      | true =>
          simp only [sigTableAt, semanticTableAt, ↓reduceIte, List.map_cons]
          exact congrArg (List.cons _) (ih (depth + 1) true _ hpos.2)
      | false =>
          have h1 := fixedStep_nu_false_succ_card lts env body hpos.1
          have h2 := fixedStep_nu_false_card lts env body hpos.1
          simp only [sigTableAt, semanticTableAt, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, exactWin, Nat.add_sub_cancel] at h1 h2 ⊢
          rw [h1, h2, compl_compl]
          exact congrArg (List.cons _) (ih (depth + 1) false _ hpos.2)

/-- Polarity and depth fields of `sigTableAt` are completely independent of the rank vector `r`. -/
theorem sigTableAt_pol_depth_indep (lts : LTS State Action) (r₁ r₂ : Nat → Nat)
    (depth : Nat) (pol : Bool) {n : Nat} (env₁ env₂ : Env State n) (φ : Formula Action n) :
    (sigTableAt lts r₁ depth pol env₁ φ).map (fun e => (e.pol, e.depth, e.isEffLeast)) =
      (sigTableAt lts r₂ depth pol env₂ φ).map (fun e => (e.pol, e.depth, e.isEffLeast)) := by
  induction φ generalizing depth pol with
  | tt | ff | var _ => rfl
  | neg c ih => simp [sigTableAt, ih depth (!pol) env₁ env₂]
  | conj l rf ihl ihr => simp [sigTableAt, ihl depth pol env₁ env₂, ihr depth pol env₁ env₂]
  | disj l rf ihl ihr => simp [sigTableAt, ihl depth pol env₁ env₂, ihr depth pol env₁ env₂]
  | diamond _ c ih => simp [sigTableAt, ih depth pol env₁ env₂]
  | box _ c ih => simp [sigTableAt, ih depth pol env₁ env₂]
  | mu body ih =>
      cases pol <;> (
        simp only [sigTableAt, ↓reduceIte, Bool.false_eq_true, List.map_cons]
        exact congrArg (List.cons _) (ih (depth + 1) _ _ _))
  | nu body ih =>
      cases pol <;> (
        simp only [sigTableAt, ↓reduceIte, Bool.false_eq_true, List.map_cons]
        exact congrArg (List.cons _) (ih (depth + 1) _ _ _))

/-- Flipping the root polarity flips `.pol` at every single compiled occurrence. -/
theorem sigTableAt_flip_pol (lts : LTS State Action) (r : Nat → Nat)
    (depth : Nat) (pol : Bool) {n : Nat} (env₁ env₂ : Env State n) (φ : Formula Action n) :
    (sigTableAt lts r depth (!pol) env₁ φ).map SigEntry.pol =
      (sigTableAt lts r depth pol env₂ φ).map (fun e => !e.pol) := by
  induction φ generalizing depth pol with
  | tt | ff | var _ => simp [sigTableAt]
  | neg c ih =>
      cases pol with
      | false =>
          simp only [sigTableAt, Bool.not_false, Bool.not_true, List.map_cons]
          exact congrArg (List.cons true) (ih depth true env₁ env₂)
      | true =>
          simp only [sigTableAt, Bool.not_true, Bool.not_false, List.map_cons]
          exact congrArg (List.cons false) (ih depth false env₁ env₂)
  | conj l rf ihl ihr => simp [sigTableAt, ihl depth pol env₁ env₂, ihr depth pol env₁ env₂]
  | disj l rf ihl ihr => simp [sigTableAt, ihl depth pol env₁ env₂, ihr depth pol env₁ env₂]
  | diamond _ c ih => simp [sigTableAt, ih depth pol env₁ env₂]
  | box _ c ih => simp [sigTableAt, ih depth pol env₁ env₂]
  | mu body ih =>
      cases pol with
      | false =>
          simp only [sigTableAt, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons]
          exact congrArg (List.cons true) (ih (depth + 1) false _ _)
      | true =>
          simp only [sigTableAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons]
          exact congrArg (List.cons false) (ih (depth + 1) true _ _)
  | nu body ih =>
      cases pol with
      | false =>
          simp only [sigTableAt, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons]
          exact congrArg (List.cons true) (ih (depth + 1) false _ _)
      | true =>
          simp only [sigTableAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons]
          exact congrArg (List.cons false) (ih (depth + 1) true _ _)

variable [Fintype State]

/-! ### 3.2 Clean Direct Signature Construction via `Program` -/

/-- For a compiled `program`, the root-polarity-indexed `SigEntry` table under rank vector `r`. -/
noncomputable def programSigTable
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (rootPol : Bool) (r : Nat → Nat) : List (SigEntry State) :=
  sigTableAt model.system.toLTS r 0 rootPol (program.semanticEnv model) program.formula

theorem programSigTable_length
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (rootPol : Bool) (r : Nat → Nat) :
    (programSigTable program model rootPol r).length = program.nodes.length := by
  rw [programSigTable, sigTableAt_length, program.nodes_length]

/-- Every compiled node address has an intrinsic polarity parity (`true` = same as root,
    `false` = opposite of root) determined by the number of enclosing negations. -/
noncomputable def addrRootPol
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (addr : Fin program.nodes.length) (pol : Bool) : Bool :=
  let basePol := ((programSigTable program model true (fun _ => 0))[addr.val]'(by
    rw [programSigTable_length]; exact addr.isLt)).pol
  pol == basePol

/-- The `SigEntry` of a game position `pos` under rank vector `r : Nat → Nat`. -/
noncomputable def posSigEntry
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (r : Nat → Nat) (pos : Position State Action Observation program) : SigEntry State :=
  (programSigTable program model (addrRootPol program model pos.address pos.polarity) r)[pos.address.val]'(by
    rw [programSigTable_length]; exact pos.address.isLt)

theorem posSigEntry_pol
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (r : Nat → Nat) (pos : Position State Action Observation program) :
    (posSigEntry program model r pos).pol = pos.polarity := by
  unfold posSigEntry addrRootPol
  let e0 := (programSigTable program model true (fun _ => 0))[pos.address.val]'(by
    rw [programSigTable_length]; exact pos.address.isLt)
  have hpol_eq : ∀ b,
      ((programSigTable program model b r)[pos.address.val]'(by rw [programSigTable_length]; exact pos.address.isLt)).pol =
      ((programSigTable program model b (fun _ => 0))[pos.address.val]'(by rw [programSigTable_length]; exact pos.address.isLt)).pol := by
    intro b
    have hi := sigTableAt_pol_depth_indep model.system.toLTS r (fun _ => 0) 0 b
      (program.semanticEnv model) (program.semanticEnv model) program.formula
    have hget := congrArg (fun l => l[pos.address.val]?) hi
    simp only [List.getElem?_map] at hget
    have hlt1 : pos.address.val < (sigTableAt model.system.toLTS r 0 b (program.semanticEnv model) program.formula).length := by
      rw [sigTableAt_length, ← program.nodes_length]; exact pos.address.isLt
    have hlt2 : pos.address.val < (sigTableAt model.system.toLTS (fun _ => 0) 0 b (program.semanticEnv model) program.formula).length := by
      rw [sigTableAt_length, ← program.nodes_length]; exact pos.address.isLt
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
    exact hget.1
  change ((programSigTable program model (pos.polarity == e0.pol) r)[pos.address.val]'(by
      rw [programSigTable_length]; exact pos.address.isLt)).pol = pos.polarity
  rw [hpol_eq]
  cases hp : pos.polarity <;> cases he : e0.pol
  · -- `false == false` = `true`: entry pol is `e0.pol = false`
    change e0.pol = false
    exact he
  · -- `false == true` = `false`: entry pol is `!e0.pol = false`
    have hflip := sigTableAt_flip_pol model.system.toLTS (fun _ => 0) 0 true
      (program.semanticEnv model) (program.semanticEnv model) program.formula
    have hget := congrArg (fun l => l[pos.address.val]?) hflip
    simp only [List.getElem?_map, Bool.not_true] at hget
    have hlt1 : pos.address.val < (sigTableAt model.system.toLTS (fun _ => 0) 0 false (program.semanticEnv model) program.formula).length := by
      rw [sigTableAt_length, ← program.nodes_length]; exact pos.address.isLt
    have hlt2 : pos.address.val < (sigTableAt model.system.toLTS (fun _ => 0) 0 true (program.semanticEnv model) program.formula).length := by
      rw [sigTableAt_length, ← program.nodes_length]; exact pos.address.isLt
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    change ((sigTableAt model.system.toLTS (fun _ => 0) 0 false (program.semanticEnv model) program.formula)[pos.address.val]'hlt1).pol = false
    rw [hget]
    simp [e0, programSigTable] at he
    simp [he]
  · -- `true == false` = `false`: entry pol is `!e0.pol = true`
    have hflip := sigTableAt_flip_pol model.system.toLTS (fun _ => 0) 0 true
      (program.semanticEnv model) (program.semanticEnv model) program.formula
    have hget := congrArg (fun l => l[pos.address.val]?) hflip
    simp only [List.getElem?_map, Bool.not_true] at hget
    have hlt1 : pos.address.val < (sigTableAt model.system.toLTS (fun _ => 0) 0 false (program.semanticEnv model) program.formula).length := by
      rw [sigTableAt_length, ← program.nodes_length]; exact pos.address.isLt
    have hlt2 : pos.address.val < (sigTableAt model.system.toLTS (fun _ => 0) 0 true (program.semanticEnv model) program.formula).length := by
      rw [sigTableAt_length, ← program.nodes_length]; exact pos.address.isLt
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    change ((sigTableAt model.system.toLTS (fun _ => 0) 0 false (program.semanticEnv model) program.formula)[pos.address.val]'hlt1).pol = true
    rw [hget]
    simp [e0, programSigTable] at he
    simp [he]
  · -- `true == true` = `true`: entry pol is `e0.pol = true`
    change e0.pol = true
    exact he

/-- At the top rank vector `fun _ => Nat.card State + 1`, `pos.state ∈ (posSigEntry ...).win`
    is exactly `program.SemanticallyCorrect model pos`. -/
theorem posSigEntry_top_iff_semanticallyCorrect
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (pos : Position State Action Observation program) :
    pos.state ∈ (posSigEntry program model (fun _ => Nat.card State + 1) pos).win ↔
      program.SemanticallyCorrect model pos := by
  have hsem := sigTableAt_top_eq_semantic model.system.toLTS 0
    (addrRootPol program model pos.address pos.polarity)
    (program.semanticEnv model) program.formula program.positive
  have hget := congrArg (fun l => l[pos.address.val]?) hsem
  simp only [List.getElem?_map] at hget
  have hlt1 : pos.address.val < (programSigTable program model (addrRootPol program model pos.address pos.polarity)
      (fun _ => Nat.card State + 1)).length := by
    rw [programSigTable_length]; exact pos.address.isLt
  have hlt2 : pos.address.val < (semanticTableAt model.system.toLTS (program.semanticEnv model) program.formula).length := by
    rw [semanticTableAt_length, ← program.nodes_length]; exact pos.address.isLt
  rw [show sigTableAt model.system.toLTS (fun _ => Nat.card State + 1) 0
      (addrRootPol program model pos.address pos.polarity) (program.semanticEnv model) program.formula =
      programSigTable program model (addrRootPol program model pos.address pos.polarity)
      (fun _ => Nat.card State + 1) from rfl] at hget
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
  simp only [Option.map_some, Option.some.injEq] at hget
  have hpol := posSigEntry_pol program model (fun _ => Nat.card State + 1) pos
  have hsem_eq : program.semanticSet model pos.address =
      (semanticTableAt model.system.toLTS (program.semanticEnv model) program.formula)[pos.address.val]'hlt2 := by
    rfl
  unfold Program.SemanticallyCorrect
  rw [hsem_eq, ← hget]
  unfold posSigEntry at hpol ⊢
  rw [hpol]
  by_cases hp : pos.polarity = true <;> simp [hp]

/-! ### 3.4 Finite Signature Domain, Lexicographic Encoding, and Monotone Step Verification -/

/-- The finite signature domain for a formula of nesting depth `D` on a carrier of size `N`:
    each coordinate `d : Fin D` takes values in `Fin (N + 2)` (`0 . N + 1`). -/
abbrev Sig (D N : Nat) := Fin D → Fin (N + 2)

/-- Lift a finite signature `σ : Sig D N` to a total rank function `Nat → Nat` padded with `N + 1`. -/
def Sig.toRank {D N : Nat} (σ : Sig D N) (k : Nat) : Nat :=
  if h : k < D then (σ ⟨k, h⟩).val else N + 1

/-- Base-`(N + 2)` prefix encoding of coordinates `0 . d` (`d < D`), preserving
    lexicographic order on the first `d + 1` coordinates. -/
def encodePrefix {D N : Nat} (σ : Sig D N) : Nat → Nat
  | 0 => σ.toRank 0
  | k + 1 => encodePrefix σ k * (N + 2) + σ.toRank (k + 1)

theorem Sig.toRank_lt {D N : Nat} (σ : Sig D N) (k : Nat) : σ.toRank k < N + 2 := by
  unfold Sig.toRank
  split
  · exact (σ _).isLt
  · omega

theorem encodePrefix_eq_of_agree {D N : Nat} {σ₁ σ₂ : Sig D N} {d : Nat}
    (h : ∀ k ≤ d, σ₁.toRank k = σ₂.toRank k) :
    encodePrefix σ₁ d = encodePrefix σ₂ d := by
  induction d with
  | zero => exact h 0 le_rfl
  | succ k ih =>
      simp only [encodePrefix, ih (fun j hj => h j (by omega)), h (k + 1) le_rfl]

theorem encodePrefix_lt_of_prefix_lt {D N : Nat} {σ₁ σ₂ : Sig D N} {d : Nat}
    (hagree : ∀ k < d, σ₁.toRank k = σ₂.toRank k)
    (hlt : σ₁.toRank d < σ₂.toRank d) :
    encodePrefix σ₁ d < encodePrefix σ₂ d := by
  cases d with
  | zero => exact hlt
  | succ k =>
      simp only [encodePrefix]
      have heq := encodePrefix_eq_of_agree (σ₁ := σ₁) (σ₂ := σ₂) (d := k)
        (fun j hj => hagree j (by omega))
      rw [heq]
      omega

theorem encodePrefix_le_of_lex_le {D N : Nat} {σ₁ σ₂ : Sig D N} {d : Nat}
    (h : ∀ k ≤ d, encodePrefix σ₁ k ≤ encodePrefix σ₂ k) :
    encodePrefix σ₁ d ≤ encodePrefix σ₂ d :=
  h d le_rfl

/-- Strict monotonicity of `encodePrefix` when lifted across deeper coordinates:
    if `encodePrefix σ₁ k < encodePrefix σ₂ k` then `encodePrefix σ₁ d < encodePrefix σ₂ d`
    for all `d ≥ k`. -/
theorem encodePrefix_lt_mono {D N : Nat} {σ₁ σ₂ : Sig D N} {k d : Nat}
    (hkd : k ≤ d) (hlt : encodePrefix σ₁ k < encodePrefix σ₂ k) :
    encodePrefix σ₁ d < encodePrefix σ₂ d := by
  induction hkd with
  | refl => exact hlt
  | @step m _ ih =>
      simp only [encodePrefix]
      have h1 := σ₁.toRank_lt (m + 1)
      have h2 : 0 ≤ σ₂.toRank (m + 1) := Nat.zero_le _
      have hmul : (encodePrefix σ₁ m + 1) * (N + 2) ≤ encodePrefix σ₂ m * (N + 2) :=
        Nat.mul_le_mul_right (N + 2) ih
      have hadd : (encodePrefix σ₁ m + 1) * (N + 2) = encodePrefix σ₁ m * (N + 2) + (N + 2) :=
        Nat.succ_mul _ _
      omega

/-- Prefix comparison from full encoding: if `encodePrefix σ₁ (D - 1) ≤ encodePrefix σ₂ (D - 1)`
    then for every `k < D`, `encodePrefix σ₁ k ≤ encodePrefix σ₂ k`. -/
theorem encodePrefix_le_of_full_le {D N : Nat} {σ₁ σ₂ : Sig D N} {k d : Nat}
    (hkd : k ≤ d) (hle : encodePrefix σ₁ d ≤ encodePrefix σ₂ d) :
    encodePrefix σ₁ k ≤ encodePrefix σ₂ k := by
  by_contra hgt
  push Not at hgt
  have := encodePrefix_lt_mono hkd hgt
  omega

/-- Full scalar key for a signature `σ : Sig D N` (respecting lexicographic order on all `D` coords). -/
def fullKey {D N : Nat} (σ : Sig D N) : Nat :=
  if D = 0 then 0 else encodePrefix σ (D - 1)

theorem encodePrefix_le_of_fullKey_le {D N : Nat} {σ₁ σ₂ : Sig D N}
    (hle : fullKey σ₁ ≤ fullKey σ₂) {k : Nat} (hk : k < D) :
    encodePrefix σ₁ k ≤ encodePrefix σ₂ k := by
  have hD : D ≠ 0 := by omega
  simp only [fullKey, hD, ↓reduceIte] at hle
  exact encodePrefix_le_of_full_le (by omega) hle

/-- Top signature `topSig`: every coordinate set to `N + 1`. -/
def topSig (D N : Nat) : Sig D N := fun _ => ⟨N + 1, by omega⟩

theorem topSig_toRank (D N k : Nat) : (topSig D N).toRank k = N + 1 := by
  unfold Sig.toRank topSig
  split <;> rfl

/-- Reset a signature `σ` from depth `d` onward (`< d` preserved, `d` set to `v`, `> d` set to `N + 1`). -/
def resetFrom {D N : Nat} (σ : Sig D N) (d : Nat) (v : Fin (N + 2)) : Sig D N :=
  fun k => if k.val < d then σ k else if k.val = d then v else ⟨N + 1, by omega⟩

theorem resetFrom_toRank_lt {D N : Nat} (σ : Sig D N) (d : Nat) (v : Fin (N + 2))
    {k : Nat} (hk : k < d) :
    (resetFrom σ d v).toRank k = σ.toRank k := by
  unfold Sig.toRank resetFrom
  split
  · simp
  · rfl

theorem resetFrom_toRank_eq {D N : Nat} (σ : Sig D N) {d : Nat} (hd : d < D) (v : Fin (N + 2)) :
    (resetFrom σ d v).toRank d = v.val := by
  unfold Sig.toRank resetFrom
  simp only [hd, ↓reduceDIte, lt_self_iff_false, ↓reduceIte]

theorem resetFrom_toRank_gt {D N : Nat} (σ : Sig D N) (d : Nat) (v : Fin (N + 2))
    {k : Nat} (hk : d < k) :
    (resetFrom σ d v).toRank k = N + 1 := by
  unfold Sig.toRank resetFrom
  split
  · have h1 : ¬ k < d := by omega
    have h2 : k ≠ d := by omega
    simp [h1, h2]
  · rfl

/-! ### 3.5 Structural Step Lemmas & Completeness (`Denotes → ∃ strat m, m.Valid`) -/

private theorem addrRootPol_eq_of_sigTable
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (rootPol : Bool) (r : Nat → Nat) (addr : Fin program.nodes.length) :
    addrRootPol program model addr
      ((programSigTable program model rootPol r)[addr.val]'(by
        rw [programSigTable_length]; exact addr.isLt)).pol = rootPol := by
  unfold addrRootPol
  have hpol_indep : ∀ b,
      ((programSigTable program model b r)[addr.val]'(by
        rw [programSigTable_length]; exact addr.isLt)).pol =
      ((programSigTable program model b (fun _ => 0))[addr.val]'(by
        rw [programSigTable_length]; exact addr.isLt)).pol := by
    intro b
    have hi := sigTableAt_pol_depth_indep model.system.toLTS r (fun _ => 0) 0 b
      (program.semanticEnv model) (program.semanticEnv model) program.formula
    have hget := congrArg (fun l => l[addr.val]?) hi
    simp only [List.getElem?_map] at hget
    have hlt1 : addr.val < (sigTableAt model.system.toLTS r 0 b (program.semanticEnv model) program.formula).length := by
      rw [sigTableAt_length, ← program.nodes_length]; exact addr.isLt
    have hlt2 : addr.val < (sigTableAt model.system.toLTS (fun _ => 0) 0 b (program.semanticEnv model) program.formula).length := by
      rw [sigTableAt_length, ← program.nodes_length]; exact addr.isLt
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
    exact hget.1
  rw [hpol_indep rootPol]
  cases rootPol with
  | true => simp
  | false =>
      have hflip := sigTableAt_flip_pol model.system.toLTS (fun _ => 0) 0 true
        (program.semanticEnv model) (program.semanticEnv model) program.formula
      have hget := congrArg (fun l => l[addr.val]?) hflip
      simp only [List.getElem?_map, Bool.not_true] at hget
      have hlt1 : addr.val < (sigTableAt model.system.toLTS (fun _ => 0) 0 false (program.semanticEnv model) program.formula).length := by
        rw [sigTableAt_length, ← program.nodes_length]; exact addr.isLt
      have hlt2 : addr.val < (sigTableAt model.system.toLTS (fun _ => 0) 0 true (program.semanticEnv model) program.formula).length := by
        rw [sigTableAt_length, ← program.nodes_length]; exact addr.isLt
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      change (((sigTableAt model.system.toLTS (fun _ => 0) 0 false (program.semanticEnv model) program.formula)[addr.val]'hlt1).pol ==
        ((sigTableAt model.system.toLTS (fun _ => 0) 0 true (program.semanticEnv model) program.formula)[addr.val]'hlt2).pol) = false
      rw [hget]
      cases ((sigTableAt model.system.toLTS (fun _ => 0) 0 true (program.semanticEnv model) program.formula)[addr.val]'hlt2).pol <;> rfl

private theorem sigTableAt_head_props (lts : LTS State Action) (r : Nat → Nat)
    (depth : Nat) (pol : Bool) {n : Nat} (env : Env State n) (φ : Formula Action n)
    (hpos : fixedPointsPositive φ = true) :
    let h0 : 0 < (sigTableAt lts r depth pol env φ).length := by
      rw [sigTableAt_length]; exact formula_size_positive φ
    let e := (sigTableAt lts r depth pol env φ)[0]'h0
    e.pol = pol ∧ e.depth = depth ∧
      (r depth = Nat.card State + 1 → e.win = exactWin lts pol env φ) := by
  refine ⟨?_, ?_, ?_⟩
  · cases φ with
    | tt | ff | var _ | neg _ | conj _ _ | disj _ _ | diamond _ _ | box _ _ => rfl
    | mu _ | nu _ => cases pol <;> rfl
  · cases φ with
    | tt | ff | var _ | neg _ | conj _ _ | disj _ _ | diamond _ _ | box _ _ => rfl
    | mu _ | nu _ => cases pol <;> rfl
  · intro hr
    exact sigTableAt_head_top lts r depth pol env φ hpos hr

private def InSubtree {n : Nat}
    (lts : LTS State Action) (model : FiniteModel State Action Observation)
    (nodes : List (Node Action Observation))
    (fullTab : (Nat → Nat) → List (SigEntry State))
    (D : Nat)
    (offset depth : Nat) (pol : Bool)
    (refs : Fin n → VariableReference Observation)
    (envFn : (Nat → Nat) → Env State n)
    (φ : Formula Action n) : Prop :=
  -- (A) `nodes` matches `compileAt` on `[offset, offset + φ.size)`
  (∀ j < φ.size,
    nodes[offset + j]? = (compileAt offset depth refs φ)[j]?) ∧
  -- (B) `fullTab r` matches `sigTableAt` on `[offset, offset + φ.size)`
  (∀ r j, j < φ.size →
    (fullTab r)[offset + j]? = (sigTableAt lts r depth pol (envFn r) φ)[j]?) ∧
  -- (C) Every variable reference in `refs` resolves cleanly across all ranks `r`:
  (∀ (idx : Fin n),
    match refs idx with
    | .observation label => ∀ r, envFn r idx = model.observationSet label
    | .binder addr =>
        ∃ kind bdepth child bpol,
          nodes[addr]? = some (.fixedPoint kind bdepth child) ∧
          bdepth < depth ∧ bdepth < D ∧
          (φ.isPositiveIn idx (pol == bpol) = true) ∧
          (∀ r s,
            (if bpol then s ∈ envFn r idx else s ∉ envFn r idx) →
            if kind.atPolarity bpol = .least then
              2 ≤ r bdepth ∧
              ∀ r', (∀ k < bdepth, r' k = r k) → r' bdepth = r bdepth - 1 →
                ∃ be, (fullTab r')[addr]? = some be ∧
                  be.pol = bpol ∧ be.depth = bdepth ∧ be.isEffLeast = true ∧ s ∈ be.win
            else
              ∀ r', (∀ k < bdepth, r' k = r k) →
                ∃ be, (fullTab r')[addr]? = some be ∧
                  be.pol = bpol ∧ be.depth = bdepth ∧ be.isEffLeast = false ∧ s ∈ be.win)) ∧
  -- (D) `envFn r` depends only on `r k` for `k < depth`.
  (∀ r₁ r₂, (∀ k < depth, r₁ k = r₂ k) → envFn r₁ = envFn r₂)

/-- Auxiliary lemma: `InSubtree` descends into the child of `.neg`. -/
private theorem InSubtree.neg_child {n : Nat}
    {lts : LTS State Action} {model : FiniteModel State Action Observation}
    {nodes : List (Node Action Observation)} {fullTab : (Nat → Nat) → List (SigEntry State)}
    {D offset depth : Nat} {pol : Bool} {refs : Fin n → VariableReference Observation}
    {envFn : (Nat → Nat) → Env State n} {c : Formula Action n}
    (h : InSubtree lts model nodes fullTab D offset depth pol refs envFn (.neg c)) :
    InSubtree lts model nodes fullTab D (offset + 1) depth (!pol) refs envFn c := by
  refine ⟨?_, ?_, ?_, h.2.2.2⟩
  · intro j hj
    have h1 := h.1 (j + 1) (by simp [Formula.size]; omega)
    simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro r j hj
    have h1 := h.2.1 r (j + 1) (by simp [Formula.size]; omega)
    simpa [sigTableAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro idx
    have hr := h.2.2.1 idx
    cases hcase : refs idx with
    | observation lab => simpa [hcase] using hr
    | binder addr =>
        rw [hcase] at hr
        obtain ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos, hwin⟩ := hr
        refine ⟨kind, bdepth, child, bpol, hn, hlt, hD, ?_, hwin⟩
        have hbeq : ((!pol) == bpol) = !(pol == bpol) := by cases pol <;> cases bpol <;> rfl
        rw [hbeq]
        simpa [Formula.isPositiveIn] using hpos

/-- Auxiliary lemma: `InSubtree` descends into left and right children of `.conj` / `.disj`. -/
private theorem InSubtree.conj_left {n : Nat}
    {lts : LTS State Action} {model : FiniteModel State Action Observation}
    {nodes : List (Node Action Observation)} {fullTab : (Nat → Nat) → List (SigEntry State)}
    {D offset depth : Nat} {pol : Bool} {refs : Fin n → VariableReference Observation}
    {envFn : (Nat → Nat) → Env State n} {l rf : Formula Action n}
    (h : InSubtree lts model nodes fullTab D offset depth pol refs envFn (.conj l rf)) :
    InSubtree lts model nodes fullTab D (offset + 1) depth pol refs envFn l := by
  refine ⟨?_, ?_, ?_, h.2.2.2⟩
  · intro j hj
    have h1 := h.1 (j + 1) (by simp [Formula.size]; omega)
    have hlen : j < (compileAt (offset + 1) depth refs l).length := by rw [compileAt_length]; exact hj
    simpa [compileAt, List.getElem?_append_left hlen, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro r j hj
    have h1 := h.2.1 r (j + 1) (by simp [Formula.size]; omega)
    have hlen : j < (sigTableAt lts r depth pol (envFn r) l).length := by rw [sigTableAt_length]; exact hj
    simpa [sigTableAt, List.getElem?_append_left hlen, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro idx
    have hr := h.2.2.1 idx
    cases hcase : refs idx with
    | observation lab => simpa [hcase] using hr
    | binder addr =>
        rw [hcase] at hr
        obtain ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos, hwin⟩ := hr
        simp only [Formula.isPositiveIn, Bool.and_eq_true] at hpos
        exact ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos.1, hwin⟩

private theorem InSubtree.conj_right {n : Nat}
    {lts : LTS State Action} {model : FiniteModel State Action Observation}
    {nodes : List (Node Action Observation)} {fullTab : (Nat → Nat) → List (SigEntry State)}
    {D offset depth : Nat} {pol : Bool} {refs : Fin n → VariableReference Observation}
    {envFn : (Nat → Nat) → Env State n} {l rf : Formula Action n}
    (h : InSubtree lts model nodes fullTab D offset depth pol refs envFn (.conj l rf)) :
    InSubtree lts model nodes fullTab D (offset + 1 + l.size) depth pol refs envFn rf := by
  refine ⟨?_, ?_, ?_, h.2.2.2⟩
  · intro j hj
    have h1 := h.1 (l.size + j + 1) (by simp [Formula.size]; omega)
    have hlen : (compileAt (offset + 1) depth refs l).length = l.size := compileAt_length _ _ _ _
    have hge : (compileAt (offset + 1) depth refs l).length ≤ l.size + j := by omega
    have heq : offset + (l.size + j + 1) = offset + 1 + l.size + j := by omega
    rw [heq] at h1
    simp only [compileAt, List.getElem?_cons_succ, List.getElem?_append_right hge, hlen,
      Nat.add_sub_cancel_left] at h1
    exact h1
  · intro r j hj
    have h1 := h.2.1 r (l.size + j + 1) (by simp [Formula.size]; omega)
    have hlen : (sigTableAt lts r depth pol (envFn r) l).length = l.size := sigTableAt_length _ _ _ _ _ _
    have hge : (sigTableAt lts r depth pol (envFn r) l).length ≤ l.size + j := by omega
    have heq : offset + (l.size + j + 1) = offset + 1 + l.size + j := by omega
    rw [heq] at h1
    simp only [sigTableAt, List.getElem?_cons_succ, List.getElem?_append_right hge, hlen,
      Nat.add_sub_cancel_left] at h1
    exact h1
  · intro idx
    have hr := h.2.2.1 idx
    cases hcase : refs idx with
    | observation lab => simpa [hcase] using hr
    | binder addr =>
        rw [hcase] at hr
        obtain ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos, hwin⟩ := hr
        simp only [Formula.isPositiveIn, Bool.and_eq_true] at hpos
        exact ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos.2, hwin⟩

private theorem InSubtree.disj_left {n : Nat}
    {lts : LTS State Action} {model : FiniteModel State Action Observation}
    {nodes : List (Node Action Observation)} {fullTab : (Nat → Nat) → List (SigEntry State)}
    {D offset depth : Nat} {pol : Bool} {refs : Fin n → VariableReference Observation}
    {envFn : (Nat → Nat) → Env State n} {l rf : Formula Action n}
    (h : InSubtree lts model nodes fullTab D offset depth pol refs envFn (.disj l rf)) :
    InSubtree lts model nodes fullTab D (offset + 1) depth pol refs envFn l := by
  refine ⟨?_, ?_, ?_, h.2.2.2⟩
  · intro j hj
    have h1 := h.1 (j + 1) (by simp [Formula.size]; omega)
    have hlen : j < (compileAt (offset + 1) depth refs l).length := by rw [compileAt_length]; exact hj
    simpa [compileAt, List.getElem?_append_left hlen, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro r j hj
    have h1 := h.2.1 r (j + 1) (by simp [Formula.size]; omega)
    have hlen : j < (sigTableAt lts r depth pol (envFn r) l).length := by rw [sigTableAt_length]; exact hj
    simpa [sigTableAt, List.getElem?_append_left hlen, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro idx
    have hr := h.2.2.1 idx
    cases hcase : refs idx with
    | observation lab => simpa [hcase] using hr
    | binder addr =>
        rw [hcase] at hr
        obtain ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos, hwin⟩ := hr
        simp only [Formula.isPositiveIn, Bool.and_eq_true] at hpos
        exact ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos.1, hwin⟩

private theorem InSubtree.disj_right {n : Nat}
    {lts : LTS State Action} {model : FiniteModel State Action Observation}
    {nodes : List (Node Action Observation)} {fullTab : (Nat → Nat) → List (SigEntry State)}
    {D offset depth : Nat} {pol : Bool} {refs : Fin n → VariableReference Observation}
    {envFn : (Nat → Nat) → Env State n} {l rf : Formula Action n}
    (h : InSubtree lts model nodes fullTab D offset depth pol refs envFn (.disj l rf)) :
    InSubtree lts model nodes fullTab D (offset + 1 + l.size) depth pol refs envFn rf := by
  refine ⟨?_, ?_, ?_, h.2.2.2⟩
  · intro j hj
    have h1 := h.1 (l.size + j + 1) (by simp [Formula.size]; omega)
    have hlen : (compileAt (offset + 1) depth refs l).length = l.size := compileAt_length _ _ _ _
    have hge : (compileAt (offset + 1) depth refs l).length ≤ l.size + j := by omega
    have heq : offset + (l.size + j + 1) = offset + 1 + l.size + j := by omega
    rw [heq] at h1
    simp only [compileAt, List.getElem?_cons_succ, List.getElem?_append_right hge, hlen,
      Nat.add_sub_cancel_left] at h1
    exact h1
  · intro r j hj
    have h1 := h.2.1 r (l.size + j + 1) (by simp [Formula.size]; omega)
    have hlen : (sigTableAt lts r depth pol (envFn r) l).length = l.size := sigTableAt_length _ _ _ _ _ _
    have hge : (sigTableAt lts r depth pol (envFn r) l).length ≤ l.size + j := by omega
    have heq : offset + (l.size + j + 1) = offset + 1 + l.size + j := by omega
    rw [heq] at h1
    simp only [sigTableAt, List.getElem?_cons_succ, List.getElem?_append_right hge, hlen,
      Nat.add_sub_cancel_left] at h1
    exact h1
  · intro idx
    have hr := h.2.2.1 idx
    cases hcase : refs idx with
    | observation lab => simpa [hcase] using hr
    | binder addr =>
        rw [hcase] at hr
        obtain ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos, hwin⟩ := hr
        simp only [Formula.isPositiveIn, Bool.and_eq_true] at hpos
        exact ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos.2, hwin⟩

private theorem InSubtree.diamond_child {n : Nat}
    {lts : LTS State Action} {model : FiniteModel State Action Observation}
    {nodes : List (Node Action Observation)} {fullTab : (Nat → Nat) → List (SigEntry State)}
    {D offset depth : Nat} {pol : Bool} {refs : Fin n → VariableReference Observation}
    {envFn : (Nat → Nat) → Env State n} {a : Action} {c : Formula Action n}
    (h : InSubtree lts model nodes fullTab D offset depth pol refs envFn (.diamond a c)) :
    InSubtree lts model nodes fullTab D (offset + 1) depth pol refs envFn c := by
  refine ⟨?_, ?_, ?_, h.2.2.2⟩
  · intro j hj
    have h1 := h.1 (j + 1) (by simp [Formula.size]; omega)
    simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro r j hj
    have h1 := h.2.1 r (j + 1) (by simp [Formula.size]; omega)
    simpa [sigTableAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro idx
    have hr := h.2.2.1 idx
    cases hcase : refs idx with
    | observation lab => simpa [hcase] using hr
    | binder addr =>
        rw [hcase] at hr
        obtain ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos, hwin⟩ := hr
        exact ⟨kind, bdepth, child, bpol, hn, hlt, hD, by simpa [Formula.isPositiveIn] using hpos, hwin⟩

private theorem InSubtree.box_child {n : Nat}
    {lts : LTS State Action} {model : FiniteModel State Action Observation}
    {nodes : List (Node Action Observation)} {fullTab : (Nat → Nat) → List (SigEntry State)}
    {D offset depth : Nat} {pol : Bool} {refs : Fin n → VariableReference Observation}
    {envFn : (Nat → Nat) → Env State n} {a : Action} {c : Formula Action n}
    (h : InSubtree lts model nodes fullTab D offset depth pol refs envFn (.box a c)) :
    InSubtree lts model nodes fullTab D (offset + 1) depth pol refs envFn c := by
  refine ⟨?_, ?_, ?_, h.2.2.2⟩
  · intro j hj
    have h1 := h.1 (j + 1) (by simp [Formula.size]; omega)
    simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro r j hj
    have h1 := h.2.1 r (j + 1) (by simp [Formula.size]; omega)
    simpa [sigTableAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro idx
    have hr := h.2.2.1 idx
    cases hcase : refs idx with
    | observation lab => simpa [hcase] using hr
    | binder addr =>
        rw [hcase] at hr
        obtain ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos, hwin⟩ := hr
        exact ⟨kind, bdepth, child, bpol, hn, hlt, hD, by simpa [Formula.isPositiveIn] using hpos, hwin⟩

private theorem InSubtree.mu_body {n : Nat}
    {lts : LTS State Action} {model : FiniteModel State Action Observation}
    {nodes : List (Node Action Observation)} {fullTab : (Nat → Nat) → List (SigEntry State)}
    {D offset depth : Nat} {pol : Bool} {refs : Fin n → VariableReference Observation}
    {envFn : (Nat → Nat) → Env State n} {body : Formula Action (n + 1)}
    (hpos_body : body.isPositive = true) (hdepth_D : depth < D)
    (h : InSubtree lts model nodes fullTab D offset depth pol refs envFn (.mu body)) :
    InSubtree lts model nodes fullTab D (offset + 1) (depth + 1) pol
      (extendVariableReferences refs offset)
      (fun r =>
        if pol then
          (envFn r).extend ((fixedStep lts true (envFn r) body)^[r depth - 1] ∅)
        else
          (envFn r).extend (sat lts (envFn r) (.mu body)))
      body := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have h1 := h.1 (j + 1) (by simp [Formula.size]; omega)
    simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro r j hj
    have h1 := h.2.1 r (j + 1) (by simp [Formula.size]; omega)
    cases pol <;>
      simpa [sigTableAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro idx
    refine Fin.cases ?_ ?_ idx
    · simp only [extendVariableReferences, Fin.cases_zero]
      have hnode0 : nodes[offset]? = some (.fixedPoint .least depth (offset + 1)) := by
        simpa [compileAt] using h.1 0 (by simp [Formula.size])
      refine ⟨.least, depth, offset + 1, pol, hnode0, Nat.lt_succ_self depth, hdepth_D, ?_, ?_⟩
      · simpa [Formula.isPositive] using hpos_body
      · intro r s hs
        cases pol with
        | true =>
            simp only [↓reduceIte, Env.extend, Fin.val_zero, FixedPointKind.atPolarity] at hs ⊢
            have hr_ge2 : 2 ≤ r depth := by
              by_contra hlt
              have h0 : r depth - 1 = 0 := by omega
              rw [h0] at hs; exact hs
            refine ⟨hr_ge2, fun r' hlt_r hr_eq => ?_⟩
            have henv_eq : envFn r' = envFn r := h.2.2.2 r' r hlt_r
            have htab0 := h.2.1 r' 0 (by simp [Formula.size])
            simp only [Nat.add_zero, sigTableAt, ↓reduceIte, List.getElem?_cons_zero] at htab0
            refine ⟨_, htab0, rfl, rfl, rfl, ?_⟩
            rw [henv_eq, hr_eq]
            exact hs
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Env.extend, Fin.val_zero,
              FixedPointKind.atPolarity, FixedPointKind.dual, reduceCtorEq] at hs ⊢
            intro r' hlt_r
            have henv_eq : envFn r' = envFn r := h.2.2.2 r' r hlt_r
            have htab0 := h.2.1 r' 0 (by simp [Formula.size])
            simp only [Nat.add_zero, sigTableAt, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero] at htab0
            refine ⟨_, htab0, rfl, rfl, rfl, ?_⟩
            rw [henv_eq]
            exact hs
    · intro prev
      simp only [extendVariableReferences, Fin.cases_succ]
      have hr := h.2.2.1 prev
      have hext : ∀ r,
          (if pol then (envFn r).extend ((fixedStep lts true (envFn r) body)^[r depth - 1] ∅)
           else (envFn r).extend (sat lts (envFn r) (.mu body))) prev.succ = envFn r prev := by
        intro r; cases pol <;> simp [Env.extend]
      cases hcase : refs prev with
      | observation lab =>
          rw [hcase] at hr; intro r; rw [hext r]; exact hr r
      | binder addr =>
          rw [hcase] at hr
          obtain ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos, hwin⟩ := hr
          refine ⟨kind, bdepth, child, bpol, hn, Nat.lt_succ_of_lt hlt, hD, ?_, ?_⟩
          · simpa [Formula.isPositiveIn] using hpos
          · intro r s hs
            rw [hext r] at hs
            exact hwin r s hs
  · intro r₁ r₂ hagree
    have henv : envFn r₁ = envFn r₂ := h.2.2.2 r₁ r₂ (fun k hk => hagree k (by omega))
    have hrd : r₁ depth = r₂ depth := hagree depth (Nat.lt_succ_self depth)
    cases pol <;> simp [henv, hrd]

private theorem InSubtree.nu_body {n : Nat}
    {lts : LTS State Action} {model : FiniteModel State Action Observation}
    {nodes : List (Node Action Observation)} {fullTab : (Nat → Nat) → List (SigEntry State)}
    {D offset depth : Nat} {pol : Bool} {refs : Fin n → VariableReference Observation}
    {envFn : (Nat → Nat) → Env State n} {body : Formula Action (n + 1)}
    (hpos_body : body.isPositive = true) (hdepth_D : depth < D)
    (h : InSubtree lts model nodes fullTab D offset depth pol refs envFn (.nu body)) :
    InSubtree lts model nodes fullTab D (offset + 1) (depth + 1) pol
      (extendVariableReferences refs offset)
      (fun r =>
        if pol then
          (envFn r).extend (sat lts (envFn r) (.nu body))
        else
          (envFn r).extend (((fixedStep lts false (envFn r) body)^[r depth - 1] ∅)ᶜ))
      body := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have h1 := h.1 (j + 1) (by simp [Formula.size]; omega)
    simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro r j hj
    have h1 := h.2.1 r (j + 1) (by simp [Formula.size]; omega)
    cases pol <;>
      simpa [sigTableAt, Nat.add_assoc, Nat.add_comm 1 j] using h1
  · intro idx
    refine Fin.cases ?_ ?_ idx
    · simp only [extendVariableReferences, Fin.cases_zero]
      have hnode0 : nodes[offset]? = some (.fixedPoint .greatest depth (offset + 1)) := by
        simpa [compileAt] using h.1 0 (by simp [Formula.size])
      refine ⟨.greatest, depth, offset + 1, pol, hnode0, Nat.lt_succ_self depth, hdepth_D, ?_, ?_⟩
      · simpa [Formula.isPositive] using hpos_body
      · intro r s hs
        cases pol with
        | true =>
            simp only [↓reduceIte, Env.extend, Fin.val_zero,
              FixedPointKind.atPolarity, reduceCtorEq] at hs ⊢
            intro r' hlt_r
            have henv_eq : envFn r' = envFn r := h.2.2.2 r' r hlt_r
            have htab0 := h.2.1 r' 0 (by simp [Formula.size])
            simp only [Nat.add_zero, sigTableAt, ↓reduceIte, List.getElem?_cons_zero] at htab0
            refine ⟨_, htab0, rfl, rfl, rfl, ?_⟩
            rw [henv_eq]
            exact hs
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Env.extend, Fin.val_zero,
              FixedPointKind.atPolarity, FixedPointKind.dual] at hs ⊢
            have hs' : s ∈ (fixedStep lts false (envFn r) body)^[r depth - 1] ∅ := by
              simpa using hs
            have hr_ge2 : 2 ≤ r depth := by
              by_contra hlt
              have h0 : r depth - 1 = 0 := by omega
              rw [h0] at hs'; exact hs'
            refine ⟨hr_ge2, fun r' hlt_r hr_eq => ?_⟩
            have henv_eq : envFn r' = envFn r := h.2.2.2 r' r hlt_r
            have htab0 := h.2.1 r' 0 (by simp [Formula.size])
            simp only [Nat.add_zero, sigTableAt, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero] at htab0
            refine ⟨_, htab0, rfl, rfl, rfl, ?_⟩
            rw [henv_eq, hr_eq]
            exact hs'
    · intro prev
      simp only [extendVariableReferences, Fin.cases_succ]
      have hr := h.2.2.1 prev
      have hext : ∀ r,
          (if pol then (envFn r).extend (sat lts (envFn r) (.nu body))
           else (envFn r).extend (((fixedStep lts false (envFn r) body)^[r depth - 1] ∅)ᶜ)) prev.succ =
          envFn r prev := by
        intro r; cases pol <;> simp [Env.extend]
      cases hcase : refs prev with
      | observation lab =>
          rw [hcase] at hr; intro r; rw [hext r]; exact hr r
      | binder addr =>
          rw [hcase] at hr
          obtain ⟨kind, bdepth, child, bpol, hn, hlt, hD, hpos, hwin⟩ := hr
          refine ⟨kind, bdepth, child, bpol, hn, Nat.lt_succ_of_lt hlt, hD, ?_, ?_⟩
          · simpa [Formula.isPositiveIn] using hpos
          · intro r s hs
            rw [hext r] at hs
            exact hwin r s hs
  · intro r₁ r₂ hagree
    have henv : envFn r₁ = envFn r₂ := h.2.2.2 r₁ r₂ (fun k hk => hagree k (by omega))
    have hrd : r₁ depth = r₂ depth := hagree depth (Nat.lt_succ_self depth)
    cases pol <;> simp [henv, hrd]

variable [DecidableEq State]

/-- **Core Structural Induction Lemma**:
    For every compiled position `pos` inside `φ`, `pos` obeys the exact signature
    transition rules at every verifier and every falsifier edge. -/
private theorem subtree_sig_step
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (rootPol : Bool)
    {n : Nat} (offset depth : Nat) (pol : Bool)
    (refs : Fin n → VariableReference Observation)
    (envFn : (Nat → Nat) → Env State n)
    (φ : Formula Action n)
    (hpos : fixedPointsPositive φ = true)
    (hdepth_bound : depth + φ.altDepth ≤ program.formula.altDepth)
    (hsub : InSubtree model.system.toLTS model program.nodes
      (programSigTable program model rootPol) program.formula.altDepth
      offset depth pol refs envFn φ) :
    let N := Nat.card State
    let D := program.formula.altDepth
    let M := N + 1
    ∀ (j : Nat) (_hj : j < φ.size) (haddr : offset + j < program.nodes.length)
      (s : State) (σ : Sig D N),
      let e := (programSigTable program model rootPol σ.toRank)[offset + j]'(by
        rw [programSigTable_length]; exact haddr)
      let src : Position State Action Observation program := ⟨s, ⟨offset + j, haddr⟩, e.pol⟩
      (∀ k, e.depth + (if e.isEffLeast then 1 else 0) ≤ k → σ.toRank k = M) →
      s ∈ e.win →
      -- 1. Priority bound: terminals & dead modalities have priority 0, and every odd priority
      --    on an active position is `2 * (D - 1 - d0) + 1` for some `d0 < D`.
      (program.gamePriority model src = 0 ∨
        ∃ d0 < D,
          program.gamePriority model src = 2 * (D - 1 - d0) + 1 ∨
          program.gamePriority model src = 2 * (D - 1 - d0) + 2) ∧
      -- 2. Verifier and falsifier step laws:
      ((program.gameOwner src = .verifier →
          ∃ (tgt : Position State Action Observation program) (σ' : Sig D N),
            program.gameEdge model src tgt = true ∧
            let et := (programSigTable program model rootPol σ'.toRank)[tgt.address.val]'(by
              rw [programSigTable_length]; exact tgt.address.isLt)
            tgt.polarity = et.pol ∧
            (∀ k, et.depth + (if et.isEffLeast then 1 else 0) ≤ k → σ'.toRank k = M) ∧
            tgt.state ∈ et.win ∧
            (∀ d0 : Nat, d0 < D →
              program.gamePriority model src ≤ 2 * (D - 1 - d0) + 1 →
              encodePrefix σ' d0 ≤ encodePrefix σ d0 ∧
              (program.gamePriority model src = 2 * (D - 1 - d0) + 1 →
                encodePrefix σ' d0 < encodePrefix σ d0))) ∧
       (program.gameOwner src = .falsifier →
          ∀ (tgt : Position State Action Observation program),
            program.gameEdge model src tgt = true →
            ∃ (σ' : Sig D N),
              let et := (programSigTable program model rootPol σ'.toRank)[tgt.address.val]'(by
                rw [programSigTable_length]; exact tgt.address.isLt)
              tgt.polarity = et.pol ∧
              (∀ k, et.depth + (if et.isEffLeast then 1 else 0) ≤ k → σ'.toRank k = M) ∧
              tgt.state ∈ et.win ∧
              (∀ d0 : Nat, d0 < D →
                program.gamePriority model src ≤ 2 * (D - 1 - d0) + 1 →
                encodePrefix σ' d0 ≤ encodePrefix σ d0 ∧
                (program.gamePriority model src = 2 * (D - 1 - d0) + 1 →
                  encodePrefix σ' d0 < encodePrefix σ d0)))) := by
  induction φ generalizing offset depth pol with
  | tt =>
      intro N D M j hj haddr s σ e src hpad hwin
      have hj0 : j = 0 := by simp [Formula.size] at hj; omega
      subst hj0
      have hnode : program.nodeAt src = .truth true := by
        have h1 := hsub.1 0 (by simp [Formula.size])
        simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
        unfold Program.nodeAt; rw [List.get_eq_getElem]
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
      have hentry : e = ⟨pol, depth, false, exactWin model.system.toLTS pol (envFn σ.toRank) .tt⟩ := by
        have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
        simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h1
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
      have hpol_true : e.pol = true := by
        rw [hentry] at hwin ⊢
        cases pol with | true => rfl | false => exact False.elim (hwin trivial)
      have hprio0 : program.gamePriority model src = 0 := by
        unfold Program.gamePriority; rw [hnode]; simp [Program.terminalWins, src, hpol_true]
      refine ⟨Or.inl hprio0, ?_, ?_⟩
      · intro _
        refine ⟨src, σ, by unfold Program.gameEdge; rw [hnode]; simp, rfl, hpad, hwin, ?_⟩
        intro d0 _ _; exact ⟨le_rfl, fun hp => by omega⟩
      · intro hfal; unfold Program.gameOwner at hfal; rw [hnode] at hfal; cases hfal
  | ff =>
      intro N D M j hj haddr s σ e src hpad hwin
      have hj0 : j = 0 := by simp [Formula.size] at hj; omega
      subst hj0
      have hnode : program.nodeAt src = .truth false := by
        have h1 := hsub.1 0 (by simp [Formula.size])
        simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
        unfold Program.nodeAt; rw [List.get_eq_getElem]
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
      have hentry : e = ⟨pol, depth, false, exactWin model.system.toLTS pol (envFn σ.toRank) .ff⟩ := by
        have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
        simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h1
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
      have hpol_false : e.pol = false := by
        rw [hentry] at hwin ⊢
        cases pol with | false => rfl | true => simp [exactWin, sat, satisfies] at hwin
      have hprio0 : program.gamePriority model src = 0 := by
        unfold Program.gamePriority; rw [hnode]; simp [Program.terminalWins, src, hpol_false]
      refine ⟨Or.inl hprio0, ?_, ?_⟩
      · intro _
        refine ⟨src, σ, by unfold Program.gameEdge; rw [hnode]; simp, rfl, hpad, hwin, ?_⟩
        intro d0 _ _; exact ⟨le_rfl, fun hp => by omega⟩
      · intro hfal; unfold Program.gameOwner at hfal; rw [hnode] at hfal; cases hfal
  | var idx =>
      intro N D M j hj haddr s σ e src hpad hwin
      have hj0 : j = 0 := by simp [Formula.size] at hj; omega
      subst hj0
      have hentry : e = ⟨pol, depth, false, exactWin model.system.toLTS pol (envFn σ.toRank) (.var idx)⟩ := by
        have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
        simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h1
        exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
      have href := hsub.2.2.1 idx
      cases hcase : refs idx with
      | observation label =>
          rw [hcase] at href
          have hnode : program.nodeAt src = .observation label := by
            have h1 := hsub.1 0 (by simp [Formula.size])
            simp only [Nat.add_zero, compileAt, hcase, List.getElem?_cons_zero] at h1
            unfold Program.nodeAt; rw [List.get_eq_getElem]
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
          have htw : Program.terminalWins (model.holds s label) e.pol = true := by
            rw [hentry] at hwin ⊢
            simp only [exactWin, sat, satisfies, href] at hwin
            unfold FiniteModel.observationSet at hwin
            cases pol <;> cases hh : model.holds s label <;>
              simp [Program.terminalWins, hh] at hwin ⊢
          have hprio0 : program.gamePriority model src = 0 := by
            unfold Program.gamePriority; rw [hnode]; simp [src, htw]
          refine ⟨Or.inl hprio0, ?_, ?_⟩
          · intro _
            refine ⟨src, σ, by unfold Program.gameEdge; rw [hnode]; simp, rfl, hpad, hwin, ?_⟩
            intro d0 _ _; exact ⟨le_rfl, fun hp => by omega⟩
          · intro hfal; unfold Program.gameOwner at hfal; rw [hnode] at hfal; cases hfal
      | binder binderAddr =>
          rw [hcase] at href
          obtain ⟨kind, bdepth, child, bpol, hbind_node, hbdepth_lt, hbdepth_D, hpos_in, hbind_win⟩ := href
          have hpol_eq : pol = bpol := by
            simp only [Formula.isPositiveIn, ne_eq, not_true_eq_false, decide_false,
              Bool.false_or, beq_iff_eq] at hpos_in
            exact hpos_in
          subst hpol_eq
          have hnode : program.nodeAt src = .variable binderAddr := by
            have h1 := hsub.1 0 (by simp [Formula.size])
            simp only [Nat.add_zero, compileAt, hcase, List.getElem?_cons_zero] at h1
            unfold Program.nodeAt; rw [List.get_eq_getElem]
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
          have haddr_lt : binderAddr < program.nodes.length :=
            (List.getElem?_eq_some_iff.mp hbind_node).1
          let tgt : Position State Action Observation program := ⟨s, ⟨binderAddr, haddr_lt⟩, pol⟩
          have hedge : program.gameEdge model src tgt = true := by
            unfold Program.gameEdge; rw [hnode]
            simp [Program.sameStateAndPolarity, Program.addressIs, src, tgt, hentry]
          have hprio_src : program.gamePriority model src =
              Program.binderPriority (D - 1) kind bdepth pol := by
            unfold Program.gamePriority; rw [hnode]; dsimp only; rw [hbind_node]
            simp [src, hentry, D]
          have hmem_env : if pol then s ∈ envFn σ.toRank idx else s ∉ envFn σ.toRank idx := by
            rw [hentry] at hwin
            cases pol <;> simpa [exactWin, sat, satisfies] using hwin
          have hbw := hbind_win σ.toRank s hmem_env
          have hprio_form : program.gamePriority model src = 0 ∨
              ∃ d0 < D, program.gamePriority model src = 2 * (D - 1 - d0) + 1 ∨
                program.gamePriority model src = 2 * (D - 1 - d0) + 2 := by
            right; refine ⟨bdepth, hbdepth_D, ?_⟩
            rw [hprio_src]; unfold Program.binderPriority
            cases kind.atPolarity pol <;> simp
          refine ⟨hprio_form, ?_, ?_⟩
          · intro _
            by_cases hleast : kind.atPolarity pol = .least
            · simp only [hleast, ↓reduceIte] at hbw
              obtain ⟨hr_ge2, hlookup⟩ := hbw
              let v_dec : Fin (N + 2) := ⟨σ.toRank bdepth - 1, by
                have := σ.toRank_lt bdepth; omega⟩
              let σ' : Sig D N := resetFrom σ bdepth v_dec
              have hr'_lt : ∀ k < bdepth, σ'.toRank k = σ.toRank k :=
                fun k hk => resetFrom_toRank_lt σ bdepth v_dec hk
              have hr'_eq : σ'.toRank bdepth = σ.toRank bdepth - 1 :=
                resetFrom_toRank_eq σ hbdepth_D v_dec
              obtain ⟨be, hbe_eq, hbe_pol, hbe_depth, hbe_least, hs_be⟩ :=
                hlookup σ'.toRank hr'_lt hr'_eq
              have het_eq : (programSigTable program model rootPol σ'.toRank)[binderAddr]'(by
                  rw [programSigTable_length]; exact haddr_lt) = be :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hbe_eq)
              refine ⟨tgt, σ', hedge, ?_, ?_, ?_, ?_⟩
              · change pol = _; rw [het_eq, hbe_pol]
              · intro k hk
                rw [het_eq, hbe_depth, hbe_least] at hk
                simp only [↓reduceIte] at hk
                exact resetFrom_toRank_gt σ bdepth v_dec (by omega)
              · change s ∈ _; rw [het_eq]; exact hs_be
              · intro d0 hd0 hle
                have hps : program.gamePriority model src = 2 * (D - 1 - bdepth) + 1 := by
                  rw [hprio_src, Program.binderPriority, hleast]
                rw [hps] at hle ⊢
                have hd_le : d0 ≤ bdepth := by omega
                by_cases hlt_d : d0 < bdepth
                · have heq := encodePrefix_eq_of_agree (σ₁ := σ') (σ₂ := σ) (d := d0)
                    (fun k hk => hr'_lt k (by omega))
                  refine ⟨le_of_eq heq, fun heqp => by omega⟩
                · have hd_eq : d0 = bdepth := by omega
                  subst hd_eq
                  have hlt_enc : encodePrefix σ' d0 < encodePrefix σ d0 :=
                    encodePrefix_lt_of_prefix_lt hr'_lt (by omega)
                  exact ⟨le_of_lt hlt_enc, fun _ => hlt_enc⟩
            · have hgreatest : kind.atPolarity pol = .greatest := by
                cases hkp : kind.atPolarity pol with
                | least => exact absurd hkp hleast
                | greatest => rfl
              simp only [hleast, ↓reduceIte] at hbw
              let σ' : Sig D N := resetFrom σ bdepth ⟨M, by omega⟩
              have hr'_lt : ∀ k < bdepth, σ'.toRank k = σ.toRank k :=
                fun k hk => resetFrom_toRank_lt σ bdepth ⟨M, by omega⟩ hk
              obtain ⟨be, hbe_eq, hbe_pol, hbe_depth, hbe_least, hs_be⟩ :=
                hbw σ'.toRank hr'_lt
              have het_eq : (programSigTable program model rootPol σ'.toRank)[binderAddr]'(by
                  rw [programSigTable_length]; exact haddr_lt) = be :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hbe_eq)
              refine ⟨tgt, σ', hedge, ?_, ?_, ?_, ?_⟩
              · change pol = _; rw [het_eq, hbe_pol]
              · intro k hk
                rw [het_eq, hbe_depth, hbe_least] at hk
                simp only [Bool.false_eq_true, ↓reduceIte] at hk
                by_cases hkeq : k = bdepth
                · subst hkeq; exact resetFrom_toRank_eq σ hbdepth_D ⟨M, by omega⟩
                · exact resetFrom_toRank_gt σ bdepth ⟨M, by omega⟩ (by omega)
              · change s ∈ _; rw [het_eq]; exact hs_be
              · intro d0 hd0 hle
                have hps : program.gamePriority model src = 2 * (D - 1 - bdepth) + 2 := by
                  rw [hprio_src, Program.binderPriority, hgreatest]
                rw [hps] at hle ⊢
                have hlt_d : d0 < bdepth := by omega
                have heq := encodePrefix_eq_of_agree (σ₁ := σ') (σ₂ := σ) (d := d0)
                  (fun k hk => hr'_lt k (by omega))
                exact ⟨le_of_eq heq, fun heqp => by omega⟩
          · intro hfal; unfold Program.gameOwner at hfal; rw [hnode] at hfal; cases hfal
  | neg c ih =>
      intro N D M j hj haddr s σ e src hpad hwin
      simp only [fixedPointsPositive] at hpos
      simp only [Formula.altDepth] at hdepth_bound
      cases j with
      | zero =>
          have hnode : program.nodeAt src = .negation (offset + 1) := by
            have h1 := hsub.1 0 (by simp [Formula.size])
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            unfold Program.nodeAt; rw [List.get_eq_getElem]
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
          have hentry : e = ⟨pol, depth, false, exactWin model.system.toLTS pol (envFn σ.toRank) (.neg c)⟩ := by
            have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
          have hprio0 : program.gamePriority model src = 0 := by
            unfold Program.gamePriority; rw [hnode]
          have hclt : offset + 1 < program.nodes.length :=
            program.target_lt_nodes_length src (offset + 1) (by simp [hnode, Node.targets])
          have hsub_c := hsub.neg_child
          have h0c : 0 < (sigTableAt model.system.toLTS σ.toRank depth (!pol) (envFn σ.toRank) c).length := by
            rw [sigTableAt_length]; exact formula_size_positive c
          have hce_eq : (programSigTable program model rootPol σ.toRank)[offset + 1]'(by
              rw [programSigTable_length]; exact hclt) =
              (sigTableAt model.system.toLTS σ.toRank depth (!pol) (envFn σ.toRank) c)[0]'h0c := by
            have h1 := hsub_c.2.1 σ.toRank 0 (formula_size_positive c)
            simp only [Nat.add_zero] at h1
            exact Option.some.inj (by
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h0c]; exact h1)
          have ⟨hc_pol, hc_depth, hc_win⟩ :=
            sigTableAt_head_props model.system.toLTS σ.toRank depth (!pol) (envFn σ.toRank) c hpos
          have hr_top : σ.toRank depth = M :=
            hpad depth (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          let tgt : Position State Action Observation program := ⟨s, ⟨offset + 1, hclt⟩, !pol⟩
          refine ⟨Or.inl hprio0, ?_, ?_⟩
          · intro _
            refine ⟨tgt, σ, ?_, ?_, ?_, ?_, ?_⟩
            · unfold Program.gameEdge; rw [hnode]
              simp [Program.toggledStateAndPolarity, Program.addressIs, src, tgt, hentry]
            · change (!pol) = _; rw [hce_eq]; exact hc_pol.symm
            · intro k hk
              rw [hce_eq, hc_depth] at hk
              exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
            · change s ∈ _; rw [hce_eq, hc_win hr_top]
              rw [hentry] at hwin
              cases pol <;> simpa [exactWin, sat, satisfies] using hwin
            · intro d0 _ _; exact ⟨le_rfl, fun hp => by omega⟩
          · intro hfal; unfold Program.gameOwner at hfal; rw [hnode] at hfal; cases hfal
      | succ j' =>
          have hj' : j' < c.size := by simp [Formula.size] at hj; omega
          have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
          dsimp only [e, src] at hpad hwin ⊢
          simpa only [hadd] using
            ih (offset + 1) depth (!pol) refs envFn hpos hdepth_bound hsub.neg_child j' hj'
              (by omega) s σ (by simpa only [hadd] using hpad) (by simpa only [hadd] using hwin)
  | conj l rf ihl ihr =>
      intro N D M j hj haddr s σ e src hpad hwin
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      simp only [Formula.altDepth] at hdepth_bound
      cases j with
      | zero =>
          have hnode : program.nodeAt src = .conjunction (offset + 1) (offset + 1 + l.size) := by
            have h1 := hsub.1 0 (by simp [Formula.size])
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            unfold Program.nodeAt; rw [List.get_eq_getElem]
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
          have hentry : e = ⟨pol, depth, false, exactWin model.system.toLTS pol (envFn σ.toRank) (.conj l rf)⟩ := by
            have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
          have hprio0 : program.gamePriority model src = 0 := by
            unfold Program.gamePriority; rw [hnode]
          have hllt : offset + 1 < program.nodes.length :=
            program.target_lt_nodes_length src (offset + 1) (by simp [hnode, Node.targets])
          have hrlt : offset + 1 + l.size < program.nodes.length :=
            program.target_lt_nodes_length src (offset + 1 + l.size) (by simp [hnode, Node.targets])
          have hsub_l := hsub.conj_left
          have hsub_r := hsub.conj_right
          have h0l : 0 < (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) l).length := by
            rw [sigTableAt_length]; exact formula_size_positive l
          have h0r : 0 < (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) rf).length := by
            rw [sigTableAt_length]; exact formula_size_positive rf
          have hle_eq : (programSigTable program model rootPol σ.toRank)[offset + 1]'(by
              rw [programSigTable_length]; exact hllt) =
              (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) l)[0]'h0l := by
            have h1 := hsub_l.2.1 σ.toRank 0 (formula_size_positive l)
            simp only [Nat.add_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h0l]; exact h1)
          have hre_eq : (programSigTable program model rootPol σ.toRank)[offset + 1 + l.size]'(by
              rw [programSigTable_length]; exact hrlt) =
              (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) rf)[0]'h0r := by
            have h1 := hsub_r.2.1 σ.toRank 0 (formula_size_positive rf)
            simp only [Nat.add_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h0r]; exact h1)
          have ⟨hl_pol, hl_depth, hl_win⟩ :=
            sigTableAt_head_props model.system.toLTS σ.toRank depth pol (envFn σ.toRank) l hpos.1
          have ⟨hr_pol, hr_depth, hr_win⟩ :=
            sigTableAt_head_props model.system.toLTS σ.toRank depth pol (envFn σ.toRank) rf hpos.2
          have hr_top : σ.toRank depth = M :=
            hpad depth (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          refine ⟨Or.inl hprio0, ?_, ?_⟩
          · intro hver
            -- `conjunction` is verifier-owned iff `pol = false`.
            have hpol_f : pol = false := by
              unfold Program.gameOwner at hver; rw [hnode] at hver
              simp only [Program.ownerForChoice, src, hentry] at hver
              cases pol <;> simp at hver ⊢
            subst hpol_f
            rw [hentry] at hwin
            simp only [exactWin, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
              sat, satisfies, Set.mem_ofPred_eq, not_and_or] at hwin
            rcases hwin with hnl | hnr
            · let tgt : Position State Action Observation program := ⟨s, ⟨offset + 1, hllt⟩, false⟩
              refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · unfold Program.gameEdge; rw [hnode]
                simp [Program.sameStateAndPolarity, Program.addressIs, src, tgt, hentry]
              · change false = _; rw [hle_eq]; exact hl_pol.symm
              · intro k hk; rw [hle_eq, hl_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · change s ∈ _; rw [hle_eq, hl_win hr_top]; exact hnl
            · let tgt : Position State Action Observation program := ⟨s, ⟨offset + 1 + l.size, hrlt⟩, false⟩
              refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · unfold Program.gameEdge; rw [hnode]
                simp [Program.sameStateAndPolarity, Program.addressIs, src, tgt, hentry]
              · change false = _; rw [hre_eq]; exact hr_pol.symm
              · intro k hk; rw [hre_eq, hr_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · change s ∈ _; rw [hre_eq, hr_win hr_top]; exact hnr
          · intro hfal tgt hedge
            have hpol_t : pol = true := by
              unfold Program.gameOwner at hfal; rw [hnode] at hfal
              simp only [Program.ownerForChoice, src, hentry] at hfal
              cases pol <;> simp at hfal ⊢
            subst hpol_t
            rw [hentry] at hwin
            simp only [exactWin, ↓reduceIte, sat, satisfies, Set.mem_ofPred_eq] at hwin
            unfold Program.gameEdge at hedge; rw [hnode] at hedge
            simp only [Program.sameStateAndPolarity, Program.addressIs,
              Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, src, hentry] at hedge
            rcases hedge with ⟨⟨hst, htp⟩, haddr_l | haddr_r⟩
            · refine ⟨σ, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · simp only [haddr_l, hle_eq, hl_pol, htp]
              · intro k hk; simp only [haddr_l, hle_eq, hl_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · simp only [haddr_l, hle_eq, hl_win hr_top, hst]; exact hwin.1
            · refine ⟨σ, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · simp only [haddr_r, hre_eq, hr_pol, htp]
              · intro k hk; simp only [haddr_r, hre_eq, hr_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · simp only [haddr_r, hre_eq, hr_win hr_top, hst]; exact hwin.2
      | succ j' =>
          dsimp only [e, src] at hpad hwin ⊢
          by_cases hjl : j' < l.size
          · have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            simpa only [hadd] using
              ihl (offset + 1) depth pol refs envFn hpos.1 (by omega) hsub.conj_left j' hjl
                (by omega) s σ (by simpa only [hadd] using hpad) (by simpa only [hadd] using hwin)
          · have hjr : j' - l.size < rf.size := by simp [Formula.size] at hj; omega
            have hadd : offset + (j' + 1) = (offset + 1 + l.size) + (j' - l.size) := by omega
            simpa only [hadd] using
              ihr (offset + 1 + l.size) depth pol refs envFn hpos.2 (by omega) hsub.conj_right
                (j' - l.size) hjr (by omega) s σ
                (by simpa only [hadd] using hpad) (by simpa only [hadd] using hwin)
  | disj l rf ihl ihr =>
      intro N D M j hj haddr s σ e src hpad hwin
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      simp only [Formula.altDepth] at hdepth_bound
      cases j with
      | zero =>
          have hnode : program.nodeAt src = .disjunction (offset + 1) (offset + 1 + l.size) := by
            have h1 := hsub.1 0 (by simp [Formula.size])
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            unfold Program.nodeAt; rw [List.get_eq_getElem]
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
          have hentry : e = ⟨pol, depth, false, exactWin model.system.toLTS pol (envFn σ.toRank) (.disj l rf)⟩ := by
            have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
          have hprio0 : program.gamePriority model src = 0 := by
            unfold Program.gamePriority; rw [hnode]
          have hllt : offset + 1 < program.nodes.length :=
            program.target_lt_nodes_length src (offset + 1) (by simp [hnode, Node.targets])
          have hrlt : offset + 1 + l.size < program.nodes.length :=
            program.target_lt_nodes_length src (offset + 1 + l.size) (by simp [hnode, Node.targets])
          have hsub_l := hsub.disj_left
          have hsub_r := hsub.disj_right
          have h0l : 0 < (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) l).length := by
            rw [sigTableAt_length]; exact formula_size_positive l
          have h0r : 0 < (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) rf).length := by
            rw [sigTableAt_length]; exact formula_size_positive rf
          have hle_eq : (programSigTable program model rootPol σ.toRank)[offset + 1]'(by
              rw [programSigTable_length]; exact hllt) =
              (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) l)[0]'h0l := by
            have h1 := hsub_l.2.1 σ.toRank 0 (formula_size_positive l)
            simp only [Nat.add_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h0l]; exact h1)
          have hre_eq : (programSigTable program model rootPol σ.toRank)[offset + 1 + l.size]'(by
              rw [programSigTable_length]; exact hrlt) =
              (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) rf)[0]'h0r := by
            have h1 := hsub_r.2.1 σ.toRank 0 (formula_size_positive rf)
            simp only [Nat.add_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h0r]; exact h1)
          have ⟨hl_pol, hl_depth, hl_win⟩ :=
            sigTableAt_head_props model.system.toLTS σ.toRank depth pol (envFn σ.toRank) l hpos.1
          have ⟨hr_pol, hr_depth, hr_win⟩ :=
            sigTableAt_head_props model.system.toLTS σ.toRank depth pol (envFn σ.toRank) rf hpos.2
          have hr_top : σ.toRank depth = M :=
            hpad depth (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          refine ⟨Or.inl hprio0, ?_, ?_⟩
          · intro hver
            have hpol_t : pol = true := by
              unfold Program.gameOwner at hver; rw [hnode] at hver
              simp only [Program.ownerForChoice, src, hentry] at hver
              cases pol <;> simp at hver ⊢
            subst hpol_t
            rw [hentry] at hwin
            simp only [exactWin, ↓reduceIte, sat, satisfies, Set.mem_ofPred_eq] at hwin
            rcases hwin with hl | hr
            · let tgt : Position State Action Observation program := ⟨s, ⟨offset + 1, hllt⟩, true⟩
              refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · unfold Program.gameEdge; rw [hnode]
                simp [Program.sameStateAndPolarity, Program.addressIs, src, tgt, hentry]
              · change true = _; rw [hle_eq]; exact hl_pol.symm
              · intro k hk; rw [hle_eq, hl_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · change s ∈ _; rw [hle_eq, hl_win hr_top]; exact hl
            · let tgt : Position State Action Observation program := ⟨s, ⟨offset + 1 + l.size, hrlt⟩, true⟩
              refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · unfold Program.gameEdge; rw [hnode]
                simp [Program.sameStateAndPolarity, Program.addressIs, src, tgt, hentry]
              · change true = _; rw [hre_eq]; exact hr_pol.symm
              · intro k hk; rw [hre_eq, hr_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · change s ∈ _; rw [hre_eq, hr_win hr_top]; exact hr
          · intro hfal tgt hedge
            have hpol_f : pol = false := by
              unfold Program.gameOwner at hfal; rw [hnode] at hfal
              simp only [Program.ownerForChoice, src, hentry] at hfal
              cases pol <;> simp at hfal ⊢
            subst hpol_f
            rw [hentry] at hwin
            simp only [exactWin, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
              sat, satisfies, Set.mem_ofPred_eq, not_or] at hwin
            unfold Program.gameEdge at hedge; rw [hnode] at hedge
            simp only [Program.sameStateAndPolarity, Program.addressIs,
              Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, src, hentry] at hedge
            rcases hedge with ⟨⟨hst, htp⟩, haddr_l | haddr_r⟩
            · refine ⟨σ, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · simp only [haddr_l, hle_eq, hl_pol, htp]
              · intro k hk; simp only [haddr_l, hle_eq, hl_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · simp only [haddr_l, hle_eq, hl_win hr_top, hst]; exact hwin.1
            · refine ⟨σ, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · simp only [haddr_r, hre_eq, hr_pol, htp]
              · intro k hk; simp only [haddr_r, hre_eq, hr_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · simp only [haddr_r, hre_eq, hr_win hr_top, hst]; exact hwin.2
      | succ j' =>
          dsimp only [e, src] at hpad hwin ⊢
          by_cases hjl : j' < l.size
          · have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            simpa only [hadd] using
              ihl (offset + 1) depth pol refs envFn hpos.1 (by omega) hsub.disj_left j' hjl
                (by omega) s σ (by simpa only [hadd] using hpad) (by simpa only [hadd] using hwin)
          · have hjr : j' - l.size < rf.size := by simp [Formula.size] at hj; omega
            have hadd : offset + (j' + 1) = (offset + 1 + l.size) + (j' - l.size) := by omega
            simpa only [hadd] using
              ihr (offset + 1 + l.size) depth pol refs envFn hpos.2 (by omega) hsub.disj_right
                (j' - l.size) hjr (by omega) s σ
                (by simpa only [hadd] using hpad) (by simpa only [hadd] using hwin)
  | diamond a c ih =>
      intro N D M j hj haddr s σ e src hpad hwin
      simp only [fixedPointsPositive] at hpos
      simp only [Formula.altDepth] at hdepth_bound
      cases j with
      | zero =>
          have hnode : program.nodeAt src = .diamond a (offset + 1) := by
            have h1 := hsub.1 0 (by simp [Formula.size])
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            unfold Program.nodeAt; rw [List.get_eq_getElem]
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
          have hentry : e = ⟨pol, depth, false, exactWin model.system.toLTS pol (envFn σ.toRank) (.diamond a c)⟩ := by
            have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
          have hclt : offset + 1 < program.nodes.length :=
            program.target_lt_nodes_length src (offset + 1) (by simp [hnode, Node.targets])
          have hsub_c := hsub.diamond_child
          have h0c : 0 < (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) c).length := by
            rw [sigTableAt_length]; exact formula_size_positive c
          have hce_eq : (programSigTable program model rootPol σ.toRank)[offset + 1]'(by
              rw [programSigTable_length]; exact hclt) =
              (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) c)[0]'h0c := by
            have h1 := hsub_c.2.1 σ.toRank 0 (formula_size_positive c)
            simp only [Nat.add_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h0c]; exact h1)
          have ⟨hc_pol, hc_depth, hc_win⟩ :=
            sigTableAt_head_props model.system.toLTS σ.toRank depth pol (envFn σ.toRank) c hpos
          have hr_top : σ.toRank depth = M :=
            hpad depth (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          have hprio0 : program.gamePriority model src = 0 := by
            unfold Program.gamePriority; rw [hnode]
            by_cases hsuc : model.system.hasSuccessor s a = true
            · simp [src, hsuc]
            · have hnosuc : model.system.hasSuccessor s a = false := Bool.eq_false_of_not_eq_true hsuc
              have hpol_f : pol = false := by
                rw [hentry] at hwin
                cases pol with
                | false => rfl
                | true =>
                    simp only [exactWin, ↓reduceIte, sat, satisfies, Set.mem_ofPred_eq,
                      LTS.successors, FiniteLTS.toLTS] at hwin
                    obtain ⟨t, ht, _⟩ := hwin
                    have := (FiniteLTS.hasSuccessor_eq_false_iff model.system s a).mp hnosuc t
                    rw [ht] at this; cases this
              simp [src, hnosuc, Program.deadModalWins, hentry, hpol_f]
          refine ⟨Or.inl hprio0, ?_, ?_⟩
          · intro hver
            have hpol_t : pol = true := by
              unfold Program.gameOwner at hver; rw [hnode] at hver
              simp only [Program.ownerForChoice, src, hentry] at hver
              cases pol <;> simp at hver ⊢
            subst hpol_t
            rw [hentry] at hwin
            simp only [exactWin, ↓reduceIte, sat, satisfies, Set.mem_ofPred_eq,
              LTS.successors, FiniteLTS.toLTS] at hwin
            obtain ⟨t, ht, htc⟩ := hwin
            have hsuc : model.system.hasSuccessor s a = true :=
              (FiniteLTS.hasSuccessor_eq_true_iff model.system s a).mpr ⟨t, ht⟩
            let tgt : Position State Action Observation program := ⟨t, ⟨offset + 1, hclt⟩, true⟩
            refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
            · unfold Program.gameEdge; rw [hnode]
              simp [Program.modalEdge, src, tgt, hsuc, ht, Program.addressIs, hentry]
            · change true = _; rw [hce_eq]; exact hc_pol.symm
            · intro k hk; rw [hce_eq, hc_depth] at hk
              exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
            · change t ∈ _; rw [hce_eq, hc_win hr_top]; exact htc
          · intro hfal tgt hedge
            have hpol_f : pol = false := by
              unfold Program.gameOwner at hfal; rw [hnode] at hfal
              simp only [Program.ownerForChoice, src, hentry] at hfal
              cases pol <;> simp at hfal ⊢
            subst hpol_f
            have hwin_orig := hwin
            rw [hentry] at hwin
            simp only [exactWin, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
              sat, satisfies, Set.mem_ofPred_eq, LTS.successors, FiniteLTS.toLTS,
              not_exists, not_and] at hwin
            unfold Program.gameEdge at hedge; rw [hnode] at hedge
            simp only [Program.modalEdge, src] at hedge
            by_cases hsuc : model.system.hasSuccessor s a = true
            · simp only [hsuc, ↓reduceIte, Bool.and_eq_true, Program.addressIs, beq_iff_eq,
                decide_eq_true_eq, hentry] at hedge
              obtain ⟨⟨ht, hta⟩, htp⟩ := hedge
              refine ⟨σ, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · simp only [hta, hce_eq, hc_pol, htp]
              · intro k hk; simp only [hta, hce_eq, hc_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · simp only [hta, hce_eq, hc_win hr_top]
                exact hwin tgt.state ht
            · have hnosuc : model.system.hasSuccessor s a = false := Bool.eq_false_of_not_eq_true hsuc
              simp only [hnosuc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hedge
              rw [hedge]
              exact ⟨σ, rfl, hpad, hwin_orig, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
      | succ j' =>
          have hj' : j' < c.size := by simp [Formula.size] at hj; omega
          have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
          dsimp only [e, src] at hpad hwin ⊢
          simpa only [hadd] using
            ih (offset + 1) depth pol refs envFn hpos hdepth_bound hsub.diamond_child j' hj'
              (by omega) s σ (by simpa only [hadd] using hpad) (by simpa only [hadd] using hwin)
  | box a c ih =>
      intro N D M j hj haddr s σ e src hpad hwin
      simp only [fixedPointsPositive] at hpos
      simp only [Formula.altDepth] at hdepth_bound
      cases j with
      | zero =>
          have hnode : program.nodeAt src = .box a (offset + 1) := by
            have h1 := hsub.1 0 (by simp [Formula.size])
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            unfold Program.nodeAt; rw [List.get_eq_getElem]
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
          have hentry : e = ⟨pol, depth, false, exactWin model.system.toLTS pol (envFn σ.toRank) (.box a c)⟩ := by
            have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
          have hclt : offset + 1 < program.nodes.length :=
            program.target_lt_nodes_length src (offset + 1) (by simp [hnode, Node.targets])
          have hsub_c := hsub.box_child
          have h0c : 0 < (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) c).length := by
            rw [sigTableAt_length]; exact formula_size_positive c
          have hce_eq : (programSigTable program model rootPol σ.toRank)[offset + 1]'(by
              rw [programSigTable_length]; exact hclt) =
              (sigTableAt model.system.toLTS σ.toRank depth pol (envFn σ.toRank) c)[0]'h0c := by
            have h1 := hsub_c.2.1 σ.toRank 0 (formula_size_positive c)
            simp only [Nat.add_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h0c]; exact h1)
          have ⟨hc_pol, hc_depth, hc_win⟩ :=
            sigTableAt_head_props model.system.toLTS σ.toRank depth pol (envFn σ.toRank) c hpos
          have hr_top : σ.toRank depth = M :=
            hpad depth (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          have hprio0 : program.gamePriority model src = 0 := by
            unfold Program.gamePriority; rw [hnode]
            by_cases hsuc : model.system.hasSuccessor s a = true
            · simp [src, hsuc]
            · have hnosuc : model.system.hasSuccessor s a = false := Bool.eq_false_of_not_eq_true hsuc
              have hpol_t : pol = true := by
                rw [hentry] at hwin
                cases pol with
                | true => rfl
                | false =>
                    simp only [exactWin, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
                      sat, satisfies, Set.mem_ofPred_eq, LTS.successors, FiniteLTS.toLTS] at hwin
                    exfalso; apply hwin
                    intro t ht
                    have := (FiniteLTS.hasSuccessor_eq_false_iff model.system s a).mp hnosuc t
                    rw [ht] at this; cases this
              simp [src, hnosuc, Program.deadModalWins, hentry, hpol_t]
          refine ⟨Or.inl hprio0, ?_, ?_⟩
          · intro hver
            have hpol_f : pol = false := by
              unfold Program.gameOwner at hver; rw [hnode] at hver
              simp only [Program.ownerForChoice, src, hentry] at hver
              cases pol <;> simp at hver ⊢
            subst hpol_f
            rw [hentry] at hwin
            simp only [exactWin, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
              sat, satisfies, Set.mem_ofPred_eq, LTS.successors, FiniteLTS.toLTS] at hwin
            push Not at hwin
            obtain ⟨t, ht, htc⟩ := hwin
            have hsuc : model.system.hasSuccessor s a = true :=
              (FiniteLTS.hasSuccessor_eq_true_iff model.system s a).mpr ⟨t, ht⟩
            let tgt : Position State Action Observation program := ⟨t, ⟨offset + 1, hclt⟩, false⟩
            refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
            · unfold Program.gameEdge; rw [hnode]
              simp [Program.modalEdge, src, tgt, hsuc, ht, Program.addressIs, hentry]
            · change false = _; rw [hce_eq]; exact hc_pol.symm
            · intro k hk; rw [hce_eq, hc_depth] at hk
              exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
            · change t ∈ _; rw [hce_eq, hc_win hr_top]; exact htc
          · intro hfal tgt hedge
            have hpol_t : pol = true := by
              unfold Program.gameOwner at hfal; rw [hnode] at hfal
              simp only [Program.ownerForChoice, src, hentry] at hfal
              cases pol <;> simp at hfal ⊢
            subst hpol_t
            have hwin_orig := hwin
            rw [hentry] at hwin
            simp only [exactWin, ↓reduceIte, sat, satisfies, Set.mem_ofPred_eq,
              LTS.successors, FiniteLTS.toLTS] at hwin
            unfold Program.gameEdge at hedge; rw [hnode] at hedge
            simp only [Program.modalEdge, src] at hedge
            by_cases hsuc : model.system.hasSuccessor s a = true
            · simp only [hsuc, ↓reduceIte, Bool.and_eq_true, Program.addressIs, beq_iff_eq,
                decide_eq_true_eq, hentry] at hedge
              obtain ⟨⟨ht, hta⟩, htp⟩ := hedge
              refine ⟨σ, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
              · simp only [hta, hce_eq, hc_pol, htp]
              · intro k hk; simp only [hta, hce_eq, hc_depth] at hk
                exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · simp only [hta, hce_eq, hc_win hr_top]
                exact hwin tgt.state ht
            · have hnosuc : model.system.hasSuccessor s a = false := Bool.eq_false_of_not_eq_true hsuc
              simp only [hnosuc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hedge
              rw [hedge]
              exact ⟨σ, rfl, hpad, hwin_orig, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
      | succ j' =>
          have hj' : j' < c.size := by simp [Formula.size] at hj; omega
          have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
          dsimp only [e, src] at hpad hwin ⊢
          simpa only [hadd] using
            ih (offset + 1) depth pol refs envFn hpos hdepth_bound hsub.box_child j' hj'
              (by omega) s σ (by simpa only [hadd] using hpad) (by simpa only [hadd] using hwin)
  | mu body ih =>
      intro N D M j hj haddr s σ e src hpad hwin
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      simp only [Formula.altDepth] at hdepth_bound
      have hdepth_D : depth < D := by omega
      have hsub_b := hsub.mu_body hpos.1 hdepth_D
      cases j with
      | zero =>
          have hnode : program.nodeAt src = .fixedPoint .least depth (offset + 1) := by
            have h1 := hsub.1 0 (by simp [Formula.size])
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            unfold Program.nodeAt; rw [List.get_eq_getElem]
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
          have hprio0 : program.gamePriority model src = 0 := by
            unfold Program.gamePriority; rw [hnode]
          have hclt : offset + 1 < program.nodes.length :=
            program.target_lt_nodes_length src (offset + 1) (by simp [hnode, Node.targets])
          let envBody :=
            if pol then
              (envFn σ.toRank).extend ((fixedStep model.system.toLTS true (envFn σ.toRank) body)^[σ.toRank depth - 1] ∅)
            else
              (envFn σ.toRank).extend (sat model.system.toLTS (envFn σ.toRank) (.mu body))
          have h0b : 0 < (sigTableAt model.system.toLTS σ.toRank (depth + 1) pol envBody body).length := by
            rw [sigTableAt_length]; exact formula_size_positive body
          have hce_eq : (programSigTable program model rootPol σ.toRank)[offset + 1]'(by
              rw [programSigTable_length]; exact hclt) =
              (sigTableAt model.system.toLTS σ.toRank (depth + 1) pol envBody body)[0]'h0b := by
            have h1 := hsub_b.2.1 σ.toRank 0 (formula_size_positive body)
            simp only [Nat.add_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h0b]; exact h1)
          have ⟨hb_pol, hb_depth, hb_win⟩ :=
            sigTableAt_head_props model.system.toLTS σ.toRank (depth + 1) pol envBody body hpos.2
          cases pol with
          | true =>
              have hentry : e = ⟨true, depth, true,
                  (fixedStep model.system.toLTS true (envFn σ.toRank) body)^[σ.toRank depth] ∅⟩ := by
                have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
                simp only [Nat.add_zero, sigTableAt, ↓reduceIte, List.getElem?_cons_zero] at h1
                exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
              have hr_next : σ.toRank (depth + 1) = M :=
                hpad (depth + 1) (by rw [hentry]; simp only [↓reduceIte]; omega)
              let tgt : Position State Action Observation program := ⟨s, ⟨offset + 1, hclt⟩, true⟩
              refine ⟨Or.inl hprio0, ?_, ?_⟩
              · intro _
                refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
                · unfold Program.gameEdge; rw [hnode]
                  simp [Program.sameStateAndPolarity, Program.addressIs, src, tgt, hentry]
                · change true = _; rw [hce_eq]; exact hb_pol.symm
                · intro k hk; rw [hce_eq, hb_depth] at hk
                  exact hpad k (by rw [hentry]; simp only [↓reduceIte]; omega)
                · change s ∈ _; rw [hce_eq, hb_win hr_next]
                  rw [hentry] at hwin
                  have hr_pos : 1 ≤ σ.toRank depth := by
                    by_contra h0
                    have hz : σ.toRank depth = 0 := by omega
                    rw [hz] at hwin; exact hwin
                  have hsucc : σ.toRank depth = (σ.toRank depth - 1) + 1 := by omega
                  rw [hsucc, Function.iterate_succ_apply'] at hwin
                  simpa [envBody, fixedStep] using hwin
              · intro hfal; unfold Program.gameOwner at hfal; rw [hnode] at hfal; cases hfal
          | false =>
              have hentry : e = ⟨false, depth, false, (sat model.system.toLTS (envFn σ.toRank) (.mu body))ᶜ⟩ := by
                have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
                simp only [Nat.add_zero, sigTableAt, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero] at h1
                exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
              have hr_next : σ.toRank (depth + 1) = M :=
                hpad (depth + 1) (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              let tgt : Position State Action Observation program := ⟨s, ⟨offset + 1, hclt⟩, false⟩
              refine ⟨Or.inl hprio0, ?_, ?_⟩
              · intro _
                refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
                · unfold Program.gameEdge; rw [hnode]
                  simp [Program.sameStateAndPolarity, Program.addressIs, src, tgt, hentry]
                · change false = _; rw [hce_eq]; exact hb_pol.symm
                · intro k hk; rw [hce_eq, hb_depth] at hk
                  exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                · change s ∈ _; rw [hce_eq, hb_win hr_next]
                  rw [hentry] at hwin
                  have hunf := satisfies_mu_unfold_iff model.system.toLTS (envFn σ.toRank) body hpos.1 s
                  simpa [envBody, exactWin, sat, Set.mem_compl_iff, hunf] using hwin
              · intro hfal; unfold Program.gameOwner at hfal; rw [hnode] at hfal; cases hfal
      | succ j' =>
          have hj' : j' < body.size := by simp [Formula.size] at hj; omega
          have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
          dsimp only [e, src] at hpad hwin ⊢
          simpa only [hadd] using
            ih (offset + 1) (depth + 1) pol (extendVariableReferences refs offset) _ hpos.2
              (by omega) hsub_b j' hj' (by omega) s σ
              (by simpa only [hadd] using hpad) (by simpa only [hadd] using hwin)
  | nu body ih =>
      intro N D M j hj haddr s σ e src hpad hwin
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      simp only [Formula.altDepth] at hdepth_bound
      have hdepth_D : depth < D := by omega
      have hsub_b := hsub.nu_body hpos.1 hdepth_D
      cases j with
      | zero =>
          have hnode : program.nodeAt src = .fixedPoint .greatest depth (offset + 1) := by
            have h1 := hsub.1 0 (by simp [Formula.size])
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            unfold Program.nodeAt; rw [List.get_eq_getElem]
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem haddr]; exact h1)
          have hprio0 : program.gamePriority model src = 0 := by
            unfold Program.gamePriority; rw [hnode]
          have hclt : offset + 1 < program.nodes.length :=
            program.target_lt_nodes_length src (offset + 1) (by simp [hnode, Node.targets])
          let envBody :=
            if pol then
              (envFn σ.toRank).extend (sat model.system.toLTS (envFn σ.toRank) (.nu body))
            else
              (envFn σ.toRank).extend (((fixedStep model.system.toLTS false (envFn σ.toRank) body)^[σ.toRank depth - 1] ∅)ᶜ)
          have h0b : 0 < (sigTableAt model.system.toLTS σ.toRank (depth + 1) pol envBody body).length := by
            rw [sigTableAt_length]; exact formula_size_positive body
          have hce_eq : (programSigTable program model rootPol σ.toRank)[offset + 1]'(by
              rw [programSigTable_length]; exact hclt) =
              (sigTableAt model.system.toLTS σ.toRank (depth + 1) pol envBody body)[0]'h0b := by
            have h1 := hsub_b.2.1 σ.toRank 0 (formula_size_positive body)
            simp only [Nat.add_zero] at h1
            exact Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem h0b]; exact h1)
          have ⟨hb_pol, hb_depth, hb_win⟩ :=
            sigTableAt_head_props model.system.toLTS σ.toRank (depth + 1) pol envBody body hpos.2
          cases pol with
          | true =>
              have hentry : e = ⟨true, depth, false, sat model.system.toLTS (envFn σ.toRank) (.nu body)⟩ := by
                have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
                simp only [Nat.add_zero, sigTableAt, ↓reduceIte, List.getElem?_cons_zero] at h1
                exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
              have hr_next : σ.toRank (depth + 1) = M :=
                hpad (depth + 1) (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              let tgt : Position State Action Observation program := ⟨s, ⟨offset + 1, hclt⟩, true⟩
              refine ⟨Or.inl hprio0, ?_, ?_⟩
              · intro _
                refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
                · unfold Program.gameEdge; rw [hnode]
                  simp [Program.sameStateAndPolarity, Program.addressIs, src, tgt, hentry]
                · change true = _; rw [hce_eq]; exact hb_pol.symm
                · intro k hk; rw [hce_eq, hb_depth] at hk
                  exact hpad k (by rw [hentry]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                · change s ∈ _; rw [hce_eq, hb_win hr_next]
                  rw [hentry] at hwin
                  have hunf := satisfies_nu_unfold_iff model.system.toLTS (envFn σ.toRank) body hpos.1 s
                  simpa [envBody, exactWin, sat, hunf] using hwin
              · intro hfal; unfold Program.gameOwner at hfal; rw [hnode] at hfal; cases hfal
          | false =>
              have hentry : e = ⟨false, depth, true,
                  (fixedStep model.system.toLTS false (envFn σ.toRank) body)^[σ.toRank depth] ∅⟩ := by
                have h1 := hsub.2.1 σ.toRank 0 (by simp [Formula.size])
                simp only [Nat.add_zero, sigTableAt, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero] at h1
                exact Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact h1)
              have hr_next : σ.toRank (depth + 1) = M :=
                hpad (depth + 1) (by rw [hentry]; simp only [↓reduceIte]; omega)
              let tgt : Position State Action Observation program := ⟨s, ⟨offset + 1, hclt⟩, false⟩
              refine ⟨Or.inl hprio0, ?_, ?_⟩
              · intro _
                refine ⟨tgt, σ, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨le_rfl, fun hp => by omega⟩⟩
                · unfold Program.gameEdge; rw [hnode]
                  simp [Program.sameStateAndPolarity, Program.addressIs, src, tgt, hentry]
                · change false = _; rw [hce_eq]; exact hb_pol.symm
                · intro k hk; rw [hce_eq, hb_depth] at hk
                  exact hpad k (by rw [hentry]; simp only [↓reduceIte]; omega)
                · change s ∈ _; rw [hce_eq, hb_win hr_next]
                  rw [hentry] at hwin
                  have hr_pos : 1 ≤ σ.toRank depth := by
                    by_contra h0
                    have hz : σ.toRank depth = 0 := by omega
                    rw [hz] at hwin; exact hwin
                  have hsucc : σ.toRank depth = (σ.toRank depth - 1) + 1 := by omega
                  rw [hsucc, Function.iterate_succ_apply'] at hwin
                  simpa [envBody, fixedStep] using hwin
              · intro hfal; unfold Program.gameOwner at hfal; rw [hnode] at hfal; cases hfal
      | succ j' =>
          have hj' : j' < body.size := by simp [Formula.size] at hj; omega
          have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
          dsimp only [e, src] at hpad hwin ⊢
          simpa only [hadd] using
            ih (offset + 1) (depth + 1) pol (extendVariableReferences refs offset) _ hpos.2
              (by omega) hsub_b j' hj' (by omega) s σ
              (by simpa only [hadd] using hpad) (by simpa only [hadd] using hwin)

omit [DecidableEq State] in
/-- Root instantiation of `InSubtree` for a full `program` at either root polarity `rootPol`. -/
private theorem program_inSubtree
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation) (rootPol : Bool) :
    InSubtree model.system.toLTS model program.nodes
      (programSigTable program model rootPol) program.formula.altDepth
      0 0 rootPol (fun i => .observation (program.observation i))
      (fun _ => program.semanticEnv model) program.formula := by
  refine ⟨?_, ?_, ?_, fun _ _ _ => rfl⟩
  · intro j _; simp [Program.nodes]
  · intro r j _; simp [programSigTable]
  · intro idx _; rfl

/-- A padded winning signature for position `pos`. -/
private def ValidSig
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (pos : Position State Action Observation program)
    (σ : Sig program.formula.altDepth (Nat.card State)) : Prop :=
  let e := posSigEntry program model σ.toRank pos
  (∀ k, e.depth + (if e.isEffLeast then 1 else 0) ≤ k → σ.toRank k = Nat.card State + 1) ∧
  pos.state ∈ e.win

omit [DecidableEq State] in
private theorem topSig_valid_of_semanticallyCorrect
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (pos : Position State Action Observation program)
    (hsem : program.SemanticallyCorrect model pos) :
    ValidSig program model pos (topSig program.formula.altDepth (Nat.card State)) := by
  refine ⟨fun k _ => topSig_toRank _ _ k, ?_⟩
  have htop : (topSig program.formula.altDepth (Nat.card State)).toRank = fun _ => Nat.card State + 1 := by
    funext k; exact topSig_toRank _ _ k
  rw [htop]
  exact (posSigEntry_top_iff_semanticallyCorrect program model pos).mpr hsem

omit [DecidableEq State] in
/-- Minimal valid signature for any position having at least one valid signature. -/
private theorem exists_minSig
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (pos : Position State Action Observation program)
    (hex : ∃ σ, ValidSig program model pos σ) :
    ∃ σ, ValidSig program model pos σ ∧
      ∀ σ', ValidSig program model pos σ' → fullKey σ ≤ fullKey σ' := by
  classical
  let S : Finset (Sig program.formula.altDepth (Nat.card State)) :=
    Finset.univ.filter (fun σ => ValidSig program model pos σ)
  have hne : S.Nonempty := by
    obtain ⟨σ, hσ⟩ := hex
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩
  obtain ⟨σ, hmem, hmin⟩ := Finset.exists_min_image S fullKey hne
  exact ⟨σ, (Finset.mem_filter.mp hmem).2, fun σ' hσ' =>
    hmin σ' (Finset.mem_filter.mpr ⟨Finset.mem_univ σ', hσ'⟩)⟩

/-- **General Completeness Theorem (at any position and either polarity)**:
    If `program.SemanticallyCorrect model root`, then there exist a memoryless parity
    `Strategy` and a valid `ProgressMeasure` certifying `root` (covering every reachable
    verifier choice and every opponent move). -/
theorem semanticallyCorrect_implies_exists_progressMeasure
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (root : Position State Action Observation program)
    (hsem : program.SemanticallyCorrect model root) :
    ∃ (strategy : Strategy (Position State Action Observation program))
      (measure : ProgressMeasure (program.game model)),
      measure.Valid (program.game model) strategy root := by
  classical
  let D := program.formula.altDepth
  let N := Nat.card State
  let hasValid (p : Position State Action Observation program) : Prop :=
    ∃ σ : Sig D N, ValidSig program model p σ
  let pickSig (p : Position State Action Observation program) : Sig D N :=
    if h : hasValid p then Classical.choose (exists_minSig program model p h) else topSig D N
  have hpick_valid : ∀ p (h : hasValid p), ValidSig program model p (pickSig p) := by
    intro p h
    simp only [pickSig, h, ↓reduceDIte]
    exact (Classical.choose_spec (exists_minSig program model p h)).1
  have hpick_min : ∀ p (h : hasValid p) σ', ValidSig program model p σ' →
      fullKey (pickSig p) ≤ fullKey σ' := by
    intro p h σ' hσ'
    simp only [pickSig, h, ↓reduceDIte]
    exact (Classical.choose_spec (exists_minSig program model p h)).2 σ' hσ'
  -- Step extraction lemma at any position `p` with `hasValid p`
  have hstep : ∀ p (hp : hasValid p),
      let σ := pickSig p
      (program.gamePriority model p = 0 ∨
        ∃ d0 < D, program.gamePriority model p = 2 * (D - 1 - d0) + 1 ∨
          program.gamePriority model p = 2 * (D - 1 - d0) + 2) ∧
      ((program.gameOwner p = .verifier →
          ∃ tgt, program.gameEdge model p tgt = true ∧ hasValid tgt ∧
            ∀ d0 < D,
              program.gamePriority model p ≤ 2 * (D - 1 - d0) + 1 →
              encodePrefix (pickSig tgt) d0 ≤ encodePrefix σ d0 ∧
              (program.gamePriority model p = 2 * (D - 1 - d0) + 1 →
                encodePrefix (pickSig tgt) d0 < encodePrefix σ d0)) ∧
       (program.gameOwner p = .falsifier →
          ∀ tgt, program.gameEdge model p tgt = true → hasValid tgt ∧
            ∀ d0 < D,
              program.gamePriority model p ≤ 2 * (D - 1 - d0) + 1 →
              encodePrefix (pickSig tgt) d0 ≤ encodePrefix σ d0 ∧
              (program.gamePriority model p = 2 * (D - 1 - d0) + 1 →
                encodePrefix (pickSig tgt) d0 < encodePrefix σ d0))) := by
    intro p hp
    let σ := pickSig p
    have hv := hpick_valid p hp
    let rootPol := addrRootPol program model p.address p.polarity
    have hsub_root := program_inSubtree program model rootPol
    have hj : p.address.val < program.formula.size := by
      rw [← program.nodes_length]; exact p.address.isLt
    have hpol_p := posSigEntry_pol program model σ.toRank p
    have hp_eq : p = ⟨p.state, ⟨0 + p.address.val, by simp⟩,
        ((programSigTable program model rootPol σ.toRank)[0 + p.address.val]'(by
          rw [programSigTable_length]; simp)).pol⟩ := by
      rcases p with ⟨ps, ⟨pa, hpa⟩, pp⟩
      have heq_pol : ((programSigTable program model rootPol σ.toRank)[pa]'(by
          rw [programSigTable_length]; exact hpa)).pol = pp := hpol_p
      simp only [Nat.zero_add, heq_pol]
    have he_eq : (programSigTable program model rootPol σ.toRank)[0 + p.address.val]'(by
        rw [programSigTable_length]; simp) = posSigEntry program model σ.toRank p := by
      simp [posSigEntry, rootPol]
    have hraw := subtree_sig_step program model rootPol 0 0 rootPol
      (fun i => .observation (program.observation i)) (fun _ => program.semanticEnv model)
      program.formula program.positive (by omega) hsub_root
      p.address.val hj (by simp) p.state σ
      (by intro k hk; rw [he_eq] at hk; exact hv.1 k hk)
      (by rw [he_eq]; exact hv.2)
    rw [← hp_eq] at hraw
    refine ⟨hraw.1, ?_, ?_⟩
    · intro hver
      obtain ⟨tgt, σ', hedge, htp, hpad', hwin', hrank⟩ := hraw.2.1 hver
      have hroot_tgt : addrRootPol program model tgt.address tgt.polarity = rootPol := by
        rw [htp]; exact addrRootPol_eq_of_sigTable program model rootPol σ'.toRank tgt.address
      have hval_tgt : ValidSig program model tgt σ' := by
        refine ⟨?_, ?_⟩
        · simpa [posSigEntry, hroot_tgt] using hpad'
        · simpa [posSigEntry, hroot_tgt] using hwin'
      have hhas_tgt : hasValid tgt := ⟨σ', hval_tgt⟩
      refine ⟨tgt, hedge, hhas_tgt, fun d0 hd0 hle => ?_⟩
      have hmin := encodePrefix_le_of_fullKey_le (hpick_min tgt hhas_tgt σ' hval_tgt) hd0
      have ⟨h1, h2⟩ := hrank d0 hd0 hle
      exact ⟨hmin.trans h1, fun heqp => Nat.lt_of_le_of_lt hmin (h2 heqp)⟩
    · intro hfal tgt hedge
      obtain ⟨σ', htp, hpad', hwin', hrank⟩ := hraw.2.2 hfal tgt hedge
      have hroot_tgt : addrRootPol program model tgt.address tgt.polarity = rootPol := by
        rw [htp]; exact addrRootPol_eq_of_sigTable program model rootPol σ'.toRank tgt.address
      have hval_tgt : ValidSig program model tgt σ' := by
        refine ⟨?_, ?_⟩
        · simpa [posSigEntry, hroot_tgt] using hpad'
        · simpa [posSigEntry, hroot_tgt] using hwin'
      have hhas_tgt : hasValid tgt := ⟨σ', hval_tgt⟩
      refine ⟨hhas_tgt, fun d0 hd0 hle => ?_⟩
      have hmin := encodePrefix_le_of_fullKey_le (hpick_min tgt hhas_tgt σ' hval_tgt) hd0
      have ⟨h1, h2⟩ := hrank d0 hd0 hle
      exact ⟨hmin.trans h1, fun heqp => Nat.lt_of_le_of_lt hmin (h2 heqp)⟩
  -- Build the strategy and progress measure directly.
  let strategy : Strategy (Position State Action Observation program) :=
    { active := fun p => decide (hasValid p)
      next := fun p =>
        if h : hasValid p ∧ program.gameOwner p = .verifier then
          Classical.choose ((hstep p h.1).2.1 h.2)
        else p }
  let measure : ProgressMeasure (program.game model) :=
    { rank := fun threshold p =>
        if h : D > 0 ∧ threshold.val / 2 < D then
          encodePrefix (pickSig p) (D - 1 - threshold.val / 2)
        else 0 }
  refine ⟨strategy, measure, ?_, ?_⟩
  · -- LocallyValid
    refine ⟨by simp [strategy, hasValid]; exact ⟨_, topSig_valid_of_semanticallyCorrect program model root hsem⟩, ?_⟩
    intro src hact
    have hsrc : hasValid src := of_decide_eq_true hact
    cases hown : program.gameOwner src with
    | verifier =>
        have hcond : hasValid src ∧ program.gameOwner src = .verifier := ⟨hsrc, hown⟩
        have hspec := Classical.choose_spec ((hstep src hsrc).2.1 hown)
        have hnext : strategy.next src = Classical.choose ((hstep src hsrc).2.1 hown) := by
          simp [strategy, hcond]
        constructor
        · refine ⟨strategy.next src, ?_, ?_⟩
          · rw [hnext]; exact hspec.1
          · simp [Program.game, hown]
        · intro tgt hctrl
          simp only [Strategy.ControlledEdge, Program.game, hown] at hctrl
          rw [hctrl.2, hnext]
          exact decide_eq_true hspec.2.1
    | falsifier =>
        constructor
        · obtain ⟨tgt, hedge⟩ := program.exists_gameEdge model src
          exact ⟨tgt, hedge, by simp [Program.game, hown]⟩
        · intro tgt hctrl
          have hedge : program.gameEdge model src tgt = true := hctrl.1
          exact decide_eq_true ((hstep src hsrc).2.2 hown tgt hedge).1
  · -- GloballyValid
    intro threshold hodd src hact tgt hctrl hps _
    have hsrc : hasValid src := of_decide_eq_true hact
    have hrank_step : ∀ d0 < D,
        program.gamePriority model src ≤ 2 * (D - 1 - d0) + 1 →
        encodePrefix (pickSig tgt) d0 ≤ encodePrefix (pickSig src) d0 ∧
        (program.gamePriority model src = 2 * (D - 1 - d0) + 1 →
          encodePrefix (pickSig tgt) d0 < encodePrefix (pickSig src) d0) := by
      cases hown : program.gameOwner src with
      | verifier =>
          have hcond : hasValid src ∧ program.gameOwner src = .verifier := ⟨hsrc, hown⟩
          have hspec := Classical.choose_spec ((hstep src hsrc).2.1 hown)
          simp only [Strategy.ControlledEdge, Program.game, hown] at hctrl
          have htgt_eq : tgt = Classical.choose ((hstep src hsrc).2.1 hown) := by
            rw [hctrl.2]; simp [strategy, hcond]
          rw [htgt_eq]
          exact hspec.2.2
      | falsifier =>
          exact ((hstep src hsrc).2.2 hown tgt hctrl.1).2
    obtain ⟨r, hr⟩ := hodd
    have hr_div : threshold.val / 2 = r := by omega
    by_cases hcond : D > 0 ∧ threshold.val / 2 < D
    · simp only [measure, hcond]
      have hd0_lt : D - 1 - threshold.val / 2 < D := by omega
      have ht_eq : 2 * (D - 1 - (D - 1 - threshold.val / 2)) + 1 = threshold.val := by omega
      have hres := hrank_step (D - 1 - threshold.val / 2) hd0_lt (by simpa [Program.game, ht_eq] using hps)
      simpa [Program.game, ht_eq] using hres
    · simp only [measure, hcond]
      refine ⟨le_rfl, fun heqp => ?_⟩
      -- Show `program.gamePriority model src = threshold.val` is impossible when `¬ (D > 0 ∧ r < D)`.
      rcases (hstep src hsrc).1 with h0 | ⟨d0, hd0, hodd_p | heven_p⟩
      · change program.gamePriority model src = threshold.val at heqp; omega
      · change program.gamePriority model src = threshold.val at heqp; omega
      · change program.gamePriority model src = threshold.val at heqp; omega

/-- **Completeness (ProgressMeasure)**: if `program.Denotes model s`, there exist a strategy
    and a valid `ProgressMeasure` certifying `program.initial s`. -/
theorem denotes_implies_exists_progressMeasure
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation) (s : State)
    (hden : program.Denotes model s) :
    ∃ (strategy : Strategy (Position State Action Observation program))
      (measure : ProgressMeasure (program.game model)),
      measure.Valid (program.game model) strategy (program.initial s) := by
  apply semanticallyCorrect_implies_exists_progressMeasure program model (program.initial s)
  simpa [Program.SemanticallyCorrect, Program.initial, Program.Denotes,
    Program.semanticSet_root, sat] using hden

theorem denotes_implies_exists_parityWinning
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation) (s : State)
    (hden : program.Denotes model s) :
    ∃ strategy : Strategy (Position State Action Observation program),
      strategy.ParityWinning (program.game model) (program.initial s) := by
  obtain ⟨strat, m, hm⟩ := denotes_implies_exists_progressMeasure program model s hden
  exact ⟨strat, ProgressMeasure.parity_sound hm⟩

/-- Polarity-flipped dual position in the evaluation game. -/
def dualPos {program : Program Action Observation}
    (pos : Position State Action Observation program) :
    Position State Action Observation program :=
  ⟨pos.state, pos.address, !pos.polarity⟩

omit [DecidableEq State] in
private theorem dualPos_dualPos {program : Program Action Observation}
    (pos : Position State Action Observation program) :
    dualPos (dualPos pos) = pos := by
  cases pos with
  | mk s a p => simp [dualPos]

omit [DecidableEq State] in
private theorem dualPos_injective {program : Program Action Observation}
    {u v : Position State Action Observation program} (h : dualPos u = dualPos v) : u = v := by
  have := congrArg dualPos h
  simpa [dualPos_dualPos] using this

private theorem gameEdge_dual
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (u v : Position State Action Observation program) :
    program.gameEdge model (dualPos u) (dualPos v) = program.gameEdge model u v := by
  have hna : program.nodeAt (dualPos u) = program.nodeAt u := rfl
  unfold Program.gameEdge
  rw [hna]
  cases program.nodeAt u with
  | truth _ | observation _ =>
      simp only [decide_eq_decide]
      exact ⟨fun h => dualPos_injective h, fun h => congrArg dualPos h⟩
  | negation c =>
      rcases u with ⟨su, au, pu⟩; rcases v with ⟨sv, av, pv⟩
      simp [Program.toggledStateAndPolarity, Program.addressIs, dualPos]
      cases pu <;> cases pv <;> rfl
  | conjunction l r | disjunction l r | fixedPoint _ _ _ | «variable» _ =>
      rcases u with ⟨su, au, pu⟩; rcases v with ⟨sv, av, pv⟩
      simp [Program.sameStateAndPolarity, Program.addressIs, dualPos]
      cases pu <;> cases pv <;> rfl
  | diamond a c | box a c =>
      dsimp only
      unfold Program.modalEdge
      have hs_eq : (dualPos u).state = u.state := rfl
      rw [hs_eq]
      split
      · rcases u with ⟨su, au, pu⟩; rcases v with ⟨sv, av, pv⟩
        simp only [Program.addressIs, dualPos]
        cases pu <;> cases pv <;> rfl
      · simp only [decide_eq_decide]
        exact ⟨fun h => dualPos_injective h, fun h => congrArg dualPos h⟩

private theorem gameOwner_dual_or_unique
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (u : Position State Action Observation program) :
    (program.gameOwner u = .verifier ∧ program.gameOwner (dualPos u) = .falsifier) ∨
    (program.gameOwner u = .falsifier ∧ program.gameOwner (dualPos u) = .verifier) ∨
    (program.gameOwner u = .verifier ∧ program.gameOwner (dualPos u) = .verifier ∧
      ∀ v₁ v₂, program.gameEdge model u v₁ = true → program.gameEdge model u v₂ = true → v₁ = v₂) := by
  have hna : program.nodeAt (dualPos u) = program.nodeAt u := rfl
  cases hn : program.nodeAt u with
  | conjunction _ _ =>
      cases hp : u.polarity <;>
        (unfold Program.gameOwner; rw [hna, hn]; simp [Program.ownerForChoice, dualPos, hp])
  | disjunction _ _ =>
      cases hp : u.polarity <;>
        (unfold Program.gameOwner; rw [hna, hn]; simp [Program.ownerForChoice, dualPos, hp])
  | diamond _ _ =>
      cases hp : u.polarity <;>
        (unfold Program.gameOwner; rw [hna, hn]; simp [Program.ownerForChoice, dualPos, hp])
  | box _ _ =>
      cases hp : u.polarity <;>
        (unfold Program.gameOwner; rw [hna, hn]; simp [Program.ownerForChoice, dualPos, hp])
  | truth _ | observation _ =>
      right; right
      refine ⟨by unfold Program.gameOwner; rw [hn], by unfold Program.gameOwner; rw [hna, hn], ?_⟩
      intro v₁ v₂ h1 h2
      unfold Program.gameEdge at h1 h2; rw [hn] at h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      exact h1.trans h2.symm
  | negation c =>
      right; right
      refine ⟨by unfold Program.gameOwner; rw [hn], by unfold Program.gameOwner; rw [hna, hn], ?_⟩
      intro v₁ v₂ h1 h2
      unfold Program.gameEdge at h1 h2; rw [hn] at h1 h2
      simp only [Program.toggledStateAndPolarity, Program.addressIs,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
      rcases v₁ with ⟨s₁, ⟨a₁, ha₁⟩, p₁⟩
      rcases v₂ with ⟨s₂, ⟨a₂, ha₂⟩, p₂⟩
      simp only [Position.mk.injEq, Fin.mk.injEq]
      exact ⟨h1.1.1.trans h2.1.1.symm, h1.2.trans h2.2.symm, h1.1.2.trans h2.1.2.symm⟩
  | fixedPoint _ _ c =>
      right; right
      refine ⟨by unfold Program.gameOwner; rw [hn], by unfold Program.gameOwner; rw [hna, hn], ?_⟩
      intro v₁ v₂ h1 h2
      unfold Program.gameEdge at h1 h2; rw [hn] at h1 h2
      simp only [Program.sameStateAndPolarity, Program.addressIs,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
      rcases v₁ with ⟨s₁, ⟨a₁, ha₁⟩, p₁⟩
      rcases v₂ with ⟨s₂, ⟨a₂, ha₂⟩, p₂⟩
      simp only [Position.mk.injEq, Fin.mk.injEq]
      exact ⟨h1.1.1.trans h2.1.1.symm, h1.2.trans h2.2.symm, h1.1.2.trans h2.1.2.symm⟩
  | «variable» b =>
      right; right
      refine ⟨by unfold Program.gameOwner; rw [hn], by unfold Program.gameOwner; rw [hna, hn], ?_⟩
      intro v₁ v₂ h1 h2
      unfold Program.gameEdge at h1 h2; rw [hn] at h1 h2
      simp only [Program.sameStateAndPolarity, Program.addressIs,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
      rcases v₁ with ⟨s₁, ⟨a₁, ha₁⟩, p₁⟩
      rcases v₂ with ⟨s₂, ⟨a₂, ha₂⟩, p₂⟩
      simp only [Position.mk.injEq, Fin.mk.injEq]
      exact ⟨h1.1.1.trans h2.1.1.symm, h1.2.trans h2.2.symm, h1.1.2.trans h2.1.2.symm⟩

/-- Structural invariant linking a compiled `nodes` array, its base polarity table `baseTab`,
    and the lexical preorder layout of a subformula `φ` at `(offset, depth, pol)`. -/
private def CompileGeom {n : Nat}
    (lts : LTS State Action) (nodes : List (Node Action Observation))
    (baseTab : List (SigEntry State))
    (offset depth : Nat) (pol : Bool)
    (refs : Fin n → VariableReference Observation)
    (env : Env State n) (φ : Formula Action n) : Prop :=
  (∀ j < φ.size, nodes[offset + j]? = (compileAt offset depth refs φ)[j]?) ∧
  (∀ j < φ.size, baseTab[offset + j]? = (sigTableAt lts (fun _ => 0) depth pol env φ)[j]?) ∧
  (∀ idx : Fin n,
    match refs idx with
    | .observation _ => True
    | .binder b =>
        ∃ kind bdepth child bpol,
          nodes[b]? = some (.fixedPoint kind bdepth child) ∧
          b < offset ∧
          bdepth < depth ∧
          baseTab[b]?.map SigEntry.pol = some bpol ∧
          Formula.isPositiveIn idx (pol == bpol) φ = true)

omit [DecidableEq State] in
private theorem compileGeom_facts {n : Nat}
    (lts : LTS State Action) (nodes : List (Node Action Observation))
    (baseTab : List (SigEntry State))
    (offset depth : Nat) (pol : Bool)
    (refs : Fin n → VariableReference Observation)
    (env : Env State n) (φ : Formula Action n)
    (hpos : fixedPointsPositive φ = true)
    (hg : CompileGeom lts nodes baseTab offset depth pol refs env φ) :
    -- 1. Every node at `offset + j` (`j < φ.size`):
    (∀ j, j < φ.size →
      match nodes[offset + j]? with
      | some (.negation c) =>
          offset + j < c ∧ c < offset + φ.size ∧
          ∃ eu ec, baseTab[offset + j]? = some eu ∧ baseTab[c]? = some ec ∧ ec.pol = !eu.pol
      | some (.conjunction l r) =>
          offset + j < l ∧ l < offset + φ.size ∧ offset + j < r ∧ r < offset + φ.size ∧
          ∃ eu el er, baseTab[offset + j]? = some eu ∧ baseTab[l]? = some el ∧ baseTab[r]? = some er ∧
            el.pol = eu.pol ∧ er.pol = eu.pol
      | some (.disjunction l r) =>
          offset + j < l ∧ l < offset + φ.size ∧ offset + j < r ∧ r < offset + φ.size ∧
          ∃ eu el er, baseTab[offset + j]? = some eu ∧ baseTab[l]? = some el ∧ baseTab[r]? = some er ∧
            el.pol = eu.pol ∧ er.pol = eu.pol
      | some (.diamond _ c) =>
          offset + j < c ∧ c < offset + φ.size ∧
          ∃ eu ec, baseTab[offset + j]? = some eu ∧ baseTab[c]? = some ec ∧ ec.pol = eu.pol
      | some (.box _ c) =>
          offset + j < c ∧ c < offset + φ.size ∧
          ∃ eu ec, baseTab[offset + j]? = some eu ∧ baseTab[c]? = some ec ∧ ec.pol = eu.pol
      | some (.fixedPoint _ d c) =>
          depth ≤ d ∧ offset + j < c ∧ c < offset + φ.size ∧
          ∃ eu ec, baseTab[offset + j]? = some eu ∧ baseTab[c]? = some ec ∧ ec.pol = eu.pol
      | some (.variable b) =>
          ∃ kind bdepth child eu eb,
            nodes[b]? = some (.fixedPoint kind bdepth child) ∧
            baseTab[offset + j]? = some eu ∧ baseTab[b]? = some eb ∧ eb.pol = eu.pol ∧
            ((∃ idx : Fin n, refs idx = .binder b) ∨
              (offset ≤ b ∧ b < offset + φ.size ∧ depth ≤ bdepth))
      | _ => True) ∧
    -- 2. Every fixed-point node `.fixedPoint kind d c` at `u = offset + j` has a closed
    --    preorder interval `[u, hi)` with `u < hi ≤ offset + φ.size`.
    (∀ j, j < φ.size → ∀ kind d c,
      nodes[offset + j]? = some (.fixedPoint kind d c) →
      ∃ hi, offset + j < hi ∧ hi ≤ offset + φ.size ∧
        ∀ v, offset + j ≤ v → v < hi →
          (∀ t ∈ (nodes[v]?.map Node.targets).getD [],
            match nodes[v]? with
            | some (.variable _) => True
            | _ => v < t ∧ t < hi) ∧
          (∀ b, nodes[v]? = some (.variable b) →
            ∃ bk bd bc, nodes[b]? = some (.fixedPoint bk bd bc) ∧
              (b = offset + j ∨ (offset + j < b ∧ b < hi ∧ d < bd) ∨ bd < d))) := by
  induction φ generalizing offset depth pol with
  | tt | ff =>
      refine ⟨fun j hj => ?_, fun j hj kind d c hfp => ?_⟩
      · have hj0 : j = 0 := by simp [Formula.size] at hj; omega
        subst hj0; simp only [Nat.add_zero]
        have h1 := hg.1 0 (by simp [Formula.size]); simp [compileAt] at h1; rw [h1]; trivial
      · have hj0 : j = 0 := by simp [Formula.size] at hj; omega
        subst hj0; simp only [Nat.add_zero] at hfp
        have h1 := hg.1 0 (by simp [Formula.size]); simp [compileAt] at h1; rw [h1] at hfp; cases hfp
  | var idx =>
      refine ⟨fun j hj => ?_, fun j hj kind d c hfp => ?_⟩
      · have hj0 : j = 0 := by simp [Formula.size] at hj; omega
        subst hj0; simp only [Nat.add_zero]
        have h1 := hg.1 0 (by simp [Formula.size])
        have h2 := hg.2.1 0 (by simp [Formula.size])
        have hr := hg.2.2 idx
        cases hcase : refs idx with
        | observation lab =>
            simp only [Nat.add_zero, compileAt, hcase, List.getElem?_cons_zero] at h1
            rw [h1]; trivial
        | binder b =>
            simp only [Nat.add_zero, compileAt, hcase, List.getElem?_cons_zero] at h1
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h2
            rw [h1]
            rw [hcase] at hr
            obtain ⟨kind, bdepth, child, bpol, hn, _, _, hbp, hpin⟩ := hr
            have hpeq : pol = bpol := by
              simp only [Formula.isPositiveIn, ne_eq, not_true_eq_false, decide_false,
                Bool.false_or, beq_iff_eq] at hpin; exact hpin
            subst hpeq
            obtain ⟨eb, heb_eq, heb_pol⟩ := Option.map_eq_some_iff.mp hbp
            exact ⟨kind, bdepth, child, _, eb, hn, h2, heb_eq, heb_pol, Or.inl ⟨idx, hcase⟩⟩
      · have hj0 : j = 0 := by simp [Formula.size] at hj; omega
        subst hj0; simp only [Nat.add_zero] at hfp
        have h1 := hg.1 0 (by simp [Formula.size])
        cases hcase : refs idx <;> (simp [compileAt, hcase] at h1; rw [h1] at hfp; cases hfp)
  | neg c ih =>
      simp only [fixedPointsPositive] at hpos
      have hg_c : CompileGeom lts nodes baseTab (offset + 1) depth (!pol) refs env c := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj; simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using hg.1 (j + 1) (by simp [Formula.size]; omega)
        · intro j hj; simpa [sigTableAt, Nat.add_assoc, Nat.add_comm 1 j] using hg.2.1 (j + 1) (by simp [Formula.size]; omega)
        · intro idx; have hr := hg.2.2 idx
          cases hcase : refs idx with
          | observation _ => trivial
          | binder b =>
              rw [hcase] at hr
              obtain ⟨k, d, ch, bp, hn, hlt, hbd, hbp, hpin⟩ := hr
              have hbeq : ((!pol) == bp) = !(pol == bp) := by cases pol <;> cases bp <;> rfl
              exact ⟨k, d, ch, bp, hn, by omega, hbd, hbp, by rw [hbeq]; simpa [Formula.isPositiveIn] using hpin⟩
      obtain ⟨hc1, hc2⟩ := ih (offset + 1) depth (!pol) refs env hpos hg_c
      refine ⟨fun j hj => ?_, fun j hj kind d ch hfp => ?_⟩
      · cases j with
        | zero =>
            have h1 := hg.1 0 (by simp [Formula.size])
            have h2 := hg.2.1 0 (by simp [Formula.size])
            have hc0 := hg_c.2.1 0 (formula_size_positive c)
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h2
            simp only [Nat.add_zero] at hc0
            have h0c : 0 < (sigTableAt lts (fun _ => 0) depth (!pol) env c).length := by rw [sigTableAt_length]; exact formula_size_positive c
            rw [List.getElem?_eq_getElem h0c] at hc0
            simp only [Nat.add_zero]
            rw [h1]
            have hsc := formula_size_positive c
            have hcp := (sigTableAt_head_props lts (fun _ => 0) depth (!pol) env c hpos).1
            exact ⟨by omega, by simp [Formula.size]; omega, _, _, h2, hc0, hcp⟩
        | succ j' =>
            have hj' : j' < c.size := by simp [Formula.size] at hj; omega
            have hres := hc1 j' hj'
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            have hsize : offset + (Formula.neg c).size = (offset + 1) + c.size := by simp [Formula.size]; omega
            rw [hadd, hsize]
            cases hn : nodes[(offset + 1) + j']? with
            | none => trivial
            | some nd =>
                rw [hn] at hres
                cases nd with
                | «variable» b =>
                    obtain ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, hc⟩ := hres
                    refine ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, ?_⟩
                    rcases hc with hex | ⟨hge, hlt, hbd⟩
                    · exact Or.inl hex
                    · exact Or.inr ⟨by omega, hlt, hbd⟩
                | _ => exact hres
      · cases j with
        | zero =>
            simp only [Nat.add_zero] at hfp
            have h1 := hg.1 0 (by simp [Formula.size]); simp [compileAt] at h1; rw [h1] at hfp; cases hfp
        | succ j' =>
            have hj' : j' < c.size := by simp [Formula.size] at hj; omega
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            rw [hadd] at hfp ⊢
            obtain ⟨hi, h1, h2, h3⟩ := hc2 j' hj' kind d ch hfp
            exact ⟨hi, h1, by simp [Formula.size]; omega, h3⟩
  | conj l rf ihl ihr =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      have hg_l : CompileGeom lts nodes baseTab (offset + 1) depth pol refs env l := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          have h1 := hg.1 (j + 1) (by simp [Formula.size]; omega)
          have hlen : j < (compileAt (offset + 1) depth refs l).length := by rw [compileAt_length]; exact hj
          simpa [compileAt, List.getElem?_append_left hlen, Nat.add_assoc, Nat.add_comm 1 j] using h1
        · intro j hj
          have h1 := hg.2.1 (j + 1) (by simp [Formula.size]; omega)
          have hlen : j < (sigTableAt lts (fun _ => 0) depth pol env l).length := by rw [sigTableAt_length]; exact hj
          simpa [sigTableAt, List.getElem?_append_left hlen, Nat.add_assoc, Nat.add_comm 1 j] using h1
        · intro idx; have hr := hg.2.2 idx
          cases hcase : refs idx with
          | observation _ => trivial
          | binder b =>
              rw [hcase] at hr
              obtain ⟨k, d, ch, bp, hn, hlt, hbd, hbp, hpin⟩ := hr
              simp only [Formula.isPositiveIn, Bool.and_eq_true] at hpin
              exact ⟨k, d, ch, bp, hn, by omega, hbd, hbp, hpin.1⟩
      have hg_r : CompileGeom lts nodes baseTab (offset + 1 + l.size) depth pol refs env rf := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          have h1 := hg.1 (l.size + j + 1) (by simp [Formula.size]; omega)
          have hlen : (compileAt (offset + 1) depth refs l).length = l.size := compileAt_length _ _ _ _
          have hge : (compileAt (offset + 1) depth refs l).length ≤ l.size + j := by omega
          have heq : offset + (l.size + j + 1) = offset + 1 + l.size + j := by omega
          rw [heq] at h1
          simp only [compileAt, List.getElem?_cons_succ, List.getElem?_append_right hge, hlen,
            Nat.add_sub_cancel_left] at h1; exact h1
        · intro j hj
          have h1 := hg.2.1 (l.size + j + 1) (by simp [Formula.size]; omega)
          have hlen : (sigTableAt lts (fun _ => 0) depth pol env l).length = l.size := sigTableAt_length _ _ _ _ _ _
          have hge : (sigTableAt lts (fun _ => 0) depth pol env l).length ≤ l.size + j := by omega
          have heq : offset + (l.size + j + 1) = offset + 1 + l.size + j := by omega
          rw [heq] at h1
          simp only [sigTableAt, List.getElem?_cons_succ, List.getElem?_append_right hge, hlen,
            Nat.add_sub_cancel_left] at h1; exact h1
        · intro idx; have hr := hg.2.2 idx
          cases hcase : refs idx with
          | observation _ => trivial
          | binder b =>
              rw [hcase] at hr
              obtain ⟨k, d, ch, bp, hn, hlt, hbd, hbp, hpin⟩ := hr
              simp only [Formula.isPositiveIn, Bool.and_eq_true] at hpin
              exact ⟨k, d, ch, bp, hn, by omega, hbd, hbp, hpin.2⟩
      obtain ⟨hl1, hl2⟩ := ihl (offset + 1) depth pol refs env hpos.1 hg_l
      obtain ⟨hr1, hr2⟩ := ihr (offset + 1 + l.size) depth pol refs env hpos.2 hg_r
      refine ⟨fun j hj => ?_, fun j hj kind d ch hfp => ?_⟩
      · cases j with
        | zero =>
            have h1 := hg.1 0 (by simp [Formula.size])
            have h2 := hg.2.1 0 (by simp [Formula.size])
            have hl0 := hg_l.2.1 0 (formula_size_positive l)
            have hr0 := hg_r.2.1 0 (formula_size_positive rf)
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h2
            simp only [Nat.add_zero] at hl0 hr0
            have h0l : 0 < (sigTableAt lts (fun _ => 0) depth pol env l).length := by rw [sigTableAt_length]; exact formula_size_positive l
            have h0r : 0 < (sigTableAt lts (fun _ => 0) depth pol env rf).length := by rw [sigTableAt_length]; exact formula_size_positive rf
            rw [List.getElem?_eq_getElem h0l] at hl0
            rw [List.getElem?_eq_getElem h0r] at hr0
            simp only [Nat.add_zero]
            rw [h1]
            have hsl := formula_size_positive l; have hsr := formula_size_positive rf
            have hlp := (sigTableAt_head_props lts (fun _ => 0) depth pol env l hpos.1).1
            have hrp := (sigTableAt_head_props lts (fun _ => 0) depth pol env rf hpos.2).1
            exact ⟨by omega, by simp [Formula.size]; omega, by omega, by simp [Formula.size]; omega,
              _, _, _, h2, hl0, hr0, hlp, hrp⟩
        | succ j' =>
            by_cases hjl : j' < l.size
            · have hres := hl1 j' hjl
              have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
              rw [hadd]
              cases hn : nodes[(offset + 1) + j']? with
              | none => trivial
              | some nd =>
                  rw [hn] at hres
                  have hs : (offset + 1) + l.size ≤ offset + (Formula.conj l rf).size := by simp [Formula.size]; omega
                  cases nd with
                  | negation c => exact ⟨hres.1, by omega, hres.2.2⟩
                  | conjunction a b => exact ⟨hres.1, by omega, hres.2.2.1, by omega, hres.2.2.2.2⟩
                  | disjunction a b => exact ⟨hres.1, by omega, hres.2.2.1, by omega, hres.2.2.2.2⟩
                  | diamond _ c => exact ⟨hres.1, by omega, hres.2.2⟩
                  | box _ c => exact ⟨hres.1, by omega, hres.2.2⟩
                  | fixedPoint _ d c => exact ⟨hres.1, hres.2.1, by omega, hres.2.2.2⟩
                  | «variable» b =>
                      obtain ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, hc⟩ := hres
                      refine ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, ?_⟩
                      rcases hc with hex | ⟨hge, hlt, hbd⟩
                      · exact Or.inl hex
                      · exact Or.inr ⟨by omega, by omega, hbd⟩
                  | _ => trivial
            · have hjr : j' - l.size < rf.size := by simp [Formula.size] at hj; omega
              have hres := hr1 (j' - l.size) hjr
              have hadd : offset + (j' + 1) = (offset + 1 + l.size) + (j' - l.size) := by omega
              have hsize : offset + (Formula.conj l rf).size = (offset + 1 + l.size) + rf.size := by simp [Formula.size]; omega
              rw [hadd, hsize]
              cases hn : nodes[(offset + 1 + l.size) + (j' - l.size)]? with
              | none => trivial
              | some nd =>
                  rw [hn] at hres
                  cases nd with
                  | «variable» b =>
                      obtain ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, hc⟩ := hres
                      refine ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, ?_⟩
                      rcases hc with hex | ⟨hge, hlt, hbd⟩
                      · exact Or.inl hex
                      · exact Or.inr ⟨by omega, hlt, hbd⟩
                  | _ => exact hres
      · cases j with
        | zero =>
            simp only [Nat.add_zero] at hfp
            have h1 := hg.1 0 (by simp [Formula.size]); simp [compileAt] at h1; rw [h1] at hfp; cases hfp
        | succ j' =>
            by_cases hjl : j' < l.size
            · have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
              rw [hadd] at hfp ⊢
              obtain ⟨hi, h1, h2, h3⟩ := hl2 j' hjl kind d ch hfp
              exact ⟨hi, h1, by simp [Formula.size]; omega, h3⟩
            · have hjr : j' - l.size < rf.size := by simp [Formula.size] at hj; omega
              have hadd : offset + (j' + 1) = (offset + 1 + l.size) + (j' - l.size) := by omega
              rw [hadd] at hfp ⊢
              obtain ⟨hi, h1, h2, h3⟩ := hr2 (j' - l.size) hjr kind d ch hfp
              exact ⟨hi, h1, by simp [Formula.size]; omega, h3⟩
  | disj l rf ihl ihr =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      have hg_l : CompileGeom lts nodes baseTab (offset + 1) depth pol refs env l := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          have h1 := hg.1 (j + 1) (by simp [Formula.size]; omega)
          have hlen : j < (compileAt (offset + 1) depth refs l).length := by rw [compileAt_length]; exact hj
          simpa [compileAt, List.getElem?_append_left hlen, Nat.add_assoc, Nat.add_comm 1 j] using h1
        · intro j hj
          have h1 := hg.2.1 (j + 1) (by simp [Formula.size]; omega)
          have hlen : j < (sigTableAt lts (fun _ => 0) depth pol env l).length := by rw [sigTableAt_length]; exact hj
          simpa [sigTableAt, List.getElem?_append_left hlen, Nat.add_assoc, Nat.add_comm 1 j] using h1
        · intro idx; have hr := hg.2.2 idx
          cases hcase : refs idx with
          | observation _ => trivial
          | binder b =>
              rw [hcase] at hr
              obtain ⟨k, d, ch, bp, hn, hlt, hbd, hbp, hpin⟩ := hr
              simp only [Formula.isPositiveIn, Bool.and_eq_true] at hpin
              exact ⟨k, d, ch, bp, hn, by omega, hbd, hbp, hpin.1⟩
      have hg_r : CompileGeom lts nodes baseTab (offset + 1 + l.size) depth pol refs env rf := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          have h1 := hg.1 (l.size + j + 1) (by simp [Formula.size]; omega)
          have hlen : (compileAt (offset + 1) depth refs l).length = l.size := compileAt_length _ _ _ _
          have hge : (compileAt (offset + 1) depth refs l).length ≤ l.size + j := by omega
          have heq : offset + (l.size + j + 1) = offset + 1 + l.size + j := by omega
          rw [heq] at h1
          simp only [compileAt, List.getElem?_cons_succ, List.getElem?_append_right hge, hlen,
            Nat.add_sub_cancel_left] at h1; exact h1
        · intro j hj
          have h1 := hg.2.1 (l.size + j + 1) (by simp [Formula.size]; omega)
          have hlen : (sigTableAt lts (fun _ => 0) depth pol env l).length = l.size := sigTableAt_length _ _ _ _ _ _
          have hge : (sigTableAt lts (fun _ => 0) depth pol env l).length ≤ l.size + j := by omega
          have heq : offset + (l.size + j + 1) = offset + 1 + l.size + j := by omega
          rw [heq] at h1
          simp only [sigTableAt, List.getElem?_cons_succ, List.getElem?_append_right hge, hlen,
            Nat.add_sub_cancel_left] at h1; exact h1
        · intro idx; have hr := hg.2.2 idx
          cases hcase : refs idx with
          | observation _ => trivial
          | binder b =>
              rw [hcase] at hr
              obtain ⟨k, d, ch, bp, hn, hlt, hbd, hbp, hpin⟩ := hr
              simp only [Formula.isPositiveIn, Bool.and_eq_true] at hpin
              exact ⟨k, d, ch, bp, hn, by omega, hbd, hbp, hpin.2⟩
      obtain ⟨hl1, hl2⟩ := ihl (offset + 1) depth pol refs env hpos.1 hg_l
      obtain ⟨hr1, hr2⟩ := ihr (offset + 1 + l.size) depth pol refs env hpos.2 hg_r
      refine ⟨fun j hj => ?_, fun j hj kind d ch hfp => ?_⟩
      · cases j with
        | zero =>
            have h1 := hg.1 0 (by simp [Formula.size])
            have h2 := hg.2.1 0 (by simp [Formula.size])
            have hl0 := hg_l.2.1 0 (formula_size_positive l)
            have hr0 := hg_r.2.1 0 (formula_size_positive rf)
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h2
            simp only [Nat.add_zero] at hl0 hr0
            have h0l : 0 < (sigTableAt lts (fun _ => 0) depth pol env l).length := by rw [sigTableAt_length]; exact formula_size_positive l
            have h0r : 0 < (sigTableAt lts (fun _ => 0) depth pol env rf).length := by rw [sigTableAt_length]; exact formula_size_positive rf
            rw [List.getElem?_eq_getElem h0l] at hl0
            rw [List.getElem?_eq_getElem h0r] at hr0
            simp only [Nat.add_zero]
            rw [h1]
            have hsl := formula_size_positive l; have hsr := formula_size_positive rf
            have hlp := (sigTableAt_head_props lts (fun _ => 0) depth pol env l hpos.1).1
            have hrp := (sigTableAt_head_props lts (fun _ => 0) depth pol env rf hpos.2).1
            exact ⟨by omega, by simp [Formula.size]; omega, by omega, by simp [Formula.size]; omega,
              _, _, _, h2, hl0, hr0, hlp, hrp⟩
        | succ j' =>
            by_cases hjl : j' < l.size
            · have hres := hl1 j' hjl
              have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
              rw [hadd]
              cases hn : nodes[(offset + 1) + j']? with
              | none => trivial
              | some nd =>
                  rw [hn] at hres
                  have hs : (offset + 1) + l.size ≤ offset + (Formula.disj l rf).size := by simp [Formula.size]; omega
                  cases nd with
                  | negation c => exact ⟨hres.1, by omega, hres.2.2⟩
                  | conjunction a b => exact ⟨hres.1, by omega, hres.2.2.1, by omega, hres.2.2.2.2⟩
                  | disjunction a b => exact ⟨hres.1, by omega, hres.2.2.1, by omega, hres.2.2.2.2⟩
                  | diamond _ c => exact ⟨hres.1, by omega, hres.2.2⟩
                  | box _ c => exact ⟨hres.1, by omega, hres.2.2⟩
                  | fixedPoint _ d c => exact ⟨hres.1, hres.2.1, by omega, hres.2.2.2⟩
                  | «variable» b =>
                      obtain ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, hc⟩ := hres
                      refine ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, ?_⟩
                      rcases hc with hex | ⟨hge, hlt, hbd⟩
                      · exact Or.inl hex
                      · exact Or.inr ⟨by omega, by omega, hbd⟩
                  | _ => trivial
            · have hjr : j' - l.size < rf.size := by simp [Formula.size] at hj; omega
              have hres := hr1 (j' - l.size) hjr
              have hadd : offset + (j' + 1) = (offset + 1 + l.size) + (j' - l.size) := by omega
              have hsize : offset + (Formula.disj l rf).size = (offset + 1 + l.size) + rf.size := by simp [Formula.size]; omega
              rw [hadd, hsize]
              cases hn : nodes[(offset + 1 + l.size) + (j' - l.size)]? with
              | none => trivial
              | some nd =>
                  rw [hn] at hres
                  cases nd with
                  | «variable» b =>
                      obtain ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, hc⟩ := hres
                      refine ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, ?_⟩
                      rcases hc with hex | ⟨hge, hlt, hbd⟩
                      · exact Or.inl hex
                      · exact Or.inr ⟨by omega, hlt, hbd⟩
                  | _ => exact hres
      · cases j with
        | zero =>
            simp only [Nat.add_zero] at hfp
            have h1 := hg.1 0 (by simp [Formula.size]); simp [compileAt] at h1; rw [h1] at hfp; cases hfp
        | succ j' =>
            by_cases hjl : j' < l.size
            · have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
              rw [hadd] at hfp ⊢
              obtain ⟨hi, h1, h2, h3⟩ := hl2 j' hjl kind d ch hfp
              exact ⟨hi, h1, by simp [Formula.size]; omega, h3⟩
            · have hjr : j' - l.size < rf.size := by simp [Formula.size] at hj; omega
              have hadd : offset + (j' + 1) = (offset + 1 + l.size) + (j' - l.size) := by omega
              rw [hadd] at hfp ⊢
              obtain ⟨hi, h1, h2, h3⟩ := hr2 (j' - l.size) hjr kind d ch hfp
              exact ⟨hi, h1, by simp [Formula.size]; omega, h3⟩
  | diamond a c ih =>
      simp only [fixedPointsPositive] at hpos
      have hg_c : CompileGeom lts nodes baseTab (offset + 1) depth pol refs env c := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj; simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using hg.1 (j + 1) (by simp [Formula.size]; omega)
        · intro j hj; simpa [sigTableAt, Nat.add_assoc, Nat.add_comm 1 j] using hg.2.1 (j + 1) (by simp [Formula.size]; omega)
        · intro idx; have hr := hg.2.2 idx
          cases hcase : refs idx with
          | observation _ => trivial
          | binder b =>
              rw [hcase] at hr
              obtain ⟨k, d, ch, bp, hn, hlt, hbd, hbp, hpin⟩ := hr
              exact ⟨k, d, ch, bp, hn, by omega, hbd, hbp, by simpa [Formula.isPositiveIn] using hpin⟩
      obtain ⟨hc1, hc2⟩ := ih (offset + 1) depth pol refs env hpos hg_c
      refine ⟨fun j hj => ?_, fun j hj kind d ch hfp => ?_⟩
      · cases j with
        | zero =>
            have h1 := hg.1 0 (by simp [Formula.size])
            have h2 := hg.2.1 0 (by simp [Formula.size])
            have hc0 := hg_c.2.1 0 (formula_size_positive c)
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h2
            simp only [Nat.add_zero] at hc0
            have h0c : 0 < (sigTableAt lts (fun _ => 0) depth pol env c).length := by rw [sigTableAt_length]; exact formula_size_positive c
            rw [List.getElem?_eq_getElem h0c] at hc0
            simp only [Nat.add_zero]
            rw [h1]
            have hsc := formula_size_positive c
            have hcp := (sigTableAt_head_props lts (fun _ => 0) depth pol env c hpos).1
            exact ⟨by omega, by simp [Formula.size]; omega, _, _, h2, hc0, hcp⟩
        | succ j' =>
            have hj' : j' < c.size := by simp [Formula.size] at hj; omega
            have hres := hc1 j' hj'
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            have hsize : offset + (Formula.diamond a c).size = (offset + 1) + c.size := by simp [Formula.size]; omega
            rw [hadd, hsize]
            cases hn : nodes[(offset + 1) + j']? with
            | none => trivial
            | some nd =>
                rw [hn] at hres
                cases nd with
                | «variable» b =>
                    obtain ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, hc⟩ := hres
                    refine ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, ?_⟩
                    rcases hc with hex | ⟨hge, hlt, hbd⟩
                    · exact Or.inl hex
                    · exact Or.inr ⟨by omega, hlt, hbd⟩
                | _ => exact hres
      · cases j with
        | zero =>
            simp only [Nat.add_zero] at hfp
            have h1 := hg.1 0 (by simp [Formula.size]); simp [compileAt] at h1; rw [h1] at hfp; cases hfp
        | succ j' =>
            have hj' : j' < c.size := by simp [Formula.size] at hj; omega
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            rw [hadd] at hfp ⊢
            obtain ⟨hi, h1, h2, h3⟩ := hc2 j' hj' kind d ch hfp
            exact ⟨hi, h1, by simp [Formula.size]; omega, h3⟩
  | box a c ih =>
      simp only [fixedPointsPositive] at hpos
      have hg_c : CompileGeom lts nodes baseTab (offset + 1) depth pol refs env c := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj; simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using hg.1 (j + 1) (by simp [Formula.size]; omega)
        · intro j hj; simpa [sigTableAt, Nat.add_assoc, Nat.add_comm 1 j] using hg.2.1 (j + 1) (by simp [Formula.size]; omega)
        · intro idx; have hr := hg.2.2 idx
          cases hcase : refs idx with
          | observation _ => trivial
          | binder b =>
              rw [hcase] at hr
              obtain ⟨k, d, ch, bp, hn, hlt, hbd, hbp, hpin⟩ := hr
              exact ⟨k, d, ch, bp, hn, by omega, hbd, hbp, by simpa [Formula.isPositiveIn] using hpin⟩
      obtain ⟨hc1, hc2⟩ := ih (offset + 1) depth pol refs env hpos hg_c
      refine ⟨fun j hj => ?_, fun j hj kind d ch hfp => ?_⟩
      · cases j with
        | zero =>
            have h1 := hg.1 0 (by simp [Formula.size])
            have h2 := hg.2.1 0 (by simp [Formula.size])
            have hc0 := hg_c.2.1 0 (formula_size_positive c)
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            simp only [Nat.add_zero, sigTableAt, List.getElem?_cons_zero] at h2
            simp only [Nat.add_zero] at hc0
            have h0c : 0 < (sigTableAt lts (fun _ => 0) depth pol env c).length := by rw [sigTableAt_length]; exact formula_size_positive c
            rw [List.getElem?_eq_getElem h0c] at hc0
            simp only [Nat.add_zero]
            rw [h1]
            have hsc := formula_size_positive c
            have hcp := (sigTableAt_head_props lts (fun _ => 0) depth pol env c hpos).1
            exact ⟨by omega, by simp [Formula.size]; omega, _, _, h2, hc0, hcp⟩
        | succ j' =>
            have hj' : j' < c.size := by simp [Formula.size] at hj; omega
            have hres := hc1 j' hj'
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            have hsize : offset + (Formula.box a c).size = (offset + 1) + c.size := by simp [Formula.size]; omega
            rw [hadd, hsize]
            cases hn : nodes[(offset + 1) + j']? with
            | none => trivial
            | some nd =>
                rw [hn] at hres
                cases nd with
                | «variable» b =>
                    obtain ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, hc⟩ := hres
                    refine ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, ?_⟩
                    rcases hc with hex | ⟨hge, hlt, hbd⟩
                    · exact Or.inl hex
                    · exact Or.inr ⟨by omega, hlt, hbd⟩
                | _ => exact hres
      · cases j with
        | zero =>
            simp only [Nat.add_zero] at hfp
            have h1 := hg.1 0 (by simp [Formula.size]); simp [compileAt] at h1; rw [h1] at hfp; cases hfp
        | succ j' =>
            have hj' : j' < c.size := by simp [Formula.size] at hj; omega
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            rw [hadd] at hfp ⊢
            obtain ⟨hi, h1, h2, h3⟩ := hc2 j' hj' kind d ch hfp
            exact ⟨hi, h1, by simp [Formula.size]; omega, h3⟩
  | mu body ih =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      let envB :=
        if pol then env.extend ((fixedStep lts true env body)^[0] ∅)
        else env.extend (sat lts env (.mu body))
      have hg_b : CompileGeom lts nodes baseTab (offset + 1) (depth + 1) pol
          (extendVariableReferences refs offset) envB body := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj; simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using hg.1 (j + 1) (by simp [Formula.size]; omega)
        · intro j hj
          have h1 := hg.2.1 (j + 1) (by simp [Formula.size]; omega)
          cases pol <;> simpa [sigTableAt, envB, Nat.add_assoc, Nat.add_comm 1 j] using h1
        · intro idx
          refine Fin.cases ?_ ?_ idx
          · simp only [extendVariableReferences, Fin.cases_zero]
            have h0 := hg.1 0 (by simp [Formula.size]); simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h0
            have ht0 := hg.2.1 0 (by simp [Formula.size])
            have hbp : baseTab[offset]?.map SigEntry.pol = some pol := by
              cases pol <;> (simp only [Nat.add_zero, sigTableAt, ↓reduceIte, Bool.false_eq_true, List.getElem?_cons_zero] at ht0; simp [ht0])
            exact ⟨.least, depth, offset + 1, pol, h0, Nat.lt_succ_self _, Nat.lt_succ_self _, hbp,
              by simpa [Formula.isPositive] using hpos.1⟩
          · intro prev
            simp only [extendVariableReferences, Fin.cases_succ]
            have hr := hg.2.2 prev
            cases hcase : refs prev with
            | observation _ => trivial
            | binder b =>
                rw [hcase] at hr
                obtain ⟨k, d, ch, bp, hn, hlt, hbd, hbp, hpin⟩ := hr
                exact ⟨k, d, ch, bp, hn, by omega, by omega, hbp, by simpa [Formula.isPositiveIn] using hpin⟩
      obtain ⟨hb1, hb2⟩ := ih (offset + 1) (depth + 1) pol _ envB hpos.2 hg_b
      refine ⟨fun j hj => ?_, fun j hj kind d ch hfp => ?_⟩
      · cases j with
        | zero =>
            have h1 := hg.1 0 (by simp [Formula.size])
            have h2 := hg.2.1 0 (by simp [Formula.size])
            have hb0 := hg_b.2.1 0 (formula_size_positive body)
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            simp only [Nat.add_zero] at hb0
            have h0b : 0 < (sigTableAt lts (fun _ => 0) (depth + 1) pol envB body).length := by rw [sigTableAt_length]; exact formula_size_positive body
            rw [List.getElem?_eq_getElem h0b] at hb0
            simp only [Nat.add_zero]
            rw [h1]
            have hsb := formula_size_positive body
            have hbp := (sigTableAt_head_props lts (fun _ => 0) (depth + 1) pol envB body hpos.2).1
            cases pol <;>
              (simp only [Nat.add_zero, sigTableAt, ↓reduceIte, Bool.false_eq_true, List.getElem?_cons_zero] at h2;
               exact ⟨le_rfl, by omega, by simp [Formula.size]; omega, _, _, h2, hb0, hbp⟩)
        | succ j' =>
            have hj' : j' < body.size := by simp [Formula.size] at hj; omega
            have hres := hb1 j' hj'
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            have hsize : offset + (Formula.mu body).size = (offset + 1) + body.size := by simp [Formula.size]; omega
            rw [hadd, hsize]
            cases hn : nodes[(offset + 1) + j']? with
            | none => trivial
            | some nd =>
                rw [hn] at hres
                cases nd with
                | fixedPoint _ d c => exact ⟨by omega, hres.2.1, hres.2.2⟩
                | «variable» b =>
                    obtain ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, hc⟩ := hres
                    refine ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, ?_⟩
                    rcases hc with ⟨idx, hidx⟩ | ⟨hge, hlt, hbd⟩
                    · refine Fin.cases (motive := fun i => extendVariableReferences refs offset i = .binder b → _) ?_ ?_ idx hidx
                      · intro h0'; simp only [extendVariableReferences, Fin.cases_zero, VariableReference.binder.injEq] at h0'
                        subst h0'
                        have h0 := hg.1 0 (by simp [Formula.size]); simp [compileAt] at h0; rw [h0] at hn'; cases hn'
                        exact Or.inr ⟨le_rfl, by have := formula_size_positive body; omega, le_rfl⟩
                      · intro prev hp'; simp only [extendVariableReferences, Fin.cases_succ] at hp'
                        exact Or.inl ⟨prev, hp'⟩
                    · exact Or.inr ⟨by omega, hlt, by omega⟩
                | _ => exact hres
      · cases j with
        | zero =>
            simp only [Nat.add_zero] at hfp ⊢
            have h0 := hg.1 0 (by simp [Formula.size]); simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h0
            rw [h0] at hfp; cases hfp
            refine ⟨offset + (Formula.mu body).size, by simp [Formula.size], le_rfl, ?_⟩
            intro v hv1 hv2
            constructor
            · intro t ht
              by_cases hveq : v = offset
              · subst hveq; rw [h0] at ht ⊢; simp [Node.targets] at ht; subst ht
                have := formula_size_positive body
                exact ⟨by omega, by simp [Formula.size]; omega⟩
              · have hv' : v - (offset + 1) < body.size := by simp [Formula.size] at hv2; omega
                have hres := hb1 (v - (offset + 1)) hv'
                have hv_eq : (offset + 1) + (v - (offset + 1)) = v := by omega
                rw [hv_eq] at hres
                have hsize : (offset + 1) + body.size = offset + (Formula.mu body).size := by simp [Formula.size]; omega
                cases hn : nodes[v]? with
                | none => simp [hn] at ht
                | some nd =>
                    rw [hn] at ht hres
                    cases nd with
                    | truth _ | observation _ => simp [Node.targets] at ht
                    | «variable» _ => trivial
                    | negation c => simp [Node.targets] at ht; subst ht; exact ⟨hres.1, by omega⟩
                    | conjunction a b =>
                        simp [Node.targets] at ht
                        rcases ht with rfl | rfl
                        · exact ⟨hres.1, by omega⟩
                        · exact ⟨hres.2.2.1, by omega⟩
                    | disjunction a b =>
                        simp [Node.targets] at ht
                        rcases ht with rfl | rfl
                        · exact ⟨hres.1, by omega⟩
                        · exact ⟨hres.2.2.1, by omega⟩
                    | diamond _ c => simp [Node.targets] at ht; subst ht; exact ⟨hres.1, by omega⟩
                    | box _ c => simp [Node.targets] at ht; subst ht; exact ⟨hres.1, by omega⟩
                    | fixedPoint _ _ c => simp [Node.targets] at ht; subst ht; exact ⟨hres.2.1, by omega⟩
            · intro b hvb
              have hne : v ≠ offset := by intro heq; subst heq; rw [h0] at hvb; cases hvb
              have hv' : v - (offset + 1) < body.size := by simp [Formula.size] at hv2; omega
              have hres := hb1 (v - (offset + 1)) hv'
              have hv_eq : (offset + 1) + (v - (offset + 1)) = v := by omega
              rw [hv_eq, hvb] at hres
              obtain ⟨bk, bd, bc, _, _, hbn, _, _, _, hc⟩ := hres
              refine ⟨bk, bd, bc, hbn, ?_⟩
              rcases hc with ⟨idx, hidx⟩ | ⟨hge, hlt, hbd⟩
              · refine Fin.cases (motive := fun i => extendVariableReferences refs offset i = .binder b → _) ?_ ?_ idx hidx
                · intro h0'; simp only [extendVariableReferences, Fin.cases_zero, VariableReference.binder.injEq] at h0'
                  exact Or.inl h0'.symm
                · intro prev hp'; simp only [extendVariableReferences, Fin.cases_succ] at hp'
                  have hr := hg.2.2 prev; rw [hp'] at hr
                  obtain ⟨k', bd', c', _, hbn', _, hbd', _, _⟩ := hr
                  rw [hbn] at hbn'; cases hbn'
                  exact Or.inr (Or.inr hbd')
              · exact Or.inr (Or.inl ⟨by omega, by simp [Formula.size]; omega, by omega⟩)
        | succ j' =>
            have hj' : j' < body.size := by simp [Formula.size] at hj; omega
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            rw [hadd] at hfp ⊢
            obtain ⟨hi, h1, h2, h3⟩ := hb2 j' hj' kind d ch hfp
            exact ⟨hi, h1, by simp [Formula.size]; omega, h3⟩
  | nu body ih =>
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      let envB :=
        if pol then env.extend (sat lts env (.nu body))
        else env.extend (((fixedStep lts false env body)^[0] ∅)ᶜ)
      have hg_b : CompileGeom lts nodes baseTab (offset + 1) (depth + 1) pol
          (extendVariableReferences refs offset) envB body := by
        refine ⟨?_, ?_, ?_⟩
        · intro j hj; simpa [compileAt, Nat.add_assoc, Nat.add_comm 1 j] using hg.1 (j + 1) (by simp [Formula.size]; omega)
        · intro j hj
          have h1 := hg.2.1 (j + 1) (by simp [Formula.size]; omega)
          cases pol <;> simpa [sigTableAt, envB, Nat.add_assoc, Nat.add_comm 1 j] using h1
        · intro idx
          refine Fin.cases ?_ ?_ idx
          · simp only [extendVariableReferences, Fin.cases_zero]
            have h0 := hg.1 0 (by simp [Formula.size]); simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h0
            have ht0 := hg.2.1 0 (by simp [Formula.size])
            have hbp : baseTab[offset]?.map SigEntry.pol = some pol := by
              cases pol <;> (simp only [Nat.add_zero, sigTableAt, ↓reduceIte, Bool.false_eq_true, List.getElem?_cons_zero] at ht0; simp [ht0])
            exact ⟨.greatest, depth, offset + 1, pol, h0, Nat.lt_succ_self _, Nat.lt_succ_self _, hbp,
              by simpa [Formula.isPositive] using hpos.1⟩
          · intro prev
            simp only [extendVariableReferences, Fin.cases_succ]
            have hr := hg.2.2 prev
            cases hcase : refs prev with
            | observation _ => trivial
            | binder b =>
                rw [hcase] at hr
                obtain ⟨k, d, ch, bp, hn, hlt, hbd, hbp, hpin⟩ := hr
                exact ⟨k, d, ch, bp, hn, by omega, by omega, hbp, by simpa [Formula.isPositiveIn] using hpin⟩
      obtain ⟨hb1, hb2⟩ := ih (offset + 1) (depth + 1) pol _ envB hpos.2 hg_b
      refine ⟨fun j hj => ?_, fun j hj kind d ch hfp => ?_⟩
      · cases j with
        | zero =>
            have h1 := hg.1 0 (by simp [Formula.size])
            have h2 := hg.2.1 0 (by simp [Formula.size])
            have hb0 := hg_b.2.1 0 (formula_size_positive body)
            simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h1
            simp only [Nat.add_zero] at hb0
            have h0b : 0 < (sigTableAt lts (fun _ => 0) (depth + 1) pol envB body).length := by rw [sigTableAt_length]; exact formula_size_positive body
            rw [List.getElem?_eq_getElem h0b] at hb0
            simp only [Nat.add_zero]
            rw [h1]
            have hsb := formula_size_positive body
            have hbp := (sigTableAt_head_props lts (fun _ => 0) (depth + 1) pol envB body hpos.2).1
            cases pol <;>
              (simp only [Nat.add_zero, sigTableAt, ↓reduceIte, Bool.false_eq_true, List.getElem?_cons_zero] at h2;
               exact ⟨le_rfl, by omega, by simp [Formula.size]; omega, _, _, h2, hb0, hbp⟩)
        | succ j' =>
            have hj' : j' < body.size := by simp [Formula.size] at hj; omega
            have hres := hb1 j' hj'
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            have hsize : offset + (Formula.nu body).size = (offset + 1) + body.size := by simp [Formula.size]; omega
            rw [hadd, hsize]
            cases hn : nodes[(offset + 1) + j']? with
            | none => trivial
            | some nd =>
                rw [hn] at hres
                cases nd with
                | fixedPoint _ d c => exact ⟨by omega, hres.2.1, hres.2.2⟩
                | «variable» b =>
                    obtain ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, hc⟩ := hres
                    refine ⟨k, bd, ch, eu, eb, hn', heu, heb, hp, ?_⟩
                    rcases hc with ⟨idx, hidx⟩ | ⟨hge, hlt, hbd⟩
                    · refine Fin.cases (motive := fun i => extendVariableReferences refs offset i = .binder b → _) ?_ ?_ idx hidx
                      · intro h0'; simp only [extendVariableReferences, Fin.cases_zero, VariableReference.binder.injEq] at h0'
                        subst h0'
                        have h0 := hg.1 0 (by simp [Formula.size]); simp [compileAt] at h0; rw [h0] at hn'; cases hn'
                        exact Or.inr ⟨le_rfl, by have := formula_size_positive body; omega, le_rfl⟩
                      · intro prev hp'; simp only [extendVariableReferences, Fin.cases_succ] at hp'
                        exact Or.inl ⟨prev, hp'⟩
                    · exact Or.inr ⟨by omega, hlt, by omega⟩
                | _ => exact hres
      · cases j with
        | zero =>
            simp only [Nat.add_zero] at hfp ⊢
            have h0 := hg.1 0 (by simp [Formula.size]); simp only [Nat.add_zero, compileAt, List.getElem?_cons_zero] at h0
            rw [h0] at hfp; cases hfp
            refine ⟨offset + (Formula.nu body).size, by simp [Formula.size], le_rfl, ?_⟩
            intro v hv1 hv2
            constructor
            · intro t ht
              by_cases hveq : v = offset
              · subst hveq; rw [h0] at ht ⊢; simp [Node.targets] at ht; subst ht
                have := formula_size_positive body
                exact ⟨by omega, by simp [Formula.size]; omega⟩
              · have hv' : v - (offset + 1) < body.size := by simp [Formula.size] at hv2; omega
                have hres := hb1 (v - (offset + 1)) hv'
                have hv_eq : (offset + 1) + (v - (offset + 1)) = v := by omega
                rw [hv_eq] at hres
                have hsize : (offset + 1) + body.size = offset + (Formula.nu body).size := by simp [Formula.size]; omega
                cases hn : nodes[v]? with
                | none => simp [hn] at ht
                | some nd =>
                    rw [hn] at ht hres
                    cases nd with
                    | truth _ | observation _ => simp [Node.targets] at ht
                    | «variable» _ => trivial
                    | negation c => simp [Node.targets] at ht; subst ht; exact ⟨hres.1, by omega⟩
                    | conjunction a b =>
                        simp [Node.targets] at ht
                        rcases ht with rfl | rfl
                        · exact ⟨hres.1, by omega⟩
                        · exact ⟨hres.2.2.1, by omega⟩
                    | disjunction a b =>
                        simp [Node.targets] at ht
                        rcases ht with rfl | rfl
                        · exact ⟨hres.1, by omega⟩
                        · exact ⟨hres.2.2.1, by omega⟩
                    | diamond _ c => simp [Node.targets] at ht; subst ht; exact ⟨hres.1, by omega⟩
                    | box _ c => simp [Node.targets] at ht; subst ht; exact ⟨hres.1, by omega⟩
                    | fixedPoint _ _ c => simp [Node.targets] at ht; subst ht; exact ⟨hres.2.1, by omega⟩
            · intro b hvb
              have hne : v ≠ offset := by intro heq; subst heq; rw [h0] at hvb; cases hvb
              have hv' : v - (offset + 1) < body.size := by simp [Formula.size] at hv2; omega
              have hres := hb1 (v - (offset + 1)) hv'
              have hv_eq : (offset + 1) + (v - (offset + 1)) = v := by omega
              rw [hv_eq, hvb] at hres
              obtain ⟨bk, bd, bc, _, _, hbn, _, _, _, hc⟩ := hres
              refine ⟨bk, bd, bc, hbn, ?_⟩
              rcases hc with ⟨idx, hidx⟩ | ⟨hge, hlt, hbd⟩
              · refine Fin.cases (motive := fun i => extendVariableReferences refs offset i = .binder b → _) ?_ ?_ idx hidx
                · intro h0'; simp only [extendVariableReferences, Fin.cases_zero, VariableReference.binder.injEq] at h0'
                  exact Or.inl h0'.symm
                · intro prev hp'; simp only [extendVariableReferences, Fin.cases_succ] at hp'
                  have hr := hg.2.2 prev; rw [hp'] at hr
                  obtain ⟨k', bd', c', _, hbn', _, hbd', _, _⟩ := hr
                  rw [hbn] at hbn'; cases hbn'
                  exact Or.inr (Or.inr hbd')
              · exact Or.inr (Or.inl ⟨by omega, by simp [Formula.size]; omega, by omega⟩)
        | succ j' =>
            have hj' : j' < body.size := by simp [Formula.size] at hj; omega
            have hadd : offset + (j' + 1) = (offset + 1) + j' := by omega
            rw [hadd] at hfp ⊢
            obtain ⟨hi, h1, h2, h3⟩ := hb2 j' hj' kind d ch hfp
            exact ⟨hi, h1, by simp [Formula.size]; omega, h3⟩

/-- Instantiated syntactic geometry for a compiled `program`. -/
private theorem program_geom
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation) :
    let baseTab := programSigTable program model true (fun _ => 0)
    -- 1. Every legal `gameEdge` preserves `addrRootPol`.
    (∀ u v : Position State Action Observation program,
      program.gameEdge model u v = true →
      addrRootPol program model v.address v.polarity =
        addrRootPol program model u.address u.polarity) ∧
    -- 2. Every non-variable non-self-loop edge strictly increases `address.val`.
    (∀ u v : Position State Action Observation program,
      program.gameEdge model u v = true →
      (match program.nodeAt u with
       | .truth _ | .observation _ | .variable _ => False
       | .diamond a _ | .box a _ => model.system.hasSuccessor u.state a = true
       | _ => True) →
      u.address.val < v.address.val) ∧
    -- 3. Every fixed-point node has a closed preorder interval `[b, hi)`.
    (∀ b, b < program.nodes.length → ∀ kind d c,
      program.nodes[b]? = some (.fixedPoint kind d c) →
      ∃ hi, b < hi ∧ hi ≤ program.nodes.length ∧
        ∀ v, b ≤ v → v < hi →
          (∀ t ∈ (program.nodes[v]?.map Node.targets).getD [],
            match program.nodes[v]? with
            | some (.variable _) => True
            | _ => v < t ∧ t < hi) ∧
          (∀ b', program.nodes[v]? = some (.variable b') →
            ∃ bk bd bc, program.nodes[b']? = some (.fixedPoint bk bd bc) ∧
              (b' = b ∨ (b < b' ∧ b' < hi ∧ d < bd) ∨ bd < d))) ∧
    -- 4. Every variable occurrence has the same base polarity as its binder.
    (∀ u b (hu : u < program.nodes.length) (hb : b < program.nodes.length),
      program.nodes[u]? = some (.variable b) →
      (baseTab[u]'(by rw [programSigTable_length]; exact hu)).pol =
      (baseTab[b]'(by rw [programSigTable_length]; exact hb)).pol) := by
  have hg0 : CompileGeom model.system.toLTS program.nodes
      (programSigTable program model true (fun _ => 0)) 0 0 true
      (fun i => .observation (program.observation i)) (program.semanticEnv model) program.formula :=
    ⟨fun j _ => by simp [Program.nodes], fun j _ => by simp [programSigTable], fun _ => trivial⟩
  obtain ⟨hf1, hf2⟩ := compileGeom_facts model.system.toLTS program.nodes
    (programSigTable program model true (fun _ => 0)) 0 0 true
    (fun i => .observation (program.observation i)) (program.semanticEnv model)
    program.formula program.positive hg0
  have hlen := program.nodes_length
  have htablen := programSigTable_length program model true (fun _ => 0)
  have hget_node : ∀ u : Position State Action Observation program,
      program.nodes[u.address.val]? = some (program.nodeAt u) := by
    intro u; rw [List.getElem?_eq_getElem u.address.isLt]; rfl
  have hbase_eq : ∀ (k : Nat) (hk : k < program.nodes.length) (e : SigEntry State),
      (programSigTable program model true (fun _ => 0))[k]? = some e →
      ((programSigTable program model true (fun _ => 0))[k]'(by rw [htablen]; exact hk)).pol = e.pol := by
    intro k hk e he
    have hk' : k < (programSigTable program model true (fun _ => 0)).length := by rw [htablen]; exact hk
    rw [List.getElem?_eq_getElem hk'] at he
    exact congrArg SigEntry.pol (Option.some.inj he)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `addrRootPol` preserved by `gameEdge`
    intro u v hedge
    have hgu := hf1 u.address.val (by omega)
    simp only [Nat.zero_add, hget_node u] at hgu
    cases hn : program.nodeAt u with
    | truth _ | observation _ =>
        simp only [Program.gameEdge, hn, decide_eq_true_eq] at hedge; subst hedge; rfl
    | negation c =>
        rw [hn] at hgu
        obtain ⟨_, _, eu, ec, heu, hec, hpol⟩ := hgu
        simp only [Program.gameEdge, hn, Program.toggledStateAndPolarity, Program.addressIs,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
        obtain ⟨⟨_, hvp⟩, hva⟩ := hedge
        unfold addrRootPol
        have hu' := hbase_eq u.address.val u.address.isLt eu heu
        have hv' := hbase_eq v.address.val v.address.isLt ec (by rwa [hva])
        rw [hu', hv', hvp, hpol]
        cases u.polarity <;> cases eu.pol <;> rfl
    | conjunction l r | disjunction l r =>
        rw [hn] at hgu
        obtain ⟨_, _, _, _, eu, el, er, heu, hel, her, hpl, hpr⟩ := hgu
        simp only [Program.gameEdge, hn, Program.sameStateAndPolarity, Program.addressIs,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
        obtain ⟨⟨_, hvp⟩, hva | hva⟩ := hedge
        · unfold addrRootPol
          rw [hbase_eq u.address.val u.address.isLt eu heu,
              hbase_eq v.address.val v.address.isLt el (by rwa [hva]), hvp, hpl]
        · unfold addrRootPol
          rw [hbase_eq u.address.val u.address.isLt eu heu,
              hbase_eq v.address.val v.address.isLt er (by rwa [hva]), hvp, hpr]
    | diamond a c | box a c =>
        rw [hn] at hgu
        obtain ⟨_, _, eu, ec, heu, hec, hpol⟩ := hgu
        simp only [Program.gameEdge, hn, Program.modalEdge] at hedge
        by_cases hs : model.system.hasSuccessor u.state a = true
        · simp only [hs, ↓reduceIte, Bool.and_eq_true, Program.addressIs, beq_iff_eq, decide_eq_true_eq] at hedge
          obtain ⟨⟨_, hva⟩, hvp⟩ := hedge
          unfold addrRootPol
          rw [hbase_eq u.address.val u.address.isLt eu heu,
              hbase_eq v.address.val v.address.isLt ec (by rwa [hva]), hvp, hpol]
        · have hns : model.system.hasSuccessor u.state a = false := Bool.eq_false_of_not_eq_true hs
          simp only [hns, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hedge; subst hedge; rfl
    | fixedPoint _ _ c =>
        rw [hn] at hgu
        obtain ⟨_, _, _, eu, ec, heu, hec, hpol⟩ := hgu
        simp only [Program.gameEdge, hn, Program.sameStateAndPolarity, Program.addressIs,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
        obtain ⟨⟨_, hvp⟩, hva⟩ := hedge
        unfold addrRootPol
        rw [hbase_eq u.address.val u.address.isLt eu heu,
            hbase_eq v.address.val v.address.isLt ec (by rwa [hva]), hvp, hpol]
    | «variable» b =>
        rw [hn] at hgu
        obtain ⟨_, _, _, eu, eb, _, heu, heb, hpol, _⟩ := hgu
        simp only [Program.gameEdge, hn, Program.sameStateAndPolarity, Program.addressIs,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
        obtain ⟨⟨_, hvp⟩, hva⟩ := hedge
        unfold addrRootPol
        rw [hbase_eq u.address.val u.address.isLt eu heu,
            hbase_eq v.address.val v.address.isLt eb (by rwa [hva]), hvp, hpol]
  · -- 2. Strict address increase on non-variable non-self-loop edges
    intro u v hedge hcond
    have hgu := hf1 u.address.val (by omega)
    simp only [Nat.zero_add, hget_node u] at hgu
    cases hn : program.nodeAt u with
    | truth _ | observation _ | «variable» _ => rw [hn] at hcond; exact False.elim hcond
    | negation c =>
        rw [hn] at hgu
        simp only [Program.gameEdge, hn, Program.toggledStateAndPolarity, Program.addressIs,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
        rw [hedge.2]; exact hgu.1
    | conjunction l r | disjunction l r =>
        rw [hn] at hgu
        simp only [Program.gameEdge, hn, Program.sameStateAndPolarity, Program.addressIs,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
        rcases hedge.2 with hva | hva <;> rw [hva]
        · exact hgu.1
        · exact hgu.2.2.1
    | diamond a c | box a c =>
        rw [hn] at hgu hcond
        simp only [Program.gameEdge, hn, Program.modalEdge, hcond, ↓reduceIte, Bool.and_eq_true,
          Program.addressIs, beq_iff_eq, decide_eq_true_eq] at hedge
        rw [hedge.1.2]; exact hgu.1
    | fixedPoint _ _ c =>
        rw [hn] at hgu
        simp only [Program.gameEdge, hn, Program.sameStateAndPolarity, Program.addressIs,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
        rw [hedge.2]; exact hgu.2.1
  · -- 3. Closed preorder interval `[b, hi)` for every fixed-point node
    intro b _hb kind d c hfp
    obtain ⟨hi, h1, h2, h3⟩ := hf2 b (by omega) kind d c (by simpa using hfp)
    exact ⟨hi, by omega, by omega, by simpa using h3⟩
  · -- 4. Variable base polarity = binder base polarity
    intro u b hu hb huv
    have hgu := hf1 u (by omega)
    simp only [Nat.zero_add, huv] at hgu
    obtain ⟨_, _, _, eu, eb, _, heu, heb, hpol, _⟩ := hgu
    rw [hbase_eq u hu eu heu, hbase_eq b hb eb heb, hpol]

/-- **Dual Play Disjointness Theorem**:
    No game position `root` can simultaneously admit a parity-winning strategy at `root`
    and a parity-winning strategy at `dualPos root`. -/
theorem dual_not_both_parityWinning
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation)
    (root : Position State Action Observation program)
    (strat₁ strat₂ : Strategy (Position State Action Observation program))
    (hwin₁ : strat₁.ParityWinning (program.game model) root)
    (hwin₂ : strat₂.ParityWinning (program.game model) (dualPos root)) :
    False := by
  classical
  -- Step 1: Build the joint play `(p₁ i, dualPos (p₁ i))` controlled by both `strat₁` and `strat₂`
  let stepPair (u : Position State Action Observation program) :
      Position State Action Observation program :=
    if program.gameOwner u = .verifier then strat₁.next u
    else dualPos (strat₂.next (dualPos u))
  let p₁ : Nat → Position State Action Observation program :=
    fun i => stepPair^[i] root
  have hact_both : ∀ i, strat₁.active (p₁ i) = true ∧ strat₂.active (dualPos (p₁ i)) = true := by
    intro i
    induction i with
    | zero => exact ⟨hwin₁.1.1, hwin₂.1.1⟩
    | succ i ih =>
        obtain ⟨ha1, ha2⟩ := ih
        have hp_succ : p₁ (i + 1) = stepPair (p₁ i) := Function.iterate_succ_apply' stepPair i root
        rw [hp_succ]
        rcases gameOwner_dual_or_unique program model (p₁ i) with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2, huniq⟩
        · -- `p₁ i` is verifier, `dualPos (p₁ i)` is falsifier
          have hst : stepPair (p₁ i) = strat₁.next (p₁ i) := by simp [stepPair, ho1]
          rw [hst]
          obtain ⟨⟨t1, hctrl1⟩, hcl1⟩ := hwin₁.1.2 (p₁ i) ha1
          have ht1 : t1 = strat₁.next (p₁ i) := by simpa [Strategy.ControlledEdge, Program.game, ho1] using hctrl1.2
          subst ht1
          have hedge2 : program.gameEdge model (dualPos (p₁ i)) (dualPos (strat₁.next (p₁ i))) = true := by
            rw [gameEdge_dual]; exact hctrl1.1
          have hctrl2 : strat₂.ControlledEdge (program.game model) (dualPos (p₁ i)) (dualPos (strat₁.next (p₁ i))) :=
            ⟨hedge2, by simp [Program.game, ho2]⟩
          exact ⟨hcl1 _ hctrl1, (hwin₂.1.2 _ ha2).2 _ hctrl2⟩
        · -- `p₁ i` is falsifier, `dualPos (p₁ i)` is verifier
          have hst : stepPair (p₁ i) = dualPos (strat₂.next (dualPos (p₁ i))) := by simp [stepPair, ho1]
          rw [hst, dualPos_dualPos]
          obtain ⟨⟨t2, hctrl2⟩, hcl2⟩ := hwin₂.1.2 (dualPos (p₁ i)) ha2
          have ht2 : t2 = strat₂.next (dualPos (p₁ i)) := by simpa [Strategy.ControlledEdge, Program.game, ho2] using hctrl2.2
          subst ht2
          have hedge1 : program.gameEdge model (p₁ i) (dualPos (strat₂.next (dualPos (p₁ i)))) = true := by
            have hge2 : program.gameEdge model (dualPos (p₁ i)) (strat₂.next (dualPos (p₁ i))) = true := hctrl2.1
            rw [← gameEdge_dual, dualPos_dualPos] at hge2; exact hge2
          have hctrl1 : strat₁.ControlledEdge (program.game model) (p₁ i) (dualPos (strat₂.next (dualPos (p₁ i)))) :=
            ⟨hedge1, by simp [Program.game, ho1]⟩
          exact ⟨(hwin₁.1.2 _ ha1).2 _ hctrl1, hcl2 _ hctrl2⟩
        · -- Both verifier, deterministic unique edge.
          have hst : stepPair (p₁ i) = strat₁.next (p₁ i) := by simp [stepPair, ho1]
          rw [hst]
          obtain ⟨⟨t1, hctrl1⟩, hcl1⟩ := hwin₁.1.2 (p₁ i) ha1
          obtain ⟨⟨t2, hctrl2⟩, hcl2⟩ := hwin₂.1.2 (dualPos (p₁ i)) ha2
          have ht1 : t1 = strat₁.next (p₁ i) := by simpa [Strategy.ControlledEdge, Program.game, ho1] using hctrl1.2
          have ht2 : t2 = strat₂.next (dualPos (p₁ i)) := by simpa [Strategy.ControlledEdge, Program.game, ho2] using hctrl2.2
          subst ht1; subst ht2
          have hedge1' : program.gameEdge model (p₁ i) (dualPos (strat₂.next (dualPos (p₁ i)))) = true := by
            have hge2 : program.gameEdge model (dualPos (p₁ i)) (strat₂.next (dualPos (p₁ i))) = true := hctrl2.1
            rw [← gameEdge_dual, dualPos_dualPos] at hge2; exact hge2
          have heq : strat₁.next (p₁ i) = dualPos (strat₂.next (dualPos (p₁ i))) :=
            huniq _ _ hctrl1.1 hedge1'
          rw [heq, dualPos_dualPos]
          exact ⟨by rw [← heq]; exact hcl1 _ hctrl1, hcl2 _ hctrl2⟩
  have hctrl_both : ∀ i,
      strat₁.ControlledEdge (program.game model) (p₁ i) (p₁ (i + 1)) ∧
      strat₂.ControlledEdge (program.game model) (dualPos (p₁ i)) (dualPos (p₁ (i + 1))) := by
    intro i
    obtain ⟨ha1, ha2⟩ := hact_both i
    have hp_succ : p₁ (i + 1) = stepPair (p₁ i) := Function.iterate_succ_apply' stepPair i root
    rw [hp_succ]
    rcases gameOwner_dual_or_unique program model (p₁ i) with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2, huniq⟩
    · have hst : stepPair (p₁ i) = strat₁.next (p₁ i) := by simp [stepPair, ho1]
      rw [hst]
      obtain ⟨⟨t1, hctrl1⟩, _⟩ := hwin₁.1.2 (p₁ i) ha1
      have ht1 : t1 = strat₁.next (p₁ i) := by simpa [Strategy.ControlledEdge, Program.game, ho1] using hctrl1.2
      subst ht1
      have hedge2 : (program.game model).edge (dualPos (p₁ i)) (dualPos (strat₁.next (p₁ i))) = true := by
        change program.gameEdge model (dualPos (p₁ i)) (dualPos (strat₁.next (p₁ i))) = true
        rw [gameEdge_dual]; exact hctrl1.1
      exact ⟨hctrl1, ⟨hedge2, by simp [Program.game, ho2]⟩⟩
    · have hst : stepPair (p₁ i) = dualPos (strat₂.next (dualPos (p₁ i))) := by simp [stepPair, ho1]
      rw [hst, dualPos_dualPos]
      obtain ⟨⟨t2, hctrl2⟩, _⟩ := hwin₂.1.2 (dualPos (p₁ i)) ha2
      have ht2 : t2 = strat₂.next (dualPos (p₁ i)) := by simpa [Strategy.ControlledEdge, Program.game, ho2] using hctrl2.2
      subst ht2
      have hedge1 : program.gameEdge model (p₁ i) (dualPos (strat₂.next (dualPos (p₁ i)))) = true := by
        have hge2 : program.gameEdge model (dualPos (p₁ i)) (strat₂.next (dualPos (p₁ i))) = true := hctrl2.1
        rw [← gameEdge_dual, dualPos_dualPos] at hge2; exact hge2
      exact ⟨⟨hedge1, by simp [Program.game, ho1]⟩, hctrl2⟩
    · have hst : stepPair (p₁ i) = strat₁.next (p₁ i) := by simp [stepPair, ho1]
      rw [hst]
      obtain ⟨⟨t1, hctrl1⟩, _⟩ := hwin₁.1.2 (p₁ i) ha1
      obtain ⟨⟨t2, hctrl2⟩, _⟩ := hwin₂.1.2 (dualPos (p₁ i)) ha2
      have ht1 : t1 = strat₁.next (p₁ i) := by simpa [Strategy.ControlledEdge, Program.game, ho1] using hctrl1.2
      have ht2 : t2 = strat₂.next (dualPos (p₁ i)) := by simpa [Strategy.ControlledEdge, Program.game, ho2] using hctrl2.2
      subst ht1; subst ht2
      have hedge1' : program.gameEdge model (p₁ i) (dualPos (strat₂.next (dualPos (p₁ i)))) = true := by
        have hge2 : program.gameEdge model (dualPos (p₁ i)) (strat₂.next (dualPos (p₁ i))) = true := hctrl2.1
        rw [← gameEdge_dual, dualPos_dualPos] at hge2; exact hge2
      have heq : strat₁.next (p₁ i) = dualPos (strat₂.next (dualPos (p₁ i))) := huniq _ _ hctrl1.1 hedge1'
      exact ⟨hctrl1, by rw [heq, dualPos_dualPos]; exact hctrl2⟩
  let play₁ : strat₁.Play (program.game model) root :=
    ⟨p₁, rfl, fun i => (hctrl_both i).1⟩
  let play₂ : strat₂.Play (program.game model) (dualPos root) :=
    ⟨fun i => dualPos (p₁ i), rfl, fun i => (hctrl_both i).2⟩
  -- Step 2: Finite-state recurrence set `InfPos` and eventual cutoff
  let InfPos : Finset (Position State Action Observation program) :=
    Finset.univ.filter (fun q => Set.Infinite {i : Nat | p₁ i = q})
  have hinf_ne : InfPos.Nonempty := by
    obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber p₁
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, Set.infinite_coe_iff.mp hq⟩⟩
  have hex_cutoff : ∃ cutoff : Nat, ∀ i, cutoff ≤ i → p₁ i ∈ InfPos := by
    let FinPos : Finset (Position State Action Observation program) :=
      Finset.univ.filter (fun q => ¬ Set.Infinite {i : Nat | p₁ i = q})
    have hbdd : ∀ q ∈ FinPos, ∃ B : Nat, ∀ i, p₁ i = q → i < B := by
      intro q hq
      have hfin : Set.Finite {i : Nat | p₁ i = q} := by
        have := (Finset.mem_filter.mp hq).2
        rwa [Set.Infinite, not_not] at this
      obtain ⟨B, hB⟩ := hfin.bddAbove
      exact ⟨B + 1, fun i hi => Nat.lt_succ_of_le (hB hi)⟩
    let Bfn : Position State Action Observation program → Nat := fun q =>
      if h : q ∈ FinPos then Classical.choose (hbdd q h) else 0
    refine ⟨FinPos.sup Bfn, fun i hi => ?_⟩
    by_contra hnotin
    have hq_fin : p₁ i ∈ FinPos := by
      simp only [FinPos, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [InfPos, Finset.mem_filter, Finset.mem_univ, true_and] at hnotin
      exact hnotin
    have hspec := Classical.choose_spec (hbdd (p₁ i) hq_fin) i rfl
    have hle : Bfn (p₁ i) ≤ FinPos.sup Bfn := Finset.le_sup hq_fin
    have hval : Bfn (p₁ i) = Classical.choose (hbdd (p₁ i) hq_fin) := by simp [Bfn, hq_fin]
    rw [hval] at hle
    omega
  obtain ⟨cutoff, hcutoff⟩ := hex_cutoff
  -- Step 3: `addrRootPol` is invariant along `p₁`.
  obtain ⟨hgeom_pol, hgeom_inc, hgeom_int, hgeom_varpol⟩ := program_geom program model
  have hrootpol_const : ∀ i,
      addrRootPol program model (p₁ i).address (p₁ i).polarity =
      addrRootPol program model root.address root.polarity := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (hgeom_pol (p₁ i) (p₁ (i + 1)) (hctrl_both i).1.1).trans ih
  -- Step 4: Case split on whether any terminal or dead modal appears in `InfPos`
  let isSink (q : Position State Action Observation program) : Prop :=
    match program.nodeAt q with
    | .truth _ | .observation _ => True
    | .diamond a _ | .box a _ => model.system.hasSuccessor q.state a = false
    | _ => False
  by_cases hsink : ∃ q ∈ InfPos, isSink q
  · obtain ⟨q, hq_inf, hq_sink⟩ := hsink
    have hq_set : Set.Infinite {i : Nat | p₁ i = q} := (Finset.mem_filter.mp hq_inf).2
    obtain ⟨i0, hi0_eq, hi0_ge⟩ := hq_set.exists_gt cutoff
    -- Any sink self-loops deterministically, so `p₁ (i0 + k) = q` for all `k`.
    have hconst_q : ∀ k, p₁ (i0 + k) = q := by
      intro k
      induction k with
      | zero => exact hi0_eq
      | succ k ih =>
          have hedge : program.gameEdge model (p₁ (i0 + k)) (p₁ (i0 + k + 1)) = true :=
            (hctrl_both (i0 + k)).1.1
          rw [ih] at hedge
          cases hn : program.nodeAt q with
          | truth _ | observation _ =>
              unfold Program.gameEdge at hedge; rw [hn] at hedge
              simp only [decide_eq_true_eq] at hedge; exact hedge
          | diamond a _ | box a _ =>
              simp only [isSink, hn] at hq_sink
              unfold Program.gameEdge at hedge; rw [hn] at hedge
              simp only [Program.modalEdge, hq_sink, Bool.false_eq_true,
                ↓reduceIte, decide_eq_true_eq] at hedge; exact hedge
          | _ => simp [isSink, hn] at hq_sink
    -- One of `q` and `dualPos q` has priority 1 (odd), the other has priority 0.
    have hprio_sum : program.gamePriority model q + program.gamePriority model (dualPos q) = 1 := by
      have hna : program.nodeAt (dualPos q) = program.nodeAt q := rfl
      have hpol_cases := Bool.eq_false_or_eq_true q.polarity
      cases hn : program.nodeAt q with
      | truth v =>
          unfold Program.gamePriority; rw [hna, hn]; dsimp only
          simp only [Program.terminalWins, dualPos]
          cases v <;> rcases hpol_cases with hp | hp <;> simp [hp]
      | observation lab =>
          unfold Program.gamePriority; rw [hna, hn]; dsimp only
          simp only [Program.terminalWins, dualPos]
          rcases Bool.eq_false_or_eq_true (model.holds q.state lab) with hm | hm <;>
            rcases hpol_cases with hp | hp <;> simp [hm, hp]
      | diamond a _ =>
          simp only [isSink, hn] at hq_sink
          unfold Program.gamePriority; rw [hna, hn]; dsimp only
          simp only [dualPos, hq_sink, Bool.false_eq_true, ↓reduceIte, Program.deadModalWins]
          rcases hpol_cases with hp | hp <;> simp [hp]
      | box a _ =>
          simp only [isSink, hn] at hq_sink
          unfold Program.gamePriority; rw [hna, hn]; dsimp only
          simp only [dualPos, hq_sink, Bool.false_eq_true, ↓reduceIte, Program.deadModalWins]
          rcases hpol_cases with hp | hp <;> simp [hp]
      | _ => simp [isSink, hn] at hq_sink
    have hge_inf : Set.Infinite {i : Nat | i0 ≤ i} :=
      Set.infinite_of_injective_forall_mem (f := fun k : Nat => i0 + k)
        (fun _ _ h => Nat.add_left_cancel h) (fun k => Nat.le_add_right i0 k)
    by_cases hp1 : program.gamePriority model q = 1
    · apply hwin₁.2 play₁
      refine ⟨1, ⟨0, rfl⟩, hge_inf.mono fun i hi => ?_, i0, fun i hi => ?_⟩
      · have hpi : p₁ i = q := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; exact hconst_q k
        change program.gamePriority model (p₁ i) = 1; rw [hpi, hp1]
      · have hpi : p₁ i = q := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; exact hconst_q k
        change program.gamePriority model (p₁ i) ≤ 1; rw [hpi, hp1]
    · have hp2 : program.gamePriority model (dualPos q) = 1 := by omega
      apply hwin₂.2 play₂
      refine ⟨1, ⟨0, rfl⟩, hge_inf.mono fun i hi => ?_, i0, fun i hi => ?_⟩
      · have hpi : p₁ i = q := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; exact hconst_q k
        change program.gamePriority model (dualPos (p₁ i)) = 1; rw [hpi, hp2]
      · have hpi : p₁ i = q := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; exact hconst_q k
        change program.gamePriority model (dualPos (p₁ i)) ≤ 1; rw [hpi, hp2]
  · -- Step 5: No sinks in `InfPos`, so there must be a `.variable` node in `InfPos`.
    push Not at hsink
    let InfVars : Finset (Position State Action Observation program) :=
      InfPos.filter (fun q => match program.nodeAt q with | .variable _ => true | _ => false)
    have hvars_ne : InfVars.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hinc : ∀ k, k ≤ (p₁ (cutoff + k)).address.val := by
        intro k
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
            have hmem : p₁ (cutoff + k) ∈ InfPos := hcutoff (cutoff + k) (by omega)
            have hnosink := hsink (p₁ (cutoff + k)) hmem
            have hnovar : ∀ b, program.nodeAt (p₁ (cutoff + k)) ≠ .variable b := by
              intro b hvb
              have hmv : p₁ (cutoff + k) ∈ InfVars := Finset.mem_filter.mpr ⟨hmem, by simp [hvb]⟩
              rw [hempty] at hmv; exact Finset.notMem_empty _ hmv
            have hlt : (p₁ (cutoff + k)).address.val < (p₁ (cutoff + (k + 1))).address.val := by
              apply hgeom_inc (p₁ (cutoff + k)) (p₁ (cutoff + k + 1)) (hctrl_both _).1.1
              cases hn : program.nodeAt (p₁ (cutoff + k)) with
              | truth _ | observation _ => exact hnosink (by simp [isSink, hn])
              | «variable» b => exact hnovar b hn
              | diamond a _ | box a _ =>
                  cases hs : model.system.hasSuccessor (p₁ (cutoff + k)).state a
                  · exact False.elim (hnosink (by simp [isSink, hn, hs]))
                  · exact hs
              | _ => trivial
            omega
      have hbig := hinc program.nodes.length
      have hlt := (p₁ (cutoff + program.nodes.length)).address.isLt
      omega
    -- Map each variable node in `InfVars` to its binder's lexical depth
    let varDepth (q : Position State Action Observation program) : Nat :=
      match program.nodeAt q with
      | .variable b =>
          match program.nodes[b]? with
          | some (.fixedPoint _ d _) => d
          | _ => 0
      | _ => 0
    obtain ⟨qStar, hqStar_mem, hqStar_min⟩ := Finset.exists_min_image InfVars varDepth hvars_ne
    have hqStar_inf : qStar ∈ InfPos := (Finset.mem_filter.mp hqStar_mem).1
    have hqStar_isvar : ∃ bStar, program.nodeAt qStar = .variable bStar := by
      have hf := (Finset.mem_filter.mp hqStar_mem).2
      cases hn : program.nodeAt qStar <;> simp [hn] at hf
      exact ⟨_, rfl⟩
    obtain ⟨bStar, hbStar_node⟩ := hqStar_isvar
    have hbStar_mem : (.variable bStar : Node Action Observation) ∈ program.nodes := by
      rw [← hbStar_node]; exact List.get_mem program.nodes qStar.address
    obtain ⟨kindStar, minD, childStar, hbStar_fp⟩ := program.variable_target_fixedPoint bStar hbStar_mem
    have hbStar_lt : bStar < program.nodes.length := (List.getElem?_eq_some_iff.mp hbStar_fp).1
    have hminD_eq : varDepth qStar = minD := by simp [varDepth, hbStar_node, hbStar_fp]
    have hminD_lt_D : minD < program.formula.altDepth := by
      have hmem_fp : (.fixedPoint kindStar minD childStar : Node Action Observation) ∈ program.nodes := by
        have := List.getElem?_eq_some_iff.mp hbStar_fp
        rcases this with ⟨hlt, hget⟩
        rw [← hget]; exact List.getElem_mem hlt
      simpa [Program.nodes] using compileAt_fixedPoint_depth_lt 0 0
        (fun i => .observation (program.observation i)) program.formula kindStar minD childStar hmem_fp
    -- Preorder closed interval `[bStar, hi)` for binder `bStar`.
    obtain ⟨hi, hb_lt_hi, hhi_le, hinterval⟩ := hgeom_int bStar hbStar_lt kindStar minD childStar hbStar_fp
    -- Pick a visit `i0 ≥ cutoff` to `qStar`; then `p₁ (i0 + 1)` enters `bStar`, and `p₁` never leaves `[bStar, hi)`.
    have hqStar_set : Set.Infinite {i : Nat | p₁ i = qStar} := (Finset.mem_filter.mp hqStar_inf).2
    obtain ⟨i0, hi0_eq, hi0_ge⟩ := hqStar_set.exists_gt cutoff
    have hp1_enters : (p₁ (i0 + 1)).address.val = bStar := by
      have hedge : program.gameEdge model (p₁ i0) (p₁ (i0 + 1)) = true := (hctrl_both i0).1.1
      rw [hi0_eq] at hedge
      unfold Program.gameEdge at hedge; rw [hbStar_node] at hedge
      simp only [Program.sameStateAndPolarity, Program.addressIs,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
      exact hedge.2
    have hstays : ∀ k, bStar ≤ (p₁ (i0 + 1 + k)).address.val ∧ (p₁ (i0 + 1 + k)).address.val < hi := by
      intro k
      induction k with
      | zero => simp [hp1_enters]; exact hb_lt_hi
      | succ k ih =>
          have hcur_inf : p₁ (i0 + 1 + k) ∈ InfPos := hcutoff (i0 + 1 + k) (by omega)
          have hcur_nosink := hsink (p₁ (i0 + 1 + k)) hcur_inf
          have hedge : program.gameEdge model (p₁ (i0 + 1 + k)) (p₁ (i0 + 1 + k + 1)) = true :=
            (hctrl_both (i0 + 1 + k)).1.1
          have hcur_addr_node : program.nodes[(p₁ (i0 + 1 + k)).address.val]? = some (program.nodeAt (p₁ (i0 + 1 + k))) := by
            rw [List.getElem?_eq_getElem (p₁ (i0 + 1 + k)).address.isLt]; rfl
          obtain ⟨htgt_prop, hvar_prop⟩ := hinterval (p₁ (i0 + 1 + k)).address.val ih.1 ih.2
          have hidx_eq : i0 + 1 + (k + 1) = (i0 + 1 + k) + 1 := by omega
          rw [hidx_eq]
          cases hn : program.nodeAt (p₁ (i0 + 1 + k)) with
          | truth _ | observation _ => exact False.elim (hcur_nosink (by simp [isSink, hn]))
          | negation c =>
              unfold Program.gameEdge at hedge; rw [hn] at hedge
              simp only [Program.toggledStateAndPolarity, Program.addressIs,
                Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
              have hc_mem : c ∈ (program.nodes[(p₁ (i0 + 1 + k)).address.val]?.map Node.targets).getD [] := by
                rw [hcur_addr_node, hn]; simp [Node.targets]
              have hct := htgt_prop c hc_mem
              rw [hcur_addr_node, hn] at hct; dsimp only at hct
              rw [hedge.2]; omega
          | conjunction l r | disjunction l r =>
              unfold Program.gameEdge at hedge; rw [hn] at hedge
              simp only [Program.sameStateAndPolarity, Program.addressIs,
                Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
              rcases hedge.2 with hta | hta
              · have hm : l ∈ (program.nodes[(p₁ (i0 + 1 + k)).address.val]?.map Node.targets).getD [] := by
                  rw [hcur_addr_node, hn]; simp [Node.targets]
                have hct := htgt_prop l hm; rw [hcur_addr_node, hn] at hct; dsimp only at hct; rw [hta]; omega
              · have hm : r ∈ (program.nodes[(p₁ (i0 + 1 + k)).address.val]?.map Node.targets).getD [] := by
                  rw [hcur_addr_node, hn]; simp [Node.targets]
                have hct := htgt_prop r hm; rw [hcur_addr_node, hn] at hct; dsimp only at hct; rw [hta]; omega
          | diamond a c | box a c =>
              have hsuc : model.system.hasSuccessor (p₁ (i0 + 1 + k)).state a = true := by
                cases hs : model.system.hasSuccessor (p₁ (i0 + 1 + k)).state a
                · exact False.elim (hcur_nosink (by simp [isSink, hn, hs]))
                · rfl
              unfold Program.gameEdge at hedge; rw [hn] at hedge
              simp only [Program.modalEdge, hsuc, ↓reduceIte, Bool.and_eq_true,
                Program.addressIs, beq_iff_eq, decide_eq_true_eq] at hedge
              have hm : c ∈ (program.nodes[(p₁ (i0 + 1 + k)).address.val]?.map Node.targets).getD [] := by
                rw [hcur_addr_node, hn]; simp [Node.targets]
              have hct := htgt_prop c hm; rw [hcur_addr_node, hn] at hct; dsimp only at hct; rw [hedge.1.2]; omega
          | fixedPoint _ _ c =>
              unfold Program.gameEdge at hedge; rw [hn] at hedge
              simp only [Program.sameStateAndPolarity, Program.addressIs,
                Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
              have hm : c ∈ (program.nodes[(p₁ (i0 + 1 + k)).address.val]?.map Node.targets).getD [] := by
                rw [hcur_addr_node, hn]; simp [Node.targets]
              have hct := htgt_prop c hm; rw [hcur_addr_node, hn] at hct; dsimp only at hct; rw [hedge.2]; omega
          | «variable» b' =>
              unfold Program.gameEdge at hedge; rw [hn] at hedge
              simp only [Program.sameStateAndPolarity, Program.addressIs,
                Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
              have hmv : p₁ (i0 + 1 + k) ∈ InfVars := Finset.mem_filter.mpr ⟨hcur_inf, by simp [hn]⟩
              obtain ⟨bk, bd, bc, hbfp, hcase_b⟩ := hvar_prop b' (by rw [hcur_addr_node, hn])
              have hvd : varDepth (p₁ (i0 + 1 + k)) = bd := by simp [varDepth, hn, hbfp]
              have hge_minD : minD ≤ bd := by have := hqStar_min _ hmv; omega
              rw [hedge.2]
              rcases hcase_b with rfl | ⟨h1, h2, _⟩ | hlt_minD
              · exact ⟨le_rfl, hb_lt_hi⟩
              · exact ⟨by omega, h2⟩
              · omega
    -- Step 6: Bound priorities for all `i ≥ i0 + 1` on both `play₁` and `play₂`.
    let P₁ := Program.binderPriority (program.formula.altDepth - 1) kindStar minD qStar.polarity
    let P₂ := Program.binderPriority (program.formula.altDepth - 1) kindStar minD (!qStar.polarity)
    have hbound_both : ∀ i, i0 + 1 ≤ i →
        program.gamePriority model (p₁ i) ≤ P₁ ∧
        program.gamePriority model (dualPos (p₁ i)) ≤ P₂ := by
      intro i hi_ge
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi_ge
      have hmem_inf : p₁ (i0 + 1 + k) ∈ InfPos := hcutoff (i0 + 1 + k) (by omega)
      have hnosink := hsink (p₁ (i0 + 1 + k)) hmem_inf
      have hin := hstays k
      have hcur_addr_node : program.nodes[(p₁ (i0 + 1 + k)).address.val]? = some (program.nodeAt (p₁ (i0 + 1 + k))) := by
        rw [List.getElem?_eq_getElem (p₁ (i0 + 1 + k)).address.isLt]; rfl
      have hna : program.nodeAt (dualPos (p₁ (i0 + 1 + k))) = program.nodeAt (p₁ (i0 + 1 + k)) := rfl
      cases hn : program.nodeAt (p₁ (i0 + 1 + k)) with
      | truth _ | observation _ => exact False.elim (hnosink (by simp [isSink, hn]))
      | diamond a _ | box a _ =>
          have hsuc : model.system.hasSuccessor (p₁ (i0 + 1 + k)).state a = true := by
            cases hs : model.system.hasSuccessor (p₁ (i0 + 1 + k)).state a
            · exact False.elim (hnosink (by simp [isSink, hn, hs]))
            · rfl
          unfold Program.gamePriority; rw [hna, hn]
          simp [dualPos, hsuc]
      | negation _ | conjunction _ _ | disjunction _ _ | fixedPoint _ _ _ =>
          unfold Program.gamePriority; rw [hna, hn]; simp
      | «variable» b' =>
          have hmv : p₁ (i0 + 1 + k) ∈ InfVars := Finset.mem_filter.mpr ⟨hmem_inf, by simp [hn]⟩
          obtain ⟨_, hvar_prop⟩ := hinterval (p₁ (i0 + 1 + k)).address.val hin.1 hin.2
          obtain ⟨bk, bd, bc, hbfp, hcase_b⟩ := hvar_prop b' (by rw [hcur_addr_node, hn])
          have hvd : varDepth (p₁ (i0 + 1 + k)) = bd := by simp [varDepth, hn, hbfp]
          have hge_minD : minD ≤ bd := by have := hqStar_min _ hmv; omega
          have hbd_le : bd ≤ program.formula.altDepth - 1 := by
            have hmem_fp : (.fixedPoint bk bd bc : Node Action Observation) ∈ program.nodes := by
              rcases List.getElem?_eq_some_iff.mp hbfp with ⟨hlt, hget⟩
              rw [← hget]; exact List.getElem_mem hlt
            exact program.fixedPoint_depth_le_priorityCeiling bk bd bc hmem_fp
          have hpr1 : program.gamePriority model (p₁ (i0 + 1 + k)) =
              Program.binderPriority (program.formula.altDepth - 1) bk bd (p₁ (i0 + 1 + k)).polarity := by
            unfold Program.gamePriority; rw [hn]; dsimp only; rw [hbfp]
          have hpr2 : program.gamePriority model (dualPos (p₁ (i0 + 1 + k))) =
              Program.binderPriority (program.formula.altDepth - 1) bk bd (!(p₁ (i0 + 1 + k)).polarity) := by
            unfold Program.gamePriority; rw [hna, hn]; dsimp only; rw [hbfp]; rfl
          rw [hpr1, hpr2]
          rcases hcase_b with hb'_eq | ⟨_, _, hbd_gt⟩ | hlt_minD
          · -- `b' = bStar`: polarity must equal `qStar.polarity` by `addrRootPol` constancy.
            rw [hb'_eq] at hbfp hn
            rw [hbStar_fp] at hbfp; cases hbfp
            have hrp1 := hrootpol_const (i0 + 1 + k)
            have hrp0 := hrootpol_const i0; rw [hi0_eq] at hrp0
            have hrp_eq : addrRootPol program model (p₁ (i0 + 1 + k)).address (p₁ (i0 + 1 + k)).polarity =
                addrRootPol program model qStar.address qStar.polarity := hrp1.trans hrp0.symm
            have hbp_cur := hgeom_varpol (p₁ (i0 + 1 + k)).address.val bStar
              (p₁ (i0 + 1 + k)).address.isLt hbStar_lt (by rw [hcur_addr_node, hn])
            have hbp_star := hgeom_varpol qStar.address.val bStar
              qStar.address.isLt hbStar_lt (by rw [List.getElem?_eq_getElem qStar.address.isLt]; exact congrArg some hbStar_node)
            have hpol_eq : (p₁ (i0 + 1 + k)).polarity = qStar.polarity := by
              unfold addrRootPol at hrp_eq
              rw [hbp_cur, hbp_star] at hrp_eq
              rcases Bool.eq_false_or_eq_true (p₁ (i0 + 1 + k)).polarity with h1 | h1 <;>
                rcases Bool.eq_false_or_eq_true qStar.polarity with h2 | h2 <;>
                rcases Bool.eq_false_or_eq_true ((programSigTable program model true (fun _ => 0))[bStar]'(by
                  rw [programSigTable_length]; exact hbStar_lt)).pol with h3 | h3 <;>
                simp [h1, h2, h3] at hrp_eq ⊢
            rw [hpol_eq]; exact ⟨le_rfl, le_rfl⟩
          · -- `bd > minD`: strictly smaller priority on both plays.
            exact ⟨le_of_lt (Program.binderPriority_strict_anti_depth _ _ _ _ _ hbd_gt hbd_le),
                   le_of_lt (Program.binderPriority_strict_anti_depth _ _ _ _ _ hbd_gt hbd_le)⟩
          · omega
    -- Step 7: Exactly one of `P₁`, `P₂` is ODD → `BadOddDominant` on that play.
    have hqStar_p1 : program.gamePriority model qStar = P₁ := by
      unfold Program.gamePriority; rw [hbStar_node]; dsimp only; rw [hbStar_fp]
    have hqStar_p2 : program.gamePriority model (dualPos qStar) = P₂ := by
      have hna : program.nodeAt (dualPos qStar) = program.nodeAt qStar := rfl
      unfold Program.gamePriority; rw [hna, hbStar_node]; dsimp only; rw [hbStar_fp]; rfl
    cases hkp : kindStar.atPolarity qStar.polarity with
    | least =>
        have hodd₁ : Odd P₁ := (Program.binderPriority_odd_iff _ _ _ _).mpr hkp
        apply hwin₁.2 play₁
        refine ⟨P₁, hodd₁, hqStar_set.mono fun i hi => ?_,
          i0 + 1, fun i hi => (hbound_both i hi).1⟩
        change program.gamePriority model (p₁ i) = P₁; rw [hi, hqStar_p1]
    | greatest =>
        have hkp2 : kindStar.atPolarity (!qStar.polarity) = .least := by
          cases kindStar <;> cases hp : qStar.polarity <;>
            simp [FixedPointKind.atPolarity, FixedPointKind.dual, hp] at hkp ⊢
        have hodd₂ : Odd P₂ := (Program.binderPriority_odd_iff _ _ _ _).mpr hkp2
        apply hwin₂.2 play₂
        refine ⟨P₂, hodd₂, hqStar_set.mono fun i hi => ?_,
          i0 + 1, fun i hi => (hbound_both i hi).2⟩
        change program.gamePriority model (dualPos (p₁ i)) = P₂; rw [hi, hqStar_p2]

/-- **Global Soundness Theorem**: if there exists a globally parity-winning strategy for
    `program.initial s`, then `program.Denotes model s` holds. -/
theorem parityWinning_implies_denotes
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation) (s : State)
    (hwin : ∃ strategy : Strategy (Position State Action Observation program),
      strategy.ParityWinning (program.game model) (program.initial s)) :
    program.Denotes model s := by
  by_contra hnot
  have hsem_dual : program.SemanticallyCorrect model (dualPos (program.initial s)) := by
    simpa [Program.SemanticallyCorrect, dualPos, Program.initial, Program.Denotes,
      Program.semanticSet_root, sat] using hnot
  obtain ⟨strat₂, m₂, hvalid₂⟩ :=
    semanticallyCorrect_implies_exists_progressMeasure program model (dualPos (program.initial s)) hsem_dual
  obtain ⟨strat₁, hwin₁⟩ := hwin
  exact dual_not_both_parityWinning program model (program.initial s) strat₁ strat₂ hwin₁
    (ProgressMeasure.parity_sound hvalid₂)

/-- **Full Evaluation-Game Adequacy (Parity Strategies)**:
    `program.Denotes model s` iff there exists a globally parity-winning strategy. -/
theorem parityWinning_iff_denotes
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation) (s : State) :
    (∃ strategy : Strategy (Position State Action Observation program),
      strategy.ParityWinning (program.game model) (program.initial s)) ↔
      program.Denotes model s :=
  ⟨parityWinning_implies_denotes program model s, denotes_implies_exists_parityWinning program model s⟩

/-- **Full Evaluation-Game Adequacy (Progress Measures)**:
    `program.Denotes model s` iff there exist a strategy and a valid `ProgressMeasure`. -/
theorem exists_progressMeasure_iff_denotes
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation) (s : State) :
    (∃ (strategy : Strategy (Position State Action Observation program))
       (measure : ProgressMeasure (program.game model)),
       measure.Valid (program.game model) strategy (program.initial s)) ↔
      program.Denotes model s := by
  constructor
  · rintro ⟨strat, m, hm⟩
    exact parityWinning_implies_denotes program model s ⟨strat, ProgressMeasure.parity_sound hm⟩
  · exact denotes_implies_exists_progressMeasure program model s

/-! ### 3.7 Bridge to `FiniteMuCalculus.evaluate` (Direct Fixed-Point Iteration) -/

open Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus in
/-- Construct an executable `FiniteMuCalculus.Model` from a `FiniteModel`. -/
def finiteMuModel (model : FiniteModel State Action Observation) :
    Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus.Model model.system.toLTS where
  successors s a := Finset.univ.filter fun t => model.system.edge s a t = true
  successors_exact s a t := by simp [FiniteLTS.toLTS]

open Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus in
/-- Executable `FiniteMuCalculus.Environment` matching `program.semanticEnv model`. -/
def finiteMuEnv (program : Program Action Observation)
    (model : FiniteModel State Action Observation) :
    Environment State program.variableCount :=
  fun i => Finset.univ.filter fun s => model.holds s (program.observation i) = true

/-- **Executable Fixed-Point Iteration ↔ Parity-Game Winning Equivalence**:
    Direct finite Tarski `μ`/`ν` evaluation agrees exactly with the existence of a
    globally parity-winning strategy (and valid `ProgressMeasure`) in the evaluation game. -/
theorem decideDenotes_iff_exists_parityWinning
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation) (s : State) :
    s ∈ Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus.evaluate
        (finiteMuModel model) program.formula (finiteMuEnv program model) ↔
      ∃ strategy : Strategy (Position State Action Observation program),
        strategy.ParityWinning (program.game model) (program.initial s) := by
  rw [parityWinning_iff_denotes]
  have hev := Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus.evaluate_correct
    (finiteMuModel model) program.formula program.positive (finiteMuEnv program model) s
  have henv : (finiteMuEnv program model).meaning = program.semanticEnv model := by
    funext i; ext t
    simp [Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus.Environment.meaning,
      finiteMuEnv, Program.semanticEnv, FiniteModel.observationSet]
  rw [henv] at hev
  exact hev

end EvaluationGameAdequacy

/-! ## Section 4: Bridge Between Finite Regular Proof Graphs and Parity Strategies -/

section RegularProofGraphs

variable {State : Type uState} [Fintype State] [DecidableEq State]

/-- A finite regular proof graph over a parity game `game`:
    * `nodes`: finite set of active proof obligations (root must be present),
    * `choice`: verifier rule choice at each verifier-owned obligation,
    * `localClosed`: every active verifier node steps legally via `choice` inside `nodes`,
      and every active falsifier node has at least one legal successor and all its legal
      successors stay inside `nodes`,
    * `globalTrace`: every infinite path through the proof graph satisfies the even-dominant
      parity condition (`NoOddThresholdReturn` on the active subgraph). -/
structure RegularProofGraph (game : Game State) (root : State) where
  nodes : Finset State
  choice : State → State
  root_mem : root ∈ nodes
  verifier_closed : ∀ u ∈ nodes, game.owner u = .verifier →
    game.edge u (choice u) = true ∧ choice u ∈ nodes
  falsifier_closed : ∀ u ∈ nodes, game.owner u = .falsifier →
    (∃ v, game.edge u v = true) ∧ ∀ v, game.edge u v = true → v ∈ nodes

namespace RegularProofGraph

/-- Underlying `Parity.Strategy` of a finite regular proof graph. -/
def toStrategy {game : Game State} {root : State} (G : RegularProofGraph game root) :
    Strategy State where
  active s := decide (s ∈ G.nodes)
  next := G.choice

omit [Fintype State] in
theorem toStrategy_locallyValid {game : Game State} {root : State}
    (G : RegularProofGraph game root) :
    G.toStrategy.LocallyValid game root := by
  refine ⟨by simp [toStrategy, G.root_mem], ?_⟩
  intro u hu
  have hmem : u ∈ G.nodes := of_decide_eq_true hu
  cases hown : game.owner u with
  | verifier =>
      obtain ⟨he, hcm⟩ := G.verifier_closed u hmem hown
      refine ⟨⟨G.choice u, he, by simp [toStrategy, hown]⟩, ?_⟩
      intro v hctrl
      have hv : v = G.choice u := by simpa [Strategy.ControlledEdge, toStrategy, hown] using hctrl.2
      subst hv; exact decide_eq_true hcm
  | falsifier =>
      obtain ⟨⟨v0, hv0⟩, hcl⟩ := G.falsifier_closed u hmem hown
      refine ⟨⟨v0, hv0, by simp [hown]⟩, ?_⟩
      intro v hctrl
      exact decide_eq_true (hcl v hctrl.1)

/-- A regular proof graph is globally valid iff no odd-threshold cycle exists in its
    root-reachable subgraph (equivalently, its induced strategy is `ParityWinning`). -/
def GloballyValid {game : Game State} {root : State} (G : RegularProofGraph game root) : Prop :=
  G.toStrategy.ParityWinning game root

/-- Executable checker for regular proof graph validity. -/
def decideValid {game : Game State} {root : State} (G : RegularProofGraph game root) : Bool :=
  decideNoOddThresholdReturn game (execReachableRestriction game G.toStrategy root)

theorem decideValid_iff {game : Game State} {root : State} (G : RegularProofGraph game root) :
    G.decideValid = true ↔ G.GloballyValid := by
  have hloc := G.toStrategy_locallyValid
  have hpw := decideParityWinning_iff game G.toStrategy root
  simpa [decideValid, GloballyValid, decideParityWinning, hloc] using hpw

/-- Every locally valid `Strategy` induces a `RegularProofGraph` with identical plays. -/
def ofLocallyValidStrategy {game : Game State} {root : State}
    (strat : Strategy State) (hloc : strat.LocallyValid game root) :
    RegularProofGraph game root where
  nodes := Finset.univ.filter (fun s => strat.active s = true)
  choice := strat.next
  root_mem := Finset.mem_filter.mpr ⟨Finset.mem_univ root, hloc.1⟩
  verifier_closed u hu hown := by
    have hact : strat.active u = true := (Finset.mem_filter.mp hu).2
    obtain ⟨⟨v, hv⟩, hcl⟩ := hloc.2 u hact
    have hveq : v = strat.next u := by simpa [Strategy.ControlledEdge, hown] using hv.2
    subst hveq
    exact ⟨hv.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl _ hv⟩⟩
  falsifier_closed u hu hown := by
    have hact : strat.active u = true := (Finset.mem_filter.mp hu).2
    obtain ⟨⟨v, hv⟩, hcl⟩ := hloc.2 u hact
    exact ⟨⟨v, hv.1⟩, fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl w ⟨hw, by simp [hown]⟩⟩⟩

theorem exists_regularProofGraph_iff_denotes
    {Action : Type uAction} {Observation : Type uObservation}
    (program : Program Action Observation)
    (model : FiniteModel State Action Observation) (s : State) :
    (∃ G : RegularProofGraph (program.game model) (program.initial s), G.GloballyValid) ↔
      program.Denotes model s := by
  rw [← parityWinning_iff_denotes]
  constructor
  · rintro ⟨G, hG⟩; exact ⟨G.toStrategy, hG⟩
  · rintro ⟨strat, hwin⟩
    refine ⟨ofLocallyValidStrategy strat hwin.1, ?_⟩
    have hst : (ofLocallyValidStrategy strat hwin.1).toStrategy = strat := by
      cases strat with
      | mk act nxt =>
          simp only [ofLocallyValidStrategy, toStrategy]
          congr 1; funext x; cases h : act x <;> simp [h]
    rw [GloballyValid, hst]
    exact hwin

end RegularProofGraph

end RegularProofGraphs

/-! ## Section 5: Separating examples & Alternating `μ`/`ν` Examples -/

namespace GameControls

/-! ### 5.1 Control 1: Single Node with Self-Loop and No Success
    `μX.(success ∨ ◇X)` fails; `νX.◇X` SUCCEEDS on the very same loop. -/

def selfLoopLTS : ObservedLTS Unit Unit where
  edge _ _ _ := true
  success _ := false
  failure _ := false

/-- `μX. (success ∨ ◇X)` (ambient var 0 = `ObsLabel.success`). -/
def reachSuccessFormula : Formula Unit 1 :=
  .mu (.disj (.var 1) (.diamond () (.var 0)))

/-- `νX. ◇X` (unbounded continuation / productivity). -/
def foreverStepFormula : Formula Unit 0 :=
  .nu (.diamond () (.var 0))

def reachSuccessProg : Program Unit ObsLabel :=
  compilePositive reachSuccessFormula (fun _ => .success) rfl

def foreverStepProg : Program Unit ObsLabel :=
  compilePositive foreverStepFormula Fin.elim0 rfl

theorem control1_selfLoop_separates_mu_and_nu :
    ¬ reachSuccessProg.Denotes selfLoopLTS.toFiniteModel () ∧
    foreverStepProg.Denotes selfLoopLTS.toFiniteModel () ∧
    (¬ ∃ strat : Strategy _, strat.ParityWinning (reachSuccessProg.game selfLoopLTS.toFiniteModel)
        (reachSuccessProg.initial ())) ∧
    (∃ strat : Strategy _, strat.ParityWinning (foreverStepProg.game selfLoopLTS.toFiniteModel)
        (foreverStepProg.initial ())) := by
  have h1 : ¬ reachSuccessProg.Denotes selfLoopLTS.toFiniteModel () := by
    intro h
    have hEmpty : () ∈ (∅ : Set Unit) := h ∅ (by
      intro s hs
      rcases hs with hsucc | ⟨_, _, ht⟩
      · exact Bool.noConfusion hsucc
      · exact ht)
    exact hEmpty
  have h2 : foreverStepProg.Denotes selfLoopLTS.toFiniteModel () :=
    ⟨Set.univ, trivial, fun _ _ => ⟨(), rfl, trivial⟩⟩
  exact ⟨h1, h2,
    fun h => h1 ((parityWinning_iff_denotes _ _ _).mp h),
    (parityWinning_iff_denotes _ _ _).mpr h2⟩

/-! ### 5.2 Control 2: Add Branch to Success (`∃`-Reachability Holds, `∀`-Eventual Fails) -/

/-- Two-state system: `false` has both a self-loop (`false → false`) and an exit (`false → true`);
    `true` is a `success` state with self-loop. -/
def branchSuccessLTS : ObservedLTS Bool Unit where
  edge s _ t := if s then decide (t = true) else true
  success s := s
  failure _ := false

/-- `μX. (success ∨ (◇⊤ ∧ □X))`: universal eventual success (inevitability). -/
def inevitableSuccessFormula : Formula Unit 1 :=
  .mu (.disj (.var 1) (.conj (.diamond () .tt) (.box () (.var 0))))

def inevitableSuccessProg : Program Unit ObsLabel :=
  compilePositive inevitableSuccessFormula (fun _ => .success) rfl

theorem control2_branch_separates_existential_and_universal :
    reachSuccessProg.Denotes branchSuccessLTS.toFiniteModel false ∧
    ¬ inevitableSuccessProg.Denotes branchSuccessLTS.toFiniteModel false := by
  constructor
  · intro X hX
    have htrue : true ∈ X := hX true (Or.inl rfl)
    exact hX false (Or.inr ⟨true, rfl, htrue⟩)
  · intro h
    have hmem : false ∈ ({true} : Set Bool) := h {true} (by
      intro s hs
      rcases hs with hsucc | ⟨_, hall⟩
      · change s = true at hsucc; exact hsucc
      · cases s with
        | true => rfl
        | false =>
            have hfalse : false ∈ ({true} : Set Bool) := hall false rfl
            exact Bool.noConfusion hfalse)
    exact Bool.noConfusion hmem

/-! ### 5.3 Control 3: Deadlock (`□⊥` Vacuous) vs. Stuttering Totalization -/

def deadlockLTS : ObservedLTS Unit Unit where
  edge _ _ _ := false
  success _ := false
  failure _ := false

def boxFalseProg : Program Unit ObsLabel :=
  compilePositive (.box () .ff) Fin.elim0 rfl

theorem control3_deadlock_vs_stuttering :
    deadlockLTS.isDeadlock () () = true ∧
    boxFalseProg.Denotes deadlockLTS.toFiniteModel () ∧
    ¬ foreverStepProg.Denotes deadlockLTS.toFiniteModel () ∧
    ¬ boxFalseProg.Denotes deadlockLTS.stutterTotalize.toFiniteModel () ∧
    foreverStepProg.Denotes deadlockLTS.stutterTotalize.toFiniteModel () := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact Bool.noConfusion ht
  · rintro ⟨X, hx, hinv⟩
    obtain ⟨t, ht, _⟩ := hinv () hx
    exact Bool.noConfusion ht
  · intro h
    exact h () (by simp [LTS.successors, FiniteLTS.toLTS, FiniteLTS.hasSuccessor,
      ObservedLTS.toFiniteModel, ObservedLTS.stutterTotalize, ObservedLTS.isDeadlock, deadlockLTS])
  · exact ⟨Set.univ, trivial, fun _ _ => ⟨(), by simp [LTS.successors, FiniteLTS.toLTS,
      FiniteLTS.hasSuccessor, ObservedLTS.toFiniteModel, ObservedLTS.stutterTotalize,
      ObservedLTS.isDeadlock, deadlockLTS], trivial⟩⟩

/-! ### 5.4 Control 4: Accepting Exit Beside Losing Cycle
    Breaks naive "there exists a good cycle" / separates finite reachability from Büchi recurrence. -/

/-- Three states:
    * `0` (start, not success) branches to `1` (accepting exit, dead-end `success`) and `2` (losing self-loop, no success).
    * Finite reachability `μX.(success ∨ ◇X)` holds at `0` (via `0 → 1`).
    * Büchi recurrence `νZ. μY. ((success ∧ ◇Z) ∨ (¬success ∧ ◇Y))` fails at `0`:
      from `1` there is no outgoing edge, and `2` loops forever without ever seeing `success`. -/
def exitBesideLoopLTS : ObservedLTS (Fin 3) Unit where
  edge s _ t :=
    match s.val, t.val with
    | 0, 1 => true
    | 0, 2 => true
    | 2, 2 => true
    | _, _ => false
  success s := decide (s.val = 1)
  failure _ := false

/-- `νZ. μY. ((success ∧ ◇Z) ∨ (¬success ∧ ◇Y))`: infinitely often `success` along some path. -/
def buchiSuccessFormula : Formula Unit 1 :=
  .nu (.mu (.disj
    (.conj (.var 2) (.diamond () (.var 1)))
    (.conj (.neg (.var 2)) (.diamond () (.var 0)))))

def buchiSuccessProg : Program Unit ObsLabel :=
  compilePositive buchiSuccessFormula (fun _ => .success) rfl

theorem control4_exit_beside_losing_cycle :
    reachSuccessProg.Denotes exitBesideLoopLTS.toFiniteModel 0 ∧
    ¬ buchiSuccessProg.Denotes exitBesideLoopLTS.toFiniteModel 0 := by
  constructor
  · intro X hX
    have h1 : (1 : Fin 3) ∈ X := hX 1 (Or.inl rfl)
    exact hX 0 (Or.inr ⟨1, rfl, h1⟩)
  · rintro ⟨Z, h0Z, hZinv⟩
    have h0_in_empty : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := hZinv 0 h0Z ∅ (by
      intro x hx
      rcases hx with ⟨hsucc, ⟨t, ht, _⟩⟩ | ⟨_, ⟨t, _, ht0⟩⟩
      · fin_cases x
        · simp [satisfies, Env.extend, buchiSuccessProg, compilePositive, Program.semanticEnv,
            FiniteModel.observationSet, ObservedLTS.toFiniteModel, exitBesideLoopLTS] at hsucc
        · fin_cases t <;> simp [LTS.successors, FiniteLTS.toLTS, ObservedLTS.toFiniteModel,
            exitBesideLoopLTS] at ht
        · simp [satisfies, Env.extend, buchiSuccessProg, compilePositive, Program.semanticEnv,
            FiniteModel.observationSet, ObservedLTS.toFiniteModel, exitBesideLoopLTS] at hsucc
      · exact ht0)
    exact h0_in_empty

/-! ### 5.5 Control 5: Nested Alternating `νZ. μY` Recurring Observation with Universal Opponent Moves. -/

/-- Two-state alternating LTS: `false ↔ true` (total, deterministic alternation),
    extended with a nondeterministic branch at `false` (`false → false` removed so every path hits `true`,
    and add a third state `2` where `0 → 1`, `0 → 2`, `1 → 0`, `2 → 1` so `□` branches over two
    opponent moves at `0` while still guaranteeing infinitely often `success` (at `1`) on every path). -/
def fairBranchLTS : ObservedLTS (Fin 3) Unit where
  edge s _ t :=
    match s.val, t.val with
    | 0, 1 => true
    | 0, 2 => true
    | 1, 0 => true
    | 2, 1 => true
    | _, _ => false
  success s := decide (s.val = 1)
  failure _ := false

/-- Universal Büchi recurrence (`νZ. μY. ((success ∧ ◇⊤ ∧ □Z) ∨ (¬success ∧ ◇⊤ ∧ □Y))`):
    every infinite run from the state visits `success` infinitely often.
    Requires `ν`/`μ` alternation and checking every opponent (`□`) move. -/
def univBuchiFormula : Formula Unit 1 :=
  .nu (.mu (.disj
    (.conj (.var 2) (.conj (.diamond () .tt) (.box () (.var 1))))
    (.conj (.neg (.var 2)) (.conj (.diamond () .tt) (.box () (.var 0))))))

def univBuchiProg : Program Unit ObsLabel :=
  compilePositive univBuchiFormula (fun _ => .success) rfl

/-- Adding a self-loop `2 → 2` gives the adversary an unfair loop `0 → 2 → 2 → ...`
    where universal Büchi fails while existential Büchi still succeeds. -/
def unfairBranchLTS : ObservedLTS (Fin 3) Unit where
  edge s a t := fairBranchLTS.edge s a t || (decide (s.val = 2) && decide (t.val = 2))
  success := fairBranchLTS.success
  failure := fairBranchLTS.failure

/-- Executable verification via `FiniteMuCalculus.evaluate` and full adequacy transfer
    to a valid `ProgressMeasure` & `RegularProofGraph` for all 3 states of `fairBranchLTS`. -/
theorem control5_univ_buchi_alternation_all_opponent_moves :
    (∀ s : Fin 3, univBuchiProg.Denotes fairBranchLTS.toFiniteModel s) ∧
    (∀ s : Fin 3, ∃ (strat : Strategy _) (m : ProgressMeasure _),
      m.Valid (univBuchiProg.game fairBranchLTS.toFiniteModel) strat (univBuchiProg.initial s)) ∧
    (¬ univBuchiProg.Denotes unfairBranchLTS.toFiniteModel 0 ∧
     buchiSuccessProg.Denotes unfairBranchLTS.toFiniteModel 0) := by
  have hall : ∀ s : Fin 3, univBuchiProg.Denotes fairBranchLTS.toFiniteModel s := by
    intro s
    have heval : s ∈ Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus.evaluate
        (finiteMuModel fairBranchLTS.toFiniteModel) univBuchiProg.formula
        (finiteMuEnv univBuchiProg fairBranchLTS.toFiniteModel) := by
      fin_cases s <;> decide
    exact (parityWinning_iff_denotes _ _ _).mp
      ((decideDenotes_iff_exists_parityWinning _ _ _).mp heval)
  refine ⟨hall, fun s => (exists_progressMeasure_iff_denotes _ _ _).mpr (hall s), ?_, ?_⟩
  · intro hden
    have heval := (decideDenotes_iff_exists_parityWinning _ _ _).mpr
      ((parityWinning_iff_denotes _ _ _).mpr hden)
    revert heval; decide
  · have heval : (0 : Fin 3) ∈ Mettapedia.OSLF.NativeTypes.Decision.FiniteMuCalculus.evaluate
        (finiteMuModel unfairBranchLTS.toFiniteModel)
        buchiSuccessProg.formula
        (finiteMuEnv buchiSuccessProg unfairBranchLTS.toFiniteModel) := by decide
    exact (parityWinning_iff_denotes _ _ _).mp
      ((decideDenotes_iff_exists_parityWinning _ _ _).mp heval)

end GameControls

end Mettapedia.Logic.SaturatedModels.CyclicReadout.GameAdequacy
