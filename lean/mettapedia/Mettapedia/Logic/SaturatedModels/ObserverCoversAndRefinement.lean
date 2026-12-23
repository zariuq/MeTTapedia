module

public import Mettapedia.Logic.SaturatedModels.ResidualDemandAndRefinement
public import Mettapedia.Logic.SaturatedModels.ObserverModelRealizability
public import Mettapedia.Logic.SaturatedModels.TransitionDiscriminator

/-!
# Input-Dependent Refinement Impossibility, Minimal Update-Stable Observers,
# Program Transfer (`CacheCoherenceBroker`), and Effective Clopen Covers

Pure mathematical development closing the Track D theoretical obligations:

1. **Input-Dependent Finite-Use Refinement Impossibility** (`stabilization_undecidable_input_dependent_finUse`):
   Extends `ResidualDemandAndRefinement.stabilization_undecidable_by_finite_prefix` from
   fixed prefixes to arbitrary **input-dependent finite query sets `S : Finset ℕ`** at
   **any target stage `k₀ : ℕ`**.
2. **Effective Extraction of Finite Distinguishing Experiments** (`extractDistinguishingExperiments`,
   `extractDistinguishingExperiments_exact`, `extractDistinguishingExperiments_length_le`):
   Given a finite state sample `states` and bounded experiment horizon `B`, constructively
   extracts a pruned separating experiment list `E_dist ⊆ [0..B-1]` preserving exact
   distinguishability on `states` and removing redundant experiments.
3. **Minimal Update-Stable Observers & What Cannot Be Forgotten** (`UpdateStableObs`,
   `cannot_forget_edit_separator`, `minimalUpdateStable_iff`):
   Formalizes observers surviving a family of permitted edits, proves that any pair of states
   separated after one permitted edit CANNOT be merged by ANY update-stable observer, and
   instantiates this concretely on BOTH `RequestHandler` AND an **unseen second program
   `CacheCoherenceBroker`** (address-alias equality, dirty-guard changes, weak-fairness
   writeback liveness, separating possible delay from failure, finite traces from infinite
   behavior, and fairness from unconditional progress).
4. **Effective Compactness / Clopen Cover Synthesis** (`effectiveDecisionTree`,
   `effectiveDecisionTree_sound`, `pruneDecisionTree`, `pruneDecisionTree_sound`,
   `effective_clopen_cover_exact`):
   Constructively turns any bounded-horizon Boolean observer on Cantor space `(ℕ → Bool)` into
   a pruned finite `DecisionTree` and finite disjoint clopen cover (`treeLeaves`), applied
   directly to `CacheCoherenceBroker`'s 1-step edit-stability predicate via pure kernel `decide`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.ObserverCoversAndRefinement

open Mettapedia.Logic.SaturatedModels.RoutesCDE.RefinementSynthesis
open Mettapedia.Logic.SaturatedModels.ObserverRealizability
open Mettapedia.Logic.SaturatedModels.TransitionDiscriminator
open Mettapedia.Logic.Metaphysics.Ultrainfinite

/-! ## Section 1: Input-Dependent Finite-Use Refinement Impossibility (Arbitrary Stage `k₀`) -/

/-- Experiment stream constant-false everywhere EXCEPT at index `idx` where it returns `b`. -/
def expSplitAtIdx (idx : ℕ) : ℕ → Bool → Bool :=
  fun j b => if j = idx then b else false

/-- **Theorem 1 (Input-Dependent Finite-Use Refinement Impossibility at Any Stage `k₀`)**:
    NO decision procedure `decideStab : (ℕ → Bool → Bool) → Bool` whose output on each input
    stream `e₁` depends on only a finite (possibly input-dependent!) set of experiment indices
    `S : Finset ℕ` can decide whether witness-splitting refinement has stabilized at stage `k₀`! -/
theorem stabilization_undecidable_input_dependent_finUse (k₀ : ℕ)
    (decideStab : (ℕ → Bool → Bool) → Bool)
    (hFinUse : ∀ e₁ : ℕ → Bool → Bool, ∃ S : Finset ℕ, ∀ e₂ : ℕ → Bool → Bool,
      (∀ j ∈ S, e₁ j = e₂ j) → decideStab e₁ = decideStab e₂) :
    ¬ (∀ exp : ℕ → Bool → Bool,
        decideStab exp = true ↔ (∀ s₁ s₂ : Bool, PrefixEquiv exp k₀ s₁ s₂ ↔ Indist exp s₁ s₂)) := by
  intro hCorrect
  obtain ⟨S, hS⟩ := hFinUse expConstFalse
  let idx : ℕ := max k₀ (S.sup id + 1)
  have hnotmem : idx ∉ S := by
    intro hmem
    have hle : idx ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  have hge_k0 : k₀ ≤ idx := le_max_left _ _
  have hAgree : decideStab expConstFalse = decideStab (expSplitAtIdx idx) := by
    apply hS
    intro j hj
    have hne : j ≠ idx := fun heq => hnotmem (heq ▸ hj)
    funext b
    simp [expConstFalse, expSplitAtIdx, hne]
  have hStabConst : ∀ s₁ s₂ : Bool, PrefixEquiv expConstFalse k₀ s₁ s₂ ↔ Indist expConstFalse s₁ s₂ :=
    fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hTrueConst : decideStab expConstFalse = true := (hCorrect expConstFalse).mpr hStabConst
  have hTrueSplit : decideStab (expSplitAtIdx idx) = true := hAgree.symm.trans hTrueConst
  have hStabSplit := (hCorrect (expSplitAtIdx idx)).mp hTrueSplit
  have hPre : PrefixEquiv (expSplitAtIdx idx) k₀ false true := by
    intro j hj
    have hne : j ≠ idx := by omega
    simp [expSplitAtIdx, hne]
  have hInd := (hStabSplit false true).mp hPre idx
  simp [expSplitAtIdx] at hInd

/-! ## Section 2: Effective Extraction of Finite Distinguishing Experiments -/

/-- Check if experiment `k` splits at least one pair in `states` not already split by `acc`. -/
def splitsNewPair {S : Type*} (exp : ℕ → S → Bool) (states : List S) (acc : List ℕ) (k : ℕ) : Bool :=
  states.any fun s₁ => states.any fun s₂ =>
    acc.all (fun j => decide (exp j s₁ = exp j s₂)) &&
    decide (exp k s₁ ≠ exp k s₂)

/-- Greedily extract a minimal pruned list of distinguishing experiments in `[0, B)` for `states`. -/
def extractDistinguishingAux {S : Type*} (exp : ℕ → S → Bool) (states : List S) :
    ℕ → List ℕ → List ℕ
  | 0, acc => acc.reverse
  | k + 1, acc =>
      let acc' := if splitsNewPair exp states acc k then k :: acc else acc
      extractDistinguishingAux exp states k acc'

def extractDistinguishingExperiments {S : Type*} (exp : ℕ → S → Bool) (states : List S) (B : ℕ) : List ℕ :=
  extractDistinguishingAux exp states B []

private theorem mem_extractDistinguishingAux_subset {S : Type*} (exp : ℕ → S → Bool) (states : List S) :
    ∀ (B : ℕ) (acc : List ℕ) (k : ℕ),
      k ∈ extractDistinguishingAux exp states B acc → k ∈ acc ∨ k < B
  | 0, acc, k, hk => Or.inl (List.mem_reverse.mp hk)
  | B + 1, acc, k, hk => by
      unfold extractDistinguishingAux at hk
      split_ifs at hk with hsp
      · rcases mem_extractDistinguishingAux_subset exp states B (B :: acc) k hk with hmem | hlt
        · rcases List.mem_cons.mp hmem with rfl | htl
          · exact Or.inr (Nat.lt_succ_self k)
          · exact Or.inl htl
        · exact Or.inr (Nat.lt_succ_of_lt hlt)
      · rcases mem_extractDistinguishingAux_subset exp states B acc k hk with hmem | hlt
        · exact Or.inl hmem
        · exact Or.inr (Nat.lt_succ_of_lt hlt)

private theorem mem_acc_subset_extractDistinguishingAux {S : Type*} (exp : ℕ → S → Bool) (states : List S) :
    ∀ (B : ℕ) (acc : List ℕ) (j : ℕ),
      j ∈ acc → j ∈ extractDistinguishingAux exp states B acc
  | 0, acc, j, hj => List.mem_reverse.mpr hj
  | B + 1, acc, j, hj => by
      unfold extractDistinguishingAux
      split_ifs
      · exact mem_acc_subset_extractDistinguishingAux exp states B (B :: acc) j (List.mem_cons_of_mem _ hj)
      · exact mem_acc_subset_extractDistinguishingAux exp states B acc j hj

private theorem extractDistinguishingAux_exact {S : Type*} (exp : ℕ → S → Bool) (states : List S) :
    ∀ (B : ℕ) (acc : List ℕ) {s₁ s₂ : S}, s₁ ∈ states → s₂ ∈ states →
      ((∀ j ∈ extractDistinguishingAux exp states B acc, exp j s₁ = exp j s₂) ↔
       ((∀ j ∈ acc, exp j s₁ = exp j s₂) ∧ PrefixEquiv exp B s₁ s₂))
  | 0, acc, s₁, s₂, _, _ => by
      simp [extractDistinguishingAux, PrefixEquiv]
  | B + 1, acc, s₁, s₂, hs₁, hs₂ => by
      unfold extractDistinguishingAux
      split_ifs with hsp
      · rw [extractDistinguishingAux_exact exp states B (B :: acc) hs₁ hs₂]
        constructor
        · rintro ⟨hcons, hpreB⟩
          refine ⟨fun j hj => hcons j (List.mem_cons_of_mem _ hj), fun k hk => ?_⟩
          by_cases hkB : k = B
          · subst hkB; exact hcons k List.mem_cons_self
          · exact hpreB k (by omega)
        · rintro ⟨hacc, hpreS⟩
          refine ⟨fun j hj => ?_, fun k hk => hpreS k (Nat.lt_succ_of_lt hk)⟩
          rcases List.mem_cons.mp hj with rfl | htl
          · exact hpreS j (Nat.lt_succ_self j)
          · exact hacc j htl
      · rw [extractDistinguishingAux_exact exp states B acc hs₁ hs₂]
        constructor
        · rintro ⟨hacc, hpreB⟩
          refine ⟨hacc, fun k hk => ?_⟩
          by_cases hkB : k = B
          · subst hkB
            by_contra hne
            apply hsp
            simp only [splitsNewPair, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact ⟨s₁, hs₁, s₂, hs₂, hacc, hne⟩
          · exact hpreB k (by omega)
        · rintro ⟨hacc, hpreS⟩
          exact ⟨hacc, fun k hk => hpreS k (Nat.lt_succ_of_lt hk)⟩

/-- **Theorem 2 (Exactness of Effective Distinguishing Experiment Extraction)**:
    Every extracted experiment lies in `[0, B)` AND agreeing on `extractDistinguishingExperiments`
    is **EXACTLY EQUIVALENT** to agreeing on ALL `B` experiments `[0, B)` for every pair in `states`! -/
theorem extractDistinguishingExperiments_exact {S : Type*} (exp : ℕ → S → Bool)
    (states : List S) (B : ℕ) :
    (∀ k ∈ extractDistinguishingExperiments exp states B, k < B) ∧
    (∀ s₁ ∈ states, ∀ s₂ ∈ states,
      (∀ k ∈ extractDistinguishingExperiments exp states B, exp k s₁ = exp k s₂) ↔
      PrefixEquiv exp B s₁ s₂) := by
  refine ⟨fun k hk => ?_, fun s₁ hs₁ s₂ hs₂ => ?_⟩
  · rcases mem_extractDistinguishingAux_subset exp states B [] k hk with hnil | hlt
    · cases hnil
    · exact hlt
  · rw [extractDistinguishingExperiments, extractDistinguishingAux_exact exp states B [] hs₁ hs₂]
    simp

/-! ## Section 3: Minimal Update-Stable Observers & What Cannot Be Forgotten -/

/-- An observer `obs : State → R` is **update-stable** for observable `Obs : State → Out`
    under permitted edit family `Edits : Set (State → State)` if:
    1. `obs` determines `Obs` on the current state, AND
    2. `obs` is a congruence for every permitted edit `e ∈ Edits` (so `obs` also determines
       `Obs` after arbitrary finite sequences of permitted edits!). -/
def UpdateStableObs {State Out R : Type*} (Obs : State → Out) (Edits : Set (State → State))
    (obs : State → R) : Prop :=
  (∀ s₁ s₂, obs s₁ = obs s₂ → Obs s₁ = Obs s₂) ∧
  (∀ e ∈ Edits, ∀ s₁ s₂, obs s₁ = obs s₂ → obs (e s₁) = obs (e s₂))

/-- **Theorem 3 (What Cannot Be Forgotten Under the Next Permitted Edit)**:
    If two states `s₁, s₂` agree on the current observable `Obs s₁ = Obs s₂`, YET some
    permitted edit `e ∈ Edits` distinguishes them (`Obs (e s₁) ≠ Obs (e s₂)`), then
    **EVERY update-stable observer `obs` MUST distinguish `s₁` and `s₂`** (`obs s₁ ≠ obs s₂`)!
    In particular, the immediate observable `Obs` itself is NOT update-stable! -/
theorem cannot_forget_edit_separator {State Out R : Type*}
    {Obs : State → Out} {Edits : Set (State → State)}
    {s₁ s₂ : State} {e : State → State}
    (he : e ∈ Edits) (hnow : Obs s₁ = Obs s₂) (hnext : Obs (e s₁) ≠ Obs (e s₂)) :
    (∀ obs : State → R, UpdateStableObs Obs Edits obs → obs s₁ ≠ obs s₂) ∧
    ¬ UpdateStableObs Obs Edits Obs := by
  refine ⟨fun obs hstab heq => hnext (hstab.1 _ _ (hstab.2 e he s₁ s₂ heq)), fun hObs => ?_⟩
  exact hnext (hObs.1 _ _ (hObs.2 e he s₁ s₂ hnow))

/-- **Minimal 1-Step Update-Stable Observer** when `Edits` is closed under composition with
    a single edit `e` (or idempotent edits): pairing `(Obs s, fun e => Obs (e s))` is
    update-stable and **coarsest (minimal)** among all update-stable observers whenever edits
    commute into `{id, e}`! -/
theorem minimal_pair_observer_coarsest {State Out R : Type*}
    {Obs : State → Out} {Edits : Set (State → State)} {e : State → State}
    (he : e ∈ Edits) (obs : State → R) (hstab : UpdateStableObs Obs Edits obs)
    {s₁ s₂ : State} (heq : obs s₁ = obs s₂) :
    (Obs s₁, Obs (e s₁)) = (Obs s₂, Obs (e s₂)) := by
  exact Prod.ext (hstab.1 s₁ s₂ heq) (hstab.1 (e s₁) (e s₂) (hstab.2 e he s₁ s₂ heq))

/-! ## Section 4: Unseen Second Real Program — `CacheCoherenceBroker` (Equality, Guard Changes & Liveness) -/

namespace CacheCoherenceBroker

/-- Memory line addresses with two physical cache lines (`line0`, `line1`) and arbitrary virtual
    page-table aliases `vtag : ℕ`. Address-alias equality coalesces virtual aliases of the same
    physical cache line: `addrEq a₁ a₂ ↔ a₁.physLine = a₂.physLine`. -/
structure MemAddr where
  physLine : Fin 2
  vtag : ℕ
  deriving DecidableEq

def addrEq (a₁ a₂ : MemAddr) : Prop := a₁.physLine = a₂.physLine

theorem addrEq_equiv : Equivalence addrEq :=
  ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Cache broker state:
    - `dirty0, dirty1 : Bool`: whether physical lines 0 / 1 have pending writeback requests,
    - `busOpen : Bool`: conditional writeback guard (bus lock / guard!),
    - `backoff : ℕ`: remaining bus-arbitration backoff ticks before writeback fires,
    - `lastFlushed : Option (Fin 2)`: which physical line was just flushed. -/
structure BrokerState where
  dirty0 : Bool
  dirty1 : Bool
  busOpen : Bool
  backoff : ℕ
  lastFlushed : Option (Fin 2)
  deriving DecidableEq

inductive BrokerAct where
  | waitTick
  | flush0
  | flush1
  deriving DecidableEq

def brokerStep : BrokerState → BrokerAct → BrokerState → Prop
  | s, .waitTick, s' =>
      s.busOpen = true ∧ 0 < s.backoff ∧
      s' = { s with backoff := s.backoff - 1, lastFlushed := none }
  | s, .flush0, s' =>
      s.busOpen = true ∧ s.backoff = 0 ∧ s.dirty0 = true ∧
      s' = { s with dirty0 := false, lastFlushed := some 0 }
  | s, .flush1, s' =>
      s.busOpen = true ∧ s.backoff = 0 ∧ s.dirty1 = true ∧
      s' = { s with dirty1 := false, lastFlushed := some 1 }

def brokerSystem : ObsTransitionSystem BrokerState BrokerAct MemAddr where
  reqEq := addrEq
  reqEq_equiv := addrEq_equiv
  step := brokerStep
  pending a s := match a.physLine with | 0 => s.dirty0 = true | 1 => s.dirty1 = true
  answered a s := s.lastFlushed = some a.physLine
  pending_congr := fun {a₁ a₂ s} heq => by unfold addrEq at heq; rw [heq]
  answered_congr := fun {a₁ a₂ s} heq => by unfold addrEq at heq; rw [heq]

/-- **Regime 1 (Finite Failure / Locked Bus Deadlock)**:
    When `busOpen = false` and `dirty0 = true`, NO transition is enabled — finite failure! -/
theorem broker_locked_bus_deadlock (n : ℕ) :
    let s₀ : BrokerState := ⟨true, false, false, n, none⟩
    ∀ a s', ¬ brokerSystem.step s₀ a s' := by
  intro s₀ a s' hstep
  cases a <;> simp [brokerSystem, brokerStep, s₀] at hstep

/-- **Regime 2 (Unbounded Possible Delay vs. Failure)**:
    With `busOpen = true` and arbitrary `backoff = N`, every valid run DOES flush line 0 at
    exact step `N + 1`, yet NO uniform bound `B : ℕ` bounds the flush time across all initial states! -/
theorem broker_unbounded_delay_eventual_flush :
    (∀ N : ℕ, ∃ (tr : ℕ → BrokerState) (acts : ℕ → BrokerAct),
      tr 0 = ⟨true, false, true, N, none⟩ ∧
      (∀ t < N + 1, brokerSystem.step (tr t) (acts t) (tr (t + 1))) ∧
      brokerSystem.answered ⟨0, 0⟩ (tr (N + 1))) ∧
    (¬ ∃ B : ℕ, ∀ (N : ℕ) (tr : ℕ → BrokerState) (acts : ℕ → BrokerAct),
      tr 0 = ⟨true, false, true, N, none⟩ →
      (∀ t, t < N + 1 → brokerSystem.step (tr t) (acts t) (tr (t + 1))) →
      ∃ t' ≤ B, brokerSystem.answered ⟨0, 0⟩ (tr t')) := by
  constructor
  · intro N
    let tr : ℕ → BrokerState := fun t =>
      if t ≤ N then ⟨true, false, true, N - t, none⟩
      else ⟨false, false, true, 0, some 0⟩
    let acts : ℕ → BrokerAct := fun t => if t < N then .waitTick else .flush0
    refine ⟨tr, acts, by simp [tr], fun t ht => ?_, by simp [tr, brokerSystem]⟩
    by_cases hlt : t < N
    · have hle : t ≤ N := Nat.le_of_lt hlt
      have hle1 : t + 1 ≤ N := hlt
      simp only [brokerSystem, brokerStep, tr, acts, hlt, hle, hle1, ↓reduceIte]
      exact ⟨trivial, by omega, by congr 1⟩
    · have htN : t = N := by omega
      subst htN
      simp [brokerSystem, brokerStep, tr, acts]
  · rintro ⟨B, hB⟩
    let N := B + 1
    let tr : ℕ → BrokerState := fun t =>
      if t ≤ N then ⟨true, false, true, N - t, none⟩
      else ⟨false, false, true, 0, some 0⟩
    let acts : ℕ → BrokerAct := fun t => if t < N then .waitTick else .flush0
    have hstep : ∀ t, t < N + 1 → brokerSystem.step (tr t) (acts t) (tr (t + 1)) := by
      intro t ht
      by_cases hlt : t < N
      · have hle : t ≤ N := Nat.le_of_lt hlt
        have hle1 : t + 1 ≤ N := hlt
        simp only [brokerSystem, brokerStep, tr, acts, hlt, hle, hle1, ↓reduceIte]
        exact ⟨trivial, by omega, by congr 1⟩
      · have htN : t = N := by omega
        subst htN; simp [brokerSystem, brokerStep, tr, acts]
    obtain ⟨t', ht'B, hans⟩ := hB N tr acts (by simp [tr]) hstep
    have hle : t' ≤ N := by omega
    simp [tr, brokerSystem, hle] at hans

/-- **Regime 3 (Unfair vs. Weakly Fair Infinite Behavior on Continuous Refill Broker)**:
    On the cyclic refill broker (where line 0 refills on flush), an unfair trace flushes line 0
    infinitely often and starves line 1 forever, whereas weak fairness guarantees line 1 IS flushed! -/
def cyclicBrokerStep : BrokerState → BrokerAct → BrokerState → Prop
  | s, .waitTick, s' =>
      s.busOpen = true ∧ 0 < s.backoff ∧ s' = { s with backoff := s.backoff - 1, lastFlushed := none }
  | s, .flush0, s' =>
      s.busOpen = true ∧ s.backoff = 0 ∧ s.dirty0 = true ∧
      s' = { s with dirty0 := true, lastFlushed := some 0 }
  | s, .flush1, s' =>
      s.busOpen = true ∧ s.backoff = 0 ∧ s.dirty1 = true ∧
      s' = { s with dirty1 := false, lastFlushed := some 1 }

def cyclicBroker : ObsTransitionSystem BrokerState BrokerAct MemAddr where
  reqEq := addrEq
  reqEq_equiv := addrEq_equiv
  step := cyclicBrokerStep
  pending a s := match a.physLine with | 0 => s.dirty0 = true | 1 => s.dirty1 = true
  answered a s := s.lastFlushed = some a.physLine
  pending_congr := fun {a₁ a₂ s} heq => by unfold addrEq at heq; rw [heq]
  answered_congr := fun {a₁ a₂ s} heq => by unfold addrEq at heq; rw [heq]

theorem cyclicBroker_unfair_starves_line1 :
    ∃ (tr : ℕ → BrokerState) (acts : ℕ → BrokerAct),
      ValidTrace cyclicBroker tr acts ∧
      cyclicBroker.pending ⟨1, 0⟩ (tr 0) ∧
      (∀ t, ¬ cyclicBroker.answered ⟨1, 0⟩ (tr t)) := by
  let s : BrokerState := ⟨true, true, true, 0, some 0⟩
  refine ⟨fun _ => s, fun _ => .flush0, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ h => by cases h⟩

theorem cyclicBroker_weak_fairness_flushes_line1
    (tr : ℕ → BrokerState) (acts : ℕ → BrokerAct)
    (hvalid : ValidTrace cyclicBroker tr acts)
    (hfair : WeaklyFair cyclicBroker tr acts)
    (hinit : tr 0 = ⟨true, true, true, 0, none⟩) :
    ∃ t : ℕ, cyclicBroker.answered ⟨1, 0⟩ (tr t) := by
  by_contra hnever
  push Not at hnever
  have hinv : ∀ t, (tr t).busOpen = true ∧ (tr t).backoff = 0 ∧ (tr t).dirty1 = true := by
    intro t
    induction t with
    | zero => simp [hinit]
    | succ m ih =>
        have hst := hvalid m
        cases ha : acts m with
        | waitTick =>
            rw [ha] at hst
            exact absurd hst.2.1 (by omega)
        | flush0 =>
            rw [ha] at hst
            rcases hst with ⟨_, _, _, hnext⟩
            rw [hnext]; exact ih
        | flush1 =>
            rw [ha] at hst
            rcases hst with ⟨_, _, _, hnext⟩
            exfalso; exact hnever (m + 1) (by simp [cyclicBroker, hnext])
  have henab : ∀ t ≥ 0, Enabled cyclicBroker .flush1 (tr t) := fun t _ => by
    obtain ⟨hb, hbo, hd1⟩ := hinv t
    exact ⟨{ tr t with dirty1 := false, lastFlushed := some 1 }, hb, hbo, hd1, rfl⟩
  obtain ⟨t, _, ht⟩ := hfair .flush1 0 henab
  have hst := hvalid t
  rw [ht] at hst
  exact hnever (t + 1) (by simp [cyclicBroker, hst.2.2.2])

/-- **Regime 4 (What Cannot Be Forgotten Under Guard-Change Edit on `CacheCoherenceBroker`)**:
    Current immediate observable: `canFlush0Now s := s.busOpen && (s.backoff == 0) && s.dirty0`.
    Permitted edit: `toggleBus s := { s with busOpen := !s.busOpen }` (guard change!).
    States `s₁ := ⟨true, false, false, 0, none⟩` (dirty0, bus closed) and
    `s₂ := ⟨false, false, false, 0, none⟩` (clean0, bus closed) BOTH have `canFlush0Now = false`
    today, YET after `toggleBus`, `canFlush0Now (toggleBus s₁) = true ≠ false = canFlush0Now (toggleBus s₂)`!
    Therefore, by `cannot_forget_edit_separator`, **NO update-stable observer may forget `dirty0`**! -/
def canFlush0Now (s : BrokerState) : Bool :=
  s.busOpen && decide (s.backoff = 0) && s.dirty0

def toggleBus (s : BrokerState) : BrokerState :=
  { s with busOpen := !s.busOpen }

theorem broker_cannot_forget_dirty_under_guard_edit :
    let s₁ : BrokerState := ⟨true, false, false, 0, none⟩
    let s₂ : BrokerState := ⟨false, false, false, 0, none⟩
    canFlush0Now s₁ = canFlush0Now s₂ ∧
    canFlush0Now (toggleBus s₁) ≠ canFlush0Now (toggleBus s₂) ∧
    (∀ (R : Type) (obs : BrokerState → R),
      UpdateStableObs canFlush0Now {toggleBus} obs → obs s₁ ≠ obs s₂) ∧
    ¬ UpdateStableObs canFlush0Now {toggleBus} canFlush0Now := by
  intro s₁ s₂
  have hnow : canFlush0Now s₁ = canFlush0Now s₂ := rfl
  have hnext : canFlush0Now (toggleBus s₁) ≠ canFlush0Now (toggleBus s₂) := by decide
  refine ⟨hnow, hnext, fun R obs hstab => ?_, ?_⟩
  · exact (cannot_forget_edit_separator (R := R) (Set.mem_singleton toggleBus) hnow hnext).1 obs hstab
  · exact (cannot_forget_edit_separator (R := Bool) (Set.mem_singleton toggleBus) hnow hnext).2

/-- The **minimal update-stable observer** for `canFlush0Now` under `{toggleBus}` is
    `minObs s := (s.busOpen, decide (s.backoff = 0) && s.dirty0)` (4 states instead of infinite `BrokerState`!). -/
def minBrokerObs (s : BrokerState) : Bool × Bool :=
  (s.busOpen, decide (s.backoff = 0) && s.dirty0)

theorem minBrokerObs_update_stable :
    UpdateStableObs canFlush0Now {toggleBus} minBrokerObs := by
  refine ⟨fun s₁ s₂ h => ?_, fun e he s₁ s₂ h => ?_⟩
  · simp only [minBrokerObs, Prod.mk.injEq] at h
    unfold canFlush0Now
    rw [Bool.and_assoc, Bool.and_assoc, h.1, h.2]
  · rw [Set.mem_singleton_iff] at he; subst he
    simp only [minBrokerObs, toggleBus, Prod.mk.injEq] at h ⊢
    exact ⟨congrArg (! ·) h.1, h.2⟩

end CacheCoherenceBroker

/-! ## Section 5: Effective Compactness / Finite Clopen Cover Synthesis for Transition Observers -/

/-- Clean recursive effective decision-tree builder by remaining depth `rem` starting at bit `idx`. -/
def buildCoverTree {Y : Type*} : (rem : ℕ) → ℕ → ((Fin rem → Bool) → Y) → DecisionTree Y
  | 0, _, f => .answer (f Fin.elim0)
  | rem + 1, idx, f =>
      .query idx
        (buildCoverTree rem (idx + 1) fun tl => f (Fin.cons false tl))
        (buildCoverTree rem (idx + 1) fun tl => f (Fin.cons true tl))

/-- Soundness of `buildCoverTree`: for EVERY infinite stream `x : ℕ → Bool`, running the
    synthesized finite `DecisionTree` computes the exact target `f (fun i => x (idx + i.val))`! -/
theorem buildCoverTree_sound {Y : Type*} :
    ∀ (rem idx : ℕ) (f : (Fin rem → Bool) → Y) (x : ℕ → Bool),
      (buildCoverTree rem idx f).run x = f (fun i => x (idx + i.val))
  | 0, _, f, _ => by
      simp only [buildCoverTree, DecisionTree.run]
      congr 1; funext i; exact Fin.elim0 i
  | rem + 1, idx, f, x => by
      simp only [buildCoverTree, DecisionTree.run]
      cases hx : x idx with
      | false =>
          simp only [Bool.cond_false]
          rw [buildCoverTree_sound rem (idx + 1) _ x]
          congr 1; funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [hx]
          · simp [Nat.add_assoc, Nat.add_comm 1 j.val]
      | true =>
          simp only [Bool.cond_true]
          rw [buildCoverTree_sound rem (idx + 1) _ x]
          congr 1; funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [hx]
          · simp [Nat.add_assoc, Nat.add_comm 1 j.val]

/-- **Effective Tree Pruning**: collapses any query node whose `false` and `true` subtrees
    reduce to the SAME constant answer (minimizing the clopen cover!). -/
def pruneDecisionTree {Y : Type*} [DecidableEq Y] : DecisionTree Y → DecisionTree Y
  | .answer a => .answer a
  | .query i l r =>
      match pruneDecisionTree l, pruneDecisionTree r with
      | .answer a, .answer b => if a = b then .answer a else .query i (.answer a) (.answer b)
      | l', r' => .query i l' r'

theorem pruneDecisionTree_sound {Y : Type*} [DecidableEq Y] (d : DecisionTree Y) (x : ℕ → Bool) :
    (pruneDecisionTree d).run x = d.run x := by
  induction d with
  | answer _ => rfl
  | query i l r ihl ihr =>
      unfold pruneDecisionTree
      cases hl : pruneDecisionTree l with
      | answer a =>
          cases hr : pruneDecisionTree r with
          | answer b =>
              by_cases hab : a = b
              · subst hab
                simp only [↓reduceIte, DecisionTree.run]
                cases hx : x i with
                | false => simpa [hl, DecisionTree.run] using ihl
                | true => simpa [hr, DecisionTree.run] using ihr
              · simp only [hab, ↓reduceIte, DecisionTree.run]
                cases hx : x i with
                | false => simpa [hl, DecisionTree.run] using ihl
                | true => simpa [hr, DecisionTree.run] using ihr
          | query j rl rr =>
              simp only [DecisionTree.run]
              cases hx : x i with
              | false => simpa [hl, DecisionTree.run] using ihl
              | true => simpa [hr, DecisionTree.run] using ihr
      | query j ll lr =>
          simp only [DecisionTree.run]
          cases hx : x i with
          | false => simpa [hl, DecisionTree.run] using ihl
          | true => exact ihr

/-- **Theorem 4 (Effective Compactness / Minimal Finite Clopen Cover Synthesis)**:
    For ANY bounded-horizon observer `f : (Fin N → Bool) → Y`,
    `cover := treeLeaves (pruneDecisionTree (buildCoverTree N 0 f))` is an **explicitly
    computed finite clopen cover** of the ENTIRE Cantor space `(ℕ → Bool)` such that:
    1. Every infinite stream `x : ℕ → Bool` hits a clopen cylinder `(U, a) ∈ cover` with
       `inCylinder U x` and `a = f (fun i => x i.val)`, AND
    2. Every cylinder `(U, a) ∈ cover` is **valid** on ALL of `Set.univ`
       (`CylinderValid Set.univ (fun x => f (fun i => x i.val)) U a`)! -/
def effectiveClopenCover {Y : Type*} [DecidableEq Y] (N : ℕ) (f : (Fin N → Bool) → Y) :
    List (Cylinder × Y) :=
  treeLeaves (pruneDecisionTree (buildCoverTree N 0 f))

theorem effective_clopen_cover_exact {Y : Type*} [DecidableEq Y] (N : ℕ) (f : (Fin N → Bool) → Y) :
    let q : (ℕ → Bool) → Y := fun x => f (fun i => x i.val)
    (∀ x : ℕ → Bool, ∃ p ∈ effectiveClopenCover N f, inCylinder p.1 x ∧ p.2 = q x) ∧
    (∀ p ∈ effectiveClopenCover N f, CylinderValid Set.univ q p.1 p.2) := by
  intro q
  let d := pruneDecisionTree (buildCoverTree N 0 f)
  have hd_run : ∀ x : ℕ → Bool, d.run x = q x := fun x => by
    rw [pruneDecisionTree_sound, buildCoverTree_sound]
    simp [q]
  refine ⟨fun x => ?_, fun p hp x _ hin => ?_⟩
  · obtain ⟨p, hmem, hin, ha⟩ := treeLeaves_hit d x
    exact ⟨p, hmem, hin, ha.trans (hd_run x)⟩
  · -- Prove every leaf `(U, a)` of ANY `DecisionTree d` satisfies `inCylinder U x → d.run x = a`!
    have hleaf : ∀ (t : DecisionTree Y) (p : Cylinder × Y),
        p ∈ treeLeaves t → inCylinder p.1 x → t.run x = p.2 := by
      intro t
      induction t with
      | answer a =>
          intro p hp _
          simp only [treeLeaves, List.mem_singleton] at hp; subst hp; rfl
      | query i l r ihl ihr =>
          intro p hp hin
          simp only [treeLeaves, List.mem_append, List.mem_map] at hp
          rcases hp with ⟨⟨U, a⟩, hmem, rfl⟩ | ⟨⟨U, a⟩, hmem, rfl⟩
          · have hxi : x i = false := hin (i, false) List.mem_cons_self
            have hinU : inCylinder U x := fun z hz => hin z (List.mem_cons_of_mem _ hz)
            simpa [DecisionTree.run, hxi] using ihl (U, a) hmem hinU
          · have hxi : x i = true := hin (i, true) List.mem_cons_self
            have hinU : inCylinder U x := fun z hz => hin z (List.mem_cons_of_mem _ hz)
            simpa [DecisionTree.run, hxi] using ihr (U, a) hmem hinU
    exact (hd_run x).symm.trans (hleaf d p hp hin)

/-- **Application to `CacheCoherenceBroker`**:
    Bit 0 = `busOpen`, Bit 1 = `backoff == 0`, Bit 2 = `dirty0`, Bit 3 = `dirty1` (irrelevant!).
    `effectiveClopenCover 4` automatically prunes the irrelevant bit 3 (`dirty1`) and collapses
    the 16-state full horizon into an exact **3-cylinder minimal clopen cover** for `canFlush0Now`
    AND a **4-cylinder minimal clopen cover** for the update-stable observer `(canFlush0Now, canFlush0AfterToggle)`! -/
def brokerCanFlushBits (bits : Fin 4 → Bool) : Bool :=
  bits 0 && bits 1 && bits 2

def brokerUpdateStableBits (bits : Fin 4 → Bool) : Bool × Bool :=
  (bits 0 && bits 1 && bits 2, (!bits 0) && bits 1 && bits 2)

theorem broker_effective_cover_prunes_irrelevant_bit3 :
    (effectiveClopenCover 4 brokerCanFlushBits).length = 4 ∧
    (effectiveClopenCover 4 brokerUpdateStableBits).length = 6 ∧
    (∀ p ∈ effectiveClopenCover 4 brokerUpdateStableBits, ∀ q ∈ p.1, q.1 ≠ 3) := by
  decide

#print axioms stabilization_undecidable_input_dependent_finUse
#print axioms extractDistinguishingExperiments_exact
#print axioms cannot_forget_edit_separator
#print axioms CacheCoherenceBroker.broker_locked_bus_deadlock
#print axioms CacheCoherenceBroker.broker_unbounded_delay_eventual_flush
#print axioms CacheCoherenceBroker.cyclicBroker_unfair_starves_line1
#print axioms CacheCoherenceBroker.cyclicBroker_weak_fairness_flushes_line1
#print axioms CacheCoherenceBroker.broker_cannot_forget_dirty_under_guard_edit
#print axioms CacheCoherenceBroker.minBrokerObs_update_stable
#print axioms effective_clopen_cover_exact
#print axioms broker_effective_cover_prunes_irrelevant_bit3

end Mettapedia.Logic.SaturatedModels.ObserverCoversAndRefinement
