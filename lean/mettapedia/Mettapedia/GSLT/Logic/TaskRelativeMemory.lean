module

public import Mettapedia.GSLT.Logic.PrivilegedView
public import Mettapedia.GSLT.Core.PolicyFamilySufficiency
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Memory relative to future observations

Tests consist of an allowed input word followed by a declared observation.
Their answer vector is the existing word behaviour. Its quotient retains
exactly the distinctions needed for those tests, and every sufficient memory
determines that quotient. The recovering map is unique on used memory values;
unused values need no arbitrary interpretation.

Answer sufficiency and recursive implementation are separate: a supplied
memory update must commute with the source update. The canonical quotient has
such an update because the tests include every continuation. An arbitrary
restricted test family need not have this closure property.

The generic predictive quotient is classical Myhill--Nerode theory; see also
Qinyou Wang, *Fiber Fingerprints of Hidden Learning-State Dynamics* (2026),
https://arxiv.org/abs/2608.15976. The applications to evidence and future task
intersections are developed separately.

When at most `k` further inputs can follow, only the words of length at most
`k` count. The states they do not distinguish are Moore equivalent of order `k`
(Berstel, Boasson, Carton and Fagnot, *Minimization of Automata*, Section 4,
https://arxiv.org/abs/1010.5318); one input turns a memory for `k + 1` further
inputs into a memory for `k`. When the answers compare a readout with finitely
many thresholds, there is one class more than there are thresholds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.TaskRelativeMemory

open Mettapedia.GSLT.Core
open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.GSLT.PrivilegedView

universe u v w z m

variable {State : Type u} {Input : Type v} {Query : Type w} {Result : Query → Type z}

/-- All finite continuations, followed by one of the requested observations. -/
def futureFamily (step : State → Input → State) (observe : (q : Query) → State → Result q) :
    PolicyFamily State where
  Policy := List Input × Query
  Result test := Result test.2
  decide test state := observe test.2 (test.1.foldl step state)

/-- The existing word behaviour, with a vector of current observations. -/
abbrev profile (step : State → Input → State) (observe : (q : Query) → State → Result q) :=
  wordBehaviour step (fun state q => observe q state)

variable (step : State → Input → State) (observe : (q : Query) → State → Result q)

theorem profile_eq_iff (first second : State) :
    profile step observe first = profile step observe second ↔
      (futureFamily step observe).PolicyEquivalent first second := by
  constructor
  · intro same test
    exact congrFun (congrFun same test.1) test.2
  · intro same
    funext word q
    exact same (word, q)

theorem supports_iff_constant [Nonempty State] {Memory : Type m} (memory : State → Memory) :
    (futureFamily step observe).SupportsReadout memory ↔
      ConstantOnFibers memory (profile step observe) := by
  rw [PolicyFamily.supportsReadout_iff_compatible]
  exact forall_congr' fun first => forall_congr' fun second =>
    forall_congr' fun _ => (profile_eq_iff step observe first second).symm

/-- The Nerode quotient for the declared input and observation types. -/
abbrev MemoryQuotient := Quotient (Setoid.ker (profile step observe))

def classify : State → MemoryQuotient step observe := Quotient.mk _

@[simp] theorem classify_eq_iff (first second : State) :
    classify step observe first = classify step observe second ↔
      profile step observe first = profile step observe second := Quotient.eq

/-- Equality of future profiles is preserved by every allowed input. -/
theorem profile_step {first second : State}
    (same : profile step observe first = profile step observe second) (input : Input) :
    profile step observe (step first input) = profile step observe (step second input) :=
  stableUnder_wordBehaviour first second same input

/-- The memory quotient is the existing word-context relative equivalence. -/
theorem classify_eq_iff_relative (first second : State) :
    classify step observe first = classify step observe second ↔
      (⊤ : AdmissibleContextCongruence.AdmissibleClass (wordRules step)).RelEquiv
        (evaluationObservations (fun state q => observe q state)) first second := by
  rw [classify_eq_iff]
  exact (relEquiv_iff_wordBehaviour_eq step (fun state q => observe q state)).symm

def quotientStep (state : MemoryQuotient step observe) (input : Input) :
    MemoryQuotient step observe :=
  Quotient.map (fun source => step source input)
    (fun _ _ same => profile_step step observe same input) state

def quotientObserve (q : Query) : MemoryQuotient step observe → Result q :=
  Quotient.lift (observe q) (fun _ _ same => congrFun (congrFun same []) q)

@[simp] theorem quotientStep_classify (state : State) (input : Input) :
    quotientStep step observe (classify step observe state) input =
      classify step observe (step state input) := rfl

@[simp] theorem quotientObserve_classify (q : Query) (state : State) :
    quotientObserve step observe q (classify step observe state) = observe q state := rfl

theorem classify_supports : (futureFamily step observe).SupportsReadout (classify step observe) := by
  refine ⟨⟨fun test => Quotient.lift
    (fun state => observe test.2 (test.1.foldl step state)) ?_, fun _ _ => rfl⟩⟩
  intro first second same
  exact congrFun (congrFun same test.1) test.2

/-- Canonical recovery of the minimal state from a represented memory value. -/
noncomputable def decodeUsed {Memory : Type m} (memory : State → Memory)
    (_sufficient : ConstantOnFibers memory (profile step observe)) :
    Set.range memory → MemoryQuotient step observe :=
  fun value => classify step observe value.property.choose

theorem decodeUsed_memory {Memory : Type m} (memory : State → Memory)
    (sufficient : ConstantOnFibers memory (profile step observe)) (state : State) :
    decodeUsed step observe memory sufficient ⟨memory state, state, rfl⟩ =
      classify step observe state := by
  apply Quotient.sound
  exact sufficient _ state (Exists.choose_spec (show ∃ source, memory source = memory state from
    ⟨state, rfl⟩))

theorem decodeUsed_unique {Memory : Type m} (memory : State → Memory)
    (sufficient : ConstantOnFibers memory (profile step observe))
    (decode : Set.range memory → MemoryQuotient step observe)
    (agrees : ∀ state, decode ⟨memory state, state, rfl⟩ = classify step observe state) :
    decode = decodeUsed step observe memory sufficient := by
  funext value
  obtain ⟨value, state, rfl⟩ := value
  exact (agrees state).trans (decodeUsed_memory step observe memory sufficient state).symm

theorem decodeUsed_surjective {Memory : Type m} (memory : State → Memory)
    (sufficient : ConstantOnFibers memory (profile step observe)) :
    Function.Surjective (decodeUsed step observe memory sufficient) := by
  intro value
  induction value using Quotient.ind with
  | _ state => exact ⟨⟨memory state, state, rfl⟩, decodeUsed_memory step observe memory sufficient state⟩

/-- Minimality counts used memory values, not arbitrary unused codes. -/
theorem quotient_card_le_used {Memory : Type m} (memory : State → Memory)
    [Finite (Set.range memory)]
    (sufficient : ConstantOnFibers memory (profile step observe)) :
    Nat.card (MemoryQuotient step observe) ≤ Nat.card (Set.range memory) :=
  Nat.card_le_card_of_surjective _ (decodeUsed_surjective step observe memory sufficient)

/-- The quotient and the realized answer profiles are equivalent presentations. -/
noncomputable def quotientEquivProfiles :
    MemoryQuotient step observe ≃ Set.range (profile step observe) :=
  Setoid.quotientKerEquivRange _

/-- A recursively implemented memory retains its update and observation laws. -/
structure Realization {Memory : Type m} (memory : State → Memory) where
  update : Memory → Input → Memory
  read : (q : Query) → Memory → Result q
  update_agrees : ∀ state input, update (memory state) input = memory (step state input)
  read_agrees : ∀ q state, read q (memory state) = observe q state

theorem Realization.foldl_agrees {Memory : Type m} {memory : State → Memory}
    (realization : Realization step observe memory) (word : List Input) (state : State) :
    word.foldl realization.update (memory state) = memory (word.foldl step state) := by
  induction word generalizing state with
  | nil => rfl
  | cons input word ih =>
    simpa only [List.foldl_cons, realization.update_agrees] using ih (step state input)

def Realization.futureRealization {Memory : Type m} {memory : State → Memory}
    (realization : Realization step observe memory) :
    (futureFamily step observe).ReadoutRealization memory where
  run test value := realization.read test.2 (test.1.foldl realization.update value)
  agrees test state := by
    rw [realization.foldl_agrees, realization.read_agrees]
    rfl

/-- Removing terminal queries cannot require more memory. -/
theorem profile_reindex {Requested : Type*} (select : Requested → Query)
    {first second : State} (same : profile step observe first = profile step observe second) :
    profile step (fun q => observe (select q)) first =
      profile step (fun q => observe (select q)) second := by
  funext word q
  exact congrFun (congrFun same word) (select q)

/-! ### A bounded number of further inputs -/

/-- **Moore equivalence of order `horizon`**: two states give the same answers after every word of
at most `horizon` inputs. -/
def MooreEquivalent (horizon : ℕ) (first second : State) : Prop :=
  ∀ word : List Input, word.length ≤ horizon → ∀ q,
    observe q (word.foldl step first) = observe q (word.foldl step second)

/-- Moore equivalence of a given order, as a setoid. -/
def mooreSetoid (horizon : ℕ) : Setoid State where
  r := MooreEquivalent step observe horizon
  iseqv := ⟨fun _ _ _ _ => rfl, fun same word short q => (same word short q).symm,
    fun first second word short q => (first word short q).trans (second word short q)⟩

/-- Moore equivalence is indistinguishability by the tests with at most `horizon` inputs. -/
theorem mooreEquivalent_iff_policyEquivalent {horizon : ℕ} {first second : State} :
    MooreEquivalent step observe horizon first second ↔
      ((futureFamily step observe).reindex fun test :
        {test : List Input × Query // test.1.length ≤ horizon} => test.1).PolicyEquivalent
          first second :=
  ⟨fun same test => same test.1.1 test.2 test.1.2, fun same word short q => same ⟨(word, q), short⟩⟩

/-- A longer horizon distinguishes at least as many states. -/
theorem antitone_mooreSetoid : Antitone (mooreSetoid step observe) :=
  fun _ _ shorter _ _ same word short => same word (short.trans shorter)

/-- When no input can follow, only the present answers count. -/
theorem mooreEquivalent_zero {first second : State} :
    MooreEquivalent step observe 0 first second ↔ ∀ q, observe q first = observe q second := by
  constructor
  · exact fun same => same [] le_rfl
  · intro same word short
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp short)
    exact same

/-- **One more input**: states are equivalent of order `horizon + 1` exactly when their present
answers agree and every input leads to states that are equivalent of order `horizon`. -/
theorem mooreEquivalent_succ {horizon : ℕ} {first second : State} :
    MooreEquivalent step observe (horizon + 1) first second ↔
      (∀ q, observe q first = observe q second) ∧
        ∀ input, MooreEquivalent step observe horizon (step first input) (step second input) := by
  constructor
  · intro same
    exact ⟨same [] (Nat.zero_le _),
      fun input word short => same (input :: word) (Nat.succ_le_succ short)⟩
  · rintro ⟨now, later⟩ (_ | ⟨input, word⟩) short
    · exact now
    · exact later input word (Nat.le_of_succ_le_succ short)

/-- **All horizons together** give equality of the future profiles. -/
theorem forall_mooreEquivalent_iff {first second : State} :
    (∀ horizon, MooreEquivalent step observe horizon first second) ↔
      profile step observe first = profile step observe second := by
  constructor
  · intro same
    funext word q
    exact same word.length word le_rfl q
  · exact fun same _ word _ q => congrFun (congrFun same word) q

/-- When no word of at most `horizon` inputs changes the answers at two states, these are equivalent
exactly when their present answers agree: the present answers are then all that has to be kept. -/
theorem mooreEquivalent_iff_of_constant {horizon : ℕ} {first second : State}
    (first_constant : ∀ word : List Input, word.length ≤ horizon →
      ∀ q, observe q (word.foldl step first) = observe q first)
    (second_constant : ∀ word : List Input, word.length ≤ horizon →
      ∀ q, observe q (word.foldl step second) = observe q second) :
    MooreEquivalent step observe horizon first second ↔ ∀ q, observe q first = observe q second :=
  ⟨fun same => same [] (Nat.zero_le _), fun same word short q =>
    (first_constant word short q).trans ((same q).trans (second_constant word short q).symm)⟩

/-- An input turns a memory for `horizon + 1` further inputs into a memory for `horizon`. -/
def mooreStep {horizon : ℕ} (state : Quotient (mooreSetoid step observe (horizon + 1)))
    (input : Input) : Quotient (mooreSetoid step observe horizon) :=
  Quotient.map (fun source => step source input)
    (fun _ _ same => ((mooreEquivalent_succ step observe).mp same).2 input) state

@[simp] theorem mooreStep_mk {horizon : ℕ} (state : State) (input : Input) :
    mooreStep step observe (Quotient.mk (mooreSetoid step observe (horizon + 1)) state) input =
      Quotient.mk (mooreSetoid step observe horizon) (step state input) := rfl

/-- The classes are the smallest memory: every memory that answers all observations after at most
`horizon` inputs has at least as many used values as there are classes. -/
theorem card_mooreSetoid_le_used {Memory : Type m} (memory : State → Memory)
    [Finite (Set.range memory)] {horizon : ℕ}
    (sufficient : ∀ first second, memory first = memory second →
      MooreEquivalent step observe horizon first second) :
    Nat.card (Quotient (mooreSetoid step observe horizon)) ≤ Nat.card (Set.range memory) := by
  refine Nat.card_le_card_of_injective
    (fun state => (⟨memory state.out, state.out, rfl⟩ : Set.range memory)) ?_
  intro first second same
  rw [← Quotient.out_eq first, ← Quotient.out_eq second]
  exact Quotient.sound (sufficient _ _ (congrArg Subtype.val same))

/-! ### Finitely many thresholds -/

/-- Every number up to the number of thresholds is the number of thresholds that some value
reaches. -/
theorem exists_card_filter_le_eq {Value : Type v} [LinearOrder Value] [NoMinOrder Value]
    [Nonempty Value] (thresholds : Finset Value) {n : ℕ} (le : n ≤ thresholds.card) :
    ∃ value, (thresholds.filter (· ≤ value)).card = n := by
  cases n with
  | zero =>
    rcases thresholds.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨Classical.arbitrary Value, rfl⟩
    · obtain ⟨value, below⟩ := exists_lt (thresholds.min' nonempty)
      refine ⟨value, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t ht => ?_)⟩
      exact not_le.mpr (below.trans_le (thresholds.min'_le t ht))
  | succ n =>
    let position : Fin thresholds.card := ⟨n, le⟩
    refine ⟨thresholds.orderEmbOfFin rfl position, ?_⟩
    have below : thresholds.filter (· ≤ thresholds.orderEmbOfFin rfl position) =
        (Finset.Iic position).map (thresholds.orderEmbOfFin rfl).toEmbedding := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iic, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨ht, le⟩
        obtain ⟨i, rfl⟩ : t ∈ Set.range (thresholds.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact ht
        exact ⟨i, (thresholds.orderEmbOfFin rfl).le_iff_le.mp le, rfl⟩
      · rintro ⟨i, le, rfl⟩
        exact ⟨thresholds.orderEmbOfFin_mem rfl i, (thresholds.orderEmbOfFin rfl).le_iff_le.mpr le⟩
    rw [below, Finset.card_map, Fin.card_Iic]

/-- **Finitely many thresholds**: comparing a readout in a linear order without least element with
finitely many thresholds distinguishes one class more than there are thresholds. -/
theorem card_quotient_of_thresholds {Value : Type v} [LinearOrder Value] [NoMinOrder Value]
    [Nonempty Value] {readout : State → Value} (surjective : Function.Surjective readout)
    (thresholds : Finset Value) (same : Setoid State)
    (same_iff : ∀ first second, same first second ↔
      ∀ t ∈ thresholds, (t ≤ readout first ↔ t ≤ readout second)) :
    Nat.card (Quotient same) = thresholds.card + 1 := by
  let count : State → ℕ := fun state => (thresholds.filter (· ≤ readout state)).card
  have nested : ∀ {first second : State}, readout first ≤ readout second →
      count first = count second → ∀ t ∈ thresholds, (t ≤ readout first ↔ t ≤ readout second) := by
    intro first second le equal t ht
    have sub : thresholds.filter (· ≤ readout first) ⊆ thresholds.filter (· ≤ readout second) :=
      Finset.monotone_filter_right _ fun _ _ below => below.trans le
    have := Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le sub equal.ge) t
    simpa [ht] using this
  have kernel : same = Setoid.ker count := by
    refine Setoid.ext fun first second => (same_iff first second).trans
      ⟨fun agree => congrArg Finset.card (Finset.filter_congr agree), fun equal => ?_⟩
    rcases le_total (readout first) (readout second) with le | le
    · exact nested le equal
    · exact fun t ht => (nested le equal.symm t ht).symm
  have range : Set.range count = Set.Iic thresholds.card := by
    ext n
    constructor
    · rintro ⟨state, rfl⟩
      exact Finset.card_filter_le _ _
    · intro le
      obtain ⟨value, hvalue⟩ := exists_card_filter_le_eq thresholds le
      obtain ⟨state, rfl⟩ := surjective value
      exact ⟨state, hvalue⟩
  rw [kernel, Nat.card_congr (Setoid.quotientKerEquivRange count), range]
  simp

end Mettapedia.GSLT.TaskRelativeMemory
