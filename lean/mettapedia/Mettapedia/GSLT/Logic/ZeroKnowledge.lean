module

public import Mettapedia.GSLT.Logic.WeightedAdequacy
public import Mettapedia.Languages.MeTTa.Seal.PatternRespect
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Zero knowledge as a gap between two observers

Program extraction and zero knowledge are two settings of one parameter, the
observer. A zero-knowledge proof of knowledge does not forbid extraction; it
grants it to one observer and withholds it from another. With the logic
generated from a weighted system (`WeightedAdequacy`), an observer is a fragment
of that logic, and the two disciplines are told apart by what each fragment can
say.

**Definitions.**
* **Fragments.** `IsChain` is the single-run fragment, a chain of modalities
  ending in truth: the observer commits to a sequence of moves and sees whether
  it runs. `IsPositive` is the fragment without negation; there, a conjunction
  beneath a modality checks one state twice, so the observer may undo.
  Every chain is positive (`IsChain.isPositive`).
* **Agreement** for an observer (`AgreeOn`): the same formulas of its fragment
  hold. More formulas give finer agreement (`AgreeOn.mono`), and bisimilar
  states agree on every fragment (`agreeOn_of_bisimilar`).
* **A knowledge gap** (`KnowledgeGap`): states the weaker observer cannot tell
  apart, separated by a formula of the stronger one.
* **Perfect zero knowledge** against an observer (`PerfectZeroKnowledge`): the
  real view and the simulated view agree on the observer's fragment.

**Examples, proved.**
* **Knowledge is a formula** (`SigmaProtocol`). An honest prover commits to a
  nonce and then answers either challenge; a bluffing prover guesses the
  challenge when it commits and can answer only that one. The two have the
  same runs (`SigmaProtocol.chain_agree`), so a single-run verifier cannot tell
  them apart. The positive formula `knows`, "after one commitment, both
  challenges can be answered", holds of the honest prover and fails of the
  bluffer (`SigmaProtocol.knowledge_is_a_formula`). It is a conjunction beneath
  a modality: the extractor's power to rewind.
* **Grades** (`Grades`). The real view, over weighted transcripts, is bisimilar
  to the simulator's, so it is perfectly zero knowledge against every observer
  (`Grades.perfect`). A prover that favours one nonce three to one leaks: a
  threshold formula separates its view from the simulator's
  (`Grades.biased_leaks`, `Grades.biased_not_zeroKnowledge`).
* **Extraction is relational** (`extraction_is_relational`). A witness sealed
  under a brand cannot be told apart from another by any program whose patterns
  respect the brand, and the holder of the brand extracts it
  (`Seal.PatternRespect`).

Not formalized here: computational zero knowledge (budgets and negligible
distances), and protocols run by processes that exchange messages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.ZeroKnowledge

open Mettapedia.GSLT.WeightedAdequacy

universe uX uK uE uL uA uT

/-! ## Fragments of the logic -/

section Fragments

variable {Atom : Type uA} {Label : Type uL} {Θ : Type uT}

/-- **The single-run fragment**: a chain of modalities ending in truth. -/
def IsChain : Formula Atom Label Θ → Prop
  | .top => True
  | .test _ _ φ => IsChain φ
  | _ => False

/-- **The positive fragment**: no negation. -/
def IsPositive : Formula Atom Label Θ → Prop
  | .top => True
  | .atom _ => True
  | .neg _ => False
  | .conj φ ψ => IsPositive φ ∧ IsPositive ψ
  | .test _ _ φ => IsPositive φ

theorem IsChain.isPositive : ∀ {φ : Formula Atom Label Θ}, IsChain φ → IsPositive φ
  | .top, _ => trivial
  | .test _ _ φ, chain => IsChain.isPositive (φ := φ) chain
  | .atom _, chain => False.elim chain
  | .neg _, chain => False.elim chain
  | .conj _ _, chain => False.elim chain

end Fragments

/-! ## Agreement, knowledge and zero knowledge -/

section Agreement

variable {X : Type uX} {K : Type uK} [AddCommMonoid K]
  (W : WeightedSpan.{uX, uK, uE, uL, uA} X K) {Θ : Type uT} (passes : Θ → K → Prop)

/-- Two states agree for an observer confined to a fragment. -/
def AgreeOn (F : Formula W.Atom W.Label Θ → Prop) (x y : X) : Prop :=
  ∀ φ, F φ → (W.sat passes φ x ↔ W.sat passes φ y)

variable {W passes}

/-- More formulas give finer agreement. -/
theorem AgreeOn.mono {F G : Formula W.Atom W.Label Θ → Prop} (included : ∀ φ, F φ → G φ)
    {x y : X} (agree : AgreeOn W passes G x y) : AgreeOn W passes F x y :=
  fun φ inF => agree φ (included φ inF)

/-- Bisimilar states agree for every observer. -/
theorem agreeOn_of_bisimilar {x y : X} (bisimilar : W.Bisimilar passes x y)
    (F : Formula W.Atom W.Label Θ → Prop) : AgreeOn W passes F x y :=
  fun φ _ => W.logicallyEquivalent_of_bisimilar passes bisimilar φ

variable (W passes)

/-- **A knowledge gap**: the observer confined to `V` cannot tell the states
apart, and a formula of `E` separates them. -/
def KnowledgeGap (V E : Formula W.Atom W.Label Θ → Prop) (x y : X) : Prop :=
  AgreeOn W passes V x y ∧ ∃ φ, E φ ∧ W.sat passes φ x ∧ ¬ W.sat passes φ y

/-- **Perfect zero knowledge against an observer**: the real view and the
simulated view agree on the observer's fragment. -/
def PerfectZeroKnowledge (V : Formula W.Atom W.Label Θ → Prop) (real simulated : X) : Prop :=
  AgreeOn W passes V real simulated

/-- Two states whose outgoing edges correspond, with labels, weights and
targets, reach the same predicates. -/
theorem reaches_of_edgeMap {x y : X} (g : W.span.Edge → W.span.Edge)
    (maps : ∀ e, W.span.source e = x → W.span.source (g e) = y ∧ W.label (g e) = W.label e ∧
      W.weight (g e) = W.weight e ∧ W.span.target (g e) = W.span.target e)
    (injective : ∀ e₁ e₂, W.span.source e₁ = x → W.span.source e₂ = x → g e₁ = g e₂ → e₁ = e₂)
    {ℓ : W.Label} {U : X → Prop} {θ : Θ} (reached : W.Reaches passes ℓ x U θ) :
    W.Reaches passes ℓ y U θ := by
  classical
  obtain ⟨F, into, holds⟩ := reached
  refine ⟨F.image g, fun e member => ?_, ?_⟩
  · obtain ⟨e₀, inF, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨labelled, from_, inside⟩ := into e₀ inF
    obtain ⟨from', labelled', _, targeted⟩ := maps e₀ from_
    refine ⟨labelled'.trans labelled, from', ?_⟩
    rw [targeted]
    exact inside
  · rw [Finset.sum_image fun e₁ h₁ e₂ h₂ same =>
      injective e₁ e₂ (into e₁ h₁).2.1 (into e₂ h₂).2.1 same]
    rw [Finset.sum_congr rfl fun e member => (maps e (into e member).2.1).2.2.1]
    exact holds

end Agreement

/-! ## Knowledge is a formula: a symbolic Σ-protocol -/

namespace SigmaProtocol

/-- The provers, their commitments, the bluffer's guesses, and the accepting
transcripts of a nonce and a challenge. -/
inductive State where
  | honest
  | cheater
  | committed (r : Bool)
  | bluffing (r c : Bool)
  | accepted (r c : Bool)
  deriving DecidableEq

/-- Commit, or answer the challenge `c`. -/
inductive Move where
  | commit
  | ask (c : Bool)
  deriving DecidableEq

/-- The honest prover picks a nonce and answers any challenge; the bluffer
guesses a challenge when it commits and answers only that one. -/
inductive Edge where
  | pick (r : Bool)
  | guess (r c : Bool)
  | answer (r c : Bool)
  | forge (r c : Bool)

def source : Edge → State
  | .pick _ => .honest
  | .guess _ _ => .cheater
  | .answer r _ => .committed r
  | .forge r c => .bluffing r c

def target : Edge → State
  | .pick r => .committed r
  | .guess r c => .bluffing r c
  | .answer r c => .accepted r c
  | .forge r c => .accepted r c

def move : Edge → Move
  | .pick _ => .commit
  | .guess _ _ => .commit
  | .answer _ c => .ask c
  | .forge _ c => .ask c

/-- One edge of weight `1` per move; no atoms. -/
abbrev protocol : WeightedSpan.{0, 0, 0, 0, 0} State ℕ where
  span := ⟨Edge, source, target⟩
  Label := Move
  label := move
  weight _ := 1
  Atom := Empty
  observes a _ := a.elim

abbrev Sat (φ : Formula Empty Move Unit) (x : State) : Prop := protocol.sat supportTest φ x

theorem sat_test {m : Move} {φ : Formula Empty Move Unit} {x : State} :
    Sat (.test m () φ) x ↔ ∃ e, move e = m ∧ source e = x ∧ Sat φ (target e) := by
  show protocol.Reaches supportTest m x (Sat φ) () ↔ _
  rw [protocol.reaches_supportTest_iff]
  constructor
  · rintro ⟨e, labelled, from_, inside, _⟩
    exact ⟨e, labelled, from_, inside⟩
  · rintro ⟨e, labelled, from_, inside⟩
    exact ⟨e, labelled, from_, inside, Nat.one_ne_zero⟩

/-- The sequences of moves a state can run. -/
def Runs : State → List Move → Prop
  | _, [] => True
  | x, m :: rest => ∃ e, move e = m ∧ source e = x ∧ Runs (target e) rest

/-- The moves of a chain. -/
def moves : Formula Empty Move Unit → List Move
  | .test m _ φ => m :: moves φ
  | _ => []

/-- A chain holds exactly when its moves run. -/
theorem sat_chain_iff : ∀ (φ : Formula Empty Move Unit), IsChain φ → ∀ x,
    (Sat φ x ↔ Runs x (moves φ))
  | .top, _, _ => iff_of_true trivial trivial
  | .test m () φ, chain, x => by
      rw [sat_test]
      show _ ↔ ∃ e, move e = m ∧ source e = x ∧ Runs (target e) (moves φ)
      exact exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ =>
        sat_chain_iff φ chain (target e)
  | .atom a, _, _ => a.elim
  | .neg _, chain, _ => False.elim chain
  | .conj _ _, chain, _ => False.elim chain

theorem runs_accepted {r c : Bool} : ∀ {l : List Move}, Runs (.accepted r c) l ↔ l = []
  | [] => iff_of_true trivial rfl
  | _ :: _ => by
      refine iff_of_false ?_ (by simp)
      rintro ⟨e, _, from_, _⟩
      cases e <;> simp [source] at from_

theorem runs_committed {r : Bool} : ∀ {l : List Move},
    Runs (.committed r) l ↔ l = [] ∨ ∃ c, l = [.ask c]
  | [] => iff_of_true trivial (Or.inl rfl)
  | m :: rest => by
      constructor
      · rintro ⟨e, moved, from_, rest'⟩
        cases e with
        | answer r' c =>
            simp only [source, State.committed.injEq] at from_
            subst from_
            have := runs_accepted.mp rest'
            subst this
            exact Or.inr ⟨c, by rw [← moved]; rfl⟩
        | pick _ => simp [source] at from_
        | guess _ _ => simp [source] at from_
        | forge _ _ => simp [source] at from_
      · rintro (empty | ⟨c, same⟩)
        · simp at empty
        · simp only [List.cons.injEq] at same
          obtain ⟨rfl, rfl⟩ := same
          exact ⟨.answer r c, rfl, rfl, trivial⟩

theorem runs_bluffing {r c : Bool} : ∀ {l : List Move},
    Runs (.bluffing r c) l ↔ l = [] ∨ l = [.ask c]
  | [] => iff_of_true trivial (Or.inl rfl)
  | m :: rest => by
      constructor
      · rintro ⟨e, moved, from_, rest'⟩
        cases e with
        | forge r' c' =>
            simp only [source, State.bluffing.injEq] at from_
            obtain ⟨rfl, rfl⟩ := from_
            have := runs_accepted.mp rest'
            subst this
            exact Or.inr (by rw [← moved]; rfl)
        | pick _ => simp [source] at from_
        | guess _ _ => simp [source] at from_
        | answer _ _ => simp [source] at from_
      · rintro (empty | same)
        · simp at empty
        · simp only [List.cons.injEq] at same
          obtain ⟨rfl, rfl⟩ := same
          exact ⟨.forge r c, rfl, rfl, trivial⟩

/-- **The honest prover and the bluffer have the same runs.** -/
theorem runs_honest_iff_cheater : ∀ l : List Move, Runs .honest l ↔ Runs .cheater l
  | [] => Iff.rfl
  | m :: rest => by
      constructor
      · rintro ⟨e, moved, from_, rest'⟩
        cases e with
        | pick r =>
            rcases runs_committed.mp rest' with empty | ⟨c, single⟩
            · exact ⟨.guess r false, moved, rfl, runs_bluffing.mpr (Or.inl empty)⟩
            · exact ⟨.guess r c, moved, rfl, runs_bluffing.mpr (Or.inr single)⟩
        | guess _ _ => simp [source] at from_
        | answer _ _ => simp [source] at from_
        | forge _ _ => simp [source] at from_
      · rintro ⟨e, moved, from_, rest'⟩
        cases e with
        | guess r c =>
            rcases runs_bluffing.mp rest' with empty | single
            · exact ⟨.pick r, moved, rfl, runs_committed.mpr (Or.inl empty)⟩
            · exact ⟨.pick r, moved, rfl, runs_committed.mpr (Or.inr ⟨c, single⟩)⟩
        | pick _ => simp [source] at from_
        | answer _ _ => simp [source] at from_
        | forge _ _ => simp [source] at from_

/-- **A single-run observer cannot tell the honest prover from the bluffer.** -/
theorem chain_agree : AgreeOn protocol supportTest IsChain .honest .cheater := by
  intro φ chain
  exact (sat_chain_iff φ chain _).trans
    ((runs_honest_iff_cheater (moves φ)).trans (sat_chain_iff φ chain _).symm)

/-- After one commitment, both challenges can be answered. -/
def knows : Formula Empty Move Unit :=
  .test .commit () (.conj (.test (.ask false) () .top) (.test (.ask true) () .top))

theorem knows_positive : IsPositive knows := ⟨trivial, trivial⟩

theorem knows_not_chain : ¬ IsChain knows := fun chain => chain

theorem honest_knows : Sat knows .honest :=
  sat_test.mpr ⟨.pick false, rfl, rfl, sat_test.mpr ⟨.answer false false, rfl, rfl, trivial⟩,
    sat_test.mpr ⟨.answer false true, rfl, rfl, trivial⟩⟩

theorem cheater_not_knows : ¬ Sat knows .cheater := by
  rw [knows, sat_test]
  rintro ⟨e, _, from_, both⟩
  cases e with
  | guess r c =>
      obtain ⟨first, second⟩ := both
      obtain ⟨e₁, moved₁, from₁, _⟩ := sat_test.mp first
      obtain ⟨e₂, moved₂, from₂, _⟩ := sat_test.mp second
      cases e₁ <;> cases e₂ <;> simp_all [move, source, target]
  | pick _ => simp [source] at from_
  | answer _ _ => simp [source] at from_
  | forge _ _ => simp [source] at from_

/-- **Knowledge is a formula outside the verifier's fragment**: the single-run
observer cannot tell the honest prover from the bluffer, and a positive formula,
a conjunction beneath a modality, separates them. -/
theorem knowledge_is_a_formula :
    KnowledgeGap protocol supportTest IsChain IsPositive .honest .cheater :=
  ⟨chain_agree, knows, knows_positive, honest_knows, cheater_not_knows⟩

end SigmaProtocol

/-! ## Grades: perfect simulation and a measured leak -/

namespace Grades

/-- The real view, the simulator's view, a biased prover's view, and the
transcripts of a nonce and a challenge. -/
inductive State where
  | real
  | simulated
  | biased
  | transcript (r c : Bool)
  deriving DecidableEq

inductive Edge where
  | run (r c : Bool)
  | simulate (r c : Bool)
  | runBiased (r c : Bool)
  deriving DecidableEq

def source : Edge → State
  | .run _ _ => .real
  | .simulate _ _ => .simulated
  | .runBiased _ _ => .biased

def target : Edge → State
  | .run r c => .transcript r c
  | .simulate r c => .transcript r c
  | .runBiased r c => .transcript r c

/-- Rates: uniform for the real run and the simulator, three to one for the
biased prover. Every view has total weight `8`. -/
def weight : Edge → ℕ
  | .run _ _ => 2
  | .simulate _ _ => 2
  | .runBiased r _ => if r then 3 else 1

/-- The one atom: the transcript used the nonce `true`. -/
inductive Atom where
  | nonceTrue

def observes : Atom → State → Prop
  | .nonceTrue, .transcript r _ => r = true
  | .nonceTrue, _ => False

abbrev views : WeightedSpan.{0, 0, 0, 0, 0} State ℕ where
  span := ⟨Edge, source, target⟩
  Label := Unit
  label _ := ()
  weight := weight
  Atom := Atom
  observes := observes

/-- Exchange the real run and the simulator. -/
def swapView : Edge → Edge
  | .run r c => .simulate r c
  | .simulate r c => .run r c
  | e => e

theorem real_bisimilar_simulated : views.Bisimilar thresholdTest .real .simulated := by
  refine ⟨fun a b => a = b ∨ (a = .real ∧ b = .simulated) ∨ (a = .simulated ∧ b = .real),
    ⟨?_, ?_⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) a <;> cases a <;> simp [observes]
  · have forward : ∀ {x y : State}, (x = .real ∧ y = .simulated) ∨ (x = .simulated ∧ y = .real) →
        ∀ {U : State → Prop} {θ : Threshold ℕ},
          views.Reaches thresholdTest () x U θ → views.Reaches thresholdTest () y U θ := by
      rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) U θ reached
      · refine reaches_of_edgeMap views thresholdTest swapView ?_ ?_ reached
        · intro e from_
          cases e <;> simp_all [views, source, swapView, weight, target]
        · intro e₁ e₂ from₁ from₂ same
          cases e₁ <;> cases e₂ <;> simp_all [views, source, swapView]
      · refine reaches_of_edgeMap views thresholdTest swapView ?_ ?_ reached
        · intro e from_
          cases e <;> simp_all [views, source, swapView, weight, target]
        · intro e₁ e₂ from₁ from₂ same
          cases e₁ <;> cases e₂ <;> simp_all [views, source, swapView]
    rintro x y related ℓ U _ θ
    cases ℓ
    rcases related with rfl | swapped
    · exact Iff.rfl
    · refine ⟨forward swapped, forward ?_⟩
      rcases swapped with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩

/-- **Perfect zero knowledge**: the real view is bisimilar to the simulator's,
so no observer, of any fragment, tells them apart. -/
theorem perfect (V : Formula Atom Unit (Threshold ℕ) → Prop) :
    PerfectZeroKnowledge views thresholdTest V .real .simulated :=
  agreeOn_of_bisimilar real_bisimilar_simulated V

/-- At least `5` of the weight reaches a transcript with the nonce `true`. -/
def leak : Formula Atom Unit (Threshold ℕ) := .test () (.atLeast 5) (.atom .nonceTrue)

/-- **The biased prover leaks**: its view reaches the nonce `true` with weight
`6`, the simulator's with weight `4`. -/
theorem biased_leaks :
    views.sat thresholdTest leak .biased ∧ ¬ views.sat thresholdTest leak .simulated := by
  constructor
  · refine ⟨{.runBiased true false, .runBiased true true}, fun e member => ?_, 1, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    · simp [views, weight]
  · rintro ⟨F, into, c, total⟩
    let S : Finset views.span.Edge := {.simulate true false, .simulate true true}
    have inside : F ⊆ S := by
      intro e member
      obtain ⟨_, from_, observed⟩ := into e member
      cases e with
      | simulate r c' =>
          cases r
          · exact absurd (show false = true from observed) (by decide)
          · cases c' <;> simp [S]
      | run _ _ => simp [source] at from_
      | runBiased _ _ => simp [source] at from_
    have bounded := Finset.sum_le_sum_of_subset (f := views.weight) inside
    have four : ∑ e ∈ S, views.weight e = 4 := by simp [S, weight]
    omega

theorem biased_not_zeroKnowledge (V : Formula Atom Unit (Threshold ℕ) → Prop) (hasLeak : V leak) :
    ¬ PerfectZeroKnowledge views thresholdTest V .biased .simulated :=
  fun agree => biased_leaks.2 ((agree leak hasLeak).mp biased_leaks.1)

end Grades

/-! ## Extraction is relational -/

open Mettapedia.Languages.MeTTa.Seal.PatternRespect in
/-- **Extraction is relational**: a witness sealed under a brand cannot be told
from another by any program whose patterns respect the brand, and the holder of
the brand extracts it. Whether a witness can be extracted is a property of the
pair of proof and observer. -/
theorem extraction_is_relational {Brand : Type} [DecidableEq Brand] (b : Brand) :
    (∀ P : List (Rule Brand), Respects b P →
      (Accepts identityEq P (box b 1) ↔ Accepts identityEq P (box b 2))) ∧
      Accepts identityEq (opener b) (box b 1) ∧ ¬ Accepts identityEq (opener b) (box b 2) :=
  ⟨fun _ respects => accepts_iff_of_respects respects (box_blind b 1 2),
    opener_accepts b identityEq, opener_rejects b identityEq⟩

end Mettapedia.GSLT.ZeroKnowledge
