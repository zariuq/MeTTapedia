module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Basic

/-!
# Readings of one query

A receiver fixes a question before it looks at any evidence: the class of models in scope and a query
evaluated in each model. The same query then has several readings, which this file keeps apart:

* true or false in a named model `M` (which must itself be in scope);
* entailed, its negation entailed, or independent over the class;
* inconsistent: the class is empty;
* no claim, with the reason: undetermined (work can resume), outside the supported fragment,
  insufficient retained evidence, or invalid evidence.

A reading in the least model is the reading in a named model together with a proof that the named model
is the least one; that proof belongs to the setting (see `RegularLayer`).

The theorems say which readings follow from which, and the examples show that the others do not: a model
refuting a query refutes its entailment but does not entail its negation; and a query can be entailed over
the finite models of a theory but not over all its models.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout

universe u

/-- A question fixed by the receiver: the models in scope and the query in each model. -/
structure Question (W : Type u) where
  Models : W → Prop
  holds : W → Prop

/-- Why a receiver makes no claim. -/
inductive NoClaim where
  | undetermined
  | outside
  | insufficient
  | invalid
  deriving DecidableEq, Repr

/-- The readings a receiver can return for a question. -/
inductive Reading (W : Type u) where
  | holdsIn (M : W)
  | failsIn (M : W)
  | entailed
  | negEntailed
  | independent
  | inconsistent
  | none (why : NoClaim)

variable {W : Type u}

/-- What a reading asserts about the question. A reading without a claim asserts nothing. -/
def Reading.Meaning (Q : Question W) : Reading W → Prop
  | .holdsIn M => Q.Models M ∧ Q.holds M
  | .failsIn M => Q.Models M ∧ ¬ Q.holds M
  | .entailed => ∀ M, Q.Models M → Q.holds M
  | .negEntailed => ∀ M, Q.Models M → ¬ Q.holds M
  | .independent => (∃ M, Q.Models M ∧ Q.holds M) ∧ (∃ M, Q.Models M ∧ ¬ Q.holds M)
  | .inconsistent => ∀ M, ¬ Q.Models M
  | .none _ => True

/-- A model in scope where the query fails refutes its entailment. -/
theorem failsIn_not_entailed {Q : Question W} {M : W} (h : (Reading.failsIn M).Meaning Q) :
    ¬ (Reading.entailed).Meaning Q :=
  fun he => h.2 (he M h.1)

/-- A model in scope where the query holds refutes the entailment of its negation. -/
theorem holdsIn_not_negEntailed {Q : Question W} {M : W} (h : (Reading.holdsIn M).Meaning Q) :
    ¬ (Reading.negEntailed).Meaning Q :=
  fun hn => hn M h.1 h.2

/-- Independence needs a witness for each side. -/
theorem independent_of_witnesses {Q : Question W} {M N : W} (hM : (Reading.holdsIn M).Meaning Q)
    (hN : (Reading.failsIn N).Meaning Q) : (Reading.independent).Meaning Q :=
  ⟨⟨M, hM⟩, ⟨N, hN⟩⟩

/-- Independence is exactly the failure of both entailments. -/
theorem independent_iff {Q : Question W} :
    (Reading.independent).Meaning Q ↔ ¬ (Reading.entailed).Meaning Q ∧ ¬ (Reading.negEntailed).Meaning Q := by
  simp only [Reading.Meaning]
  constructor
  · rintro ⟨⟨M, hM, hq⟩, ⟨N, hN, hnq⟩⟩
    exact ⟨fun h => hnq (h N hN), fun h => h M hM hq⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc
      exact h2 fun M hM hq => hc ⟨M, hM, hq⟩
    · by_contra hc
      exact h1 fun N hN => by_contra fun hq => hc ⟨N, hN, hq⟩

/-- An inconsistent class entails everything, so inconsistency is recorded separately. -/
theorem inconsistent_entails {Q : Question W} (h : (Reading.inconsistent).Meaning Q) :
    (Reading.entailed).Meaning Q ∧ (Reading.negEntailed).Meaning Q :=
  ⟨fun M hM => (h M hM).elim, fun M hM => (h M hM).elim⟩

/-- Restricting the class keeps entailment. -/
theorem entailed_mono {Q : Question W} (K : W → Prop) (hK : ∀ M, K M → Q.Models M)
    (h : (Reading.entailed).Meaning Q) : (Reading.entailed).Meaning ⟨K, Q.holds⟩ :=
  fun M hM => h M (hK M hM)

/-! ## The class of models cannot be exchanged

`f (g x) = x` entails `g (f x) = x` in every finite model and not in every model. -/

/-- A carrier with two unary operations. -/
structure Rotation where
  D : Type
  f : D → D
  g : D → D

/-- The law `f (g x) = x`. -/
def Rotation.law (M : Rotation) : Prop := ∀ x, M.f (M.g x) = x

/-- The query `g (f x) = x`. -/
def Rotation.turned (M : Rotation) : Prop := ∀ x, M.g (M.f x) = x

/-- In a finite model the law gives the turned equation. -/
theorem Rotation.turned_of_finite (M : Rotation) [Finite M.D] (h : M.law) : M.turned := by
  have hinj : Function.Injective M.g := Function.LeftInverse.injective h
  have hsurj : Function.Surjective M.g := Finite.injective_iff_surjective.mp hinj
  intro x
  obtain ⟨y, rfl⟩ := hsurj x
  rw [h y]

/-- The natural numbers with predecessor and successor satisfy the law and not the turned equation. -/
def Rotation.nat : Rotation := ⟨ℕ, Nat.pred, Nat.succ⟩

theorem Rotation.nat_law : Rotation.nat.law := fun _ => rfl

theorem Rotation.nat_not_turned : ¬ Rotation.nat.turned := fun h =>
  Nat.succ_ne_zero (Nat.pred 0) (h (0 : ℕ))

/-- The two questions: same query, finite models or all models. -/
def finiteRotation : Question Rotation := ⟨fun M => M.law ∧ Finite M.D, Rotation.turned⟩
def allRotation : Question Rotation := ⟨Rotation.law, Rotation.turned⟩

theorem finiteRotation_entailed : (Reading.entailed).Meaning finiteRotation := by
  rintro M ⟨hl, hf⟩
  exact M.turned_of_finite hl

theorem allRotation_not_entailed : ¬ (Reading.entailed).Meaning allRotation :=
  failsIn_not_entailed (M := Rotation.nat) ⟨Rotation.nat_law, Rotation.nat_not_turned⟩

/-- The turned equation is not even refuted over all models: the one-point model satisfies both. -/
def Rotation.unit : Rotation := ⟨Unit, id, id⟩

theorem allRotation_independent : (Reading.independent).Meaning allRotation :=
  independent_of_witnesses (M := Rotation.unit) (N := Rotation.nat)
    ⟨fun _ => rfl, fun _ => rfl⟩ ⟨Rotation.nat_law, Rotation.nat_not_turned⟩

end Mettapedia.Logic.SaturatedModels.SaturationReadout
