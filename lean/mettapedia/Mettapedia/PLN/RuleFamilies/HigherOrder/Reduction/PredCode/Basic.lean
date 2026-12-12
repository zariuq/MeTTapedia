module

public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Tactic.DeriveEncodable
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Pairing

/-!
# Predicate Codes for Universal Hyperprior

This file defines predicate codes that represent finite Boolean combinations.

## Core Insight

Every finite Boolean combination can be represented as a code, providing a
structured way to work with predicates.

## Main Definitions

- `PredCode U`: Inductive type representing predicate codes over universe U
- `evalPred`: Evaluates a predicate code to get the actual predicate

## Status

**COMPLETE**: All definitions, evaluation, basic properties, and Encodable instance proven

## References

- Solomonoff, "A Formal Theory of Inductive Inference" (1964)
- Li & Vitányi, "An Introduction to Kolmogorov Complexity" (2008)
- [Mathlib.Computability.PartrecCode](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/PartrecCode.html)
- [Mathlib.Data.Nat.Pairing](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Pairing.html)
-/


@[expose] public section

namespace Mettapedia.PLN.RuleFamilies.HigherOrder.Reduction

/-! ## Predicate Code Inductive Type -/

/-- **PredCode**: Codes for finite Boolean combinations of predicates

This inductive type represents computable predicates:
- `trivial`: Always-true predicate (λ _ => True)
- `singleton`: Predicate satisfied by exactly one element
- `comp_and`: Conjunction of two predicates
- `comp_or`: Disjunction of two predicates
- `comp_not`: Negation of a predicate
-/
inductive PredCode (U : Type*) where
  | trivial : PredCode U
  | singleton : U → PredCode U
  | comp_and : PredCode U → PredCode U → PredCode U
  | comp_or : PredCode U → PredCode U → PredCode U
  | comp_not : PredCode U → PredCode U
deriving Repr

/-! ## Evaluation Function -/

/-- **evalPred**: Evaluate a predicate code to get the actual predicate

Interprets a PredCode as a function U → Prop.
Termination is automatic via structural recursion.
-/
def evalPred {U : Type*} : PredCode U → (U → Prop)
  | .trivial => fun _ => True
  | .singleton u₀ => fun u => u = u₀
  | .comp_and p q => fun u => evalPred p u ∧ evalPred q u
  | .comp_or p q => fun u => evalPred p u ∨ evalPred q u
  | .comp_not p => fun u => ¬evalPred p u

/-! ## Basic Properties (Fully Proven) -/

/-- Trivial predicate is satisfied by all elements -/
theorem evalPred_trivial_true {U : Type*} (u : U) :
    evalPred (.trivial : PredCode U) u := by
  unfold evalPred
  trivial

/-- Singleton predicate is satisfied only by the specified element -/
theorem evalPred_singleton_iff {U : Type*} (u₀ u : U) :
    evalPred (.singleton u₀) u ↔ u = u₀ := by
  unfold evalPred
  rfl

/-! ## Encodable Instance

**Key Achievement**: Automatic derivation via Mathlib.Tactic.DeriveEncodable

For PredCode U to be encodable, the universe U must be encodable.
This allows enumeration of predicate codes for use in Solomonoff priors.

The encoding strategy is handled automatically by Lean's deriving mechanism,
which generates appropriate encode/decode functions and proves the inverse
relationship (encodek theorem) without manual intervention.

**Key Insight**: No manual encode/decode/termination proofs needed!
The `Mathlib.Tactic.DeriveEncodable` import enables automatic generation
for inductive types like PredCode.

**Usage**: To use this in contexts requiring encodable predicates:
```lean
variable {U : Type*} [Encodable U]
#check (inferInstance : Encodable (PredCode U))
```
-/

section EncodableInstance

variable {U : Type*} [Encodable U]

-- Encodable instance for PredCode, automatically derived
private def PredCode.encodeNat [Encodable U] : PredCode U → Nat
  | .trivial => 0
  | .singleton u => 5 * Encodable.encode u + 1
  | .comp_and p q => 5 * Nat.pair (encodeNat p) (encodeNat q) + 2
  | .comp_or p q => 5 * Nat.pair (encodeNat p) (encodeNat q) + 3
  | .comp_not p => 5 * encodeNat p + 4

private def PredCode.decodeNat [Encodable U] (n : Nat) : Option (PredCode U) :=
  if h0 : n = 0 then some .trivial
  else
    let q := n / 5
    have hq : q < n := by omega
    match n % 5 with
    | 1 => .singleton <$> Encodable.decode q
    | 2 =>
        have h1 : q.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : q.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .comp_and <$> decodeNat q.unpair.1 <*> decodeNat q.unpair.2
    | 3 =>
        have h1 : q.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : q.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .comp_or <$> decodeNat q.unpair.1 <*> decodeNat q.unpair.2
    | 4 => .comp_not <$> decodeNat q
    | _ => none
termination_by n

private theorem PredCode.decodeNat_encodeNat [Encodable U] (p : PredCode U) :
    PredCode.decodeNat (PredCode.encodeNat p) = some p := by
  induction p with
  | trivial => simp [encodeNat, decodeNat]
  | singleton u =>
      rw [encodeNat, decodeNat]
      have hne : 5 * Encodable.encode u + 1 ≠ 0 := by omega
      have hdiv : (5 * Encodable.encode u + 1) / 5 = Encodable.encode u := by omega
      have hmod : (5 * Encodable.encode u + 1) % 5 = 1 := by omega
      simp [hne, hdiv, hmod, Encodable.encodek]
  | comp_and p q ihp ihq =>
      rw [encodeNat, decodeNat]
      have hne : 5 * Nat.pair (encodeNat p) (encodeNat q) + 2 ≠ 0 := by omega
      have hdiv : (5 * Nat.pair (encodeNat p) (encodeNat q) + 2) / 5 = Nat.pair (encodeNat p) (encodeNat q) := by omega
      have hmod : (5 * Nat.pair (encodeNat p) (encodeNat q) + 2) % 5 = 2 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, ihp, ihq]
  | comp_or p q ihp ihq =>
      rw [encodeNat, decodeNat]
      have hne : 5 * Nat.pair (encodeNat p) (encodeNat q) + 3 ≠ 0 := by omega
      have hdiv : (5 * Nat.pair (encodeNat p) (encodeNat q) + 3) / 5 = Nat.pair (encodeNat p) (encodeNat q) := by omega
      have hmod : (5 * Nat.pair (encodeNat p) (encodeNat q) + 3) % 5 = 3 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, ihp, ihq]
  | comp_not p ihp =>
      rw [encodeNat, decodeNat]
      have hne : 5 * encodeNat p + 4 ≠ 0 := by omega
      have hdiv : (5 * encodeNat p + 4) / 5 = encodeNat p := by omega
      have hmod : (5 * encodeNat p + 4) % 5 = 4 := by omega
      simp [hne, hdiv, hmod, ihp]

@[no_expose] instance : Encodable (PredCode U) where
  encode := PredCode.encodeNat
  decode := PredCode.decodeNat
  encodek := PredCode.decodeNat_encodeNat

/-- Verify the Encodable instance exists -/
example : Encodable (PredCode U) := inferInstance

end EncodableInstance

end Mettapedia.PLN.RuleFamilies.HigherOrder.Reduction
