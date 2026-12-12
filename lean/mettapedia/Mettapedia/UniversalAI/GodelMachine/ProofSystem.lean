module

public import Mathlib.Tactic.DeriveEncodable
public import Mettapedia.UniversalAI.GodelMachine.Basic

/-!
# Syntactic proof systems for Gödel-machine representations

The semantic shell in `Basic` uses `Prop` and an abstract provability predicate.
That is sufficient for the proved safe-improvement theorems, but it cannot
serve as its own Gödel encoding.  This module supplies an honest syntactic
layer: an encodable arithmetic language, proof-relevant derivations, and a
sound interpretation interface.

It deliberately does **not** claim a diagonal lemma, a halting formula, or an
encoding of `GodelMachineState`.  Those require concrete substitution,
arithmetization, and a representable machine state.  In particular, a
reflexive equality is not treated as a self-description theorem.

## References

* Kurt Gödel (1931), *On Formally Undecidable Propositions*.
* Jürgen Schmidhuber (2003), *Gödel Machines: Self-Referential Universal
  Problem Solvers Making Provably Optimal Self-Improvements*.
-/


@[expose] public section

namespace Mettapedia.UniversalAI.GodelMachine

universe uAxiom uInference

/-- First-order arithmetic terms used by a concrete syntactic proof system. -/
inductive ArithTerm where
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | var : ℕ → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm
  deriving DecidableEq, Repr

private def ArithTerm.encodeNat : ArithTerm → ℕ
  | .zero => 0
  | .succ t => 5 * encodeNat t + 1
  | .var n => 5 * n + 2
  | .add a b => 5 * Nat.pair (encodeNat a) (encodeNat b) + 3
  | .mul a b => 5 * Nat.pair (encodeNat a) (encodeNat b) + 4

private def ArithTerm.decodeNat (n : ℕ) : Option ArithTerm :=
  if _ : n = 0 then some .zero
  else
    let q := n / 5
    have hq : q < n := by omega
    match n % 5 with
    | 1 => .succ <$> decodeNat q
    | 2 => some (.var q)
    | 3 =>
        have h1 : q.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : q.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .add <$> decodeNat q.unpair.1 <*> decodeNat q.unpair.2
    | 4 =>
        have h1 : q.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : q.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .mul <$> decodeNat q.unpair.1 <*> decodeNat q.unpair.2
    | _ => none
termination_by n

private theorem ArithTerm.decodeNat_encodeNat (t : ArithTerm) :
    ArithTerm.decodeNat (ArithTerm.encodeNat t) = some t := by
  induction t with
  | zero => simp [encodeNat, decodeNat]
  | succ t ih =>
      rw [encodeNat, decodeNat]
      have hne : 5 * encodeNat t + 1 ≠ 0 := by omega
      have hdiv : (5 * encodeNat t + 1) / 5 = encodeNat t := by omega
      have hmod : (5 * encodeNat t + 1) % 5 = 1 := by omega
      simp [hne, hdiv, hmod, ih]
  | var k =>
      rw [encodeNat, decodeNat]
      have hne : 5 * k + 2 ≠ 0 := by omega
      have hdiv : (5 * k + 2) / 5 = k := by omega
      have hmod : (5 * k + 2) % 5 = 2 := by omega
      simp [hne, hdiv, hmod]
  | add a b iha ihb =>
      rw [encodeNat, decodeNat]
      have hne : 5 * Nat.pair (encodeNat a) (encodeNat b) + 3 ≠ 0 := by omega
      have hdiv : (5 * Nat.pair (encodeNat a) (encodeNat b) + 3) / 5 = Nat.pair (encodeNat a) (encodeNat b) := by omega
      have hmod : (5 * Nat.pair (encodeNat a) (encodeNat b) + 3) % 5 = 3 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, iha, ihb]
  | mul a b iha ihb =>
      rw [encodeNat, decodeNat]
      have hne : 5 * Nat.pair (encodeNat a) (encodeNat b) + 4 ≠ 0 := by omega
      have hdiv : (5 * Nat.pair (encodeNat a) (encodeNat b) + 4) / 5 = Nat.pair (encodeNat a) (encodeNat b) := by omega
      have hmod : (5 * Nat.pair (encodeNat a) (encodeNat b) + 4) % 5 = 4 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, iha, ihb]

@[no_expose] instance : Encodable ArithTerm where
  encode := ArithTerm.encodeNat
  decode := ArithTerm.decodeNat
  encodek := ArithTerm.decodeNat_encodeNat

/-- Numerals embedded in arithmetic syntax. -/
def ArithTerm.ofNat : ℕ → ArithTerm
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

/-- Arithmetic formulas with numeric variable identifiers.  A future
substitution development must state and prove its binding laws. -/
inductive ArithFormula where
  | eq : ArithTerm → ArithTerm → ArithFormula
  | lt : ArithTerm → ArithTerm → ArithFormula
  | neg : ArithFormula → ArithFormula
  | conj : ArithFormula → ArithFormula → ArithFormula
  | disj : ArithFormula → ArithFormula → ArithFormula
  | impl : ArithFormula → ArithFormula → ArithFormula
  | forall_ : ℕ → ArithFormula → ArithFormula
  | exists_ : ℕ → ArithFormula → ArithFormula
  deriving DecidableEq, Repr

private def ArithFormula.encodeNat : ArithFormula → ℕ
  | .eq a b => 8 * Nat.pair (Encodable.encode a) (Encodable.encode b) + 1
  | .lt a b => 8 * Nat.pair (Encodable.encode a) (Encodable.encode b) + 2
  | .neg f => 8 * encodeNat f + 3
  | .conj f g => 8 * Nat.pair (encodeNat f) (encodeNat g) + 4
  | .disj f g => 8 * Nat.pair (encodeNat f) (encodeNat g) + 5
  | .impl f g => 8 * Nat.pair (encodeNat f) (encodeNat g) + 6
  | .forall_ k f => 8 * Nat.pair k (encodeNat f) + 7
  | .exists_ k f => 8 * (Nat.pair k (encodeNat f) + 1)

private def ArithFormula.decodeNat (n : ℕ) : Option ArithFormula :=
  if _ : n = 0 then none
  else
    let q := n / 8
    have hq : q < n := by omega
    match n % 8 with
    | 1 => .eq <$> Encodable.decode q.unpair.1 <*> Encodable.decode q.unpair.2
    | 2 => .lt <$> Encodable.decode q.unpair.1 <*> Encodable.decode q.unpair.2
    | 3 => .neg <$> decodeNat q
    | 4 =>
        have h1 : q.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : q.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .conj <$> decodeNat q.unpair.1 <*> decodeNat q.unpair.2
    | 5 =>
        have h1 : q.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : q.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .disj <$> decodeNat q.unpair.1 <*> decodeNat q.unpair.2
    | 6 =>
        have h1 : q.unpair.1 < n := Nat.lt_of_le_of_lt (Nat.unpair_left_le q) hq
        have h2 : q.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .impl <$> decodeNat q.unpair.1 <*> decodeNat q.unpair.2
    | 7 =>
        have h2 : q.unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le q) hq
        .forall_ q.unpair.1 <$> decodeNat q.unpair.2
    | _ =>
        let q' := q - 1
        have h2 : q'.unpair.2 < n := by
          have := Nat.unpair_right_le q'
          omega
        .exists_ q'.unpair.1 <$> decodeNat q'.unpair.2
termination_by n

private theorem ArithFormula.decodeNat_encodeNat (f : ArithFormula) :
    ArithFormula.decodeNat (ArithFormula.encodeNat f) = some f := by
  induction f with
  | eq a b =>
      rw [encodeNat, decodeNat]
      have hne : 8 * Nat.pair (Encodable.encode a) (Encodable.encode b) + 1 ≠ 0 := by omega
      have hdiv : (8 * Nat.pair (Encodable.encode a) (Encodable.encode b) + 1) / 8 = Nat.pair (Encodable.encode a) (Encodable.encode b) := by omega
      have hmod : (8 * Nat.pair (Encodable.encode a) (Encodable.encode b) + 1) % 8 = 1 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, Encodable.encodek]
  | lt a b =>
      rw [encodeNat, decodeNat]
      have hne : 8 * Nat.pair (Encodable.encode a) (Encodable.encode b) + 2 ≠ 0 := by omega
      have hdiv : (8 * Nat.pair (Encodable.encode a) (Encodable.encode b) + 2) / 8 = Nat.pair (Encodable.encode a) (Encodable.encode b) := by omega
      have hmod : (8 * Nat.pair (Encodable.encode a) (Encodable.encode b) + 2) % 8 = 2 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, Encodable.encodek]
  | neg f ih =>
      rw [encodeNat, decodeNat]
      have hne : 8 * encodeNat f + 3 ≠ 0 := by omega
      have hdiv : (8 * encodeNat f + 3) / 8 = encodeNat f := by omega
      have hmod : (8 * encodeNat f + 3) % 8 = 3 := by omega
      simp [hne, hdiv, hmod, ih]
  | conj f g ihf ihg =>
      rw [encodeNat, decodeNat]
      have hne : 8 * Nat.pair (encodeNat f) (encodeNat g) + 4 ≠ 0 := by omega
      have hdiv : (8 * Nat.pair (encodeNat f) (encodeNat g) + 4) / 8 = Nat.pair (encodeNat f) (encodeNat g) := by omega
      have hmod : (8 * Nat.pair (encodeNat f) (encodeNat g) + 4) % 8 = 4 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, ihf, ihg]
  | disj f g ihf ihg =>
      rw [encodeNat, decodeNat]
      have hne : 8 * Nat.pair (encodeNat f) (encodeNat g) + 5 ≠ 0 := by omega
      have hdiv : (8 * Nat.pair (encodeNat f) (encodeNat g) + 5) / 8 = Nat.pair (encodeNat f) (encodeNat g) := by omega
      have hmod : (8 * Nat.pair (encodeNat f) (encodeNat g) + 5) % 8 = 5 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, ihf, ihg]
  | impl f g ihf ihg =>
      rw [encodeNat, decodeNat]
      have hne : 8 * Nat.pair (encodeNat f) (encodeNat g) + 6 ≠ 0 := by omega
      have hdiv : (8 * Nat.pair (encodeNat f) (encodeNat g) + 6) / 8 = Nat.pair (encodeNat f) (encodeNat g) := by omega
      have hmod : (8 * Nat.pair (encodeNat f) (encodeNat g) + 6) % 8 = 6 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, ihf, ihg]
  | forall_ k f ih =>
      rw [encodeNat, decodeNat]
      have hne : 8 * Nat.pair k (encodeNat f) + 7 ≠ 0 := by omega
      have hdiv : (8 * Nat.pair k (encodeNat f) + 7) / 8 = Nat.pair k (encodeNat f) := by omega
      have hmod : (8 * Nat.pair k (encodeNat f) + 7) % 8 = 7 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, ih]
  | exists_ k f ih =>
      rw [encodeNat, decodeNat]
      have hne : 8 * (Nat.pair k (encodeNat f) + 1) ≠ 0 := by omega
      have hdiv : (8 * (Nat.pair k (encodeNat f) + 1)) / 8 = Nat.pair k (encodeNat f) + 1 := by omega
      have hmod : (8 * (Nat.pair k (encodeNat f) + 1)) % 8 = 0 := by omega
      simp [hne, hdiv, hmod, Nat.unpair_pair, ih]

@[no_expose] instance : Encodable ArithFormula where
  encode := ArithFormula.encodeNat
  decode := ArithFormula.decodeNat
  encodek := ArithFormula.decodeNat_encodeNat

/-- A genuine injective code for arithmetic terms, obtained from the derived
`Encodable` instance rather than an ad-hoc collision-prone arithmetic score. -/
def termCode : ArithTerm → ℕ := Encodable.encode

theorem termCode_injective : Function.Injective termCode :=
  Encodable.encode_injective

/-- A genuine injective code for arithmetic formulas. -/
def formulaCode : ArithFormula → ℕ := Encodable.encode

theorem formulaCode_injective : Function.Injective formulaCode :=
  Encodable.encode_injective

/-- A syntactic theory with proof-relevant axioms and inference receipts.

`Inference premises conclusion` may have several inhabitants, preserving
distinct rule applications with the same endpoints. -/
structure ArithmetizedTheory where
  Axiom : ArithFormula → Type uAxiom
  Inference : List ArithFormula → ArithFormula → Type uInference
  interpret : ArithFormula → Prop
  axiomSound : ∀ {formula}, Axiom formula → interpret formula
  inferenceSound : ∀ {premises conclusion},
    Inference premises conclusion →
      (∀ premise, premise ∈ premises → interpret premise) →
      interpret conclusion

namespace ArithmetizedTheory

/-- Proof-relevant derivations generated by the theory's own axioms and
inference rules. -/
inductive Derivation (theory : ArithmetizedTheory) : ArithFormula → Type _ where
  | fromAxiom {formula} : theory.Axiom formula → Derivation theory formula
  | fromInference {premises conclusion} :
      theory.Inference premises conclusion →
      (∀ premise, premise ∈ premises → Derivation theory premise) →
      Derivation theory conclusion

/-- Every generated derivation is sound in the theory's stated
interpretation. -/
theorem derivation_sound (theory : ArithmetizedTheory) :
    ∀ {formula}, theory.Derivation formula → theory.interpret formula := by
  intro formula derivation
  induction derivation with
  | fromAxiom evidence => exact theory.axiomSound evidence
  | @fromInference premises conclusion ruleEvidence premiseEvidence inductionHypotheses =>
      exact theory.inferenceSound ruleEvidence (fun premise membership =>
        inductionHypotheses premise membership)

end ArithmetizedTheory

/-- A concrete state encoding is additional structure, not a consequence of
having a semantic state type. -/
structure StateEncoding (State : Type*) where
  encode : State → ℕ
  injective : Function.Injective encode

/-- Distinct states receive distinct codes under a genuine state encoding. -/
theorem StateEncoding.ne_code_ne {State : Type*} (encoding : StateEncoding State)
    {left right : State} (different : left ≠ right) :
    encoding.encode left ≠ encoding.encode right := by
  exact fun equalCodes => different (encoding.injective equalCodes)

end Mettapedia.UniversalAI.GodelMachine
