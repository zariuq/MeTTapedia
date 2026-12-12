module

public import Mettapedia.PLN.Core.CompletePLN
public import Mettapedia.PLN.Evidence.BinaryEvidence
public import Mettapedia.PLN.WorldModel.BinaryWorldModel

/-!
# PLN Joint BinaryEvidence Semantics (Dirichlet over Worlds)

This module prototypes the **theoretically correct** way to "pass evidence around" for PLN:

*BinaryEvidence is not a per-link Beta posterior.*  Instead, the exact conjugate-prior evidence for a
finite collection of propositions is a **Dirichlet posterior over complete worlds**.

Concretely, for `n` binary propositions there are `2^n` complete worlds.  A Dirichlet posterior is
parameterized by nonnegative "counts" `α : Fin (2^n) → ℝ≥0∞`.

From this joint evidence, we can derive (exactly, by marginalization):
- evidence for a proposition `A` (a Beta posterior for `P(A)`)
- evidence for a link `A ⟹ B` (a Beta posterior for `P(B|A)`)

This avoids heuristic confidence/weight propagation rules (e.g. `min`) entirely:
derived links get their evidence from the *same underlying joint evidence*.

This file is intentionally small: it provides the core extraction operations and the key
"revision commutes with extraction" lemmas.  It is a good substrate for a complete PLN proof
calculus whose judgments carry joint evidence.
-/

@[expose] public section

namespace Mettapedia.PLN.Evidence.PLNJointEvidence

open scoped ENNReal

open Mettapedia.PLN.Core.CompletePLN
open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.WorldModel

/-! ## Joint evidence over `n` binary propositions -/

/-- Joint (Dirichlet) evidence over `n` binary propositions:
nonnegative "counts" for each of the `2^n` complete worlds. -/
abbrev JointEvidence (n : ℕ) : Type := Fin (2 ^ n) → ℝ≥0∞

namespace JointEvidence

variable {n : ℕ}

/-! ### Revision (adding evidence from disjoint observations)

`JointEvidence n` is a function type, so it inherits the standard pointwise additive structure.
Revision is `+` (adding Dirichlet pseudo-counts worldwise). -/

/-! ### Generic counting over worlds -/

/-- Total evidence mass (Dirichlet total concentration). -/
noncomputable def total (E : JointEvidence n) : ℝ≥0∞ :=
  Finset.univ.sum E

/-- Count of worlds satisfying a Boolean predicate. -/
noncomputable def countWorld (E : JointEvidence n) (P : Fin (2 ^ n) → Bool) : ℝ≥0∞ :=
  Finset.univ.sum fun w => if P w then E w else 0

theorem countWorld_add (E₁ E₂ : JointEvidence n) (P : Fin (2 ^ n) → Bool) :
    countWorld (n := n) (E := E₁ + E₂) P =
      countWorld (n := n) (E := E₁) P + countWorld (n := n) (E := E₂) P := by
  classical
  unfold countWorld
  -- Split the integrand and use `Finset.sum_add_distrib`.
  have h :
      (fun w => if P w then (E₁ w + E₂ w) else 0) =
        (fun w => (if P w then E₁ w else 0) + (if P w then E₂ w else 0)) := by
    funext w
    by_cases hP : P w <;> simp [hP]
  -- Rewrite with `h`, then distribute the sum.
  simp [h, Finset.sum_add_distrib]

/-! ### Derived BinaryEvidence for propositions and links -/

/-- BinaryEvidence for a proposition `A` (Beta parameters for `P(A)`), extracted from joint evidence. -/
noncomputable def propEvidence (E : JointEvidence n) (A : Fin n) : BinaryEvidence :=
  ⟨countWorld (n := n) (E := E) (fun w => worldToAssignment n w A),
   countWorld (n := n) (E := E) (fun w => !(worldToAssignment n w A))⟩

  /-- BinaryEvidence for a link `A ⟹ B` (Beta parameters for `P(B|A)`), extracted from joint evidence. -/
  noncomputable def linkEvidence (E : JointEvidence n) (A B : Fin n) : BinaryEvidence :=
    ⟨countWorld (n := n) (E := E) (fun w => worldToAssignment n w A && worldToAssignment n w B),
     countWorld (n := n) (E := E) (fun w => worldToAssignment n w A && !(worldToAssignment n w B))⟩

  /-- Boolean conjunction of a list of atoms in a world. -/
  def allTrue (as : List (Fin n)) (w : Fin (2 ^ n)) : Bool :=
    as.all (fun a => worldToAssignment n w a)

  /-- BinaryEvidence for a conditional with multiple antecedents.
      This is `P(B | A₁ ∧ ... ∧ A_k)` extracted from joint evidence. -/
  noncomputable def linkCondEvidence (E : JointEvidence n) (as : List (Fin n)) (B : Fin n) :
      BinaryEvidence :=
    ⟨countWorld (n := n) (E := E) (fun w => allTrue (n := n) as w && worldToAssignment n w B),
     countWorld (n := n) (E := E) (fun w => allTrue (n := n) as w && !(worldToAssignment n w B))⟩

/-! ### World-model interface instance -/

noncomputable instance instEvidenceType : EvidenceType (JointEvidence n) where

theorem propEvidence_add (E₁ E₂ : JointEvidence n) (A : Fin n) :
    propEvidence (n := n) (E := E₁ + E₂) A =
      propEvidence (n := n) (E := E₁) A + propEvidence (n := n) (E := E₂) A := by
  ext <;> simp [propEvidence, countWorld_add, BinaryEvidence.hplus_def]

  theorem linkEvidence_add (E₁ E₂ : JointEvidence n) (A B : Fin n) :
      linkEvidence (n := n) (E := E₁ + E₂) A B =
        linkEvidence (n := n) (E := E₁) A B + linkEvidence (n := n) (E := E₂) A B := by
    ext <;> simp [linkEvidence, countWorld_add, BinaryEvidence.hplus_def]

  theorem linkCondEvidence_add (E₁ E₂ : JointEvidence n) (as : List (Fin n)) (B : Fin n) :
      linkCondEvidence (n := n) (E := E₁ + E₂) as B =
        linkCondEvidence (n := n) (E := E₁) as B + linkCondEvidence (n := n) (E := E₂) as B := by
    ext <;> simp [linkCondEvidence, countWorld_add, BinaryEvidence.hplus_def]

  noncomputable instance instWorldModel : BinaryWorldModel (JointEvidence n) (AtomQuery (Fin n)) where
    evidence E
      | .prop A => JointEvidence.propEvidence (n := n) (E := E) A
      | .link A B => JointEvidence.linkEvidence (n := n) (E := E) A B
      | .linkCond as B => JointEvidence.linkCondEvidence (n := n) (E := E) as B
    evidence_add E₁ E₂ q := by
      cases q with
      | prop A =>
          simpa using propEvidence_add (n := n) (E₁ := E₁) (E₂ := E₂) A
      | link A B =>
          simpa using linkEvidence_add (n := n) (E₁ := E₁) (E₂ := E₂) A B
      | linkCond as B =>
          simpa using linkCondEvidence_add (n := n) (E₁ := E₁) (E₂ := E₂) as B
    evidence_zero q := by
      cases q with
      | prop A => simp only [propEvidence, countWorld, Pi.zero_apply, ite_self,
          Finset.sum_const_zero]; rfl
      | link A B => simp only [linkEvidence, countWorld, Pi.zero_apply, ite_self,
          Finset.sum_const_zero]; rfl
      | linkCond as B => simp only [linkCondEvidence, countWorld, Pi.zero_apply, ite_self,
          Finset.sum_const_zero]; rfl

/-! ### WTV/STV views (derived; not the core semantics) -/

/-- Proposition view as WTV, using the canonical BinaryEvidence→WTV map with prior κ. -/
noncomputable def propWTV (κ : ℝ≥0∞) (E : JointEvidence n) (A : Fin n) : Mettapedia.PLN.TruthValues.PLNWeightTV.WTV :=
  BinaryEvidence.toWTV κ (propEvidence (n := n) (E := E) A)

/-- Link view as WTV, using the canonical BinaryEvidence→WTV map with prior κ. -/
noncomputable def linkWTV (κ : ℝ≥0∞) (E : JointEvidence n) (A B : Fin n) : Mettapedia.PLN.TruthValues.PLNWeightTV.WTV :=
  BinaryEvidence.toWTV κ (linkEvidence (n := n) (E := E) A B)

end JointEvidence

end Mettapedia.PLN.Evidence.PLNJointEvidence
