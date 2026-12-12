module

public import Mettapedia.Logic.TierZero.Certification.Signature
public import Mettapedia.GSLT.LanguageDef.KernelAuthority
public import Mettapedia.Languages.Megalodon.BorrowedProofCursor

/-!
# Megalodon on its own terms: proof terms rechecked by a tier-1 kernel

Megalodon is judged here against its own logic and its own proof objects.

* **Its logic.** A Megalodon judgment is a context (type depth, term variables, hypotheses) and a
  proposition. Its inference rules are those of its proof constructors: a hypothesis, a known
  theorem of the environment, application to a term or to a proof, abstraction over a term, a
  proof or a type, and type application (`BorrowedProofCursor.Rules`). The judgment signature of
  that relation presents the logic (`signature`), and its provability is the existence of a proof
  term in Megalodon's own typing relation `ProofJudgment.Proves` (`provable_iff`).
* **Its certificates and checker.** Megalodon's own proof objects are proof terms `Pf`, and its
  own checker is `checkProof`: it normalizes the claimed proposition, infers the proposition the
  proof term proves, and compares. The checker has exact authority for the claim "the normal
  form of the proposition exists and is provable" (`checker_authority`). This is the de Bruijn
  criterion relative to the rules above.
* **The Poincaré axis.** Megalodon is tier 1. Conversion is not recorded in a proof term: the
  rules carry side conditions computed by the kernel's own fuel-bounded normalizer (beta, eta,
  type-level beta and eta, and unfolding of definitions), and the same proof term proves a claim
  at one fuel and not at a smaller one (`Controls.redex_refused_at_zero_fuel`,
  `Controls.redex_accepted`). The rule relation is therefore independent of the checker's
  recursion over proof terms but not of its normalizer; the checker's semantics independent of
  both is Henkin soundness, proved in the tree for the monomorphic fragment
  (`HenkinTermInterpretation.NativeProof.checkProof_sound`). Explicit conversion evidence, a tier-0 certificate of
  each conversion, is proved exact for plain typed terms over acyclic definitions
  (`ConversionEvidence.convLazy_iff_tier0_proof_plain`).

Controls: in the environment with no declarations, the polymorphic identity `∀ p, p → p` has a
proof term the checker accepts, so its normal form is provable; the same proof term is refused
for `∀ p, p`; and the beta redex `(λ q. q) (∀ p, p → p)` is refused at fuel zero and accepted at
fuel two (`Controls.identity_provable`, `Controls.falseGoal_refused`,
`Controls.redex_refused_at_zero_fuel`, `Controls.redex_accepted`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.Megalodon

open Mettapedia.TypeTheory
open Mettapedia.Languages.Megalodon MathdataKernel ProofJudgment
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)

/-- **Megalodon's logic at an environment and fuel**, presented by the rules of its proof
constructors. -/
abbrev signature (environment : Environment) (fuel : Nat) : JudgmentDerivation.Signature.{0} :=
  (ofRules (BorrowedProofCursor.Rules environment fuel)).signature

/-- **Presentation adequacy**: provability in the signature is the existence of a proof term in
Megalodon's typing relation. -/
theorem provable_iff (environment : Environment) (fuel : Nat)
    (judgment : BorrowedProofCursor.Judgment) :
    (signature environment fuel).Provable judgment ↔
      ∃ proof, ProofJudgment.Proves environment fuel judgment.context proof judgment.proposition :=
  (derives_iff _ judgment).symm.trans
    ((BorrowedProofCursor.derives_iff_original environment fuel judgment).trans
      (exists_congr fun proof =>
        infer_iff environment fuel judgment.context proof judgment.proposition))

/-- What Megalodon's checker certifies about a judgment: the claimed proposition has a normal form,
and the normal form is provable. -/
def Claimed (environment : Environment) (fuel : Nat) (judgment : BorrowedProofCursor.Judgment) :
    Prop :=
  ∃ normal, normalize environment fuel judgment.proposition = some normal ∧
    (signature environment fuel).Provable ⟨judgment.context, normal⟩

/-- Megalodon's own checker on its own proof terms. -/
def checker (environment : Environment) (fuel : Nat) : Checker BorrowedProofCursor.Judgment Pf where
  check judgment proof :=
    checkProof environment fuel judgment.context.typeDepth judgment.context.terms
      judgment.context.hypotheses proof judgment.proposition

/-- **Megalodon meets the de Bruijn criterion relative to its rules**: its checker has exact
authority for `Claimed`. -/
theorem checker_authority (environment : Environment) (fuel : Nat) :
    (checker environment fuel).Authority (Claimed environment fuel) where
  sound judgment proof accepted := by
    obtain ⟨normal, normalized, proves⟩ :=
      (check_iff environment fuel judgment.context proof judgment.proposition).mp accepted
    exact ⟨normal, normalized,
      (provable_iff environment fuel ⟨judgment.context, normal⟩).mpr ⟨proof, proves⟩⟩
  complete judgment claimed := by
    obtain ⟨normal, normalized, provable⟩ := claimed
    obtain ⟨proof, proves⟩ := (provable_iff environment fuel ⟨judgment.context, normal⟩).mp provable
    exact ⟨proof,
      (check_iff environment fuel judgment.context proof judgment.proposition).mpr
        ⟨normal, normalized, proves⟩⟩

namespace Controls

/-- In the environment with no declarations, normalization is beta and eta normalization alone:
nothing unfolds. -/
theorem normalize_empty (fuel : Nat) (term : Tm) :
    normalize ({} : Environment) fuel term = Tm.normalize fuel term := by
  simp [MathdataKernel.normalize, deltaNormalize_of_primitive ({} : Environment) (by
    intro name declaration lookup
    simp [Environment.lookupTerm?, lookupTermList?] at lookup)]

/-- The empty context. -/
def emptyContext : Context := ⟨0, [], []⟩

/-- `∀ p, p → p`. -/
def identityProposition : Tm := .all .prop (.imp (.db 0) (.db 0))

/-- `∀ p, p`. -/
def falseProposition : Tm := .all .prop (.db 0)

/-- `(λ q. q) (∀ p, p → p)`, a beta redex whose normal form is `∀ p, p → p`. -/
def identityRedex : Tm := .app (.lam .prop (.db 0)) identityProposition

/-- `λ p. λ (h : p). h`. -/
def identityProof : Pf := .termLam .prop (.proofLam (.db 0) (.hyp 0))

theorem identity_accepted :
    (checker {} 2).check ⟨emptyContext, identityProposition⟩ identityProof = true := by
  simp [checker, checkProof, checkNormalizedProof, normalize_empty, emptyContext,
    identityProposition, identityProof, inferProof, inferTerm, Tp.plainWellFormed, Tm.normalize,
    Tm.normalizeOne]

/-- An accepted proof term: the normal form of `∀ p, p → p` is provable. -/
theorem identity_provable : Claimed {} 2 ⟨emptyContext, identityProposition⟩ :=
  (checker_authority {} 2).sound _ _ identity_accepted

/-- The same proof term claimed for `∀ p, p` is refused. -/
theorem falseGoal_refused :
    (checker {} 2).check ⟨emptyContext, falseProposition⟩ identityProof = false := by
  simp [checker, checkProof, checkNormalizedProof, normalize_empty, emptyContext,
    falseProposition, identityProof, inferProof, inferTerm, Tp.plainWellFormed, Tm.normalize,
    Tm.normalizeOne]

/-- Tier 1: with no fuel the checker cannot contract the redex in the claim, so it refuses every
proof term of it. -/
theorem redex_refused_at_zero_fuel (proof : Pf) :
    (checker {} 0).check ⟨emptyContext, identityRedex⟩ proof = false := by
  simp [checker, checkProof, normalize_empty, identityRedex, identityProposition, Tm.normalize,
    Tm.normalizeOne]

/-- With fuel the checker computes the beta step, which the proof term does not record. -/
theorem redex_accepted :
    (checker {} 2).check ⟨emptyContext, identityRedex⟩ identityProof = true := by
  simp [checker, checkProof, checkNormalizedProof, normalize_empty, emptyContext, identityRedex,
    identityProposition, identityProof, inferProof, inferTerm, Tp.plainWellFormed, Tm.normalize,
    Tm.normalizeOne, Tm.instantiate, Tm.instantiateAt, Tm.shift]

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.Megalodon
