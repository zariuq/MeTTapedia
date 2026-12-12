module

public import Mettapedia.Logic.TierZero.Certification.Signature
public import Mettapedia.GSLT.LanguageDef.KernelAuthority
public import Mettapedia.Languages.MM0.Kernel.BorrowedProofCursor
public import Mettapedia.Languages.MM0.Kernel.ProofControls

/-!
# MM0 on its own terms: its proofs are certificates that its checker rechecks

MM0 is judged here against its own logic and its own proof objects, not through another
system's checker.

* **Its logic.** At a proof scope (a term signature, definitions, a table of axioms and
  theorems, a variable context and local hypotheses), MM0's derivability is the inductive
  relation `Kernel.Derives`, defined without reference to any checker: a local hypothesis; an
  axiom or theorem applied under an admissible simultaneous substitution, its instantiated
  hypotheses as premises in order; and conversion along a definitional equality. These three
  rules are the rule relation `BorrowedProofCursor.Rules`, and the judgment signature of that
  relation presents MM0's logic (`signature`, `provable_iff`).
* **Its certificates and checker.** MM0's own proof objects are `ProofWitness` trees (hypothesis
  references, theorem applications with their substitution images, conversion witnesses), and
  its own checker is `ProofWitness.check`. The checker has exact authority for the provability of
  the signature (`checker_authority`): every accepted witness proves its claim, whoever wrote it,
  and every provable claim has an accepted witness. This is the de Bruijn criterion at the level
  of single proofs.
* **The Poincaré axis.** MM0 is tier 0. Conversion is certificate data (`ConvWitness`:
  reflexivity, symmetry, transitivity, congruence, and one definitional unfolding with the
  images of its dummy variables); the checker computes the result of each node (a substitution,
  one unfolding) and compares, and never searches for a proof or a conversion.

At the level of whole files, a theory admits each theorem against the table that precedes it
(`TheoryAdmission.Step.theorem_justified`), and acceptance of a proof file against a
specification is a run of such steps (`SpecificationAdmission.verify_eq_some_iff`).

Controls: on the modus ponens scope of the kernel's own controls the checker accepts a proof of
`.var 1`, which is therefore provable, and refuses the same witness for `.var 0`
(`Controls.modusPonens_provable`, `Controls.wrongConclusion_refused`). In the empty scope nothing
is provable (`Controls.empty_unprovable`), so the checker refuses every witness of every claim
(`Controls.empty_refuses`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.MM0

open Mettapedia.TypeTheory
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)

/-- **MM0's logic at a scope**, presented by its own three rules. -/
abbrev signature (scope : BorrowedProofCursor.Scope) : JudgmentDerivation.Signature.{0} :=
  (ofRules (BorrowedProofCursor.Rules scope)).signature

/-- **Presentation adequacy**: provability in the signature of MM0's rules is MM0's
derivability. -/
theorem provable_iff (scope : BorrowedProofCursor.Scope) (expression : Preterm) :
    (signature scope).Provable expression ↔
      Mettapedia.Languages.MM0.Kernel.Derives scope.signature scope.definitions scope.theorems
        scope.context scope.hypotheses expression :=
  (derives_iff _ expression).symm.trans (BorrowedProofCursor.derives_iff_original scope expression)

/-- MM0's own checker on its own proof witnesses: the claim is the expression to prove. -/
def checker (scope : BorrowedProofCursor.Scope) : Checker Preterm ProofWitness where
  check expression witness :=
    ProofWitness.check scope.signature scope.definitions scope.theorems scope.context
      scope.hypotheses witness expression

/-- **MM0 meets the de Bruijn criterion for single proofs**: its checker has exact authority for
the provability of the signature of its own rules. -/
theorem checker_authority (scope : BorrowedProofCursor.Scope) :
    (checker scope).Authority (signature scope).Provable where
  sound expression _ accepted :=
    (provable_iff scope expression).mpr (ProofWitness.check_sound accepted)
  complete expression provable :=
    (Mettapedia.Languages.MM0.Kernel.derives_iff_checked _ _ _ _ _ expression).mp
      ((provable_iff scope expression).mp provable)

namespace Controls

/-- The scope of the kernel's own proof controls: the modus ponens theorem and the hypotheses
`p` and `p → q`. -/
def modusPonensScope : BorrowedProofCursor.Scope :=
  ⟨ProofControls.signature, ProofControls.definitions, ProofControls.theorems,
    ProofControls.context, ProofControls.hypotheses⟩

/-- An accepted witness: modus ponens proves `.var 1`, so it is provable in MM0's signature. -/
theorem modusPonens_provable : (signature modusPonensScope).Provable (.var 1) :=
  (checker_authority modusPonensScope).sound _ ProofControls.mp ProofControls.modus_ponens_accepts

/-- The same witness claimed for `.var 0` is refused. -/
theorem wrongConclusion_refused : (checker modusPonensScope).check (.var 0) ProofControls.mp = false :=
  ProofControls.modus_ponens_wrong_conclusion_rejected

/-- The scope with no terms, definitions, theorems, variables or hypotheses. -/
def emptyScope : BorrowedProofCursor.Scope := ⟨fun _ => none, fun _ => none, fun _ => none, [], []⟩

/-- In the empty scope no expression is provable: no rule has a premise-free instance. -/
theorem empty_unprovable (expression : Preterm) : ¬ (signature emptyScope).Provable expression := by
  intro provable
  refine Mettapedia.Logic.Derives.least (fun _ => False) ?_ ((derives_iff _ expression).mpr provable)
  intro premises conclusion rule earlier
  cases rule with
  | hypothesis found => simp [emptyScope] at found
  | theoremApp known _ => simp [emptyScope] at known
  | conversion _ => exact earlier _ List.mem_cons_self

/-- So the checker refuses every witness of every claim in the empty scope, whoever wrote it. -/
theorem empty_refuses (expression : Preterm) (witness : ProofWitness) :
    (checker emptyScope).check expression witness = false := by
  cases accepted : (checker emptyScope).check expression witness
  · rfl
  · exact absurd ((checker_authority emptyScope).sound expression witness accepted)
      (empty_unprovable expression)

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.MM0
