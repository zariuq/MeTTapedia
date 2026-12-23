module

public import Mettapedia.Logic.TierZero.Certification.Systems.MM0
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.ExecutedSoundness
public import Mettapedia.Languages.MM0.Formats.MMB.MachineControls
public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

/-!
# MM0's proof streams: its own checker is sound and complete

MM0's artifacts are binary proof files: for each theorem, a stream of proof commands. The tree's
reference semantics of checking them is the MMB proof machine (`Formats.MMB.checkAssertion`), which
follows the format description and the reference verifiers. It is MM0's own checker on MM0's own
certificates, so this is the de Bruijn question for MM0 at the level of its files.

* **Soundness** (`streamChecker_sound`): when the tables of a file agree with a kernel environment
  (`ExecutedSoundness.KernelDeclarations`), every stream the machine accepts for a theorem entry
  proves the decoded statement in the signature of MM0's own rules (`Systems.MM0.signature`), in
  the statement's context extended by the dummy variables the stream declares. So the machine
  refuses every stream of an unprovable statement (`streamChecker_refuses_of_unprovable`).
* **Exact authority** (`streamChecker_authority`): over tables that hold the declarations of an
  admitted theory, the machine accepts some stream for a theorem entry exactly if the entry is
  justified (`StreamCompleteness.Justified`): the machine loads its arguments, it declares a statement
  that the kernel admits, and the statement has a derivation, with dummy variables of allowed sorts.
  An entry that declares nothing satisfies `StreamClaim` too, so that claim is not the exact one.
* For whole files, the tree derives the agreement of the tables with a kernel environment from the
  acceptance of the file itself (`RuleModuleSoundness.kmVerify_strict_theorem_derives`, for the
  MeTTa-hosted checker refined onto this machine).
* **The Poincaré axis**: tier 0. A conversion is a sequence of commands checked one by one, and
  equality of expressions is identity of allocation; the machine does not search.

Controls, on the machine's own control tables (a provable sort, constants `p` and `q`, the axiom
`⊢ p`), which agree with the kernel environment they decode to (`Controls.controlDeclarations`): a
stream that reuses a saved `p` to close `p =?= p` is accepted, so `⊢ p` is provable
(`Controls.reusedRefl_claim`); the same stream with two separately built copies of `p` is refused,
as is a theorem whose unification stream lists the hypotheses first.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.MM0

open Mettapedia.Languages.MM0 Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.Kernel (TermSignature TheoremSignature Binder)
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)

/-- **MM0's own checker on its own proof streams**: the MMB proof machine checking a theorem
entry's proof commands. -/
def streamChecker (tables : Tables) : Checker ThmEntry (List ProofCmd) where
  check entry commands := checkAssertion tables entry commands false

/-- What an accepted stream certifies about a theorem entry: whenever the entry decodes to a
statement, the statement's conclusion is provable in the signature of MM0's rules from its
hypotheses, in the statement's context extended by some dummy variables. -/
def StreamClaim (termSignature : TermSignature) (definitions : Kernel.Definition.Signature)
    (theorems : TheoremSignature) (tables : Tables) (entry : ThmEntry) : Prop :=
  ∀ declaration, Statements.theoremDecl tables.terms entry = some declaration →
    ∃ dummies : List Nat,
      (signature ⟨termSignature, definitions, theorems,
        Statements.context entry.args ++ dummies.map Binder.bound,
        declaration.hypotheses⟩).Provable declaration.conclusion

/-- **MM0's proof streams are sound** for the signature of MM0's rules, given tables that agree
with the kernel environment. -/
theorem streamChecker_sound {termSignature : TermSignature}
    {definitions : Kernel.Definition.Signature} {theorems : TheoremSignature} {tables : Tables}
    (declarations :
      MeTTa.ExecutedSoundness.KernelDeclarations termSignature definitions theorems tables) :
    (streamChecker tables).Sound (StreamClaim termSignature definitions theorems tables) := by
  intro entry commands accepted declaration declared
  exact ⟨MeTTa.MMBStateScopeSoundness.dummySorts commands,
    (provable_iff _ _).mpr
      (MeTTa.ExecutedSoundness.checkAssertion_derives declarations entry declaration commands
        declared accepted)⟩

/-- So the machine refuses every stream of a statement that is not provable with any dummy
variables. -/
theorem streamChecker_refuses_of_unprovable {termSignature : TermSignature}
    {definitions : Kernel.Definition.Signature} {theorems : TheoremSignature} {tables : Tables}
    (declarations :
      MeTTa.ExecutedSoundness.KernelDeclarations termSignature definitions theorems tables)
    {entry : ThmEntry} (unprovable : ¬ StreamClaim termSignature definitions theorems tables entry)
    (commands : List ProofCmd) : (streamChecker tables).check entry commands = false := by
  cases accepted : (streamChecker tables).check entry commands
  · rfl
  · exact absurd (streamChecker_sound declarations entry commands accepted) unprovable

/-- **The machine has exact authority** over the tables of an admitted theory: it accepts some stream
for a theorem entry exactly if the entry is justified. -/
theorem streamChecker_authority {tables : Tables} (admitted : StreamCompleteness.Admitted tables) :
    (streamChecker tables).Authority (StreamCompleteness.Justified tables · false) where
  sound _ commands accepted := (StreamCompleteness.accepted_iff_justified admitted).mp ⟨commands, accepted⟩
  complete _ justified := (StreamCompleteness.accepted_iff_justified admitted).mpr justified

namespace Controls

/-- The kernel environment the control tables decode to: their two constants and their axiom
`⊢ p`, with no definitions. -/
def controlTerms : TermSignature := fun term =>
  (Formats.MMB.Controls.tables.terms[term]?).bind fun entry =>
    (Statements.termDecl Formats.MMB.Controls.tables.terms entry).map Prod.fst

def controlTheorems : TheoremSignature := fun index =>
  (Formats.MMB.Controls.tables.thms[index]?).bind
    (Statements.theoremDecl Formats.MMB.Controls.tables.terms)

def controlDefinitions : Kernel.Definition.Signature := fun _ => none

/-- The control tables agree with that environment. -/
theorem controlDeclarations :
    MeTTa.ExecutedSoundness.KernelDeclarations controlTerms controlDefinitions controlTheorems
      Formats.MMB.Controls.tables where
  terms term entry found := by
    match term, found with
    | 0, found | 1, found =>
      simp [Formats.MMB.Controls.tables] at found
      subst found
      exact ⟨_, none, rfl, by simp [controlTerms, Formats.MMB.Controls.tables, Statements.termDecl]⟩
    | _ + 2, found => simp [Formats.MMB.Controls.tables] at found
  definitions term entry commands found valued := by
    match term, found with
    | 0, found | 1, found =>
      simp [Formats.MMB.Controls.tables] at found
      subst found
      simp at valued
    | _ + 2, found => simp [Formats.MMB.Controls.tables] at found
  theorems index entry found := by
    match index, found with
    | 0, found =>
      simp [Formats.MMB.Controls.tables] at found
      subst found
      have decoded : Statements.theoremDecl Formats.MMB.Controls.tables.terms ⟨[], [.term 0]⟩ =
          some ⟨Statements.context [], [], .term 0⟩ := by
        simp [Statements.theoremDecl, Statements.decodeExpr, Statements.decodeExprs,
          Statements.decodeHyps, Statements.initial, Statements.arityOf,
          Formats.MMB.Controls.tables]
      refine ⟨_, decoded, ?_⟩
      simp only [controlTheorems]
      exact decoded
    | _ + 1, found => simp [Formats.MMB.Controls.tables] at found
  arities term declaration found := by
    match term, found with
    | 0, found | 1, found =>
      simp [controlTerms, Formats.MMB.Controls.tables, Statements.termDecl] at found
      subst found
      simp [Statements.arityOf, Formats.MMB.Controls.tables, Statements.context]
    | _ + 2, found => simp [controlTerms, Formats.MMB.Controls.tables] at found

/-- Accepted: the saved `p` is reused, so the obligation `p =?= p` is closed by `Refl`. -/
theorem reusedRefl_accepted :
    (streamChecker Formats.MMB.Controls.tables).check ⟨[], [.term 0]⟩
      [.termSave 0, .ref 0, .thm 0, .conv, .refl] = true :=
  Formats.MMB.Controls.reused_refl_checked

/-- So `⊢ p` is provable in the signature of MM0's rules over the control environment. -/
theorem reusedRefl_claim :
    StreamClaim controlTerms controlDefinitions controlTheorems Formats.MMB.Controls.tables
      ⟨[], [.term 0]⟩ :=
  streamChecker_sound controlDeclarations _ _ reusedRefl_accepted

/-- Refused: two separately built copies of `p` are different allocations, so `Refl` fails. -/
theorem copiedRefl_refused :
    (streamChecker Formats.MMB.Controls.tables).check ⟨[], [.term 0]⟩
      [.term 0, .term 0, .thm 0, .conv, .refl] = false :=
  Formats.MMB.Controls.copied_refl_rejected

/-- Refused: the theorem `p, q ⊢ p` whose unification stream lists the hypotheses first. -/
theorem hypothesesFirst_refused :
    (streamChecker Formats.MMB.Controls.tables).check Formats.MMB.Controls.hypothesesFirst
      Formats.MMB.Controls.useFirstHypothesis = false :=
  Formats.MMB.Controls.hypothesesFirst_rejected

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.MM0
