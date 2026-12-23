module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Agreement
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0Streams

/-!
# Checked proofs prove what the page derives

`Provable` is the relation of the agreement theorem. It is the derivability of MM0's kernel
(`Kernel.Derives`), with dummy variables of allowed sorts, closed under the renaming of bound variables. Here
it is connected with the two ways in which the library checks a proof of MM0.

* `provable_of_signature`: a proof in the signature of MM0's rules (`Systems.MM0.signature`), in the context
  of the theorem with dummy variables of allowed sorts.
* `provable_of_admitted`: a theorem that a specification file admits with its proof (`Theory.Step`).
* `provable_of_stream`: a theorem whose stream of proof commands the reference machine accepts
  (`Formats.MMB.checkAssertion`). Its soundness for the signature is `Systems.MM0.streamChecker_sound`; what is
  added here is that the machine accepts dummy variables only of allowed sorts.

With `derives_of_provable`, the page derives what such a proof proves (`derives_of_stream`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.Formats.MMB (Tables ProofCmd ThmEntry checkAssertion)
open Mettapedia.Languages.MM0.MeTTa.MMBStateScopeSoundness (dummySorts step_dummy_shape)
open Mettapedia.Languages.MM0.MeTTa.ExecutedSoundness (KernelDeclarations checkAssertion_derives checkAssertion_theorem_witnesses)
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal)
open Mettapedia.Logic.TierZero.Certification.Systems
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation (EqualityLaw DerivesWith)

variable {T : Kernel.Theory} {ctx : Context} {hyps : List Preterm} {e : Preterm}

/-- A proof in the signature of MM0's rules, with dummy variables of allowed sorts. -/
theorem provable_of_signature {dummies : List Nat} (allowed : ∀ s ∈ dummies, DummyAllowedVal T s)
    (h : (MM0.signature ⟨T.termSignature, T.definitionSignature, T.theoremSignature,
      ctx ++ dummies.map Binder.bound, hyps⟩).Provable e) : Provable T ctx hyps e :=
  ⟨dummies, allowed, .of_derives ((MM0.provable_iff _ _).mp h)⟩

/-- A theorem that MM0 admits with its proof. -/
theorem provable_of_admitted {after : Kernel.Theory} {index : Nat} {declaration : TheoremDecl} {dummies : List Nat}
    {proof : ProofWitness} (step : Theory.Step T (.theoremDecl index declaration dummies proof) after) :
    Provable T declaration.arguments declaration.hypotheses declaration.conclusion := by
  refine ⟨dummies, ?_, .of_derives step.theorem_justified⟩
  cases step with
  | intro authorized => cases authorized with
    | theoremDecl _ _ allowed _ => exact allowed

/-- The machine accepts dummy variables only of sorts that are neither strict nor free. -/
theorem dummies_allowed (tables : Tables) : ∀ (commands : List ProofCmd) (before after : Mettapedia.Languages.MM0.Formats.MMB.State),
    Mettapedia.Languages.MM0.Formats.MMB.run tables .assertion before commands = some after → ∀ s ∈ dummySorts commands,
      ∃ info, tables.sorts[s]? = some info ∧ info.strict = false ∧ info.free = false
  | [], _, _, _, _, member => by simp [dummySorts] at member
  | command :: commands, before, after, executed, s, member => by
    obtain ⟨middle, one, rest⟩ := Option.bind_eq_some_iff.mp executed
    have : s ∈ dummySorts [command] ++ dummySorts commands := by
      rw [← Mettapedia.Languages.MM0.MeTTa.MMBStateScopeSoundness.dummySorts_append]
      exact member
    rcases List.mem_append.mp this with first | later
    · cases command with
      | dummy sort =>
        obtain rfl : s = sort := by simpa [dummySorts] using first
        obtain ⟨info, found, strict, free, _⟩ := step_dummy_shape tables .assertion before middle s one
        exact ⟨info, found, strict, free⟩
      | _ => simp [dummySorts] at first
    · exact dummies_allowed tables commands middle after rest s later

/-- **A theorem whose stream of proof commands the reference machine accepts.** The tables of the file agree
with the table `T`. -/
theorem provable_of_stream {tables : Tables}
    (declarations : KernelDeclarations T.termSignature T.definitionSignature T.theoremSignature tables)
    (sorts : ∀ s info, tables.sorts[s]? = some info → T.sortSignature s = some info)
    {entry : ThmEntry} {declaration : TheoremDecl} {commands : List ProofCmd}
    (declared : Mettapedia.Languages.MM0.Formats.MMB.Statements.theoremDecl tables.terms entry = some declaration)
    (accepted : checkAssertion tables entry commands false = true) :
    Provable T declaration.arguments declaration.hypotheses declaration.conclusion := by
  have arguments : declaration.arguments = Mettapedia.Languages.MM0.Formats.MMB.Statements.context entry.args := by
    simp only [Mettapedia.Languages.MM0.Formats.MMB.Statements.theoremDecl, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at declared
    obtain ⟨⟨_, state, _⟩, _, declared⟩ := declared
    split at declared
    · exact nomatch declared
    · obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp declared
      exact (congrArg TheoremDecl.arguments (Option.some.inj same)).symm
  obtain ⟨loaded, after, _, _, _, executed, _, _⟩ := checkAssertion_theorem_witnesses entry commands accepted
  refine ⟨dummySorts commands, fun s member => ?_, .of_derives ?_⟩
  · obtain ⟨info, found, strict, free⟩ := dummies_allowed tables commands loaded after executed s member
    exact ⟨info, sorts s info found, strict, free⟩
  · rw [arguments]
    exact checkAssertion_derives declarations entry declaration commands declared accepted

/-- **The page derives every theorem whose stream of proof commands is accepted**, if its hypotheses have no
free variables. -/
theorem derives_of_stream {H : Sorts} {V : Type} [DecidableEq V] {cs : List (Scheme H Constructor)}
    (L : Layout T.termSignature cs V) (P : Specification T.termSignature) (admitted : Admitted T) (states : P.States T)
    {tables : Tables} (declarations : KernelDeclarations T.termSignature T.definitionSignature T.theoremSignature tables)
    (sorts : ∀ s info, tables.sorts[s]? = some info → T.sortSignature s = some info)
    {entry : ThmEntry} {declaration : TheoremDecl} {commands : List ProofCmd}
    (declared : Mettapedia.Languages.MM0.Formats.MMB.Statements.theoremDecl tables.terms entry = some declaration)
    (accepted : checkAssertion tables entry commands false = true)
    (wellFormed : Context.WellFormed T.sortSignature declaration.arguments)
    {t : Statement T.termSignature declaration.arguments}
    (said : t.States T.definitions declaration.hypotheses declaration.conclusion)
    (closed : ∀ h ∈ declaration.hypotheses, FreeVars T.termSignature declaration.arguments h ∅)
    {C : GuardedPremises.Interpretation (contextNames L declaration.arguments)} :
    DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L declaration.arguments) C
      (EqualityLaw ⊔ P.Added L _) (t.sequent L) :=
  derives_of_provable L P admitted states (inside_of_wellFormed wellFormed) said closed
    (provable_of_stream declarations sorts declared accepted)

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
