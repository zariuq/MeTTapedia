module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedDeclaration
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedReadback
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# An ordinary declaration after mixed publications

The receiver may assign several generated names to different roles
of one published group. The statement and its body are compared
in this vocabulary. Only the current number of universe parameters
is needed. No declaration judgment is required as input.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image Policy)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert saying proved defined hidden assumed)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Expr LocalDecl Revision ConstInfo AxiomPolicy)
open Spec.Revision (Theory)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library Allows)
open MixedAnswers (Compared Aligned)
open SelectedSpine (TermAt Host)
open OpenContributions (Extension)
open IndependentWitnesses (Piece)
open ArticleEncoding (Vocabulary Emits)
open LevelTransport (publish)
open _root_.Lean (Name)

open CoreReadback (Book)

open ReadbackScope (Reads)
open Ordinary (HasType)

open MixedReadback (Correspondence)

namespace MixedFormation

noncomputable section

variable {N : Type} {U : Nat} {R : Book N U} {p : Policy} {α : AxiomPolicy}
    {ci : ConstInfo} {S : Files.Says N} {x A : Expr} {a b : Expression N U}

/-- Assumed lines use the open syntax and a policy accepting
arbitrary ordinary assumptions. Other declarations need neither. -/
structure PolicyFor (α : AxiomPolicy) (p : Policy) (ci : ConstInfo) : Prop where
  allowed : Spec.isQuotFamily ci.name = false
  assumption : ∀ n k A, ci = .axiomInfo n k A false → p = .open ∧ α.allowedAxioms = none

inductive Printed (P : Name → Prop) (env : Scope (Names N) (params U)) :
    ConstInfo → Files.Says N → Prop where
  | definition {n e y u v} : Reads U P env u e → Reads U P env v y →
      Printed P env (.defnInfo n U e y .safe) (publish (saying u (defined v)))
  | opaqueValue {n e y u v} : Reads U P env u e → Reads U P env v y →
      Printed P env (.opaqueInfo n U e y false) (publish (saying u (hidden v)))
  | proof {n e y u v} : Reads U P env u e → Reads U P env v y →
      Printed P env (.thmInfo n U e y) (publish (saying u (proved v)))
  | assumption {n e u} : Reads U P env u e →
      Printed P env (.axiomInfo n U e false) (publish (saying u assumed))

variable {D : ReadbackScope.Reader N U R.names} (book : Correspondence R D) (C : GuardedPremises.Interpretation (Names N))

include book

theorem state : R.Context R.root (context N U) [] D :=
  book.state (.start book.root) (by simp) trivial .initial

theorem input (read : Reads U R.names R.root a x) : D.term R.root a x :=
  D.accepts book.start book.distinct.left read

include C

theorem recover (input : HasType C R.old a b) :
    ReadbackTerms.Pair U R.names R.theory R.safety R.root [] a a b D :=
  book.recover (.start book.root) (by simp) trivial .initial ((Ordinary.from_iff C _).mpr input)

variable (safe : R.safety = .safe)
include safe

theorem term (body : Reads U R.names R.root b x) (ty : Reads U R.names R.root a A)
    (accepted : HasType C R.old b a) :
    Revision.Derives R.theory U .safe [] x x A := by
  rw [← safe]
  exact ReadbackTerms.interpret (state book).toState (recover book C accepted)
    (input book body) (input book body) (input book ty)

theorem formation (ty : Reads U R.names R.root a A)
    (accepted : ∃ l : Ordinary.Level N U, HasType C R.old a (Ordinary.sort l)) :
    ∃ u, Revision.Derives R.theory U .safe [] A A (.sort u) := by
  obtain ⟨_,typed⟩ := accepted
  obtain ⟨_,_,u,left,right,_,_,proof⟩ :=
    ReadbackTerms.domain (state book).toState (recover book C typed)
  obtain rfl := D.unique left (input book ty) book.distinct
  obtain rfl := D.unique right left book.distinct
  rw [← safe]
  exact ⟨u,proof⟩

theorem proposition (ty : Reads U R.names R.root a A)
    (accepted : HasType C R.old a UnseenValues.prop) :
    Revision.Derives R.theory U .safe [] A A (.sort .zero) := by
  rw [← safe]
  exact ReadbackTerms.interpret (state book).toState (recover book C accepted)
    (input book ty) (input book ty) (D.sort trivial (state book).scale.zero)

theorem single (raw : Printed R.names R.root ci S) (authority : PolicyFor α p ci)
    (yes : Allows C p R.old S) : Revision.Single α R.theory ci := by
  cases raw with
  | definition ty val =>
    obtain ⟨form,body⟩ := (Ordinary.definition_body C).mp ((TelescopePublication.allows C _).mp yes)
    obtain ⟨_,h⟩ := formation book C safe ty form
    exact .definition (by decide) (by nofun) ty.levels val.levels h (term book C safe val ty body)
  | opaqueValue ty val =>
    obtain ⟨form,body⟩ := (Ordinary.opaque_body C).mp ((TelescopePublication.allows C _).mp yes)
    obtain ⟨_,h⟩ := formation book C safe ty form
    exact .opaqueValue (by nofun) ty.levels val.levels h (term book C safe val ty body)
  | proof ty val =>
    obtain ⟨form,body⟩ := (Ordinary.proof_body C).mp ((TelescopePublication.allows C _).mp yes)
    exact .proof ty.levels val.levels (proposition book C safe ty form) rfl (term book C safe val ty body)
  | assumption ty =>
    obtain ⟨rfl,unrestricted⟩ := authority.assumption _ _ _ rfl
    have form := (Ordinary.open_formation C).mp ((TelescopePublication.allows C _).mp yes)
    obtain ⟨_,h⟩ := formation book C safe ty form
    refine .assumption ⟨authority.allowed,by nofun,?_⟩ ?_ ty.levels h
    · rw [unrestricted]; trivial
    · rw [unrestricted]; nofun

omit book C safe in
theorem accepts_forward (book : MixedReadback.Forward R)
    (C : GuardedPremises.Interpretation (Names N)) (safe : R.safety = .safe) (valid : R.theory.Valid)
    (raw : Printed R.names R.root ci S) (authority : PolicyFor α p ci)
    (accepted : Revision.Single α R.theory ci) : Allows C p R.old S := by
  have read {x A : Expr} (d : Revision.Derives R.theory U .safe [] x x A) :
      Compared R.old R.root (context N U) x x A := by
    rw [← safe] at d
    exact book.compared (.start book.root) .initial d
  cases raw with
  | definition ty val =>
    cases accepted with
    | definition _ _ _ _ form body =>
      exact (TelescopePublication.allows C _).mpr ((Ordinary.definition_body C).mpr
        ⟨⟨_,MixedDeclaration.formation C ty.word (read form)⟩,
          MixedDeclaration.value C ty.word val.word (read body)⟩)
  | opaqueValue ty val =>
    cases accepted with
    | opaqueValue _ _ _ form body =>
      exact (TelescopePublication.allows C _).mpr ((Ordinary.opaque_body C).mpr
        ⟨⟨_,MixedDeclaration.formation C ty.word (read form)⟩,
          MixedDeclaration.value C ty.word val.word (read body)⟩)
  | proof ty val =>
    cases accepted with
    | proof _ _ form low body =>
      have wf := ((form.forget (fun _ => valid.hidden)).closedLevels).2.2
      exact (TelescopePublication.allows C _).mpr ((Ordinary.proof_body C).mpr
        ⟨MixedDeclaration.proposition R.places C (congrFun book.entries.levels _) wf low
          (MixedDeclaration.formation C ty.word (read form)),
          MixedDeclaration.value C ty.word val.word (read body)⟩)
  | assumption ty =>
    cases accepted with
    | assumption _ _ _ form =>
      rw [(authority.assumption _ _ _ rfl).1]
      exact (TelescopePublication.allows C _).mpr ((Ordinary.open_formation C).mpr
        ⟨_,MixedDeclaration.formation C ty.word (read form)⟩)

theorem accepts (valid : R.theory.Valid)
    (raw : Printed R.names R.root ci S) (authority : PolicyFor α p ci)
    (accepted : Revision.Single α R.theory ci) : Allows C p R.old S :=
  accepts_forward book.forward C safe valid raw authority accepted

theorem allows (valid : R.theory.Valid) (raw : Printed R.names R.root ci S)
    (authority : PolicyFor α p ci) : Allows C p R.old S ↔ Revision.Single α R.theory ci :=
  ⟨single book C safe raw authority,accepts book C safe valid raw authority⟩

omit C in
theorem selected (F : Host N) (valid : R.theory.Valid) (raw : Printed R.names R.root ci S)
    (authority : PolicyFor α p ci) : Execution.Uses F p R.old S ↔ Revision.Single α R.theory ci := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  exact (ProgramSelection.admission_iff R.places I F book.ordered).trans (allows book I safe valid raw authority)

end
end MixedFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
