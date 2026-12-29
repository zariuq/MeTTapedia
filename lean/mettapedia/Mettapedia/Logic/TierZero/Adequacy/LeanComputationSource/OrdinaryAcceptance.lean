module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryPrefix
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedFormation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Acceptance of a printed ordinary declaration

The syntax determines the type, value, universe parameters and name.
Formation can have an arbitrary universe witness on the source side.
Recover it by interpreting the comparison, then read the submitted
term at the particular type that was printed.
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

open FamilyControls (Directory environment)
open OrdinaryAgreement (Distinct Exact)
open ReadbackOrdinary (Link)
open CoreReadback (Book)
open Spec (Env)

open ArticleEncoding (Written)
open OrdinaryPrefix (active Prefix printed book)
open ReadbackScope (Reads)
open MixedFormation (PolicyFor Printed)

namespace OrdinaryAcceptance

noncomputable section

variable {N : Type} {M : Places N} {U : Nat} {old : Library N} {d : Directory N}
    {refer : N → Name} {t : Theory} {ci : ConstInfo} {S : Files.Says N}
    {p : Policy} {α : AxiomPolicy} {x A : Expr} {a b : Expression N U}

abbrev At (M : Places N) (d : Directory N) (refer : N → Name) :=
  Written (environment M d) d.names refer

theorem read (written : At M d refer U x a) :
    Reads U (active d refer) (environment M d U) a x :=
  ⟨written.levels,written.names,written.word⟩

theorem proposal
    (line : printed M d refer ci S) :
    Printed (active d refer) (environment M d ci.uvars) ci S := by
  cases line with
  | definition ty val => exact .definition (OrdinaryAcceptance.read ty) (OrdinaryAcceptance.read val)
  | opaqueValue ty val => exact .opaqueValue (OrdinaryAcceptance.read ty) (OrdinaryAcceptance.read val)
  | proof ty val => exact .proof (OrdinaryAcceptance.read ty) (OrdinaryAcceptance.read val)
  | assumption ty => exact .assumption (OrdinaryAcceptance.read ty)

theorem allows (C : GuardedPremises.Interpretation (Names N))
    (previous : Prefix M d refer old t) (labels : Distinct d (active d refer))
    (valid : t.Valid) (syntaxOf : printed M d refer ci S) (authority : PolicyFor α p ci) :
    Allows C p old S ↔ Revision.Single α t ci :=
  MixedFormation.allows (.ordinary (previous.exactBook labels ci.uvars)) C rfl valid
    (proposal syntaxOf) authority

theorem selected (previous : Prefix M d refer old t) (labels : Distinct d (active d refer))
    (F : Host N) (valid : t.Valid) (syntaxOf : printed M d refer ci S)
    (authority : PolicyFor α p ci) :
    Execution.Uses F p old S ↔ Revision.Single α t ci :=
  MixedFormation.selected (.ordinary (previous.exactBook labels ci.uvars)) rfl F valid
    (proposal syntaxOf) authority

end
end OrdinaryAcceptance
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
