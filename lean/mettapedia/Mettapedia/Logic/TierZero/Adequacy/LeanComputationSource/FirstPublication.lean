module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyAdmission
public import Mettapedia.Languages.Lean.Spec.FeatureShape
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Publishing the first inductive group in an article

The ordinary prefix fixes the checking environment. Formation supplies the actual field sorts, including the sharper bounds of the requested elimination mode. Structural checks operate on the input records.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace FirstPublication

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open OriginalArticle (Steps)
open DeclarationOrder (after)
open Articles (Policy)
open ArticleEncoding (Vocabulary Faithful)
open ConstructorArticle (Input Limits)
open FamilyAdmission (Records Formed)
open HeaderScope (owners)
open FormationSpine (Header enter)
open Files (Names)
open Ordinary (params)
open DeclaredFeatures (recTy)
open LeanDeclarations.Revised (Admits Builds Library)
open _root_.Lean (Name)
open Spec (Revision AxiomPolicy InductDecl Features ConstInfo)
open Spec.Revision (History addFamily)
open Spec.Revision.Layout (Request)
open Spec.FieldUniverses (Assignment group)
open Spec.FamilyRecords (annotateRequest)
open Spec.ConstructorFormation (Pattern Unindexed)
open Spec.FamilyDomains (InhabitedSort)

variable {r : Request} {t : Revision.Theory} {α : AxiomPolicy} {lib : Library}
    {flags : List Features} {a : Features} {pick : Assignment} {d : InductDecl}
    {N : Type} {M : Places N} {external : Name → N} {refer : N → Name}
    {env : Vocabulary N} {Δ : List (Ty H Empty)}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {constants : List ConstInfo} {first : N} {p : Policy}
    {h : Header (Names N) (params r.d.uvars) Δ} {members : List (InductiveFiles.Family (Names N) Δ)}
    {l : T (Names N) (params r.d.uvars) level} {recursion : T (Names N) (params r.d.uvars) recTy}

abbrev mode (N : Type) (U : Nat) (a : Features) :
    T (Names N) (params U) EquationPermission.elimination :=
  EquationPermission.policy .v438 a

theorem permissions
    (ordinary : d.norig = d.ntypes)
    (checks : Spec.FeatureShape.Header d a d.types (a::flags))
    (bounds : Limits d (mode N d.uvars a) pick)
    (reconstructed : FamilyAdmission.Formed t (group pick d)) :
    Features.Declared (group pick d) (a::flags) := by
  refine Spec.FeatureShape.sufficient ordinary (reconstructed (Revision.Available t .safe)).1 checks ?_
  intro c mem
  obtain ⟨len,upper⟩ := bounds c mem
  exact ⟨len,fun small => upper (ConstructorSorts.restricted_policy small)⟩

/-- The extra synthesis calls for indices are unnecessary for a block
whose type formers all have empty index telescopes. -/
def Evidence [DecidableEq N] (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (env : Vocabulary N) (p : Policy) (start : Steps N p) (d : InductDecl)
    (h : Header (Names N) (params d.uvars) Δ) :=
  Unindexed d ∨ FamilySynthesis.Checked M F (after [] start) d
    (HeaderScope.push h (env d.uvars)) (owners h) (enter h (Ordinary.context N d.uvars))

theorem reconstruct [DecidableEq N] {start rest : Steps N p}
    {e : T (Names N) (params r.d.uvars) EquationPermission.elimination}
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (input : Input env external refer r.d h members)
    (direct : ∀ q ∈ r.d.ctors, Pattern r.d q.2)
    (seed : 1 < r.d.norig →
      InhabitedSort (t.append constants) .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (fresh : ∀ ci ∈ Spec.Block.typeInfos r.d false, (t.append constants).env.lookup ci.name = none)
    (distinct : ((Spec.Block.typeInfos r.d false).map ConstInfo.name).Nodup)
    (run : Execution.Checks F p []
      (start ++ .publish first (HeaderArticle.block l e recursion h members) :: rest))
    (evidence : Evidence M F env p start r.d h) :
    Spec.OrdinaryHistory.Sequence α t constants ∧
    ∃ choice : Assignment, Input env external refer (group choice r.d) h members ∧
      Limits r.d e choice ∧
      ∀ prior, Revision.Layout.Formation t.revision (Revision.familyJ (t.append constants) .safe) prior
        (Revision.familyJ (Spec.FamilyAssignment.headers (t.append constants) (group choice r.d)) .safe)
        (group choice r.d) ∧ Spec.Block.LaidOut prior (group choice r.d) := by
  rcases evidence with known | synth
  · obtain ⟨seq,choice,⟨read,limit⟩,_,_,found⟩ :=
      FamilyEncoding.first_block ready aligned unique free compatible permitted original
        input direct known seed fresh distinct run
    refine ⟨seq,choice,read,limit,?_⟩
    rw [Spec.FamilyReconstruction.same]
    exact found
  · obtain ⟨seq,choice,⟨read,limit⟩,_,_,found⟩ :=
      FamilySynthesis.article ready aligned unique free compatible permitted original
        input direct seed fresh distinct run synth
    refine ⟨seq,choice,read,limit,?_⟩
    rw [Spec.FamilyReconstruction.same]
    exact found

/-- The following comparison keeps the exact library as well as the
reference theory. The declaration reader uses the reconstructed internal
block, while the result uses the original exported records. -/
theorem article [DecidableEq N] {start rest : Steps N p} (initial : Builds α t lib)
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (input : Input env external refer r.d h members)
    (direct : ∀ q ∈ r.d.ctors, Pattern r.d q.2)
    (seed : 1 < r.d.norig →
      InhabitedSort (t.append constants) .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (raw : Records (t.append constants) r a flags)
    (checks : Spec.FeatureShape.Header r.d a r.d.types (a::flags))
    (run : Execution.Checks F p []
      (start ++ .publish first (HeaderArticle.block l (mode N r.d.uvars a) recursion h members) :: rest))
    (evidence : Evidence M F env p start r.d h) :
    let prior := t.append constants
    let existing := ArticleReplay.install lib constants
    Spec.OrdinaryHistory.Sequence α t constants ∧
    (∃ pick : Assignment, Input env external refer (group pick r.d) h members ∧
      Admits α prior (.family (annotateRequest pick r))) ∧
    Builds α (addFamily prior r) (existing.publish prior (.family r)) ∧
    History α (addFamily prior r) := by
  obtain ⟨seq,choice,read,limit,formed⟩ :=
    reconstruct (r := r) ready aligned unique free compatible permitted original input direct seed
      raw.public_fresh raw.public_distinct run evidence
  rw [initial.exact_library.1.valid.revision] at formed
  have previous := ArticleReplay.generated seq initial
  have declared := permissions input.publicOnly checks limit formed
  have inputs := FamilyAdmission.basis (α := α) raw input.publicOnly declared formed
  have admitted := (FamilyAdmission.admissible previous.exact_library.1.valid).mpr inputs
  have installed := FamilyAdmission.extend previous inputs
  exact ⟨seq,⟨choice,read,admitted⟩,installed,installed.exact_library.1⟩

end FirstPublication
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
