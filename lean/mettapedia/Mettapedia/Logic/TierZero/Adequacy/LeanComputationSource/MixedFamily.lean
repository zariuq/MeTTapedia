module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedDeclaration
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorDeployment
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Inductive families at a mixed prefix

The first phase uses the old library. The second may additionally use
the fresh type formers but no constructor or recursor from the group.
Checking the individual questions at these two phases suffices to
derive admission of the supplied records and their generated laws.
The authored declaration uses the same displayed block and features.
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
open UnseenValues (expr level head sameLevel sortAt zeroAt convert saying primitive)
open FieldIndices (Scope)
open Elimination (block)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Expr LocalDecl Revision ConstInfo AxiomPolicy InductDecl InductiveType Features)
open Spec.Revision (Theory Available familyJ)
open Spec.Revision.Layout (Request Formation)
open Spec.Block (typeInfos LaidOut)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library Allows)
open MixedAnswers (Compared Aligned Observation)
open SelectedSpine (TermAt Host)
open OpenContributions (Extension)
open IndependentWitnesses (Piece)
open ArticleEncoding (Vocabulary)
open LevelTransport (publish)
open _root_.Lean (Name)

namespace MixedFamily

noncomputable section

variable {N : Type} {M : Places N} {U : Nat} {old : Library N}
    {env : Scope (Names N) (params U)}
    {t : Theory} {α : AxiomPolicy} {p : Policy} {x y A : Expr}
    {Γ : List Expr} {D : Vocabulary N} {r : Request}

/-- Each term comparison is assembled at the indicated local
telescope. No extension of the global library occurs here. -/
def Questions (M : Places N) (old : Library N) (t : Theory) (D : Vocabulary N) : Spec.Block.Judgment :=
  fun U Γ x y A =>
    ∃ (Ω : List (Ty H Empty)) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω),
      Extension (D U) env hs (Γ.map LocalDecl.cdecl) ∧
      Piece M old t U .safe env hs (Γ.map LocalDecl.cdecl) x y A

theorem Questions.typed (h : Questions M old t D U Γ x y A) : familyJ t .safe U Γ x y A := by
  obtain ⟨_,_,_,path,proof⟩ := h
  exact (proof.assemble (OpenContributions.aligned path)).2

theorem Questions.selected (h : Questions M old t D U Γ x y A) :
    ∃ (Ω : List (Ty H Empty)) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω),
      Extension (D U) env hs (Γ.map LocalDecl.cdecl) ∧
      MixedAnswers.Spelled env x y A (fun l r a => ∀ F : Host N,
        ContextualAnswer.Selected F (Issued old) ⟨Ω,hs,convert l r a⟩) := by
  obtain ⟨_,_,_,path,proof⟩ := h
  obtain ⟨_,_,_,l,r,w,q⟩ := (proof.assemble (OpenContributions.aligned path)).1
  exact ⟨_,_,_,path,_,_,_,l,r,w,fun F => ContextualAnswer.run M F q⟩

/-- Temporary names denote precisely the supplied public type records.
Their statements use the original vocabulary. -/
def Header (M : Places N) (before during : Vocabulary N) (U : Nat)
    (ci : ConstInfo) (entry : N × Files.Says N) :=
  ci.uvars = U ∧
  (∃ a, (before U).write ci.type = some a ∧ entry.2 = publish (saying a primitive)) ∧
  ∀ ls, (during U).constantAt ci.name ls = HeadLevels.spine (LevelFacts.read M U) entry.1 ls

/-- Data of the two phases. All comparisons in the formation judgment
are questions on independently chosen portions of a source library. -/
structure Input (M : Places N) (old : Library N) (t : Theory) (r : Request) where
  before : Vocabulary N
  during : Vocabulary N
  temporary : Library N
  temporaryNames : ((temporary ++ old).map Prod.fst).Nodup
  temporaryTypes : List.Forall₂ (Header M before during r.d.uvars) (typeInfos r.d false) temporary
  safe : r.isUnsafe = false
  shape : r.Matches .v438
  inherited : r.Inherited t.index
  fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none
  distinct : (r.records.map ConstInfo.name).Nodup
  reserved : ∀ ci ∈ r.records, Spec.isQuotFamily ci.name = false
  layout : LaidOut (Available t .safe) r.d
  questions : Formation .v438 (Questions M old t before) (Available t .safe)
    (Questions M (temporary ++ old) (t.append (typeInfos r.d false)) during) r.d
  external : DisplayBlock.External (Spec.Revision.PublishedNames.names r.d) r.d
  levels : (before r.d.uvars).universeAt = LevelFacts.read M r.d.uvars
  body : T (Names N) (params r.d.uvars) block
  printed : NestedDeclaration.text (before r.d.uvars) r = some body
  first : InductiveType
  firstAt : r.d.types[0]? = some first
  flags : Features
  read : RowPermissions.choices r 0 = some flags

namespace Input

variable (q : Input M old t r)

def result := (q.before r.d.uvars).universeAt r.d.resultLevel
def mode : T (Names N) (params r.d.uvars) EquationPermission.elimination :=
  EquationPermission.policy .v438 q.flags

def line : Files.Says N :=
  publish (InductiveAdmission.declaration q.result q.mode (RecursorAdmission.marking r.d) q.body)

/-- The formation and elimination questions do not refer to an
admission or to the translation of a proof. -/
structure Decisions : Prop where
  formation : Observation old (context N r.d.uvars) (BlockFormation.formed q.result q.mode q.body)
  elimination : Observation old (context N r.d.uvars) (Elimination.ask q.result q.body q.mode)

include q

theorem staged :
    Formation .v438 (familyJ t .safe) (Available t .safe)
      (familyJ (t.append (typeInfos r.d false)) .safe) r.d :=
  q.questions.mono (fun _ _ _ _ _ h => Questions.typed h) (fun _ h => h)
    (fun _ _ _ _ _ h => Questions.typed h)

theorem basis (α : AxiomPolicy) : Spec.FamilyBasis.Basis α t r := by
  have safe : r.safety = .safe := by simp [Request.safety,q.safe]
  refine ⟨q.shape,q.inherited,?_,q.fresh,q.distinct,q.reserved,?_,?_⟩
  · intro h
    exact (Bool.false_ne_true (q.safe.symm.trans h)).elim
  · rw [safe,q.safe]
    exact q.staged
  · rw [safe]
    exact q.layout

def page (ok : t.Valid) : PublicPage.Page M (t.append (typeInfos r.d r.isUnsafe)) .v438 r :=
  ⟨NestedOwners.revised ((q.basis .standard).family ok) ok,q.external,q.before r.d.uvars,
    q.levels,q.body,q.printed,q.first,q.firstAt,q.flags,q.read⟩

theorem source (C : GuardedPremises.Interpretation (Names N)) (ok : t.Valid)
    (checks : q.Decisions) (p : Policy) : Allows C p old q.line := by
  apply ((q.page ok).admission C).mpr
  have localFacts := ContextualAssumptions.initial N r.d.uvars
  exact ⟨checks.formation.read M localFacts (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl),
    checks.elimination.read M localFacts (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)⟩

theorem issue (F : Host N) (ok : t.Valid) (checks : q.Decisions) (α : AxiomPolicy) (p : Policy) :
    Execution.Uses F p old q.line ∧ LeanDeclarations.Revised.Admits α t (.family r) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact ⟨ProgramSelection.uses M C F (q.source C ok checks p),
    (FamilyAdmission.admissible ok).mpr (q.basis α)⟩

theorem laws (ok : t.Valid) :
    ∀ df ∈ r.computations, Theory.RuleTyped (Revision.signature t r) df :=
  (Spec.FamilyBasis.exact_criterion ok).mp (q.basis .standard) |>.2

theorem publishes (ok : t.Valid) (checks : q.Decisions) {a : N} (free : a ∉ old.map Prod.fst) :
    PublicExtension.Consequences (q.page ok) a old := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have ordered := List.nodup_append.mp (List.map_append ▸ q.temporaryNames)
  exact PublicExtension.checked (q.page ok) a old C q.safe ordered.2.1 free (q.source C ok checks .sealed)

theorem no_duplicate {ci : ConstInfo} (member : ci ∈ r.records)
    (taken : t.env.lookup ci.name ≠ none) : False :=
  taken (q.fresh ci member)

end Input

end
end MixedFamily
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
