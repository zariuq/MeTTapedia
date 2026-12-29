module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BinderOrder
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleIdentity
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Original declarations in external parameter order

A structural reading of the written type and value fixes the entire
reference declaration, including the arity, before admission.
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

namespace ExportSpelling

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open SignatureIndexedABT (Term Fields)
open Files (Names)
open Ordinary (params)
open Articles (scheme Policy)
open HeaderContexts (atTerm)
open Lean4Lean (VLevel)
open LevelTransport (publish)
open LocalSyntax (Reads)
open OrdinaryLine (Spelling)
open UnseenValues (saying proved hidden defined assumed)
open _root_.Lean (Name)

variable {N : Type} (M : Places N) {U : Nat}
    {D : ConstantTable.Table} {a b : T (Names N) (params U) expr} {A v : Spec.Expr}

theorem definition (name : Name) (ty : Reads D U 0 (atTerm M a) A) (val : Reads D U 0 (atTerm M b) v) :
    Spelling D name (atTerm M (publish (saying a (defined b)))) (.defnInfo name U A v .safe) := by
  have original := Spelling.definition (name := name) (BinderOrder.read M ty) (BinderOrder.read M val)
  rw [ExportOrder.twice (LocalAdmission.scopedLevels ty),ExportOrder.twice (LocalAdmission.scopedLevels val)] at original
  rw [publish,BinderOrder.encoded]
  exact original

theorem proof (name : Name) (ty : Reads D U 0 (atTerm M a) A) (val : Reads D U 0 (atTerm M b) v) :
    Spelling D name (atTerm M (publish (saying a (proved b)))) (.thmInfo name U A v) := by
  have original := Spelling.proof (name := name) (BinderOrder.read M ty) (BinderOrder.read M val)
  rw [ExportOrder.twice (LocalAdmission.scopedLevels ty),ExportOrder.twice (LocalAdmission.scopedLevels val)] at original
  rw [publish,BinderOrder.encoded]
  exact original

theorem opaqueValue (name : Name) (ty : Reads D U 0 (atTerm M a) A) (val : Reads D U 0 (atTerm M b) v) :
    Spelling D name (atTerm M (publish (saying a (hidden b)))) (.opaqueInfo name U A v false) := by
  have original := Spelling.opaqueValue (name := name) (BinderOrder.read M ty) (BinderOrder.read M val)
  rw [ExportOrder.twice (LocalAdmission.scopedLevels ty),ExportOrder.twice (LocalAdmission.scopedLevels val)] at original
  rw [publish,BinderOrder.encoded]
  exact original

theorem assumption (name : Name) (ty : Reads D U 0 (atTerm M a) A) :
    Spelling D name (atTerm M (publish (saying a assumed))) (.axiomInfo name U A false) := by
  have original := Spelling.assumption (name := name) (BinderOrder.read M ty)
  rw [ExportOrder.twice (LocalAdmission.scopedLevels ty)] at original
  rw [publish,BinderOrder.encoded]
  exact original

/-- This is the declaration of a successful admission, before it
becomes a new name. Even a syntactically different body of the same
type cannot stand in for the one that was read. -/
theorem specified {S : Files.Says N} {name : Name} {ci : Spec.ConstInfo}
    {old : DeclarationOrder.Library N} {p : Policy}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    (supply : OrdinaryLibrary.Supplies M D old) (distinct : (old.map Prod.fst).Nodup)
    (read : Spelling D name (FirstFamily.code M S) ci)
    (run : Execution.Uses F p old S)
    {t : Spec.Revision.Theory} {α : Spec.AxiomPolicy}
    (policy : p = .open → α.allowedAxioms = none)
    (allowed : Spec.isQuotFamily name = false) (seen : ConstantTable.Available D t .safe) :
    Spec.Revision.Single α t ci := by
  have line := (FirstFamily.selected M F supply distinct run).resolve_left (ArticleIdentity.ordinary read)
  obtain ⟨_,other,typed⟩ := OriginalArticle.checked line policy seen name allowed
  exact ArticleIdentity.unique other read ▸ typed

end ExportSpelling
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
