module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordTable
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Selecting a public record from an instantiated declaration

The scope of the projection can contain local hypotheses and
the library can have grown since the group was published. Only
public positions may be selected.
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

namespace PublicRecord

open Lean4Lean (VLevel)
open HeadLevels (origin instanceAt localContext)
open LevelAgreement (context)
open Files (Names Issued)
open Ordinary (From)
open PublicPage (Page)
open Elimination (block)
open Spec (Revision InductiveType)
open Spec.Revision.CanonicalRecursion (display family constructor)
open ContainerInstance (underHead Consumes)
open NamedContainer (TermAt)
open FieldIndices.Scope (position)
open RecordOpening (rowsBefore)
open IssuedRecord (Local)
open ConstructorLookup (Row seqTy)
open RecordTable (RowContext)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Facts)
open CodedDerivations

variable {N : Type} (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    {r : Revision.Layout.Request} {t : Revision.Theory} {rev : Revision}
    (page : Page M t rev r)
    {hs : Facts LogicRange.Judged (Names N) (context Δ U)}
    {lib : List (N × Files.Says N)} {group : N} {ls : List VLevel}
    {ty : InductiveType} {j : Nat} {c : Spec.Constructor}
    {src : Scope (Names N) (context Δ U)}
    {xs : List (TermAt N Δ U expr)}

theorem rows (group : N) (ls : List VLevel) (arity : xs.length = r.d.nparams) :
    ∃ rest rs tail last,
      Consumes (PageLevels.body M page Δ U ls) xs rest ∧
      RowContext.fits last (display r.d) (RowPermissions.marker r) rs ∧
      RecordTable.Supplies (display r.d) (instanceAt M Δ U group ls) (underHead xs)
        r.d.ntypes (BlockEnvironment.source r.d page.src)
        (LevelTransport.assignment (origin M Δ U) ls r.d.uvars) xs last ∧
      RecordOpening.Opens (instanceAt M Δ U group ls) (underHead xs) first rest
        (rowsBefore rs tail) :=
  RecordTable.parameters (LevelTransport.assignment (origin M Δ U) ls r.d.uvars)
    (instanceAt M Δ U group ls) (underHead xs) page.written arity

variable (ordered : (lib.map (·.1)).Nodup) (ambient : ∀ a ∈ hs, Local a)
    (wf : ∀ l ∈ ls, l.WF U) (present : (group,page.line) ∈ lib) (size : ls.length = r.d.uvars)
    (arity : xs.length = r.d.nparams) (visible : j < r.d.norig)
    (member : r.d.types[j]? = some ty) (sole : ty.ctors = [c])
    (directory : src.recordAt ty.name = (constant group,position j))

include ordered ambient wf present size arity visible member sole directory

/-- All the opening premises for a record follow from the published
block and the arguments. There is no assumption about the table or
the branch taken in the projection judgment. -/
theorem entry :
    ∃ z, Nonempty (IssuedProjection.Entry M Δ lib group ls hs src ty.name j xs rev
      (r.d.resultLevel.inst ls) (RowPermissions.marker r j) z) := by
  obtain ⟨rest,rs,tail,⟨Ω,env,owners,σ⟩,consumed,ok,_,opened⟩ := rows M Δ page group ls arity
  have found : (display r.d).types[j]? = some (family r.d ty) := by
    simp [display,member]
  have one : (family r.d ty).ctors = [constructor r.d c] := by simp [family,sole]
  have within : j < (display r.d).norig := by
    rw [Spec.Revision.CanonicalRecursion.norig]
    exact visible
  obtain ⟨x,ts,_,_,slot⟩ := RecordTable.single σ ok within found one
  exact ⟨_,⟨PageLevels.entry M page Δ ordered ambient wf present size
    consumed opened slot directory⟩⟩

end PublicRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
