module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ExportSpelling
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Two named universe parameters whose order matters

The body is Sort (imax u v). At u = 1 and v = 0 reversing the
arguments changes the computed universe, even modulo level equality.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Label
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

namespace UniverseOrderControls

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open Articles (Policy publishing)
open Files (Names Issued)
open Ordinary (From from_iff params)
open UnseenValues (convert sameLevel saying defined)
open scoped UnseenValues
open Lean4Lean (VLevel)
open ArticleControls (Label number refer)
open HeaderContexts (atTerm)
open LevelTransport (publish)

noncomputable section

def result : VLevel := .imax (.param 0) (.param 1)
def swapped : VLevel := .imax (.param 1) (.param 0)

def sort (l : VLevel) : Ordinary.Expression Label 2 :=
  Ordinary.sort (LevelFacts.read number 2 l)

def body := saying (sort (.succ result)) (defined (sort result))
def line : Files.Says Label := publish body
def record : Spec.ConstInfo := .defnInfo (refer 0) 2 (.sort (.succ result)) (.sort result) .safe

theorem scope : result.WF 2 := ⟨by decide,by decide⟩

theorem sort_self {old : DeclarationOrder.Library Label} (l : VLevel) (good : l.WF 2) :
    From (Issued old) ⟨params 2,Ordinary.context Label 2,
      convert (sort l) (sort l) (sort (.succ l))⟩ := by
  obtain ⟨I⟩ := exists_interpretation (Names Label)
  let t := LevelFacts.read number 2 l
  have closed : (pageOf logicText).Closed (Names Label) (From (Issued old)) := (pageOf logicText).derivesBy_closed
  have levels := (LevelFacts.levels number I old good good).mpr (by rfl)
  exact (FieldSorting.sort_use _ noSorts (two (kernel! t) (kernel! t))).mp
    ((FieldSorting.rules closed I).1 _ _ _ _) levels

variable (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names Label)))

theorem accepts : Execution.Uses F .sealed [] line := by
  obtain ⟨I⟩ := exists_interpretation (Names Label)
  apply ProgramSelection.uses number I F
  apply (TelescopePublication.allows I body).mpr
  apply (Ordinary.open_levels I body).mpr
  exact Ordinary.from_needs (.define (sort_self (.succ result) scope) (sort_self result scope))

theorem spelling : OrdinaryLine.Spelling ConstantTable.start (refer 0)
    (FirstFamily.code number line) record := by
  have read (u : VLevel) (good : u.WF 2) :
      LocalSyntax.Reads ConstantTable.start 2 0 (atTerm number (sort u)) (.sort u) := by
    change LocalSyntax.Reads _ _ _ (LocalSyntax.sort (atTerm number (LevelFacts.read number 2 u))) _
    rw [BinderOrder.level_read number good]
    exact .sort good
  exact ExportSpelling.definition number (refer 0) (read (.succ result) scope) (read result scope)

theorem history :
    Spec.Revision.History .standard (Spec.Revision.Theory.empty.append [record]) := by
  obtain ⟨I⟩ := exists_interpretation (movedFrame logic.withSplices (Names Label))
  have free : Spec.isQuotFamily (refer 0) = false :=
    ArticleControls.unreserved 0 List.mem_cons_self
  have checked := ExportSpelling.specified number (p := .sealed) (old := []) (OrdinaryLibrary.initial number) List.nodup_nil
    spelling (accepts I) (α := .standard) (fun h => nomatch h) free (ConstantTable.initial .empty _)
  exact .step .empty (.single rfl free checked)

theorem swapped_is_different : ¬ result ≈ swapped := by
  intro same
  have bad := VLevel.equiv_def.mp same [1,0]
  cases bad

theorem not_swapped : ¬ OrdinaryLine.Spelling ConstantTable.start (refer 0)
    (FirstFamily.code number line) (.defnInfo (refer 0) 2 (.sort (.succ swapped)) (.sort swapped) .safe) := by
  intro changed
  have eq := ArticleIdentity.unique spelling changed
  cases eq

theorem argument_order :
    LocalSyntax.Reads (ConstantTable.extend ConstantTable.start (number.number 0) (Publication.entry record)) 0 0
      (atTerm number (UnseenValues.const (HeadLevels.spine (LevelFacts.read number 0)
        0 [.succ .zero,.zero]))) (.const (refer 0) [.succ .zero,.zero]) := by
  exact BinderOrder.reference number (c := 0)
    (Publication.here ConstantTable.start _ record)
    (by simp only [List.forall_mem_cons]; exact ⟨trivial,trivial,fun _ h => nomatch h⟩)

end

end UniverseOrderControls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
