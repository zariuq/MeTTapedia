module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TypedRestFiring
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestDependencyAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestInstantiationLaws
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenCollectionQueries

/-! # Controls for residuals, aliases and lateral binder transfer -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestTransferControls
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.PatternPresentation

def A : TypeExpr := .base "A"
def B : TypeExpr := .base "B"
def free : FreeTypeContext := fun n => if n = "a" then some A else if n = "b" then some B else none
def lang := LanguageDef.Source.empty "binding collections"
def host (domain elem : TypeExpr) (ps : List Pattern) : TypedRestFiring.Host :=
  ⟨[],.arrow domain (.collection .hashBag elem),.lambda none (.collection .hashBag ps none)⟩

/-- Only candidates that select the collection bodies at both sites. Other
language-authorized sites, if any, are not duplicates of these firings. -/
def choices (perm : OperationalPermissions) (srcDomain dstDomain dstElement : TypeExpr) (members actual : List Pattern) :=
  ((TypedRestFiring.discover lang free perm (host srcDomain srcDomain members) (host dstDomain dstElement [])
    [srcDomain] [.bvar 0] actual .hashBag).filter (fun c => c.src.address == [0] && c.dst.address == [0])).map (·.value)

theorem lateral_typed : choices .all A B A [.bvar 0,.bvar 0] [.fvar "a"] =
    [.collection .hashBag [.fvar "a",.fvar "a"] none] := by decide +kernel
theorem lateral_wrong_sort : choices .all A B A [.bvar 0,.bvar 0] [.bvar 0] = [] := by decide +kernel
theorem target_wrong_sort : choices .all A B B [.bvar 0] [.fvar "a"] = [] := by decide +kernel
theorem held : choices .rootOnly A A A [.bvar 0] [.bvar 0] = [] := by decide +kernel
theorem under_inner_binder :
    ScopedRestReadback.transfer 2 1 [.bvar 1] [.bvar 0] .hashBag
      (.collection .hashBag [.lambda none (.bvar 2)] none) =
      some (.collection .hashBag [.lambda none (.bvar 1)] none) := by decide +kernel
theorem one_escape_refuses_all :
    ScopedRestReadback.transfer 2 1 [.bvar 1] [.bvar 0] .vec (.collection .vec [.bvar 1,.bvar 0] none) = none := by decide +kernel
theorem empty_checks_declaration :
    ScopedRestReadback.transfer 1 1 [.bvar 0,.bvar 0] [.bvar 0,.bvar 0] .hashBag (.collection .hashBag [] none) = none := by decide +kernel

def decl : Ren patSig (ctxOf 1) (ctxOf 1) := fun _ v => v
def keep : PartTransfer.Spine patSig (ctxOf 1) (ctxOf 1) := .cons (.var .zero) .nil
def drop : PartTransfer.Spine patSig (ctxOf 0) (ctxOf 1) := .nil

theorem pending_distinction :
    RestDependencyAdmission.admits keep decl = true ∧ RestDependencyAdmission.admits drop decl = false ∧
    (ScopedRestTransfer.move? drop drop ([] : List (ScopedRestReadback.ScopedTerm 1))).isSome = true ∧
    (ScopedRestTransfer.move? drop drop ([.var .zero] : List (ScopedRestReadback.ScopedTerm 1))).isSome = false := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestTransferControls
