module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderTelescope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OriginalArticle
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BinderOrder
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The first inductive header of a selected article

The prefix is recovered from the original declarations, including
those whose proofs have been hidden. The same derivation works for
the two historical guards and for the revised environment.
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

namespace HeaderArticle

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open GuardedPremises (Query Facts)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers)
open LocalSyntax (Reads universeAt)
open LevelAgreement (written)
open Files (Names Issued)
open Ordinary (From)
open OrdinaryLibrary (Supplies)
open UnseenValues (convert sortAt sameLevel)
open LocalJudgments (Typed)
open Lean4Lean (VLevel)
open HeaderContexts (Supports atTerm)

variable {N : Type} (M : Places N) {Ω Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : DeclarationOrder.Library N} {D : ConstantTable.Table} {U : Nat}
    {Γ : List Spec.Expr} {a : T (Names N) Ω expr} {A : Spec.Expr}
    {l : T (Names N) Ω level}

open FormationSpine (Header enter)
open Spec.Revision (familyJ)
open Articles (Policy publishing)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open InductiveAdmission (declaration)
open Ordinary (params)
open UnseenValues (forAll)
open OriginalArticle (Copies Steps published)
open DeclarationOrder (after)
open _root_.Lean (Name)

variable [DecidableEq N]
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {refer : N → Name} {p : Policy} {start : Spec.Revision.Theory} {α : Spec.AxiomPolicy}
    {before rest : Steps N p}

theorem first_part (run : Execution.Checks F p old (before ++ rest)) :
    Execution.Checks F p old before := by
  induction before generalizing old with
  | nil => exact .empty
  | cons step ss ih =>
    cases step with
    | «lemma» => cases run
    | require => cases run with | require ok seen tail => exact .require ok seen (ih tail)
    | publish =>
      cases run with
      | publish free ok seen keep tail => exact .publish free ok seen keep (ih tail)

variable {first : N} {l₀ : T (Names N) (params U) level}
    {e : T (Names N) (params U) elimination} {r : T (Names N) (params U) recTy}
    {header : Header (Names N) (params U) Δ}
    {members : List (InductiveFiles.Family (Names N) Δ)}

noncomputable abbrev block (l : T (Names N) (params U) level)
    (e : T (Names N) (params U) elimination) (r : T (Names N) (params U) recTy)
    (hdr : Header (Names N) (params U) Δ) (ms : List (InductiveFiles.Family (Names N) Δ)) :=
  LevelTransport.publish (declaration l e r (InductiveFiles.body hdr ms))

/-- The subarticle before the first block supplies both its visible
names and the product evidence used to check the block. The variables
representing the mutually declared families remain local here. -/
theorem first_header
    (ready : Spec.OrdinaryProducts.Ready start)
    (unique : Function.Injective refer) (free : ∀ c, start.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ published before, Spec.isQuotFamily (refer c) = false)
    (ordinary : OriginalArticle.Ordinary M before)
    (run : Execution.Checks F p []
      (before ++ .publish first (block l₀ e r header members) :: rest)) :
    ∃ cs D xs, ∃ v : VLevel, Copies M refer α p ConstantTable.start start before cs D ∧
      Publication.Prefix M refer (after [] before) D (start.append cs) ∧
      v.WF U ∧ atTerm M l₀ = universeAt 0 v ∧
      HeaderTelescope.Spells M D U v (start.append cs) [] header xs ∧
      (familyJ (start.append cs) .safe).TelWF U [] xs ∧
      Supports M D U xs.reverse (enter header (Ordinary.context N U)) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨cs,D,read,lib⟩ := OriginalArticle.from_program unique free compatible permitted ordinary (first_part run)
  have allowed := DeclarationOrder.before_publish C M (xs := before) (ys := rest) run
  have formed := (InductiveFiles.checks_iff C l₀ e r header members).mp
    ((TelescopePublication.allows C _).mp allowed)
  obtain ⟨xs,v,wf,lev,record,ok,ctx⟩ :=
    HeaderTelescope.from_checks M lib.supply lib.reference (ready.sequence read.sequence) formed
  exact ⟨cs,D,xs,v,read,lib,wf,lev,record,ok,ctx⟩

end HeaderArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
