module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationResolution
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantApplications
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Uniqueness of source declarations at the original binding syntax

Distinct issued names give one answer to each declaration question.
The code-level theorem returns equality of labelled trees. Retract
the inclusion into the larger signature to recover equality of the
original higher-order terms, including their binder arguments.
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
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Path tag reached)
open UnseenValues (const primitive defined)
open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration typeOfAt recursorAt)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open ConstructorMember (ctorName)
open RecursorConclusions (demand)
open QuotientMembers (member quotientSchemeRaw classSortAt quotHead classHead liftHead indHead
  quotType classType liftType indType)

open SignatureIndexedABT (mapHeads mapHeads_comp mapHeads_injective)
open CommonABT (lower lower_injective)
open KernelWords (word heads mor)
open ContextualAssumptions (code)

namespace UniqueDeclaration

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {h : T (Names N) Ω head} {S T₁ : T (Names N) Ω scheme}
    {v v' : T (Names N) Ω UnseenValues.value} {w w' : TermAt N Ω}
    {s : Ty H Empty}

theorem injective (M : Places N) :
    Function.Injective (word (B := Names N) (Ω := Ω) (s := s) M) := by
  intro a b eq
  unfold word heads at eq
  rw [← mapHeads_comp,← mapHeads_comp] at eq
  have same := mapHeads_injective _ (codeHead_injective (A := movedFrame logic.withSplices (Names N)) inNumbers noParameters M) _ _ eq
  let back := termsBack logic.withSplices (Files.wayBack Empty) (Files.newToOpen (B := Names N))
  have restore := tree_restored logic.withSplices (Files.wayBack Empty) (Files.newToOpen (B := Names N))
  exact lower_injective a b ((restore (lower a)).symm.trans
    ((congrArg back.tree same).trans (restore (lower b))))

theorem said (M : Places N) (h : T (Names N) Ω head) (S : T (Names N) Ω scheme) :
    code M (headSays h S) = saysTree (word M h) (word M S) := by
  rw [← KernelWords.embedded_word,← KernelWords.embedded_word]
  kernel_rfl

variable (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
include M ordered locals

theorem unique (left : From (Issued old) ⟨Ω,hs,headSays h S⟩)
    (right : From (Issued old) ⟨Ω,hs,headSays h T₁⟩) : S = T₁ := by
  have lines := Files.declaresOnce M ordered
  have a := ConstantApplications.seen lines left
  have b := ConstantApplications.seen lines right
  rw [said] at a b
  have ctx := KernelWords.admitted M (Issued old) locals (headSays h S)
  exact injective M (says_one_thing M lines.issues lines.once rfl
    (ConstantApplications.means lines (ApplicationAnswer.holds lines ctx a))
    (ConstantApplications.means lines (ApplicationAnswer.holds lines ctx b)))

theorem signature (left : From (Issued old) ⟨Ω,hs,headSays h (saying w v)⟩)
    (right : From (Issued old) ⟨Ω,hs,headSays h (saying w' v')⟩) : w = w' ∧ v = v' := by
  cases unique M ordered locals left right
  exact ⟨rfl,rfl⟩

theorem origins (first : DeclarationOrigins.Origin old hs h S)
    (second : DeclarationOrigins.Origin old hs h T₁) : S = T₁ :=
  unique M ordered locals first.source second.source

theorem fixed (published : From (Issued old) ⟨Ω,hs,headSays h S⟩) :
    From (Issued old) ⟨Ω,hs,headSays h T₁⟩ ↔ T₁ = S :=
  ⟨fun answer => unique M ordered locals answer published,fun eq => eq.symm ▸ published⟩

end
end UniqueDeclaration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
