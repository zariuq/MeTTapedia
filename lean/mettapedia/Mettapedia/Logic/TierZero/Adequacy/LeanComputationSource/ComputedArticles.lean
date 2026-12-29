module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CollectedFamilies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EarlierPublication
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Combining checked articles from private source contexts

Each article may use prior declarations within the article. Publication here adds no order between different articles beyond their common base.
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

namespace ComputedArticles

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

open Spec.Revision.Core (Event result)
open LeanDeclarations.Revised (constant_iff collect)
open IndependentFamilies (Sequence names)
open CollectedFamilies (Justified Together)
open FirstPublication (mode Evidence)

/-- A finite input context is private to the article. Its name
dictionary must recover the actual reference names. -/
structure Prefix (N : Type) [DecidableEq N] (α : AxiomPolicy) where
  M : Places N
  env : Vocabulary N
  external : Name → N
  refer : N → Name
  faithful : Faithful M external env
  distinct : Function.Injective refer
  policy : Policy
  compatible : policy = .open → α.allowedAxioms = none
  statements : Steps N policy
  constants : List ConstInfo
  permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false
  file : ArticleEncoding.File env external refer policy statements constants

/-- A self-contained selection on an article of ordinary entries, with
an optional final public inductive group. Different contributors can
supply different local names and different program selections. -/
inductive Piece (α : AxiomPolicy) : List Event → Prop
  | ordinary {N : Type} [DecidableEq N] (src : Prefix N α)
      (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
      (ok : Execution.Checks F src.policy [] src.statements) :
      Piece α (src.constants.map Event.constant)
  | family {N : Type} [DecidableEq N] (src : Prefix N α)
      (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
      (r : Request) {Δ : List (Ty H Empty)}
      {h : Header (Names N) (params r.d.uvars) Δ} {members : List (InductiveFiles.Family (Names N) Δ)}
      {l : T (Names N) (params r.d.uvars) level} {recursion : T (Names N) (params r.d.uvars) recTy}
      {a : Features} {flags : List Features} {first : N}
      (input : Input src.env src.external src.refer r.d h members)
      (direct : ∀ q ∈ r.d.ctors, Pattern r.d q.2)
      (seed : 1 < r.d.norig →
        InhabitedSort (Revision.Theory.empty.append src.constants) .safe
          r.d.uvars r.d.params.reverse r.d.resultLevel)
      (records : Records (Revision.Theory.empty.append src.constants) r a flags)
      (shapes : Spec.FeatureShape.Header r.d a r.d.types (a::flags))
      (ok : Execution.Checks F src.policy []
        (src.statements ++ [.publish first (HeaderArticle.block l (mode N r.d.uvars a) recursion h members)]))
      (extra : Evidence src.M F src.env src.policy src.statements r.d h) :
      Piece α (src.constants.map Event.constant ++ [.family r])

variable {α : AxiomPolicy} {t : Revision.Theory} {lib : Library} {cs : List ConstInfo}
    {xs : List Event} {X Y : List (List Event)}

theorem start (ordinary : Spec.OrdinaryHistory.Sequence α t cs) :
    Sequence α t (cs.map Event.constant) := by
  induction ordinary with
  | empty => exact .empty
  | next free permitted yes _ ih =>
    exact .next (constant_iff.mpr ⟨free,permitted,yes⟩) ih

theorem prefix_result (t : Revision.Theory) (cs : List ConstInfo) :
    result t (cs.map Event.constant) = t.append cs := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,result,List.foldl_cons,Event.next_eq,Event.commit]
    exact ih _

theorem sound (piece : Piece α xs) : Justified α .empty xs := by
  cases piece with
  | ordinary src F ok =>
    have data := ArticleEncoding.sequence src.faithful src.distinct
      (t := Revision.Theory.empty) (fun _ => rfl) src.compatible src.permitted src.file ok
    exact CollectedFamilies.certified (start data.1)
  | family src F r input direct seed records shapes ok extra =>
    obtain ⟨prior,⟨pick,_,admit⟩,_⟩ := FirstPublication.article .empty Spec.OrdinaryProducts.initial
      src.faithful src.distinct (fun _ => rfl) src.compatible src.permitted src.file input direct
      seed records shapes ok extra
    refine ⟨_,CollectedFamilies.append (CollectedFamilies.original _)
      (.cons (.fields pick r) .nil),Sequence.split.mpr ⟨start prior,?_⟩⟩
    rw [prefix_result]
    exact .next admit .empty

/-- Reusing an independently checked article in a current library.
The trusted policy is shared. The current names and initialization
flag are read at publication. -/
theorem reuse (piece : Piece α xs) (prior : Builds α t lib) :
    Justified α t xs ↔ ∀ e ∈ xs, PublicationOrder.Vacant t e := by
  have history := prior.exact_library.1
  clear prior
  have more : Revision.Grows .empty t := by
    induction history with
    | empty => exact .refl _
    | step previous yes ih => exact ih.trans (yes.preserves previous.valid).1
  exact CollectedFamilies.rebase Revision.Theory.init (sound piece) more history.valid

theorem batch (prior : Builds α t lib)
    (input : ∀ xs ∈ X, Piece α xs)
    (vacant : ∀ xs ∈ X, ∀ e ∈ xs, PublicationOrder.Vacant t e)
    (unique : (IndependentFamilies.names t X.flatten).Nodup) : Together α t X :=
  ⟨unique,fun _ m => (reuse (input _ m) prior).mpr (vacant _ m)⟩

theorem publish (prior : Builds α t lib)
    (input : ∀ xs ∈ X, Piece α xs)
    (vacant : ∀ xs ∈ X, ∀ e ∈ xs, PublicationOrder.Vacant t e)
    (unique : (IndependentFamilies.names t X.flatten).Nodup) (order : X.Perm Y) :
    Builds α (result t X.flatten) (collect t lib Y.flatten) ∧
    result t X.flatten = result t Y.flatten := by
  have ok := prior.exact_library.1.valid
  have workers := batch prior input vacant unique
  have same := CollectedFamilies.order_invariant ok workers order
  have built := (CollectedFamilies.merge ok (workers.permute order)).1.builds prior
  exact ⟨same.symm ▸ built,same⟩

end ComputedArticles
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
