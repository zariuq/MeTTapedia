module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryAcceptance
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Acceptance of a complete ordinary article, in both directions

The checker can interleave publications and requests which do not
publish anything. The reference sequence records only the publications.
A separate list records every remaining question at its exact prefix.
Both are determined by the submitted syntax, before checking.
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
open Ordinary (HasType)

open Articles (publishing)
open OriginalArticle (Steps)
open DeclarationOrder (Ready tasks after)
open MixedFormation (PolicyFor)
open Spec.OrdinaryHistory (Sequence)
open Spec.Revision (History Single)

namespace OrdinaryArticleAgreement

noncomputable section

inductive Action where
  | publish (ci : ConstInfo)
  | ask (ci : ConstInfo)

def publications : List Action → List ConstInfo
  | [] => []
  | .publish ci :: rest => ci :: publications rest
  | .ask _ :: rest => publications rest

def questions : Theory → List Action → List (Theory × ConstInfo)
  | _,[] => []
  | t,.publish ci :: rest => questions (t.append [ci]) rest
  | t,.ask ci :: rest => (t,ci) :: questions t rest

variable {N : Type} [DecidableEq N] {M : Places N} {U : Nat}
    {old : Library N} {d : Directory N} {refer : N → Name} {t : Theory}
    {p : Policy} {α : AxiomPolicy} {ss : Steps N p} {xs : List Action}

/-- Each step checks the syntax and the policy attached to the
declaration. No constructor requires acceptance by either checker. -/
inductive Encoding (M : Places N) (d : Directory N) (refer : N → Name) (α : AxiomPolicy) (p : Policy) :
    Steps N p → List Action → Prop where
  | empty : Encoding M d refer α p [] []
  | publish {a S ci ss xs} :
      OrdinaryPrefix.Line M d refer a S ci → PolicyFor α p ci →
      Encoding M d refer α p ss xs →
      Encoding M d refer α p (.publish a S :: ss) (.publish ci :: xs)
  | ask {S ci ss xs} :
      printed M d refer ci S → PolicyFor α p ci →
      Encoding M d refer α p ss xs →
      Encoding M d refer α p (.require S :: ss) (.ask ci :: xs)

theorem Encoding.file (input : Encoding M d refer α p ss xs) :
    ArticleEncoding.File (environment M d) d.names refer p ss (publications xs) := by
  induction input with
  | empty => exact .empty
  | publish line _ _ ih => exact .publish line.name.symm line.emitted ih
  | ask line _ _ ih => exact .require line ih

theorem Encoding.extend (input : Encoding M d refer α p ss xs) (previous : Prefix M d refer old t)
    (names : (publishing N p).Scoped (old.map Prod.fst) ss) :
    Prefix M d refer (after old ss) (t.append (publications xs)) := by
  induction input generalizing old t with
  | empty => exact previous
  | ask _ _ _ ih => exact ih previous names.2
  | publish line _ _ ih => exact ih (previous.publish line names.1.1) names.2

variable (C : GuardedPremises.Interpretation (Names N)) (labels : Distinct d (active d refer))

include labels

theorem Encoding.conversion (input : Encoding M d refer α p ss xs) (previous : Prefix M d refer old t)
    (names : (publishing N p).Scoped (old.map Prod.fst) ss) (U : Nat) :
    Exact (book M d refer (after old ss) (t.append (publications xs)) U) d :=
  (input.extend previous names).exactBook labels U

include C

theorem Encoding.ready (input : Encoding M d refer α p ss xs)
    (previous : Prefix M d refer old t) (valid : t.Valid)
    (names : (publishing N p).Scoped (old.map Prod.fst) ss) :
    Ready C p (tasks old ss) ↔
      Sequence α t (publications xs) ∧ ∀ q ∈ questions t xs, Single α q.1 q.2 := by
  induction input generalizing old t with
  | empty =>
    exact ⟨fun _ => ⟨.empty,by simp [questions]⟩,by intro _ _ none; cases none⟩
  | @ask S ci ss xs body auth _ ih =>
    change Ready C p ((old,S)::tasks old ss) ↔ _
    rw [Ready,List.forall_mem_cons,questions,List.forall_mem_cons,publications]
    change Allows C p old S ∧ Ready C p (tasks old ss) ↔
      Sequence α t (publications xs) ∧ Single α t ci ∧ _
    rw [OrdinaryAcceptance.allows C previous labels valid body auth,ih previous valid names.2]
    exact and_left_comm
  | @publish a S ci ss xs line auth _ ih =>
    have new := (previous.fresh line).mp names.1.1
    have later := previous.publish line names.1.1
    change Ready C p ((old,S)::tasks ((a,S)::old) ss) ↔ _
    rw [Ready,List.forall_mem_cons,questions,publications]
    change Allows C p old S ∧ Ready C p (tasks ((a,S)::old) ss) ↔ _
    rw [OrdinaryAcceptance.allows C previous labels valid line.emitted auth]
    have next (ok : Single α t ci) :=
      ih later (Revision.Step.preserves valid (.single new auth.allowed ok)).2 names.2
    constructor
    · rintro ⟨ok,done⟩
      obtain ⟨rest,asked⟩ := (next ok).mp done
      exact ⟨.next new auth.allowed ok rest,asked⟩
    · rintro ⟨sequence,asked⟩
      cases sequence with
      | next _ _ ok rest => exact ⟨ok,(next ok).mpr ⟨rest,asked⟩⟩

theorem Encoding.source (input : Encoding M d refer α p ss xs) (names : (publishing N p).Scoped [] ss) :
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[],[],Articles.checked p.term ((publishing N p).articleOf ss)⟩ ↔
      Sequence α .empty (publications xs) ∧ ∀ q ∈ questions .empty xs, Single α q.1 q.2 :=
  (DeclarationOrder.checked_iff C names).trans
    (input.ready C labels OrdinaryPrefix.initial Theory.init names)

omit C in
theorem Encoding.selected (input : Encoding M d refer α p ss xs) (F : Host N) :
    Execution.Checks F p [] ss ↔ (publishing N p).Scoped [] ss ∧
      Sequence α .empty (publications xs) ∧ ∀ q ∈ questions .empty xs, Single α q.1 q.2 := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  exact (ProgramSelection.original_iff M I F).trans (and_congr_right fun names =>
    input.ready I labels OrdinaryPrefix.initial Theory.init names)

omit C in
theorem Encoding.history (input : Encoding M d refer α p ss xs) {F : Host N}
    (accepted : Execution.Checks F p [] ss) :
    History α (Theory.empty.append (publications xs)) ∧
    (∀ q ∈ questions .empty xs, Single α q.1 q.2) ∧
    ∀ U, Exact (book M d refer (after [] ss) (Theory.empty.append (publications xs)) U) d := by
  obtain ⟨names,seq,asked⟩ := (input.selected labels F).mp accepted
  exact ⟨Spec.OrdinaryHistory.revised .empty seq,asked,input.conversion labels OrdinaryPrefix.initial names⟩

end
end OrdinaryArticleAgreement
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
