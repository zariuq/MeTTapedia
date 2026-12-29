module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedHistory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedFormation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardOpen
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# An article with mixed declarations and independent questions

A printed declaration is judged at the vocabulary of its own prefix.
The independent families, quotient installation and standard roles
can be read from syntax and the paired records of prior publications.
Other contributions can supply their component witnesses. The
reference side retains the event of each unpublished request and the
theory where it is tested. Publication and checking advance in lockstep.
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
open Articles (Terms Judged J image Policy publishing)
open UnseenValues (expr level head sortAt convert saying assumed AlikeLists)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Revision ConstInfo AxiomPolicy)
open Spec.Revision (Theory History Grows)
open Spec.Revision.Core (Event result)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open MixedAnswers (Observation)
open SelectedSpine (Host)
open LevelTransport (publish)
open _root_.Lean (Name)
open LeanDeclarations.Revised (Admits Builds collect)
open IndependentFamilies (Sequence)
open OriginalArticle (Steps)
open Execution (Checks)

open MixedHistory (Decision Plan)
open MixedFormation (Printed PolicyFor)
open MixedReadback (Correspondence)
open FieldIndices (Scope)
open DeclarationOrder (Ready tasks after)
open PublicationOrder (Vacant)

namespace MixedArticleAgreement

noncomputable section

variable {N : Type} {M : Places N} {refer : N → Name} {old : Library N}
    {t : Theory} {α : AxiomPolicy} {p : Policy} {ci : ConstInfo} {S : Files.Says N}
    {n : Name} {e : Event} {es : List Event}

inductive Action where
  | publish (event : Event)
  | ask (event : Event)

def publications : List Action → List Event
  | [] => []
  | .publish e :: rest => e :: publications rest
  | .ask _ :: rest => publications rest

def questions : Theory → List Action → List (Theory × Event)
  | _,[] => []
  | t,.publish e :: rest => questions (e.commit t) rest
  | t,.ask e :: rest => (t,e) :: questions t rest

/-- An unpublished ordinary declaration may be checked again after
its name has already been published. The test introduces no binding. -/
def Question (α : AxiomPolicy) (t : Theory) : Event → Prop
  | .constant ci => Spec.isQuotFamily ci.name = false ∧ Revision.Single α t ci
  | e => Admits α t e

theorem question (yes : Admits α t e) : Question α t e := by
  cases e with
  | constant => exact (LeanDeclarations.Revised.constant_iff.mp yes).2
  | _ => exact yes

theorem admitted (vacant : Vacant t e) : Question α t e ↔ Admits α t e := by
  refine ⟨?_,question⟩
  cases e with
  | constant ci =>
    exact fun h => LeanDeclarations.Revised.constant_iff.mpr ⟨vacant.1 ci List.mem_cons_self,h⟩
  | _ => exact id

/-- A direct reading of a submitted declaration or independently
assembled component witnesses. A direct reading contains no typing
proof for the submitted terms. -/
inductive Material (M : Places N) (refer : N → Name) (α : AxiomPolicy)
    (old : Library N) (t : Theory) (p : Policy) : Name → Files.Says N → Event → Prop where
  | printed {U : Nat} {P : Name → Prop} {root : Scope (Names N) (params U)}
      {rule : ReadbackTerms.LocalRule} {info : ConstInfo} {line : Files.Says N}
      {D : ReadbackScope.Reader N U P} :
      Correspondence (U := U) ⟨M,P,t,.safe,root,old,rule⟩ D →
      Printed P root info line → PolicyFor α p info →
      Material M refer α old t p info.name line (.constant info)
  | independent (f : ThreeFamilies.Symbol → N) (group : CanonicalFamilies.Group) :
      t.earlierGuard = .semEqZero → Vacant t group.event →
      Material M refer α old t p group.name (NameTransport.move f group.line) group.event
  | quotient {f : ThreeFamilies.Symbol → N} :
      StandardDirectory.Directory f old t → Vacant t .quotient →
      Material M refer α old t p Spec.quotName (StandardDirectory.quotient f).scheme .quotient
  | standard {f : ThreeFamilies.Symbol → N} {role : Policy} {info : ConstInfo} {line : Files.Says N} :
      StandardDirectory.Directory f old t → StandardDirectory.Statement f role info line →
      (p = .open ∨ p = role) → α.allowedAxioms.isSome = true → Spec.axiomAllowed α info.name false →
      Material M refer α old t p info.name line (.constant info)
  | contributed {name line event} :
      Decision M refer α old t p name line event → Material M refer α old t p name line event
  | ordinary {info : ConstInfo} {line : Files.Says N} :
      MixedDeclaration.Offer M old t p info line → (p = .open → α.allowedAxioms = none) →
      Spec.isQuotFamily info.name = false → Material M refer α old t p info.name line (.constant info)

theorem Material.one [DecidableEq N] (C : GuardedPremises.Interpretation (Names N))
    (input : Material M refer α old t p n S e) (valid : t.Valid)
    (ordered : (old.map Prod.fst).Nodup) (inScope : LibraryRenaming.Scoped p (old.map Prod.fst) S) :
    Allows C p old S ↔ Question α t e := by
  cases input with
  | printed book raw authority =>
    exact (MixedFormation.allows book C rfl valid raw authority).trans
      (and_iff_right authority.allowed).symm
  | independent f group edition free =>
    exact (and_iff_left free).symm.trans (group.agreement f C valid edition)
  | quotient book free =>
    exact (and_iff_left free).symm.trans (StandardDirectory.install book M C valid)
  | standard book request mode pinned permitted =>
    refine Iff.trans ?_ (and_iff_right permitted.1).symm
    rcases mode with rfl | rfl
    · exact (and_iff_right inScope).symm.trans (request.in_article book M C valid ordered pinned permitted)
    · exact request.agreement book M C valid ordered pinned permitted
  | contributed proposal =>
    obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
    obtain ⟨selected,ok⟩ := proposal.issue F valid
    exact iff_of_true ((ProgramSelection.admission_iff M C F ordered).mp selected) (question ok)
  | ordinary offer compatible permitted =>
    obtain ⟨used,ok⟩ := offer.both C valid compatible permitted
    exact iff_of_true used ⟨permitted,ok⟩

theorem publications_append (xs ys : List Action) :
    publications (xs ++ ys) = publications xs ++ publications ys := by
  induction xs with
  | nil => rfl
  | cons step xs ih =>
    cases step with
    | ask => exact ih
    | publish event => exact congrArg (List.cons event) ih

theorem questions_append (t : Theory) (xs ys : List Action) :
    questions t (xs ++ ys) = questions t xs ++ questions (result t (publications xs)) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons step xs ih =>
    cases step with
    | ask e => exact congrArg (List.cons (t,e)) (ih t)
    | publish e =>
      rw [List.cons_append,questions,questions,publications,result,List.foldl_cons,Event.next_eq]
      exact ih _

variable [DecidableEq N] {ss tail : Steps N p} {xs ys : List Action}

inductive Encoding (M : Places N) (refer : N → Name) (α : AxiomPolicy) (p : Policy) :
    Library N → Theory → Steps N p → List Action → Prop where
  | empty {before base} : Encoding M refer α p before base [] []
  | publish {before base j line ss event rest} :
      Material M refer α before base p (refer j) line event → (base.Valid → Vacant base event) →
      Encoding M refer α p ((j,line)::before) (event.commit base) ss rest →
      Encoding M refer α p before base (.publish j line :: ss) (.publish event :: rest)
  | ask {before base name line ss event rest} :
      Material M refer α before base p name line event →
      Encoding M refer α p before base ss rest →
      Encoding M refer α p before base (.require line :: ss) (.ask event :: rest)

theorem of_plan (plan : Plan M refer α p old t ss es) :
    ∃ xs, publications xs = es ∧ Encoding M refer α p old t ss xs := by
  induction plan with
  | empty => exact ⟨[],rfl,.empty⟩
  | ask proposal policy permitted _ ih =>
    obtain ⟨xs,rfl,tail⟩ := ih
    exact ⟨.ask _ :: xs,rfl,.ask (.ordinary proposal policy permitted) tail⟩
  | test proposal _ ih =>
    obtain ⟨xs,rfl,tail⟩ := ih
    exact ⟨.ask _ :: xs,rfl,.ask (.contributed proposal) tail⟩
  | publish proposal _ ih =>
    obtain ⟨xs,rfl,tail⟩ := ih
    exact ⟨.publish _ :: xs,rfl,.publish (.contributed proposal) proposal.fresh tail⟩

theorem Encoding.append (first : Encoding M refer α p old t ss xs)
    (second : Encoding M refer α p (after old ss) (result t (publications xs)) tail ys) :
    Encoding M refer α p old t (ss ++ tail) (xs ++ ys) := by
  induction first with
  | empty => exact second
  | ask item _ ih => exact .ask item (ih second)
  | publish item vacant _ ih =>
    rw [publications,result,List.foldl_cons,Event.next_eq] at second
    exact .publish item vacant (ih second)

theorem Encoding.split (input : Encoding M refer α p old t (ss ++ tail) xs) :
    ∃ left right, xs = left ++ right ∧ Encoding M refer α p old t ss left ∧
      Encoding M refer α p (after old ss) (result t (publications left)) tail right := by
  induction ss generalizing old t xs with
  | nil => exact ⟨[],xs,rfl,.empty,input⟩
  | cons step ss ih =>
    cases input with
    | ask item rest =>
      obtain ⟨left,right,rfl,first,second⟩ := ih rest
      exact ⟨_::left,right,rfl,.ask item first,second⟩
    | publish item fresh rest =>
      obtain ⟨left,right,rfl,first,second⟩ := ih rest
      refine ⟨_::left,right,rfl,.publish item fresh first,?_⟩
      rw [publications,result,List.foldl_cons,Event.next_eq]
      exact second

theorem Encoding.ready (C : GuardedPremises.Interpretation (Names N))
    (input : Encoding M refer α p old t ss xs) (valid : t.Valid)
    (ordered : (old.map Prod.fst).Nodup)
    (names : (publishing N p).Scoped (old.map Prod.fst) ss) :
    Ready C p (tasks old ss) ↔
      Sequence α t (publications xs) ∧ ∀ q ∈ questions t xs, Question α q.1 q.2 := by
  induction input with
  | empty => exact ⟨fun _ => ⟨.empty,by simp [questions]⟩,by intro _ _ none; cases none⟩
  | @ask before base name line ss event rest item _ ih =>
    change Ready C p ((before,line)::tasks before ss) ↔ _
    rw [Ready,List.forall_mem_cons,questions,List.forall_mem_cons,publications]
    change Allows C p before line ∧ Ready C p (tasks before ss) ↔
      Sequence α base (publications rest) ∧ Question α base event ∧ _
    rw [item.one C valid ordered names.1,ih valid ordered names.2]
    exact and_left_comm
  | @publish before base j line ss event rest item vacant _ ih =>
    change Ready C p ((before,line)::tasks ((j,line)::before) ss) ↔ _
    rw [Ready,List.forall_mem_cons,questions,publications]
    change Allows C p before line ∧ Ready C p (tasks ((j,line)::before) ss) ↔ _
    rw [item.one C valid ordered names.1.2,admitted (vacant valid)]
    have next (ok : Admits α base event) :=
      ih (ok.step.preserves valid).2 (List.nodup_cons.mpr ⟨names.1.1,ordered⟩) names.2
    constructor
    · rintro ⟨ok,done⟩
      obtain ⟨tail,asked⟩ := (next ok).mp done
      exact ⟨.next ok tail,asked⟩
    · rintro ⟨seq,asked⟩
      cases seq with
      | next ok tail => exact ⟨ok,(next ok).mpr ⟨tail,asked⟩⟩

theorem Encoding.source (C : GuardedPremises.Interpretation (Names N))
    (input : Encoding M refer α p [] .empty ss xs) (names : (publishing N p).Scoped [] ss) :
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[],[],Articles.checked p.term ((publishing N p).articleOf ss)⟩ ↔
      Sequence α .empty (publications xs) ∧ ∀ q ∈ questions .empty xs, Question α q.1 q.2 :=
  (DeclarationOrder.checked_iff C names).trans (input.ready C Theory.init .nil names)

theorem Encoding.selected (F : Host N) (input : Encoding M refer α p [] .empty ss xs) :
    Checks F p [] ss ↔ (publishing N p).Scoped [] ss ∧
      Sequence α .empty (publications xs) ∧ ∀ q ∈ questions .empty xs, Question α q.1 q.2 := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact (ProgramSelection.original_iff M C F).trans (and_congr_right fun names =>
    input.ready C Theory.init .nil names)

theorem Encoding.history (F : Host N) (input : Encoding M refer α p [] .empty ss xs)
    (checked : Checks F p [] ss) :
    Builds α (result .empty (publications xs)) (collect .empty .empty (publications xs)) ∧
    History α (result .empty (publications xs)) ∧
    (collect .empty .empty (publications xs)).Exact (result .empty (publications xs)) := by
  have built := ((input.selected F).mp checked).2.1.builds .empty
  exact ⟨built,built.exact_library⟩

end
end MixedArticleAgreement
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
