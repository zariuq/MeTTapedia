module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RawPublications
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleJoining

/-!
# Mixed articles from submissions and address assignments

The input gives declarations and questions, with their spellings
and the reference names corresponding to the four dependency
addresses. It supplies no directory at an intermediate position.
One check of the public record names provides every publication
vacancy. The article's own scope test provides all earlier-name
dependencies. A question is interpreted before the next publication.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event result)
open _root_.Lean (Name)
open ThreeFamilies (Symbol)
open StandardDirectory (Directory Statement)
open DeclarationOrder (Library after)
open Articles (Policy publishing)
open OriginalArticle (Steps)
open Execution (Checks)
open Files (Names)
open FieldIndices (Scope)
open Ordinary (params)
open MixedReadback (Correspondence)
open MixedFormation (Printed PolicyFor)
open MixedArticleAgreement (Action Material Encoding publications questions Question)
open IndependentFamilies (Sequence)
open RawPublications (Reserved Fits MayAsk)
open SelectedSpine (Host)
open UnseenValues (AlikeLists)

namespace RawArticle

noncomputable section

inductive Submission {N : Type} (M : Places N) (f : Symbol → N) (α : AxiomPolicy)
    (old : Library N) (t : Theory) (p : Policy) : Name → Files.Says N → Event → Prop where
  | ordinary {U : Nat} {P : Name → Prop} {root : Scope (Names N) (params U)}
      {rule : ReadbackTerms.LocalRule} {info : ConstInfo} {line : Files.Says N}
      {D : ReadbackScope.Reader N U P} :
      Correspondence (U := U) ⟨M,P,t,.safe,root,old,rule⟩ D →
      Printed P root info line → PolicyFor α p info →
      Submission M f α old t p info.name line (.constant info)
  | family (group : CanonicalFamilies.Group) :
      Submission M f α old t p group.name (NameTransport.move f group.line) group.event
  | quotient :
      Submission M f α old t p quotName (StandardDirectory.quotient f).scheme .quotient
  | standard {role : Policy} {info : ConstInfo} {line : Files.Says N} :
      Statement f role info line → (p = .open ∨ p = role) →
      α.allowedAxioms.isSome = true → axiomAllowed α info.name false →
      Submission M f α old t p info.name line (.constant info)

variable {N : Type} {M : Places N} {f : Symbol → N} {refer : N → Name} {α : AxiomPolicy}
    {old short : Library N} {t : Theory} {p : Policy} {n : Name} {S : Files.Says N} {e : Event}
    {ci : ConstInfo} {r : Policy}

theorem Submission.role (statement : Statement f r ci S) (policy : p = .open ∨ p = r) :
    Submission M f .standard old t p ci.name S (.constant ci) :=
  .standard statement policy rfl statement.allowed

theorem Submission.material (item : Submission M f α old t p n S e)
    (addresses : Directory f old t) (edition : t.earlierGuard = .semEqZero)
    (free : MayAsk t e) : Material M refer α old t p n S e := by
  cases item with
  | ordinary book raw permitted => exact .printed book raw permitted
  | family group => exact .independent f group edition (free.other (by nofun))
  | quotient => exact .quotient addresses (free.other (by nofun))
  | standard row role pinned permit => exact .standard addresses row role pinned permit

variable [DecidableEq N] {ss tail : Steps N p} {xs ys : List Action}

inductive File (M : Places N) (f : Symbol → N) (refer : N → Name) (α : AxiomPolicy) (p : Policy) :
    Library N → Theory → Steps N p → List Action → Prop where
  | empty {before base} : File M f refer α p before base [] []
  | publish {before base j line ss event rest} :
      Submission M f α before base p (refer j) line event → Reserved f base j line event →
      File M f refer α p ((j,line)::before) (event.commit base) ss rest →
      File M f refer α p before base (.publish j line :: ss) (.publish event :: rest)
  | ask {before base name line ss event rest} :
      Submission M f α before base p name line event →
      File M f refer α p before base ss rest →
      File M f refer α p before base (.require line :: ss) (.ask event :: rest)

theorem File.append (first : File M f refer α p old t ss xs)
    (second : File M f refer α p (after old ss) (result t (publications xs)) tail ys) :
    File M f refer α p old t (ss ++ tail) (xs ++ ys) := by
  induction first with
  | empty => exact second
  | ask item _ ih => exact .ask item (ih second)
  | publish item addresses _ ih =>
    rw [publications,result,List.foldl_cons,Event.next_eq] at second
    exact .publish item addresses (ih second)

theorem File.encoding (file : File M f refer α p old t ss xs)
    (addresses : Directory f old t) (edition : t.earlierGuard = .semEqZero)
    (scope : (publishing N p).Scoped (old.map Prod.fst) ss) (free : Fits t xs) :
    Encoding M refer α p old t ss xs := by
  induction file with
  | empty => exact .empty
  | ask item _ ih =>
    have split := List.forall_mem_cons.mp free.2
    exact .ask (item.material addresses edition split.1) (ih addresses edition scope.2 ⟨free.1,split.2⟩)
  | @publish prior base j line ss event rest item same _ ih =>
    obtain ⟨vacant,distinct⟩ := free.1.first
    have next := addresses.advance (same.at_step scope.1.2) vacant distinct
    have policy : (event.commit base).earlierGuard = .semEqZero := by cases event <;> exact edition
    exact .publish (item.material addresses edition (.inr vacant)) (fun _ => vacant)
      (ih next policy scope.2 ⟨free.1.next,free.2⟩)

theorem File.relative (file : File M f refer α p old t ss xs) (F : Host N)
    (addresses : Directory f old t) (edition : t.earlierGuard = .semEqZero)
    (valid : t.Valid) (ordered : (old.map Prod.fst).Nodup) (same : AlikeLists old short) :
    Checks F p short ss ∧ Fits t xs ↔
      (publishing N p).Scoped (old.map Prod.fst) ss ∧ Sequence α t (publications xs) ∧
        ∀ q ∈ questions t xs, Question α q.1 q.2 := by
  constructor
  · rintro ⟨run,free⟩
    have scope := DeclarationOrder.scoped_steps run
    rw [← same.names] at scope
    exact (ArticleJoining.relative F (file.encoding addresses edition scope free) valid ordered same).mp run
  · rintro ⟨scope,published,asked⟩
    have free := RawPublications.fits valid published asked
    exact ⟨(ArticleJoining.relative F (file.encoding addresses edition scope free) valid ordered same).mpr
      ⟨scope,published,asked⟩,free⟩

theorem File.selected (file : File M f refer α p [] .empty ss xs) (F : Host N) :
    Checks F p [] ss ∧ (IndependentFamilies.names .empty (publications xs)).Nodup ∧
      (∀ q ∈ questions .empty xs, MayAsk q.1 q.2) ↔
      (publishing N p).Scoped [] ss ∧ Sequence α .empty (publications xs) ∧
        ∀ q ∈ questions .empty xs, Question α q.1 q.2 := by
  have exactAt := file.relative F (StandardDirectory.initial f) rfl Theory.init .nil (short := []) .nil
  rwa [Fits,RawPublications.Space.start] at exactAt

end
end RawArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
