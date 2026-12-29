module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedPermissions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentFamilies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelativeSelection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Independent
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Consecutive requests over a mixed library

Every publication checks its own inputs against the library resulting
from the preceding requests. A family extends the source by one name
and the reference by all its records and enabled laws. A requirement
extends neither. There is no restriction on the alternation of kinds
of declaration or on how many later proposals use an earlier result.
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

namespace MixedHistory

noncomputable section

variable {N : Type} {M : Places N} {refer : N → Name} {old now : Library N}
    {t u : Theory} {α : AxiomPolicy} {p : Policy}
    {ci : ConstInfo} {line : Files.Says N} {i : N}
    {n : Name} {e : Event} {es fs : List Event}
    {lib : LeanDeclarations.Revised.Library}

/-- The two names of each publication correspond at the head. All
extra names reserved by a family are checked in its own input. -/
inductive Decision (M : Places N) (refer : N → Name) (α : AxiomPolicy)
    (old : Library N) (t : Theory) : Policy → Name → Files.Says N → Event → Prop where
  | ordinary {p : Policy} {ci : ConstInfo} {S : Files.Says N} :
      MixedDeclaration.Offer M old t p ci S → (p = .open → α.allowedAxioms = none) →
      t.env.lookup ci.name = none → Spec.isQuotFamily ci.name = false →
      Decision M refer α old t p ci.name S (.constant ci)
  | family {p : Policy} {r : Revision.Layout.Request} (q : MixedFamily.Input M old t r) :
      q.Decisions → Decision M refer α old t p q.first.name q.line (.family r)
  | quotient {p : Policy} {j : N} :
      refer j = Spec.eqName → MixedPermissions.Installation old t j →
      Decision M refer α old t p Spec.quotName (MixedPermissions.quotient j) .quotient
  | role {p : Policy} {ci : ConstInfo} {S : Files.Says N} :
      MixedPermissions.Role α old t p ci S → t.env.lookup ci.name = none →
      Decision M refer α old t p ci.name S (.constant ci)
  | authorized {role : Policy} {ci : ConstInfo} {k : Nat} {a : Expression N k}
      {l : Ordinary.Level N k} :
      MixedPermissions.Role α old t role ci (publish (saying a assumed)) →
      Observation old (context N k) (convert a a (sortAt noSorts l)) → t.env.lookup ci.name = none →
      Decision M refer α old t .open ci.name (publish (saying a assumed)) (.constant ci)

theorem Decision.issue (F : Host N) (valid : t.Valid)
    (input : Decision M refer α old t p n line e) :
    Execution.Uses F p old line ∧ Admits α t e := by
  cases input with
  | ordinary offer compatible free permitted => exact offer.publish F valid compatible free permitted
  | family q responses => exact q.issue F valid responses _ _
  | quotient _ request => exact request.both M F valid _ _
  | role grant free => exact grant.both M F valid free
  | authorized grant domain free =>
    obtain ⟨yes,_,checked⟩ := grant.opened M F valid free domain
    exact ⟨yes,checked⟩

theorem Decision.fresh (input : Decision M refer α old t p n line e) (valid : t.Valid) :
    PublicationOrder.Vacant t e := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  exact PublicationOrder.vacant (input.issue F valid).2

variable [DecidableEq N] {ss xs ys : Steps N p}

/-- An article with a proposed list of reference events. No source
acceptance, reference declaration step or history occurs in the
constructors. Both orders are the original publication order. -/
inductive Plan (M : Places N) (refer : N → Name) (α : AxiomPolicy) (p : Policy) :
    Library N → Theory → Steps N p → List Event → Prop where
  | empty {before base} : Plan M refer α p before base [] []
  | ask {before base S ss es} {ci : ConstInfo} :
      MixedDeclaration.Offer M before base p ci S → (p = .open → α.allowedAxioms = none) →
      Spec.isQuotFamily ci.name = false →
      Plan M refer α p before base ss es →
      Plan M refer α p before base (.require S :: ss) es
  | test {before base S ss es name event} :
      Decision M refer α before base p name S event →
      Plan M refer α p before base ss es →
      Plan M refer α p before base (.require S :: ss) es
  | publish {before base S ss es j event} :
      Decision M refer α before base p (refer j) S event →
      Plan M refer α p ((j,S) :: before) (event.commit base) ss es →
      Plan M refer α p before base (.publish j S :: ss) (event :: es)

theorem Plan.steps (input : Plan M refer α p old t ss es) (valid : t.Valid) :
    Sequence α t es ∧ ∀ F : Host N,
      (publishing N p).Scoped (old.map Prod.fst) ss ↔ Checks F p old ss := by
  obtain ⟨G⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  induction input with
  | empty => exact ⟨.empty,fun _ => ⟨fun _ => .empty,DeclarationOrder.scoped_steps⟩⟩
  | ask claim compatible permitted _ ih =>
    obtain ⟨C⟩ := exists_interpretation (Names N)
    have used := (claim.both C valid compatible permitted).1
    obtain ⟨run,next⟩ := ih valid
    exact ⟨run,fun F => ⟨fun scope =>
      .require scope.1 (ProgramSelection.uses M C F used) ((next F).mp scope.2),
      DeclarationOrder.scoped_steps⟩⟩
  | test head _ ih =>
    obtain ⟨run,next⟩ := ih valid
    exact ⟨run,fun F => ⟨fun scope => .require scope.1 (head.issue F valid).1 ((next F).mp scope.2),
      DeclarationOrder.scoped_steps⟩⟩
  | publish head _ ih =>
    have ready := (head.issue G valid).2
    obtain ⟨run,next⟩ := ih (ready.step.preserves valid).2
    exact ⟨.next ready run,fun F => ⟨fun scope => .publish scope.1.1 scope.1.2
      (head.issue F valid).1 (.same _) ((next F).mp scope.2),DeclarationOrder.scoped_steps⟩⟩

theorem Plan.append (first : Plan M refer α p old t xs es)
    (second : Plan M refer α p (after old xs) (result t es) ys fs) :
    Plan M refer α p old t (xs ++ ys) (es ++ fs) := by
  induction first with
  | empty => exact second
  | ask claim compatible permitted _ ih => exact .ask claim compatible permitted (ih second)
  | test head _ ih => exact .test head (ih second)
  | publish head _ ih =>
    rw [result,List.foldl_cons,Event.next_eq] at second
    exact .publish head (ih second)

theorem Plan.split (input : Plan M refer α p old t (xs ++ ys) es) :
    ∃ left right, es = left ++ right ∧ Plan M refer α p old t xs left ∧
      Plan M refer α p (after old xs) (result t left) ys right := by
  induction xs generalizing old t es with
  | nil => exact ⟨[],es,rfl,.empty,input⟩
  | cons step xs ih =>
    cases input with
    | ask claim compatible permitted tail =>
      obtain ⟨_,_,rfl,first,second⟩ := ih tail
      exact ⟨_,_,rfl,.ask claim compatible permitted first,second⟩
    | test head tail =>
      obtain ⟨_,_,rfl,first,second⟩ := ih tail
      exact ⟨_,_,rfl,.test head first,second⟩
    | publish head tail =>
      obtain ⟨left,right,rfl,first,second⟩ := ih tail
      refine ⟨_::left,right,rfl,.publish head first,?_⟩
      rw [result,List.foldl_cons,Event.next_eq]
      exact second

theorem Plan.run (input : Plan M refer α p old t ss es)
    (initial : Builds α t lib) (names : (publishing N p).Scoped (old.map Prod.fst) ss) :
    Builds α (result t es) (collect t lib es) ∧ ∀ F : Host N, Checks F p old ss := by
  obtain ⟨steps,issue⟩ := input.steps initial.exact_library.1.valid
  exact ⟨steps.builds initial,fun F => (issue F).mp names⟩

theorem article (input : Plan M refer α p [] .empty ss es)
    (names : (publishing N p).Scoped [] ss) (C : GuardedPremises.Interpretation (Names N)) :
    (∀ F : Host N, Checks F p [] ss) ∧
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[],[],Articles.checked p.term ((publishing N p).articleOf ss)⟩ ∧
    Builds α (result .empty es) (collect .empty .empty es) ∧
    History α (result .empty es) ∧ (collect .empty .empty es).Exact (result .empty es) := by
  obtain ⟨built,run⟩ := input.run .empty names
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  exact ⟨run,(Execution.article F M C (run F)).2,built,built.exact_library⟩

theorem Plan.shortened (input : Plan M refer α p old t ss es)
    (valid : t.Valid) (ordered : (old.map Prod.fst).Nodup) (same : AlikeLists old now)
    (F : Host N) : Checks F p now ss ↔ (publishing N p).Scoped (old.map Prod.fst) ss := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  rw [RelativeSelection.selections M C F ordered same]
  exact ⟨And.left,fun names => (RelativeSelection.at_prefix M C F ordered).mp
    (((input.steps valid).2 F).mp names)⟩

theorem Plan.reuse (input : Plan M refer α p old t ss es) (valid : t.Valid)
    (names : (publishing N p).Scoped (old.map Prod.fst) ss) (retained : old ⊆ now)
    (grew : Grows t u) (current : u.Valid) (F : Host N) :
    (Checks F p now ss ∧ Sequence α u es) ↔
      (Independent.writes ss).Disjoint (now.map Prod.fst) ∧
      ∀ e ∈ es, PublicationOrder.Vacant u e := by
  obtain ⟨steps,run⟩ := input.steps valid
  exact and_congr (Independent.rebase ((run F).mp names) retained) (steps.rebase valid grew current)

/-- A second source label cannot make the same constructor or recursor
available twice in the reference namespace. -/
theorem Plan.separate (input : Plan M refer α p old t ss es) (valid : t.Valid)
    (names : (publishing N p).Scoped (old.map Prod.fst) ss) :
    (Independent.writes ss).Nodup ∧ (IndependentFamilies.names t es).Nodup := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices (Names N))
  obtain ⟨steps,run⟩ := input.steps valid
  exact ⟨Independent.unique ((run F).mp names),(steps.distinct valid).1⟩

end
end MixedHistory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
