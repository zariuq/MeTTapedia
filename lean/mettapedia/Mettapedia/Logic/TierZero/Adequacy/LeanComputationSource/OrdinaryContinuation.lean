module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedSupport

/-!
# An unbounded ordinary continuation of a mixed library

The input gives only the original declaration, its name and its
spelling in the current vocabulary. Questions add no symbols.
The comparison needs arithmetic and elimination properties only
at reachable prefixes. It assumes no declaration has passed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open SelectedSpine (Host)
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedFormation (Printed PolicyFor)
open LeanDeclarations.Revised (Admits)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs : List Command} {old : Library N} {t : Theory} {ci : ConstInfo}

open IndependentFamilies (Sequence)
open MixedArticleAgreement (Action publications questions publications_append questions_append)
open Revision.Core (Event result)
open Execution (Checks)
open OriginalArticle (Steps)

variable {ss tail : Steps N .open} {ys zs : List Action} {F : Host N}

def Verified (t : Theory) (ys : List Action) :=
  Sequence .standard t (publications ys) ∧
    ∀ q ∈ questions t ys, MixedArticleAgreement.Question .standard q.1 q.2

inductive OrdinaryContinuation (M : Places N) (D : Index N) :
    Theory → Steps N .open → List Action → Prop where
  | empty {base} : OrdinaryContinuation M D base [] []
  | publish {base k line item name rest later} :
      Printed (Active base) (D.book.scope M k) item line →
      PolicyFor .standard .open item → Direct D name item.name →
      OrdinaryContinuation M D (base.append [item]) rest later →
      OrdinaryContinuation M D base (.publish name line :: rest) (.publish (.constant item) :: later)
  | ask {base k line item rest later} :
      Printed (Active base) (D.book.scope M k) item line →
      PolicyFor .standard .open item →
      OrdinaryContinuation M D base rest later →
      OrdinaryContinuation M D base (.require line :: rest) (.ask (.constant item) :: later)

/-- Each request can choose its own universe count. The last prefix
is included, so the resulting theory may also be queried. -/
def Coverage (large : Bool) (xs : List Command) (t : Theory) (ys : List Action) :=
  ∀ before later, ys = before ++ later → Sequence .standard t (publications before) →
    ∀ U, SpineConditions large xs U (result t (publications before))

theorem Verified.append :
    Verified t (ys ++ zs) ↔ Verified t ys ∧ Verified (result t (publications ys)) zs := by
  rw [Verified,publications_append,questions_append,Sequence.split,List.forall_mem_append]
  exact and_and_and_comm

theorem Verified.ask (policy : PolicyFor .standard .open ci) :
    Verified t (.ask (.constant ci) :: ys) ↔ Revision.Single .standard t ci ∧ Verified t ys := by
  rw [Verified,publications,questions,List.forall_mem_cons]
  change Sequence .standard t (publications ys) ∧
    (isQuotFamily ci.name = false ∧ Revision.Single .standard t ci) ∧ _ ↔ _
  rw [and_iff_right policy.allowed]
  exact and_left_comm

theorem Verified.publish :
    Verified t (.publish (.constant ci) :: ys) ↔
      Admits .standard t (.constant ci) ∧ Verified (t.append [ci]) ys := by
  constructor
  · rintro ⟨declarations,queries⟩
    cases declarations with | next step later => exact ⟨step,later,queries⟩
  · exact fun h => ⟨.next h.1 h.2.1,h.2.2⟩

theorem Coverage.start (ok : Coverage large xs t ys) (U : Nat) : SpineConditions large xs U t :=
  ok [] ys rfl .empty U

theorem Coverage.finish (ok : Coverage large xs t ys) (run : Sequence .standard t (publications ys))
    (U : Nat) : SpineConditions large xs U (result t (publications ys)) :=
  ok ys [] (List.append_nil _).symm run U

theorem Coverage.ask {e : Event} (ok : Coverage large xs t (.ask e :: ys)) : Coverage large xs t ys :=
  fun before later eq => ok (.ask e :: before) later (by rw [eq,List.cons_append])

theorem Coverage.publish {e : Event} (ok : Coverage large xs t (.publish e :: ys))
    (step : Admits .standard t e) : Coverage large xs (e.commit t) ys := by
  intro before later eq checked U
  have reached := ok (.publish e :: before) later (by rw [eq,List.cons_append]) (.next step checked) U
  rw [publications,result,List.foldl_cons,Event.next_eq] at reached
  exact reached

variable (input : OrdinaryContinuation M (directory f large xs D) t ss ys)
include input

theorem OrdinaryContinuation.extend (prior : Published M D f large xs old t)
    (accepted : Sequence .standard t (publications ys)) :
    Published M D f large xs (after old ss) (result t (publications ys)) := by
  induction input generalizing old with
  | empty => exact prior
  | ask _ _ _ ih => exact ih prior accepted
  | @publish base k line item label rest later raw policy place _ ih =>
    cases accepted with
    | next step following =>
      rw [publications,result,List.foldl_cons,Event.next_eq]
      exact ih (.add prior ⟨place,k,raw⟩ step) following

theorem OrdinaryContinuation.compare (prior : Published M D f large xs old t)
    (ready : Coverage large xs t ys) (F : Host N) :
    Checks F .open old ss ↔ Verified t ys := by
  induction input generalizing old with
  | empty => exact iff_of_true .empty ⟨.empty,by simp [questions]⟩
  | ask raw policy _ ih =>
    rw [prior.assertion raw policy (ready.start _) F,Verified.ask policy]
    exact and_congr_right fun _ => ih prior ready.ask
  | @publish base k line item label rest later raw policy place _ ih =>
    rw [prior.publication raw policy (ready.start _) place F,Verified.publish]
    exact and_congr_right fun step => ih (.add prior ⟨place,k,raw⟩ step) (ready.publish step)

theorem OrdinaryContinuation.cut (prior : Published M D f large xs old t)
    (ready : Coverage large xs t ys) (F : Host N) (tail : Steps N .open) :
    Checks F .open old (ss ++ tail) ↔ Verified t ys ∧ Checks F .open (after old ss) tail := by
  rw [← input.compare prior ready F]
  exact ⟨RelativeSelection.split M prior.state.unique,
    fun h => RelativeSelection.splice M prior.state.unique h.1 h.2⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
