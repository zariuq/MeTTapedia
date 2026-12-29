module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedReadback

/-!
# Interleaving scheduled and ordinary declarations

The input gives only the spelling, policy and labels of each
ordinary declaration. The address reserved for it cannot belong
to the scheduled vocabulary. Unpublished ordinary and mutual
questions use exactly the prefix at which they occur. None of the
constructors requires success of a previous check.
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
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedFormation (Printed PolicyFor)
open LeanDeclarations.Revised (Admits)
open MixedArticleAgreement (Action publications publications_append)
open Revision.Core (result)
open OriginalArticle (Steps)
open PublicationOrder (Vacant)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all xs : List Command} {t : Theory} {ci : ConstInfo} {ss : Steps N .open}
    {acts : List Action}

open Revision.Layout (Request)
open FamilyReading (Assigned Format)

abbrev current (acts : List Action) := result .empty (publications acts)

def requested (t : Theory) (r : Request) (a : Features) :=
  (PublicArticle.family r a).map (fun q => (t,q))

def Satisfies (acts : List Action) (tests : List (Theory × PublicArticle.Test)) :=
  Verified .empty acts ∧ ∀ q ∈ tests, q.2.holds q.1

inductive Input (M : Places N) (D : Index N) (f : Key → N) (large : Bool) (all : List Command) :
    List Command → Steps N .open → List Action → List (Theory × PublicArticle.Test) → Prop where
  | start : Input M D f large all [] [] [] []
  | scheduled {xs ss acts tests} (item : Command) :
      Input M D f large all xs ss acts tests →
      Input M D f large all (xs ++ [item]) (ss ++ article f large [item])
        (acts ++ actions large [item]) tests
  | publish {xs ss acts tests item label line} :
      Input M D f large all xs ss acts tests →
      Binding M D (Active (current acts)) label line item →
      PolicyFor .standard .open item → item.name ∉ vocabulary all →
      Input M D f large all xs (ss ++ [.publish label line])
        (acts ++ [.publish (.constant item)]) tests
  | ask {xs ss acts tests item line k} :
      Input M D f large all xs ss acts tests →
      Printed (Active (current acts)) (D.book.scope M k) item line →
      PolicyFor .standard .open item →
      Input M D f large all xs (ss ++ [.require line])
        (acts ++ [.ask (.constant item)]) tests
  | family {xs ss acts tests line} {r : Request} {a flags} :
      Input M D f large all xs ss acts tests →
      FamilyReading.Printed r (snapshot M D [] (current acts) r.d.uvars) a line →
      Format r a flags → Vacant (current acts) (.family r) →
      Input M D f large all xs (ss ++ [.require line])
        acts (tests ++ requested (current acts) r a)

variable {r : Request} {a : Features} {flags : List Features}
    {tests : List (Theory × PublicArticle.Test)} {parts : List Action}

theorem current_append (acts parts : List Action) :
    current (acts ++ parts) = result (current acts) (publications parts) := by
  rw [current,publications_append,IndependentArticles.concat]

theorem Satisfies.append :
    Satisfies (acts ++ parts) tests ↔ Satisfies acts tests ∧ Verified (current acts) parts := by
  rw [Satisfies,Satisfies,Verified.append]
  exact and_right_comm

theorem Satisfies.publish :
    Satisfies (acts ++ [.publish (.constant ci)]) tests ↔
      Satisfies acts tests ∧ Admits .standard (current acts) (.constant ci) := by
  rw [Satisfies.append,Verified.publish]
  exact and_congr_right fun _ => and_iff_left ⟨.empty,by nofun⟩

theorem Satisfies.ask (policy : PolicyFor .standard .open ci) :
    Satisfies (acts ++ [.ask (.constant ci)]) tests ↔
      Satisfies acts tests ∧ Revision.Single .standard (current acts) ci := by
  rw [Satisfies.append,Verified.ask policy]
  exact and_congr_right fun _ => and_iff_left ⟨.empty,by nofun⟩

omit [DecidableEq N] in
theorem Satisfies.family (M : Places N) (D : Index N) (fmt : Format r a flags) :
    Satisfies acts (tests ++ requested (current acts) r a) ↔
      Satisfies acts tests ∧ ∃ pick, Assigned (current acts) r.d a pick := by
  rw [Satisfies,Satisfies,List.forall_mem_append,← and_assoc,requested,List.forall_mem_map]
  exact and_congr_right fun _ =>
    (PublicArticle.at_family (R := snapshot M D [] (current acts) r.d.uvars) (r := r) rfl a).trans
      (FamilyReading.assigned_iff rfl fmt)

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
