module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchPrefix

/-!
# Full mixed comparison with an ordinary prefix

The prefix consists of printed declarations and unissued questions.
Its success is derived inside the equivalence. After the prefix, the
article may interleave arbitrary indexed branching groups, the eight
standard topics and repeated questions. Both the actual declaration
sequence and every question refer to the unmodified revised records.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (result)
open _root_.Lean (Name)
open BranchSchedule
open OrdinaryArticleAgreement (Action Encoding)
open FinalGroup (theory)
open FamilyControls (Directory)
open OrdinaryPrefix (active)
open DeclarationOrder (after)
open OriginalArticle (Steps)
open Articles (publishing)
open MixedArticleAgreement (publications questions publications_append questions_append Question)
open IndependentFamilies (Sequence)
open ArticleJoining (lift)
open Execution (Checks)
open SelectedSpine (Host)
open Files (Names)

namespace BranchPrefix

noncomputable section

def together (ys : List Action) (large : Bool) (xs : List Command) :=
  ys.map lift ++ actions large xs

def Verifies (ys : List Action) (large : Bool) (xs : List Command) :=
  Sequence .standard .empty (publications (together ys large xs)) ∧
  ∀ q ∈ questions .empty (together ys large xs), Question .standard q.1 q.2

theorem split (ys : List Action) (large : Bool) (xs : List Command) :
    Verifies ys large xs ↔ PublicPrefix.Accepted ys large [] ∧ Accepted (theory ys) large xs := by
  rw [Verifies,together,publications_append,questions_append,Sequence.split,List.forall_mem_append,
    ArticleJoining.outcome,PublicPrefix.Accepted,PublicPrefix.together,CanonicalSchedule.actions,List.append_nil,
    Accepted]
  exact and_and_and_comm

variable {N : Type} [DecidableEq N] {M : Places N} {d : Directory N} {refer : N → Name}
    {f : Key → N} {xs : List Command} {ys : List Action} {ss : Steps N .open}

variable (input : Encoding M d refer .standard .open ss ys)
    (labels : OrdinaryAgreement.Distinct d (active d refer)) (free : Reserved ys)
    (one : Distinct f xs) (names : ∀ k ∈ keys xs, refer (f k) = owner k)
include input labels free one names

theorem beginning (large : Bool) (F : Host N) :
    Checks F .open [] ss ↔ PublicPrefix.Accepted ys large [] := by
  have standard (i) : refer (usual f i) = CanonicalSchedule.owner i :=
    names _ (standard_key xs i)
  have read := PublicPrefix.agreement free.standard input standard (usual_injective one) labels large [] F
  rwa [CanonicalSchedule.article,List.append_nil] at read

theorem continuation (large : Bool) (F : Host N) (head : Checks F .open [] ss) :
    (Checks F .open (after [] ss) (article f large xs) ↔ ordered [] xs = true) ∧
    (ordered [] xs = true → Accepted (theory ys) large xs) := by
  have yes := (PrintedNames.agreement input labels F).mp head
  obtain ⟨before,history,_⟩ := FinalGroup.prefix_data input yes
  have binding := scope_at one (unseen free names before) large
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have complete (good : ordered [] xs = true) := BranchSchedule.run M C one (directory free names before)
    (PublicArticle.edition history) history.valid before.ordered (space free good) (binding.mpr good)
  exact ⟨⟨fun run => binding.mp (DeclarationOrder.scoped_steps run),
      fun good => ProgramSelection.assemble M C F (binding.mpr good) (complete good).1⟩,
    fun good => (complete good).2⟩

theorem criterion (large : Bool) (F : Host N) :
    Checks F .open [] (ss ++ article f large xs) ↔ Checks F .open [] ss ∧ ordered [] xs = true := by
  constructor
  · intro run
    obtain ⟨head,tail⟩ := RelativeSelection.split M (old := []) List.nodup_nil run
    exact ⟨head,(continuation input labels free one names large F head).1.mp tail⟩
  · rintro ⟨head,good⟩
    exact RelativeSelection.splice M (old := []) List.nodup_nil head
      ((continuation input labels free one names large F head).1.mpr good)

theorem agreement (large : Bool) (F : Host N) :
    Checks F .open [] (ss ++ article f large xs) ↔ Verifies ys large xs := by
  rw [criterion input labels free one names,split]
  have first := beginning input labels free one names large F
  exact ⟨fun ⟨head,good⟩ => ⟨first.mp head,(continuation input labels free one names large F head).2 good⟩,
    fun ⟨head,done⟩ => ⟨first.mpr head,necessary (known free) done⟩⟩

theorem tests (large : Bool) (F : Host N) :
    Checks F .open [] (ss ++ article f large xs) ↔
      (publishing N .open).Scoped [] ss ∧ (∀ q ∈ PublicPrefix.terms ys, q.2.holds q.1) ∧
        ordered [] xs = true := by
  have standard (i) : refer (usual f i) = CanonicalSchedule.owner i := names _ (standard_key xs i)
  have read := PublicPrefix.every_order free.standard input standard (usual_injective one) labels large [] F
  rw [CanonicalSchedule.article,List.append_nil,CanonicalSchedule.ordered,eq_self,true_and] at read
  rw [criterion input labels free one names,read,and_assoc]

theorem history (large : Bool) (F : Host N) (used : Checks F .open [] (ss ++ article f large xs)) :
    LeanDeclarations.Revised.Builds .standard (result .empty (publications (together ys large xs)))
      (LeanDeclarations.Revised.collect .empty .empty (publications (together ys large xs))) :=
  ((agreement input labels free one names large F).mp used).1.builds .empty

end
end BranchPrefix
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
