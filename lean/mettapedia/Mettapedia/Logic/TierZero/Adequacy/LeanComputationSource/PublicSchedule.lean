module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicAssembly
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinarySupport

/-!
# Comparing a mixed schedule after ordinary submissions

The equality publication in the typing criterion is inspected by the
general indexed-group rules. The independent proof on the reference
side uses the supplied standard records. It recovers the order from
the declarations actually visible at each question, so the comparison
does not assume any dependency order for the suffix. The support
of the printed terms recovers the source scope of the prefix.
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
open Revision.Core (result)
open _root_.Lean (Name)
open DeclarationOrder (after)
open Articles (publishing)
open OriginalArticle (Steps)
open FamilyControls (Directory)
open OrdinaryAgreement (Distinct)
open OrdinaryPrefix (active)
open CanonicalSchedule (Item alphabet owner article actions ordered Command Known)
open OrdinaryArticleAgreement (Action Encoding)
open ArticleJoining (lift)
open MixedArticleAgreement (publications questions publications_append questions_append Question)
open IndependentFamilies (Sequence)
open Execution (Checks)
open SelectedSpine (Host)

namespace PublicPrefix

noncomputable section

def Accepted (xs : List Action) (large : Bool) (ys : List Command) :=
  Sequence .standard .empty (publications (together xs large ys)) ∧
  ∀ q ∈ questions .empty (together xs large ys), Question .standard q.1 q.2

variable {N : Type} [DecidableEq N] {M : Places N} {d : Directory N} {refer : N → Name}
    {f : Item → N} {ss : Steps N .open} {xs : List Action} {ys : List Command} {large : Bool}

variable (apart : Apart xs)
include apart

theorem unused : Known (result .empty (publications (xs.map lift))) [] := by
  rw [ArticleJoining.outcome]
  intro i
  have clear : owner i ∉ (OrdinaryArticleAgreement.publications xs).map ConstInfo.name := by
    intro seen
    obtain ⟨c,mem,eq⟩ := List.mem_map.mp seen
    exact apart c mem i (eq.symm ▸ CanonicalSchedule.included i)
  refine iff_of_false ?_ (by simp)
  rintro ⟨c,hit⟩
  cases (Env.lookup_foldl_extend_of_not_mem (E := Env.empty) clear).symm.trans hit

theorem necessary (accepted : Accepted xs large ys) : ordered [] ys = true := by
  rw [Accepted,together,publications_append,questions_append,List.forall_mem_append,Sequence.split] at accepted
  exact CanonicalSchedule.necessary (unused apart) accepted.1.2 accepted.2.2

variable (input : Encoding M d refer .standard .open ss xs)
    (names : ∀ i, refer (f i) = owner i) (one : Function.Injective f)
    (labels : Distinct d (active d refer))
include input names one labels

theorem presented (head : (publishing N .open).Scoped [] ss) (large : Bool) (ys : List Command) :
    RawArticle.File M (alphabet f) refer .standard .open [] .empty
      (ss ++ article f large ys) (together xs large ys) :=
  (file input OrdinaryPrefix.initial labels head names apart).append
    (CanonicalSchedule.assigned M one large names _ _ ys)

theorem reference (head : (publishing N .open).Scoped [] ss) (large : Bool) (ys : List Command) :
    Accepted xs large ys ↔ ordered [] ys = true ∧ ∀ q ∈ terms xs, q.2.holds q.1 := by
  have exactAt (good : ordered [] ys = true) :
      Accepted xs large ys ↔ ∀ q ∈ terms xs, q.2.holds q.1 := by
    have aligned := (scope input apart names one large ys).mpr ⟨head,good⟩
    have criterion := (presented apart input names one labels head large ys).reference (StandardDirectory.initial _) rfl
      Theory.init .nil rfl aligned (available input apart head large good)
    rw [together,RawArticle.pending_append,CanonicalSchedule.no_questions,List.append_nil] at criterion
    exact criterion
  exact ⟨fun accepted => ⟨necessary apart accepted,(exactAt (necessary apart accepted)).mp accepted⟩,
    fun ⟨good,typed⟩ => (exactAt good).mpr typed⟩

theorem criterion (large : Bool) (ys : List Command) (F : Host N) :
    Checks F .open [] (ss ++ article f large (.publish .equality :: ys)) ↔
      (publishing N .open).Scoped [] ss ∧ ordered [] (.publish .equality :: ys) = true ∧
        ∀ q ∈ terms xs, q.2.holds q.1 := by
  have aligned := scope input apart names one large (.publish .equality :: ys)
  obtain ⟨forward,back⟩ := aligned
  constructor
  · intro run
    obtain ⟨head,good⟩ := forward (DeclarationOrder.scoped_steps run)
    have all := assembly input apart names one labels head large ys
    have valid := all.selected rfl (available input apart head large good) (checked input large _) F
    exact ⟨head,good,(tested xs).mp (valid.mp run).2⟩
  · rintro ⟨head,good,typed⟩
    have all := assembly input apart names one labels head large ys
    exact (all.selected rfl (available input apart head large good) (checked input large _) F).mpr
      ⟨back ⟨head,good⟩,(tested xs).mpr typed⟩

omit apart names one labels in
theorem prefix_scope (accepted : Accepted xs large ys) : (publishing N .open).Scoped [] ss := by
  rw [Accepted,together,publications_append,questions_append,List.forall_mem_append,Sequence.split] at accepted
  exact PrintedNames.from_mixed input accepted.1.1 accepted.2.1

theorem agreement (large : Bool) (ys : List Command) (F : Host N) :
    Checks F .open [] (ss ++ article f large ys) ↔ Accepted xs large ys := by
  have binding := scope input apart names one large ys
  have valid (head : (publishing N .open).Scoped [] ss) (good : ordered [] ys = true) :
      Checks F .open [] (ss ++ article f large ys) ↔ Accepted xs large ys := by
    have full := presented apart input names one labels head large ys
    have space := available input apart head large good
    have ready := binding.mpr ⟨head,good⟩
    exact (and_iff_left space).symm.trans
      ((full.relative F (StandardDirectory.initial _) rfl Theory.init .nil .nil).trans (and_iff_right ready))
  constructor
  · intro run
    obtain ⟨head,good⟩ := binding.mp (DeclarationOrder.scoped_steps run)
    exact (valid head good).mp run
  · intro accepted
    exact (valid (prefix_scope input accepted) (necessary apart accepted)).mpr accepted

theorem every_order (large : Bool) (ys : List Command) (F : Host N) :
    Checks F .open [] (ss ++ article f large ys) ↔ (publishing N .open).Scoped [] ss ∧
      ordered [] ys = true ∧ ∀ q ∈ terms xs, q.2.holds q.1 := by
  rw [agreement apart input names one labels]
  exact ⟨fun accepted => ⟨prefix_scope input accepted,
      (reference apart input names one labels (prefix_scope input accepted) large ys).mp accepted⟩,
    fun ⟨head,tests⟩ => (reference apart input names one labels head large ys).mpr tests⟩

end
end PublicPrefix
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
