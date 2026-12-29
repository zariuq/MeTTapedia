module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicReservations

/-!
# An ordinary prefix followed by an indexed group and standard entries

The two lists may share earlier references. Their publications have
disjoint record names. The user's directory assigns every standard
address to its proposed owner. This suffices to determine the scope,
projection condition and all reservations of the mixed article.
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
open _root_.Lean (Name)
open DeclarationOrder (Library after)
open Articles (publishing)
open OriginalArticle (Steps)
open FamilyControls (Directory)
open OrdinaryAgreement (Distinct)
open OrdinaryPrefix (active)
open CanonicalSchedule (Item alphabet owner article actions ordered Command)
open OrdinaryArticleAgreement (Action Encoding publications)
open ArticleJoining (lift)
open RawPublications (Fits)
open PublicArticle (File Satisfied promote)
open MixedArticleAgreement (publications_append questions_append)

namespace PublicPrefix

noncomputable section

def together (xs : List Action) (large : Bool) (ys : List Command) :=
  xs.map lift ++ actions large ys

def terms (xs : List Action) := RawArticle.pending .empty (xs.map lift)

def tests (xs : List Action) := (terms xs).map promote ++
  PublicEquality.comparisons (Theory.empty.append (publications xs))

variable {N : Type} [DecidableEq N] {M : Places N} {d : Directory N} {refer : N → Name}
    {f : Item → N} {ss : Steps N .open} {xs : List Action} {ys : List Command}

theorem tested (xs : List Action) :
    Satisfied (tests xs) ↔ ∀ q ∈ terms xs, q.2.holds q.1 := by
  rw [Satisfied,tests,List.forall_mem_append,List.forall_mem_map]
  exact and_iff_left (PublicEquality.local_checks _)

variable (input : Encoding M d refer .standard .open ss xs)
include input

theorem checked (large : Bool) (ys : List Command) :
    ProjectionUniverses.checked .empty (MixedArticleAgreement.publications (together xs large ys)) = true := by
  rw [together,publications_append,ProjectionUniverses.checked,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨projections input,CanonicalSchedule.checked_schedule large ys⟩

variable (apart : Apart xs)
include apart

theorem available (scope : (publishing N .open).Scoped [] ss)
    (large : Bool) (ready : ordered [] ys = true) : Fits .empty (together xs large ys) := by
  have prefixFits := fits input scope
  have tailFits := CanonicalSchedule.space large ready
  refine ⟨RawPublications.Space.start.mpr ?_,?_⟩
  · rw [together,publications_append,IndependentArticles.emissions,List.nodup_append]
    refine ⟨prefixFits.1.1,tailFits.1.1,?_⟩
    rw [records,CanonicalSchedule.records]
    intro n old m new same
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp old
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp new
    exact apart c mem i (same.symm ▸ hit)
  · rw [together,questions_append,List.forall_mem_append]
    exact ⟨prefixFits.2,CanonicalSchedule.vacant_questions _ _ _⟩

variable (names : ∀ i, refer (f i) = owner i)
include names

theorem clear (scope : (publishing N .open).Scoped [] ss) (i : Item) :
    f i ∉ (after [] ss).map Prod.fst := by
  intro seen
  have before := input.extend OrdinaryPrefix.initial scope
  obtain ⟨⟨j,S⟩,atSlot,eq⟩ := List.mem_map.mp seen
  obtain ⟨ci,hit,line⟩ := before.issued _ _ atSlot
  have name : ci.name = owner i := line.name.symm.trans ((congrArg refer eq).trans (names i))
  have unused : ci.name ∉ (publications xs).map ConstInfo.name := by
    intro used
    obtain ⟨c,mem,same⟩ := List.mem_map.mp used
    exact apart c mem i ((same.trans name).symm ▸ CanonicalSchedule.included i)
  have no := (Env.lookup_foldl_extend_of_not_mem (E := Env.empty) unused).symm.trans hit
  cases no

variable (one : Function.Injective f)
include one

theorem scope (large : Bool) (ys : List Command) :
    (publishing N .open).Scoped [] (ss ++ article f large ys) ↔
      (publishing N .open).Scoped [] ss ∧ ordered [] ys = true := by
  refine (RelativeSelection.scope_append (old := [])).trans (and_congr_right (fun left => ?_))
  exact CanonicalSchedule.scope_at one large (fun i =>
    iff_of_false (clear input apart names left i) (by simp)) ys

theorem assembly (labels : Distinct d (active d refer)) (scope : (publishing N .open).Scoped [] ss)
    (large : Bool) (ys : List Command) :
    File M (alphabet f) refer .standard .open [] .empty
      (ss ++ article f large (.publish .equality :: ys))
      (together xs large (.publish .equality :: ys)) (tests xs) := by
  have first := PublicArticle.of_standard rfl (file input OrdinaryPrefix.initial labels scope names apart)
  apply first.append
  rw [ArticleJoining.outcome]
  exact PublicEquality.file (input.extend OrdinaryPrefix.initial scope) labels one names large ys

end
end PublicPrefix
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
