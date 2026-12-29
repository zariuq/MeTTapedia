module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicEquality
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicAcceptance

/-!
# An indexed family followed by a dependent schedule

The prefix may contain any ordinary declarations. The first new
publication uses the general indexed presentation for equality.
All further standard publications and questions can be interleaved
in any order. If the addresses and public names are free, the only
remaining constraint on the suffix is the order of its dependencies.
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
open Revision (Theory History)
open Revision.Controls (eqNew)
open _root_.Lean (Name)
open ThreeFamilies (equalityFlags)
open DeclarationOrder (Library)
open FamilyControls (Directory)
open OrdinaryAgreement (Distinct)
open OrdinaryPrefix (active book Prefix)
open CanonicalSchedule (Item line alphabet event article actions owner Command ordered)
open PublicArticle (Submission family File Base Satisfied Outcome)
open PublicationOrder (Vacant)
open MixedArticleAgreement (publications)
open RawPublications (Fits)
open Execution (Checks)
open SelectedSpine (Host)

namespace PublicEquality

noncomputable section

variable {N : Type} [DecidableEq N] {M : Places N} {d : Directory N} {refer : N → Name} {old : Library N}
    {t : Theory} {f : Item → N}

def comparisons (t : Theory) := (family eqNew equalityFlags).map (t,·)

theorem local_checks (t : Theory) : Satisfied (comparisons t) := by
  rw [Satisfied,comparisons,List.forall_mem_map]
  exact typed t

theorem space (large : Bool) {xs : List Command}
    (vacant : ∀ i, Vacant t (event large i)) (ready : ordered [] xs = true) :
    Fits t (actions large xs) := by
  refine ⟨⟨?_,?_⟩,CanonicalSchedule.vacant_questions _ _ _⟩
  · rw [CanonicalSchedule.records,← CanonicalSchedule.records .empty large]
    exact (CanonicalSchedule.space large ready).1.1
  · intro e mem
    rw [CanonicalSchedule.posted] at mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact vacant i

theorem projected {α : AxiomPolicy} (run : History α t) (large : Bool) (xs : List Command) :
    ProjectionUniverses.checked t (publications (actions large xs)) = true := by
  have grow := CanonicalFamilies.earlier run.valid (PublicArticle.edition run)
  rw [ProjectionUniverses.checked,funext (PublicationOrder.same_records grow)]
  exact CanonicalSchedule.checked_schedule large xs

variable (before : Prefix M d refer old t) (labels : Distinct d (active d refer))
    (one : Function.Injective f) (names : ∀ i, refer (f i) = owner i)
include before labels one names

theorem file (large : Bool) (xs : List Command) :
    File M (alphabet f) refer .standard .open old t
      (article f large (.publish .equality :: xs)) (actions large (.publish .equality :: xs))
      (comparisons t) := by
  have first := entry before labels f large
  let next := (event large .equality).commit t
  let more := (f .equality,line f large .equality)::old
  have tail := PublicArticle.of_standard rfl (CanonicalSchedule.assigned M one large names more next xs)
  rw [CanonicalSchedule.no_questions,List.map_nil] at tail
  have start := CanonicalSchedule.reserved (t := t) one large .equality
  have named : refer (f .equality) = eqName := names .equality
  rw [← named] at first
  have result := File.publish first start tail
  rw [List.append_nil] at result
  exact result

theorem continuation (large : Bool) (xs : List Command)
    (base : Base (alphabet f) .standard old t)
    (fresh : ∀ i, f i ∉ old.map Prod.fst) (vacant : ∀ i, Vacant t (event large i)) (F : Host N) :
    Checks F .open old (article f large (.publish .equality :: xs)) ↔
      ordered [] (.publish .equality :: xs) = true := by
  have namesAt (i : Item) : f i ∈ old.map Prod.fst ↔ i ∈ ([] : List Item) := by
    exact iff_of_false (fresh i) (by simp)
  have scope := CanonicalSchedule.scope_at one large namesAt (.publish .equality :: xs)
  refine ⟨fun used => scope.mp (DeclarationOrder.scoped_steps used),?_⟩
  intro ready
  have input := file before labels one names large xs
  have accept := input.relative rfl F base (RelativeSelection.same old)
    (space large vacant ready) (projected base.history _ _)
  exact accept.mpr ⟨scope.mpr ready,local_checks t⟩

end
end PublicEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
