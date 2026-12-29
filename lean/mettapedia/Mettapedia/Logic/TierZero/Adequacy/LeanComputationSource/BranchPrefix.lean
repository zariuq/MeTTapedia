module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicSchedule

/-!
# An ordinary library before the mixed schedule

Ordinary publications leave the standard names and the namespace of
branching declarations free. Only the finite addresses present in
the suffix and the standard directory must be assigned. The prefix
may contain arbitrary repeated questions, which reserve no name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open BranchSchedule
open OrdinaryArticleAgreement (Action Encoding publications)
open FinalGroup (theory)
open FamilyControls (Directory)
open OrdinaryPrefix (Prefix)
open StandardDirectory (Matches)
open DeclarationOrder (Library)
open RawPublications (Fits)

namespace BranchPrefix

noncomputable section

structure Reserved (ys : List Action) : Prop where
  standard : PublicPrefix.Apart ys
  families : ∀ c ∈ publications ys, MutualBranches.keyOf c.name = none

variable {N : Type} {M : Places N} {d : Directory N} {refer : N → Name} {old : Library N}
    {f : Key → N} {xs : List Command} {ys : List Action} {large : Bool}

variable (free : Reserved ys)
include free

theorem unused (e : Entry) {n : Name} (hit : n ∈ exports e) : (theory ys).env.lookup n = none := by
  apply Env.lookup_foldl_extend_of_not_mem (E := Env.empty)
  intro seen
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp seen
  cases e with
  | standard i => exact free.standard c m i hit
  | family g =>
    cases (free.families c m).symm.trans (MutualBranches.recognized (g := g) hit)

theorem owner_free (k : Key) : (theory ys).env.lookup (owner k) = none := by
  cases k with
  | inl i => exact unused free (.standard i) (included _)
  | inr n =>
    apply Env.lookup_foldl_extend_of_not_mem (E := Env.empty)
    intro seen
    obtain ⟨c,m,eq⟩ := List.mem_map.mp seen
    have old := free.families c m
    rw [eq] at old
    cases old

theorem known : Known (theory ys) [] := by
  intro k
  rw [owner_free free]
  exact iff_of_false (fun ⟨_,bad⟩ => nomatch bad) (by simp)

theorem space (good : ordered [] xs = true) : Fits (theory ys) (actions large xs) := by
  refine ⟨⟨?_,?_⟩,questions_free _ _ _⟩
  · rw [BranchSchedule.records]
    exact distinct_records good
  · intro e seen
    rw [issued] at seen
    obtain ⟨item,_,rfl⟩ := List.mem_map.mp seen
    refine ⟨?_,?_⟩
    · intro c mem
      apply unused free item
      rw [← exported large (theory ys) item]
      exact List.mem_map_of_mem mem
    · intro _
      exact Env.quotInit_foldl_extend Env.empty _

variable (names : ∀ k ∈ keys xs, refer (f k) = owner k)
    (previous : Prefix M d refer old (theory ys))
include names previous

theorem unseen (k : Key) (m : k ∈ keys xs) :
    f k ∈ old.map Prod.fst ↔ k ∈ ([] : List Key) := by
  refine iff_of_false ?_ (by simp)
  intro seen
  obtain ⟨⟨j,S⟩,atSlot,eq⟩ := List.mem_map.mp seen
  obtain ⟨ci,hit,line⟩ := previous.issued _ _ atSlot
  have name := line.name.symm.trans ((congrArg refer eq).trans (names k m))
  rw [name,owner_free free] at hit
  cases hit

theorem directory : StandardDirectory.Directory (alphabet f) old (theory ys) := by
  have absent (i : CanonicalSchedule.Item) : usual f i ∉ old.map Prod.fst :=
    fun m => List.not_mem_nil ((unseen free names previous _ (standard_key xs i)).mp m)
  exact ⟨.free (absent .equality) (owner_free free (.inl .equality)),
    .free (absent .equivalence) (owner_free free (.inl .equivalence)),
    .free (absent .existence) (owner_free free (.inl .existence)),
    .free (absent .quotient) (owner_free free (.inl .quotient)),
    fun hit => (absent .quotient hit).elim⟩

end
end BranchPrefix
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
